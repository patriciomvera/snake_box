import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2518805 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16643981413) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875314855) (lf 15101206733) (lf 3326211)) (node (lf 9731956871) (lf 102816485367955) (lf 123709622509781) (lf 3195211)) (node (lf 118209782145171) (lf 33539064487979) (lf 14967038111) (lf 123154966773776)) (node (lf 1288047087694594062) (lf 15503909063) (lf 925743) (lf 15033172014))) (node (node (lf 9597689991) (lf 15637815465) (lf 120410953375891) (lf 3424537)) (node (lf 114910844559501) (lf 12685058197) (lf 9150593986187843240136) (lf 3408225)) (node (lf 101715631349909) (lf 68723839311917) (lf 13060754226330580041762) (lf 126454038577176)) (node (lf 35736342700049) (lf 15638012103) (lf 8389599349) (lf 136351656640566))) (node (node (lf 110511187435657) (lf 11879686315) (lf 14832836821) (lf 3326251)) (node (lf 12013723795) (lf 1515577) (lf 999919527894007962) (lf 3424627)) (node (lf 10671579283) (lf 16980091061) (lf 135805324288199) (lf 126454441230366)) (node (lf 12953329809) (lf 14698504331) (lf 16577650871) (lf 126456722931776))) (node (node (lf 7453250302387237781643) (lf 35737416622125) (lf 135804116066455) (lf 3375425)) (node (lf 47832447000599) (lf 106115288719513) (lf 16980353243) (lf 3391869)) (node (lf 8043618172539877081226) (lf 630857) (lf 15906660555) (lf 15033172003)) (node (lf 1859747) (lf 15906611405) (lf 1711436585663037500) (lf 123159932829786)))) (node (node (node (node (lf 1204363) (lf 15435956326) (lf 1204363) (lf 1204363)) (lf 1384489) (lf 15101206673) (lf 3482023)) (node (lf 711647915559436422) (lf 1482805) (lf 136904298930391) (lf 3359063)) (node (lf 118209782145159) (lf 1414162721943142426) (lf 53332555800609) (lf 136349106503696)) (node (lf 8191075032088930599054) (lf 1035945575462789254) (lf 7584194641) (lf 917550))) (node (node (lf 13355835527) (lf 1400875) (lf 119860996235410) (lf 3359007)) (node (lf 7674638256168252850316) (lf 31339772796951) (lf 51133398278171) (lf 3539297)) (node (lf 7969714099905612644488) (lf 12953559227) (lf 893029) (lf 10603487262)) (node (lf 10805829785) (lf 14027399305) (lf 112434676557187076642734132) (lf 119859250413626))) (node (node (lf 1812062219) (lf 12685025453) (lf 14832803989) (lf 3359031)) (node (lf 14161436819) (lf 35737953558553) (lf 68725987057755) (lf 3309941)) (node (lf 12550627475) (lf 1441187618913452080) (lf 1108013067185963174) (lf 376867)) (node (lf 123705863905425) (lf 7315497035) (lf 1693419988130267224) (lf 14630469699))) (node (node (lf 13758505101) (lf 62125695688721) (lf 9076798002144061472918) (lf 3522881)) (node (lf 47832447049751) (lf 136901614297241) (lf 15101305037) (lf 3383707)) (node (lf 14832328853) (lf 1876169) (lf 15839543498) (lf 917539)) (node (lf 1417379) (lf 999913480043151502) (lf 139104127525053) (lf 14630649946)))) (node (node (node (node (lf 1105927) (lf 16912449648) (lf 1105927) (lf 1105927)) (lf 3825541129) (lf 1728595) (lf 3178761)) (node (lf 82209907429036952849072140) (lf 4094107701) (lf 136903762043033) (lf 3539287)) (node (lf 1253401) (lf 103366643826842) (lf 1585320401054597152) (lf 10200924184)) (node (lf 999886538786652302) (lf 7047028807) (lf 7583965233) (lf 105565330604086))) (node (node (lf 7305658333200028598407) (lf 12550758539) (lf 7852433491) (lf 3490079)) (node (lf 3422724115) (lf 1396146124410372118) (lf 1558296054712582170) (lf 3178857)) (node (lf 7969822190145161560200) (lf 12685107373) (lf 1941733) (lf 102265185058846)) (node (lf 88521357598865) (lf 1663051) (lf 1135043461982748852) (lf 136351925076026))) (node (node (lf 10403029131) (lf 26941189349415) (lf 1540279456911474758) (lf 3522871)) (node (lf 12147925139) (lf 66524816023605) (lf 123709890978005) (lf 3408249)) (node (lf 14698373275) (lf 106115490054320) (lf 1908841) (lf 12482723875)) (node (lf 1335331) (lf 6241755149) (lf 1121531563521933528) (lf 16643981379))) (node (node (lf 17043571204103) (lf 106114751766673) (lf 66526426882133) (lf 3227973)) (node (lf 87421443301511) (lf 106115288604825) (lf 15101321435) (lf 10939924496)) (node (lf 846764701211852940) (lf 125358554317000) (lf 1941613) (lf 16912449571)) (node (lf 1482925) (lf 122059348295822) (lf 139104060407996) (lf 15369764960)))) (node (node (node (lf 2617368583) (lf 11342766217) (lf 5839151123) (lf 3457297)) (node (lf 114908697059469) (lf 16443154611) (lf 136904298930377) (lf 3490139)) (node (lf 88520954929301) (lf 35738222026805) (lf 1013431976714698912) (lf 117657945423896)) (node (lf 53328528793625) (lf 5973286921) (lf 203417436569650) (lf 123157516910646))) (node (node (lf 84122371432583) (lf 4094042157) (lf 14564368595) (lf 3260709)) (node (lf 5570453523) (lf 1107986675685277862) (lf 999920078253867210) (lf 3285391)) (node (lf 32437673615371) (lf 139101174472885) (lf 6913024071) (lf 119857371365406)) (node (lf 123708011454623) (lf 14698520779) (lf 16712130775) (lf 119859653066816))) (node (node (lf 11476787339) (lf 3154468903) (lf 119311441748119) (lf 3522875)) (node (lf 1237015) (lf 106115288719541) (lf 139103053766869) (lf 3539321)) (node (lf 120407194820747) (lf 581699) (lf 136904835915945) (lf 1335363)) (node (lf 811043) (lf 13758980237) (lf 1121531562716496056) (lf 15369683030))) (node (node (lf 9961448974183116652550) (lf 3959873587) (lf 66526426882121) (lf 3162439)) (node (lf 118207768879239) (lf 9150449853405433594024) (lf 14967070935) (lf 105562780467216)) (node (lf 990895282450497676) (lf 15503794375) (lf 15906480301) (lf 12885426222)) (node (lf 30239724199943) (lf 62128917192777) (lf 3187075) (lf 138553498501216))))) (node (node (node (node (node (lf 1138823) (lf 16644874360) (lf 1138823) (lf 1138823)) (lf 127005875298439) (lf 14027432081) (lf 3350935)) (node (lf 10671497359) (lf 102816619585683) (lf 136903762043093) (lf 3244363)) (node (lf 100615985488007) (lf 1414163272303001642) (lf 1826975) (lf 9664503824)) (node (lf 1288047087694561294) (lf 14430036103) (lf 843823) (lf 827438))) (node (node (lf 11208302727) (lf 12416524425) (lf 119861130461395) (lf 3490073)) (node (lf 114910844690577) (lf 16443220149) (lf 8265118743802991411352) (lf 3440993)) (node (lf 119307817394325) (lf 11658900734477227950124) (lf 126459139874978) (lf 10201464856)) (node (lf 53328528744465) (lf 13490512009) (lf 8121131093) (lf 138550679928886))) (node (node (lf 900812294115631238) (lf 12684992683) (lf 16443449557) (lf 3457327)) (node (lf 14161207443) (lf 35737953558581) (lf 1810525) (lf 3506547)) (node (lf 10671579275) (lf 16980091053) (lf 128108608413863) (lf 10604118046)) (node (lf 15100813457) (lf 1679437) (lf 1117028512710705334) (lf 12885819456))) (node (node (lf 9731940491) (lf 35737416622121) (lf 9076798002144061571270) (lf 3408193)) (node (lf 47830836371475) (lf 136902151184567) (lf 139103322218709) (lf 3416479)) (node (lf 10805797013) (lf 11953940565911115726914) (lf 15906660523) (lf 15033720928)) (node (lf 827437) (lf 14832738445) (lf 1711436585662906428) (lf 14630559834)))) (node (node (node (node (lf 1335435) (lf 136354877866086) (lf 1335435) (lf 1335435)) (lf 3825541159) (lf 123709085556881) (lf 3514795)) (node (lf 1187857) (lf 4094074931) (lf 123709622509721) (lf 3408215)) (node (lf 7895918115861830975622) (lf 103916399648939) (lf 1585320401323098192) (lf 138548129792016)) (node (lf 999887088878043286) (lf 1646665) (lf 7584194609) (lf 16643981358))) (node (node (lf 11208417415) (lf 32438747488267) (lf 119861130453138) (lf 3408159)) (node (lf 7674638256168252850312) (lf 1396146674501828646) (lf 51133398212635) (lf 3162467)) (node (lf 7969822190145161576596) (lf 139101174472891) (lf 958565) (lf 10940039198)) (node (lf 10805829777) (lf 15638143177) (lf 139104933028053) (lf 123157785346106))) (node (node (lf 5033385995) (lf 15906250925) (lf 16443416725) (lf 3408183)) (node (lf 7748434236364146507923) (lf 66524816023607) (lf 68725718605901) (lf 3342709)) (node (lf 14698111123) (lf 1441187618913452064) (lf 1044962122311188646) (lf 1335342)) (node (lf 123708011454617) (lf 6241787981) (lf 1693419988130136120) (lf 15033172035))) (node (node (lf 918828891648401546) (lf 35737416605713) (lf 9076798001593970114710) (lf 3547567)) (node (lf 87421443301523) (lf 106115288703129) (lf 16980386013) (lf 83572547584016)) (node (lf 14832607393) (lf 1745101) (lf 15839543466) (lf 1335408)) (node (lf 1482915) (lf 114362766901390) (lf 139104597410012) (lf 136354072559706)))) (node (node (node (node (lf 1006706695) (lf 138555109113976) (lf 1006706695) (lf 1006706695)) (lf 7046897705) (lf 50033618231379) (lf 3293449)) (node (lf 82209907429036952849072136) (lf 4094074901) (lf 136904298930389) (lf 3359067)) (node (lf 48932092911641) (lf 103366643761306) (lf 123709890961569) (lf 100065759117336)) (node (lf 1318945) (lf 5973352521) (lf 62129722695729) (lf 12214362166))) (node (node (lf 22541666230281) (lf 837764100167843978) (lf 5704933397) (lf 3522847)) (node (lf 1812127763) (lf 101717107957911) (lf 1558295504352788506) (lf 3211625)) (node (lf 1269787) (lf 139100906021037) (lf 2007269) (lf 105563719991326)) (node (lf 106113677910169) (lf 1486229663507824650) (lf 1117027413064843444) (lf 138550948364346))) (node (node (lf 11476770955) (lf 3288719403) (lf 1540279456911474710) (lf 3359035)) (node (lf 12147957909) (lf 66524816023593) (lf 123709890977997) (lf 3424633)) (node (lf 102815008776339) (lf 106115490054304) (lf 66528037642313) (lf 12483584058)) (node (lf 319523) (lf 14027432139) (lf 1121531563521933496) (lf 16912449603))) (node (node (lf 25840603766799) (lf 106114751733905) (lf 53332287348809) (lf 3260741)) (node (lf 100615985504407) (lf 136902151184553) (lf 15101321431) (lf 9664053264)) (node (lf 990879889287708812) (lf 1630279) (lf 13429734148748914294828) (lf 16912769148)) (node (lf 1876149) (lf 1712209) (lf 2023647) (lf 126458870415456)))) (node (node (node (lf 4764852231) (lf 15637749927) (lf 120410953392339) (lf 3178773)) (node (lf 114908697059465) (lf 12685090997) (lf 123709622395033) (lf 3539291)) (node (lf 119307280507029) (lf 35738222026797) (lf 1013431976446263456) (lf 119856968712216)) (node (lf 35736342749201) (lf 7047028745) (lf 203417436438578) (lf 12214640694))) (node (node (lf 92919001325703) (lf 7315267629) (lf 14832804051) (lf 3309861)) (node (lf 10134659219) (lf 1107986675685277846) (lf 999920078253867162) (lf 3482023)) (node (lf 50029859659787) (lf 12953559213) (lf 6913024039) (lf 123155906297886)) (node (lf 10805780625) (lf 1794251) (lf 16712130743) (lf 123158187999296))) (node (node (lf 13624270987) (lf 3154468879) (lf 119311441649815) (lf 3277117)) (node (lf 17044108140563) (lf 101717107974297) (lf 14832853205) (lf 3187075)) (node (lf 120409073901723) (lf 614467) (lf 136904835670185) (lf 14362632278)) (node (lf 1368227) (lf 14832771277) (lf 2072701) (lf 14362214486))) (node (node (lf 87420906365067) (lf 3691405331) (lf 66526426882073) (lf 3211591)) (node (lf 118209782161559) (lf 9150418326558640242840) (lf 1827035) (lf 9664225296)) (node (lf 990895282853150860) (lf 13490512007) (lf 139104127393965) (lf 548910)) (node (lf 56628540203047) (lf 53331750363153) (lf 3195139) (lf 15436914790))))) (node (node (node (node (node (lf 1204359) (lf 16912449637) (lf 1204359) (lf 1204359)) (lf 819747502366670982) (lf 15101206729) (lf 3416479)) (node (lf 10671480971) (lf 819754100241744018) (lf 119311441764505) (lf 3342667)) (node (lf 118208171532423) (lf 1414163272303001626) (lf 1843297) (lf 15369109520)) (node (lf 1288046537603203086) (lf 15503777927) (lf 201218144911406) (lf 1876014))) (node (node (lf 10134610055) (lf 15637881001) (lf 981902380739747986) (lf 3522841)) (node (lf 6493974569610265067656) (lf 9002857885867424759956) (lf 9150593986187708924056) (lf 3490145)) (node (lf 119307817394313) (lf 106115557187765) (lf 827491) (lf 136349643374616)) (node (lf 53330676293657) (lf 14564335817) (lf 8389566549) (lf 105565599039546))) (node (node (lf 900812294652502150) (lf 11611234445) (lf 14564368533) (lf 3522863)) (node (lf 12013756563) (lf 66524279136309) (lf 53332555817045) (lf 3539315)) (node (lf 12550660251) (lf 1581121) (lf 127008828350631) (lf 136350046027806)) (node (lf 15101075617) (lf 5436448843) (lf 2039929) (lf 136352327729216))) (node (node (lf 13758472331) (lf 35737416622097) (lf 8191327264458147414166) (lf 3440961)) (node (lf 30238650327047) (lf 101717107875993) (lf 15101305045) (lf 3506557)) (node (lf 12684894363) (lf 1679561) (lf 15906463915) (lf 15435874339)) (node (lf 10773348927599370633250) (lf 15906480269) (lf 1711436585126035516) (lf 15369715802)))) (node (node (node (node (lf 1335443) (lf 138553901154406) (lf 1335443) (lf 1335443)) (lf 3825606697) (lf 123709085524113) (lf 3547567)) (node (lf 44533509398543) (lf 3557187605) (lf 136903762043081) (lf 3424599)) (node (lf 7896026202252887867526) (lf 103916399648923) (lf 1585320401323098144) (lf 86871619387416)) (node (lf 999887088878043278) (lf 5436416071) (lf 7584161873) (lf 16912449582))) (node (node (lf 13355901063) (lf 10994466657705893576714) (lf 5973385299) (lf 3440927)) (node (lf 7674638256168252833928) (lf 1396146674501828630) (lf 1558296054712647754) (lf 3228003)) (node (lf 7969822186296669536392) (lf 12685107381) (lf 1876195) (lf 10603577374)) (node (lf 12953329823) (lf 15638012041) (lf 139104933028021) (lf 15369453626))) (node (node (lf 5033517067) (lf 12684992653) (lf 1761367) (lf 3424567)) (node (lf 1243039680132456466) (lf 66524279136297) (lf 68725987057749) (lf 3252619)) (node (lf 12550627467) (lf 1441187618913386528) (lf 1108013067185733798) (lf 12214255651)) (node (lf 123708011454609) (lf 7315529805) (lf 1693419987324829752) (lf 15435874371))) (node (node (lf 1171471) (lf 35737416572945) (lf 1777753) (lf 3178821)) (node (lf 100615582834835) (lf 136902151184565) (lf 16980353237) (lf 86871082516496)) (node (lf 14832279693) (lf 1876173) (lf 15839346858) (lf 16643981347)) (node (lf 1417385) (lf 122059750981774) (lf 139104597409980) (lf 138553095848026)))) (node (node (node (lf 2617319431) (lf 11879653543) (lf 5839167571) (lf 3244303)) (node (lf 82209907429036952849055752) (lf 12416622771) (lf 123709622493337) (lf 3391835)) (node (lf 84628054252200188107210772) (lf 102816283967642) (lf 1013431976714764496) (lf 102264782405656)) (node (lf 18144022437905) (lf 7047094345) (lf 7852417075) (lf 117659958689846))) (node (node (lf 40133852274697) (lf 1417261) (lf 6241820693) (lf 3178789)) (node (lf 3422773267) (lf 100617327796375) (lf 121510733439179) (lf 3309933)) (node (lf 32437673615379) (lf 16980091067) (lf 1892455) (lf 10603749406)) (node (lf 123705863954585) (lf 14698520779) (lf 1135041811574325428) (lf 12885450816))) (node (node (lf 13624254603) (lf 3288719399) (lf 1540279456911376406) (lf 3391803)) (node (lf 14295441557) (lf 66524816023577) (lf 139103322218715) (lf 3449251)) (node (lf 120407194820755) (lf 106115489988768) (lf 108807456308923179341512744) (lf 12885426211)) (node (lf 352291) (lf 14832738507) (lf 1121531563521802424) (lf 119861129461846))) (node (node (lf 25840603750411) (lf 97318323159184) (lf 66526963769431) (lf 3293509)) (node (lf 118208171548823) (lf 136902151184537) (lf 1843423) (lf 100065222246416)) (node (lf 990895282853200020) (lf 12027736542807803314182) (lf 16980484301) (lf 12214255662)) (node (lf 1026919682631073954) (lf 62128917192781) (lf 2015454) (lf 15033303136)))) (node (node (node (lf 4764917767) (lf 12416589993) (lf 118211795902611) (lf 3277077)) (node (lf 114909770817679) (lf 12416622741) (lf 136904298930329) (lf 3318163)) (node (lf 101715631349911) (lf 68723839311931) (lf 1013430876934635680) (lf 123155503644696)) (node (lf 53328528793617) (lf 14027399367) (lf 203416228479026) (lf 15369420854))) (node (node (lf 110511187370119) (lf 4094009357) (lf 16443416787) (lf 3326245)) (node (lf 14161191059) (lf 1107986675685179542) (lf 999920078253801626) (lf 3359091)) (node (lf 50031738740763) (lf 139101174472877) (lf 6912794663) (lf 10604027934)) (node (lf 12953329817) (lf 14698504331) (lf 16577781975) (lf 12885729344))) (node (node (lf 11476885643) (lf 3154436111) (lf 118211661586583) (lf 3309885)) (node (lf 30238650343447) (lf 136901614297269) (lf 139103053766861) (lf 3219847)) (node (lf 120409073868947) (lf 680003) (lf 1049465172316979368) (lf 14630469667)) (node (lf 1400995) (lf 15906513101) (lf 68727329235005) (lf 136353804124246))) (node (node (lf 9731956875) (lf 92484965266054652776169490) (lf 66526963769429) (lf 3342663)) (node (lf 100615985488019) (lf 9150449853405299277976) (lf 14967070879) (lf 117657408552976)) (node (lf 1302559) (lf 118210990497927) (lf 1135037413527748780) (lf 14362001454)) (node (lf 88859811084653856798556166) (lf 62128917192721) (lf 3227907) (lf 917605))))) (node (node (node (node (node (lf 1335431) (lf 16913309820) (lf 1335431) (lf 1335431)) (lf 1035920284480454790) (lf 14027399313) (lf 3449251)) (node (lf 10671480967) (lf 837768498751226002) (lf 123709622509769) (lf 3293521)) (node (lf 118209782210711) (lf 1414163272302936090) (lf 53332555800657) (lf 9664593936)) (node (lf 87421577519247) (lf 127008023044231) (lf 7584194665) (lf 15435874350))) (node (node (lf 11208351879) (lf 15637749897) (lf 117661972979858) (lf 3244315)) (node (lf 7674566190327676371080) (lf 1499191) (lf 1794139) (lf 3514795)) (node (lf 6789122479188201341064) (lf 106115557187757) (lf 860261) (lf 138548666662936)) (node (lf 53330676293649) (lf 15638077641) (lf 68727597867061) (lf 117660227125306))) (node (node (lf 1812045835) (lf 15906218155) (lf 16443482325) (lf 3326259)) (node (lf 14161240211) (lf 35737953558569) (lf 53332555817037) (lf 3277173)) (node (lf 14698143899) (lf 35738222010417) (lf 1108013067185963206) (lf 138549069316126)) (node (lf 106113677861009) (lf 6241755211) (lf 66528305946681) (lf 138551351017536))) (node (node (lf 11611021453) (lf 62126769446959) (lf 9076798002144061571222) (lf 3506497)) (node (lf 47830836371463) (lf 136901614297257) (lf 139103322218701) (lf 3539325)) (node (lf 14832378011) (lf 1745097) (lf 15235375275) (lf 15436374118)) (node (lf 1384611) (lf 122059750981830) (lf 139104664395965) (lf 126458467762266)))) (node (node (node (node (lf 89070240874630) (lf 16643981424) (lf 89070240874630) (lf 89070240874630)) (lf 3288670217) (lf 1008921229187940496) (lf 3383707)) (node (lf 82208726765350394861289480) (lf 7852171315) (lf 119311441666201) (lf 3490135)) (node (lf 7896026205551422750854) (lf 103366643826858) (lf 1585320401323032608) (lf 10939990040)) (node (lf 999887088878010510) (lf 5973286983) (lf 7584161841) (lf 102266795671606))) (node (node (lf 13356032135) (lf 12550774955) (lf 6241820755) (lf 3473695)) (node (lf 1812111379) (lf 1396146674501730326) (lf 1558296054712647706) (lf 3309923)) (node (lf 7969822190145161576584) (lf 139100906021045) (lf 1908965) (lf 100066161770526)) (node (lf 15100813471) (lf 8560262142083443769480) (lf 136905641074869) (lf 12483166266))) (node (node (lf 9597722763) (lf 15906349229) (lf 48934106587159) (lf 3506487)) (node (lf 10268876947) (lf 66524279136281) (lf 68725987057741) (lf 3375481)) (node (lf 14698111115) (lf 1441187618644951072) (lf 1108012517094375590) (lf 12215148598)) (node (lf 8265006124671624741008) (lf 7315628109) (lf 136905641238745) (lf 917571))) (node (node (lf 17043571204107) (lf 62126769446929) (lf 53332287348821) (lf 3195205)) (node (lf 118207768879251) (lf 136901614280857) (lf 16980353229) (lf 9663963152)) (node (lf 14832607381) (lf 1876181) (lf 15168258218) (lf 16644333688)) (node (lf 1482921) (lf 122059750949006) (lf 139104597278908) (lf 15033213024)))) (node (node (node (lf 4764803079) (lf 12416524455) (lf 6107619411) (lf 3375377)) (node (lf 79724190736521) (lf 12685058227) (lf 136903762026649) (lf 3440987)) (node (lf 84628054252200188107210760) (lf 1548349) (lf 1013431976714764448) (lf 105563317338136)) (node (lf 35736342749209) (lf 5436416009) (lf 203417436569682) (lf 119858981978166))) (node (node (lf 9740205152083657170950) (lf 4094009387) (lf 7852433429) (lf 3195173)) (node (lf 5570256915) (lf 828762948696850582) (lf 120410684874907) (lf 3211631)) (node (lf 50029859659795) (lf 12953559221) (lf 7047274595) (lf 117658348077086)) (node (lf 106113677910161) (lf 1679563) (lf 16712130791) (lf 117660629778496))) (node (node (lf 10403045515) (lf 3288719375) (lf 1540278906820018198) (lf 3506491)) (node (lf 954862087250813074) (lf 66524279021593) (lf 15101305051) (lf 3506553)) (node (lf 102815008776331) (lf 106115221553312) (lf 136904835915977) (lf 12886237248)) (node (lf 417827) (lf 15906480331) (lf 9187586568371679461560) (lf 123159664394326))) (node (node (lf 25840603750407) (lf 1466419) (lf 53332287348761) (lf 3342661)) (node (lf 100615582834823) (lf 136901614182553) (lf 15101321375) (lf 102264245534736)) (node (lf 990895282853200012) (lf 14430052551) (lf 16980484269) (lf 12482723886)) (node (lf 1368103) (lf 53331750395921) (lf 3162371) (lf 136354475212896)))) (node (node (node (lf 4765048839) (lf 11879653513) (lf 120410819158163) (lf 3375385)) (node (lf 114910844559503) (lf 16443187381) (lf 136903761928345) (lf 3375457)) (node (lf 119307817394327) (lf 68723839311925) (lf 1859683) (lf 15369175064)) (node (lf 53330676293663) (lf 14564270279) (lf 2007157) (lf 12214730806))) (node (node (lf 92919001391241) (lf 7315365933) (lf 14295916693) (lf 3309863)) (node (lf 10403111059) (lf 1107986125593821334) (lf 990912328639266970) (lf 3391859)) (node (lf 10404369013426299748362) (lf 16980123837) (lf 128108608643271) (lf 15369224222)) (node (lf 15100813465) (lf 1663115) (lf 16577781943) (lf 15369502784))) (node (node (lf 13624369291) (lf 11142049619144025096206) (lf 135804116164759) (lf 3350935)) (node (lf 47830836387863) (lf 106115288719529) (lf 14832853197) (lf 3375485)) (node (lf 120409073868939) (lf 811075) (lf 1117020815994978472) (lf 14631067738)) (node (lf 1466531) (lf 14027432077) (lf 1711436585663037532) (lf 138552827412566))) (node (node (lf 87420906365063) (lf 102816619602099) (lf 66526963769369) (lf 3162443)) (node (lf 118208171532435) (lf 1531963) (lf 1827031) (lf 119856431841296)) (node (lf 1288047087694594070) (lf 127007083520135) (lf 925799) (lf 14630469678)) (node (lf 100616656707719) (lf 12396716465226405969936) (lf 3293443) (lf 1876080))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9a6134826f0ef1 0x9a437982670df1 0x20561d2837084d3 0x205e1f8839d07d9) (w 0x1e1e40485810f0d 0x20662bf85830f11 0x1ba431447878f0e 0x198240dc6610c53)) (q (w 0x4f40bf481d8dd2 0x1d143d8819f103f 0x100c1f648218fd6 0x19a630686689047) (w 0x182c3334825869e 0xc42413c631069e 0x1b5436948298266 0xdc2416c6651057))) (q (q (w 0x1b54351482f891e 0x1442369c6d31063 0x18a434f4833833e 0x1b3a41bc183106b) (w 0x1ba434f48398dd2 0x194e37486529077 0x12e241cc8390c91 0x86c2af483d8776)) (q (w 0x21061e98814907f 0x101c1b8484387de 0x1b4c2e548458806 0x18ce3068632908f) (w 0x21261a785910a21 0x212e32186bb0c5d 0x207a426c37307e1 0x3b415d484f81d2)))) (q (q (q (w 0x214e06c82ba90a3 0x11a242ac0f1031d 0x4f40c0485781f2 0xfc242dc19f10b3) (w 0x8043cf48439086 0x66c380485d9012 0xb2c155485f833e 0x218e18e834890c3)) (q (w 0x60a414c3171051 0x1982432c19901ba 0x10e442048678ca6 0xd3440d81829083) (w 0x21ae17581f490d3 0x21b637086e30d41 0x17d2437c3350621 0x3d40c748718b7a))) (q (q (w 0x21d630786de90e7 0x1a9243bc2e5024d 0x21e633386a58d4e 0xabc303c6070c99) (w 0x1b8437186628c9b 0x52c0a7800e90f7 0x1a4e374869290fb 0x182c32b487f8d3e)) (q (w 0x195637186549103 0x1ea2440c8810d31 0x3a43ec75310fa 0x5240a6875f8ebe) (w 0x3a43ec87d02a2 0x1d5c00748838ee6 0x1d8e3b1800e8eaf 0x19da3a9c753001d))))) (q (q (q (q (w 0x221631e83630c06 0x138c443c40506e1 0x222628b851b09ce 0x221a445c38107cd) (w 0x100428c488789a6 0x126c24a837109ce 0xdc2446c4f51112 0xd52271c4e709c6)) (q (w 0x139e19e85f10496 0x12f2435c2f110d5 0x20ba447c4dd076a 0x21e41a6482f890a) (w 0x182630486429123 0x1922321c40106e1 0x20b42e548938dd2 0x225e4498660912b))) (q (q (w 0x182c3274899855e 0x227631882af1137 0x227e29885330bd5 0x18b4450c6d50d19) (w 0x1a22452c4551147 0x22a636788a78dd2 0x3a455c6070c59 0x1834322474f8e9e)) (q (w 0x137626e83708c8b 0x1e82456c2790561 0x22be3cc879508ea 0x18c2458c6e30dc1) (w 0x2074344460b8c16 0x1eec16587f68c63 0x2140c646898f32 0x201c3b9886a903b)))) (q (q (q (w 0x7d2459c3270656 0xd8a3adc7d90eb6 0x77c18747d98cda 0x14cc2f648b583ba) (w 0x22d443588b78a62 0x201c3b981f490d7 0xbac178886b0ee7 0x1e342c0881090d7)) (q (w 0x794301863c916b 0x18f6075818a8c07 0x904187415382a6 0xc3a45cc32706a2) (w 0x64245dc31100ba 0x77c15f48bd82b6 0x9e418248bf83b6 0x230e27a85f49183))) (q (q (w 0x1a2c462c6e30d29 0x232620b84ae918f 0xfbc1f3805b0111 0x229645281829197) (w 0x60a466c72d0efa 0x1d2c0074827904e 0x170445f800e8e97 0x121420e8466917f)) (q (w 0x81e0ed8206883b 0x233e29785330ba5 0x234607682830575 0xfc41d283d3081d) (w 0x11d43c548d387de 0x93c2b648d58efa 0xdac20748d78486 0xe141f748d986ce)))))) (q (q (q (q (q (w 0x2376132834e91b7 0x1af2360c6d50d81 0x6a40c546e98dd2 0x16842f148df81ea) (w 0x198c30286e111c3 0x21ec1a546058696 0x1b8c32546e18bc6 0x1af2471c6bf10f7)) (q (w 0x8941d746bd90ea 0x23961f983ee90eb 0x239e14a829b0621 0x17da474c8b10da1) (w 0x431a88eb8db6 0x168c2e548ed83ca 0x23be23f85ca8b47 0xc42478c5a10e89))) (q (q (w 0x1b8c35f48f3862e 0x23c647887468d7f 0x17de2fc85f70001 0x17cc0a381ad0319) (w 0x183c32482ac8bf3 0x23de2d0859a91eb 0x20e615788390b99 0x192447cc2790559)) (q (w 0xc741a586610c1e 0xb2416587248c1f 0x219e433830691f7 0x23f63ba82cb0ef1) (w 0x196247fc2790611 0xb3c477460d8c1a 0x78429685228cb3 0x2406043818e91df)))) (q (q (q (w 0x15ba481c3bb07e1 0xd3a482c05900b6 0xc5c2f749078596 0x17a42b449098b3e) (w 0x242e2db85228bd3 0x1372291c5bf0a45 0x137625c84d989b2 0x17ba486c4430b65)) (q (w 0x16ca487c4c30b3e 0x10f421349118532 0x245622385f09227 0x221a48bc1b90315) (w 0x21c3a5488789a2 0x17cc04388549233 0x246e2a8854a90ab 0x1c1a48ec32b0bdd))) (q (q (w 0x24863c4891f84ca 0x9a4490426784ce 0x248e16787c49243 0x2496043802b0321) (w 0xdc2493c38107e1 0x11041b8492989a6 0x210642084689257 0x24b6240848706e1)) (q (w 0xdc2497c38308d5 0x21ec34a49318932 0x176414f85b490f7 0x134449449338ba2) (w 0x24d623d85ca89a3 0x101432149378b42 0x1c3e387800e8c87 0xd8c00088eb0cd9))))) (q (q (q (q (w 0x79e0f3800e91d7 0xd541a9821d05f5 0x24e603d818c85f7 0x79249dc3270625) (w 0xe9428b4885910a 0xb24388493d8a32 0x2244286493f8eea 0x25061fe85109123)) (q (w 0x215a4a1c085031d 0x6d40a94857905e 0xeec1f3415389ee 0x251e26a85ee928b) (w 0x25262e882250ba9 0x252e3ba80730de9 0x114a4a6c5ef0f19 0x20d4286494f9146))) (q (q (w 0x254e06f817e92a3 0x45a371c6e30c55 0xab2019c03305ae 0x105c13c84af10f6) (w 0xab4455818285af 0x225644a834a92ab 0xd4a4abc15b0621 0x1b8c34a4959837a)) (q (w 0x1b6c33f83b28d2b 0x174a33fc3630cda 0x12541b846e38b6e 0x124c498495b8936) (w 0xa64151830e8927 0x257641a85109263 0xe04235495f8302 0x1324258496189fe)))) (q (q (q (w 0x17c02b83ec92c7 0x12bc43f850c92cb 0x180432f868490ff 0x6324b3c0010766) (w 0x226c3474969828e 0x1dda4b5c2ad1137 0x22ac156496d8622 0x14324b7c17f1157)) (q (w 0x60a346c68d1062 0x25c622988319146 0xd4a4aec95d02fd 0xcd43c64973867e) (w 0x13244a689758992 0x7fc17282bc929b 0x2536261894c92ef 0xd8a4bcc32912b1))) (q (q (w 0xcfc4ac46778cee 0x143441d864892f7 0x72c4464649855a 0x25f643685de9077) (w 0x1a3a4bfc1930315 0x19ac328468f8d4e 0x118c01684668ca3 0xfb401483e69303)) (q (w 0x261632882b09307 0x261e37980830e59 0x26261f389830711 0xe2627f838907d5) (w 0xae415d802b040d 0x1bcc0ce872c9317 0x263e074817e931b 0xd8c35586db0cd9))))))) (q (q (q (q (q (q (w 0x67c1aa87788cdb 0x228422949918326 0x17624cac6a31327 0x265e2ac8549042e) (w 0x153a338c67106c5 0x20fc2a74999870a 0x9c1f7483f8a8e 0x267634f850e9337)) (q (w 0xdc432183b71311 0xee426984b89313 0x19d633a8362933f 0x261a4d0c6d30b91) (w 0x1dda4c3c19f034e 0x1de24d1c13d066a 0x1a9c34c49a5869a 0x269e07482ac8d33))) (q (q (w 0x13244d4c5eb0f19 0x3a43ba49ab8986 0x1464220851a935b 0xca418849af8be6) (w 0x26ce1c084629363 0x26d615d802b0571 0xa1a4dbc2e30ba9 0x76c102428783be)) (q (w 0x16ce29985b2840b 0xa122dac5330b69 0x774119428583be 0x16c629985b08467) (w 0x157a2aec52f0ab9 0x14c42be455f8a5e 0x223e27d888e8afb 0x2482445c4ff1115)))) (q (q (q (w 0x21448c4921868a 0x2436299890c9233 0x148a485c1e11215 0x14cc488452383c2) (w 0x25862de89609223 0x15520eac1d50459 0xd6c1d9422d8a4e 0x155629585a88767)) (q (w 0x15ca13ec1d704f9 0x74c0fe45738a52 0xdd61ac837483fb 0x10720ecc1d90a41) (w 0x13fc497441d81de 0x16a628189248a43 0x20f2492c0f712ed 0x22cc435483d89f6))) (q (q (w 0x222627a888890d7 0x265a459c5010321 0xd6c4b3492f8b6e 0x17fe2ff800092cf) (w 0x2300c6010001 0x17f400045fb8bf6 0x17f631a81e48003 0x79231ac63703c9)) (q (w 0x18ec0f246378c72 0x18e6337836283cb 0x16121b1c67306c5 0x1b5431045858d6e) (w 0x186635d86188c43 0x1892311c6a70c45 0x1b6c35546258cd6 0x19ae36d86788c77))))) (q (q (q (q (w 0x17ea337c6dd0d01 0x1b7431a45fb8dba 0x18e636e86388c6b 0x2339c6cd0d59) (w 0x1b3433840018d9a 0x18de35c86368ce3 0x184a1b1c6b906c5 0x1a7434346138d3a)) (q (w 0x17fe34e85fe8cf3 0x190233ac69d0ce9 0x197c32346418cbe 0x180632f86008c8f) (w 0x3a0edc1db001d 0x78400741eb83d6 0x7460e8800e83c3 0x3a0eec1dd001d))) (q (q (w 0x7a400741df83be 0x197e3ac800e83d3 0x3a340c72b001d 0x1dac00746878ece) (w 0x1a9e3b7800e8d3b 0x7d2007c6f1001d 0x2c0fa4007800e 0x3600681f48017)) (q (w 0x766292835f03b1 0x19d20fac43d1221 0xf9a1afc47908e2 0x1c0ef452586e6) (w 0xb541a746ab8016 0x1ade34a81808d5b 0x114a35cc96b08a5 0x79235dc5cb1152)))) (q (q (q (w 0x60439646cd86be 0x1b6e19086028dab 0x109236ec33b06a9 0xa8406b44258186) (w 0x62c0b981770176 0x102c0e185188177 0x20b42e642a189d2 0x1c3a5440b869e)) (q (w 0x264a378c00b001a 0x17c2395c62d08f6 0x3a441347598656 0x165c35e85de8ecf) (w 0x1dae334834a8d7b 0x1dbe25788c708a5 0x1e14416c4e506e1 0x1aee07086ba9223))) (q (q (w 0x13d44bbc5b70be9 0x1a5425749938f0e 0x114c318834e932f 0x1cb423d82d501be) (w 0x6bc13487790e22 0x64c0e181c5037e 0x17bc22581749373 0x17ba4ddc1331346)) (q (w 0x91c2be49bd866a 0x27062b4856f137f 0x1e1a395c0df0e55 0x27163be89c38b7a) (w 0x26e24e3c0e108a5 0x145c4e28789082e 0x1e2c48888c30be6 0x214e13b8852938b)))))) (q (q (q (q (q (w 0x1dd235dc2cf0d75 0x1aec3c389c98b7e 0x38413c86b89397 0x1e1c2df8775059e) (w 0x16843c6832b0eee 0xd2235cc4171396 0x38413484530c62 0xb542df87750812)) (q (w 0xc5c35c87790f0e 0x272c2d0878d0bde 0x1e2c48888c3135e 0x1c44221846d0f12) (w 0x12043be8417092a 0xd263c28371138a 0x114c3c380e11391 0x105c4dc8348892b))) (q (q (w 0x1e244e284810efa 0xd263c5878506e2 0x11ec06f819512e1 0xd2c48485ca8c63) (w 0x1a4445386690d9e 0x26be2df85f48d73 0x27162b986750d69 0x14e42cb49c9847e)) (q (w 0x273e03f818e939b 0x119c4c080bf0e95 0x12e425d805f1386 0x13c43c283710836) (w 0x10444dc441b9222 0x145c20d877d107a 0x106e3c484f11222 0x12dc4b289830e95)))) (q (q (q (w 0x1dfc20d878a896f 0x10e441e441b8692 0xd243bf841b12cb 0xd26488878506e2) (w 0x1d2a20dc1b510e5 0x1df2439c15902aa 0xa6c3784911882e 0x17542f585ef0aee)) (q (w 0x26063c285ab1292 0x1e1a4dcc13302fd 0x264c1a449d18b6e 0x264e1dd89c08693) (w 0x17524e0c133131d 0x16844d449d38b3e 0x1ab438849a98b3e 0x7140df877904d2))) (q (q (w 0xa8c2d946ad8326 0x1ab60e186ac93ab 0x17c24ebc02908d5 0xd4a2f5c5eb13aa) (w 0x1de4388833f05c2 0x1bc24eac19f0332 0x25d42f846f18f0a 0x84c11649758986)) (q (w 0x13b427783708427 0x1de419f8354845b 0x118c061842893b3 0x19b40ec49db88d2) (w 0x277619f87788cdb 0x1bc24eac19313a9 0x278617889df85d6 0x1de24f1c0f508d1))))) (q (q (q (q (w 0x80415e49e5869e 0x1c4406f872c93cf 0x27a61a98959035a 0x84e2e482130b95) (w 0x16c03f80c30e95 0x63425d84bd0316 0x27ae13986f080b7 0xd0437849ed8672)) (q (w 0x27c62df82ba93df 0x166c13b82a90eea 0x27a2154c2c101b2 0x53c3a549e9867e) (w 0x13e425c84bd0842 0x178411d834c93e7 0xf6405349f58642 0xaa6154845293ef))) (q (q (w 0x1432436c86d0a19 0xa6437849f990f2 0x57c1e084be93f7 0x27f6075874a82bf) (w 0x15224ffc63f03f9 0x27fa1d0c54f0742 0x26542864a018bfe 0x16f41c38468932b)) (q (w 0xc4c14b8284870f 0xc4a502c3151407 0x109a503c231029a 0x267c504c4bd018e) (w 0x13c41b584d30772 0xd4c0b781308773 0x134e117831282df 0x136c1b8499f864e)))) (q (q (q (w 0xf844df44df89be 0x11a21f0c5690ade 0xb8c1a849bf86fa 0x51c0d5805a9417) (w 0xa54143405b89fa 0x80c506c2bf057a 0x11b42ea4a0f8206 0x123424183709423)) (q (w 0x15e402e82328907 0x151a246c5690ade 0x9e43bb45798aae 0x127c24b83709427) (w 0x285e06f895c942b 0x27aa50cc2990b69 0x25641ab833b066e 0xf6c40a49eb85ea))) (q (q (w 0x155c49948158882 0x282650484b89437 0xd3250ec31d0695 0xccc2f84a1f863a) (w 0xcbc2f74a218aee 0x314142432f8b5a 0x28961878a238626 0x24ce1b383a71265)) (q (w 0xafa50dc5b71435 0x9fc1884a278506 0xa8c2da4a29865a 0x15dc1a185f09457) (w 0x1bc428f892e945b 0x24be2cf85ad0b2e 0x27be2f7894913dd 0x16dc2ac82e70bb1)))))))) (q (q (q (q (q (q (q (w 0x28c601f812e945f 0xd22519c5ad0de1 0x1bc251ac36706d6 0x28b251bc3410686) (w 0x28dc2f74a398986 0x21e42884a3b8986 0xf6e1ed8370947b 0xd4251fc0670149)) (q (w 0xec42924a41864e 0x290e02c82328a4b 0x29161db888b0f0d 0x291e04181ab0319) (w 0x4cc09e8a498e5a 0x114429284ac9497 0x2822292c8a70d26 0x29364c983e106d6))) (q (q (w 0x632527c3810a8d 0x1bcc0a38a518106 0x64c0cc81a30e5a 0x29564e885f494a7) (w 0x295e03689190da9 0xdd252cc3b51411 0x18044b3867d06c2 0x7402580b38166)) (q (w 0x114c22884ad095e 0x4cc43986d486c3 0x1b422884110982 0xf9c1f6898306e6) (w 0x21ce12382328dab 0x1d2a4b3c4ed1301 0x155252dc08100fa 0x29762cb859d051e)))) (q (q (q (w 0x1af252fc5ab06e1 0x16241fc86710b4a 0x19bc339858503b2 0xf1402583b30d06) (w 0x1dec3c184ad095e 0xb0417a89e48b0b 0x16442ef859f0baa 0x15dc2f645a58b12)) (q (w 0x1abc0ec8a5c8cdf 0x19ce1b186750d8e 0x1144229801d0165 0x19c0b840b38096) (w 0xbbc37880d50376 0x167c18b85d51292 0xdc420785df0bca 0x19fc38883c30792))) (q (q (w 0x2cc239846f08ee 0x12b425781330096 0x1a8445386931162 0x1dec3c187850d3e) (w 0x14d420b87810e92 0x10f441e40b38f1a 0x11dc4e343c9888e 0x1abe1b58a588d07)) (q (w 0x295a35ec3bb1499 0x137c25e46c78266 0x1cb4270805a9293 0x271e0d3819f0de6) (w 0xdd2075c0eb1231 0x762298451003a 0x16842e485870bbd 0xdc42ba85ea8b0f))))) (q (q (q (q (w 0xd8620b836093cb 0xf9a4b2c44112c9 0x128440a8a4d86f2 0x29661dd89651412) (w 0x1a8c458882b0b0d 0x2132530c50b0d42 0x31c46c845114b6 0x20f425e89e50822)) (q (w 0x298e1dd878509b2 0x29962e6858f069d 0x20f425e84210d8d 0x31c25b46c78776) (w 0x12de1dd883d097a 0x31c2288a571099 0x20f425e84110266 0x1b4c286484d8776))) (q (q (w 0x295e31c867a8da7 0x27b219cc3390de1 0x27b61ab835304e2 0x17d219cc33d0671) (w 0x71c4f649c39386 0xce433786f093db 0x27b419cc2f105d6 0x177c47485c894cf)) (q (w 0x168453085890b1a 0x1a94529850c91d3 0x196420b86d70efe 0x4cc0c04a619396) (w 0x6cc2608a698e5a 0xfc40b7841100da 0x298c1bc83a90552 0xeec16086d5109a)))) (q (q (q (w 0x29ae0c989728553 0xb0447e8a590552 0x20ac1b085cb0efe 0x18cc45386930dd2) (w 0x1e14354869f0d46 0x1e342bf87490ef6 0x1dd4530871111d2 0x23543c487870b7e)) (q (w 0x1e2c2fa89c30efa 0x1362154c78114aa 0xeec25b83e706f2 0x229c34983610efe) (w 0xfcc2c685c90d9e 0x1dec3c282a90a16 0x1e342bf87870e92 0x23543c4877d11d2))) (q (q (w 0x1e0452a878b1386 0x13662ca82ac8553 0x194407082cf0d06 0x1a0e34f88a70d52) (w 0x1cb4530c0e90305 0xfc40b7806d0366 0x213453183790752 0x29ac0b7c3bb0daa)) (q (w 0x1dd43c582c111fa 0xce40b746d58b7e 0x17ba0b7c34f0ef2 0x1de219cc4e1067e) (w 0x163c0b78339138e 0x1a0c38886d50b9a 0x20ac1b0877f14b2 0x19a431988a70d26)))))) (q (q (q (q (q (w 0x1e14354869f0d46 0x1df43c587490ef6 0x1e0452a89c311aa 0x16fc3ba87890afe) (w 0x5be2cf85f50f0e 0x1b3c19cc4170a49 0xb3c52985cd0efe 0x21540a189fc8a4b)) (q (w 0x261c396818f031a 0x1c445338779033e 0xff42c686f30a4a 0x1434285819307e6) (w 0x1e34154859f02de 0x1e1c2df877511d2 0x1df42fa878b0f12 0x1e0452a89c311aa))) (q (q (w 0xb044f688fc82df 0x142e4f089ec8553 0x24aa292c29f0b65 0x27544d6468387aa) (w 0x64c06c818f0e5a 0x26b6319881e8dab 0x1d2c4e3c3bf07d9 0xedc41149d594b6)) (q (w 0x27861db83e69047 0x632412c8250d51 0x1c424f6c3f100be 0xaa63ba82cf0552) (w 0xd824fec37308a9 0x143434f88a70d26 0x16962d2850e86c3 0x1a4c33486a10dbe)))) (q (q (q (w 0x2956256869b118a 0x15a415c824713f5 0x17cc29f85430ade 0x147c2b885688a87) (w 0x1ba445885970bbe 0x12ba2b8c69f0d42 0xfd433f804b0d6e 0xfac03685710a1e)) (q (w 0x17542ec859f0a86 0x1cb43c18a2f05d2 0xec423784730a06 0x235423b871114aa) (w 0x1d2429a836108da 0x13fc3be84170ef6 0x150e2f984fb0efe 0x19a445886a30b49))) (q (q (w 0x15c6348868b1142 0x231434f85850a1d 0x1b40c1862b0c52 0x15c422b837307d6) (w 0xec42a1877501d2 0x235423b871114aa 0x1dec29a836108da 0x140c39685f30e92)) (q (w 0x1df427d877f082e 0x4ec33f454389fe 0x143c49980b28ae3 0xd841f9846d11aa) (w 0x1e143c3857f0a86 0x17cc3c087490ef6 0x1df43c684fb0efe 0x2ce3c4816f09fe))))) (q (q (q (q (w 0x150e3c588d511d1 0x1c4437989eb0ef1 0x64c0cc819d033e 0x1e043c485430166) (w 0x5bc281872d09fe 0xf142b840b38f1a 0x277a2a1c4ad095e 0x26441a9827304e2)) (q (w 0x1bcc0cc87110326 0x15c60cf8779033a 0x17422c2c57f06c1 0x8bc1b8892f0aae) (w 0x1ddc1e1831312ce 0x4cc4d1813d0ce6 0x1ba425787870afe 0x1dec3c187850d26))) (q (q (w 0x16962e287890bb6 0x1a5c360857f0ce5 0x1a7c28783f50a86 0x11b4239846f0b4a) (w 0x1d243bd87830b0a 0x17143c484170bb6 0xfd446a858487eb 0x1df43a4877b0f12)) (q (w 0x140c39684ff0be6 0x25b21fac4fb0efe 0x150e09989a3027a 0x2cc0b783f50f01) (w 0x67c4ee857087eb 0x1cb405983f50ae3 0x2ce3c0816f0a06 0x23920b7c4750a21)))) (q (q (q (w 0x18cc36343f586e6 0x14441c186a907e2 0x12dc1dd83f313e6 0x13243bf84fb0986) (w 0x264a2c2c7810166 0x941c388ef091a 0x27cc0a8838307e2 0xe1e27d83bb097a)) (q (w 0x1dfc261858508da 0x1e04059878d0992 0x296c1c283f0891b 0x31c0a788d90e96) (w 0x1af425e8a0911de 0x13ec25b883d0776 0x1dfc261848d0b0b 0x1e343c080b30992))) (q (q (w 0x18cc453884c891b 0x1e0428886a90d3e 0x2cc26184b707e6 0x80c4cc45a589f6) (w 0x80c1c2854c8d6f 0x1b1e21c84288d7b 0x16f43a4c4ff0be9 0x1dd414185428e97)) (q (w 0x60442c88650eee 0x11a406189b28a87 0x20f61c085bd09fe 0x1532426c74b0ef9) (w 0x2fc4b048e5842a 0x6ec0ba48e9818e 0x60438889a3019e 0x1b4041872d0a86))))))) (q (q (q (q (q (q (w 0x15ac1df82328a87 0x21343c342338ad2 0x15642e78a3a909b 0x24fc3b586c48b9f) (w 0x167c10087790b2e 0x26ac18b8a37067e 0x153428f85610be2 0x1e1450a85cf0a8e)) (q (w 0x15322e7c5b70986 0x155c1d786f10432 0x259c4f783710b5a 0x1e142db8a390b9e) (w 0x292c134476b8986 0x19a4349834d0966 0x24be3bc86a90d3e 0x229c2cf86cf0b91))) (q (q (w 0x154410d801d1476 0x1f642a785470cd6 0x27942f5838b0ac2 0x130c3bd87830f0a) (w 0x14d420b84c5098e 0x163c2e445eb8f16 0x1afc33486d1069a 0xcfc2cb87790d8a)) (q (w 0x15842f889a9062e 0x17ac1b3883f0a3e 0x1e0405984c30f0a 0x12343bf884d082e) (w 0x1bca2b0c78b0f12 0xb2c05a827d1496 0x12cc2ce894105a2 0x231435f86a31092)))) (q (q (q (w 0x1a4434588a10cd2 0x18ec33581d9003a 0x1e0c33b87d90c8e 0x158213ec4170ef6) (w 0x105c1f383b70ed6 0x2cc246877f109a 0xfe4288458f8f02 0x1ddc3bc892f04fa)) (q (w 0x17bc4a68317067e 0x2cc26284c70986 0x17ae24684170f02 0xfe42a989a10a21) (w 0xbc414f86f08c8f 0x9f43bc833f12b2 0x167c4e587110c8e 0x1e2c2c78a390bd6))) (q (q (w 0xf9c1d883b70ed6 0x2cc26284c7091a 0x1dfc42684170f02 0x15b213ec7890a6a) (w 0x163e51c89751486 0x26042228a6902e5 0xdc404e80990106 0x1b42c78575081e)) (q (w 0x1e04261878507e2 0x173c4b38370813b 0x19cc1c5809d07a6 0x1e0c3c285c50b6e) (w 0x131c24685db0ef6 0x14d43c080b3098a 0x20c5348542813b 0x722a1c06d14b6))))) (q (q (q (q (w 0x15822c7c7d90cd6 0x27a41f888fd0b7e 0x1e144f288d90a86 0xe2c229848d0986) (w 0x163c2a985cd0582 0x131c2628535114e 0x1e243c1877b0166 0x1a7c374809d0f16)) (q (w 0x213420b86a90c66 0x1444351882b0efe 0x2763c0827d07e6 0x17bc18b833f1349) (w 0x19cc2e4827d8b3e 0x14441fc858d0b22 0x19a435f86a30d9e 0x1a4434588a1114e))) (q (q (w 0x1e0c04e837308a2 0x131c2ed84c30ef6 0x105c3c080b3098a 0x14d4246877f109a) (w 0x1a3c361409d8f12 0x150e339858f0717 0x9dc51d859f0b35 0xba415e82bb0402)) (q (w 0x37c07487110eea 0x229c374845301b2 0x150c1fc85110d3e 0x176c3bd87830b8a) (w 0x14d420b84c5098e 0xb044f38a3a8a87 0x191c3ba85cd0b3e 0x163c06c80e90722)))) (q (q (q (w 0x229c415845308a2 0x1dec3c1869f0d46 0xe4629a84c5098e 0x1afc2cb859104f9) (w 0x1a4434581d90cd2 0xfe43ec858f0c76 0x150c3c583910a22 0x2742f985030e5a)) (q (w 0x130c3bd87830f12 0x1e0405984c5098e 0x12343bf884d082e 0x176204ec7870a6a) (w 0x9f62db855905ee 0x9f451c8a331475 0x11dc38887870166 0x113404e846d11aa))) (q (q (w 0x2762468781109a 0x11b446a85b71301 0x1e041dd85a51412 0x27427d80b30986) (w 0x2763a5877d091a 0x17d21c8c3790af1 0x2743c343f989f6 0x12361f9895c813b)) (q (w 0x1dfc27d84c3096d 0x1e343c080b30992 0x16144b283868a87 0x17e4075818a870f) (w 0x1de439685f5028e 0x1c440c981a7033a 0xdc2075c4fb14a6 0x150c2018407070e)))))) (q (q (q (q (q (w 0x130c3c280eb0de6 0x1e34264877f013a 0x26321c3c7810166 0x114a2a1ca5b1232) (w 0x1df436a8553882e 0xe0448884b28ac3 0x15e61f683ef0762 0x150c1f7838513a9)) (q (w 0x29222a1c781013a 0x23142bc81331376 0xdc420b84510d16 0xdcc1c083790efa) (w 0x1e141f683ef076e 0xbac48645798326 0x25c0948127142a 0x33c0ba817b017e))) (q (q (w 0x17c42f787110aea 0x1de4396833f0332 0x150c2bc89870106 0x14240c984c30f0a) (w 0x2cc3bf8387013a 0xbc413a40978f02 0x139c19f895906aa 0x68c0d387110ef2)) (q (w 0x64c26180970de6 0x1e040598387013a 0x140c2b8872c812f 0x261c04f89d88a87) (w 0x17d42de8560813f 0x15c641789e28ac3 0x167c156894d1425 0x1b3c15485cb0daa)))) (q (q (q (w 0x1e2c3be87750ca2 0x16f42df8691114e 0x14242fa856112ee 0x2741c380b30a86) (w 0x2740c9809f0f02 0x62204fc781070e 0x27c04b42a98282 0x2741c3877f0a86)) (q (w 0x16dc292409f8f02 0xcfc2fa85ef12b2 0x68c0d387110ef2 0x25c04f86f311b2) (w 0xe1c05985430986 0x142a04bc781013a 0x105c228409f89ce 0x25e04b878689cf))) (q (q (w 0x1cb40cf809f0ef1 0x294c388819300b6 0x2741c3809709f6 0x16e3c080b30986) (w 0x25c02d80eb0de5 0x12b202dc09d0f02 0x60c31588c5082e 0x25e3be872d01be)) (q (w 0xce436786df0b0d 0x16c51a864309ea 0x1df43bf87890f0a 0x24b426184d70f16) (w 0xa8428c846d0926 0x28d432184f50a36 0x16c0e1878d0f0a 0x27e2d08894813b))))) (q (q (q (q (w 0xfbc1cf83b70691 0x28d432184f507da 0x25c2059c78500b6 0x24b2075c0df082e) (w 0x190c075877d148a 0x11b43c2805b146a 0x1c443bf80b300da 0x37c1b988cc8673)) (q (w 0x12241da877d07ce 0x11b427a87850926 0x1ab43c443878e5a 0x16842e586d90cd2) (w 0x11b41c3878b05aa 0x1de40d781930a2a 0x14640df8711038a 0x13d43c28a350c86))) (q (q (w 0x1cb419c80b300da 0x14640c981af037e 0x28d432184f50a2a 0x2ce3c6878500b6) (w 0x1aea07ec0fd0315 0x3f43ba85a1082e 0x25c19cc9190282 0x11b43c6877f0986)) (q (w 0x1df44ad87110f16 0x1b426b8493125a 0xe7c1f383b107de 0x2cc27483490a36) (w 0x16c51a864309ea 0xce439640978f0a 0x1df41f78097032a 0x24b41cf878b0e22)))) (q (q (q (w 0x146c236849312b6 0x1e1451a864309ea 0xd2404e86f30f1a 0x2cc26b877f09d2) (w 0x231c22b409780b6 0xe1e20b8339895a 0xdcc1bb877d01be 0x13d41f683ef0762)) (q (w 0xd243c28a350c86 0x11921dac71100b6 0x232c00280250852 0x286c3c3450986ee) (w 0x1df420b86310f16 0x28d432184f50a12 0x1dfc379878500b6 0x1c441da806d0e5a))) (q (q (w 0x144c0d781bf0e5a 0x135c1a4877f012e 0x16c05984c309d2 0x22041834097813a) (w 0x2ce06f8182813b 0x28d427a89771311 0x1264244805b0f0a 0x138c4f2434980b6)) (q (w 0x125624a85f4876b 0x7143bc82d50d72 0x11b404b85190326 0x126c38883490f16) (w 0x13d4243877d082e 0x1e1402d8a350c86 0x1a5c45084948933 0xec424c84c3095a))))))))) (q (q (q (q (q (q (q (q (w 0x1df438883e7082e 0xed4243849b073e 0x1e1451a864309ea 0xd24236805b012e) (w 0x13ac28a43498efe 0x1e1451a86430692 0xd2604b805b09ea 0x25c1a484d5096d)) (q (w 0x13d43c28a350c86 0x16b42f7405b80b6 0xd2606e8954812f 0x176224ac4010925) (w 0x265c4c7449985e6 0x110c2da44b7882e 0x138e2dd85f48887 0x63a284c0f3031d))) (q (q (w 0xf64035450b8106 0x150e2dd85d88a4b 0x158601580c303b5 0x11a22bcc38308d1) (w 0x105c43f45858916 0x163e16a87a08b0f 0xc522d2c6a51281 0xc7c1a545cf8462)) (q (w 0x98c2fe45eb85a2 0x219c50f45f984c2 0x4ec2ff4647863a 0x13a44164673826e) (w 0x792368c5150d5b 0x1d3a130c26104c6 0x98e3ce800d0016 0x251236ac1510625)))) (q (q (q (w 0x1c13146f189f6 0x1c4627d879684c7 0x1dd43a5c5810f3d 0x1a7c45384e68e9f) (w 0x1dd622089288ed7 0x31e25e80c70971 0x27a25cc0df1149 0x10e42124777863a)) (q (w 0x98e3ce8262884b 0xd5a3bfc4090a31 0xd4a3c1c27305e2 0x1e2619b878585d6) (w 0x256a36ec2710db9 0x1184086478b8542 0x1a7c2864461805a 0x5d4126806a8f3b))) (q (q (w 0x229c2a9424d82e6 0xbc4131482d8d3e 0xde41b8483f85d6 0x1ba42ce4849911e) (w 0xe0c04083e8909b 0x219e14c828487d3 0x2206231856108d1 0x153c2a881f71071)) (q (w 0x940ef48398a8e 0x22641a7488f8182 0x22663638468912b 0xf6a452c1050ec5) (w 0xf6e26084bd0876 0x2252420c84107dd 0x2144f648958592 0x153c10d8204918f))))) (q (q (q (q (w 0x9e415545478a8e 0x23360d2871a8557 0xe0c290843908d1 0x15bc439856891ab) (w 0x23f607f818a90e7 0x243638c80ff0e1d 0xf6a488c3810a9d 0xe761f883ed073a)) (q (w 0x15ba494c3810a8d 0xa1c15d492f8776 0x226644c846a9267 0x200a49fc2790b35) (w 0x293c3fd4945919e 0x25824a6c52d0a5e 0x21061c089271082 0x15f22f3c5e71455))) (q (q (w 0x10ec213424f849e 0x240864967897a 0x259c260410d8006 0x25b6272864292cf) (w 0x22124bac08711b5 0x15ec2f849818642 0x261e142830e8af7 0x15ba4c4c1430319)) (q (w 0x114a1ebc56b07ae 0x67437c498d81d2 0x25524c8c7bb0e66 0x93c189499981d2) (w 0x1d4a127c3d70ad6 0x1d4e3d6800b000e 0x1d4a4d0c15b0629 0x140c4804753801a)))) (q (q (q (w 0x1c00586809347 0x269639f800d0e7e 0x26a62f684470b65 0x343ab49ab8be2) (w 0x26ee3df80070016 0xc42369c6d30b95 0x13024e5c3150486 0xe1401849d58192)) (q (w 0x277614d830e93b3 0xccc2bb89a91441 0x6c60d889ce9353 0x16ca4efc3331449) (w 0xf409445b3922a 0x245614a89dc807b 0x23222d8c5b30b61 0x11fc38d45b3918a))) (q (q (w 0x50447e49dd8fd6 0x1ec03f88be91fb 0xa444c48bf820e 0x278e2d0870a9133) (w 0x55c0c680590625 0x634447831080b3 0x1a363468552911f 0x1aa02cc059111d)) (q (w 0xf8e0b8817507c6 0x1cb2447c2f306ad 0x279610187410b06 0xa8c498805d0621) (w 0x10409442a38532 0x279e19a86d49263 0x16124f4c32b06a1 0xbcc4f4458589e6)))))) (q (q (q (q (q (w 0x27b6264873893d7 0x11ec35d49ef8a1a 0x17e02f81608d77 0x11b423a85d90e89) (w 0x27ee1d3855e93e7 0x282623a847b0e39 0x282439284770fed 0x1f5c23f87189413)) (q (w 0x286e20b84b29427 0x28265048a130fb9 0xaf415c80c1050d 0xcec19b89a49427) (w 0x1441f2806a943f 0x1460ba817b0be2 0xf9617982ed1349 0x105c2a9838b0b39))) (q (q (w 0x11b42ec8a088717 0x14bc25185d09457 0x28be1b4853306de 0xd4a320c6410d09) (w 0x10a342c2f50652 0x69c39d43a38746 0xdc242fc85f0dda 0x120432145af8b5e)) (q (w 0x24b428d4a338a32 0xbbc0698130946b 0x121c3ba4a37942a 0x161e23685868eeb) (w 0x148a485c52d1215 0x116421245238a5a 0x179e22385e6884b 0xe4202ac0550a49)))) (q (q (q (w 0x13fc49343918b6e 0x20fe170883e8a4b 0x1e2242fc85f1321 0x71c3c14789837a) (w 0x1e0e2818974838f 0x26ca342c1bd0d09 0x140420d492789fe 0x25d62818a468837)) (q (w 0xfa24b4c4fd12d1 0x3435543e989fe 0x235627f88d48d57 0x6c24c8c5bb136d) (w 0x140c46341b181e2 0x26a60f889a8918f 0x19fa4d9c005141d 0x14042b8467f86b6))) (q (q (w 0x210627f88408ae3 0xe720f9c1f3146d 0x16f4493439d89f6 0x24462de8910924f) (w 0x24a24d9c5bf1365 0x185403c49298b7a 0x1eb43a949b78002 0x1eb601289d68ea7)) (q (w 0xcdc068814107c5 0xeec1ce40d18012 0xa5c4f8820687c7 0x50407e49d783de) (w 0x15241d0855e93e3 0x157e27b89168743 0x284a48bc0f30315 0x6b44b94a0f8402))))) (q (q (q (q (w 0x28de10a8a1292e7 0x15f251dca1f06a5 0x1a9a1ebc56b07ae 0x200c003800b001a) (w 0x28360818a0c8afb 0x290e3f085530fad 0xc42278c4f10979 0x91c1874a45817e)) (q (w 0x2926274892c948f 0x201a525c02d0215 0x220a527c8030b42 0x2c00686a70b42) (w 0x782527ca4f000e 0x14b4003800b001a 0x294e13f86aa8a5b 0x204252ac00d03b5))) (q (q (w 0x18dc32d4a598b42 0x196e06f85528c6f 0x27560ae89d50621 0x12f2531c4fb0981) (w 0xefc2b74a6782a2 0xc4c1988a5294d3 0x9cc5294a6b862a 0xb415e4a6d84e2)) (q (w 0x11ac1cf892a94df 0x11ec2a9446788ce 0x246e1b9891a88d7 0x24ae01380250579) (w 0xe9e1d383a50bb1 0x294a538c27f0b69 0x16fc15d82bd0402 0x1b8c22185d894e7)))) (q (q (q (w 0x29d617985b70ab2 0x29de16e82e70a59 0x243622681051219 0x1c7c005800d0e1d) (w 0x2212387c71f000e 0x8f4108839908de 0xd3c419850f07a2 0x1a7c0488093069a)) (q (w 0x18bc31486190cc2 0x3400381dc8127 0xaec14d82170423 0xc3a1ccc5f3057e) (w 0x160c3434a798656 0x29f619585ec94f7 0x1c6607480dd0e31 0x1d8a53fc5830fcd))) (q (q (w 0x2a06005800d000e 0x1c5439880df0f4d 0x1c4c06f87949507 0x66438047198e32) (w 0x1fc45404795832a 0x3400386869503 0xaba3fdc7fb0016 0x156424c4a8581d2)) (q (w 0x2a1e2c087f48933 0x195447f4a898f02 0x994039882691ff 0x2a360dd87011517) (w 0x284249fc417127d 0x28462f1850d0b3e 0x26e1d4809b0085 0x14ce299852f0ba1))))))) (q (q (q (q (q (q (w 0x99e13382690f85 0x12c2134c27106a9 0x1cc0c0409d813a 0x19d22e8c13d0963) (w 0xc7c36d4a8f899a 0x16602c818a8db7 0x2a4626784cd0ced 0xaf2547c4cf151d)) (q (w 0x25d2549c20301ee 0x50431e4a95828a 0x2a5e04088da8c7b 0x31a54cc4c90a1d) (w 0x50c49c4a9b8776 0x260e1dd89829273 0xca40a281ad00b1 0xe4c11d89c4953b))) (q (q (w 0x14342f2842d078a 0x1a9436f84af0a1e 0x27432b86530d32 0x132409e8647060e) (w 0x175204ec19f063a 0x162c4e2442d893a 0x13d4204851a8b17 0x13d43c5c78b0caf)) (q (w 0x2a862818976953f 0xf8a551c33b0eb5 0xcdc5514aa580da 0x2a661fe8a989547) (w 0x1452553c40112b5 0x10c42aa45158c86 0x155607889a28863 0x1df4554c5810fb5)))) (q (q (q (w 0x2aae31988588efb 0x178a556c2ed06a5 0x124c28d4aaf8992 0x139627284e90c86) (w 0x146428d84e90925 0x2ace31d81d89563 0x10c42ce4ab58bfa 0x18ec36581d90b32)) (q (w 0xb1c16185fd0c06 0x1dc03a85fe8863 0x2ade38c87368d97 0xe7255cc1cd0efd) (w 0x24162b7890500ba 0x194c40f88530609 0x4f41a686610c52 0xa7c14d85ec90a7))) (q (q (w 0x155c24f85429577 0x124c28b4abd85d2 0x2b06165834a957f 0x1faa561c0e90aa5) (w 0x27a562c8130992 0x4b2563c311062e 0x13ec3f54ac98046 0x18a434f850d0992)) (q (w 0x204c3d0874514c2 0x2b3626489509597 0x9ac0f24acf94c2 0xd2c1a682c3058e) (w 0x180c136809295a3 0x2a3c5688321063e 0x1a7c330850f1522 0xd82569ca610c52))))) (q (q (q (q (w 0x2b5e2648ad58b06 0x2b663a687930f2e 0x18a43528a6113dd 0x241a4f7c6610cce) (w 0x2b3c3dc490784ca 0x27be4f789070e66 0x13ec397807315b2 0x13244fc8906959f)) (q (w 0x27bc03987390e66 0x27e656789ef89f6 0x99416580730ecd 0x1f1c3d187470ecf) (w 0x1cc56549f993f2 0x26024fcc9f90e8a 0x21a41fb82c3058e 0x26060748ad3104e))) (q (q (w 0x204c3a2826500e6 0x1f44400876d0f8a 0x11d4239846f115e 0x64c226805b13f2) (w 0x105c2cd4acf8352 0x2b6633981e495a7 0x1fa256dc98f058e 0x14344a08add8992)) (q (w 0x8a40fb825e95bf 0x4cc06c8313057a 0xd340c08183062e 0x17cc33486450c66) (w 0x8a43548ade8453 0x16a322c05b04ca 0x1ce42648ad595aa 0x16a570c7290e6a)))) (q (q (q (w 0x2b843228ae380e6 0x1d5456a464589f6 0x2b563dc84c90f6a 0x2b523bcc0730ef1) (w 0x2042322c64509f6 0x8a43548ad59282 0x1d1c02d807304ca 0x2322322c6450f8e)) (q (w 0x13ec56f4ae58266 0x1ca456b873895bf 0x12c33f4ae78e6a 0xfdc20b84ad095e) (w 0x11cc3f584c90a1e 0x1a6c23a880108de 0x8a427d804b8d52 0x1d1402d826500e6))) (q (q (w 0x11d43e2881308ea 0x64c0d48acf0c8a 0xd2c2ee850c8c8b 0x198434f8ae98b96) (w 0x2bae31686291056 0x1a9433086cf15d1 0x2b1a574c64f1126 0x263c156813304ee)) (q (w 0x2ba40d486ed01d2 0x64c37a82cb15d6 0x2ba623a86f90e16 0x1bbc37d8ad70dfd) (w 0x64c37984fb15af 0x1c2c384847515d7 0x2ba438446458c8a 0x1fa2567cacf15d3)))))) (q (q (q (q (q (w 0x2b7a576c5f307f2 0x9941a786670d4a 0x2b7e160819300b6 0x1c00581db057d) (w 0x2bbe2f98a53001a 0xd3c40885a50ccd 0x11d456f805b04ca 0x5e22d2c2c10326)) (q (w 0x2bc65358adf848a 0x198431481810266 0x16c1328073069e 0x200c3a2857d0662) (w 0x200e16081930b4a 0x1ee2578c33115e1 0x4cc0a88181159a 0x11d402d807315e2))) (q (q (w 0x1ccc3e387c51376 0x140c0c988030f7e 0x2b3c16d82e50242 0x2b5c37948038c8a) (w 0x2bbc23a8af102a2 0x200c382870b0e12 0x48456782e505b6 0x4760c98645023a)) (q (w 0x4fa379c4fb0f71 0x1792401c0010c4e 0xb0c1308675079a 0x17961178a5284c3) (w 0x2ad2567c2470625 0x6ec08e45378a6e 0xc8413688ec823b 0xd2c1a785eb016e)))) (q (q (q (w 0x1a3c330898f131a 0x224c03780710c16 0x9dc15689990c9e 0x1f2c3b087ef158e) (w 0x181255ac73b01d2 0x1fe43fb8311062e 0x9b456c87e08c0b 0xd3c2f584fb0642)) (q (w 0x182c330898f0696 0x2664327889300e2 0x1f2c3b087ef055a 0x1f82563c73b01d2) (w 0x180427d86770996 0x263c0378071016a 0xd2c330862914c2 0x11e41888605062e))) (q (q (w 0x1d843f78ab508e2 0x2b1c13b873b0f96 0x16a238c7f70ff2 0x263c3148661120e) (w 0x1e6434484710266 0x11c63dd873b0fee 0x249446882310ec5 0xcb41988a8105ca)) (q (w 0x132e2f983150622 0x166c20b84fb0fc1 0xda55ac6e90c0b 0x11c0478091072e) (w 0x60c07380e30bfe 0x2b8c023c6130302 0x246190834703ca 0x2ad430b86df11c2))))) (q (q (q (q (w 0x1f2c3b087ef0222 0xb4426585a104ee 0x2ad436748e185a6 0xd342c987f48d9f) (w 0x1b7c33087bb0bc2 0x2ad430b80910b27 0x1f2c3b087ef0222 0x1cec26585a104ee)) (q (w 0x1eec16982d10e02 0xc8429b40918fee 0x18a435f85930b32 0xb4416980910c56) (w 0x1fbc36785cb0b92 0x132c2d082770ec2 0x1b32048c7f70f76 0x17841a683cf0476))) (q (q (w 0xb4633085eb0dbe 0xf4403880370129 0x184c1af80470796 0xb44190834703ca) (w 0x1fbc08882d311c2 0x185c23c87cb0ec2 0x168455a86610bd6 0x16a023c4cb04ee)) (q (w 0x2ad4330804711ba 0x11e26585a104ee 0x11c31586bf0c09 0x132c13b85a10122) (w 0x1cec38087f70326 0x1b12023c7bb0352 0x1cc048c59b0452 0x1e042d0841704ca)))) (q (q (q (w 0x3dc2f982bb04ee 0x237440d8180812b 0x254160878100e6 0x5240a887630fc2) (w 0x11c40238133029a 0x1eec0c981a90e76 0x47438087f90fee 0x95c02d40478376)) (q (w 0x224408eca61012b 0x17cc2ea846d0e9e 0x164408e879e85a3 0x19a4352834d0a1e) (w 0x167c2f186e70dca 0x9bc3cf42d185a2 0x17cc508435f8dea 0x18a434f862b1162))) (q (q (w 0x2a3c3b481e4879f 0xf462f085290476 0x11c61ac835d08ad 0x40eb81d30561) (w 0x6c20c813f0c4e 0x263423884550092 0x1c440748a61131e 0x1bfa23cc893114e)) (q (w 0x298404684cb89f6 0x1a7c1a685110e22 0x166a046c4790cc2 0x189c09f8419016a) (w 0x22c42f085290ce2 0x12404a834d0cc6 0x3a4530898f08e2 0x25645386e90e22)))))))) (q (q (q (q (q (q (q (w 0x19841a6811d06bd 0x11cc2ea859f012a 0x1334264808d08da 0x2362f982d1099e) (w 0x19ac00f853d06e9 0x14ac2ca87d90562 0x11542c8838d07a2 0x13342678511131a)) (q (w 0x162a04ac0e908e2 0x167c2f085290476 0x25423684730baa 0x83407482c308e2) (w 0x1334264834d0e22 0x2284330869f099e 0x18a41e788b10c0e 0x17cc046862b0c5a))) (q (q (w 0x6405a8802811b 0xab4238804903a6 0x3a4530898f150a 0x229c16884c90e22) (w 0xd2c33086291126 0x1cc265408d811a 0x476132805a812b 0xbfc18883170119)) (q (w 0x23617f808c827f 0xfaa106c1930376 0x834023423b93fa 0x9f613e8786841b) (w 0x12fc33d87e30c69 0x14f4208805506ea 0x14440bc838d003e 0x11b4091845508a6)))) (q (q (q (w 0x1a7c15881d304fa 0x18b431486071142 0x3a40dd819314c2 0x25402d42d18412) (w 0x1aac13b81bb05a2 0x1e72168c5f3119e 0x298413e862908da 0x229c1ef823a86bf)) (q (w 0x1a7c02a805300d6 0x11b4091850d02f2 0x13241af806d04fa 0x6ec0c986ab05a2) (w 0xc4c2f98047119e 0x1f8c4c0423b81d2 0xe3426684c90dfe 0x1154286851103a6))) (q (q (w 0x228434f82b108e2 0x298431686290c0e 0x10642cd42d181d2 0x13242ee87c91006) (w 0xac4286804903a6 0x194435f869f131e 0x1a4434588a70c66 0x1b41f5837308aa)) (q (w 0x12fc008892105a2 0x125c1ef842703d6 0x154029806b08da 0xa6414081790baa) (w 0xbfc226823b01a6 0x6ec02385f30326 0xc4c18f832104ee 0xa1202ac0e9062e))))) (q (q (q (q (w 0x7c41228179019e 0x11c0dd813f00aa 0x83418b83130326 0xfdc33b40558e9e) (w 0x4fe287847308de 0x143428883fb1521 0x9f4301846d041b 0x1f8c3ae80070412)) (q (w 0x233c17f887d0dfe 0x2322104c1510be6 0x8bc09982090992 0xc3c0468321063e) (w 0x18a434f862b118a 0x263c31688a108e2 0x16a046c0e90266 0xf342ef420984aa))) (q (q (w 0x11bc54886770a1e 0xa14046423b88e6 0xc443e408d8292 0xb44264837300da) (w 0x47c092850d08aa 0x17540fb820908da 0xbfc13b82990562 0x3a40a881bb0be6)) (q (w 0x1a7c31688a10c0e 0x64c099898f0c52 0xb1c136834e824b 0x180c11d820c84db) (w 0x1bfc3f1875d04da 0x14a42c489c48503 0x177c1e2847308de 0x13244b1850d0a1e)))) (q (q (q (w 0xa942cf89f50502 0x58c0a881bb024a 0x18ac45888c502ca 0x11c4314869f0cc2) (w 0x4cc4c7862d1142 0x23414480e90326 0x2360b281bb0326 0x1d3a092c22f061d)) (q (w 0x1560238055011a 0x269413e846d15c1 0xa064c3808d845e 0x17cc14c85870ba9) (w 0x178c36d823a8513 0x19a434f86df04da 0x21fc257869b0d26 0xa24152859f082e))) (q (q (w 0x59439c84c90502 0x4cc0a4815102c6 0x1cf439a87290326 0x6a439781bb0dda) (w 0x23604683128503 0x11b44f982270259 0x9bc3a142898be6 0xcc44d282891122)) (q (w 0x33c060808d062e 0x1bb439c84c9050a 0x13ec570408d89f6 0x269413e826f88da) (w 0x2360468315045e 0xc4414c826f0ba9 0x64c140808d065a 0x1540dd80470be6)))))) (q (q (q (q (q (w 0x22ac4c740558352 0x113c286408d81d2 0x1a940bf826f895e 0x198433386290d26) (w 0x1e5c264811d069e 0x4cc13b808d0dea 0xa262d9862a8503 0x98a168c4c9096d)) (q (w 0x8241a7431f845e 0x18a43038661150a 0xf4618f898f0c5a 0x5940998281061e) (w 0x23d2140c19302a2 0xd2c131866101d2 0x1aa20cc3170662 0x91402986ab06da))) (q (q (w 0x9dc20c831302f2 0xfdc2958676848b 0x143c370847308de 0x185426480790a1a) (w 0x97430080011006 0xbfc1e880b50092 0xd2c33386a503ae 0x298454284710032)) (q (w 0x3a43148893114e 0x10641a582630cc2 0xc5418883170662 0x60c98281048a) (w 0x1a4c352826f0559 0xd3c33086671126 0x8bc187811d04ee 0x4cc0a887390992)))) (q (q (q (w 0x2b7c18940798662 0x1cbc4d2833100f2 0xbdc09080010dda 0x64c02a82c105de) (w 0x60dd81a9008e 0xdd202ac6370645 0x131429e807994ae 0x143422a83c307f6)) (q (w 0x2d62368a1512ba 0x17cc05a88670ba9 0x1f4c13b82b10022 0x181c0748807100a) (w 0x18a434f862d1142 0x463d18133131e 0x1c13e846d0aa5 0x22840748807045e))) (q (q (w 0x19b208ec98f0c5a 0x11cc23784c70a72 0x154c257859708ae 0x474152859f082e) (w 0x20143e98011061e 0x18ac35f88c501d2 0x4cc4c7862d1142 0xa2c02a40118f46)) (q (w 0x2341a7834b04d6 0x198413680110582 0x263c44187ed0c52 0x5240a8816302ca) (w 0x64c17f8133029a 0x6ec3858771100a 0x463d181a90e8e 0x198415882090699))))) (q (q (q (q (w 0x15631686290c0e 0x298208ec0730f19 0xc4c18b811d00aa 0x2d202ac27701d2) (w 0x1154286801f0952 0x228434f82b1131a 0x3a431686290c0e 0x47453040b588da)) (q (w 0x8bc355827d016a 0x201c40287d30326 0x6a43a381bb0e16 0x1c2c0c9805504ee) (w 0x1560d487470376 0x2634453869f15a9 0xa642ea841708da 0x1c2c2f9819300aa))) (q (q (w 0x1560d487470376 0x104c1c683f70ce9 0x263422a8ad10a22 0x18a445086610d3e) (w 0x143205ac0e90c5a 0x229c352898d0952 0x19cc56886610cce 0x2d4530898f00e2)) (q (w 0x2d4236827c816b 0xc5c19683310ee6 0x64c3f680550622 0x1c2c3b888050fa6) (w 0x1e8c0d487470376 0x13ec02380010022 0x9144e5877280ab 0xb0417782f70242)))) (q (q (q (w 0x43a3801100aa 0x6a40dd80470326 0x16c1018a7e8003 0x23443af80f7057a) (w 0x132414440118be6 0x4cc571818080ab 0xba402a8010816b 0xaf2008c0b50266)) (q (w 0x2bac07b846d1592 0x23440c98011001e 0x5440b185f305d2 0x29aa008c1bb029a) (w 0x17cc4928007045e 0x86c5788a52823b 0x174c08f8123057a 0x17cc17488cf0baa))) (q (q (w 0x249457880068243 0x14c0bc41238be6 0x22c455740538626 0xd344348663012a) (w 0xaf406c805b1242 0xc5c1988a530436 0x150c09181df00a6 0x167c538844301aa)) (q (w 0x6ec0c9827f0242 0x17cc17488d1119e 0x86c00581dc82c7 0xcc408f80f70a86) (w 0xc4415d82b9065a 0x233c0088163062a 0x17cc02382e911a2 0x279415e40118002))))))) (q (q (q (q (q (q (w 0x23440a6868101ee 0x15643c341638be6 0x14c19889a50413 0x3542a181230d02) (w 0x9fc0908a710886 0xba446888cf0352 0x86c2a142458be6 0xcc408f89a504c7)) (q (w 0xc4415d82b9065a 0x17cc0088163048a 0x11c00082e90352 0x80c2c1880c8023) (w 0x220c07b82bd00b6 0x17cc17488d1029a 0x916039886882c7 0xaf449080d900b6))) (q (q (w 0xc5c1988a530436 0x150c091888300a6 0x484538844301aa 0x2344467819304fe) (w 0x6ec38585f305d2 0x1dca135c1a90e8e 0xcb4198811f04c6 0x9ac18882bb0572)) (q (w 0x4174801102c6 0x8ea000c0470be6 0x177c19085290c06 0x167c31588b1079e) (w 0x1a7c286846d0baa 0x1b6a008c5f30c52 0xab42f1823b058e 0x1ba432886a50dbe)))) (q (q (q (w 0x58e2cd86c50d86 0x1d0a11dc4d30d55 0x156c2ec42638b02 0x2544530426b86e2) (w 0x5fc02a87b884df 0x10a02ac13302a2 0x14060812d044e 0x16d4142836701aa)) (q (w 0x11b42ea85d90532 0x3a42f987b90d1a 0x2662021c7910e66 0x89e3c882c10ef2) (w 0x9dc11384fb0085 0x1bca021c7330df2 0x1f1c02182278992 0x1e443bc835e8087))) (q (q (w 0xcb419889bb044e 0x3a402a80430622 0x1f1c39986f90f22 0x10e0c981a90376) (w 0x2d202ac001008e 0x14a05ac133132e 0x1b7c3ab85e3062e 0x166c06a86e90246)) (q (w 0x2d4090859f14e2 0x64c13b827f082e 0xba446887c70f7e 0x2bc44dd40538be6) (w 0x1d5c10d814d0546 0x46407b85430baa 0x1efc15d82b9023e 0x2d62f982e911a2))))) (q (q (q (q (w 0x2d43e384c900a5 0x48c0af875680a7 0x484538891301aa 0x1efc02987b902a2) (w 0x9fc2f982e911a2 0x11c399844d016a 0x140c00086f900aa 0x99412240018376)) (q (w 0x60008a88808f 0x1c22029c4750a19 0xc2c534405588ea 0x160402d40b591de) (w 0x2904120893a8233 0x48e131872c8243 0x14341fe8475101d 0x6f4000415f8a1e))) (q (q (w 0x1cc1af874e8003 0x11b4137874e844f 0x1aac14c85d5048b 0x17cc4678073044e) (w 0x74c29e8a00844f 0x1154038806f016e 0x263c158898d08e2 0x1944453826d14c2)) (q (w 0x1aa434f86690c66 0x11b43a7850d01d2 0x17542238a1880df 0x17cc113806f00e3) (w 0x1be261822f04ee 0x105c23689d302c5 0x9dc26585f30d1a 0x3a438186ef0df6)))) (q (q (q (w 0x1be03784c30dea 0x17cc346846d00e1 0x3a427d87ed0986 0x64c021806f0f46) (w 0x40b581670626 0x13ec34687b880df 0x4fa038c7c508ea 0x20043b68acb0db6)) (q (w 0xb2c163869f0fa2 0x11c53089990c52 0x3a4038805b00e6 0x1c600084c30326) (w 0x4fe45789f900b5 0x9dc0c9844d00e2 0xb2c324407180de 0x1e8c40980e908ea))) (q (q (w 0x9dc03780710f8e 0x2ba40c980010986 0x1be09181bb00de 0x1c60b581670621) (w 0x1be00081a900de 0x224c3308921069d 0xc7c13b80e9055a 0x10c0b581670626)) (q (w 0xbbc16080010326 0x1c40dd806f05ee 0x1cc02a40438002 0x193c352805b0a1a) (w 0x1560748999055a 0x6ec02a813f0de9 0x6a42618193089a 0x10c13b82c10002)))))) (q (w 0x27bc02d404380de 0x269417b874508ea 0x59c18986ed045e 0x1d1c0c9816b0376) (w 0x1c414a80430e5e 0x10e00081a900de 0x2ac44714e1 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,623989487873968829390566662231),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,214781643701966718818560155572340796808854098036408352),(14,103375185313602399407587400),(25,693282995252667918627511648273),(30,65289410570967669760229511),(33,41875225679155360831168018609022443607),(35,19647258389713345988182033),(37,8762615032928076463675377891672081),(40,76472675504789026187149456),(41,12987052816778924843040),(42,9298262516566905512115),(44,8191201148272062488730),(45,46),(47,8043694749126906568850),(56,121508585685153),(60,252569994259103259350857695238),(70,26296202859679909463449626),(72,20371764440453752532904435842204103751223119962126),(73,214768032062890090241803503869556212477074084810858510),(74,8227896424701978992655),(75,1139547609687883957),(77,941344690694856838),(78,20771459311632247167015871874968403999),(79,37783396371375504784556064),(89,10551929440923711381518),(90,1035931830694862987),(93,549711876184927797274559578252),(99,999920078253801619),(104,58337349292467648046719120),(117,27506309415020548453507086),(126,8191178615430451511443),(134,963870386017198219),(140,113),(142,564568062428483462196054139015),(144,869297544769151130),(145,1294366),(146,103366643826861),(169,1013412731167121555),(175,106394622148047674540294161),(183,12987052816778589241376),(216,999886538719502471),(227,106114214731921),(232,80273610948643),(234,1342097980676988938),(236,23757373539),(237,91819019944070),(238,94018043199622),(239,98416089710726),(240,124804368777350),(242,14905419600110310195234),(243,92918531571846),(244,95117554827398),(245,99515601338502),(249,9187397382547881271432),(250,136355885244595),(254,10847144907794660253702),(258,100066833784966),(259,126455112851590),(260,16712016041),(262,8276094665860160089353457924046865),(264,8412526040113959207050),(265,931039717331005828323848421448),(276,589406115530714136376595943210416494338062),(278,139103523545288),(281,129757540204716),(285,68915708536077676128305306),(290,537320986753730234229943689230),(294,66498447071047290813808778),(295,1135031363462054042),(304,2329486767356351424437063343924869841002446768916767563810),(305,10603585566),(307,105562780344367),(308,869298093786661009),(309,616568496914713868287000117417),(310,11806208971389213605905),(318,136903694557337),(322,100067639189650),(323,102266662445202),(336,123709957972113),(340,8191075032088662139022),(341,1396148323836420134),(360,309514329630169988303704809498),(363,227808473500905415388657041430),(381,74960522106096258303393944),(407,1139547609687875765),(412,27808651550416138681237526),(420,16926990841650492131713038),(432,2069045967748743301938436611784736),(433,14794739153262386675778),(442,1468229558448218118),(451,3394610784962370650134),(452,69521462812557838596030598),(453,3615971714397513334806),(456,136904701657289),(460,4624941568018599423120087652155530),(462,1026941125120966798),(464,9150693073077031731366),(465,896308694488260742),(467,1121531561172869304),(473,181424519471114),(474,9335169519364047798472),(476,123709756719309),(484,16443465941),(487,5821668117791996939387748397580320),(491,138553633112234),(493,68916963058805820916039834),(496,138553633513674),(497,125359023669390),(498,9187347845151808798750),(500,968388282651123847),(506,122055320805447),(508,2015451),(517,36573843362462369216593952),(525,1013428124329910414),(526,9076798001594171072659),(530,119861331779735),(534,9187586568371209437337),(536,503638508511065314553582920288931169009698),(560,9113587888804125139090),(563,609135416291474911569611686038),(565,12618117932005862875158),(568,188022327369750),(577,1121521666105204940),(582,63169953139549035506647062),(585,1121521666642092236),(586,1121521666642092241),(588,9187586561223779950761),(600,10551749296938616569873),(604,26599578080260235488075790),(616,1026944424931451080),(620,11437508292489815449622),(622,76472970805842434749710536),(623,125359158419656),(625,16711925943),(626,9187505493132355281056),(627,1540281106246066246),(632,1013430877135913114),(644,8191178615430451503246),(645,999887088878010513),(650,8412728729588270301396),(656,1108003719927218311),(657,16577749175),(658,127008023068814),(662,124806650757288),(665,136905708314840),(673,1121523865061097655),(675,9076838540037124964486),(681,1540281106246066198),(682,87971601784967),(686,128108541313192),(687,1013416029702013078),(688,116009685147786),(696,74357350589983389159514265),(697,1639371844329504812),(700,9076798002144061079687),(701,1139531665762648237),(702,1116991675178483832),(706,9076811512392046551190),(711,9150404751430072582169),(721,1693419986251063352),(722,5111719397296501780194533204041745),(724,91819892490375),(727,9187582055974079889589),(728,1117027413601517748),(730,138554908508340),(743,102816283836555),(744,86441553675605619815735313),(754,8412557571359201648808),(755,16443482301),(756,1139534965371388093),(763,14351864145614343323654),(764,117269494144196338226946082),(765,14499438098204019736582),(766,14315123789751604543522),(767,14942159955973048975366),(768,15089733908562725388294),(769,15089887040847405711394),(771,3449143),(772,3481903),(773,3514655),(774,3547451),(775,37781330205429911982964758),(780,3481873),(784,3449113),(785,3514649),(786,3547417),(788,3383583),(792,36573216146123571549315086),(793,3547423),(796,14499591248083033849922),(797,3187043),(798,999887088878035091),(800,2711851),(801,125359426797777),(802,2810231492345751421534014090555396051312582743),(803,37781330205425513064038426),(806,1896046233139855382),(808,3547447),(809,3383611),(810,3416379),(811,123709554950289),(812,13872496542762679066649),(813,12617982822367774367769),(815,80273610948675),(820,3547457),(821,3187015),(823,139104597016749),(825,122407096840658888262115334),(826,14942313105852063088706),(827,15052993570294320398402),(828,3318097),(831,3689727158897085054986),(832,711649014735487006),(833,1026942225639629000),(834,136902151200921),(835,1035908187906162790),(836,9150593972441799458873),(838,29319845736440270485192726),(839,3514711),(842,2842911),(844,3514715),(846,80273610948720),(850,3514721),(851,1116972981198831736),(853,1026919683100868776),(854,125359426871496),(855,999920078253899981),(859,1108012517094252679),(860,849303339624973870246088081440),(861,4464634531228745654297),(862,1108013067185610887),(863,3416435),(864,3449203),(867,119861331779730),(869,122406174417886809864421391),(872,8412728729588001800392),(873,36574286124867380446691360),(874,120409141239978),(878,106114483224721),(881,1121530463204991160),(884,3383667),(888,14698545350),(903,810742502202212376),(908,963870386016215063),(917,10588976081698453446681),(932,2015447),(933,12214255663),(935,1490998),(937,837768498281513018),(939,864771402066083904),(940,1139540462862344379),(941,963869287847886934),(943,981864992377716826),(945,1008886590141939808),(947,299607786041963098112555999249),(949,1589820702147141702),(951,27808651554922487624187926),(953,1135006073687965820),(954,8412728729038447386839),(955,37783396371375504717447200),(958,1753174),(959,1013431976714305681),(961,127007552954503),(962,869298094323531929),(963,230),(964,12953493657),(965,8412728729584243253393),(970,1008885483583037465),(982,9076798001593969664135),(1004,14315123807345938333762),(1021,1035926881885814886),(1025,222849156487367540645478612998),(1034,125359158403281),(1035,122059348320398),(1036,103),(1038,999887088878043275),(1039,10551947470165694996502),(1040,5801383230797183359292692140400662),(1041,122059549188238),(1042,1589806406348177440),(1043,19647110820264355939139598),(1044,102816283074587),(1045,3449209),(1046,1589820702147141654),(1047,1026940026482163865),(1048,1544752266454679566),(1049,12986944725439260139551),(1050,2892063),(1051,1589788262728384526),(1052,4990044759108075033841701747089430),(1053,1139536065151377561),(1054,127008090284179),(1055,869296444452053046),(1056,9076838541137777180814),(1057,8412715216040072102030),(1058,125358554357905),(1059,1589837196700614712),(1060,76473081513328474905436314),(1061,2482463),(1062,227055728476210),(1063,86441553801713007995387935),(1064,9076626847213796139155),(1065,40877493286866794838342464823359701023),(1066,1112477079562297479),(1067,609135416291447883923727786119),(1068,10551947470165694996494),(1069,86441775180659589822799886),(1070,761200153763561526),(1071,1008911880251637793),(1072,11437526296992653131814),(1073,11806479192865622130736),(1074,10551974489564368805902),(1076,19647258394216945615552526),(1077,7121285487298574753916),(1078,1715924790516842528),(1079,139100771729562),(1080,15503966423),(1081,124258371453066),(1082,65289669010057027776749704),(1083,55314591967526261657600136),(1084,2892097),(1085,2842935),(1087,29319845736440270149648410),(1088,74357129233564151586283658),(1089,1134987379708313724),(1090,2028448957264014187371642338213922),(1091,1026944424931451089),(1092,1139536065151565984),(1093,127008023118026),(1094,1139536065151107225),(1095,1121502421899878560),(1097,3383607),(1098,19647073926779507122053142),(1099,2629943),(1100,609133602755144479699985621127),(1101,2810167),(1102,1292563883072208918),(1103,16980418780),(1104,3449175),(1105,2810143),(1106,67707778714526292569571424),(1107,3383639),(1108,3088727),(1110,1396148323769171990),(1111,9150593984536427307062),(1112,3416445),(1113,968361341395058830),(1114,2064508),(1115,16980418748),(1116,869297544769192109),(1117,103366643826827),(1118,8191340759860443791502),(1119,7932924197847889485967),(1120,1414163272303042586),(1121,2015457),(1122,3416411),(1123,108862389870731),(1125,8191291226311789510790),(1126,8043465016613079097377),(1127,136905708314808),(1128,9076640358562769608851),(1129,8265141263449455722638),(1130,1108003720128544903),(1131,13557538989),(1132,123159598211216),(1133,1040453573673074823),(1134,11806208971939372072977),(1135,999917325447807129),(1137,3039543),(1138,9076843046385531363497),(1139,102816753819802),(1140,127008022683795),(1141,2028448957264014187361744988487686),(1142,2028404384168011861222355525255174),(1143,1884387),(1144,1135043456143368222),(1145,102816283836477),(1147,1666400589724663858),(1148,1396148323836420118),(1149,1116976274834137143),(1150,999917325514956947),(1151,1878033483897847834),(1152,999887088878010503),(1153,122060489146510),(1154,1026944974552907915),(1155,96718529974000387191210001),(1156,139102985822269),(1157,16712130787),(1158,7932816107608877383704),(1159,139100838338653),(1160,127008761372838),(1162,102816753819818),(1163,8191178615430451511449),(1164,87420973473838),(1165,1040455769877454919),(1166,1139544860908855483),(1167,648579923354984495),(1168,9664208945),(1169,9150449786876590481433),(1170,1107986124989735047),(1171,127008090284242),(1172,1040455773166420102),(1173,1107986675684991111),(1174,1026944424662982860),(1175,15168397482),(1176,65289410570967669760229521),(1177,74355800923858063028568210),(1178,13872496542762007986201),(1179,13872514559909296537625),(1180,999887088877969547),(1182,1013431976714641568),(1183,13651113082135461191735),(1184,12987016787981636993041),(1185,999887088878010507),(1186,135255299653752),(1187,1139544861244612796),(1188,8412715217138912657562),(1189,819734300642762767),(1190,135255299907686),(1191,1292581477406097430),(1193,10551929440923711389721),(1194,16926990841650492131688462),(1195,986391685037965471),(1196,106115490054297),(1197,1026944424662892697),(1198,29319698112917294823981078),(1199,29319698112917294823981070),(1200,127008023134358),(1201,12765709902292852490266),(1202,14698619093),(1203,8191340774706736480402),(1204,120407261962382),(1205,1544765462205054998),(1206,125359426871505),(1207,16926990841650492131721238),(1208,26599578134303431016497166),(1209,139101174431903),(1210,10671571089),(1211,16711999710),(1212,106115422945433),(1213,139101174431897),(1214,1589839395724034140),(1215,999886538786652193),(1217,122060489228423),(1218,1950088878576943126),(1220,999887088877944971),(1221,9076834013346746745000),(1222,12617969311018801094687),(1223,10551929453568162258970),(1224,1121530462130938039),(1225,138553633497292),(1226,29319845722928921511723030),(1227,1292583676697788442),(1228,26296202859679909463449614),(1229,999913479774462087),(1230,1855536378965262368),(1231,106115422855322),(1232,986391134678106271),(1233,87971601760391),(1234,810742502202261534),(1235,11437373169657520209951),(1236,139104865444013),(1237,1139547061005811892),(1238,15975290227836303171606),(1239,15503966391),(1240,106115422896282),(1241,1040433780786192519),(1242,1107986675685277831),(1243,163421989087055435124835434502),(1244,1288114707726852118),(1245,864790096045736000),(1246,139104597278907),(1247,74357129233564151787470983),(1248,10552235715936553009183),(1249,1818839),(1251,122059750490251),(1252,277331515718236839119298248765),(1254,1666395640714379335),(1255,8191075032088662122631),(1256,2040055),(1258,8191340768108727459987),(1259,57128534202868602439385222),(1260,8523143442064859005063),(1261,74357129242571901738057926),(1262,9150566928848098377817),(1263,9334894774494990540970),(1264,122059751006406),(1265,1134986279055695888),(1267,139102919286954),(1268,1139516821147680944),(1269,9335174003719671251113),(1270,8043492053604476100638),(1272,999899733328912531),(1275,62871706699349633019265160),(1277,136355079921832),(1279,14905428604010761609222),(1281,6899902037117254189202),(1282,842273197286178962),(1283,12617998475),(1284,1117015867252736089),(1285,1121502422705299632),(1286,74355800919345116143042695),(1287,74357461139832446100340905),(1289,9076635854963142459558),(1290,1121521666105114777),(1291,240186967199489069562191888409),(1293,1558295504688332826),(1294,11806479192865622130720),(1295,869298643206914078),(1296,139102986395821),(1297,6936818044912748880042),(1298,846779546498138282),(1299,9076640358011872919699),(1300,102816619602074),(1301,74357498204473872100819033),(1302,16980345005),(1303,9187586560124805365912),(1304,65288783422205408773849233),(1305,68917073752787110376169632),(1306,68917073752784360993030304),(1307,74355800923858063028789417),(1308,16979959901),(1309,7121271967153038540830),(1310,1445708812606111776),(1311,6494033124651959435400),(1313,103371422700298189270614038),(1314,846779546229465235),(1315,1067456478330634413),(1316,1026944424931434711),(1317,7896102766745155199122),(1318,1040453573673566409),(1319,9298276004824792498293),(1320,999887088878043281),(1321,8412557571359201657000),(1322,68915413320611904489603206),(1324,138546586230896),(1325,80274080784430),(1326,112443752373287389384835154),(1327,9335174032309725266120),(1328,10551929453568162258958),(1329,120410617757850),(1330,931027628072796158036596424736),(1331,999920078253801659),(1333,8412557571358597644442),(1334,68915893003520062491336849),(1335,9076694401758298161287),(1337,69823878640316744065187990),(1338,9298280536463375761577),(1339,1121521114201645228),(1340,1139516821147631786),(1341,1035908187906162735),(1342,1139544861982597307),(1344,1008905284121591904),(1345,7896044219949998620695),(1346,11437373169657520111647),(1347,15033172015),(1348,1835104),(1349,19647110815760756311769105),(1350,37221649728762500999570925416677105686),(1353,9076838516946373910663),(1354,12550660241),(1355,1040453573673099399),(1356,106390084321065885076029457),(1357,122060556427411),(1358,122058744225951),(1359,1026944420837269649),(1360,16711999647),(1361,963876435814318166),(1362,125359023669263),(1363,1026944424662933657),(1364,14362001455),(1365,15975290227836303171598),(1366,1121502422705283232),(1367,14020088509750865256508),(1368,9187505493132355174560),(1369,26106183779),(1371,7896026205551489368087),(1372,1013431976714576017),(1373,139104060121269),(1374,1121523314298642585),(1375,75264044999740254395662496),(1376,11806461178467179749408),(1377,12617982822367774564383),(1378,9298276025712023183453),(1382,10588994101595125514272),(1383,1067456478330593434),(1385,1666395639909113906),(1387,4421921858109889269611732209500176),(1389,214019743157674430025922052971258104918595119113035782),(1390,981853445760491613),(1394,1558330689396105303),(1395,4421956520430989260259429384978462),(1398,14966194266),(1399,564568062428483462197262221462)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2518805,get4 s2518805 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2518805 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x47c15e821b0bc9 0xba44a285d50ba6 0x10c02a85f30b8a 0x40b3816b0626) (w 0x1be0dd864480ab 0x4fe13f822f0af9 0x169428689e3108d 0x130c0c9813f08ea)) (q (w 0x59c0b583130376 0x1bc17282c10002 0x26ea09fc04300aa 0xc4c13f813f045e) (w 0xb94000816702d6 0x1c4021805500de 0x654481bd0002 0x128a021c2090bb1))) (q (q (w 0x17542e984410756 0x1be264868c80ab 0x1c8a09fc58115d9 0x163c38941638b02) (w 0x248c38b416b91f6 0x384386422791f6 0x1ba137c44d0e32 0xd3a140c7b901be)) (q (w 0x17cc4da428984ae 0x84600582108517 0x5240b3832f0509 0x8bc13e86aa8533) (w 0x16b417785d484fb 0x9f613e82a38be6 0x33c0bc857500d5 0x17c414282470012)))) (q (q (q (w 0x22dc13e831280d7 0x17cc2994179866a 0xa6614c800084fb 0xcba035c22d00d5) (w 0x5e424f806b045a 0xcd40dd88b70626 0x9aa035c2990002 0x15d450a82f70be6)) (q (w 0x91c2d5821102f3 0x22dc19785f10bde 0x9ae19a8071061e 0x9aa14cc22f0421) (w 0x1fa2035c00100d6 0x2884261850f07fa 0x294a135c6ff0326 0x8a4354826b0412))) (q (q (w 0x1ee437f809504ca 0x233c02d84fb0326 0x242104c5430be6 0x16043838073082e) (w 0x9dc02d819304ce 0x2462f985d50b3e 0x244135c5810f85 0xba40dd820900b6)) (q (w 0x16c23682630123 0x402d8a870a06 0x28e4286420980d6 0x1cc38342a58d52) (w 0x64c2c082290617 0x64c13382a504d6 0x29cc3c3431f80b6 0x233c048811f063e))))) (q (q (q (q (w 0x2a1c0dd85f305d2 0x1ac000820900b6 0x246281805b04c6 0xa2c18788bb03b9) (w 0x234400083350122 0x1df403585f305d2 0x13fc554406b89fe 0x26640dd80948123)) (q (w 0x1fac3cb87b90596 0x203a104c1930e72 0x1cc413831f8596 0x3a42c0870704ca) (w 0x16c0c9835f8e96 0xfdc1fd807886db 0x14440fc81fb0826 0x1a7c158845308aa))) (q (q (w 0x18b431486071142 0x11d403980e914c2 0x1ed43e286f90f22 0x16c0c9836d0f7a) (w 0x243c286407984ee 0x20ac35281fb8b96 0x241c1b6c6650cce 0x1d1437684750596)) (q (w 0xcd403c87330e5e 0x82400081930376 0x140c02d806b04ee 0xb0446e407989f6) (w 0x82613286690452 0x203a114c13f00b5 0xd7400e43c38b02 0x1ac4359866b0c72)))) (q (q (q (w 0x167c2e482130a4e 0x131c26283fb0bde 0x1b6428688330986 0x1cc10486910d52) (w 0x11d42c085830e0e 0x16c11483c30427 0x6ec1358263066a 0x1e41e8c05b0326)) (q (w 0x1e6281806b0002 0x11d416583851071 0x1e7c407869d01d2 0x160413582630f0e) (w 0x5242b185030be6 0x17c4188830f1176 0x1ac02d8071066a 0x291a038c0790002))) (q (q (w 0x84c13140798666 0x167c26186d28427 0x1c21fec5ed0be2 0x4035850307a2) (w 0x1a240748a8c8003 0x1ae3dd81930f32 0x16c55480011511 0x91c511400189fe)) (q (w 0xccc567407183e2 0x159425f42479356 0x17bc18885f103ea 0x279c270833502a2) (w 0xc34145869c83eb 0xc360ed82b88517 0x1aaa199c0070016 0x91e45b8311048e)))))) (q (q (q (q (q (w 0x1bfa1e8cadd1021 0x1d1a209c70b0992 0x8bc512441993da 0x1bdc04e870a8887) (w 0x25412d86fb0e06 0x11a04ec58100e6 0x1fb4023c31d01d2 0x11e63d487970dfe)) (q (w 0x10e2f982f70085 0x1e7c408813d05a1 0xb462c084790f5e 0x1afc218c31b0861) (w 0x16c27d82d088f3 0x1c0402387aa85a3 0x64c16887f90f32 0x18aa023c00100b6))) (q (q (w 0x1bdc40f813d11fe 0x252c039825b01d2 0xd3c13c843085a3 0x1e7c3b487fd069a) (w 0x964184443184ce 0x12a607482790562 0x18a435f86610861 0xb443d788590c56)) (q (w 0x16c2c08583027e 0x64c3be85db0b8a 0x11e000877d008e 0x11c168c50304c5) (w 0x94c1a6404780b6 0x18a432a8661060e 0x181c25442538c56 0x213c315862d0caa)))) (q (q (q (w 0x6ec0234431827a 0x1d1c23a8ae6808f 0x12a628184fb0e8a 0x1bda25bc2cb1515) (w 0x1e3c39887b10ece 0x1fac25b86fe897f 0x98c27d80e90862 0xfec44244b78a06)) (q (w 0xc6c16984c7098a 0x237428688330632 0x18a4330869f069a 0x1e8445782650ba2) (w 0x1e4c3cb872f0dea 0x13ec25b879b0e9a 0x1ac39d44b78a06 0x64c28184bf096e))) (q (q (w 0x43be804700b6 0x10c439940478376 0x1e4427d85030f72 0x1df43d2805b0326) (w 0x1eba023c001008e 0x10c602d806b8b02 0x94c42c44b78002 0x204418e813f027a)) (q (w 0x16c0c9809d0b02 0x97c1808ad2813b 0x18ac31786bf0c12 0x284c42c885303ee) (w 0x1754151813f0b3e 0x25a180c2e90be6 0xa9428686ab0986 0x18a431983170d3e))))) (q (q (q (q (w 0x4fc42e885910a6 0x16042f988cf054e 0x47c15e82bb0b06 0x994039830108da) (w 0x64c2c0809d0e0e 0x1df42f982e900b6 0x625b80470002 0x204bc2530301)) (q (w 0x2a2402d82d10376 0xb4c26288848003 0xfec1fb88dd0a1a 0x18a404986610d3e) (w 0x1f3c23a807310b2 0x203c38387690ffa 0x17cc429831b0632 0x1c1a04ec05b0b02))) (q (q (w 0xd3c33086290ba2 0x16c2c0809d0582 0x11c0c9813f1242 0x16c3be8001096e) (w 0x11e26183608003 0x276329825b060d 0x191a000c1bb0001 0x94c42c825704b6)) (q (w 0x2a2208fc31d027a 0x149c2e440018002 0xb4402d425b8a56 0x16a000c00105a3) (w 0x13fc000830184d6 0xd3413b88f28003 0x18a430386610562 0x160418543078c5a)))) (q (q (q (w 0x132400844b780b6 0x154c28384ae8023 0x1f3c0748093082e 0x16043ed87690ffa) (w 0x18b4450862b118a 0x67c0c0805b04ca 0x160446e82910f3e 0x604314866100b6)) (q (w 0x16c2c08707033e 0xd3225fc4b70452 0x18a433084bf123e 0x16c2c0819f0302) (w 0xfec01b44bf896e 0x78c11e8093011e 0x4432e86110646 0x7e423886730bee))) (q (q (w 0xc1c450861903a6 0x3a4530862d0c5e 0x4dc09d813305fe 0xa44160826d04ca) (w 0x16043ed819f11ba 0x29843ed401180b6 0x44400886610c52 0x4602d8581033e)) (q (w 0x4443480e90fb5 0x16c1328581033e 0x12dc25f874f0e0e 0x46114805b0b02) (w 0x1e1c5038a930d39 0xc5c01bc5f311a2 0x6043148661069a 0xba4132819f00e6))))))) (q (q (q (q (q (q (w 0xda047c05b0b02 0x24e174805b0b02 0x29cc15d80b50d0d 0xcc4434811d01b2) (w 0x23440cf8317065a 0x23c09980370be6 0x233c383826500e6 0x16042c1801105d2)) (q (w 0xd7a008c05b0be6 0x23e2c087db033e 0x1aa4264804b0a19 0x67c02d80730412) (w 0x16c2c082291022 0x4fc109880e8097 0x13ec0be804b066a 0x2aa40cf805b0b02))) (q (q (w 0x1c1c02d8011011e 0x1ad2008c05b0b02 0xf342b983ff0cf2 0xf3c45883210bbe) (w 0xf344e4404b8c56 0xe1a047c5df0bc6 0x19f433b8375078a 0xd7419c40b58c02)) (q (w 0x26120f1c35906b6 0x23c05a86e703ae 0x263c09b87fd03c6 0x167c025879f01d2) (w 0x143c2f985d51022 0x1434237847308da 0x2a143cf40b5833e 0xb041a786611126)))) (q (q (q (w 0x1604045819f016a 0x95c03a80770b06 0x2b6a05ac05b04ba 0x177c0f181d70a52) (w 0x167c19080e90562 0x17cc2ea88110f3e 0x75e14882c1033e 0x78e2368ac30e9d)) (q (w 0x22c41a6834f03ae 0x19a43198651114e 0x2d4354869f0d42 0x95c03b8581033e) (w 0xc4205ac05b04ba 0xa6418741d78476 0x22dc0eb8149050a 0x11b402182a3066a))) (q (q (w 0x1e7a0fcc19f0a1a 0x10c15181d71382 0x229c0f188b70b02 0x7e4354869f0c66) (w 0x16c0cf80b5066a 0xc3c03c8210816b 0x1e403886aa80f3 0x17bc2d58179116e)) (q (w 0xcd445b832f0be2 0x1c626184c91022 0x2984314804b1339 0x17cc2ea879f0b3e) (w 0x181c542404b833e 0x2984413862d04aa 0x1e7c0bcc19f01d2 0x75a0f1c5810582))))) (q (q (q (q (w 0x204419a82a315ca 0x231428684730096 0x298431586290d3e 0x9f402181e30f3e) (w 0x4fc03880b5048a 0x22c0cf805b0b02 0x1c644b8a848097 0x4402d804b1551)) (q (w 0x67c038834e8097 0x95c12e831f00e3 0xf0a045c05b0b02 0x22c0bc80b58596) (w 0x12c02d874b00b6 0x18b412a864c8097 0x2aa2045c183104e 0xda025c05b0096))) (q (q (w 0x5342f988d10516 0x1820f1c2e903af 0x18c030c231077e 0xcb408e81f98d3a) (w 0x233c46881e30126 0x16c2c085f305d2 0x1f4495869c8127 0x16c2c080930be6)) (q (w 0x12c2f982e911a2 0x17cc54940938022 0x78e23a8360823b 0x82640587650f9a) (w 0x1a9c32f81d103c5 0x78e104811d03a3 0x1324406811d1105 0x80c4ec41e383c6)))) (q (q (q (w 0x84e01c80f70102 0x220a0e8c20903a2 0x744264880d0426 0x5340a4813f03a3) (w 0x1f403042098b06 0x1f9c08e875f00c6 0x1862f988d109f6 0x476001807d03f1)) (q (w 0x17cc468806103c6 0x1f9414c8a6a80c3 0x4740e841e39452 0x13ec03082e503c6) (w 0xcc41b7839880c3 0x32c18883150846 0x2414180cf01da 0x160c2c0820900c2))) (q (q (w 0x1862c087db09f6 0xff403c89a914a5 0x75c16082e505b6 0x11d419a88b70b02) (w 0x91c172803680f3 0x24440780791452 0x16c2c08061066a 0x12c0088093033e)) (q (w 0xc00281608023 0x12e0058160806f 0x2042030c4c91021 0x12a03cc7af023e) (w 0x1e409f404b801a 0x1e602d8581033e 0x16bc2ea40918022 0x17cc0f98a150082)))))) (q (q (q (q (q (w 0x94c23c808c8083 0x1da442782790c56 0x17140cf879f0ffa 0x4f42c185810bb6) (w 0x16043be87af027e 0x24e048801100b6 0xd0402084ef0bdd 0x5ca020c2ef0b5a)) (q (w 0x285409840cb80d2 0x340b9803f00d2 0x314428403f819e 0x1aac4c540c58be6) (w 0xba44678abd0ab6 0x3540b9411d8be6 0x34c093411f89b6 0x262c15a812e8263))) (q (q (w 0x16ac1b88abd075a 0x233c50a85430baa 0x15ea0e8c5f305d2 0x284a0ebc34309de) (w 0x7c40f681d703a2 0x297a0e8c2e90be6 0xa8c2a185d5023a 0x17cc17488cf142a)) (q (w 0x150c10d8a12823b 0x36424641d78be6 0xa1c10082bb0712 0x12c0eb846d1426) (w 0xdc09985f3119e 0x3140b0805700be 0xde0be84fb05d2 0x12e069834100a1)))) (q (q (q (w 0x284c005800703b5 0x1462f988cf03ae 0x17e2f986ab0665 0x1940b9811b1265) (w 0x14402f892503ce 0x13bc2f982e9119e 0xaf410c812680a3 0x14406780ed001a)) (q (w 0xd94277804b006e 0x233c0cf81d1023a 0x142025c5f305d2 0xd942778037007e) (w 0xba44678041023a 0x67c02581d10be6 0x24c00880010122 0xde0ef830c8003))) (q (q (w 0x198405a828902f1 0x1e7c0cf884f0c52 0x1df40358581027e 0x67c04b403f80b6) (w 0x12e1e1805a8083 0xe3416984c71109 0x11541a7850d085e 0x1a7c18d831908a6)) (q (w 0x18a412988a10cc2 0x67c40f895d0c5a 0x1da43fe813d08ea 0xd3a028c5810f9e) (w 0x212c12f406b86da 0x17dc365822b10b6 0xaf42fe81e503ee 0xc6403582c105a6))))) (q (q (q (q (w 0x67c2f983170636 0x10404e866080d7 0x1aa048c19f069a 0x14406c80e701c6) (w 0x16043fe87690f9e 0x4fc09e809108ea 0x1e43d7804b00b6 0x401f805b0b02)) (q (w 0x7ea01fc0110efa 0x20ac34f83c308ea 0x18b43148317068e 0x4fc09e885b0082) (w 0x1e43d7803f04ae 0x1df40cf805b0b02 0x627f80110002 0x2a22008c2e51461))) (q (q (w 0x140c39c40018002 0x4091403f89f6 0x11d42e640018a06 0x20540b940418596) (w 0x125c06a812a8097 0x1c006869c80a3 0x105c2ce406b8016 0x24628f807984f2)) (q (w 0x24e2b582430465 0x25e36286330309 0x842000c0010601 0x92c4d5409d8482) (w 0xc541938210816b 0x1c10240c58622 0x1e12069c5f30742 0x3402f40e3864a)))) (q (q (q (w 0x7bc0f8827480bf 0xf5c298821081cf 0x1a72076c52d0126 0xd5a08dc6870afe) (w 0x28dc1a8411d946e 0x5e62c0869c82c3 0x34a0e8c33f0001 0x1ffc05a80d38a5a)) (q (w 0xd5417a85810f0e 0x16c3c481bd12f6 0x3b205ac1d10002 0x3a416b40ed8676) (w 0x1e7c3a184c9027a 0x22d409f87f50f5e 0x3b44ac82c10b02 0x402d85030f12))) (q (q (w 0x2d605a84ff0efa 0xca4342844301a5 0x1e1c3ff81bd01c6 0x2d4000805b0b02) (w 0x2d4178897a816b 0x1a7c0af40d38002 0x298412286290086 0x1c1c264819d00e6)) (q (w 0x20443cf87430fb6 0x140c27f8581027e 0x405a81c700b6 0x10e02d8a8701a6) (w 0x13fc28184a90e6d 0x14b42988092816b 0x25e44ac833b00be 0x402182e10f12)))))))) (q (q (q (q (q (q (q (w 0x6f44bc811c8127 0x24c0f782e10be6 0x17ba000c0010086 0xd04021c5ad00aa) (w 0x66438b40938be6 0x69438640d3833e 0x1c3af40e3833e 0x1c3a076c00d0016)) (q (w 0x6740cc86eb04e2 0x57e2f98a0e823b 0xae42a680c11495 0x8541108787057a) (w 0x1cc55587ae83a3 0x9d438389a9054a 0x3aa0ebc581027e 0x22dc02f41e380e6))) (q (q (w 0x7040e881d683db 0xcfc2f9835306a2 0x75e28280011412 0x1eba035c7ff00d5) (w 0x1ac4d482a5135a 0x409f872301be 0xb7c3ed85810a0a 0x450481d705b2)) (q (w 0x75e2c084ff0a0a 0x7440f680471459 0x4fc3b487cf08ee 0x2aa43918a0b0126) (w 0x13fc2f9850505c6 0x11e19f85810b06 0x402381d704c5 0x4743a140478a0a)))) (q (q (q (w 0xd4c1aa82d905be 0x160419f80470326 0x11e282800104d6 0x3b2049c1c104d1) (w 0x84453c40ed8fca 0x11e281804683af 0x1bb20f6c59f15a5 0x1bf20f9c9a50126)) (q (w 0x13fc05a81f98ba2 0x81627f875a83f7 0x143426484ff0fbd 0x7ee0fd86290d3e) (w 0x7ec104c4ff0f4d 0x1baa0fdc2050126 0x17444a9870f0126 0x16040304219827a))) (q (q (w 0x86e314869f0a1a 0x8ae0c180730ded 0x8643a98a830126 0x7ec22680b50436) (w 0x28220fdc5050002 0x141400081fb09fe 0x1bfa0fdc2e305b2 0x180a10cc0ed0126)) (q (w 0x172c019820d0b4e 0x18a441586210d3e 0x8d403981830c5a 0x1fac10c87d501be) (w 0x1c6c3e487e301da 0x13fc05a87ed0eba 0xb04282800109f6 0xce0fd82e305b2))))) (q (q (q (q (w 0x141450484f913b9 0x141400081fb0066 0x68c0f9403385c6 0x64c1aa811d0e1a) (w 0x141400082d90066 0x17444a986ea8067 0x2a0c11541f3827a 0x11aa0f9c44d03e6)) (q (w 0x1cda0fdc81301be 0x2b9a0fcc20903f2 0x7cc3a3870d08ee 0x18cc27f820983f2) (w 0x129c28280010d52 0x1bf454c87da841b 0x78c39342198fbe 0x143426484190826))) (q (q (w 0x2a64375422b894e 0x8ac23b87230e4e 0x410684ff0432 0x254059420d8a0a) (w 0x13fc01f871b0faa 0x4354863309f6 0x25043f442198a0a 0x1c6c37f87d508ee)) (q (w 0x83410c84fb09fe 0x64c28280010382 0xf42019c03306a6 0x143427d84131282) (w 0x7bc16f8160841b 0x832019c5f30066 0x1c6c3ea84770382 0x11dc3ef416186a6)))) (q (q (q (w 0x5fc13142198e4e 0x8644b1869b0c66 0xaf41f580d90762 0x77c101892b070a) (w 0x16d41b388d90aba 0xa0c099814d1322 0x4842368a2b1412 0x39c13a820d1172)) (q (w 0x13fc0b083510be6 0x1414000803309f6 0x8320b0c3530382 0x450480ed0126) (w 0x86c4dc422b8a0a 0x1dcc06f822f0626 0x8ac26487270fbe 0x13fc05a8a090a1a))) (q (q (w 0x58416c82e309f6 0x58601985050002 0x6044a980730dd5 0x1bf425887368457) (w 0x8cc11581228467 0x413a81210266 0xd4427f81c10a0a 0x24d2090c63306a6)) (q (w 0x1c3c2be8205149e 0x4cc4cf42058582 0x1bf2119c1810457 0x1414504870b15ae) (w 0x81411980730126 0xb8c27d84ff016a 0x18cc415812105b2 0x40b086a90d46)))))) (q (q (q (q (q (w 0x742019c0330a0a 0xcc16f835109fe 0xce28280010be6 0x26940d182710dd9) (w 0xb6416f811d0e1a 0xcc0c9835306aa 0xcdc019c5050002 0x233c19d805e8127)) (q (w 0x17e04980330be6 0x207a076c33b01d9 0x1c3c3a980df0436 0x1414504833b1546) (w 0x17c076c0b501da 0x427d84ff0126 0xcc19480330a0a 0x13ec27f80ec80bf))) (q (q (w 0xb8c19485050002 0x17e019805f05b2 0x287c19d81990e1d 0x1414000805f066e) (w 0x704447405f8066 0x7041ab409384e6 0x20dc10640ed84e6 0x1c6c3ea847701be)) (q (w 0x1414000803f012a 0x7e204ac4ff09f6 0x13241e7411d83e6 0x18a434f820d0432) (w 0x141400080950412 0x1f9a04ac4fb09fe 0x7bc2f98583141e 0x1c9c0fd87de8243)))) (q (q (q (w 0x228434f850d0992 0x48408e862d0c52 0x13fc04a80b51412 0x419480ed09f6) (w 0xb7c01983170a0a 0x68c386403380be 0x6643754095833a 0x3b404ac0950dda)) (q (w 0x402f82df0066 0x1eda019c5030a0a 0x11dc140405f89fe 0x1ccc06984fb00be) (w 0x141400087170f8e 0x35a019c0470066 0x11e0b881770892 0x21ca019c5030065))) (q (q (w 0x228c40f405f8776 0x16fc3c340b58aa6 0x70436e40d78bea 0x4761b584a481db) (w 0x486080810903c1 0x5861a28033135d 0x15ba0bbc38108d1 0x1c52a41d18462)) (q (w 0xcf433741f38016 0x7e619e85770b62 0x81a0fdc24b04e9 0x7742b74205805e) (w 0x1c8c23b87da8413 0x8660a1881c841b 0x63a10dc103139d 0x26a083c8bf020e))))) (q (q (q (q (w 0x16dc24c40218042 0x8ce07a890c8137 0x210211ac2a704dd 0x13ec481423b8b7a) (w 0x90627a8ab8847b 0x24e20fcc1f103f1 0x30452242458356 0x3460f880d08183)) (q (w 0x41a123c1ef14e9 0xa6c4eb41078a02 0x94e0dd8a9e8497 0x57a12fc1bb0f15) (w 0x13d4272415f85ce 0x9a60d6896884cb 0x57a068c1ad01a1 0x5843c3415f83de))) (q (q (w 0x75e35581d682c3 0x1fd20b0c161150d 0x9143b1426b8afe 0x9be08189a284db) (w 0x92e14b824b056d 0x77a138c3290da9 0x11d43fa42738506 0x250213ac80f0fb6)) (q (w 0x38c399427d833a 0x68c37c40e381a6 0x1e940d287148503 0xa1e2bf8720850b) (w 0xa26264886d155d 0xc4c188828303b9 0x104426189948517 0x1c5a148c4c1097a)))) (q (q (q (w 0xa0c18a42978502 0x19a44158a648533 0x102a151c6a90d46 0xa8c28885910b1a) (w 0xa9627084ba8547 0xade3e0819f0e81 0xb4e3ab819f0d01 0x822125c8e70495)) (q (w 0x69437542d78776 0x67c3df42d9834e 0x16ec1fc42df8e7e 0xeec1ed86f085c3) (w 0x21cc1c288ee85c7 0xb9600183bb047a 0x14820b2c165128d 0xc1e46a80050852))) (q (q (w 0x23da186c0051131 0x3cc17e431b8dd2 0x76c0ef8037057e 0xde2df81eb03ce) (w 0x2442079c085138d 0xe0441e888103c2 0x8d611a8ab683bf 0xed2191c105139d)) (q (w 0x1c8a193c481113e 0xe82199c7070342 0x7843c181db03ce 0xdf423241db8f06) (w 0xcee0d0800e8673 0xd0608280871165 0x1e421a1c3dd0ad1 0x942344227844e))))))) (q (q (q (q (q (q (w 0x4f425740298052 0x1c743ca873a86a3 0xcdc5564095812a 0xd6646687b8866f) (w 0xb6438e81a10e01 0xd6e19b8a8085b3 0x215a1afc1c51561 0x22740bf436786fa)) (q (w 0x33c077812886db 0xe1e08489be86df 0xa5e16c82970f75 0x146a1c4c50111bd) (w 0x8d439743998916 0xbc53742358e32 0xed64518456875b 0x77a186c0250619))) (q (q (w 0xfba1e6c4ff0052 0x4242bc43cf80fa 0x2dc47543d189fe 0x2bc47540b7885e) (w 0x28f446e43d7886a 0x5de27f817687d7 0x36c08a80af02fd 0x286050817a815f)) (q (w 0x36e28b81690251 0x15b20abc1570b9d 0x6cc0c5416987ba 0xe941cf86f082f7) (w 0xf762a987b88367 0xff614180bf0629 0x24d21ffc5bf0a9d 0x213434f440b9152)))) (q (q (q (w 0x11ac2d0840a8827 0xce01987ba8817 0x11520c2c3b50309 0xa6c2f744239136) (w 0x10be34a84b28537 0xbbe17b82ef0421 0x89a17bc2790f5d 0x6bc28b422782d6)) (q (w 0x14506443589d6 0x3740cb88948893 0xecc32081d488cb 0x12cc11b804d078e) (w 0x1a64184830506a2 0x167436286c30c1a 0x65c4a9404d827a 0x18cc1a5882903ab))) (q (q (w 0x298a11bc1970cd2 0x13d400043058776 0x32e27480ca8767 0xf1e28d896d0a2d) (w 0xee01d80f710ed 0x12a234c4c90a19 0x4251404b8132 0x11c60da888c8133)) (q (w 0x1b4a23cc4fb0d5d 0x13ec533448d859e 0x20c28183ee8933 0x23e42e3893e894b) (w 0x1a6c32880e9131a 0x105c34b86c11142 0xd4c10e809c8953 0x20b428844b186aa))))) (q (q (q (q (w 0xa4c47644b388ee 0x45410780130472 0x60c08b834f015e 0xfdc1fd87d8841f) (w 0xfbc1cf86828473 0x121c193429387da 0x5240a6869c864f 0x83e107834a829b)) (q (w 0xd2e08081090d39 0x1eba1fbc4170e55 0x1eea25bc7e9027a 0x8c450140d381a6) (w 0xdfc2a5415782ae 0x12ee44d88f886ff 0xe9420744bf88aa 0x103e1dd8904874b))) (q (q (w 0x24c2265c3d313ed 0xeec40b44cd8376 0x5de2de8176899f 0x12c2269c1af1279) (w 0xc4c0d6897311ce 0x209a189c145066a 0x256226dc2c901ba 0xa5425844e590d6)) (q (w 0x28c05044f986a6 0x3a41da8a608143 0x1224216810a8147 0xeac2a68786876b) (w 0x9cc2dd802d056a 0x17642ab87868757 0xeae15985bb0756 0x34a1abca6d06ad)))) (q (q (q (w 0x38c38e873b032e 0x64c04a835701a7 0xd5e1168a2081c7 0x10b63eb838b0fc1) (w 0x1cdc3ef8acd02fd 0x4cc53545078716 0x141e13b842d0a0e 0x141c54385810419)) (q (w 0x38c08480d9027e 0x3dc02d85bb119e 0x4fa071c1030566 0x16c1ab80e3094e) (w 0x156428f852d045e 0x13d43c383ff0a9a 0x9fc2dd88cf0756 0x9cc01682b50566))) (q (q (w 0x70c55f40e389c6 0x1eda159c6ad0542 0xf4c0b442b587ba 0xd5e10687f482d3) (w 0x17521d5caa10f0d 0x106439d43b5876a 0xb7e16f87f087bb 0x13d400084ff0215)) (q (w 0xc1d584e307ff 0x28ba071c28301c6 0xeae2dd88cf05d2 0xfc3ea80b30e35) (w 0x16a01fc4fb09fe 0x239c10840b382c2 0x8045134161842e 0xfc41e983ee8423)))))) (q (q (q (q (q (w 0x6de0db850a842f 0x81610382051335 0x2ce06b84f50165 0x1142071c0e30579) (w 0x90c06042078822 0x7c44ef43d387fa 0x16ec07182b887df 0x646043819081c7)) (q (w 0xf421e7c3cf1195 0x17041c343d18b82 0x6a60d4863c870f 0x32a1fec4f709a5) (w 0x140c0c840cb8386 0xd9e1b283668323 0x13921e6c5bd0799 0x65c26d44a78652))) (q (q (w 0x77e27f81de89a7 0x28d226dc5bb0579 0xc1e744e589e6 0x2de1ae80b6879f) (w 0x9820abc00902ad 0x140c1f64261868e 0x3ca1a3c4090106 0x13dc21a40f38a06)) (q (w 0xd9e1b4836686bb 0x77a1b4c50307fd 0x13ec17141df8b7a 0xc9e244832685c7) (w 0x145a1f6c6b908a5 0x22dc0eb43ff838a 0x13c02341d78656 0xa1614287aa808f)))) (q (q (q (w 0x25221ac22505f1 0xc7c3e144898002 0x3b4244431f8f3e 0x141e1658a1c8913) (w 0x8f21e2c3c50cfd 0x226c22b4521805a 0xb543a245298562 0x1034159452b8e1a)) (q (w 0x102427242b39562 0x105c35d42a18542 0x4bc14e8128881b 0x14ce4cb817e8a63) (w 0x19544608909127d 0xcfc17d45378d7e 0xb243dc453d8166 0x30c21545438e36))) (q (q (w 0x80610080e28a9b 0x3341ba866b0c35 0x45c219828d006a 0x18b405c8621022a) (w 0xd623d81830c62 0x18b400b8621022d 0x3741a48183006a 0xa6a00bc2cf08f6)) (q (w 0x13642294035853e 0xdc205cc8a71126 0xf5a146c9650366 0x66c3a1429b872e) (w 0xd42219c7c30e0e 0x6221a8c4170952 0x16a03fc07f01e2 0x4cc1f140338066))))) (q (q (q (q (w 0x136605983008953 0x2cc0c9826f01a5 0x157608181908ab7 0x259a2b4c5bf0d6d) (w 0x15ae1dd84fb02a2 0xe4111827f05f9 0x2cc01882bf057a 0xaf6002856a84ff)) (q (w 0x2cc0c9826f10bd 0x99424a851685fb 0x1c1c039874284cb 0x1f6c0758742892b) (w 0x4fc2c084950e46 0x140c0008a0900b6 0x15ae06b84f505fa 0x9dc2ce8417027d))) (q (q (w 0xcc4374830f0efa 0x2484117834f0cc2 0x15ac0718a770582 0x136410185690a3e) (w 0x35c27a805b05fa 0x196c3a240d78f0e 0x15ae3ee87eb0e4a 0x1c8c3ed84b30fd1)) (q (w 0xae413b8581085a 0x27ec2ad8a09044a 0x16c15e83f30812 0x15a428f82130d7a) (w 0x204101827f01b2 0x35c3c383850b7e 0x9dc11b8690844b 0x1d0c1c582d508d6)))) (q (q (q (w 0x203c39187db0fd2 0x236c27a8a090b02 0x147c06c8103044a 0xe14109856904fe) (w 0x16c3c385bf0406 0x35c04082bd09b2 0x6ee0dd812e8207 0x127c24b80991085)) (q (w 0xe404081bb093a 0xba41d680f701ae 0xba446781030b76 0x49204cc1030b76) (w 0x37c1c540d78662 0x1c8c3ed874306ae 0x140c13b858115da 0x29dc4d784f501ae))) (q (q (w 0x80c2b480e30a3e 0x16c04c81030f0e 0xba407b84da8133 0x1754225837081af) (w 0xeac50a812d074e 0x3dc2dd8205042e 0x80c013800105d2 0x35c011802f03fe)) (q (w 0x12dc0ea8722805f 0x285c39140d78e86 0xc1a071c7430fea 0xe2b480030242) (w 0x1d0c1ab84b701c5 0x40e2dd88c281c7 0x16c2c080e30ef9 0xfcc081802f01a6))))))))) (q (q (q (q (q (q (q (q (w 0x26410184490166 0x38e2dd82e10006 0x35c20b80df129d 0xd5c3f487430e46) (w 0x112426c802f0232 0xc04c877d0406 0x1b42001c5bb05c2 0xc27a89e10926)) (q (w 0x1af42ab852f01c6 0x260a001c5bb070a 0xc3c3402f89f6 0x211426583e88007) (w 0x2041c184ff10ae 0x2cc10d82df0072 0x170446a84ff0326 0xb6c09840d781ee))) (q (q (w 0x4a422080a081c7 0x924053884501aa 0x1282050ca3f00ce 0x4401880d506f6) (w 0x28400381ff0076 0x35c13782df01c6 0x64c17e80810072 0x156c07b80030166)) (q (w 0x7840ae82988023 0x844477403b8ade 0x2fc18240a18a46 0x1b405140bf8186) (w 0x113c18d40d786e6 0x145a071c60f0cc2 0x622081c519154e 0x8ea03dc14300f6)))) (q (q (q (w 0x68c00741218106 0x49607f81050466 0x1ea096c21706e1 0x253409641318356) (w 0x6b44c4412d8702 0x6bc27b89f082bb 0x6bc27b818c8313 0x7560da89168377)) (q (w 0x63a0ffc50111f9 0x80e2808105035a 0xa82102c1ad03fd 0x2ab425842118386) (w 0x5c614e81708427 0x80a10dc1511361 0x103c02f4225810e 0xb5423f83ea846f))) (q (q (w 0x11fc1514249834a 0x13d40e5810284ff 0x13d4149851a8533 0x11541fa85108527) (w 0x18b431488a10d3e 0xa8611088e4853b 0x63215cc40113c1 0x222c1434047808e)) (q (w 0x1c8c38f892d076e 0x636240871f0c86 0x302143c1190e45 0x131c3ec40c1865a) (w 0xcd402c42bd898a 0xddc2524059828a 0xc0a16dc84506e2 0x94613c82ab04a2))))) (q (q (q (q (w 0x24c07683370e1d 0x2cc11783ee85bf 0xe7c1508786845f 0x111c2ec85130946) (w 0x75c4f58221043a 0x2cc51284b1045e 0x27442d6832b116e 0x88437187868543)) (q (w 0xa840eb89eb043a 0x274402a42e1845e 0x27a41a981fb039a 0x29f417081ef052a) (w 0x84a02ac32b0542 0x154188830f02ce 0x152202ac32b116e 0x158c3c381678b6e))) (q (q (w 0xcac0598a250eb2 0x75c4f582150442 0x1561178055065e 0x2cc1aa80e705f5) (w 0x1c8c070879e81cf 0x1cc00b84b883af 0xcac45b8312802f 0x7ee059874e83df)) (q (w 0x259a0dbc503036d 0xf9a109c15b13aa 0x8562a585f313f6 0x1bfa110c30b01d5) (w 0x1faa00bc221002e 0x5e00b870903c6 0x1bac2a980731061 0x38452140738e36)))) (q (q (q (w 0xc4c09141e38e3a 0x5a110c32b116e 0x14d43be80730b02 0x15450481930f0e) (w 0x7ec02d80b30e32 0x7d40e081c50442 0x8541d0401780aa 0xa1c0cc8a8880e7)) (q (w 0x7061a982c106da 0x15040ee837f0459 0x7040fb83a100e6 0x7bc11a82630292) (w 0x16c0fd8787116e 0x15942b18133043a 0x2454473805d06aa 0xbec14f891d1576))) (q (q (w 0x5c1a980550166 0x13ac48e405d8656 0xd4c05982fb053e 0x17402a832b002e) (w 0x5e2ed822f094e 0x3a409e809700f1 0x176070828680ab 0xb7c0cc83e51475)) (q (w 0x64c04a84890126 0x65c37540738a0a 0x66c38640978dda 0x145a04bc0970342) (w 0x14bc2a4419b89ea 0x7062f986ab0a5a 0x62a0f7c1a50501 0x7d628181930282)))))) (q (q (q (q (q (w 0x8563f084750fd5 0x254a110c32304d9 0xd9408e422d87ee 0xdc41ef80ba823b) (w 0x434025824c845f 0x8bc1b58481088a 0xff428c81bb0316 0x6bc27b814709ae)) (q (w 0x43600b87a28097 0x51e0e28a3307fd 0x1ab4274840509c9 0xd7a0a3c1c5028e) (w 0x6ee27a81c504ca 0x58c0cc84eb1511 0xb044b5416380b6 0xd5c4b982790aa6))) (q (q (w 0x5c3a187af0fd2 0x1d3c0708119045f 0x1384143877d0166 0x59a126c16309d6) (w 0x147c29d87c10aae 0x7dc3df838b06e2 0xb242a182270226 0x9e415388f90562)) (q (w 0xad40d28a428227 0x14e41c887f282cf 0x105c03c84570a3e 0x28243f887e106e2) (w 0x1a3c35f816708ee 0x174089864f0c96 0x4cc4ba405d8efa 0x140c2714113895e)))) (q (q (q (w 0xa1c02e874f1412 0x34c27684e109de 0xb62132c4eb049a 0x1f843dd84170226) (w 0x9b634588c501a6 0x7bc1ac84170225 0x59c34588c504da 0x13843be828704ca)) (q (w 0x13ac12680d30986 0x7d403d87568227 0x6940f780110a06 0x142a008c0d30326) (w 0x443dd82d90a06 0x1743a7811301b2 0x13bc1438193050a 0x93406984ed09c2))) (q (q (w 0x140c02c401189d6 0x64c12680d30022 0xc8c3ab401189d6 0x7bc28081ff048a) (w 0x64c06982870f76 0x16a02cc01109d6 0x1404122832302f2 0x4943b1405d840a)) (q (w 0x64c101818f00f7 0x16e407341138a02 0x1eb403d40e7867e 0x13ac08980e708ce) (w 0x814214850109de 0x4402e84e109da 0x68c382407b8326 0x11a073c7f10e3e))))) (q (q (q (q (w 0x50c4c4804f02e2 0x25cc02e80e700f6 0x13ac0c98501040a 0x58c091833f0022) (w 0x17607f88a4808f 0xb640d287f105b5 0x11c069828700b2 0x13ac27684ef0022)) (q (w 0x11e24586568023 0xc8a02cc4170edd 0x168435d407b8a02 0x1eac07088f881cf) (w 0x238c03c40ff8f32 0x69c3ab41138556 0xfb2092c00f0ec6 0x3fa0b1c68d0986))) (q (q (w 0x14340f140ff8ca2 0x1fda0b3c68f0d4a 0x8406d4171958a 0x36e08c87fe8043) (w 0x24620bcc4fd1179 0x24444b3418f8b06 0x79c0f0818f0ff6 0x2142b081e903d6)) (q (w 0x12d4061802509f6 0x1f41698762831f 0x22a42e641a790be 0x14ac13f41e988a6) (w 0x13fc1f841eb8e8a 0x296c0ef8a7a83df 0xf4406181ef00fa 0xfe44ed41ef88b2)))) (q (q (q (w 0x7d622f845909fe 0x73e05981cf02e5 0xb0416a83b5101d 0x73c14387c3104e) (w 0x3ec05980d90b02 0x11641e880c300b6 0x1b409181ef08be 0x7d421d843d087e)) (q (w 0x5ca07dc04f00ae 0x99c07d41cf8326 0x15c027805b039e 0x10ec21f81ef0166) (w 0x11641e8808903ea 0x13e27f83f103de 0x1a1a07dc13d085d 0x77a0e7c583077e))) (q (q (w 0xf4402781cf077e 0x207a027c0c308b2 0x13c02d40fb81f6 0x73e28d80d2809f) (w 0x30c08580250479 0x78416b41ef809e 0x10ac06181ef01ee 0x10aa07bc04f0186)) (q (w 0x259a0f7c0c3009e 0x13ec1de823d00ae 0x30c02780f703de 0x60c0998aa4809f) (w 0x15e06d80d902fe 0x15c0c9851710bd 0x47a02bc4fb0166 0x18e0c9814f00c6))))))) (q (q (q (q (q (q (w 0x1f403184a902fd 0x115c348863300ae 0x1df421384390876 0xdcc091841101b2) (w 0x1174061802d0216 0x147202bc0db009e 0x1f0a031c4090392 0x24841a640f7833e)) (q (w 0x30c02b842a823f 0x10aa02bc04f08ba 0x30c02781c988ba 0x15c0ee81e1125e) (w 0x13e061804f005a 0x30c08780250a41 0x20843e24025809e 0x30c012842a809f))) (q (q (w 0x13fc22f85f4804b 0x3ec3c74025804a 0xeec2a640578f2e 0x4140ef811a81f7) (w 0xeec1df842501f6 0xe7407dc0250186 0x140c25e818f01b6 0xfc2087c0fb004a)) (q (w 0x940c380fb0a06 0x78411b4187821e 0x56c0ac8187005a 0x36c01280c3021e) (w 0x43c06181c8821f 0x2141e68a7a82b7 0x16c215810507e2 0x3ec087842502b6)))) (q (q (q (w 0x9601285030186 0x36c07687890015 0x3ee042815c8017 0x13fc22d84851085) (w 0x36c108410f81b6 0x57606d837082b7 0x20ba0c3c0db1111 0x36c321418f81b6)) (q (w 0x77e06d892c8393 0x256a0f7c0db1085 0x36c00641f581b6 0x1e06d8006801b) (w 0x2052101c0db0905 0x36c26f420581b6 0x93606d8a148423 0x8ea132c0db0ae1))) (q (q (w 0x36c1ed423b81b6 0x9fe06d839c84db 0x20ea140c0db09b9 0x36c424428581b6) (w 0xa7e06d8886852b 0x97a150c0db14e5 0x36c577425f81b6 0x31606d80c485a7)) (q (w 0xb8a16bc0db1291 0x36c26842d981b6 0xb7e06d8a4885b7 0xbba170c0db0d59) (w 0x36c27242e381b6 0x94e06d825285d3 0x272177c0db08e1 0x36c422409d81b6))))) (q (q (q (q (w 0xc0e06d840e85fb 0x5820f9c0db03e5 0x36c159416181b6 0xc1e06d83e28567) (w 0x1452149c0db0525 0x36c090430b81b6 0x40e06d81028243 0x8da14cc0db0531)) (q (w 0x36c27c423781b6 0xa3606d828c861f 0x51a025c0db0095 0x36c1e3414781b6) (w 0x6ee06d81ba8627 0x45a06dc0db0ee9 0xa6e1e581150536 0x5da18dc871002d))) (q (q (w 0x80c191c927004a 0x1f3c2c0877a8407 0xae615c81de8657 0x222a10cc5030431) (w 0xa2a102c323040a 0x5c3dd432d940e 0x11dc15a432f8ff2 0x18b427f88a10f6e)) (q (w 0xba15ac7b9103e 0xcde4c983bb0686 0x41e0d581ff020d 0x1c5c37c81950e65) (w 0x25f42344097812e 0x68446e43438992 0x203c28387ae86ab 0xd6640887c30f3e)))) (q (q (q (w 0xabc3be80d90475 0xd3c3308893150a 0xd7e036825d04ae 0xbf428882671049) (w 0x12144f087f507e6 0xe04236848b031e 0x1c8c3be83b302ee 0xd1406c80dd01d2)) (q (w 0x1e7c1af808b0f3e 0x22e3c38345063e 0x1d0a0bbc1ab0551 0x1c8c1998197152a) (w 0x2640a6832c8553 0x144218fc3170f3e 0xd5c148434588ee 0xd963fa844d03ae))) (q (q (w 0x118c03e81df0749 0x4aa03ec3f107ce 0x122c0df836f0446 0xcc4221412b819e) (w 0x67c10d87c28447 0x1fd4530836b8e86 0xf9c13f81c900da 0x107c22b83730e86)) (q (w 0x13ec0a584c10822 0x1d0c074868f0c16 0x52c1dd84c10192 0xdb63cf84fb0fb6) (w 0xfcc0e4850f0fe9 0x14fc17185d68393 0x75c23682751216 0x115c22882db07c2)))))) (q (q (q (q (q (w 0xf9c1b98379052a 0x26840c982430392 0x32426185e70316 0x84c20880c3083e) (w 0x1f6c0a584c1097a 0xdb4352868f09f6 0x25fc04442138776 0xde437884070392)) (q (w 0x13ec0a58009000a 0x30c26184fb05ae 0x52c25a827f083e 0x9fc28f841284ff) (w 0x2a6c182805f0822 0x9e427d814b0012 0x224183427f8f5e 0xa560a58009000a))) (q (q (w 0x16fc1508161057d 0x47c33387870426 0xc5c18a84210186 0x255c0a583bb11ae) (w 0xd9208fc0c9052a 0x1f0c059817b0abe 0x52c14a83bb023e 0x10843ed80c309f6)) (q (w 0xc1c06b86f0823f 0x20c0bc40d78822 0x2842f483e082f3 0xec54d824300d6) (w 0x14145824b0776 0x30c27d814b0012 0x32c0fa80628077 0xdac15487f509ae)))) (q (q (q (w 0x1f0c0bc874301ae 0x30c0a582fd0436 0x1f6c06480bd083e 0xee01d879f0842) (w 0xec14a897f023d 0xee06184fb0296 0x2022050c14b12fd 0xec02d827f0b06)) (q (w 0x237443c81c8817b 0xaec2a282c10de2 0x1e7c05085bf057e 0x2f404488ef0986) (w 0x1f0c183805f1536 0x13ec0a58009000a 0x16c064841f0186 0x1e7a044c7070076))) (q (q (w 0x22604480b3017a 0x1bc4477837905ad 0x22417e83bb00be 0x52c004841f0076) (w 0xee0a5830509f6 0x17e17882eb00d5 0x6a2035c49b05c1 0x25d438340898a06)) (q (w 0x8ba050c7230346 0x1f6c059879f03ae 0xd3c16a8a5c817b 0x1a4434586690d7e) (w 0x19ac36481d9003a 0xfec11c86750c76 0x138c0eb401d8656 0x7412484b3101e))))) (q (q (q (q (w 0x204405e87c304ce 0xd8426384c50992 0x1da4383805b0b06 0x105c391817d0ffa) (w 0x1f6c10685030a0a 0x1fa404481410142 0x5044ba832b0076 0x2861648354803b)) (q (w 0x203c29e8a590d75 0x2843e181bb01a2 0x11b42a986910cd2 0x1fa420b87230626) (w 0x3f40eb879f0076 0x16c044814109ee 0x743fa8707035e 0x760a089750fb6))) (q (q (w 0x7600e85011385 0x6fc189806b0205 0xcc40b0831480d7 0x16fc1968a270576) (w 0xa0c0a480050f0e 0x28627a877e8113 0x17fa05ec4f302b5 0xcac1b140c38656)) (q (w 0x32e19586748193 0x17da068c32b0fb1 0xcac2fd40d78656 0x40e195867281fb) (w 0x98208fc32b06c1 0xcac40141418656 0x23e195808e8293 0x83a0a5c32b07ad)))) (q (q (q (w 0xcac4db415b8656 0x5e619582bc82c3 0x1f20bdc32b0535 0xf3c11883bf02d2) (w 0x170401283690702 0x961a581090202 0x75203ec4fb099d 0x2cc019410189ee)) (q (w 0x4260f981c08067 0xc9a0a3c4f3028d 0x13d418541af81b6 0x7060f88222837f) (w 0xda0e4c0b305f5 0x78c3eb40378166 0x59e226816683ab 0x1b1a012c0250f0d))) (q (q (w 0x1e1c19189610112 0x27c4074025804a 0x93c1508a770582 0xcd419882311022) (w 0xc7c044832d0d3a 0x2cc3e182a7029a 0xc0a012c0250132 0xef425e820511de)) (q (w 0x2427d896709f6 0x822044c14f077a 0x78404484fb1536 0x26627d80c70112) (w 0x168c13d80d701a1 0xa7c28d409f855a 0x1c8a063c4f50a2e 0x67c0cb87f504be)))))))) (q (q (q (q (q (q (q (w 0x3463e187430866 0x45c05780130291 0x131c0a540af8092 0x143428883970026) (w 0x188c3528117022a 0xab44b780490c9e 0x52606e81990692 0x1444009813b02f5)) (q (w 0x45c0bf88650a1a 0x664311860b0d4a 0x165443f401381ba 0x35c064813b098e) (w 0x10dc066861b0c3a 0x4541cd80150162 0x561478199022e 0x642638395013d))) (q (q (w 0x219428685110276 0x189431486a902fe 0x173415780150c3e 0x4c36b864f0cb2) (w 0x11fc0cc80dd0292 0xbc1dd80988027 0x1641178060802b 0x4cc3f4877d041a)) (q (w 0x1a7413480d9020a 0x86404181b712ea 0x16040888505003a 0x64c059874f00b6) (w 0x6943e181990246 0x1604383805b0b02 0x1c8c017c1a300b6 0x6a434e40598b02)))) (q (q (q (w 0x64c10c850300b2 0x1c8a02cc05b0b02 0x16c2c080590aaa 0x1d0a02cc02f0326) (w 0x16408c8707033a 0x20c281898880b3 0x21ec15540618326 0xec40938a1b0582)) (q (w 0x3540fb877d0fd2 0x99411e83f10266 0xe403f82fd0062 0x2a5c1c2885501e2) (w 0x1ebc00e80610d3a 0x208c54a805b0b02 0x20c28185090e9e 0x16401782870326))) (q (q (w 0x18607b87428063 0xa3203fc0310232 0x1e7a04fc323023a 0x17c41ee40b185ee) (w 0x3744b740c98986 0x802066c279059e 0x14c207bc15f05ce 0xa1a088c0f90072)) (q (w 0xd429e4115805e 0x7fc27f8220822f 0x1744d18762823b 0x64c0ff84ff01f6) (w 0xb7c05d405d822a 0x17205dc4ff0902 0x454543405d828e 0x25207dc0bd00b6))))) (q (q (q (q (w 0x17602e80fb028e 0x2c003800d0235 0x16f43c480ed038e 0xc8a005c05d0e92) (w 0xf202ec23b021e 0x2a2201ec48f01f2 0x2e0058059028e 0x13fc2dc84910051)) (q (w 0x43e27f830c81f7 0x29605583df0149 0x4140c984ff1201 0xebc2dc84348157) (w 0xd9c1be8111025e 0x84401c848f070e 0x13fc069885f01f2 0x416055800b0326))) (q (q (w 0x13fc08280db0a35 0x13fc28c40db8326 0x29a06dc0db0326 0x64c0c780690102) (w 0x36c069885f0072 0x21d2082c00b0156 0x19c0ae800706fa 0x170417c400780d2)) (q (w 0x2b407d8029043a 0x3540038067814e 0x4140888129025e 0x34c42f80f90072) (w 0x2c0c984ff01b6 0x19c09740ad8156 0x64c27f80390222 0x217a033c0f90016)))) (q (q (q (w 0x64c27f80670a36 0x13fc0e780ab0016 0x19e055800b0326 0x2c0c984ff039d) (w 0x5b401e40db8156 0x1a01ec51d05c2 0x444097812901aa 0x3e401e885f0072)) (q (w 0x2c0c9806701b6 0xadc3f940078156 0x29c056810e807b 0x63c03481930072) (w 0x1c245800b10be 0x160c01e40678156 0x16c03380ad8b7a 0x1c055800b0916))) (q (q (w 0x19e05e8096800f 0x2c00380db81a6 0xb8428b40078156 0x13fc04b885f0916) (w 0xea4055800b0326 0x2f406940fb800e 0x2c07d8039017b 0x2c03340398156)) (q (w 0x10a419c40678156 0x35428b84d705c2 0x3e4094800509fe 0xe40c980670916) (w 0x19c056805a80cf 0x5a2056c00b0156 0x444097821d013a 0xa41b3815d014a)))))) (q (q (q (q (q (w 0x3e409480d5015a 0x13fc00380d30072 0x19c0c9800b10be 0x121417e40298156) (w 0x19c069885f0052 0x1e00580ab000e 0x452014c1930239 0x46a014c02901ea)) (q (w 0xa4098812102ee 0xa600384ff0106 0x29c054821f0089 0x4940c981fe8073) (w 0x13fc4a1800b000e 0x2c14b80f50326 0x64c17440298052 0x50c03280ba808b))) (q (q (w 0xcec3ab40658916 0x1474245818d00ca 0x2c0c984e903fe 0x106a022c045000e) (w 0x8cc24583890042 0x3c0f381a1050e 0x1c00584ff0eae 0x64c10c819303fe)) (q (w 0x11a007c029008a 0x13fc28d40218326 0xf6401c40458326 0x1c0c9848703be) (w 0x13fc04183470a36 0xa420480210326 0x1843fa400f801e 0xf42bf80608043)))) (q (q (q (w 0xf4135800b0646 0x217c201818f0646 0xa6007800b01a6 0xa4204806b012d) (w 0xa6007800b09fe 0x13fc04b839910bd 0x11201cc00b0326 0x15fc06840458052)) (q (w 0x3c022803d09fe 0x206401e40458016 0x3c022848b0016 0x3c0058039017a) (w 0xf5410240298052 0xa42de841d02ba 0x123c266403989fe 0x1a44748172807b))) (q (q (w 0x64c01e815d0072 0xa42de841d01de 0xdba01cc0cf09fe 0x122c09585850746) (w 0x2c0c9803910be 0xa42de800f000e 0xc8c014403981de 0x1c01c81a6807b)) (q (w 0x2c007803d0916 0xf4242848f025a 0xa42de853509fe 0x1e005800f01b6) (w 0x1ec0f089290235 0x6ac27f81ff048a 0x6c05b400b820e 0x12fc4c68511071a))))) (q (q (q (q (w 0x2344cc804901d2 0x269c32786a50d1e 0x13fc3be400f84f2 0x13fc08c83568053) (w 0x9dc0f6403989ea 0x130c0b8886f137a 0x1afc346804f0266 0x1a2c06f863312a6)) (q (w 0x140c2b587450d22 0x2cc27f87f70fd6 0x58a01ec0390052 0x18940ad4045882e) (w 0x1fa2023c6690c66 0xb541518045808a 0x1ccc15a87a48093 0x1860598049009f))) (q (q (w 0x19616a840b1021 0x1943d487770fd9 0x19e01c82d50546 0x2cc01c8061009e) (w 0x7ac3a1404f8a06 0x37c05980618e66 0x140c014803d009e 0xcc01c8048809f)) (q (w 0x254a019c03d0052 0x18cc312803f015e 0x1ce43f689370db2 0xb5415180650eba) (w 0x1bc3e3403f8072 0x2cc019803f0f72 0xbfc01e80390052 0x37c0304033809e)))) (q (q (q (w 0x140c01480b30066 0x4ec02386908067 0x37c11682d508a6 0x140c39d87bb082e) (w 0xcc3b087ef0fc2 0xe401480b3007a 0x89c0a4402989f6 0x1ec4437801704ee)) (q (w 0x5c44c7881f0266 0x384348868d0c66 0x1e84281856b0e8a 0xe43f588010eda) (w 0xce27f80290efa 0xa8c27f80450ef9 0x19c17f803e807b 0x1df401c816b007a))) (q (q (w 0x1e3a01ec4ff046a 0x1a3409e84c9021a 0x89c3978797045a 0xfe11a877d059e) (w 0x149c02b87510025 0x8b40f484ab027a 0x3a022c4170d1a 0x1a940b383450796)) (q (w 0x1e5c3d488f90c9e 0x3e022875d0fc6 0x1cc4022c4bb0aa5 0x3e007872f0e72) (w 0x1d543c887bd0025 0x4a023c7330f72 0x102c3d18771100a 0x263c0578a608027))))))) (q (q (q (w 0x24dc36c86330c4a 0x4c3ae87970fda 0x1ce4478840c8027 0x11c00b80130e5e) (w 0xf401f800f05fe 0xa43be8039046a 0x3e281803309fe 0x187c319815b065d)) (q (w 0x2e434887ab0cc2 0x754073813d0276 0x8b42068235059e 0x1cec3fb8799082e) (w 0x1d843f787e10a06 0xa43be8039001e 0x3fa007c4fb09fe 0x290c2058691065e))) (q (w 0x1d3c16784fb0fc2 0x34c0cb80df0166 0xbc281873b0fee 0xe427f800f0efa) (w 0x7c28709ea 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15034212505),(1,16711606407),(3,1761313),(5,14429708433),(6,98967590600851),(7,16644825240),(8,139103053217825),(10,14765744336),(11,139102583791803),(14,10671513712),(16,1008911880251375649),(18,4685776416824698580697774692171808),(23,6509830169),(24,127004264112161),(26,139102986379445),(27,74961924036115215426863238),(28,14966521945),(29,14698045552),(32,113643491624268673533354039),(33,5132066198220639748153957162590360),(34,27506309415035393538449430),(37,8302021240796919095448),(38,29622040257307438311915551),(40,9187437916593795047574),(41,12987052816778924843040),(42,29622040279825436784189454),(44,9664471073),(45,46),(46,127008022667406),(47,869296444452053104),(49,1013430876934185105),(53,15101313177),(55,37782510941183411803652118),(56,240186664156269352916145717279),(57,75263860388149140287922209),(60,13651032017342168522807),(62,14698487950),(63,127006478704673),(68,1794187),(69,74960115935388734656348191),(71,7707625169460437396075983185518664),(72,13651612981694099316791),(73,136902151053457),(74,1008893188151312417),(75,864778000075456545),(76,120960977551494),(77,1121523315305357481),(79,9150625515233861099672),(80,123709823385745),(81,26297162157928485549760526),(88,102266796113971),(89,1581239),(90,27506309415035391927640086),(95,14698078355),(96,102816485138579),(97,1823976541990764550),(98,7121285484550198460570),(99,123709756735648),(100,71334888480496226650529822),(101,1824012830304206920),(102,36572183006858804033962009),(105,1008911880251703329),(107,1751918947952836614),(113,436943330768311068062866956005191537016864),(115,4612231001816558919705),(117,27506309415020548453507086),(118,12953428113),(121,13959946379),(123,1121523315775037609),(126,1769933346462318598),(128,1013410532143874201),(129,14942272545964605792262),(132,8523400163738776862888),(137,29622040279825436851494950),(139,76473708666583888547807384),(140,113),(143,252569087859954016349906550816),(145,1294366),(159,14966013999),(160,34712057819312087065533747433459632737751801389090),(163,15101255873),(169,1013412731167121555),(171,842273196547981451),(176,13903901385238838151036934),(178,9335151503315867803803),(183,12987052816778589241376),(188,14315123814493904920648),(194,26297162157915291007500302),(195,139103322177696),(196,123707340349587),(200,87421510402183),(205,123709823844512),(215,1139534415481479383),(216,999886538719502471),(217,14698619081),(221,16711950529),(223,123709823844564),(224,12550848685),(228,9150454358654194024600),(232,124258371461259),(235,819738702582046743),(236,23757373539),(237,74962477654637147734556810),(238,94018043199622),(240,124804368777350),(242,14905419600110310195234),(244,36573843362474465589395478),(247,999918428516565134),(252,139104865493165),(253,1581110),(254,10847144907794660253702),(257,136904701567180),(259,1540347076943732806),(262,963853890657984601),(264,14832853192),(266,9150593986729276547159),(267,122059549622414),(268,10738720907),(269,120409476784306),(274,118210453299335),(275,1116998272919207993),(276,1826906),(277,106115422855195),(282,963870386419859479),(283,15168397498),(286,14698463374),(288,123709823656081),(291,1135044010798751913),(294,136903761952921),(296,777520038636113978410867761199),(297,15100747921),(301,206716307021912),(305,10603585566),(307,105562780344367),(310,8191340771957957787802),(311,100616052662407),(312,120409476784298),(313,842273747645841542),(314,1117015867252408409),(318,12987016787981636984849),(320,9335052420824927125704),(322,139103321989273),(323,1245208),(324,37783211944481459865616416),(326,14698619084),(328,4503237210804313755287719671758870),(329,1013431426153185422),(332,123709823656089),(334,710644683172109104193011449878),(335,123709890978001),(336,8523238036351483216022),(338,1139532766213980314),(345,1121520017172856977),(348,1013431976513429702),(360,1826846),(361,67404514350056843261575318),(363,999919527357120666),(364,120409946636442),(365,123709890977992),(370,120409006653575),(375,139103321710745),(384,1572928),(386,14698561690),(391,869298094189404320),(397,1139537714217492667),(401,15503917271),(409,684626315714240545),(411,138553633497223),(416,118208171556999),(417,37783211994024354503131168),(424,36573400654127493898756127),(428,792357796619728951528634843168),(429,75263897281644985362677856),(430,139103322177695),(431,571947945260697484803130515471),(436,122605681131654),(442,1468229558448218118),(456,136904701657289),(476,123709756719309),(481,16643981359),(482,3689727161645864124426),(484,16443465941),(489,842273747243294867),(496,138553633513674),(508,2015451),(511,1013431976714764481),(518,4464634533428104454169),(524,9298140884736309698590),(529,1400667868462891030),(536,1523770),(537,864777999538323489),(560,9113587888804125139090),(562,2398324453952576544793),(564,12987070831177367224352),(565,12618117932005862875158),(572,120960977649869),(580,8265145753853265952801),(582,299616551934913580619228512281),(586,711647913478316047),(588,120960977551547),(601,29319808824933322819051542),(603,981886980864598043),(617,2398324453952106733582),(627,1540281106246066246),(632,1013430877135913114),(658,127008023068814),(660,26297162157928486757777430),(665,27808651527870649867649046),(667,1032518465439075042392178876442),(675,9076838540037124964486),(681,1540281106246066198),(682,87971601784967),(686,100615985512583),(724,91819892490375),(764,117269494144196338226946082),(766,14315123789751604543522),(771,3449143),(774,3547451),(788,3383583),(793,3547423),(797,3187043),(808,3547447),(810,3416379),(820,3547457),(838,29319845736440270485192726),(846,80273610948720),(850,3514721),(860,849303339624973870246088081440),(863,3416435),(873,36574286124867380446691360),(884,3383667),(888,14698545350),(935,1490998),(937,837768498281513018),(949,1589820702147141702),(955,37783396371375504717447200),(958,1753174),(961,127007552954503),(963,230),(1041,122059549188238),(1045,3449209),(1050,2892063),(1055,869296444452053046),(1066,1112477079562297479),(1071,1008911880251637793),(1072,11437526296992653131814),(1073,11806479192865622130736),(1080,15503966423),(1093,127008023118026),(1097,3383607),(1104,3449175),(1107,3383639),(1110,1396148323769171990),(1111,9150593984536427307062),(1112,3416445),(1114,2064508),(1121,2015457),(1122,3416411),(1123,108862389870731),(1129,8265141263449455722638),(1143,1884387),(1144,1135043456143368222),(1148,1396148323836420118),(1165,1040455769877454919),(1178,13872496542762007986201),(1193,10551929440923711389721),(1194,16926990841650492131688462),(1199,29319698112917294823981070),(1203,8191340774706736480402),(1208,26599578134303431016497166),(1209,139101174431903),(1211,16711999710),(1212,106115422945433),(1223,10551929453568162258970),(1233,87971601760391),(1239,15503966391),(1241,1040433780786192519),(1254,1666395640714379335),(1264,122059751006406),(1272,999899733328912531),(1279,14905428604010761609222),(1282,842273197286178962),(1318,1040453573673566409),(1320,999887088878043281),(1324,138546586230896),(1328,10551929453568162258958),(1347,15033172015),(1348,1835104),(1358,122058744225951),(1369,26106183779),(1376,11806461178467179749408),(1385,1666395639909113906)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2518805 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x168408f89cd09cd 0x1ba445384c9082e 0x1eca009c4690d3e 0x1eba014c7a900de) (w 0x16c2c0813f016a 0x13fc3be80df0072 0xa8406083688067 0xf6007800305ba)) (q (w 0x3dc006810b05a5 0x3c00184ff007a 0x13fc1e9810a801b 0x16c2c08024807b) (w 0xc01c800d007a 0xcc3c3800f02fa 0x3ac164835e8007 0x1df409f879f0f86))) (q (q (w 0xe402d858109fe 0xb4427d87870006 0xc28180d28007 0xbb4021400389ea) (w 0x17cc05a8753067e 0x1df401c8017001e 0x2cc11a812309fe 0x147c1c8400d89fe)) (q (w 0x167c2d585970946 0x26c17985590ba6 0x154c34586bf001a 0x3c01c85f3082e) (w 0x13fc05982350efa 0x3b413e86f6801b 0x1a7c05a87ab0f5e 0x13fc3be8553114e)))) (q (q (q (w 0x1a342bb80c8804b 0x3419e80250e76 0x2cc11a877d0072 0x3611484ff002e) (w 0x16a012c0290f55 0xc4413b82b104ba 0x1a44328874f064a 0x1df411a80390aa6)) (q (w 0x312014c4ff0166 0x4cc01280290212 0x91c07580b512a6 0x1a44319800f001a) (w 0x1df411a80390aa6 0xa627f80030166 0xce39d84190d19 0x254c014822b0049))) (q (q (w 0x1a443198033016a 0x8d43be80390aa6 0xc00680b309fe 0x1e1c27d85030452) (w 0x24c1ad400d89ea 0x3c03980950912 0x140c00681930006 0x18fa001c28709ea)) (q (w 0x14ca006c1fd0186 0x105c09e880102f2 0x85423a847301d2 0x22b2007c77d115e) (w 0x3a405a402581d2 0x13d400080028053 0xe12d88008003 0x17d2019c001135d))))) (q (q (q (q (w 0x11d401440398002 0xfe2618350807b 0x1df2021c06d12bd 0x11e23684750646) (w 0x126019808b00b5 0xa40268ab3001d 0x9e43fb877d082e 0x464024400f8f42)) (q (w 0xc8c1c082b88093 0x67c544404d8002 0x94c391404f8092 0x5f408c80578866) (w 0x126024804f032e 0xc8c02e846d0085 0x12602483008087 0x13e02d85810115))) (q (q (w 0xb641f981330085 0xc8c1c0888b091e 0xf240b240438776 0x13540c381bf09e2) (w 0xa7c52640618776 0xf9a032c00105b6 0x19e0008379080e 0x25a034c2110131)) (q (w 0x40c9806b0142 0x1ce024878680df 0x23a030c28d00c1 0x1ee287850d0726) (w 0x5bc26183f30029 0x4cc148401580a6 0x25da029c00102fe 0x74c00640838002)))) (q (q (q (w 0x23e409a82b10416 0x20d4029400d84f2 0xf2c06589fe80a7 0x143420a838d003e) (w 0x25c400184550a22 0x4cc20883048007 0x96428f83090b3a 0x181c012805b046e)) (q (w 0x18ac31686550d7e 0x1a200fc27914c2 0x1b411e807d070a 0x1df40fd83bb003e) (w 0x5423a8052803f 0xa341ff40538776 0x14c3d583b900ca 0x2cc3c780e90776))) (q (q (w 0x7c3d880010efa 0x257c0268a88803f 0x9b403683f30266 0xeec0d9823d0de2) (w 0x7c191846d0702 0x82c001401f8002 0x181c450869f004a 0x255431686291056)) (q (w 0xe13c80e914c2 0x58432786a504f9 0x3609a8139001a 0x6400d84230561) (w 0x165441589348033 0x29844b889550c5a 0xd4a00dc2cf01d2 0x7e419f81bd107e)))))) (q (q (q (q (q (w 0x2d400982350f46 0x1d343d088af0f2e 0x196282817d0166 0xf63f4803d101d) (w 0x1d7414e800d131d 0xc014806d0032 0xe000827901d2 0xc10a8475001d)) (q (w 0x1df4032803d0b02 0x14d443885050166 0xe2188001003e 0x1c8c3be803f0531) (w 0x1ebc40780cd009a 0x1fd43cf84b70fd2 0x1604001801f0166 0x4035400380b6))) (q (q (w 0x44bb8002801b 0xee414680c68007 0xb92007c0070326 0x1fd434e80590102) (w 0x22400785810076 0x204200cc05b0006 0x154c264868b0a6e 0x7e26182750fea)) (q (w 0xa6438381950e45 0xd44261801f0482 0x1ebc40784b70fd2 0x1d3c07480190b02) (w 0xc003877d0166 0x7bc097401f80b6 0xac011802700a2 0x42db854f0a8e)))) (q (q (q (w 0x61412e85288047 0x1944012402781d2 0x1e402a86c504ba 0x9c1b980230a3e) (w 0x105c0cc828705ea 0x2c425b87e90fea 0x1df40c985810f5e 0x2cc001874f000e)) (q (w 0x6ec00c801f00b6 0x2942001c787003e 0x2fc0c540198002 0x8f200fc00102aa) (w 0x21544d1808708c2 0xfe411b801f03c2 0x48a00fc0890166 0x9600f80238006))) (q (q (w 0xcfc01a805f0391 0x1fa408f84c312e6 0x16043fa82750ed2 0x25dc3be81f900b6) (w 0x43c3853510e2 0x1a72013c023004a 0xa61c08225118e 0x8342aa82190d39)) (q (w 0x1324014877d023e 0x1fd440887690fd2 0x14d402d8581003a 0x9c01180250f0e) (w 0x5641e08966804b 0x1ea004c0010012 0x6b4011402788fa 0x428c4025804a))))) (q (q (q (q (w 0xae00083f08053 0x234a01ac0010315 0x44f0403d8002 0x1460008280807f) (w 0x27c202ac0010361 0x441140658002 0x1ae00082d680d3 0x2a7203cc0010549)) (q (w 0x410b407b8002 0x23600089668103 0xc6a047c0010565 0x6bc0cd40018002) (w 0x13ac08b409389aa 0x18204ac1b912e6 0x18626a809308f2 0x1df411a82cf0089))) (q (q (w 0x61c026870d08da 0xc39880b3050a 0xc3a280610e72 0x1341dc828c808b) (w 0x10343be4061818e 0x1ce400681470e1a 0x1d1402288f100c2 0x252022c1c50006)) (q (w 0x343914093850a 0x29643f4840d012b 0x24c02d8581101e 0x6e400f804d0efa) (w 0x24e003877c803f 0x1c8c0a180550d39 0x7402c802f0032 0x940c985810fea)))) (q (q (q (w 0x11400cc02300b6 0x1d0c2bf87410376 0x62001c0190006 0xe0018787003e) (w 0x1d3c00181bb0031 0x229c10340038166 0x8f434f805106e6 0x11d41dd801500fa)) (q (w 0xa4c0144015810e 0xf8404c40198812 0x23a00fc3bb066e 0x4ec1e240238386) (w 0xa6275806e804b 0xc02022c0e30eed 0x2140ed40518006 0x1a94288803d07e6))) (q (q (w 0x199c02383230702 0x740018267069e 0x98c00585bd0fea 0xb2c00187870092) (w 0x2e02d80510b02 0x24402081f71235 0x1ba4415886108a2 0x19843328893114e)) (q (w 0x76412a8112807b 0xd3c18c85f90c76 0x14d420b803d1582 0x1a7201ec2cb04f2) (w 0xf43f48009002a 0x1df413a87771022 0x1ff400e87f50016 0x98c16585810ed2))))))) (q (q (q (q (q (q (w 0xc3c3804900b6 0x16c1e180510862 0x1ae423587e88013 0x11b4025872303ae) (w 0xa9c275835d05de 0xd62005c5810596 0x1df40058811008a 0xa9c1658581009a)) (q (w 0x1e1c024805b04c6 0x2421882790006 0x2602d83c300a2 0x16c1318031150d) (w 0x2400187870092 0xccc00880a08017 0x232008c19305de 0x94443140158776))) (q (q (w 0xc7433486510c1a 0x1fa428f82368063 0xc43628ad30b32 0x1604008881114b2) (w 0xb2c005843104f2 0x1e1c024805b04c6 0x14400480930006 0x143a004c05b0786)) (q (w 0x1a7c36f834d0282 0x1244191400b8cc2 0xc604187868023 0x160401040098012) (w 0x10fc06784268043 0xf6270807902ea 0x1061c080810405 0x1e1c00480330e5d)))) (q (q (q (w 0x1d3a001c00300e6 0x1dac0b740458012 0xfcc3f4877d06e6 0x21404485250056) (w 0x7434e83bf01e6 0x1e1c02d80470b02 0x16c4d98a870006 0xf0c02280030f0e)) (q (w 0x1e1c2df88c300b6 0x86401b4045808a 0xc0c9826f00ca 0x1e1c00480450e9e) (w 0x2613880038062 0xa01bc1510005 0xca40014045828a 0x12619a8002808f))) (q (q (w 0xa025c3150005 0x25e4001405182a6 0x16603d800280ab 0xa032c4990005) (w 0x55c001406f83a2 0x1e6502800280e7 0xa03dc21b0005 0x40014017802e)) (q (w 0x1f613980028003 0xa2001c1c10005 0x6200bc007002e 0x12401e4019839a) (w 0x132401384688053 0x18a434f862b1162 0x134c12a82ae804f 0xc0201ec0dd0592))))) (q (q (q (q (w 0x13a000c7870002 0x600081230062 0x18200dc47b0035 0x100c13340498396) (w 0x80c391803f09a6 0x1f0c02d83810022 0xec01b80148023 0x12b4012850e807f)) (q (w 0x96264846f0a66 0x94006c00d0fe9 0x105c2a980a3071e 0xf4391803f0fd2) (w 0x231430388a10d3e 0x2984315862d0c52 0x22c008877d01d2 0x16c2c087fd0f86))) (q (q (w 0xe140f04011916a 0x22400f803b047a 0x115c453800a804b 0x11bc2fe83750642) (w 0x47c16382c308e6 0x1fd433d84c900e2 0x4dc01180d701fa 0x1ff402d807700ea)) (q (w 0x1fa420b80e90ed2 0x132403187f48017 0x105c00585330986 0x1df407480250fd2) (w 0x1a43918041049a 0x1f0c24a84650116 0x16c2c0825d04ae 0x4403688b50a6a)))) (q (q (q (w 0x27a005c7870002 0x39408140118086 0x60416682c503ca 0x9c369823f0306) (w 0x1fa426483430512 0xc8c3fa846d0022 0x203c3b487fd009a 0x14c02487f48023)) (q (w 0x32011c083101e 0x1c8c01187e9004e 0x1df40748a610036 0x1ff44078a590022) (w 0x22d402d80830b02 0x11b42468722801b 0x4a008c32300ba 0x1324008877d04ea))) (q (q (w 0x1fa400c8a590fea 0x1da424a880f004a 0x22d402d80830b02 0x4005800d00da) (w 0x63a781230f0e 0x1e1a005c3bf00dd 0xa2000c0010066 0x3c000400d806e)) (q (w 0x24023830e801f 0x34069400980f6 0x40038193001e 0xdc033806a800f) (w 0x36000885f0776 0x1c00688ef003d 0x135c1dd8064800f 0x64c0044007800e)))))) (q (q (q (q (w 0x16a003c0070002 0x152004c0010042 0xc017872300be 0x2405985810fea) (w 0x15a001c00100b6 0x16c2c087c3032e 0x252004c0030002 0x20c20b880f01ce)) (q (w 0x1d3c2c088110fd2 0xc00b80090166 0x1c000809300b6 0x1e2000c1230f0e) (w 0x159c03c400383ba 0x16a4043802b0a9e 0x1a72003c005070a 0x1fd2003c00700e6))) (q (q (w 0x262c0878700fe 0x36407884b30e45 0x1e0c0c887e907e6 0x16f40ee877d002a) (w 0x4003807900e6 0x1e1c02287f50066 0x402d8581003a 0xa003c05b0012)) (q (w 0x1a001c00100e6 0x2003c00100b2 0x774025400980b2 0x160400e400d80fa) (w 0x3e000805b0006 0x2e005803311dd 0x3c00581890019 0x2005c0070002)))) (q (q (w 0x7a2006c00b0682 0x203c391841708f6 0x152c2a885810fd2 0xac2b380390b86) (w 0x64400a80d9005a 0x16c03c80870b52 0x1df400580050002 0x15740188227001a)) (q (w 0xa002c0010016 0x4040da803501e2 0x1c000800500a2 0x80450012) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h78 h87 h95 h97 h103 h117 h120 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2518805 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4149,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z952,(R u103 Z2039 103),Z3327⟩,⟨(R u103 Z333 103),Z1267,Z2250,Z3663⟩,⟨Z554,Z1452,(R u127 Z2427 127),Z3909⟩,⟨(R (R Z748 u31 31) u47 47),(R u103 Z1789 103),(R u63 (R u55 Z2815 55) 63),(R Z4025 u87 87)⟩⟩,⟨⟨(R u65 Z115 65),(R u82 Z1009 82),Z2103,Z3434⟩,⟨Z395,(R u82 Z1331 82),Z2270,Z3759⟩,⟨Z603,Z1515,(R Z2511 u53 53),Z3934⟩,⟨Z794,(R u98 Z1828 98),(R u57 Z2966 57),Z4048⟩⟩,⟨⟨Z185,(R u82 Z1103 82),(R u98 Z2154 98),Z3525⟩,⟨(R u65 Z446 65),Z1394,(R Z2328 u125 125),Z3837⟩,⟨(R u78 Z645 78),(R u78 Z1545 78),Z2628,Z3975⟩,⟨(R u78 Z817 78),(R u117 Z1898 117),(R u127 Z3063 127),Z4073⟩⟩,⟨⟨Z244,Z1184,Z2216,Z3614⟩,⟨Z522,Z1426,(R u78 Z2365 78),Z3874⟩,⟨Z670,(R u34 Z1719 34),(R u117 Z2732 117),Z3999⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1948 98),(R (R Z3199 u61 61) u64 64),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4154 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,Z970,(R u103 Z2046 103),Z3335⟩,⟨(R Z347 u87 87),Z1288,Z2255,Z3716⟩,⟨Z558,(R (R Z1473 u31 31) u61 61),Z2448,Z3916⟩,⟨Z772,(R Z1796 u97 97),(R u55 Z2862 55),(R (R Z4030 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z127 65),Z1023,(R (R Z2115 u97 97) u121 121),Z3460⟩,⟨Z403,Z1344,Z2283,Z3764⟩,⟨Z613,(R u78 Z1529 78),(R u34 (R u18 Z2560 18) 34),Z3961⟩,⟨(R u78 Z804 78),(R u98 Z1838 98),Z2991,Z4055⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1113 82),(R u98 Z2161 98),Z3572⟩,⟨(R u65 Z452 65),Z1400,Z2332,Z3848⟩,⟨(R u78 Z650 78),(R (R Z1628 u31 31) u64 64),(R Z2642 u119 119),(R Z3981 u87 87)⟩,⟨Z821,(R u34 Z1911 34),(R (R Z3092 u59 59) u64 64),Z4083⟩⟩,⟨⟨(R u78 Z288 78),Z1192,Z2221,Z3619⟩,⟨Z531,Z1430,(R u78 Z2370 78),Z3881⟩,⟨(R u78 Z704 78),(R u98 Z1737 98),(R (R (R u117 Z2747 117) u119 119) u125 125),(R Z4009 u120 120)⟩,⟨(R u82 Z902 82),(R u103 Z2006 103),Z3223,(R Z4129 u120 120)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4164 u120 120),Z88,Z88⟩,(R u18 Z984 18),Z2064,Z3351⟩,⟨Z377,(R u18 Z1299 18),Z2259,Z3724⟩,⟨Z565,(R (R Z1496 u95 95) u125 125),(R (R Z2460 u47 47) u64 64),(R Z3922 u87 87)⟩,⟨(R Z776 u95 95),(R u34 Z1802 34),(R u55 Z2869 55),Z4035⟩⟩,⟨⟨Z139,(R u117 Z1069 117),(R u34 Z2125 34),Z3465⟩,⟨(R u1 Z414 1),(R (R Z1367 u31 31) u59 59),(R (R Z2300 u47 47) u61 61),Z3793⟩,⟨Z617,(R u78 Z1534 78),(R u98 (R u82 Z2586 82) 98),Z3965⟩,⟨Z808,Z1852,(R Z3013 u121 121),Z4063⟩⟩,⟨⟨(R u65 Z225 65),Z1130,(R (R Z2191 u47 47) u59 59),Z3579⟩,⟨(R u78 Z491 78),Z1407,Z2356,Z3859⟩,⟨(R u78 Z654 78),(R (R Z1654 u95 95) u128 128),Z2647,Z3985⟩,⟨Z830,(R u34 Z1923 34),(R Z3118 u128 128),Z4099⟩⟩,⟨⟨Z305,Z1222,Z2226,Z3635⟩,⟨Z543,Z1437,(R u127 Z2411 127),Z3899⟩,⟨(R u78 Z718 78),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2753,Z4015⟩,⟨(R u82 Z910 82),(R (R u103 Z2010 103) u119 119),(R (R Z3227 u125 125) u128 128),Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z999 82),(R u57 Z2080 57),Z3395⟩,⟨Z383,(R u82 Z1323 82),Z2266,Z3739⟩,⟨Z592,Z1501,(R Z2485 u128 128),Z3929⟩,⟨Z784,(R u34 Z1814 34),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4041⟩⟩,⟨⟨Z172,(R u18 Z1087 18),(R u98 Z2145 98),Z3493⟩,⟨(R u1 Z426 1),(R Z1389 u95 95),(R Z2323 u125 125),Z3823⟩,⟨Z632,Z1539,(R u55 Z2606 55),Z3971⟩,⟨Z813,(R u117 Z1886 117),(R u127 Z3050 127),Z4069⟩⟩,⟨⟨(R u65 Z232 65),(R u55 Z1142 55),Z2200,Z3596⟩,⟨Z512,Z1421,Z2361,Z3864⟩,⟨Z659,(R u34 (R u1 Z1663 1) 34),Z2682,Z3991⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1938 98),(R Z3122 u128 128),Z4117⟩⟩,⟨⟨(R Z323 u39 39),(R u57 Z1248 57),Z2231,Z3642⟩,⟨Z547,Z1442,(R u127 Z2420 127),Z3903⟩,⟨(R u78 Z722 78),(R u103 Z1778 103),(R u117 Z2789 117),(R Z4019 u87 87)⟩,⟨Z934,Z2028,Z3318,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4150,(R u65 Z24 65),(R u65 Z24 65)⟩,Z963,(R u103 Z2041 103),Z3328⟩,⟨(R u103 Z335 103),Z1273,Z2252,Z3665⟩,⟨Z555,(R (R Z1469 u31 31) u61 61),(R u127 (R u103 Z2428 103) 127),Z3910⟩,⟨(R (R Z749 u31 31) u47 47),(R u103 Z1790 103),(R u63 (R u55 Z2824 55) 63),(R Z4026 u87 87)⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1010 82),(R (R Z2111 u97 97) u121 121),Z3437⟩,⟨Z399,(R u82 Z1332 82),Z2271,Z3760⟩,⟨Z604,(R Z1525 u14 14),(R (R Z2538 u97 97) u121 121),(R Z3936 u120 120)⟩,⟨Z795,(R u98 Z1829 98),(R u57 Z2968 57),Z4049⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1107 82),(R u98 Z2157 98),Z3540⟩,⟨(R u65 Z447 65),Z1395,Z2329,Z3840⟩,⟨(R u78 Z646 78),(R u78 Z1546 78),Z2630,(R Z3977 u120 120)⟩,⟨(R u78 Z818 78),Z1905,(R Z3068 u121 121),(R Z4075 u120 120)⟩⟩,⟨⟨(R u78 Z275 78),Z1187,Z2217,Z3615⟩,⟨Z525,Z1427,Z2367,Z3875⟩,⟨(R u78 Z698 78),(R u34 (R Z1729 u2 2) 34),(R u117 Z2733 117),Z4000⟩,⟨(R u18 Z896 18),(R u98 Z1949 98),(R (R Z3200 u61 61) u64 64),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4156,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z972 18),Z2052,Z3337⟩,⟨Z353,(R u18 Z1293 18),Z2256,Z3718⟩,⟨Z560,Z1478,(R (R Z2456 u47 47) u64 64),Z3917⟩,⟨(R Z773 u95 95),Z1799,(R u55 Z2863 55),(R Z4032 u87 87)⟩⟩,⟨⟨(R u65 Z128 65),Z1037,(R (R Z2116 u97 97) u121 121),Z3462⟩,⟨Z404,(R (R Z1363 u31 31) u59 59),Z2285,Z3765⟩,⟨Z614,Z1530,(R u34 (R u18 Z2561 18) 34),Z3962⟩,⟨(R u78 Z805 78),(R u98 Z1839 98),Z3003,Z4056⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1115 82),(R u98 Z2163 98),Z3574⟩,⟨Z455,Z1401,Z2337,Z3849⟩,⟨(R u78 Z651 78),(R (R Z1629 u31 31) u64 64),(R Z2643 u119 119),(R Z3982 u87 87)⟩,⟨Z822,(R u34 Z1916 34),(R (R Z3094 u59 59) u64 64),Z4085⟩⟩,⟨⟨(R Z296 u66 66),Z1196,Z2222,Z3620⟩,⟨Z539,Z1432,(R u78 Z2371 78),Z3895⟩,⟨(R u78 Z713 78),(R u98 Z1739 98),(R (R (R u117 Z2748 117) u119 119) u125 125),(R Z4010 u120 120)⟩,⟨(R u82 Z903 82),(R (R u103 Z2007 103) u119 119),(R (R Z3224 u125 125) u128 128),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4167,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z985 18),Z2065,Z3357⟩,⟨Z378,(R u18 Z1305 18),Z2261,Z3733⟩,⟨Z584,(R (R Z1497 u95 95) u125 125),Z2474,Z3923⟩,⟨Z777,(R u34 Z1810 34),Z2872,Z4036⟩⟩,⟨⟨Z158,(R Z1070 u87 87),(R u34 Z2126 34),Z3467⟩,⟨(R u1 Z417 1),Z1370,(R (R Z2302 u47 47) u61 61),Z3794⟩,⟨Z618,Z1535,(R u98 (R u82 Z2587 82) 98),Z3966⟩,⟨Z809,(R (R Z1875 u39 39) u53 53),(R Z3015 u121 121),Z4064⟩⟩,⟨⟨(R u65 Z226 65),(R u55 Z1133 55),(R (R Z2193 u47 47) u59 59),Z3589⟩,⟨(R u78 Z497 78),Z1412,Z2357,Z3860⟩,⟨Z656,(R (R Z1655 u95 95) u128 128),Z2664,Z3986⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1932 98),(R Z3119 u128 128),Z4101⟩⟩,⟨⟨Z308,Z1225,Z2228,Z3637⟩,⟨Z544,Z1438,(R u127 Z2414 127),(R Z3900 u87 87)⟩,⟨(R u78 Z719 78),Z1746,(R Z2776 u53 53),Z4016⟩,⟨(R u82 Z914 82),Z2011,(R u127 Z3258 127),Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1000 82),Z2091,Z3412⟩,⟨Z386,(R u82 Z1325 82),Z2267,Z3741⟩,⟨Z595,Z1502,(R Z2486 u128 128),Z3930⟩,⟨Z785,(R u34 Z1815 34),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4042⟩⟩,⟨⟨Z175,(R u18 Z1089 18),(R u98 Z2148 98),Z3495⟩,⟨(R u65 Z434 65),(R Z1390 u95 95),(R Z2325 u125 125),Z3830⟩,⟨Z633,(R u78 Z1540 78),(R u55 Z2607 55),Z3972⟩,⟨(R u78 Z814 78),(R u117 (R u103 Z1892 103) 117),(R u127 Z3051 127),Z4070⟩⟩,⟨⟨(R u65 Z233 65),(R u55 Z1145 55),Z2205,Z3602⟩,⟨Z513,Z1423,(R u78 Z2362 78),Z3866⟩,⟨Z660,(R u34 (R u1 Z1666 1) 34),Z2693,Z3996⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1942 98),Z3177,(R Z4120 u120 120)⟩⟩,⟨⟨Z328,(R u57 Z1251 57),Z2233,Z3644⟩,⟨Z548,Z1444,(R u127 (R u103 Z2422 103) 127),Z3904⟩,⟨(R u78 Z723 78),(R u103 Z1779 103),Z2799,(R Z4020 u87 87)⟩,⟨Z935,Z2029,Z3319,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4151,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z964 u87 87),(R u103 Z2042 103),Z3331⟩,⟨(R u103 Z341 103),(R Z1285 u121 121),Z2253,Z3670⟩,⟨Z556,(R (R Z1470 u31 31) u61 61),Z2435,Z3911⟩,⟨(R (R Z750 u31 31) u47 47),(R u103 Z1791 103),(R u55 (R (R Z2829 u39 39) u53 53) 55),(R Z4027 u87 87)⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1011 82),(R Z2112 u97 97),Z3439⟩,⟨Z400,Z1337,Z2275,Z3762⟩,⟨Z609,Z1527,(R u34 (R u18 Z2551 18) 34),Z3938⟩,⟨Z796,(R u98 Z1836 98),(R u57 Z2971 57),Z4050⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1108 82),(R u98 Z2158 98),Z3543⟩,⟨(R u65 Z449 65),Z1398,Z2330,Z3841⟩,⟨(R u78 Z647 78),Z1606,Z2636,Z3979⟩,⟨(R u78 Z819 78),(R u34 Z1906 34),Z3071,Z4077⟩⟩,⟨⟨(R u78 Z282 78),Z1190,Z2218,Z3616⟩,⟨Z529,Z1428,(R u78 Z2368 78),Z3878⟩,⟨(R u78 Z700 78),(R u98 Z1735 98),(R u117 Z2736 117),Z4005⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1950 98),(R (R Z3201 u61 61) u64 64),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4157,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z981 18),Z2055,Z3339⟩,⟨Z363,(R u18 Z1296 18),Z2257,Z3719⟩,⟨Z562,Z1479,(R (R Z2458 u47 47) u64 64),Z3919⟩,⟨(R Z774 u95 95),(R u34 Z1800 34),(R u55 Z2865 55),(R Z4033 u87 87)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1046 u53 53),(R u34 Z2119 34),Z3463⟩,⟨Z405,(R (R Z1364 u31 31) u59 59),(R (R Z2297 u47 47) u61 61),Z3769⟩,⟨Z615,(R u78 Z1532 78),(R u98 (R u82 Z2577 82) 98),(R Z3963 u87 87)⟩,⟨(R u78 Z806 78),(R u98 Z1841 98),Z3004,Z4058⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1119 82),Z2170,Z3575⟩,⟨(R (R Z484 u2 2) u14 14),Z1403,Z2341,Z3854⟩,⟨(R u78 Z652 78),(R (R Z1630 u31 31) u64 64),(R Z2645 u119 119),Z3983⟩,⟨Z823,(R u34 Z1917 34),(R (R Z3096 u59 59) u64 64),Z4091⟩⟩,⟨⟨Z300,Z1199,Z2223,Z3632⟩,⟨Z541,Z1433,(R u78 Z2374 78),Z3897⟩,⟨(R u78 Z715 78),(R u98 Z1740 98),(R (R (R u117 Z2750 117) u119 119) u125 125),Z4013⟩,⟨(R u82 Z906 82),(R (R u103 Z2008 103) u119 119),(R (R Z3225 u125 125) u128 128),Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z997 82),(R u57 Z2067 57),Z3385⟩,⟨Z379,(R u82 Z1316 82),Z2262,Z3735⟩,⟨Z588,(R (R Z1499 u95 95) u125 125),(R Z2482 u128 128),Z3924⟩,⟨Z782,(R u34 Z1811 34),(R u57 Z2922 57),Z4039⟩⟩,⟨⟨Z159,Z1076,(R u34 Z2135 34),Z3488⟩,⟨(R u1 Z423 1),Z1381,Z2307,Z3816⟩,⟨Z630,(R u78 Z1536 78),Z2594,Z3967⟩,⟨Z810,(R u103 Z1880 103),(R Z3016 u121 121),Z4065⟩⟩,⟨⟨(R u65 Z227 65),(R u55 Z1136 55),(R (R Z2195 u47 47) u59 59),Z3591⟩,⟨(R u78 Z498 78),Z1413,Z2358,Z3861⟩,⟨Z657,(R (R Z1656 u95 95) u128 128),Z2670,Z3987⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1936 98),(R Z3120 u128 128),Z4114⟩⟩,⟨⟨Z314,(R (R Z1231 u87 87) u120 120),Z2229,Z3639⟩,⟨Z545,Z1439,(R u127 (R u103 Z2416 103) 127),Z3901⟩,⟨(R u78 Z720 78),(R Z1769 u39 39),(R u117 Z2787 117),(R Z4017 u87 87)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2025,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),(R Z4137 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1007 82),Z2094,Z3417⟩,⟨Z388,(R u82 Z1328 82),Z2268,Z3756⟩,⟨Z597,Z1504,(R Z2487 u128 128),Z3931⟩,⟨Z786,(R u98 Z1826 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4043⟩⟩,⟨⟨Z176,(R u18 Z1093 18),(R u98 Z2151 98),Z3496⟩,⟨(R u65 Z441 65),(R Z1392 u95 95),(R Z2326 u125 125),Z3833⟩,⟨Z634,Z1541,(R u55 Z2613 55),Z3973⟩,⟨(R u78 Z815 78),(R u103 Z1893 103),(R u127 Z3061 127),Z4071⟩⟩,⟨⟨(R u65 Z237 65),(R u55 Z1148 55),Z2211,Z3603⟩,⟨Z518,Z1424,Z2363,Z3868⟩,⟨Z663,(R u34 (R u1 Z1668 1) 34),(R Z2696 u120 120),Z3997⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1943 98),Z3196,Z4122⟩⟩,⟨⟨(R u103 Z330 103),Z1256,Z2235,Z3651⟩,⟨Z550,Z1446,(R u127 Z2424 127),Z3907⟩,⟨Z724,Z1781,(R Z2805 u120 120),(R Z4023 u87 87)⟩,⟨Z940,Z2031,Z3321,(R Z4145 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4152,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z966 u87 87),(R u103 Z2044 103),Z3333⟩,⟨(R u103 Z344 103),(R Z1286 u121 121),Z2254,Z3694⟩,⟨Z557,(R (R Z1471 u31 31) u61 61),Z2446,(R Z3914 u120 120)⟩,⟨Z761,Z1792,(R u55 Z2860 55),(R Z4028 u87 87)⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1012 82),(R (R Z2114 u97 97) u121 121),Z3445⟩,⟨Z401,Z1341,Z2276,Z3763⟩,⟨Z612,Z1528,(R u34 (R u18 Z2557 18) 34),Z3939⟩,⟨Z797,(R u98 Z1837 98),Z2978,Z4054⟩⟩,⟨⟨(R u1 Z199 1),(R u82 Z1109 82),(R u98 Z2160 98),Z3561⟩,⟨(R u65 Z450 65),Z1399,Z2331,Z3847⟩,⟨(R u78 Z648 78),Z1617,(R Z2641 u119 119),Z3980⟩,⟨Z820,(R u34 Z1910 34),Z3087,Z4078⟩⟩,⟨⟨(R u78 Z287 78),Z1191,Z2219,Z3618⟩,⟨Z530,Z1429,Z2369,Z3879⟩,⟨(R u78 Z701 78),(R u98 Z1736 98),(R u117 Z2745 117),Z4006⟩,⟨(R u82 Z901 82),(R (R u103 Z2005 103) u119 119),Z3222,Z4127⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4163 u120 120),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z982 18),(R Z2063 u120 120),Z3341⟩,⟨Z374,(R u18 Z1297 18),Z2258,Z3722⟩,⟨Z564,(R (R Z1495 u95 95) u125 125),(R (R Z2459 u47 47) u64 64),Z3921⟩,⟨(R Z775 u95 95),(R u34 Z1801 34),(R u55 Z2866 55),Z4034⟩⟩,⟨⟨(R u65 Z130 65),(R u117 Z1058 117),(R u34 Z2122 34),Z3464⟩,⟨(R u1 Z411 1),(R (R Z1366 u31 31) u59 59),(R (R Z2299 u47 47) u61 61),Z3773⟩,⟨Z616,Z1533,(R u98 (R u82 Z2583 82) 98),Z3964⟩,⟨(R u78 Z807 78),Z1850,Z3007,(R Z4061 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1120 82),Z2174,Z3578⟩,⟨(R u78 Z486 78),Z1404,Z2343,Z3858⟩,⟨(R u78 Z653 78),(R (R Z1631 u31 31) u64 64),(R Z2646 u119 119),Z3984⟩,⟨Z828,(R u34 Z1922 34),Z3111,(R Z4095 u120 120)⟩⟩,⟨⟨Z302,Z1202,Z2224,Z3633⟩,⟨Z542,Z1436,(R u78 Z2375 78),Z3898⟩,⟨(R u78 Z716 78),(R u98 Z1742 98),(R (R (R u117 Z2752 117) u119 119) u125 125),Z4014⟩,⟨(R u82 Z907 82),(R (R u103 Z2009 103) u119 119),(R (R Z3226 u125 125) u128 128),Z4133⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u82 Z998 82),(R u57 Z2076 57),Z3392⟩,⟨Z380,(R u82 Z1319 82),Z2265,Z3737⟩,⟨Z590,Z1500,(R Z2484 u128 128),Z3925⟩,⟨Z783,(R u34 Z1812 34),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4040⟩⟩,⟨⟨(R Z165 u2 2),(R u18 Z1081 18),(R u34 Z2137 34),Z3489⟩,⟨(R u1 Z424 1),(R Z1388 u95 95),Z2320,Z3820⟩,⟨Z631,(R u78 Z1538 78),(R u55 Z2595 55),Z3970⟩,⟨Z811,(R u117 (R u103 Z1881 103) 117),(R u127 Z3049 127),Z4068⟩⟩,⟨⟨(R u65 Z231 65),(R u55 Z1139 55),(R (R Z2196 u47 47) u59 59),Z3595⟩,⟨(R Z509 u66 66),Z1414,(R u78 Z2359 78),Z3863⟩,⟨Z658,(R (R Z1657 u95 95) u128 128),Z2681,Z3988⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1937 98),Z3121,Z4115⟩⟩,⟨⟨Z317,Z1235,Z2230,Z3641⟩,⟨Z546,Z1440,(R u127 Z2418 127),Z3902⟩,⟨(R u78 Z721 78),(R u103 Z1777 103),(R u117 Z2788 117),(R Z4018 u87 87)⟩,⟨Z917,Z2026,Z3317,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1008 82),Z2097,Z3432⟩,⟨Z389,(R u82 Z1329 82),Z2269,Z3758⟩,⟨Z598,Z1513,Z2488,Z3933⟩,⟨Z787,(R u98 Z1827 98),Z2965,(R Z4046 u120 120)⟩⟩,⟨⟨Z184,(R u18 Z1094 18),(R u98 Z2152 98),Z3505⟩,⟨(R u65 Z443 65),(R Z1393 u95 95),(R Z2327 u125 125),Z3835⟩,⟨(R Z643 u14 14),(R u78 Z1542 78),Z2623,Z3974⟩,⟨(R u78 Z816 78),(R u117 (R u103 Z1894 103) 117),(R u127 Z3062 127),Z4072⟩⟩,⟨⟨(R u65 Z238 65),(R Z1150 u31 31),Z2212,Z3613⟩,⟨Z519,Z1425,(R u78 Z2364 78),Z3873⟩,⟨Z664,(R u34 (R u1 Z1669 1) 34),(R Z2699 u120 120),Z3998⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1944 98),(R (R Z3198 u61 61) u64 64),Z4123⟩⟩,⟨⟨Z331,Z1262,Z2242,Z3661⟩,⟨Z551,Z1447,(R u127 (R u103 Z2425 103) 127),Z3908⟩,⟨(R (R Z747 u31 31) u47 47),Z1782,(R u63 (R u55 Z2811 55) 63),(R Z4024 u87 87)⟩,⟨Z951,(R Z2034 u39 39),Z3325,(R Z4146 u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
