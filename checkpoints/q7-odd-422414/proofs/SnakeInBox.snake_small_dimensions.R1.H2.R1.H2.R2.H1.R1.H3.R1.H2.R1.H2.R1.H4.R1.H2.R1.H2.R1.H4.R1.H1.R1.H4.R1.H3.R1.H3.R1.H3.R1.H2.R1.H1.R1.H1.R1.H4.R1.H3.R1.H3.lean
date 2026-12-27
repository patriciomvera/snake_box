import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15436914790) (lf 90119) (lf 90119)) (lf 100616656707719) (lf 6107603027) (lf 3309861)) (node (lf 43432789794823) (lf 1499191) (lf 120960977551514) (lf 3318163)) (node (lf 87421443301523) (lf 499769) (lf 1621353597059760200) (lf 1966224)) (node (lf 121508719730829) (lf 120410416455883) (lf 66528305913909) (lf 15436374118))) (node (node (node (lf 4764917767) (lf 16644964472) (lf 4764917767) (lf 4764917767)) (lf 10994736881380117200906) (lf 7852433491) (lf 3473719)) (node (lf 720655664502898824) (lf 66524279136281) (lf 121510733389981) (lf 3359083)) (node (lf 1253401) (lf 1745101) (lf 1630362445917274154) (lf 128653061865496)) (node (lf 10805829783) (lf 7315497035) (lf 136905574121656) (lf 126456051843126))) (node (node (lf 110512261177481) (lf 166029074677774) (lf 12617996332616565440534) (lf 3547567)) (node (lf 14161191059) (lf 1414163272303001642) (lf 193520355475536) (lf 3342709)) (node (lf 50031738724379) (lf 127008023060679) (lf 139104396091627) (lf 16107405340)) (node (lf 270361) (lf 1695823) (lf 3129438) (lf 13825065027))) (node (node (lf 13624500363) (lf 3825639475) (lf 136353670561944) (lf 3178833)) (node (lf 17044108140563) (lf 8389107765) (lf 1941733) (lf 3506559)) (node (lf 102814874558603) (lf 1712329) (lf 16175169744) (lf 136350046027806)) (node (lf 160535408967714) (lf 1712209) (lf 3277079) (lf 119861129461846)))) (node (node (node (node (lf 1204359) (lf 1966309) (lf 1204359) (lf 1204359)) (lf 1035927981128999074) (lf 5839151123) (lf 3309863)) (node (lf 113809185431691) (lf 30239992635415) (lf 6241869901) (lf 3490145)) (node (lf 100615985504407) (lf 175925887434784) (lf 132506789404841) (lf 86871619387416)) (node (lf 8117414157133615939724) (lf 120410282221707) (lf 139104664330421) (lf 1966243))) (node (node (lf 10134610055) (lf 837764100167843978) (lf 16443416787) (lf 3359035)) (node (lf 936836693155233928) (lf 11511308765289750364184) (lf 995415378645057692) (lf 3178861)) (node (lf 12416393367) (lf 47834058006599) (lf 130307900137643) (lf 86871887822876)) (node (lf 10671546511) (lf 7315496973) (lf 68727329235005) (lf 138550679928886))) (node (node (lf 2885804043) (lf 3959857203) (lf 118211594469526) (lf 3293509)) (node (lf 12013756563) (lf 12685107371) (lf 193520221159456) (lf 3449251)) (node (lf 50029859659787) (lf 127008023044231) (lf 139104127639725) (lf 10940039198)) (node (lf 88521223381137) (lf 43435743043599) (lf 3227907) (lf 15704342595))) (node (node (lf 112709673787531) (lf 7852204085) (lf 51133398212635) (lf 3342675)) (node (lf 47830836387863) (lf 139100906021045) (lf 56631493189671) (lf 10604380190)) (node (lf 120407194820755) (lf 1646729) (lf 7852548147) (lf 12482723875)) (node (lf 1417385) (lf 132505178595533) (lf 3244315) (lf 128657222615126)))) (node (node (node (node (lf 1335443) (lf 16913309820) (lf 1335443) (lf 1335443)) (lf 15637881001) (lf 118211795902611) (lf 3522863)) (node (lf 113810124955787) (lf 1396146124410372118) (lf 6241820701) (lf 3309923)) (node (lf 100615985488019) (lf 811075) (lf 136905372803241) (lf 102264782405656)) (node (lf 18144022454295) (lf 129207314768011) (lf 2039929) (lf 16912769148))) (node (node (lf 13355901063) (lf 12684992653) (lf 1745045) (lf 3522875)) (node (lf 1812127763) (lf 136901614297257) (lf 778271) (lf 3285391)) (node (lf 6789122479188201341064) (lf 47834057990151) (lf 1062978719843958954) (lf 102265050841116)) (node (lf 2214846493) (lf 13758980237) (lf 1711436585126035516) (lf 119859250413626))) (node (node (lf 9597722763) (lf 3691405331) (lf 14430052505) (lf 3342663)) (node (lf 86321931657363) (lf 1548349) (lf 126459139874978) (lf 3391869)) (node (lf 85231410240267290920763402) (lf 1035945575462789254) (lf 132507057627309) (lf 113260301500446)) (node (lf 319523) (lf 12322848423038629232654) (lf 3350935) (lf 119860592590926))) (node (node (lf 112711552966797) (lf 12685058227) (lf 12765570287955624935450) (lf 3539287)) (node (lf 47832446984211) (lf 139100905971869) (lf 1612345298024710182) (lf 12483428410)) (node (lf 120409073868939) (lf 58829174317131) (lf 203417436569650) (lf 13825761358)) (node (lf 1876149) (lf 132505178595473) (lf 3408159) (lf 14630559834)))) (node (node (node (node (lf 1543626759) (lf 138553901154406) (lf 1543626759) (lf 1543626759)) (lf 3959775243) (lf 117661972979858) (lf 3326259)) (node (lf 927828394254614662) (lf 3825655861) (lf 105181121517887267174711324) (lf 3178857)) (node (lf 118208171532423) (lf 11953940565911115726914) (lf 9150666052578913616040) (lf 119856968712216)) (node (lf 10551960966121102983182) (lf 1053962173398212746) (lf 206716307046456) (lf 117659958689846))) (node (node (lf 92918464454791) (lf 352295) (lf 1761367) (lf 3408193)) (node (lf 5570256915) (lf 1531963) (lf 6376054863) (lf 3424627)) (node (lf 32437673631771) (lf 98531217785703672605851654) (lf 1941613) (lf 119857237147676)) (node (lf 270367) (lf 15906611405) (lf 139104597278908) (lf 128655343566906))) (node (node (lf 11476787339) (lf 837769598330101922) (lf 136353804878024) (lf 3359055)) (node (lf 117108525703317) (lf 33539064504349) (lf 893029) (lf 3383707)) (node (lf 87421711769739) (lf 7047094345) (lf 9298240007367613317292) (lf 15369224222)) (node (lf 1368227) (lf 936862535504150670) (lf 3514795) (lf 128656685744206))) (node (node (lf 2080497675) (lf 12685058197) (lf 120410684874907) (lf 3195229)) (node (lf 47832446984199) (lf 1532087) (lf 127558852591782) (lf 14630912090)) (node (lf 85837127663781805736280076) (lf 58829979607051) (lf 8389599349) (lf 14631067738)) (node (lf 6912663591) (lf 1080978823360086160) (lf 3178789) (lf 16107913306))))) (node (node (node (node (node (lf 155659) (lf 15704342629) (lf 155659) (lf 155659)) (lf 127005875314855) (lf 5704933395) (lf 3326245)) (node (lf 5301723143) (lf 31339772796967) (lf 120410617757850) (lf 3375457)) (node (lf 100615582834835) (lf 4094107681) (lf 1621361843598295112) (lf 16644178040)) (node (lf 6936696433977169445004) (lf 129206509478091) (lf 112434676557187076642734132) (lf 15704342563))) (node (node (node (lf 4765048839) (lf 16913399932) (lf 4765048839) (lf 4765048839)) (lf 102815948431499) (lf 7852499029) (lf 3506487)) (node (lf 7674566190327676371080) (lf 3825639449) (lf 139103053766813) (lf 3391851)) (node (lf 10330428900450345598996) (lf 1876181) (lf 1630361895557480490) (lf 16107372568)) (node (lf 10805829775) (lf 6241787981) (lf 2072701) (lf 128655075131446))) (node (node (lf 900812294652502150) (lf 1466419) (lf 14430134471) (lf 3178821)) (node (lf 10403111059) (lf 1414163272303001626) (lf 193520355475488) (lf 3252619)) (node (lf 32437673615379) (lf 127008023109831) (lf 132507057873101) (lf 136349911810076)) (node (lf 88521357631641) (lf 44535523139655) (lf 3162371) (lf 14362001475))) (node (node (lf 7453250302387237781643) (lf 4094074931) (lf 1794139) (lf 3260753)) (node (lf 30238247673875) (lf 8389107741) (lf 2007269) (lf 3539327)) (node (lf 120407060603019) (lf 15638077641) (lf 16175136976) (lf 138549069316126)) (node (lf 1384611) (lf 5436465229) (lf 3293463) (lf 14362124374)))) (node (node (node (node (lf 1335431) (lf 16643981413) (lf 1335431) (lf 1335431)) (lf 1035920284480454790) (lf 6107586579) (lf 3162411)) (node (lf 87420906365063) (lf 1396146674501828646) (lf 8389369947) (lf 3514795)) (node (lf 118208171548823) (lf 581699) (lf 136904835915977) (lf 10200834072)) (node (lf 8117414155484147122316) (lf 129207314800843) (lf 1135043461982748852) (lf 16643981347))) (node (node (lf 11208351879) (lf 1053944578863022218) (lf 14295916693) (lf 3391803)) (node (lf 936836693155217544) (lf 101717107974297) (lf 778331) (lf 3244397)) (node (lf 10268876937) (lf 56630151028807) (lf 129207851638955) (lf 10469269532)) (node (lf 720663361889681550) (lf 14027432139) (lf 1711436585663037532) (lf 12482797626))) (node (node (lf 5033287691) (lf 3557187603) (lf 16711868629) (lf 3342661)) (node (lf 14161240211) (lf 12685107355) (lf 1859683) (lf 3187075)) (node (lf 50031738740763) (lf 1035945575865450695) (lf 130307900154029) (lf 100066161770526)) (node (lf 88521290514584) (lf 12322848423588720623686) (lf 3260675) (lf 1966147))) (node (node (lf 95118293082253) (lf 4094074901) (lf 50033349713947) (lf 3359063)) (node (lf 47832447000599) (lf 103916399599773) (lf 1612345848116297798) (lf 1179683)) (node (lf 102815008776331) (lf 15638012041) (lf 7852417075) (lf 12483584058)) (node (lf 1482921) (lf 114912858316945) (lf 3293467) (lf 16107880534)))) (node (node (node (node (lf 89070240874630) (lf 128658296356966) (lf 89070240874630) (lf 89070240874630)) (lf 15637749897) (lf 120410819158163) (lf 3162419)) (node (lf 113810124955783) (lf 12416639143) (lf 8389369933) (lf 3342691)) (node (lf 118208171532435) (lf 630857) (lf 132506789159081) (lf 10201096216)) (node (lf 18144022421519) (lf 981897982156300426) (lf 206716307144808) (lf 102266795671606))) (node (node (lf 13356032135) (lf 15906349229) (lf 16443482325) (lf 3277117)) (node (lf 3422740499) (lf 136901614297241) (lf 6376087639) (lf 3482023)) (node (lf 1269787) (lf 56630151012359) (lf 129758144315562) (lf 10469531676)) (node (lf 2214846493) (lf 14832771277) (lf 139104127525053) (lf 12483076154))) (node (node (lf 10403029131) (lf 3959840787) (lf 16711868569) (lf 3244363)) (node (lf 99516339626131) (lf 4094124085) (lf 128658163130530) (lf 3416479)) (node (lf 85232590831888008332066826) (lf 1646665) (lf 139104127393965) (lf 117658348077086)) (node (lf 352291) (lf 114912858300615) (lf 3416479) (lf 13825253454))) (node (node (lf 918828891648401546) (lf 16443154611) (lf 12765570287405265141786) (lf 3359067)) (node (lf 30238650327047) (lf 139100905906333) (lf 128108608643239) (lf 1179715)) (node (lf 6862900449933387776138) (lf 58829979639883) (lf 203417436438578) (lf 14362001443)) (node (lf 1026919682631073954) (lf 132505178579089) (lf 3440927) (lf 15369715802)))) (node (node (node (node (lf 2617368583) (lf 16108044394) (lf 2617368583) (lf 2617368583)) (lf 7181131819) (lf 119860996235410) (lf 3359031)) (node (lf 79724190736521) (lf 66524279136309) (lf 139103053766869) (lf 3211625)) (node (lf 118209782210711) (lf 1679561) (lf 1925227) (lf 10201374744)) (node (lf 10551960966121102950414) (lf 1679437) (lf 16712114409) (lf 119858981978166))) (node (node (lf 92919001325703) (lf 352271) (lf 1540282755446358086) (lf 3440961)) (node (lf 5570453523) (lf 33539064487979) (lf 6376054815) (lf 3506547)) (node (lf 50029859676187) (lf 118211393167559) (lf 68726792478797) (lf 10469810204)) (node (lf 2214830105) (lf 14832738445) (lf 139104060407996) (lf 16107651130))) (node (node (lf 13624270987) (lf 819754100241744018) (lf 117661972889752) (lf 3457359)) (node (lf 954862087250813074) (lf 68723570860085) (lf 958565) (lf 3408255)) (node (lf 120407194837147) (lf 14027399367) (lf 132506990739664) (lf 126454441230366)) (node (lf 1400995) (lf 114363102478478) (lf 3547567) (lf 16107814990))) (node (node (lf 43432789794827) (lf 16443220149) (lf 120960977617098) (lf 3244381)) (node (lf 84022336846697872777953286) (lf 1532063) (lf 127008761233574) (lf 1179749)) (node (lf 86322065875085) (lf 99739700883462732043010058) (lf 8121131093) (lf 1335397)) (node (lf 6912532487) (lf 1728595) (lf 3195173) (lf 136354072559706))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15705350250) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875298439) (lf 6107619411) (lf 3162407)) (node (lf 5301854223) (lf 31339772796951) (lf 1810525) (lf 3408225)) (node (lf 118207768879251) (lf 499745) (lf 136905372803303) (lf 16912613500)) (node (lf 8117288054694580748428) (lf 113813212455051) (lf 139104933028053) (lf 15704809578))) (node (node (node (lf 9597689991) (lf 138555109113976) (lf 9597689991) (lf 9597689991)) (lf 129205167038635) (lf 1745107) (lf 3522871)) (node (lf 936828446616682632) (lf 8120639541) (lf 139103053717661) (lf 3457387)) (node (lf 10330428900450345598984) (lf 125358554317000) (lf 130307900334283) (lf 136349643374616)) (node (lf 10671579287) (lf 7315529805) (lf 68727329366109) (lf 16107618358))) (node (node (lf 1138699) (lf 32439284441139) (lf 14430036119) (lf 3227973)) (node (lf 12013723795) (lf 1414163272302936090) (lf 1585318752055590944) (lf 3375481)) (node (lf 50029859659795) (lf 118211393151111) (lf 132507057873069) (lf 138548935098396)) (node (lf 88521357631633) (lf 44535523139599) (lf 3187075) (lf 14630469699))) (node (node (lf 86321394720907) (lf 7852171315) (lf 51133398278219) (lf 3277139)) (node (lf 17044108140551) (lf 11658900734477227950108) (lf 1892455) (lf 10201727000)) (node (lf 120409073885339) (lf 14027399305) (lf 132506990739664) (lf 12214255651)) (node (lf 1417379) (lf 5436465225) (lf 3490073) (lf 15369683030)))) (node (node (node (node (lf 1204363) (lf 16644874360) (lf 1204363) (lf 1204363)) (lf 12416524455) (lf 102157552558725185994768402) (lf 3309867)) (node (lf 113809185431687) (lf 1396146674501828630) (lf 6241869853) (lf 3539297)) (node (lf 100615582834823) (lf 614467) (lf 136904835915945) (lf 10939990040)) (node (lf 8117414157133615890572) (lf 120410416439435) (lf 1117027413064843444) (lf 16644333688))) (node (node (lf 13355835527) (lf 12684992683) (lf 1810645) (lf 3473723)) (node (lf 1204243) (lf 136901614297269) (lf 778327) (lf 3309933)) (node (lf 12416393365) (lf 56630687899719) (lf 129758144512202) (lf 10940022812)) (node (lf 1318945) (lf 14832738507) (lf 1711436585663037500) (lf 113262180548666))) (node (node (lf 2885902347) (lf 32439284424723) (lf 14430150809) (lf 3162439)) (node (lf 14161436819) (lf 12550758555) (lf 7181492323) (lf 3219847)) (node (lf 50031738707987) (lf 963883583378350214) (lf 139104396091597) (lf 102265185058846)) (node (lf 88521290481808) (lf 12322848423588720623630) (lf 3293443) (lf 16912449603))) (node (node (lf 112710479126669) (lf 7852236853) (lf 12765570287955625001034) (lf 3424599)) (node (lf 30238650327059) (lf 139100906021037) (lf 1612345848116297766) (lf 1335440)) (node (lf 120407194820747) (lf 1663051) (lf 6644457523) (lf 1335363)) (node (lf 1482925) (lf 132505178595529) (lf 3391773) (lf 136353804124246)))) (node (node (node (node (lf 1105927) (lf 16108011622) (lf 1105927) (lf 1105927)) (lf 1044936279962468488) (lf 120410953375891) (lf 3277107)) (node (lf 711647915559436422) (lf 828762948696850582) (lf 6241755165) (lf 3424615)) (node (lf 118209782145171) (lf 827469) (lf 8855486620552901755048) (lf 113259898847256)) (node (lf 17044242358287) (lf 1053955576194228362) (lf 1693419988130267192) (lf 12214362166))) (node (node (lf 7305658333200028598407) (lf 15906218125) (lf 14832803989) (lf 3350935)) (node (lf 5570224147) (lf 136901614280857) (lf 6376087631) (lf 3359091)) (node (lf 17044376608787) (lf 56630687883271) (lf 1062978719843958954) (lf 113260167282716)) (node (lf 2214846489) (lf 15906513101) (lf 139104597410012) (lf 15369453626))) (node (node (lf 13624254603) (lf 92484965266054652776169490) (lf 16711852185) (lf 3293515)) (node (lf 117108525670547) (lf 4094124061) (lf 827491) (lf 3441021)) (node (lf 85232590957988797898440714) (lf 5436416071) (lf 8855504637150434525356) (lf 119857371365406)) (node (lf 417827) (lf 113813078204559) (lf 3449251) (lf 15369617486))) (node (node (lf 918828892453707914) (lf 12685090997) (lf 121510733439179) (lf 3391835)) (node (lf 47830836371463) (lf 851282596235411612) (lf 127558852821190) (lf 13825605710)) (node (lf 8043618172539877081226) (lf 50033081278475) (lf 203416228479026) (lf 14362632278)) (node (lf 1368103) (lf 132505178546321) (lf 3490079) (lf 126458467762266)))) (node (node (node (node (lf 4764852231) (lf 136355146301546) (lf 4764852231) (lf 4764852231)) (lf 7181000715) (lf 1744981) (lf 3408183)) (node (lf 114908697059469) (lf 3825655833) (lf 121510733455517) (lf 3309929)) (node (lf 118209782145159) (lf 1745097) (lf 1630362445917470794) (lf 15369175064)) (node (lf 10551960965571011592206) (lf 5436448843) (lf 16712114361) (lf 12214640694))) (node (node (lf 92919001391241) (lf 319503) (lf 1540282755446358038) (lf 3506497)) (node (lf 10403094675) (lf 33539064487963) (lf 6375989279) (lf 3539315)) (node (lf 32437539397651) (lf 127007486189767) (lf 1639370194860933196) (lf 126454307012636)) (node (lf 2214830105) (lf 15906480269) (lf 1139544861982818492) (lf 136351925076026))) (node (node (lf 11476885643) (lf 837768498751226002) (lf 136353804877976) (lf 3490127)) (node (lf 954862087519248530) (lf 68723570860061) (lf 1876195) (lf 3441023)) (node (lf 102814874558611) (lf 1646791) (lf 16175169768) (lf 128653464518686)) (node (lf 1466531) (lf 114363102445710) (lf 3383707) (lf 136353267253326))) (node (node (lf 5301723147) (lf 16443154581) (lf 990912328639266970) (lf 3277149)) (node (lf 84023517438318590189256710) (lf 1499295) (lf 1908841) (lf 15436218470)) (node (lf 103914386186381) (lf 99740291179273090748661770) (lf 8121131061) (lf 1876131)) (node (lf 56628540137479) (lf 50033618231379) (lf 3227941) (lf 138553095848026))))) (node (node (node (node (node (lf 1138823) (lf 1966181) (lf 1138823) (lf 1138823)) (lf 819747502366670982) (lf 50033618214931) (lf 3211559)) (node (lf 87420906365067) (lf 31339772698647) (lf 6241869909) (lf 3440993)) (node (lf 87421443301511) (lf 466977) (lf 132506789404873) (lf 85772107743256)) (node (lf 8117414157133615939732) (lf 129207314784459) (lf 139104933028021) (lf 1966115))) (node (node (lf 13355786375) (lf 129205167022219) (lf 14832804051) (lf 3211577)) (node (lf 936836693155233932) (lf 8120639513) (lf 139103053652125) (lf 3539307)) (node (lf 10268893321) (lf 1630279) (lf 130307900334251) (lf 138548666662936)) (node (lf 10671579279) (lf 7315628109) (lf 68727329366077) (lf 136351656640566))) (node (node (lf 1812062219) (lf 3691421747) (lf 118211661586583) (lf 3260741)) (node (lf 14161207443) (lf 1414162721943142426) (lf 193520355377184) (lf 3424633)) (node (lf 32437673615371) (lf 127007486173319) (lf 139104127639757) (lf 10603487262)) (node (lf 88521357598865) (lf 44535523106831) (lf 3195139) (lf 15435874371))) (node (node (lf 95117487743115) (lf 4094107701) (lf 51133398278171) (lf 3293523)) (node (lf 30238650343447) (lf 103916399665309) (lf 57731273482279) (lf 10470162460)) (node (lf 102815008776339) (lf 1908937) (lf 7852548179) (lf 12215148598)) (node (lf 1482915) (lf 1513254010252525640) (lf 3162395) (lf 126458199326806)))) (node (node (node (node (lf 1335435) (lf 16912449637) (lf 1335435) (lf 1335435)) (lf 15637749927) (lf 120410953392339) (lf 3457327)) (node (lf 113810124972175) (lf 1396146674501730326) (lf 8389369941) (lf 3162467)) (node (lf 118209782161559) (lf 680003) (lf 136905372803273) (lf 100065759117336)) (node (lf 1302559) (lf 129206509461643) (lf 1135041811574325428) (lf 16912449571))) (node (node (lf 11208417415) (lf 15906218155) (lf 2007253) (lf 3506491)) (node (lf 1812111379) (lf 101717107875993) (lf 778319) (lf 3342701)) (node (lf 10805780617) (lf 56630687948871) (lf 129758144512170) (lf 100066027552796)) (node (lf 18144022470681) (lf 15906480331) (lf 1711436585662906428) (lf 117660227125306))) (node (node (lf 5033385995) (lf 3959873587) (lf 16711868617) (lf 3211591)) (node (lf 7748434236364146507923) (lf 846779546229620890) (lf 106993846205060452603936802) (lf 3375485)) (node (lf 50031738707979) (lf 1035941177416278150) (lf 139104396091565) (lf 10603749406)) (node (lf 1335331) (lf 12322848423588720590862) (lf 3326211) (lf 117661569302606))) (node (node (lf 112711552868493) (lf 12416622771) (lf 12765570287955625000986) (lf 3490135)) (node (lf 47830836371475) (lf 139100906021021) (lf 1612345848116068390) (lf 12214992950)) (node (lf 120409073868947) (lf 50033081294923) (lf 203417436569682) (lf 13825064995)) (node (lf 1876141) (lf 114912858284177) (lf 3359007) (lf 138552827412566)))) (node (node (node (node (lf 1006706695) (lf 136354877866086) (lf 1006706695) (lf 1006706695)) (lf 1400875) (lf 119861130461395) (lf 3309875)) (node (lf 927820697673220230) (lf 1515577) (lf 8389369885) (lf 3457383)) (node (lf 100615985488007) (lf 827477) (lf 9150634525732254580904) (lf 117657945423896)) (node (lf 10551960966121102983190) (lf 1053962173263995018) (lf 206716307144760) (lf 113261912113206))) (node (node (lf 84122371432583) (lf 1062952877763674252) (lf 16443416725) (lf 3375425)) (node (lf 3422773267) (lf 136901614182553) (lf 6376087583) (lf 3391859)) (node (lf 17044376608779) (lf 98530627489893313900199942) (lf 129207784521898) (lf 117658213859356)) (node (lf 2214846489) (lf 14027432077) (lf 139104597409980) (lf 126456320278586))) (node (node (lf 10403045515) (lf 100617462112403) (lf 16711753881) (lf 3342667)) (node (lf 99516339658901) (lf 8389107771) (lf 860261) (lf 3359103)) (node (lf 87421711769747) (lf 7047028807) (lf 9298226494919463764140) (lf 10604027934)) (node (lf 811043) (lf 114363102478534) (lf 3482023) (lf 126457662455886))) (node (node (lf 1171471) (lf 16443187381) (lf 121510733373595) (lf 3490139)) (node (lf 47832447049751) (lf 1135011022429913260) (lf 127558852821158) (lf 14362476630)) (node (lf 1286173) (lf 58829174300683) (lf 2007157) (lf 14630469667)) (node (lf 3691307015) (lf 1080978823360118928) (lf 3522847) (lf 128657491050586)))) (node (node (node (node (lf 2617434119) (lf 138554169589866) (lf 2617434119) (lf 2617434119)) (lf 58827831861259) (lf 6241820755) (lf 3424567)) (node (lf 114908697059465) (lf 8120639543) (lf 139103053766861) (lf 3342697)) (node (lf 7896026202252887867526) (lf 1876169) (lf 1630362445917470762) (lf 126454038577176)) (node (lf 10805829787) (lf 6241755211) (lf 16712016057) (lf 15369420854))) (node (node (lf 110511187435657) (lf 2886000655) (lf 1540282755446259734) (lf 3522881)) (node (lf 12013707411) (lf 32439015923739) (lf 6241787937) (lf 3277173)) (node (lf 32437539397643) (lf 113812943986823) (lf 1639378441399468108) (lf 128653330300956)) (node (lf 270365) (lf 8707854109071898132620) (lf 1139544861982818492) (lf 138550948364346))) (node (node (lf 13624369291) (lf 1482805) (lf 136353804779672) (lf 3539279)) (node (lf 1237015) (lf 4094074909) (lf 1908965) (lf 3473791)) (node (lf 120407060603027) (lf 15638012103) (lf 132506990739664) (lf 16107421726)) (node (lf 1859747) (lf 113813011087502) (lf 3211543) (lf 138552290541646))) (node (node (lf 2080497671) (lf 9002857885867424759956) (lf 120960977617050) (lf 3342685)) (node (lf 84023517546404981246148614) (lf 12483739806) (lf 66527500755017) (lf 15704653930)) (node (lf 121508719730843) (lf 99740291233316286277107722) (lf 8389566517) (lf 15435874339)) (node (lf 10847144912192639614982) (lf 5839167571) (lf 3260709) (lf 15435874405))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13aa413c4af0795 0x13b2414c30b0622 0xc92415c1d103ae 0xd6c1ed482d86c2) (w 0x1b642f7482f87be 0x20ce0a581969063 0xf6a41ac0590129 0x176c31f483787d6)) (q (w 0x20e636486c68c7f 0x1144192483b8c76 0x20fe3648686907b 0x165c26386c78d8e) (w 0x6e425884c69083 0x177436b85c09087 0x211e36c86c4908b 0x1a0c36bc6d90dad))) (q (q (w 0x212e26388498b82 0x1a5a314c6d90c51 0x213627886978bae 0x165236bc6d70d89) (w 0x211c30d484f8d8a 0x21461c5847a908f 0x20b2429c20f0a31 0x21561ee882d8756)) (q (w 0x215e1f583ef0649 0x17da42cc3850649 0x12343a0485b8bb6 0x1b842e0485d8ff2) (w 0x17042ed86e290bf 0xb543a045f78bee 0x218e19383dc90c3 0x219625584ad0fc1)))) (q (q (q (w 0x6e4433c14b0331 0x215642a83de90d3 0x21ae25584b10ea9 0x21b63f083430fe9) (w 0xa2a309c6cb0c25 0xfa4192486f853e 0x16da438c35b069e 0x18da439c22d045e)) (q (w 0x15042ad48758c52 0x21e6212882c90ef 0x21ee36886d30d09 0x1b3a43ec7750025) (w 0xabc09845dd8bba 0x1a26345868890ff 0x197232dc6b30cb5 0x175430f465d8d16))) (q (q (w 0x17762ee85ee8bab 0x17be0af81630025 0x1a0c30fc6d90ce5 0x18be2ec862e8ce7) (w 0x17c4315c6d30c55 0x18be31786769103 0x17be3b585ef0f61 0x5843bcc7790025)) (q (w 0x17be2f7816502ba 0x4a3c8c7910025 0x55c0ac876b8ed6 0xc642e8864a9107) (w 0xd0c1eb48858c06 0x1b7636e85c0910f 0x222624f83810901 0x183a41ec44d1079))))) (q (q (q (q (w 0x1df400945d78bae 0x1fce25587f28efb 0x186a445c4ab0ff9 0x20ec2cb461b8db2) (w 0x223e30d8636911b 0x138c2da4891851e 0x1b24336489389c2 0x19aa2f9c5f3112b)) (q (w 0x1d9c009466b8db2 0x183c35986de8ecf 0x176c308460f8b82 0x225e14f87ec8c23) (w 0x127c19248998f32 0x227612782909137 0x17d244fc6d30da1 0x1b342fd45d98bb2))) (q (q (w 0x7ca2fac1e10c4e 0xc62313c7e50eea 0x138c2db47758c86 0x174430148a189c2) (w 0x1adc2b945d183c2 0x31c23f46038ba6 0x229622383de9147 0xb0a453c4ad0f5d)) (q (w 0x1b6432c48a9849e 0x1b4c33a46598d06 0x206428288228ceb 0x1fac28287e69157) (w 0x22be2a68560915b 0x1d12458c4050fe9 0x1cf2459c2d705aa 0xaa245ac7b705aa)))) (q (q (q (w 0x4a154c80b0bea 0x12c43a945f58ee2 0x12c43ad4771895a 0x22e6266875c916f) (w 0x12c43ac48bb8962 0x22fe2588748917b 0x82a460c4a10309 0x83c2b1420b83b2)) (q (w 0x1d6c09c873c9187 0x1a2c37048c58f6e 0x17de2fb819a8dc3 0x231e26f84e30b41) (w 0xd84464c3670ac5 0x17c29984d29197 0x8b41198532919b 0x1a8636c86a0919f))) (q (q (w 0xb12468c34707b9 0x1ae2469c2dd0436 0x1b6435a46b98d92 0x120c1d683948d6b) (w 0x15e42d746d988fe 0x174e2e986d111ab 0x1f4446bc08f0df1 0x187246cc4af0956)) (q (w 0x132246dc6b70da6 0x1b142cc44c98d8e 0x237e1f083dc91bb 0xb0a470c4e10aad) (w 0x170a43ac30910ea 0x142fc88e38d96 0x239e10e88e583c2 0x1bc2474c57b0b2d)))))) (q (q (q (q (q (w 0x23ae3d6874d011e 0x1ada476c5790ec1 0x236c14646b78da6 0x86c12048db8ae2) (w 0x23c614f881c91df 0x1472476c8ed0ec5 0x170c00248f386da 0xd6c1a845c38b8a)) (q (w 0x23d601883dc8b8b 0xf6a47bc5790ae5 0xa322e2c3df0b8a 0xa7c39248f9849e) (w 0x76410448fb853a 0x23f610d87bc8413 0x1f7247fc4af0f2d 0x12bc3e84901895e))) (q (q (w 0xfb419249038956 0x241e12782c6920b 0x16c22edc5db0c61 0xa7438b46318a72) (w 0x242e15085969213 0x7e427844c98992 0x77c26e84d0921b 0x243e31486ce89a3)) (q (w 0x244602e805f0a6d 0x14da489c38b07bd 0x1f3a48ac05900b6 0x21941c58917895a) (w 0x15042974919895e 0x24762bb85709237 0x247e25784b10ea1 0x16d2490c86b0716)))) (q (q (q (w 0xb5443a49238aee 0x249616885b890eb 0x15042da49278aee 0x21d612788749253) (w 0x1d2a495c4b10e11 0x93c2ba492d8962 0x226e24d889a925f 0x12bc48b493188f6)) (q (w 0x22fe45f8012922f 0xa32499c42f0b19 0x248a49ac309111e 0x11fa491c56f0a72) (w 0x12c43ae493782de 0x1a9635986a49273 0x1ace2dd827b0b69 0x1a8a49dc21b0a41))) (q (q (w 0x148c30e86a38da6 0x24f625785f48c3b 0xf7249fc4290831 0x14e42dd494187da) (w 0x25162ed82c09287 0x14724a3c5070ab5 0x12ac3d849498a72 0x253625587f49297)) (q (w 0x1f7a4a7c4330b75 0xe2c24149518af2 0x11241ae834e92a7 0x1a563648694869f) (w 0xf6a364c34307bd 0xcc224495580ae 0x10b41924957805e 0x256e1d9836112b3))))) (q (q (q (q (w 0x11fa4aec33b07ad 0x10bc192495f875a 0x258e1a2844892c3 0xc944b2c42d08fd) (w 0x25a61ae832492cf 0x14824b5c9230a39 0x1c34009496d8d4a 0x1447186428e1b)) (q (w 0x93447246438632 0x78c00948e3848a 0x221644281e083c7 0x16d24b7c2d10b75) (w 0x109423d4971885e 0x127c1c3848092e7 0x25de1c583d692eb 0x120a4bcc35d0891))) (q (q (w 0x3a40cb495f92be 0x1b5c2cb497b8976 0x25f62bc86d78b82 0x1b6a4bfc8490985) (w 0x170423689818cea 0x2616255848b1307 0x261e1b783750c85 0x26261b1835b09f1)) (q (w 0xe524c5c2330b69 0x263623f847b00be 0xc224c7c2e30611 0xee42ab488d911a) (w 0x264628285628aaf 0x264e20383fd0c85 0x16644cac4fd0ac5 0x4ec2384997854e)))) (q (q (q (w 0x1544192499986e6 0x65a2a8c8cb0aba 0x103c1c9499b8272 0x94021499d864a) (w 0x1122012c0ab014e 0x122c238499f8686 0x255602f89549343 0xdf42e786350cad)) (q (w 0x151c296437d800a 0x130a4d2c3831347 0x13da336c66d107e 0x131a41fc2030a12) (w 0x1b8433749a787ca 0x26a621f86e18b82 0x25fa4d5c6db0b81 0x122c4bf49ad892e))) (q (q (w 0x1b4436986da935f 0x1b6e2d586d18b82 0xf7a325c64b0631 0x1a2c33749b18122) (w 0x26a607b89a88cdf 0xb1c4d9c5db0dc5 0x190431249b58b82 0x170414686e30c4b)) (q (w 0x26de0e0897e8c83 0x26e61ed802d07ad 0xd424ddc6250521 0x65a4dec3d71372) (w 0x80c27b49bf81ee 0x191418c49c18a1a 0x13dc019834c8c8b 0xd1c27d49c389ea))))))) (q (q (q (q (q (q (w 0x13d442984fa938b 0x271e01583dc90a7 0x26f24e4c14b058d 0x52c23849cb8706) (w 0x19263248318939b 0x13aa4e7c6c70b25 0x1a2c33b49d18a06 0x274e0b884828cef)) (q (w 0xa324d9c9b30b81 0x1cc0c549d581ee 0x14b403083928317 0x26cc16149d78a5e) (w 0x17044c0846e9367 0x2766282855a9303 0x81a12ec1dd04b9 0x138c2c6420783b2))) (q (q (w 0x163e271858e8b1b 0x96a269c1df09a5 0x76c114425b83ba 0x162e271858a8453) (w 0x8aa12cc1dd04b1 0x13842aa422b83b6 0x145626f85148aab 0x156228cc4df0a31)) (q (w 0x137c28b455989c2 0x24ce27189328a2f 0xdfa280c4d70a01 0xc341bd437f861a) (w 0x8860e9822086f7 0x160a281c4d70a05 0x75412a458389b6 0x14fe26c853e84ab)))) (q (q (q (w 0x103229ec4d90a79 0x7440ff440d861e 0xce6185833883ff 0x133a19bc30b066d) (w 0x12dc41944cf83ae 0x268625589a09067 0xaa2434c4b110d1 0xc341be42a98f16)) (q (w 0x23360ef88cc86fb 0x239a46cc8d910d5 0xc344c348e783a6 0x26be25589ae930f) (w 0x124c9c30f1325 0x173c00245cd8b9a 0x171e2e380048b9f 0x122e4c5c90009))) (q (q (w 0x17e40f040058b96 0x17e62fd81e08b97 0x7822fdc5fd03c1 0x18040f045fd8bfe) (w 0xc66323831883c3 0x17022ffc6e30b81 0x1b4c2f645c18dbe 0x179634585e48bdb)) (q (w 0x1932300c6cb0d1d 0x1b2c2f346478d96 0x181636586048bcf 0x19e2305c6cb0c15) (w 0x1b342e3464d8d9a 0x17e636685f88b8f 0x17ea2e4c6c30b91 0x1b0c32245fb8d86))))) (q (q (q (q (w 0x198e35886628c8b 0x17f2002c6b10009 0x1ac418c45fd8d62 0x178e34085e28633) (w 0x19522f5c6810bd5 0x1a0433346558d02 0x173634085cc8ccf 0x1862324c6810c91)) (q (w 0x18d42e746198c6a 0x7660ec80128b9f 0x4a0f3c1e70025 0x73c00941df83be) (w 0x76e0ed8012839f 0x4a0eec1dd0025 0x1db400941e583ca 0x19e63bd80128c6b))) (q (q (w 0x4a340c7490025 0x1e24009468b8f02 0x1ac639680128d1f 0x4a361c78d0025) (w 0x1bb400946cb8f0a 0x2e00581f28027 0x7ca007c00f03e5 0xc4426740118022)) (q (w 0x137426941f389aa 0x134e25d89be899f 0x26a2366c05d1199 0xc9c1eb46d38976) (w 0x7a428b85628dbf 0x2c0ee46e391c2 0xb5418446ed801e 0x1d261dc85608e5b)))) (q (q (q (w 0x18da3b6c4ff1109 0xe044de477b908a 0x1e16312828c8f03 0xf5c3c4c05b072d) (w 0x8cc2aa478d87ba 0x3bc2e745558b72 0x65a466c19b01ea 0x261a4d4c85f0bb2)) (q (w 0x1b442d7440b8816 0x1dee3bd8308937f 0x16e24edc56b0b5d 0x8bc2ac49dd85de) (w 0x2786296853713bf 0x261a4f1c0eb0879 0x15ba198c3310652 0x15044eb49878aee))) (q (q (w 0x14f432486ac93cb 0x17e434d85008d5b 0x27a61c5848093cf 0x16d24f5c07710c5) (w 0x16d22aac5850aaa 0xe2c4f049ed8b0a 0x27c613d858c93df 0x6340c480bd01b5)) (q (w 0x27ce0168448817b 0x27c62da89f10b75 0x260a4fac53f0a39 0x7d427b498386e6) (w 0x1294253832493ef 0x27ee265857493f3 0x25c24fec5d10d5d 0x27fe4f88971885a)))))) (q (q (q (q (q (w 0x14f2500c1c10611 0x141c27a453d8d56 0x132c2b84a038682 0x281e26784f4940b) (w 0x28261af835b0ab5 0xd8e2b083630ab9 0x282e1d1839f0795 0x11fa506c15b0901)) (q (w 0x14042c94a0f82b6 0x284e14282549423 0x19ee322867b0931 0x15c42b780bb0819) (w 0x150c1c3852c942b 0x28661d880a2942f 0x130a50dc5d10d3d 0x8b41144a1d90f6))) (q (q (w 0x28861c88480943f 0x13da511c03d0429 0x16ea512c4fb06be 0xd9c43b42cb8596) (w 0x32c20c4a2786c2 0x14e42b24a298902 0x28b6197843a9457 0x1202515c4fd1455)) (q (w 0x15344f84a2f86da 0x28ce1ca84809463 0x263420c800d0196 0x1b5c4938308946b) (w 0x28e622a8324946f 0xb0251dc2970611 0x12741924a3d842e 0xee44ef4a3f8942)))) (q (q (q (w 0x13124efc52d0a6e 0x169428e48499092 0x131443d85b09483 0x81a43dc49705ba) (w 0x15342da4a438066 0xfec1b6896a948b 0x13d24b5c47f0902 0x25fa521c4f71486)) (q (w 0xa5c2d04a47890a 0x150c1f9855a9493 0x102407784409497 0x293e2a1852c949b) (w 0x2946227844b0649 0x14dc2a5805d0451 0x142c27a454b8a5a 0x13d41ae89c294a7))) (q (q (w 0x28e622b8a3894ab 0xc22514ca2908f5 0x290450a4a5785ae 0x29064e8832f0786) (w 0x168252cc2430529 0x268a52dc587055a 0xba42dc49a3870e 0x151c1654a5d8b0e)) (q (w 0x134429a42cb92ea 0x1b7435c856e94bf 0x298e27e84ee94c3 0x1524532c2f30b75) (w 0x14d61b6853494cf 0x158a200c4010815 0x1014516440b87c2 0x65a370c6e1145b))))) (q (q (q (q (w 0xebc23d4a6981ce 0xecc1924a6b8772 0x29be03580a094db 0x1b7a538c54f0b6d) (w 0x187c21d846d06da 0x150c19246df8cd6 0x29d61a184f494e7 0x29de1eb835d1379)) (q (w 0x28a253cc42510a1 0xe0c1924a7b8702 0x1944189833894fb 0x13c05885cf06fa) (w 0x10ec236846f0042 0x8bc1144651887a 0x10cc214885094ff 0x15562aa83249503))) (q (q (w 0xc9253dc32114f5 0x12024f6c89b13da 0x91c2b84a83947e 0x8419c4a858afe) (w 0x27c219cc43d0876 0x101432849f18a8e 0x2a1e02c83da8ca3 0x1162544c38f0a6e)) (q (w 0x2a2e2a08a2712e2 0x293a53cc42d14f1 0xf4c23d4a4f8706 0x1b1e36384c2951b) (w 0xa32547c31d0951 0x3dc0cd456b8ad6 0x1b7e20286de9523 0x2562549c02b040d)))) (q (q (q (w 0xe3c1ed4a95875a 0x20de1c18836952f 0x141444383af0ab5 0xe0c1eb4a9987d2) (w 0x24161f489049537 0xfb454ec50f0ac5 0xfb44ae4a9f864a 0x272e18d89ca92bb)) (q (w 0x150451389710649 0x221c3c483dc9543 0xc8422c47898686 0xcec3c64aa38636) (w 0x15841d786e2954b 0x19ac30f86508dc7 0x95230fc4c30d06 0x265427546518c2a))) (q (q (w 0x11f2335c3dd064e 0x148a553c44907aa 0x8144e24aa9843e 0x8141a384f8938b) (w 0x2ab6212841a9557 0x2abe06580c3133d 0x214e27a836710a5 0x15ca4e7c9cf098d)) (q (w 0xc845184ab18aee 0x294e19e8a529463 0xc92559c3e11095 0x101421e4ab5876a) (w 0x2ae60ab81aa956f 0x223255dc4050875 0xe0c267488d8af2 0x289c3c64abd87ae)))))))) (q (q (q (q (q (q (q (w 0x192a55fc31b06ba 0x2b0613282550c32 0x16d2561c95b0b69 0x176c1624ac58b36) (w 0xc941dc855a958f 0x1534562855a9593 0x130c2e98684958b 0x163e217858e8ba7)) (q (w 0x1d9a565c14108dd 0xf542414acd82ae 0x1e9a567c4150892 0xfac1cb4ad1854e) (w 0xb742d84ad387be 0xd1423c83de95ab 0x109442a4ad792c6 0x2b3256cc963068a))) (q (q (w 0x15e43d34acd82b2 0x50c0a385ce95b7 0xa94170830895bb 0xc2413485ae95bf) (w 0x5242e64ae185c2 0xe9429f4ae3828a 0xb4c1518308874b 0x2b9e1f988ae95cb)) (q (w 0x1e7c008800f0ecd 0x134429b4ae98016 0x2bb61da853295d7 0xdf2577c2710b71) (w 0x32c23d4af18096 0xbc42dc4af38902 0x223616b888c95eb 0x11b257bc36d07a1)))) (q (q (q (w 0xe4a339c4c30ce6 0x117a57cc52f075e 0x2ba222ec45d063a 0x5740c3445f8f3e) (w 0x2ba257dc2ef15d3 0xdac01240d381a6 0xc92574c0ab0426 0x2bfe4448afd867a)) (q (w 0x2c0609981bd10e9 0x147442a853912e1 0x236c31088ed0d4a 0x258c06f8029051a) (w 0x1ca40af88bf068a 0xe341b6824f1602 0x29443b082a108f2 0x247c1c0883d1256))) (q (q (w 0x12c445e877110d6 0x18864908939099a 0x23b424b88df0991 0x13260de87610ec6) (w 0x1a9c31281f9051d 0x13244ff85390a3a 0xd144b180df0052 0x59449b8729117e)) (q (w 0xdb426686210e9a 0x24e423c8477071a 0x29443b082a11242 0x247c1c0883d1256) (w 0x12c445e877110d6 0x255c26784fa8993 0x1d6c5578343117e 0x24841c684790992))))) (q (q (q (q (w 0x12c4435891f0ee2 0x11244ad8a8c8993 0x103c216847a8c43 0x22f43b8886b064a) (w 0x22fc08e892c91b7 0x256c23f80c30992 0x247c31088db071a 0x1dc445e8325081e)) (q (w 0x247c1f583ef10d6 0x247c04483da8993 0x2341ec46218992 0x120c43543d9868a) (w 0x157e27e855e91b7 0x18b434b88bb09d6 0x22ee45b851b11a6 0x22ec49c84d10a95))) (q (q (w 0x11ec21683250772 0x5bc0af874d0e52 0x24c43b188db0266 0x1d7c1eb83270676) (w 0x221c43588bd082a 0x22ee3b884c9123e 0xf6445d8621117d 0x1886264891f0ee2)) (q (w 0xd161a2808d07b9 0x8cc03a81cb014d 0x10bc37185b90ac2 0xd0c23b815f14a2) (w 0xcec192844d1242 0x22fc45e838107ba 0xe343b884c9068a 0x1d648f886b0c42)))) (q (q (q (w 0x259a45dc89b08fd 0xcec03a88db8702 0xd1445f841507ba 0x247c310838d0992) (w 0x1d645e886b0ee2 0x186c47686c51215 0x281c45b81f9051e 0x37c49088db06ce)) (q (w 0x29443b082a10186 0x22f41c0883d1256 0xf542248115125a 0xd1445f841500ea) (w 0x18841c687710992 0x22ea45bc91f10d6 0x112406188b71196 0x22fc20a807507aa))) (q (q (w 0x13243b888bd068a 0x247c4358621071a 0x11f203ac6e90ebe 0xf5c1ef895b00ae) (w 0xfb41eb44c9871a 0x1dc61b083dc8c43 0x24d203ac4b100e9 0x22de16a886b853a)) (q (w 0x29b2062c0c503b9 0x22f62418481084e 0xc2243cc87907b9 0x224616a829d1122) (w 0x1d40b681691279 0x257c4b348bf9206 0x464089877891b7 0x13ec10782069217)))))) (q (q (q (q (q (w 0x235c42a420789ea 0x1fcc03a899f084a 0x247e43289030686 0x78412681f70b99) (w 0x1894572828d051e 0x86c29186a70c7e 0xa741b6838f0fee 0x1141ef84cb0382)) (q (w 0x242c0d482070e32 0x247c06f81190216 0xbf417d879b0f62 0x219448180750686) (w 0xa363e287770fe2 0x1fe448fc3f10df1 0x1c62495c3dd1243 0x235c495492d88a6))) (q (q (w 0x15841d783da91af 0x84c054487190e2 0x24842b186f90a2e 0xec405345178ff2) (w 0x248649086f907b6 0x186c495c24f0515 0x145c4908a50926b 0x1d446b833b11b2)) (q (w 0xa3443289030fe6 0x145e0e08718851b 0xa3246bc42512c5 0x132c291428d8956) (w 0x240e127886a91b3 0x13ea490c97911b5 0x29fc29649398692 0x69c03a493d8a6e)))) (q (q (q (w 0x1d404586f492af 0x114c38a4967895e 0x21c37a49019202 0x259c49084150bea) (w 0x1f3c3ea828d00ea 0x6a44ab84ad095e 0x44c386495780ea 0xd0c27d49678e2e)) (q (w 0x6a60d48074940f 0x4a536c4530d85 0x1d40488093011e 0x22f41eb4a7f92ae) (w 0x1bda546c31b0702 0xa3453f8169159e 0x1d44ab808f095a 0x29b438641a98352))) (q (q (w 0x21d24abc29d053e 0x1dac3588957037e 0x21d447f49578ece 0xa7414f890094db) (w 0x1eb439a81bf14da 0x12bc4ab8ad711fe 0x56c09982fb05fa 0x6a414681ab02da)) (q (w 0x14542d0490180ea 0x1e040f5827d07d2 0x4c422a8a3901ba 0x3761a38027067e) (w 0xf741ef83ab1471 0xa5c44c890901ba 0x21f43f2891702b6 0x1e6414681ab02da))))) (q (q (q (q (w 0x21d403a82fd095a 0x1e644538737037e 0xbec099815b1202 0xa3403a81ab05fa) (w 0x236206ec1a9095a 0x1f9c31b84fb0d42 0x224416a81f90612 0x1d417d88a70436)) (q (w 0xe2c3f4836d037a 0x12b448b828d07be 0x12b448446a18352 0xfbc1f6870090eb) (w 0x61c16889029203 0x28fc192847f0856 0x2a3445381c11202 0x1cdc0ad82fb07ba))) (q (q (w 0xc438b88750d42 0xa3403a8107005e 0x1f9448b80df0352 0xd6c45e46a1895a) (w 0x5b443ac3df07b6 0x1a843cc4901871a 0x1f94480887d022e 0x12b41468075122e)) (q (w 0x187208bc0dd0352 0xa7410d828f099a 0x1d9c0fc82fb0ed6 0xdb41c5868b0d96) (w 0x7640ef83df09f6 0x28fc358461d9202 0x1dac23f81c11122 0x1a2c0fc82fb034a)))) (q (q (q (w 0x18741a1833b088e 0x12b4085896701be 0x464480811b0ece 0x5b44528482834b) (w 0x1df40d24447871a 0x6220d2c119088e 0x1bd403287df0946 0x21ac39a82d105ae)) (q (w 0x1eb40e0824f116e 0x22fc47f871505f6 0x42c08c81a50bea 0x37406f81170236) (w 0x6a4257828d00ea 0xb5c25187ee81bb 0x93c45b886b0e6e 0x1e6438b847f0382))) (q (q (w 0x44c08080c7114e 0xbf40d582fb01be 0x1d40d480dd02d2 0x81a063c4ad051a) (w 0xe2c29b40dd8686 0x6961fd8574822f 0x23920d4caad0891 0x67c03a428d83f6)) (q (w 0x2420d4447818e 0x15ca30ec96311ae 0x68406346a1849e 0x29d4400486b80ea) (w 0x1e6a448c4dd09be 0x21e44cf48a58956 0x215243cc3430d92 0x1fe245bc4250886))))))) (q (q (q (q (q (q (w 0xebc2b048bf8956 0x22fc43883249203 0x25e4224887915b2 0x24d2438c7f3116e) (w 0x16e444548bf83f2 0x18dc18482d105ae 0x112c21788fb117e 0x6b4438842d089a)) (q (w 0x252c17e88a5018e 0x1d443c894d05f6 0x135447247f38fe6 0xdb429148718622) (w 0x31c0d087f29117 0x22dc49041a180ea 0x156c404477d8efa 0x24841e984df09c2))) (q (q (w 0x157440443d38892 0x2b643f9c4df09c2 0xf4e1e98482914b 0xe3445fc7f310e9) (w 0xf4c20a877d1207 0x111c0d0886b114a 0xf4e3a483248343 0xf4a223c3670ab5)) (q (w 0x8e416043d39192 0x18a4435c28b0efb 0xb5418486370c36 0x71438a8735053a) (w 0x93c0d686f5038e 0x23fc17d84af0f5a 0x68403a80c705fa 0x23fe16e87408343)))) (q (q (q (w 0x2426015802d09f5 0x2a9249ac3670649 0x6824a5c31b06c2 0x68606380750346) (w 0x25360ad84a30901 0x255e24084270831 0x3408f497993a6 0x246443a411f800e)) (q (w 0x24660d08865122e 0x1faa4abc9570905 0x15724e9c1a1095a 0x133429c8897115a) (w 0x18dc29185210612 0xb0431686290d4a 0x62a314c24f035a 0x16ec49f854f0182))) (q (q (w 0x71425185b908fe 0xb5c16a87ef0e6e 0x25020c5c62905a2 0x86c0c54629867e) (w 0xdb41c0838d0fd2 0x1f943cc88751232 0x68c17e891713a6 0x31c0cf82fb114e)) (q (w 0x12b40d0886500ea 0x31e28284f680eb 0xb020c5c3e11329 0x1de20cfc24505b6) (w 0x29ca0d0c101020e 0x13343fb41a39196 0xd7e1af8350848b 0x15c21a8c35d06a1))))) (q (q (q (q (w 0x143c2ad462d899a 0x14bc1d7853690cb 0x1bd404286e8912f 0x245e04285f6914f) (w 0x1cd248cc0f70879 0x25063d687510272 0x1eec3af81390e81 0x29b62a2852e93a7)) (q (w 0xb5c4a2c9450bfd 0x3c005876a94e7 0x1a2435d4a7f8f6a 0x29fe0088a7e8d77) (w 0x1d64005800f0d01 0x1632546c7590022 0x2a962dd85b70866 0x15742b183b511c1))) (q (q (w 0x1b1e3638596959f 0x163256bca250699 0x1d122c5c58b129e 0x1cc24a7c48b091a) (w 0x15042ae4b01891a 0xb601681a89607 0x253c39c84970ff9 0x1e3c3b68818929f)) (q (w 0x2c1626b85790afa 0x1e82336c66d156d 0xdbc4c94b07899a 0x137c4e14b0986ea) (w 0x12a2585c4dd063e 0x10cc4fc83b31136 0x12a60b184808867 0xbcc2db4b0d8722)))) (q (q (q (w 0xfdc18d83f8961f 0xfe619789d087ef 0x2c46044808d0d01 0x13dc27a835b1185) (w 0x2cc50945138a26 0x10cc2dd4a1384c2 0x14142ae44338b6e 0x2c561fa86e89627)) (q (w 0xf8458bc0751095 0x2c6e246897e9633 0x17c0b94b1d837e 0x157427e89ce963f) (w 0x126c2da85770ec2 0x6fc58e875513da 0x1ba41f98075064a 0x2c5421982f30e52))) (q (q (w 0x273e2a7875907c2 0x26da4f6c6b90ae9 0x14442b149b780ea 0x13ac1968884962b) (w 0x17044bf83a30d2e 0x22e439481bb1096 0x1c2420e85b905e2 0x294451c83250ea6)) (q (w 0x1d1c3ac85b50a9a 0x97c27e87570e9e 0x166c494850f00ea 0xc9258ec5050eb6) (w 0x256c2168b21915e 0x14442878a8d163a 0x256c2b14b1d8eb2 0xc22591cb1d0eb2)))))) (q (q (q (q (q (w 0x131c346863f1492 0x16142dc82d10382 0x28e4192870900ea 0xf843ac855d0a9a) (w 0x2c8c58e856306c2 0x2c761fa83249493 0x16d2591c16508fd 0xd9c28c4b25893e)) (q (w 0x147a28cc59f0422 0x122c3aa4b278436 0x2cae1c583da9653 0x2cb64fc82f30b7d) (w 0x2136266884d0b81 0x68a597c10f0ea5 0x68e56785a1085e 0x29a2598c511159d))) (q (q (w 0xc8c22d41af835e 0x6e43744a69863e 0x2bb61d58aec9667 0xc9259ac0850f2d) (w 0xed44b04b378b12 0xd844ad84330b72 0x40408387669673 0x1b417a85ba9677)) (q (w 0x13842ab4b3d877a 0x2c460478b108aaf 0x2732084c1091675 0xb9c06949cd896e) (w 0x1bb600886ec81a7 0x246259dc3ed10c9 0x12cc55b49198976 0x1b3626e86cc956f)))) (q (q (q (w 0x219a4ccc4b51331 0x12d45164867896e 0x293625d8a4c945b 0x2a4255fc361157d) (w 0x12c442f4a918976 0x21c60eb8870967f 0x2cb2370c4b50dc1 0x7a45984b2d83de)) (q (w 0x15460f785509663 0xa323c0c31b0f01 0x135c3b6428d83a2 0x2c162bd8b048edb) (w 0x2cf225dc4bb1199 0x12ac30f48cd80de 0x12b625689e28c3f 0x260a4f1c4b31575))) (q (q (w 0x127c1654983896a 0x23361dd88cc8597 0xe5a36fc4b30dbd 0x29fa23bc05f08ee) (w 0xa44f94a7f8f6a 0x1c004817293e7 0x2aee2bc87a882e7 0x13b259ec48508fd)) (q (w 0xe2c43a4b41899a 0x2d161d583929687 0x2d1e26f84e10ab9 0x2d263ef832f1031) (w 0x8a25a5c56709d5 0x2d36297852d00c2 0x156213dc27b0b41 0x1b0a5a7c52f112e))))) (q (q (q (q (w 0x2034005800f0022 0x2b5e56b84fa901b 0xe3e003838f0b89 0x148a5a8c5790fdd) (w 0xdac0214b5386e6 0x2cbe597870886d7 0x29c25aac4050add 0x77a2c5c54f0b16)) (q (w 0x1374005800f0022 0x29c600881d889bb 0x18ca5abc5791045 0x4d42e746338bfa) (w 0x3942e74b59826e 0x2d760b2848096b7 0x2d7e2e385df01f5 0x2d86224835d12b1))) (q (q (w 0x235259ec3fb1679 0x2cf42b946d18da2 0x2d96197875096c7 0x13725b3c58f0b41) (w 0xf425b4c2ad0562 0x259a5b5c85f0cba 0x1c325b6c4390232 0x2c38e800f0022)) (q (w 0x262c2dc4b6f8e3a 0x3c00586ca9317 0x76a402c8050022 0x17d25b8c0110016) (w 0x1f54008800f0016 0x1f5c0fc87968fab 0x2dd609c873896e7 0x1fd25bbc5051485)))) (q (q (q (w 0x52c5ba4b79899a 0x3dc073871696eb 0x1e4c10d87a296f7 0x61c029807296fb) (w 0x52c3944073831a 0x3a43d74b7f8282 0x1e625c0c7110e9a 0x2dee5bd870f01d2)) (q (w 0x2e0e0fc80e70e3d 0x3c008800b0d15 0x7e44954b859002 0x14e41b68520970f) (w 0x1e9c0fc88169713 0x2e361f885629717 0x2e3e197808507a1 0x6ba5c8c0f7051d))) (q (q (w 0x6d418441af8272 0x9341484b93853a 0x61a5cbc0b1172b 0x29ca5ccc1830776) (w 0x10143504b9b849e 0x1cdc25185b88d43 0xf3a5cec7ef0fc2 0x8d40534b9f865e)) (q (w 0x2e8e24786489743 0x192a5d2c2e10ba1 0x2e8a5d3c493091e 0xd642c94ba38926) (w 0xa6e14d85d09753 0x15ba4f4c16513d1 0x2344684bab87f6 0x2eb6352851e91a3))))))))) (q (q (q (q (q (q (q (q (w 0x2b5a5d7c38b15e5 0xe2c4dc4bb19212 0x2241c683da9767 0x2ede0a385c2976b) (w 0x14f25dcc5050b41 0x14a41ed453d8bf6 0x17ee56385fe8a53 0x12c625881b90ef5)) (q (w 0xe2c3f0814b1341 0x15143134ac786da 0x150c1c385329777 0x2efe07985c2977b) (w 0x2f0617882f30c4d 0x226a5e1c5091605 0x12043f04bc586c6 0x2b2a5e3c1330296))) (q (q (w 0x10842c14acb891a 0x2f262bb89288b07 0x26ca5e5c14f1369 0x10bc2a84bcd849e) (w 0x22b45898bb90346 0x15463f387e50fd6 0x2f3e03a897d0fdd 0x2e6e3f4821b1735)) (q (w 0x2f3e3f68899179d 0x1f8439b838b1419 0x2836242848b092e 0x2e1a5e8c3e50a05) (w 0xc9c5314bd3860e 0xfc41ee855b17ab 0x14e437b808f0fd6 0x1b3c16b8a0d0b62)))) (q (q (q (w 0x283636e8695108a 0x13b427883570a05 0x14dc1998af697af 0x85c10c823b0b86) (w 0x93c4548a73172e 0x174434f8bd70996 0xb5c18482990b96 0x18fc42f865d03f2)) (q (w 0x1a542ff85db0c4a 0x2e5c4d94af78dba 0x9362ff8625049a 0x28343e78bd315ed) (w 0x16443b987e30f86 0x1f9c2ff862503f2 0x13bc27e8b8c941b 0x170c041801d0f9e))) (q (q (w 0x172c02387eb0dee 0x86c0cf82c50482 0x1a541268a0d0fd2 0x17fc36e86110bb6) (w 0x1f8c3e187e703f2 0x1542506c2d70ee6 0x18fc16b8309052e 0x276257bc7ef0bfe)) (q (w 0x2eea5cbc54307e6 0x154458982b7056a 0x2bdc0e087170fd6 0x2e6c3f78a0d09ca) (w 0x1ebc03a8bcf0fde 0xa42506c2ff0f32 0x2eda57bc241032a 0x2ede2e58b9b8286))))) (q (q (q (q (w 0x25125ddc0ed177d 0x18945c349458436 0x2c0c3f54bbf8bfe 0x173401084ef09fa) (w 0xa443f4821903c2 0xa6412789450582 0x18ac3128695170e 0x26ac2ff86dd049a)) (q (w 0x1d43b987e30f86 0x28343d7879903f2 0x24ac31285fe849b 0x2e1e03a87990f5e) (w 0x93c4d5862b0ef9 0x1d43cc87af170e 0x1614482477d9132 0x15c42c18574970f))) (q (q (w 0x180436081f30b07 0xa645e7c5cb0ba2 0x2f4c11c828a97a7 0x18ac35b86250582) (w 0x93c4a289ab0bfe 0x1e643d787730fc6 0x164403a8a0d0b46 0x2f2a126c24d0efa)) (q (w 0x2d420685cd0432 0x1adc2b885750af6 0x14823bec6671356 0x7040278b17074a) (w 0x2e6c05880fd0b9a 0x1df40f9821b136a 0x17442f186010d5e 0x24ac0fb81e10b96)))) (q (q (q (w 0x17fc32086a30c4a 0x1f0c5df824f1356 0x168c3cc87730fc6 0x9341698075141a) (w 0x3f644c87ed0f5e 0x18941d2c3011255 0x1df603a81f90bfe 0x250a5dfc3010515)) (q (w 0x13c3f085210946 0x2ac45ce4943829e 0x250c2e6814d0172 0x160c0f9821b136a) (w 0x172c2e886010d82 0x18941d281f703c2 0x26ac2ff86a30d6e 0x1f8c3e1877d049e))) (q (q (w 0xb4403a85a30ee6 0x164416a873705a6 0x1e643d7824d01fa 0x15f42b840fd941a) (w 0x93634881e103e6 0x1df603f80790b99 0x1d4a4a1c5410ac1 0x10b41e94a0d96f6)) (q (w 0x16dc265891c87a7 0x86c3f485411236 0x18ac35b82c7042e 0x247617e80fc858f) (w 0x1fbc16b84b10ea6 0x17443a4ab18f5e 0x78243ac537122a 0x2ea44254b9d9746)))))) (q (q (q (q (q (w 0x211436285d1174e 0x1f0c0dc82d70da2 0x1ebc03a87730fc6 0xbf43a94ba98fda) (w 0xa945a88ba91797 0x1fbc07e87ed1562 0x2c761f98b1c9563 0xf2a5d4c21b0581)) (q (w 0x192c1bf832b07ca 0x1ac05343cb8cae 0x1d414b877a8caf 0x2f663d787ef05ae) (w 0x1ebc1f88ac714ed 0x2b7419983d0958f 0x51c5e383cb06da 0x2b1c3e780850332))) (q (q (w 0x12142458493091e 0x197433b897f0dee 0x13942ff885f10b6 0x1f0c3f58bd90aa2) (w 0x1fbc03a87730fc6 0x146c3a98ab10f5e 0x12141b68bc68797 0x1a8c4bf82c50a46)) (q (w 0x13342ff89ab0bb6 0xb5c03a8bd90aa2 0x1fa410d8ab10fde 0x24743a983cb0f5e) (w 0x15460dc8bca8797 0x265a1e5c0fd0796 0x1b143f687171566 0x251a48ec075108a)))) (q (q (q (w 0x2a2c1e5494787ea 0x27f429f4ab18fd6 0x1074195864493fb 0xc9435584eb0f9e) (w 0x14fc27e83f107e6 0x15742b083630dee 0x2c9c29185390742 0x1f943f187c3099a)) (q (w 0x1a8c3f3821b0b46 0x1d436e86951356 0x2ace3f487eb0f5e 0x148c563c3a10a7d) (w 0x28ea5e3c6a3164e 0xe435382150c7e 0x26241a684cb164e 0x2e3427b84f90a72))) (q (q (w 0x1424101855d0ac6 0x141c1fa85628073 0x1cdc09c8bca842b 0x61a353c0fd0f5e) (w 0x2f044fc81c901ae 0xb1431381330d4e 0x86c07e87e50072 0x9fa4c4c2150f5e)) (q (w 0xb1c19282430b12 0x61c0c6813300da 0x3f43d782ab01ae 0x9fe0e487e513f2) (w 0xb445e086a70589 0x7240c442c78f5e 0x4cc353806b13f2 0x86c3f282c51312))))) (q (q (q (q (w 0x1632353c2150f5e 0x1ac596818d086e 0x72413f86270a9e 0x1a9c16a873713f2) (w 0x24742ed883f058e 0x85426785ff1356 0x1d407e87e50dee 0x2acc3d787e90436)) (q (w 0x9fe1e58ab10fd6 0x250c37b83f31541 0x1abc29f42c78fca 0x2c9c29185d10742) (w 0x26ac4a286a30492 0x168c3b987e3099a 0x26aa21bc7af0436 0x174435784cd178e))) (q (q (w 0x1fa410d843705a6 0x1dcc3f187e7058e 0x2c0a163c5a30f5e 0x1a9e16384378a0a) (w 0x1bdc2a780390c4d 0x141452d87af1626 0x2cb201cc7e901fa 0x276450489c3170e)) (q (w 0x270427a86270a9e 0xe416a8737099e 0xb1c2828a5b0d4e 0x3f403a87af0fca) (w 0xe61e5827f0fd6 0x13344d586a30a45 0x3f42a8803884ff 0xb1e34f8bd68073)))) (q (q (q (w 0x21443343cb8ba2 0x1a9e3be81e08aa3 0x15723d7c3731275 0x15e43a241a38346) (w 0x24ee14f872e923b 0x2626412848b0ff5 0x552504c5091719 0x1e920aac5c90bd2)) (q (w 0x110251dc45f0a22 0xb92558c30b061e 0x18ce13182e58c66 0x2432559c48b0b5d) (w 0xa642e54b2d865e 0x2f1e1198b129783 0x26fa5e5c07f15c5 0xfc458a49bf8916))) (q (q (w 0x2cd659a874a962b 0x2b4647d8ad10e1d 0x1c225ecc77702a9 0x2f6e21c8b7b01d6) (w 0x2dc25eec0850335 0x29f42964b71801e 0x2f7e1cf837c94fb 0x10f25f0c32713c5)) (q (w 0x25fc4d4866f08ce 0xa7c3774be390be 0x2f9e1848be58e06 0x2fa6382848b0df1) (w 0x208a594cb290ec5 0x1aa25f5c74105c6 0x1341104bed8b86 0x1254248864a97df))))))) (q (q (q (q (q (q (w 0x2fce0a589a897e3 0x17ec2ec823b10cd 0x2fd60a582d710be 0x2fde26d84d70b25) (w 0x1d843a5829f0ef5 0x1f8407b879a8ef7 0x19d41ce847097f3 0xe7624489ab1092)) (q (w 0x195a5fdc06b0311 0x52c3c9465787e2 0x2fee1798bfa97fb 0x61a5ffc0d70261) (w 0x2072600c0d705e2 0x1f2c47248fd91fa 0xd2427c4c03900e 0x177e2ef80fe980b))) (q (q (w 0x18162e5860503fd 0x542603c25f03c1 0x11ba0a8c5c90bd2 0x1b9a200c4710802) (w 0xa7c2cc45e9837e 0x302e19784f09813 0x612606c0490b99 0x24ec3a14c0f92b6)) (q (w 0x1e5c14f87dc9277 0x117c14f880c9823 0xadc28685a09827 0xbcc1788a7e856f) (w 0x2c008868e8a1b 0x6fc39a4c15801e 0x93c2028574982f 0x201c3e588849833)))) (q (q (q (w 0x1dc0534c1b8f0e 0x207c24587f6983b 0xbdc1188184983f 0x5340a785cc9843) (w 0x30961ff86429847 0x6542e7839d0c95 0x64e03c807f0326 0x10fc21d80b516bd)) (q (w 0x272610d89c896bf 0x11ba4ccc48d1331 0x6462028ab70322 0xde60a4837908e5) (w 0x26663dc89990e61 0x204a613c1f91681 0x662614c7d9145a 0x6cc3734c2b8272))) (q (q (w 0x1d8409c88d2985b 0x30be3de88250e86 0x30c63dd821b1035 0x30ce3df88670ec5) (w 0x1d32616cc2d0dd1 0x1c8a61ac7ad010a 0x7043844c378382 0x15443844c398372)) (q (w 0x30ee38a87190e22 0x30525f1c0e917c5 0x15443fc4c159012 0x125c3ef4c3d8f76) (w 0x125c3a04c3f8e6a 0xe2c49e4c419046 0x245c4a089a89887 0x311e2a08b4c988b))))) (q (q (q (q (w 0x20ce55b85f31065 0x1ff2624c915071d 0x52c3fe4c339866 0xc842304c4b8f7e) (w 0x45408e81de989b 0x30be617881c989f 0x208a628c16308f9 0x22444294c5392fa)) (q (w 0x86c40f48538686 0x13944294c558f7e 0x3c0058a7090a7 0x237642288dc94e3) (w 0x21461a814b0fa1 0x118262bc19b032e 0x1ec2230c44906ba 0xebc3c64b019602))) (q (q (w 0x31661a188870ac2 0x25aa62dc0330415 0x76c29b496b899a 0xe1c4ef8a2898bb) (w 0xd940214c5f8642 0x11da021c0a1014e 0x84c1b54365875a 0xdae0858b6c8427)) (q (w 0x143223bc28117b5 0x12e45cf450d85de 0x2b2e2558aca96db 0x2e3a1bcc4b706f1) (w 0x12bc4d344b78972 0x12e60f6858a895f 0x14f22c5c4d90d59 0x1f145ec453d89b2)))) (q (q (q (w 0x269e26c89fc8d5b 0x245a471c1d511c5 0x12ac33644bd897a 0x245e25a8b6a8cdb) (w 0x68a0c8c4b30321 0x12ac58d41a3968e 0xf4e5a383d28967 0x317a255c4ab137d)) (q (w 0x12d420049bf942e 0x12ce0d984b28803 0x106421383211465 0x278c3e144b58db2) (w 0x8bc5b846d98616 0x16e45188b36845f 0x1cfa4fec1f11136 0x9243b64a338282))) (q (q (w 0x29842b8853b07fe 0x1a942bc84cd164e 0x2c6e36e86b90b82 0x148a5b2cb650eb5) (w 0x76456b4b6b8ada 0x2e3e005800f0022 0x2e7e39e81410fe9 0x2472328c0050ca1)) (q (w 0x24762d885ad092e 0x2f663df89ad0e61 0xb745edc1390585 0x1d14615876298bf) (w 0x1dc4894c2b8f7e 0x2dfc5ba875498c3 0x2d3e0ed8b4e98c7 0x25fa632c1c10e21)))))) (q (q (q (q (q (w 0xbf43af4c67973a 0x13fc6338c698372 0x208c40a8b570b26 0x2fdc15287870f96) (w 0x2d5e42286c518a6 0x2aca629c2970529 0xe3a50ec48b143a 0x58c5414c6b8112)) (q (w 0x16f629c85bc98db 0x1d6c39e84b30fe9 0xcec444832498df 0x1d6c5f987f498e3) (w 0x22454b4c738f6e 0x3440e48130952f 0x61c178801098eb 0xf401f89f917f6))) (q (q (w 0x10f401c4c7781a2 0x98c0598c0298f3 0x206c61889c9058a 0x52c2ff85db0f0e) (w 0xf844214c038f76 0x1fc3808c03152e 0x30f45f988690fb6 0x1a0c02287bb0ff2)) (q (w 0x2a5e42f85d9108a 0x21412084e907a1 0x206c61887db0a46 0x31ee1b68391071a) (w 0x66416a823b0bf5 0x128c4e98c7d8e82 0x1d7c54b8c7b0902 0x197430886a305fa)))) (q (q (q (w 0x217c2ff89ab0bb2 0x205417c8b570f76 0x1fc5758c02952f 0xbf43af89a90332) (w 0x17c09980450ff2 0x2bae42f85d900ba 0x5b40b18c7d0ebd 0x1eec42f85d915d6)) (q (w 0x2a5e17c8a970266 0x212c2c983551695 0x11cc243819309fe 0x300c28d837d139a) (w 0x52c03f8079073a 0x1d7c61e8bf310d2 0x1f2c3c387f905fa 0x1b1405687bb100e))) (q (q (w 0x217c33b85d9108a 0x9fa0c9c6dd0d2a 0x1f6c4bb881b1862 0xe421d84b7064e) (w 0x11fc1b683fb082a 0x25fc1f084850902 0x217c337865d1096 0x1a3c0c982fd0ebe)) (q (w 0x5a40ab885c8327 0x159c21d80fe86fb 0x23742c984eb054e 0x17841f384ff06aa) (w 0x1e42e180050cc2 0x26a40cc808500fe 0x1a541d1837d0ebe 0x25fc36285d90cde))))) (q (q (q (q (w 0x211442f86dd1096 0x4cc05687cb0f0e 0xa0454b868f0326 0x3fe634881505f2) (w 0x64e06f89a9165d 0x1ca21bec1c90305 0x1d4225bc1bf0372 0x128c23f46618372)) (q (w 0x27360dc875a90d3 0x2372340c1b90d01 0x18dc1538ae50eda 0x646064a97908a) (w 0x3fc4104aeb83c2 0x2cbe251874281ff 0x2d2e0ea81d70ae9 0x3bc196864b0b9e))) (q (q (w 0x101455b89e301ea 0x1860308a8696af 0x1b5c24487cd1609 0x2a1e4bf89af11ba) (w 0x2b7c2c984ff18cd 0x18dc36e88390af2 0x26c43b14b05908a 0x2d5c1938b4906da)) (q (w 0x307c40c89e304fe 0x1b7435c804518aa 0x121c42f866f0db2 0x2d5c3a849b18912) (w 0x15443ad4b57945a 0x2d5c3db8c038fae 0x28c44f183270f1a 0x12241f089b105fa)))) (q (q (q (w 0x1b645fb8485090e 0xe44d7897f1096 0x217c33785d9008a 0xbe436e86b91072) (w 0x269c59349b181fe 0x1e3c40c82a5099a 0x1a8c3df8a87183e 0x25fc24489af1356)) (q (w 0x1c440a58708981b 0x46c08789970326 0xf8421c86dd1072 0x20f43844c1f9096) (w 0x20f43884c3d9126 0x222c1ed4c679126 0x1c8461d84cd0436 0x319c4338077107a))) (q (q (w 0x224c17e8997187a 0x20e442f85d91462 0x12144d586a30dba 0x303442583e112fe) (w 0x46c639488b81fe 0x20f438f411b81be 0x222c4008a31132e 0x212c24283e1181a)) (q (w 0x1b7441c80ff12fe 0x311a400c2f91362 0x2d5c5a48c6f14ce 0x2fdc17e8a8913c6) (w 0x121c24483e10db2 0x19bc41c86b9090a 0x1b744d7897f1096 0xe4268804510be)))))))) (q (q (q (q (q (q (q (w 0x26c6556834e9117 0x212c1f08a89183e 0x222c07f84d1001a 0x200607f82f91002) (w 0x1d1c3a78a970e11 0x265c388488b8e9a 0x43c08d888b17e6 0x121c36e883901be)) (q (w 0x212c1f0897f0912 0x222e4d787048237 0x74c0ea89b50ed1 0x1c442288b2094cf) (w 0x1ed63da87bf132e 0x15d453083551581 0x217c337840513c6 0x1ed2544c6dd0d72))) (q (q (w 0x265c01c8711089a 0x121c24483e11512 0xa0426184c7135e 0x1ecc42286c50d06) (w 0x1ee426680ad0f56 0x1ed607f876b0f6e 0x30a45ab83790ea1 0x1e321bcc405145a)) (q (w 0x11345904a8997c2 0x300a560c7590e12 0xe436c8a8906f2 0x265c4338ac086f3) (w 0x1b664a583db00ee 0xd3c20888c91641 0xde408d86d91362 0xbf44498a31072e)))) (q (q (q (w 0x1214243848907c2 0x303426184c717ee 0x2114362868301fe 0x217c33b866f0bb2) (w 0x20043da86dd0d72 0xa94442411b85f2 0x1f344f18a8706aa 0x121c244880f0f1e)) (q (w 0x25fc42589af0cde 0x8b425c437990be 0x20f236ccc471236 0x222c0e481850762) (w 0x2a5c39380d1127a 0x1efc408878f0f9a 0x12244a787911032 0x25fc4d78485090e))) (q (q (w 0xde61bc803909a2 0x1ed62bc82d71439 0x200426886d906f1 0xde607f811b05f2) (w 0x1ed63b587b50f21 0x200619083e91641 0x14e442583e10ac1 0x26ac351821b0a3e)) (q (w 0x1ff436c87f7099a 0x1fc43bb87b1160a 0x1fd407f84d10f8a 0xde617c83791023) (w 0x16e42bb83010dad 0x18dc51b488b85a2 0x8b4623494b908a 0x18d458249b19236))))) (q (q (q (q (w 0x28de33c868b039e 0x1b8a544c5b31789 0x212c1f08419063a 0x158c26f89348dc7) (w 0x341c486e3081e 0x212c1f080ff06f2 0x23dc0ea8b048dc7 0x315413f881e926b)) (q (w 0x2b7c5ce4a97926a 0x2a5c560c77f1032 0xe421d830b06aa 0x19bc31b884b12fe) (w 0x2fdc36e86b910be 0x1e4254bc8450d8a 0x2a5c20a8a37946e 0x12041fd836d0dc6))) (q (q (w 0xbe44bf848508fe 0x24d456046e386f2 0x10ec5a4830b06aa 0x11fc24083fb0716) (w 0x19bc35c848517ee 0x25fc42586370d8a 0xe4422885f0dba 0x10541c88a36926b)) (q (w 0x24d4523847f0902 0x1b8e1bc82f90dc6 0x24d638f896b0e41 0x43e06f810f18f1) (w 0x2bba461c8c30415 0x33412e8a4784e6 0x24d408788c3052a 0x252c1fd8297054e)))) (q (q (q (w 0x212c24283e108fe 0x217c337837912fe 0x26ac35186dd0d72 0x3fc37184d10db2) (w 0x24141eb410f85f2 0x1fd458287fc86f3 0x1b146068bf70f8a 0x4cc17c8a67108a)) (q (w 0x1ed43bc46e3821e 0xb8c24b86d08f6b 0x5bc0b886b10f22 0x26b439f493582ca) (w 0x22cc2fd821b18aa 0x4cc0b18a9797b2 0x28dc0af8a969583 0x1b8c49a81331582))) (q (q (w 0x244408746e3821e 0xa5249ac6e309a2 0x2a1c54bc2971186 0x30c064884b07c2) (w 0xbe449a87b501fe 0x1ed617c8811021e 0x1f343b1877d1855 0x9840f0853d123a)) (q (w 0x2fdc45989b30612 0x1b1436785d90746 0x25fc4258bd90c6e 0x146c533884510be) (w 0x28dc056816902be 0x1ed426889110266 0x1b8e08786e305f2 0x1b6417c811b1021)))))) (q (q (q (q (q (w 0xbe407f86e309a2 0x86c44585fa8237 0x301a3dac6cb0ed6 0xd542a782f50c92) (w 0x10ec2da85b90616 0x28a41fd893f083a 0x1ed402f816308f6 0x12140998a670072)) (q (w 0x212c1d1885f0cde 0x21143628bf712fe 0x1b8c08d80ff021e 0x2a5c4a547b585f2) (w 0x12141f080c30192 0x43c3da897f1096 0x17123dac6e301fe 0x314a408c05f00ae))) (q (q (w 0x7644a589970326 0x4cc4aa82fd03ba 0x64e42286c50872 0x263420788c90649) (w 0x64e4498a310326 0x10bc2dc827505e9 0x230c2a78461052a 0x32c0af89ff107a)) (q (w 0x224c0c980c90186 0x212c24283e11462 0x1ed417c810f12fe 0x1b6407f86e30236) (w 0x3fc26886e305f2 0x43e0e086e48197 0x1d543ad86e10ea1 0x23b416b84aa8237)))) (q (q (q (w 0x6e43aa87630e9a 0x7761f885608327 0x14e429183730ea2 0x1d743a68b270436) (w 0x26ac35187551172 0xbe40c986d90372 0x3fc17e8b33139a 0x1ac20c9c4d10196)) (q (w 0xe2454146b1837e 0xf5a371c451107a 0xcbc3a883f1071a 0x159c2cb46e5864e) (w 0x2d7c0fd84f1060e 0x1d3c02286e50876 0xe2372c1b90e8e 0x225434a86e50dc6))) (q (q (w 0x1d6442286dd0d8a 0xa0434082f90372 0x48425b8b3301fe 0x64c17e89cd1872) (w 0x124c2c546e38196 0x2c6c36885ad091e 0x1d8c2c982d709fe 0x1b143a3874f11da)) (q (w 0x1b963a688450d9e 0x128c36c896b0eb9 0xd3c1c0847c8f6b 0x1b4420a883d090a) (w 0x1d8c37282d70072 0x26ac35c86a30f6a 0x6e43ac874d0dba 0x1344371810305f2))))) (q (q (q (q (w 0x273425b8c3901fe 0x3fe065819305fa 0x1b8e0b1815f0d01 0x64c17e84b701fe) (w 0x6e43ac40cb8196 0x64e1f883dc81ff 0x2ed2372c4091849 0x22f44bb475987e2)) (q (w 0xd1c26847b58716 0x1c1c58913127a 0xb6004802c9097 0xf72445c8b31751) (w 0x5c44bc489380b6 0xebc51448c3801a 0x13842ad48c98642 0x109451a455b89be))) (q (q (w 0x230e1c688c2923b 0x21ba49ac4771419 0x91c437496b83f2 0x283604881aa92f3) (w 0x28de3d2896b1029 0xe5a533c1e5169d 0x77c5334a87800e 0x28860b68a2094cf)) (q (w 0x1e8c39788d30f25 0x2a5e2828a5491a7 0x2dda560c55b153d 0x5ac3474aef9662) (w 0x2024192416782ce 0x202617d87ba82d7 0x244a582c0c101b5 0xed42964b1b868e)))) (q (q (q (w 0x1d444c1875c9663 0x52c2374b498eaa 0x6e43aa446f80ea 0x2d5e0dc875c969f) (w 0x25fa5afc1c10e41 0x183c120497f80ea 0x2a32307c07503f2 0x158c2b085110a8a)) (q (w 0x1d261d98748973b 0x2a3a5dac6cf1565 0xa942e54a8f8636 0x2f660df8738978b) (w 0x2f8637e81f90ddd 0x1d41e883731035 0x7e45c1875a9807 0x20540fc87a49707))) (q (q (w 0x30360dc8760980f 0x260260fc1b90e95 0x25443ee498180ea 0x1b1e03a86c692a3) (w 0x66a0cbc075032d 0x1d421d419b80ea 0x131e03a84c68877 0x662261c0750985)) (q (w 0x1d40ce419980ea 0x11c603a8470833b 0x1312236c07508d9 0x1d426044c580ea) (w 0x10fe03a843e8983 0x10f2220c0750881 0x1d4239443d80ea 0xf3603a83cc88e7))))))) (q (q (q (q (q (q (w 0xf421e7c075079d 0x1d42fb43d180ea 0x25f603a897c8bef 0x19024cdc0751335) (w 0x1d4422464180ea 0x1b5e03a86d6908b 0x1b722ffc0750bfd 0x1d44d546dd80ea)) (q (w 0x217e03a885e9357 0x26d22e0c0750b81 0x1d44d449b580ea 0x282e03a8a0a9353) (w 0xce243dc07510f5 0x1d4539433980ea 0x213603a884c94e7 0x2102530c07514c1))) (q (q (w 0x1d4424484180ea 0x1b6e03a86da9093 0x26ca368c0750da1 0x1d40d749b380ea) (w 0x251603a8944835f 0x1dea13fc07504fd 0x1d41ce477b80ea 0x17ee03a85fa873b)) (q (w 0x2fd2558c0751561 0x1d45f14bf580ea 0x2f3603a8bcc97c7 0x311246ec07511b9) (w 0x1d462b4c2580ea 0x26b603a89ac9853 0x32a2e9c0750ba5 0x1d450e40cb80ea)))) (q (q (q (w 0x2fce03a8bf2943b 0x252a5eec07517b9 0x1d4339494b80ea 0x2ee42a7858e80eb) (w 0x19bc21f458f9626 0x2dec49a874a8ce7 0x30ae2f98440926b 0x30ee44383eb14a1)) (q (w 0xf3a016c0290059 0x12242624c3d810a 0x4e40cc4c4587c6 0x2e9c02785ce988f) (w 0x190a629c4c5079a 0x267a05cc41f0172 0x153c2b04643882a 0x14241578a2298af))) (q (q (w 0x196426242038406 0x288e2a28b128cb3 0x38409180af032d 0x217c34484c0815f) (w 0x31a64ad80aa98cf 0x674637c85b0bfd 0x31e644f89aa98e7 0x1b40c2812b0155)) (q (w 0x1940ac818498f7 0x163422b80da98fb 0x151c299458d84fa 0x320610d89b498ff) (w 0x25da63fc38318fd 0x2602641c36106ba 0x30ac0ce4c85880a 0x3226202846c990f))))) (q (q (q (q (w 0x11ca645c66f13c5 0x9d42dc4c8d880a 0x324611880aa991f 0x2072649ca490ec1) (w 0x2fb429f4c95899a 0x325e1d6839297db 0x197e32f885b0331 0x241419289d91395)) (q (w 0x93c3dd49cb9676 0x17ce2f9843c9933 0x28ce3fb8ba91465 0x29441a88a8714ed) (w 0x87c5f6478d8f1a 0x2fb617e87a4950f 0x6aa64dc4050881 0x4ec3a14c9d812e))) (q (q (w 0x197e32f83cc993f 0x16e2532c54f14c9 0x21143414ca19136 0x329642286369947) (w 0x138c5c34ca78612 0x2e1e2a0843289c7 0x32a629683ab13ad 0x246c3a4822d0b75)) (q (w 0x12142624cab8a9e 0x270c1ad84f4995b 0xcb619684ea86b7 0x25ea4e1c4050671) (w 0x19bc2204caf836a 0x180e30189aa9963 0x32ce0e981d70a45 0x11cc0ce83c90881)))) (q (q (q (w 0x32de17d8752996b 0x170265cc1b90072 0x43443f496d92da 0x122c261403b8076) (w 0x303e04e8c0e90ff 0x2aa65dc5090ac5 0x61265ec06d07e6 0x12142614cbf81a2)) (q (w 0x9ee13a827a9983 0xa42661c6a50b81 0xe0457e4cc584a2 0x2bf642b83db07ba) (w 0x164444c8845109d 0xa0e1418bd6909f 0x10ca44cc3ab1541 0x1f9444c4cc7944e))) (q (q (w 0x15042998561099e 0x158244cc7eb099e 0x1fac2a087e5198e 0x133c44c80fd0592) (w 0x331e14f8ca69133 0x1e6414f8cb91081 0x21061f0889916a2 0x213a664cb191321)) (q (w 0x2d44420856309fa 0x210644c87eb0fda 0x210244ccb190ac5 0x1fac65c84d11992) (w 0xf8465c8b169083 0x27a651f89e89997 0x213a666c9430fd5 0xdc01a4b5196a2)))))) (q (q (q (q (q (w 0xa4414e80df0e2e 0x2b4128887d0516 0x1f404186f710e2 0x82412f84ed00ee) (w 0x189c0fc860f0696 0x144445685050a1e 0x1e6427e8b510fda 0x1a5c2ff86250fd6)) (q (w 0x158c104c7cf0b82 0x3f410b8227044a 0x89e6658ccd0fd6 0x1fb40528a390425) (w 0x2d44003891500aa 0x158c37b84fd0412 0x29b46658ccd0fca 0x89c44b85370fd6))) (q (q (w 0x15a45df42099082 0x19241d186db0b62 0x1b3c11d81e1079a 0x19742ff8625108a) (w 0x13b420e832b10be 0x7e4192825f09de 0x1444456850f0c4e 0x1f8c27e8b510fda)) (q (w 0x1f943cc87c30ee6 0x1fbc2e086970fd6 0x1f3c66682090ac6 0x225c3f58a6d1996) (w 0x14bc29c853706da 0x1472104c841044e 0x12141b989830ace 0x16244fe85b90fc2)))) (q (q (q (w 0x189c192884f05d2 0x22b465d85070fda 0x15342a78c270fce 0x158c2b084fd0a72) (w 0x1fac3f2879901fa 0x1a9434b87e91996 0x89e3e782090b82 0x2d4461388ad0fd9)) (q (w 0x170434b879909fa 0x8243f482270ac6 0x1faa104cccb0fd6 0x32da113cccb0ac6) (w 0x16e44fc87370966 0xba44fe85890fc2 0x2d443f2854f0c4e 0x13f466580fd0ac2))) (q (q (w 0x14143f685070a12 0x2d421a5c7eb044e 0xd2c19285610a9a 0x1f9428385050fda) (w 0x89c27e8ccb0fd6 0x162634a86dc8697 0xf7239bc7e9184e 0x2fbc0cc47cf811e)) (q (w 0x3b40cb47e58c1e 0x1f9403f877d15c6 0x172c30587cf0ea6 0x1514313825f03c2) (w 0x1fb428885610dee 0x1f0c3b987e316a2 0x146c07e82b91972 0xc9c4bb87e110b6))))) (q (q (q (q (w 0x8242e0869709de 0x13f439b85ff1286 0x1f9c3cc81f9044e 0x3f63f58ccb0696) (w 0x11ca104c37312d9 0x31e42d8422786e6 0x151610b8a5e8697 0x26a40cc8aeb0589)) (q (w 0x26ac315885f0bb2 0x1bde36289968c4f 0x151239bc4971091 0x19cc42f454586da) (w 0x23923ccc32f0ee7 0x2bc091801704d6 0xd2a00bc19b024a 0x15e436d40af85ae))) (q (q (w 0xf741ae8a948247 0x133440a412587b6 0x11ec58f847e84d7 0xd760d8872c8697) (w 0xabe15582af1829 0x1a3a00bc0170611 0x148a36dc115023a 0x2fe43aa47e19986)) (q (w 0x1ef23f2c9e3087e 0x52c3dd47e7853e 0xb4436847e98ff2 0x8cc2d985568fdb) (w 0x16ce4dd85fe8aaf 0x317a3f7c24f1369 0x223c52b48419102 0x14743e4484f91f2)))) (q (q (q (w 0x272a43ec30d0622 0x8b429748818a86 0xb4c2e5488f8b76 0x22b60ca8bbb0586) (w 0x26a43208b9b1781 0x17fc2ed88e3115a 0x226c5408928915b 0x21d21f6c3ed120a)) (q (w 0xeac50c48758716 0x30e06188a291cb 0x20f2451c38b105d 0xda44ac49158636) (w 0x5740c149598262 0x16842c2896892db 0x265e04283d092d3 0x26d607b8c2b1521))) (q (q (w 0x10f21e9c95b07a5 0x1b7444a897f167a 0x272e1978c9a9377 0x29a2316c62d0e7d) (w 0x1d8a50cc8c70566 0x1d163df8745188e 0x116a540cc6f10cd 0x2c7e5dc842f1196)) (q (w 0x2d460f0877d0bed 0x48421c8b1f100e 0x3a4130829703aa 0x2d425dcc0e91562) (w 0x9840ea8bb91016 0x2ac615380e91562 0xf72408c0071021 0x266a5a8c3df0756)))))))))) (q (q (q (q (q (q (w 0x316c4e348419082 0xfec21d499b8416 0x2ee624f8a7a938f 0x32825dfc8cb0649) (w 0x22ea5f7c31d0b0a 0x271a5fcc31d081e 0x23431449c7865e 0x8be270822e98b7)) (q (w 0x29b2270c869096d 0x127c5184225844a 0x1636218858c98bf 0x2fba637c1c518f9) (w 0xee44644bef8646 0xf4e5a383d29193 0x10ca191c32317f1 0x63c61444339142))) (q (q (w 0x268e4d189be9143 0x2f8a4dfc4d713cd 0x15342dd49e7836e 0x2e618780b897c7) (w 0x1f925fcc1c918f5 0xc3c37247e58872 0x2a1e0e98a868dcb 0x2452065c5910195)) (q (w 0x7b42c7431f863e 0x5540238a908b1f 0x245614f874a82ab 0xf6a614c4d709d9) (w 0x22f255ac82f156a 0x158245ec05700b6 0x61a63dc5431952 0x14242ae4c219842)))) (q (q (q (w 0x1f440a587ac98fb 0x52c1134c9b8ea2 0x5d602b8174844f 0x32860d68189096d) (w 0x1e4a654c9150ec1 0xa7c41047e78fce 0x31ec4f24cb78f4a 0x330e2ec819893cb)) (q (w 0x1f7a665c29f14ad 0x2143ed4ccd8916 0x33a668c75f199f 0xb8c3df4105820a) (w 0x1f42171c8b30e62 0xcbc21d48b3999a 0x334e0368188999b 0xce619c86470d31))) (q (q (w 0x3356296822f0a6d 0x2cca636c38d18d9 0x287c2994cd785fa 0x10b44ad8ac8943f) (w 0x336661b84c29593 0x10f43d080eb0e3d 0xf945d34cdb999a 0x1d8266ec4c3098e)) (q (w 0x257266fc709054e 0x224e19d89051126 0x2f8e4fc8be30649 0x6001800101f5) (w 0x2b22001c0d112d9 0x18bc454496d8a0a 0x33861b983cc8c5f 0x1ec409d8b7f0e61))))) (q (q (q (q (w 0xb5439a4b7596ea 0x338e10d85fa96ff 0x18ac45489270d41 0x2fc0c246a18d6e) (w 0x1e6a064c25d0192 0x6c43a0492797fa 0x9dc6474bfd8ebe 0x50416a85fa84ef)) (q (w 0x1d0c0e28702991f 0x86403e860e99cb 0x2e560788b9499cf 0x2642447c549111d) (w 0x2202674cb13076a 0x23ec50048818642 0x285c63d4a018e4a 0x1c1e0df870698f7))) (q (q (w 0x13343db4ceb8382 0x2c1c3d14ced8f72 0x33be62f8aa0960f 0x320e53c8c830649) (w 0x140a678c3e91535 0x19741e84cf38d3e 0x33de306822099eb 0x21da67cc36d1291)) (q (w 0xa5c4be4cfb970e 0x22c08381aa99fb 0x36c13c8188820f 0x2fca67fc00d00ca) (w 0x52c2394d0181d2 0x1f8a682c4051a07 0x136c26a87f116aa 0x2d560dc875e8fc7)))) (q (q (q (w 0x1ec4683c9af0f7d 0x324664882f69a13 0x14541f489011371 0x145618d84cf138a) (w 0x14541c18aed1371 0x7b413982290b42 0x1c004825d03d6 0xbe4159810d052a)) (q (w 0x7ae15988c71472 0xac5a88a191471 0x32ba015c1eb0066 0xbf42e5875f1736) (w 0x201c3c387bb15ca 0x176431f87230f96 0xce00a885f0bfe 0x1eea0f5ca731045))) (q (q (w 0x32bc391427385f2 0x25ea28ac75f0fd2 0x1d7c57288c7976e 0x1c9c3e688c69203) (w 0x231e407878f0ec6 0xbe401580330071 0x1e1c48087ba8067 0x240639187cb100e)) (q (w 0x231a4bdc5051555 0x5a463ca5705a6 0x2e043a685f700f2 0x1ecc38887ab0ed2) (w 0x16fa00bc5ff0c7e 0x231c2a7859d07a6 0x2404534800b002e 0xab41588ca705a2)))))) (w 0xac01c8015052e 0x18fc42f85d90bca 0xbc2f90bfe 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,10256632915856673923083),(1,56826413324833400894414988),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,80274013634694),(11,616558824733254072623346802720),(18,62871522074282909435568268),(21,9187442432839349641351),(22,119861197004935),(25,75264487672050178703024160),(28,14362820694),(29,6752269527285920596103),(33,50780788066544879878111366),(48,114363102224523),(57,544755279439118145865691332752),(58,414381199000682528),(87,68726725247035),(92,2028471242300489109506482273075206),(94,544757697290793403921059741836),(97,120960977133715),(98,98416425255046),(99,1121528813870399654),(100,66497783078346374518120588),(101,126456119214201),(105,8117409665079062012051),(110,8523413693780991590534),(126,14362787926),(127,15369224225),(130,64987511238522682488291475),(131,5903674260600472608903),(132,716156463526002742),(135,10201727009),(139,1058470171944542378),(141,8486484171885462085662),(143,963870386017198219),(145,68727597793372),(146,1026942225035681934),(168,1338782645162543749576811622776838),(170,26125345419253054536899987026500122338348511674374),(179,1080966725577695366),(181,131955624083656),(185,837756402579759239),(186,8043618172539877081231),(197,16174096465),(200,104584701383993040281280543),(201,1085481322938507406),(203,1288047087694594070),(204,1288047087694594062),(205,1288047087694561294),(206,1288046537603203086),(207,11585118260682304167978),(208,8043496572600890507354),(209,9298280541963551178924),(210,203423811911730),(212,981902929555538066),(215,10551803352778528759833),(231,80273610948643),(236,91819019944070),(237,94018043199622),(238,132506990534801),(239,124804368777350),(240,222108060123170),(241,92918531571846),(242,95117554827398),(243,99515601338502),(245,1135039051452530730),(249,194620672491619),(255,1324114369164140550),(257,8892371075658583056529),(259,1040455772025569414),(260,486447589735653418),(261,126455112851590),(265,128103306305670),(266,132506654941329),(272,1342130966965346314),(274,1085496717980688557),(275,104576031409769848825667615),(276,102266125508746),(277,128655344099466),(279,130304208887976),(290,1053962166485147738),(294,1000367381845491118797169770530),(298,11289668611578937106450),(300,102266796671155),(301,100067639189650),(302,102266662445202),(309,131956831248483),(313,16107626554),(315,139102986379445),(317,136904768463029),(319,58830784905258),(321,891425031574011809570312609843),(326,31133529501157608485175306),(333,15089981642828732096546),(340,9150125523854927757336),(343,1080965627676819609),(347,1121530463137374361),(355,15054155518791203438630),(357,1139539913039519931),(369,138550948626493),(370,37480390031619712922959900),(396,14794739153262386675778),(399,14430052505),(401,1139531116678127770),(406,13208337187768711700553),(408,2028466291749552967052931537059858),(411,12027664488512367419398),(412,109118173252581696601702472),(418,968388282986668167),(421,66499000698567076326113426),(423,8486470663288824971398),(424,126458200121478),(429,8560329705974331482318),(430,1441184320109928477),(431,1049465171377447046),(433,16175169737),(434,128657693171867),(437,968361341193633816),(444,8892357580805170086086),(445,12175256455500821782538),(446,56825306493165181198278796),(447,12175328519691929477130),(455,8671005660219421343883),(462,50032946708506),(466,1396149423549374502),(485,886401339703400408729478545442),(486,1504246261309063182),(487,1504246261309030414),(488,1504245711217672206),(489,1974493),(492,7933036814230610911367),(502,76473450479740094760231119),(507,131955422773392),(508,7302553858654304753029742290657352),(512,7017961338679986557122570189225990),(517,16175136849),(518,12470404365078758055954),(537,1139540462124204220),(539,1139547611097555175),(541,188022327492678),(542,188022327492630),(543,188022327394326),(544,1540278906820018198),(547,132506990543049),(558,16644751512),(559,819754099772031030),(560,9150553451042148909206),(566,1558296054712647754),(567,12765561280206010277919),(568,1558296054712582170),(569,1558295504352788506),(571,711652309847171095),(596,990912328102027403),(597,68727262109756),(598,1540278906819895321),(599,193519348686880),(600,4026990623),(601,6107160605),(602,70730241085243671794827402),(603,10604478497),(604,1139547061341356205),(605,8296213655892576140887563882840074),(606,43432857034774),(608,23623073872),(609,23623073824),(610,193520221159456),(611,23622975520),(612,8412701701392563749003),(615,1917155),(616,1884387),(617,10551929453568162258970),(622,124806650757288),(624,9335038905074752634913),(625,9335174032310597722319),(640,197919140266056),(641,197920146923592),(646,1139514620849135674),(649,1085494518957547689),(650,86447051521488350528864343),(651,119856968712225),(652,16108036281),(660,8744815151213861757070),(666,1062978719843696715),(670,490950638600355874),(671,200119438647372),(674,1062978720111353899),(677,8670987640872774353051),(680,10551947481162623221791),(682,626472924366164552817562976456),(683,130307833176253),(684,1135039063399170220),(685,16175112400),(687,132506990542953),(693,11437508292489815449622),(705,112443752373287389384572978),(708,359),(709,4021867635813772755010),(710,134703664504978),(711,1121528813870055597),(729,30239925518358),(734,1139544860908814445),(736,424),(737,14351864145614343323654),(738,8486466158039661658246),(739,14499438098204019736582),(740,14647012050793696149510),(741,213311967100962),(742,14942159955973048975366),(743,15089733908562725388294),(744,224856839192610),(745,563016480049299488),(746,3449143),(747,3481903),(748,3514655),(749,3547451),(750,3121439),(751,118477903405421912725274630),(753,3318039),(755,3186971),(756,10470162465),(757,3318043),(758,3416349),(759,707150362641645626),(761,157785757728790),(762,927821796849270862),(763,17594266599438),(764,216060746170402),(765,32989308600346),(766,220458792681506),(767,432),(768,3187043),(769,7785300018),(770,30831297992210755663183878),(773,3186987),(775,56628540162062),(776,3547439),(777,3186995),(780,3350835),(781,3383607),(782,981902930159517831),(783,2150187985563742832928427178475552),(784,1085481323207401670),(786,3547447),(787,16616688734915927710245041187701604370),(788,1085481323139809415),(789,3416379),(790,111834272093205015187308572),(791,1562782060006268954),(792,1711498158918041660),(793,37480390031619712855851036),(794,80273610948675),(799,3547457),(800,30790016974870),(801,8523382168583599734931),(802,14647165200672710262850),(803,3187015),(804,14942313105852063088706),(805,15052993570294320398402),(806,3219805),(808,1338782651207984607975840436797446),(810,3318091),(811,72845418363038630533013646),(812,184174372323360),(813,3481935),(814,3514703),(815,24181431311140196295327758),(816,113260301500449),(817,3285329),(819,3318099),(821,108207753123015370616922210),(822,414381199335882774),(823,3514711),(825,235851083202582),(826,3416411),(827,3514715),(828,80273610948709),(829,2515266406971510306941989988876316),(832,711649014735487009),(836,3514721),(837,1035908187906162790),(839,131951194357894),(842,3449191),(843,3481959),(848,1032518465439075042392178876442),(849,3416427),(850,3481963),(851,30225580694789333429927951),(854,539769060099315557196938428422),(856,702641815480746017),(857,139104060407989),(858,3383667),(859,3416435),(860,3449203),(861,3039585),(865,1116972981198831736),(867,544999332760715296),(868,1040449725315760270),(869,1053922586415644778),(870,129757607059595),(872,68727597662268),(873,47833453879327),(875,8121122872),(876,9335169526511544582330),(877,1080982120351064202),(878,420),(879,15237947467412210933847),(880,56630956449871),(881,8080385559347973898273),(882,247614305056154502556540813318),(886,1026919683100868776),(891,1855615551587426329),(899,85772107784216),(902,684627416971264024),(918,1441184320109936669),(923,68724845707293),(930,708177871660773688811612012558),(932,16175046861),(940,1085487920612253835),(947,819735405792378934),(949,837749804301860922),(950,299613227610234533880162320418),(952,113812943978638),(953,5839044630),(954,14315123807345938333762),(956,981864992377716826),(957,9150404802557564420126),(958,14942159955973921456143),(960,8486488679886492393677),(962,1950089428668399638),(964,70730683825120790760251596),(966,616564870211096047188646158540),(968,1134987379708313724),(972,56630687948822),(983,13355929156955451023419),(986,71032804604059206840533146),(999,936862535235395729),(1002,927840490828922958),(1008,58830449360938),(1009,203424282624101),(1010,12618554831202262114374),(1011,1116994974383554617),(1012,1080983769818849307),(1014,103912238424156),(1015,32439284351002),(1017,229),(1024,9335137994165448188104),(1026,1053941280395296874),(1028,16107429946),(1030,1116991675178483832),(1032,1035945575932190859),(1043,1504246261309063238),(1044,196819561537603),(1045,196819561537571),(1046,125358554357963),(1047,113813011112078),(1048,3383583),(1049,3357699267020460384278),(1050,770202407363797126),(1051,1058459725644046478),(1052,3449209),(1053,3088705),(1054,125358755643545),(1055,1085494518957400233),(1056,37781108803955435071840278),(1057,23622975519),(1058,413),(1059,3088695),(1060,6174670880),(1061,8670956116773820285063),(1062,58830784872486),(1063,4611951761595419590678),(1064,1058466873409683663),(1065,9150666051479267893455),(1066,1026937277166174350),(1067,1026937277300465809),(1068,8412670174545636294795),(1069,3547423),(1070,131956026343517),(1071,428),(1072,131951864815675),(1073,114363101986887),(1074,1121528814205796553),(1075,10551947470165694996494),(1076,1139531116342124698),(1077,94912114091322507130232882),(1078,8043712770668483002454),(1079,1396182408629731366),(1080,445884951620042758),(1081,139104596893867),(1082,8670996659618042208395),(1083,1139543212648366288),(1084,8523422700980246069390),(1085,4612172451171568713757),(1086,199027308986435),(1087,193522435842080),(1088,75264524660125465249964237),(1089,6862904954082770862138),(1090,30226244885683271100694562),(1091,1040449725382910154),(1092,1139531116141191322),(1093,11585690271164783878194),(1094,563016477834674208),(1095,1139539913509404845),(1096,125908511481958),(1097,72846193315469501341966475),(1098,3449175),(1099,129207784546474),(1100,16175136800),(1101,1139536064883155144),(1102,1396148323769171990),(1103,3416445),(1104,86446239810705903323439126),(1105,1058466322848489614),(1106,968387729405624455),(1107,113260302041103),(1108,1414163272303042586),(1109,1135044010932404326),(1110,16616688732438838041762871605100363782),(1111,139104395854029),(1112,1035947767908458579),(1113,1135026966689980494),(1114,1035930179346415677),(1115,1026938926702125198),(1116,1053929181136314398),(1117,9335079442422691332250),(1118,8412701700842337722507),(1119,986402131404865678),(1120,66196252509633430609363084),(1121,986405980031377547),(1122,8486340030308973068315),(1124,130306826485965),(1125,1974473),(1126,9334975841487306236045),(1127,129206173802669),(1128,1040445877024596103),(1129,777497073694674804765800972314),(1130,1711436585998450748),(1131,968391031765778567),(1132,1630427866859126826),(1133,1026941125658214554),(1134,8121024568),(1135,113812742193233),(1136,1135037413930401964),(1137,30225580726326077035724806),(1138,7564079388915934544008),(1139,32342455320772237928316934),(1140,206716306890808),(1141,837748151007264798),(1142,1135043456143368222),(1143,1360145915297710094),(1144,1117021357562339383),(1145,1630414672786972770),(1146,936862532081139847),(1147,1666400589724663858),(1148,1396148323836420118),(1149,136349642858551),(1150,1117021362931564587),(1151,1080949680864993339),(1153,986402128183541899),(1154,1085492868750647503),(1155,1414162722278686746),(1156,127008760782983),(1157,8043748777478558138458),(1158,1612345298024710199),(1159,3121467),(1160,129207784136843),(1161,1058466322848465038),(1162,819742001720664094),(1163,409871001766641678),(1164,1540278906819895327),(1165,1139543212648317098),(1166,70730278001254219222991052),(1167,1085487370991165530),(1168,8412701704141543784598),(1169,13651730146204387655762),(1170,139104597278781),(1171,8043618185727237677083),(1172,1139544862318485724),(1173,1396148323836420134),(1174,1121516168411824152),(1175,1666385743700254775),(1176,9335079442422691348680),(1177,16645005492),(1178,963870386419859479),(1179,990912328639144083),(1180,1040455773166289031),(1181,1116992773615460380),(1182,1058470170803519626),(1183,134704537428114),(1184,7600896314770914394139),(1185,139104396075216),(1186,58827899101234),(1187,1085497268072161425),(1188,1630433364417462346),(1189,1139531660124422176),(1190,1139531115805270173),(1191,138553096110173),(1192,1135043459364593742),(1193,1058466323049865370),(1194,114363102093451),(1195,986405979695562898),(1196,564567458592767445992035500180),(1197,15302631633),(1198,1085485721589465289),(1199,120410617782426),(1200,134705476894920),(1201,968389382498336903),(1202,120410819149978),(1203,48060409819999336426815512),(1204,76473745614134474224230584),(1205,1396182411850997810),(1206,9187564043226448634056),(1207,139104060407869),(1208,16980476117),(1209,120960977641674),(1210,1139539913039519898),(1211,1058466322915647686),(1212,1396182408629755942),(1213,9187564043225039036551),(1214,8389599288),(1215,753696),(1216,50583642456090),(1217,481935743771099215),(1218,68725584314442),(1219,203426093613138),(1220,1135043460169924701),(1221,139104597278893),(1222,8634067138824709456076),(1223,1441220603993653277),(1224,136905372786896),(1225,2028466291749516060052333485178886),(1226,16174940265),(1227,1504245711217672223),(1228,856725236208822013031818412063),(1229,1035942277397414055),(1230,564565645462391544464620978314),(1231,1040449725517127830),(1232,1558314196654440474),(1233,1058470171944599757),(1234,1139539913509298381),(1235,558506282278354978),(1236,17594266632214),(1237,416),(1238,8388870173),(1239,8389353504),(1240,9335137998015013822650),(1241,32989308665882),(1242,26297162157928485549760526),(1243,753689),(1244,114363102478471),(1245,986372986628210710),(1246,8486466158589753508040),(1247,472934040799182882),(1248,1121523315976364201),(1249,103375185313604048674996296),(1250,1040455772629557383),(1251,1540347077950365775),(1252,11585037213481465954335),(1253,12618036867212570648598),(1254,126454441230369),(1255,9335137983717805637662),(1256,891425031574011810672575840326),(1257,1080966175754780699),(1258,11437373169657520209951),(1259,8707921672962785788108),(1260,1121528814205984976),(1261,14020088496555785945139),(1262,1139544860908806301),(1263,9298240006267967611082),(1264,9298240006267967471818),(1265,188022595969094),(1266,9335137998015014060238),(1267,50033617788953),(1268,71032804604059206840443037),(1269,114363101405199),(1270,231453774987314),(1271,76171182131347190535807180),(1272,9335169523212002951373),(1273,118211594018951),(1274,110025605586145804856950858),(1275,127558852821031),(1276,1139536064882999453),(1277,203424885522482),(1278,76473708761173775380611253),(1279,139104865845468),(1280,11807033183452638183479),(1281,1085494518957662409),(1282,203424885801010),(1283,1040455773166624934),(1284,1085494517682217105),(1285,1504253408134668358),(1286,7637672709877644050571),(1287,990912328638914717),(1288,13873572905823675138120),(1289,1378133375638200343),(1290,111838108835818465202454612),(1291,1085496717980950733),(1293,198468560125986),(1294,563013731203121184),(1295,8707921659766699933834),(1296,1058466873409265803),(1297,1121528814138876077),(1298,127008761258150),(1299,139104396075209),(1300,990912328907784394),(1301,132505110683753),(1302,1540287703517159503),(1303,120960977158219),(1304,1139547061341618381),(1305,6369256037377223101650926905475099),(1306,70730278001254219290099916),(1307,11438062316066542919730),(1308,136904500150425),(1309,9187527987488173162550),(1310,1414224295265525810),(1311,1026942225773822109),(1312,152227352245898735853438927593588259653467480052457842288022380616),(1313,1044962122311057576),(1314,1139544862318362829),(1315,139102986346675),(1316,9335174030106943537182),(1317,1085496718383489169),(1318,1540278906014392339),(1319,1085496717980852429),(1320,136904500240588),(1321,1121523315976560841),(1322,1044962122311319758),(1323,1441220604195176480),(1324,828762947891413043),(1325,1139547610493149365),(1326,1139547609687875765),(1327,1062978720112394410),(1328,7785431122),(1329,1612416766616059942),(1330,1139543211641249949),(1331,9298240006262598221958),(1333,130306826453197),(1334,1085496717980573866),(1335,6383294111765278867592),(1336,1026919682631073959),(1337,68723436568618),(1338,1044962122311327951),(1339,1035945575999725770),(1340,129207314849999),(1341,990912328907743437),(1342,71335294353922738880110792),(1343,837768498281513018),(1344,409860003831472142),(1345,8412701696994047139994),(1346,1666400588180938805),(1347,2515288694122941222529935329083398),(1348,9335137994166387826877),(1349,1139547061341741270),(1350,810742502202261534),(1351,121510666248348),(1352,10551929453568162258958),(1353,100066833784975),(1354,125359158288584),(1355,9187564043226314358990),(1356,9187564043225576104141),(1357,1058460275534569670),(1358,136905372598473),(1359,9187564041576107335884),(1360,1139543212648333516),(1361,16644751565),(1362,1139547061005811892),(1363,544759813907237043329574289551),(1364,13355924648406880313355),(1365,1044962121035997319),(1366,14631461010),(1367,1040449725315375251),(1368,6937156039043260865820726036471826),(1369,1711436585662898236),(1370,8744783628215493673102),(1371,188022595969046),(1372,5903674262249538740366),(1373,1135007169776623670),(1374,1022431478515605702),(1375,1139543211507310793),(1376,9187564032779745878220),(1377,1139544861982884049),(1378,9335174030110165172429),(1379,200119438647371),(1380,1085495068847743176),(1381,1558295504352665629),(1382,6715331001493094449206),(1383,1135039612953886892),(1384,136351656902713),(1385,579421832554398342737652990090),(1386,14020088505352482938909),(1387,8523413693231168536710),(1388,8412683685340961161351),(1389,1116992771535577142),(1390,123615100291544634567647238),(1391,1441220608355901472),(1392,14020966716625668972576),(1393,122407096840658888262115334),(1394,1441184319908610073),(1395,139104395829393),(1396,8597119575042276073612),(1397,247607957051754753504219119631),(1398,129206643695786),(1399,76171514199766513923932342),(1400,262466865186225991416331493382),(1401,120960977551507),(1402,1139544860908757149),(1403,767614100285683726121861111835),(1404,71032730812578762820239498),(1405,76472675500278829288685715),(1406,69823878784447326914224270),(1407,626467483757186866425871523994),(1408,981886983817895994),(1409,139104396075240),(1410,954879131560116373),(1411,1053968768856514614),(1412,2028466291749516073564784185065478),(1413,127008962691278),(1414,1058466873409249419),(1415,1139544861982433437),(1416,932325396946477086),(1417,136905372827879),(1418,1121528812259319953),(1419,655392),(1420,1712160),(1421,8671010166567827783815),(1422,1085492868750647441),(1423,9187564043225508806808),(1424,9335137994165783757000),(1425,990912328639144093),(1426,1139544861982810317),(1427,1630362445917470779),(1428,1135026963468754974),(1429,1058466322915647630),(1430,13208332681419566997559),(1431,9335169515515353694236),(1432,1058470171273437386),(1433,10604380193),(1434,927841589400092687),(1435,9335156008563756302517),(1436,139103523446972),(1437,1121528814205788361),(1438,120406858768467),(1439,3506207),(1440,1612347497450889254),(1441,8670996655768945770638),(1442,981899631557959818),(1443,1974501),(1444,70730204155700334916419614),(1445,24830951459),(1446,1062978719843827884),(1447,119857371365409),(1448,113813212414094),(1449,13355924648408021327914),(1450,16107421729),(1451,128653464518689),(1452,123615100178952994481725446),(1453,1012654900665982928595003260938),(1454,990912328102273181),(1455,128653061865505),(1456,8412710711340798935190),(1457,13651576987533643063346),(1458,8486430102296889712670),(1459,1135044010865787060),(1460,1121521114201645228),(1461,13355924640160543039530),(1462,12322888959833724805134),(1463,810742502202212376),(1464,1026919682631098536),(1465,1035941176207327271),(1466,8043618172539943247899),(1467,9187564043226314096808),(1468,1035947768244101210),(1469,963870386016215063),(1470,1053944579600334891),(1471,927827290380279867),(1472,7896044219949998620695),(1473,8486213926214093299735),(1474,1035926881885814886),(1475,76473450479740094089068732),(1476,1630433370859986986),(1477,1117019163639873575),(1478,132506722099345),(1479,571997215260455925765106925736),(1480,11437373169657520111647),(1481,1441184869798633497),(1482,11437373171306787553299),(1483,9187564045425673085073),(1484,7564011834922329391252),(1485,117570471193471488694116358),(1486,75264524660114467851583518),(1487,8486484144393913065499),(1488,8744693534779314937998),(1489,14942425704639981224002),(1490,1842040973782655010),(1491,15053106169082238533698),(1492,1414189110893436978),(1493,203423812059234),(1494,1914089222441812010),(1495,1058466873409659027),(1496,8523413693231168536719),(1497,1058466322915647623),(1498,1855551773738754108),(1499,247607957310049702933336121350),(1500,1139531116610969805),(1501,117570471175457090184601610),(1502,1085496717511073962),(1503,132506453704908),(1504,1747451634826797090),(1505,1139543212648358057),(1506,1747463182584586274),(1507,1121528813870096557),(1508,1139543212648267893),(1509,122407096840658888262115343),(1510,32989308706842),(1511,7504798598752546588773300688011298),(1512,1621361843598139471),(1513,61479310120980861655230881985303298082),(1514,1612416773058781222),(1515,13283268087715086483494),(1516,119857237147681),(1517,11584825526706189361181),(1518,1288072926284996630),(1519,262471398731836522570574807046),(1520,126456052187175),(1521,76473450448206100000374941),(1522,136351656837177),(1523,11807033199946923212832),(1524,138553096011869),(1525,138554572505149),(1526,16107429942),(1527,1139547609620979900),(1528,15052993575241854238749),(1529,409860003831472150),(1530,562999985160060959),(1531,25233924197),(1532,66498594847663513392062609),(1533,76472675437228434505547921),(1534,131951999811617),(1535,55617266144289887205113992),(1536,76472675473257231524511897),(1537,100954161428869262558674958),(1538,1044962121572728967),(1539,131956831862823),(1540,206716307046455),(1541,13208332681419566997542),(1542,136350046027809),(1543,564563830191873523129261367439),(1544,1117005969499996217),(1545,9150404814659709632569),(1546,131953476337832),(1547,113260167282721),(1548,13651032017342168522807),(1549,1080910095158149172),(1550,936836693155217423),(1551,100066161770529),(1552,623988277582909994478114914452),(1553,122407096840672632358789126),(1554,62266542610603327629811734),(1555,1612347497450889271),(1556,1612345298226266150),(1557,1292580927314640918),(1558,86871888756769),(1559,777502516148493539412584661112),(1560,131957100331051),(1561,708177872841491411418101317646),(1562,927843788423381007),(1563,16107372577),(1564,10604445729),(1565,75264155693711646371954833),(1566,1504246261309030431),(1567,1135020366264770638),(1568,138554572505181),(1569,8670987648569691291786),(1570,1585317101915709472),(1571,10551803340134145040398),(1572,8671005666816961405067),(1573,9298140900131283918875),(1574,136353200799896),(1575,1022435325195247754),(1576,8117553796212875042955),(1577,263428181326936631277573165434871483868691853077495814),(1578,1135035761441079339),(1579,139104395853997),(1580,72846414748459278966325455),(1581,1085481323139833991),(1582,8670987639219748421766),(1583,1139547061341610189),(1584,1058466322848464911),(1585,981871590654828571),(1586,102264782405665),(1587,753744),(1588,8412710681099866570888),(1589,8671005660219421368459),(1590,8412701699742826209419),(1591,8117283551094550700171),(1592,626466576730762747728709083290),(1593,17044175241230),(1594,55616380669045303061651592),(1595,5132014178744612506526785484234889),(1596,381),(1597,1085496717980844237),(1598,132506990731433),(1599,1139539912234213546),(1600,58827831918618),(1601,1058471271456170188),(1602,50583642497050),(1603,26297162157915291007500302),(1604,1558296054712688714),(1605,235851351777350),(1606,1558295504688332826),(1607,50031738830877),(1608,623984650916158647625929859208),(1609,9335137963375833579550),(1610,1117021358502240355),(1611,995415378242396298),(1612,131953878032435),(1613,8043708259925788049435),(1614,510079659085119510680716787846),(1615,9150287688078612226075),(1616,8117414156033902870561),(1617,353),(1618,321),(1619,4026990624),(1620,1116992773749678110),(1621,9335137998015013953709),(1622,193528878202912),(1624,1932092074401251350),(1625,199018785882147),(1626,57496048109911269118111202800784588822),(1627,136355549462585),(1628,14362001441),(1629,132506654998697),(1630,8892253969423082332296),(1631,66496823744058005826723980),(1632,23624130592),(1633,1932061834408574990),(1634,1396146123604934675),(1635,66524480462880),(1636,136905372786720),(1637,11806479223651947700256),(1638,1540287703248683087),(1639,131955220013071),(1640,131955221053455),(1641,66498484090639526938230929),(1642,1058470170803470504),(1643,12282101793),(1644,193530153861212),(1645,103371643899063401735405647),(1646,123323420671525001649209376),(1647,1116979579207491614),(1648,12322906976431257542670),(1649,58827899101210),(1650,1116981228945211420),(1651,463914196288331787),(1652,136905372786893),(1653,10470228001),(1654,1053968769124950074),(1655,9335169526511544598747),(1656,1085496716705767622),(1657,224308425990216),(1658,1932087675817869326),(1659,1819512527466618890),(1660,1630433370859987042),(1661,76473450479742294387392700),(1662,12416163961),(1663,4462655047742850250367179798225035),(1664,3357699267020460384281),(1665,12765556771658043711519),(1666,12765556774406822780959),(1667,1135009366786129952),(1668,1135026965347516448)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5cc51f8a7b1905 0xd1c48980930f6a 0x2aac26f850b05f2 0x3222cec9c5099e) (w 0xedc14a822903da 0x146422981cd15da 0x21442ce840f064a 0x24c0148173147e)) (q (w 0x1ed417c8977011a 0x81400384cf1226 0x25ec28589c5068e 0x1872064caab09be) (w 0x5ce4e28007189e 0x17ca0e6c2fd1871 0x1c8c28a840501d2 0xbf401587f90ebe))) (q (q (w 0x3240b982f90072 0x1e0456040c992f6 0x144400541738192 0x5c1a585a105e2) (w 0x226c2c28c57084a 0xbe42ad800917de 0x5cc18e802b039a 0xa601488f482e7)) (q (w 0x9740f688e10ac1 0xe2c3c082f90012 0xa540b980c91372 0x158c288899b0052) (w 0xac0e680170192 0x3404393417385fa 0x1fd212ec7fd0ec6 0x5a26fc75b17ea)))) (q (q (q (w 0x5e17e802b039a 0x116c1908aa10f19 0x1ec222dc55b157e 0x1456388874d13ce) (w 0x90c2e58b9b1365 0xa5459484db04d2 0x20ac4cd80af0b5a 0x13f428885391052)) (q (w 0x1b3c34b85630ac2 0x137c42285c1194e 0x116c28a825d05ae 0x5cc17e80170052) (w 0xbe401c802b039a 0x2ab200bc0c9002a 0x258c4dc8a510702 0x242ad8017023a))) (q (q (w 0xfa45a38a50802f 0x2c6400b4029802e 0x5e014802b039a 0x26e430e838102d5) (w 0x113c08e88d707c2 0x5e58b80170066 0x5c0e684530055 0x215c47283d8802f)) (q (w 0x3fc01b808d107a 0x43446b81ad05fa 0xae1558bfe8053 0xd406c833f08b1) (w 0x29bc00582010076 0xbf425b80ff0056 0x335c04680370052 0xa60868017035a))))) (q (q (q (q (w 0x1c411b83b90311 0xa601481cc8057 0xce2dc898b05e9 0xe14034806100c5) (w 0x23da01ac08912aa 0x21c0d5406187f6 0xbc56c406382b2 0x1c650380dd1526)) (q (w 0x18a064cb510649 0x22440644063838a 0x2d4c3c140c98686 0x2eda086c1d303ae) (w 0x21d4621417395ca 0x121c1f2864a839b 0x1a24622897f162e 0x2d4239420190be))) (q (q (w 0x217c33b81451352 0x121432c83cc84bb 0xaae241847f06da 0xdb43418cad08f5) (w 0x4cc0cc865f1062 0xdb44d042ab8556 0xe165448928867f 0x209a1ecca27170d)) (q (w 0x3bc65a445b88ca 0x12144a54407880e 0x14661ad85628a2b 0x26fa2adcba5198d) (w 0xf644a1459d86b2 0x168619e862087b3 0x26a465382bd0c81 0x6760a5819c8bcb)))) (q (q (q (w 0x191412584030ae9 0x269c35486ab0b86 0xd5c025801d0a7e 0x17fc3088b410482) (w 0x26ac35b85c10d2e 0x92e26687e10742 0x1c920aac155032d 0xc7444944038af2)) (q (w 0x188623483cc8be7 0x1c8a322c2dd1365 0x13f460487250a0a 0x1e64362871f09f2) (w 0xc142fd4659908a 0x1aae5e0892a8cbf 0x1e0624384890ee9 0x100222dc45b0981))) (q (q (w 0xc9c22d83e5097e 0x22c0d581330892 0x6b438d870b0232 0x2ec2e1440187f6) (w 0x339c14782911782 0x319438780df03f2 0x1c2c17d82fd069e 0xf041fd871b0e26)) (q (w 0x30e42ff862509ca 0x197420287170802 0x30e442f86890cee 0x18c43934401821e) (w 0x1c8466c894314be 0x11941f08305042e 0xf3c120836d06e6 0x20c0fd833307a2)))))) (q (q (q (q (q (w 0x1a2430886cf0802 0x217c2ff88450cba 0x10c467f440189ca 0x29a218c15918de) (w 0x21c032843112b6 0x6b408787070e3a 0x11ac4d9445b9872 0x217c32e83d1060a)) (q (w 0x55c0d58077049e 0x112419383490e1a 0x3194387845b06d6 0x30e438382fb05fa) (w 0x100438f83fb035a 0x47e08f80628803 0x116e10c814f0cbd 0x119624483e30981))) (q (q (w 0x100620084050e2d 0x1e0423683c30981 0x10ec01083290b86 0x1a0c3378677087a) (w 0xca6422885f08b6 0x1c844c184bf19c1 0x197438e872307b2 0x259c0d5807710be)) (q (w 0x1c2c38680ad0652 0x30e40d6871b0e26 0xbc32c871688b7 0x6ac06f836b0062) (w 0xbf4387845b0116 0x1902017cc39035a 0x27e4227824f11f6 0x19408f80df0312)))) (q (q (q (w 0x1c3c38e802f00c6 0xbe0d68c3905fa 0x1c842dd85410e45 0x19dc242847306e6) (w 0xbc099885f1302 0xd8c4b085b4805f 0x15043d787208063 0x1c8c57380310a72)) (q (w 0xc62e086a50e3a 0x6041b080410155 0x2dbc38e803113f2 0xbc0d682f305e2) (w 0x1c1c20082fb18ca 0x2602017c10f1872 0x14f2018c329029a 0x14e42998217033e))) (q (q (w 0x176c1b6836f0e42 0x17fc4c28983015e 0xbec632848b0e16 0x1c3c200802f0e4e) (w 0x29a017cc3905fa 0x5361f5804180da 0x215c192833b0f9d 0xdac55c870c8303)) (q (w 0x23c1a280a700ca 0x67c1f88722833f 0xdbe2658c18833f 0x2ba1f5c6dd0d72) (w 0x14bc39385390916 0xf6c11483971236 0x53423183f10cae 0x1c5c08f83eb0e46))))) (q (q (q (q (w 0x1c3c17d8c65033e 0xbf40178715011e 0x6b40878c390e0e 0x47e29c8560805f) (w 0xc1c0a6c24f10d5 0x18942ed819f860a 0x1c3c1f5c5ff0453 0xbec6328c3905fa)) (q (w 0x3ac3d244019872 0x13345a9445b8e46 0x15841b1843288d7 0x11b624286a086c7) (w 0x217a0cec0850339 0x1b3c4ed46319986 0x195e42289b31302 0x1eb232cc0850c61))) (q (q (w 0x1a863ef87d117ea 0x1c1e1f2814f1325 0x1c4e202857914c1 0x11ce0a4837508e5) (w 0xf32203c145080d 0x28fc62843318662 0x8fc2d94717871a 0x1eea11fc7ef049e)) (q (w 0x72446045b390c2 0x1c7614e8ca68e37 0x2cda3d7c1330fdd 0x7c42dd85b90a9a) (w 0x17042668bac83e3 0x20a63eb87d90f6b 0x1a941048b790a3d 0x243c2d6482b8b82)))) (q (q (q (w 0xb5c2d648618582 0x1eb410487b090d7 0x1ee442687b69123 0x1d7445c8b269127) (w 0x9b430148c18eb6 0x17fc2ed82491752 0x235e03b88de918f 0x25fa017c1c1005d)) (q (w 0x93c32048df9602 0x1e9447ac29d11c3 0x93c64048f78e46 0x243e4d687a89203) (w 0x1d2a489c48512fd 0x244c4b0c1b305f6 0x15343d249638e5e 0xf842b287a492cf))) (q (q (w 0x259c2da859b162e 0x6f44b1879f14a2 0x243c39784530e1e 0x1cbc229870f037a) (w 0x20f437b870e837b 0x2c5c1f087a518be 0x12343d4879b108a 0x1cbc3cf897f092e)) (q (w 0x1cbc4b081bd0f4e 0x1e9462f879a837b 0x269a487c793191e 0x1e8465387b50546) (w 0xb543b2854d1626 0x243c3d1839b0f26 0x1e943d48b7d037e 0x1cbc48784530e1e))))))) (q (q (q (q (q (q (w 0x243e0de8b7d0f52 0x25863d284851461 0x21dc3d2496392fe 0xbd4116859b15da) (w 0x151c35985bb0b6a 0x244c39781bf12c6 0x6f4397890f037e 0x6fc653490f8f52)) (q (w 0x294441e8ad112c7 0x1e4c39782d50f3e 0x6fc4d641bd837a 0x6f448789678e5e) (w 0x243e18d8c4c837b 0x26324b9c9731451 0x159c21d491d923a 0x13f45f8859306aa))) (q (q (w 0xdb428e85630ba2 0xf8418e84251262 0x217c33788450d8a 0x252c15285c10d4a) (w 0x14e43d18bbf090a 0x1e9c55189ff1516 0x1e7c3ca87650f3a 0x1e6c24281bd01fa)) (q (w 0x159e263872f091a 0x294c4328b071291 0x1e7c514832506da 0x219626787a314f6) (w 0x147414b8b1f160d 0x24c429c8ca706da 0x2fbc212897105a2 0x17043528865063a)))) (q (q (q (w 0x29ec6418a390f46 0xfe2432c1bd0f3e 0x1a544ec87a1160e 0x1e7448e86dd1192) (w 0x16443d281bd01fa 0x2b1455041bd8f2e 0x192434e81bc87f3 0x1e74432879707ca)) (q (w 0xfe424884950f2a 0x131c1f087a50ace 0x1214397848d0f36 0xe1c51441bd8f3e) (w 0x328c0de43f98642 0x28a20dec72f037e 0x12461908387093e 0x6f439781bf12fd))) (q (q (w 0x6f44b387a8837b 0x1e9c568897c837b 0x2adc44a86dc892b 0x2b444be87a88acf) (w 0x36c52887a715ea 0x304192858d0832 0x1e7c0c481870762 0x36e21281bd02ca)) (q (w 0x219607e8b7b1375 0x61424a83b114a1 0xbbc17387a9160a 0x2d74591842501b6) (w 0x244c0de81650f3e 0x59438781b710ca 0x157c3d240db837a 0xbbc3d48adb0b26))))) (q (q (q (q (w 0xec442281890d8a 0x2a0c3d383ab075e 0x20f422884530942 0x36c0de81650f3e) (w 0x4c467e87a88abf 0x1164068836915f6 0x37c59184250832 0x5944bf89bb090a)) (q (w 0x6e43d380fd037a 0x32fa1b4c55f01b6 0x128454184190762 0x28e422b845512be) (w 0x59406d855f06d2 0x323206dc1bd0f3e 0x170c0a481990096 0x2c5c4bf83550f02))) (q (q (w 0x17642b380ef01ea 0x6e41b4c85f0cee 0x3f442f866f0fca 0x1d2c3ca87650f3a) (w 0x4ac05143b18f36 0x25fc4b087a888b3 0x20f422981b9135e 0x1e6c3a5879f0762)) (q (w 0x1b452e80bc8763 0x157e1778321121e 0x11822c6c58d15e9 0x61c09989a901be) (w 0xbbc0698aad0b1a 0x1c3c0db80db08ba 0x6f42af879f064a 0xbbc2dc842f1266)))) (q (q (q (w 0x2942069c485037a 0x1e7c24280d30abe 0x1c3c4f380fd037a 0x6dc4bf80db0f36) (w 0xef405e40d38e1e 0x112c25385bb14ba 0x1ca05ec2ef14a2 0x16e4499827d03da)) (q (w 0x34c05e890f1226 0x6dc0de879f05de 0x1e6c38789e701fa 0x26bc3d4407381b6) (w 0xec438781b700e6 0x1ce3a580db0f36 0x1d2c05ec1b91225 0xe4457883c81a7))) (q (q (w 0x12641aa84630fca 0x17f42e8867d0c96 0x15ec2bc87a90f4a 0x16642c98ad1054a) (w 0x1e7c3ca87650f3a 0x1b143d381bd02ee 0xe8c1f0885f0cde 0x2114341884312fe)) (q (w 0x221206dc74b0372 0x2c1a0dbc57b0afa 0x1ea42728a6110ee 0x192c5d38a11083e) (w 0x1e742fc85d10d36 0x211436287950eca 0x6dc36b82a50f4a 0xe8c06d84fd06b2)))))) (q (q (q (q (q (w 0x6e4421897f07c2 0x1e743d388450d06 0x1cc3a587950eca 0x36e2b087a480e7) (w 0x1c3a13ecb1707c2 0x232c3d243b18382 0x1cbc217c79f13f2 0x32fc3b3455f837e)) (q (w 0x274043808b159a 0x2ce233ec0a10b1b 0x19408481ab02fa 0x5f63cf858d0cfa) (w 0x158c3d2458d8152 0x300463a845f0422 0x424566876717f6 0x5f42c680870116))) (q (q (w 0x2fec600845e82fb 0x5f401b803d159a 0x157e2af81ad183e 0x157c2c6c1bf0e5d) (w 0x25622afc6ef0762 0x307a21ac321086a 0x6b4084c1310212 0x1d9c0838c1e8cfb)) (q (w 0x1940d6817b01a2 0x1940d681090b1a 0x4260d680a10b1a 0x5ee043808b0ecd) (w 0x19402b80d30309 0x16340d6867d010e 0x5ec60f40d38212 0x163408480d301a2)))) (q (q (q (w 0x303c13a8c9081a7 0xbec0ab81ab06fa 0x1e7c60f812d0252 0x34c2c6855f035a) (w 0x307c0bd80a08213 0x2aea084c1ad0212 0x28e43d386d70abe 0x16343cf810900da)) (q (w 0xefa069c0d3052e 0x8cc19287670712 0x6243cd80d901a2 0x1e7c242848b030a) (w 0x16342af87a9035a 0x157c3f687a88213 0x1d9c02c802a8253 0x60c06c80d1064a))) (q (q (w 0x4a42c681ad0f3e 0x4a2015c7a70212 0x35c1be8185090a 0x16340d6802b08be) (w 0x2b3460f402b8f4e 0xdc01f858d0056 0x34c04d809f007a 0x16611980da8057)) (q (w 0x10d42298417019d 0x16422f82b504e2 0x3441be8185147e 0x307c0bd8acd0202) (w 0x16340d6879f0056 0x27c01e8037007e 0x6aa015c0d30136 0x6b460f8acd024e))))) (q (q (q (q (w 0xac06980370b1a 0xb02015c3b10dde 0xf84633405991fa 0x36e1fa856481a7) (w 0x143c06d85e91225 0x128c2a781ef1136 0x4242cd898a8213 0x258a084c54f0aba)) (q (w 0x532093c7310fce 0xb0431288fd053e 0xb442ff824f0bb6 0x49c08484b905da) (w 0xbcc17682d10502 0x42467781090972 0xbcc25c410983de 0x2a8c2238324824f))) (q (q (w 0x153c0f7895b085a 0x4a60f689331316 0x4b60f682ed1549 0x15841f9883d19d5) (w 0xbcc2a781ef0bd2 0x10ca094c1290972 0x19c05080a7007e 0x1cc2033c54f010e)) (q (w 0x1014018417b837e 0x6fc395873b0e66 0x2514519403197b2 0x13441278bcd1362) (w 0x4242ff85db02f6 0xbb41798bc705a2 0x20f407e42b58252 0x305c14084850062)))) (q (q (q (w 0x8ac11b806f0b76 0x6b403382fb02f6 0xf640ee8ceb096e 0x42415a81ef0bd2) (w 0x143c06d40318a9e 0x19c4fc8a6480cf 0x28e2033c54f03de 0x19c0878a65094e)) (q (w 0xc609481ef0062 0x2992037c1e916ed 0x160a06dc0311226 0x174435f869f0506) (w 0xd8a094c2990bfa 0x1da40948ca705a2 0xc42a785a30f66 0x8ae36e86b90d2a))) (q (q (w 0x7e461481f90795 0x75412386dd0d2a 0xbb42db85770ae2 0x1b7435c854f0456) (w 0x7bc6558aa08457 0xbb42a78362846f 0x16441158ced0507 0x329a115c4d1046e)) (q (w 0x12e409687e705a2 0x114c07e42b58a9e 0x8ac14187b685db 0x8ae0188281056a) (w 0x1cf4141c2d51799 0x91409442b5973e 0x74c10b87f11236 0x22a4160829f0282)))))))) (q (q (q (q (q (q (q (w 0xc42d182d50e5a 0x176c31f824f09a2 0x1b7435c86950bfe 0x42406d822b056a) (w 0xec6266873e848b 0x16dc2bb82370c59 0xec409442378a9e 0x8b4653891b053e)) (q (w 0x1cac39d823705a2 0x1a5435c82b5048a 0x1344115824f0dba 0x42406d80310b46) (w 0x15dc502806e8457 0x8de2a785b70972 0x15dc2da84851091 0x1b7435c84cb0ae2))) (q (q (w 0x331c47e424587c2 0x315c16082451236 0x8dc1688bc7045a 0x153c14082b9049e) (w 0x17fc2ed822b0062 0x16ea116c6dd0d72 0x2f1c2678cfb151e 0x153c0f7806f0a0a)) (q (w 0x15dc65685b480df 0x18f441c86890b2a 0x1ef43f383090c76 0x1fea0f7c55d09fa) (w 0x20ec18442378282 0x8b40f742458b2a 0x4b41688c5707c2 0xa04115806f0972)))) (q (q (q (w 0x36c01881090a9e 0x1be14f82448063 0x196206dc2370e85 0x1d2a084c1b10276) (w 0x4b63c9879b1502 0x217c33786770321 0x2d3c19284511972 0x128c25284851872)) (q (w 0x2d2209dc4b7094e 0x289c3aa8abf080a 0x121461c84511972 0x129425383250946) (w 0x3fe07f813b096e 0xaa09dc6250bfd 0x704200419185fa 0x7be0fb82908363))) (q (q (w 0x1e7c6368af30ecd 0x12841c083e91372 0x164a115c1bd0636 0x1e9c56d822d932a) (w 0x1b7441c879f14a2 0x16945d58b22846f 0xdb413f851d16fa 0x1ae4351823714ee)) (q (w 0x25fc36e89ab090a 0x6f401587a1160e 0x1e7c1158c830f46 0x91634e8a10846f) (w 0xad62c983590c92 0x2c5c1d1848f1072 0x1e9c56d897f0dba 0x1e543ce84e515de))))) (q (q (q (q (w 0x133c3d285a30056 0xe0458c82368703 0xac3d2822b1906 0xac58c422b8f3e) (w 0x1e6c1158796846f 0x24d21d8c02b135e 0x336c3cc83fb141e 0xec43d289910f42)) (q (w 0x8dc0de89af0f36 0x2254015897f090a 0x28e452880fd0dba 0xffc33d43b18f3e) (w 0x1e743d08cdb145a 0x2a842678a970f2a 0x5dc1e083e50f4a 0x3f451c83a3037a))) (q (q (w 0xfce3d4879f14a2 0xfd63d282371321 0x10ce3cf84630f19 0x10d61ff842314c1) (w 0x19ec196c3590659 0x2a842198b07086a 0x1e5c1fa87a10f4a 0x3f41d887a907e6)) (q (w 0x1e7c3ca879d14a2 0xe8c11b81bd02ee 0x22540158b1712fe 0x1db21d8c6dd0d2a) (w 0x25f42b8859304c2 0x10d4196867b15b6 0x1d943ce87a1160e 0xe8c0de81770f2a)))) (q (q (q (w 0x20e40158b1712fe 0x1e9c36e86b90d2a 0x123c56d82b4865b 0x1e9c1d187950f3a) (w 0x1e244e180fc856b 0xfce23184e50f2e 0x1ea21facac518bd 0x25fc24283f50702)) (q (w 0xac3d28b1707c2 0x2e8c56d824487eb 0x10ce3d387950f3a 0xc9421aca031239) (w 0xec4219867b083a 0xf0427284cf07ea 0x1e6c3cf87950f3a 0x20e424281bd02ee))) (q (q (w 0x1e944bf83a30dba 0x1c21fac02b162e 0x111e53a8a07041e 0x108c20f83391421) (w 0x1dd432383f28673 0x111c07e83390cf6 0x8dc41c88950746 0x133c4bf86dd162e)) (q (w 0x1e7427285a31542 0x5dc3cf802b0f2a 0x10ca11bc797037a 0x1ea44bf86dd1072) (w 0x1e9c01584e5046e 0x25fc27282b4846f 0x1b7441c802b162e 0x27f43cd43398762)))))) (q (q (q (q (q (w 0x3f422f89e305e2 0x49c37784471412 0x2a841a98355099e 0x1e9444a87a9046e) (w 0x1b7458b83b10672 0x6f43cf802b0f2e 0xfd41f28b16824f 0x1ea211bc1270056)) (q (w 0x20e41f28aa10866 0x1b7458b83b1046e 0xac272846312fe 0x221211bc1270f3e) (w 0x20f407e89e306aa 0x1d943ce8ad1054a 0x121c58b879f0f2a 0x1e9c36e88950912))) (q (q (w 0x1e6c015897f0762 0x1b5c1ac81b68673 0x1d943ce833911ba 0x1e9c2448b170f2a) (w 0x1e6c015897f0762 0x23741ac867a836f 0x1e7424a8ad111d2 0x20e40de81770f2a)) (q (w 0x25fc58b83a30dba 0x20f419cc7a70056 0xec40db84630f3e 0x1ce1d8807286a7) (w 0x49e0938c830659 0x117403981c90ddd 0x1ce1d881bd06a6 0x118c3cf83c1024d)))) (q (q (q (w 0x11fa093c3b1036e 0x1e9411b87a1138e 0x20f407e81270f2e 0xac4bf84850f3e) (w 0x6f40ad86dd112a 0xec419c81b700e6 0x9f2039c1b708c6 0x1cc01587a50a9a)) (q (w 0x133415a41278f52 0xd6418c8665142a 0x2c5c3d388390b26 0x1ae43ca839b0f3a) (w 0x2b6c4bf848f0dba 0x2a8c21c802b135e 0x285c3d241b780e6 0x285426581b70f46))) (q (q (w 0x164c1ac83190cca 0x1e6c24788390d72 0x26bc4bf86dd162e 0x1e9c5518adb0872) (w 0xe6c01587950f3a 0x2c1a0dbc12700e6 0x1cc2658a170702 0xac09389af0f36)) (q (w 0x29043d042378f4a 0x6dc2c887a30702 0x1a8c36e86b90d2a 0x2e8c34e82371356) (w 0x1e5c1f283190cca 0x2c5c4d7879b0456 0xac4bf848f0f3a 0x1e54039839b024e))))) (q (q (q (q (w 0xe1c2a183be836f 0x1e94377806d036e 0x2c5c3cd848507c2 0x6f401589af12fe) (w 0x1fba039c12700e6 0x9c412c4127829e 0x6f635c86dc836f 0x1e942d9862f1595)) (q (w 0x1902115c7bb0e82 0x1014256423788b6 0xab45b48b8e84fb 0xc22156cb0b0562) (w 0x16a430142b1853e 0x93c2028bcd190a 0xc6632d85c0856b 0xde2196c11d0c39))) (q (q (w 0xce63f985f310b2 0x15602a805f0309 0x13121a9ccb110bd 0x15425b438197d2) (w 0x93c4f64055835a 0x1a2c3b584cd0dba 0xbec103839b8d96 0x183a1d8c1df0ece)) (q (w 0xc9c1a943f38436 0x1114226885487eb 0x4ec147441f8fe6 0xc84250841a8847) (w 0x10ce5278c7a8837 0x20b2192c7f30649 0x1fcc41e44458fe6 0x11763f9895a888f)))) (q (q (q (w 0x2672244c7f31135 0x1fcc00844958fe6 0x3e3f9800e8023 0x2942005c7f30015) (w 0x1fcc2aa44a58fe6 0x15563f98aa0895b 0x2b0a2aec7f3147d 0x1fcc51c455f8fe6)) (q (w 0x16963f989208b1b 0x13222f9c7f313f1 0x1fcc43c44c98fe6 0x18b63f986ec8bfb) (w 0x24c2317c7f311b5 0x1fcc45d467d8fe6 0x1bb63f988b68d7f 0x24123b6c7f315fd))) (q (q (w 0x1fcc54a47898fe6 0x1f963f98b608f3f 0x2dc23f6c7f314f9 0x1fcc541482d8fe6) (w 0x20f63f98b209077 0x20021bcc7f306f1 0x1fcc63848018fe6 0x21663f98b1c90ab)) (q (w 0x31a2432c7f31875 0x1fcc5c348798fe6 0x1e363f9878c910b 0x49244dc7f313d1) (w 0x1fcc4ac41258fe6 0x215e3f98856915f 0x303a1f6c7f307d9 0x1fcc43a48b78fe6))))))) (q (q (q (q (q (q (w 0x22ee3f98a7090eb 0x22f2465c7f312d1 0x1fcc55a48bd8fe6 0x23a63f98a9e91b7) (w 0x2b22482c7f317c5 0x1fcc636490f8fe6 0x24c63f98afc9243 0x2d0a440c7f31101)) (q (w 0x1fcc4b649498fe6 0x1c63f9807092b3 0xe120e6c7f30399 0x1fcc64143858fe6) (w 0x25863f98cee92b7 0xf624b1c7f3177d 0x1fcc0c043d98fe6 0x1c5e3f987168303))) (q (q (w 0x172a3f9c7f318ed 0x4f44a285c305b2 0x7dc480824f027e 0xf0c07c843e827b) (w 0xf944c084711612 0x217c33b866f097e 0xb6619883ce827f 0x1f82198c44306a1)) (q (w 0x1eac188830d0436 0x265c17d874e8787 0xc2c42f83c30cba 0x129225fc7c1061a) (w 0x31f403849679532 0x25a421d87c292d3 0x19bc351887d0a72 0xc2c267885f1356)))) (q (q (q (w 0x12fc28d8281061e 0x15740af8186897f 0x25a616883d890fb 0x29e41bc496d8562) (w 0x24ba4bdc3430716 0x265a497c30f0622 0xc3468149818632 0x6f4497498b861e)) (q (w 0x26d40d98732925f 0x221c19e87c30aba 0x1dc213878906f2 0xe2c4a489530902) (w 0x12fc3e4830f0616 0xc341858980884f 0xd1c6308c869303 0x5bc3e1863501ee))) (q (q (w 0x109c099817112f6 0xc3c18589810f82 0x24bc3d584bf0f92 0xc2c07b8352884f) (w 0x122c03a4635861e 0x155422387cd1872 0xd0c678830f061a 0x12fc3e486350f86)) (q (w 0x1d621387c5031e 0x1d4186c9810f81 0x155454c89fe80eb 0xbec3d5430f8a82) (w 0x1d603a874f125e 0xc2c0fc858909e1 0x1f2c03a87c70622 0xc2e1d7832480eb))))) (q (q (q (q (w 0xc4603a82fd0f29 0x1f12213c2d517b5 0x262c3e487c1039a 0xbe43d583c31302) (w 0x1d3c26889ab0cea 0x12fe03a87950622 0x1d3c4c586751355 0xfc43e546358622)) (q (w 0x1bce03b8b2b0de6 0x127419e83790f95 0x1ccc09984811076 0x17643798c470332) (w 0xc443a781b9167e 0x18d43e2838b097e 0x125423f43798f56 0xde41864495870e))) (q (q (w 0x1e5417c83110e9e 0x1174443430d80ea 0x1e5417c83c28623 0x1d618687c900ea) (w 0x52603d81490331 0xc3603a80e116b5 0x26fa1bcc8590ac1 0xf0e2cc85970afa)) (q (w 0x27bc1c58b311765 0x18d62078964897f 0xc92379c4150b49 0x11d43f24733881e) (w 0xc94207867c8e9f 0xd161f883448f2b 0x10f23d5c7330fc9 0x8dc3d247c18172)))) (q (q (q (w 0xd0c36980fc846f 0x45432146d3864e 0x190e00480dd022b 0x1eea0ddc1bb0e59) (w 0x208c3d288211996 0x1f1665b8ca68f87 0x1d4041807d0b85 0x19640268bba8f8f)) (q (w 0xbec3af47c980ea 0x90415d87bb0f92 0x2cc13185cb0f8e 0x301c65b828f0516) (w 0x1f6c40387870f4a 0x17042eb86dd0baa 0xaec40447cb8f8a 0x1f9617d85b28f9b))) (q (q (w 0x56c3fc851508e1 0x71417d81ab0f86 0x170c02580470fca 0x23c3e6860f0032) (w 0x26ac33a8701102a 0x37c05988450c6e 0x172c6038cb7051e 0x1b742ea8a3704c6)) (q (w 0x20843d288070f8a 0x6623e1c0750f0e 0x2eec3be8241009a 0x172c0f087c30ebe) (w 0x28dc14780b304c6 0x1f142ea85d70bb2 0x301c36e85c110be 0x20843d28787100e)))))) (q (q (q (q (q (w 0x2af23e1c075196e 0xd0c212844710ae 0x3f44cf88530e46 0x17dc54880df01ce) (w 0x1f3642f85d90f4a 0xa2c5dd82630b95 0x1f3411e8079051e 0x1b743e285d50e02)) (q (w 0x32dc3d28787100e 0x17f23e1c0750f86 0x2ae23e6c0fd01be 0x174410047e5838a) (w 0x2f2c0cb420180ea 0x164a0cbc0750336 0x302c3bf44ff89fe 0x1e02497c1d103ae))) (q (q (w 0x17641f281491776 0x1d442f8b1712fe 0xc6618c8c3c92cb 0x2fac0cc85dd0b61) (w 0x1776411875f17fa 0x5e457083a90a79 0x17b45f587870bba 0x1d0441185f1113e)) (q (w 0x1d7c0cc88310c6e 0xea62d98ca682f3 0x17642eec23b188d 0x1eec3af885f0bf6) (w 0x17b65fe85b30e82 0x57c0b4816f0266 0x9245758c469303 0x26a44d985fb0bb2)))) (q (q (q (w 0x1d7c403878710be 0x2ff42d987410f76 0x1b6c2d2498b80ea 0x2656036837c9327) (w 0x17dc3b983c7162d 0x1fac39180e9078f 0xacc410499b8372 0x121425088af0da2)) (q (w 0x7244118c2105ae 0x1c04213874110d2 0x26043af89ab0c56 0x3406280bf0486) (w 0x95c3dd80cd0012 0x21043a0425785fa 0x2102250c1ad0392 0xfc43e874117fa))) (q (q (w 0x2fc12184a10262 0x1d7c004800d018a 0x208c3f981308943 0x2f7425081ad17fa) (w 0x2fc4c0875f01ee 0x1286004800d018a 0x71c098803f0c5d 0x31405f89810942)) (q (w 0x1f6c0668009001a 0x9bc42f85d90e02 0x95c3d281b704b2 0x169205fc7eb0f76) (w 0x2400680c5818a 0x9fa098c981019a 0x254c40d88151862 0x96607b85f684af))))) (q (q (q (q (w 0x2a42137c75f19a2 0x17645aa84c511ae 0x1286242875f0d12 0x1e943af80f70ce5) (w 0xc9c250462f8fd6 0x1e943f589370c5e 0x12841fd89188943 0x1fac3d2875f0cde)) (q (w 0xfbc38044a185f6 0x28f2317c33d12ee 0x1af429982dd0bb6 0x15d43a088c91046) (w 0x132c41d83250912 0x1eec0068c430c5e 0x260423a841307f6 0x14842d388228c5f))) (q (q (w 0x21c43a0804f0946 0x23bc2ba81f7027a 0x231c2eb86a50d6e 0x25142e089ab0c06) (w 0x18bc40d8c311202 0xfec23a88bf00ee 0x26044038787015a 0x4f603a87bb049e)) (q (w 0x254c2678009040d 0x11d64c0848307aa 0x13ec0fa88ef04e5 0x120c03b83d508ea) (w 0x17042eb84cf1036 0x16ba139c98112a6 0x208c171888b0ad2 0x1eec242849b093a)))) (q (q (q (w 0xf54498870087ab 0x26ac3f086cf0c56 0x11fc1398c31108a 0xbe440d848306da) (w 0x262a1eac98112a6 0x260412b447593a6 0x120c1b682f907aa 0x23fc41142579302)) (q (w 0xf721eac6bf0aba 0x9cc1ea833d01a6 0x1eec4c0847f090a 0x169c2df882281a7) (w 0x15dc1b685210a72 0xfec09e86030902 0x170416886a501a6 0x133c61889450c86))) (q (q (w 0x1eec12789811036 0x254c188862e81a7 0x26040698baf0716 0xd4a069c7bb049e) (w 0xfec07b85f713d6 0x215c17d875f16aa 0x1e9420a87eb0826 0x2e6a09ec70105f2)) (q (w 0x6e40cd819901ea 0x17643dd87870ebe 0x23ba139c07510be 0x1d42e085d70d4e) (w 0x8f413985ca87ab 0x2b417e875f07aa 0x10543f588070f0e 0x1eec1fd881b118e))))))))) (q (q (q (q (q (q (q (q (w 0x9ac2ba4273827a 0x9cc3d2824f01a6 0xfec40d89ab0d6e 0x5e2069c13d0f76) (w 0x20ec5fe826b93a6 0x1344242876d067a 0x2ebc4bb8077011e 0x146c1c589491886)) (q (w 0x4f4380885701a6 0x34e4c0800d0826 0x21a40f5413d84ae 0x25142d9898101a6) (w 0x30c409e87a5049e 0x260406989531036 0x157423f413d8f76 0x4f417c84a084af))) (q (q (w 0x2e4c3af427390be 0x18dc3d282d105f6 0xbe42238723108a 0x34c4c0813d12be) (w 0x314167449b84e6 0x13343f082170936 0xdb413980dd102a 0x133c09e82f90906)) (q (w 0x2406989531036 0x9ba062c981001a 0xbe43d280c516aa 0x2d52069c7eb05f6) (w 0x37c25e413d85f6 0x34c20a85a516aa 0x1f6c4c082fb0ebe 0x6d425e40d3818a)))) (q (q (q (w 0x1fac05f872301d2 0x34c06287db0262 0x133440d40bf8ebe 0x1d7c4cd87da8263) (w 0x1f6c0dc83c6836b 0x1d7c3f580f7018a 0x31d453782ae84df 0x26438081c9007e)) (q (w 0x9ce081800d0012 0xc94380806d0e35 0x344067841304e6 0x9bc3d2810308ea) (w 0x3144c080ad036a 0x264a062c0bf01a6 0x31420a8981001a 0x2084227825684df))) (q (q (w 0x6bc32087410542 0x17643af872301ce 0x6be3d2824f10be 0x6bc08280d108e9) (w 0x1eec4c080ad04de 0x31420a80bf01a6 0x208c2518186817f 0x295c16880d10386)) (q (w 0x211431b8ca70752 0x260405f80d30f76 0x173407c8290818b 0xc0416082190472) (w 0x17544d5862b03c2 0x6be03a82990dba 0x6ba12bc1c70e01 0x1faa137c8070f0e))))) (q (q (q (q (w 0x31465b826f08a6 0x2b4140824f033e 0x17544d5862b0f76 0x2fc5f680d30dba) (w 0x2fe17e80be818b 0x37c22d86f30fd5 0x260406280bf11ee 0x1e9205fc0d30f76)) (q (w 0x50411540c591c2 0xae40e180d38e82 0x34e15c80d28457 0x33c0db8b990b19) (w 0x34c22a841701a2 0xae40628cb70456 0x1fe43f584050202 0x6aa062c809017e))) (q (q (w 0x1c04069c1c7011e 0x25fa115c101038f 0x504454426f90ba 0x2fc3fc87410b66) (w 0x6ba0a0c7bb0f4a 0x1c1c09f41af850a 0xca41fe82d908ca 0x1d442f865d01f2)) (q (w 0xb444898186827f 0x3440d7813f0612 0x1dc4d5862b0282 0x95c17d81ab0f76) (w 0x1f6c42286370d06 0x201c3c380ad0456 0x1fac08080bf0ff2 0x2fe2062c0c50f4a)))) (q (q (q (w 0x111c45b897f090a 0x67c05f826f01a2 0x26ac36e862b0baa 0xbec0d587bb012e) (w 0x404006800904ae 0x4040e380c50f4a 0x16cc5e6409785fa 0x55c3dd82fd0f4a)) (q (w 0x2404b813302ce 0x3161fd89fa812f 0x24aa09fc99f01ba 0x2409f8c07053a) (w 0x189412780970e46 0x1e944d586b70bfe 0x116c47b413f85fa 0x4fc3f582fd012e))) (q (q (w 0x37c08888f6827f 0x802088c097027e 0x18dc61b813f95ca 0x1c8c4038787108a) (w 0x1f6c05f87f9012e 0x159a04bc8090222 0xdcc4fa411181ee 0x59e03a88e68283)) (q (w 0x120cfc0750b91 0x1d42e6400580ea 0x71e03a85ce835f 0x19ea100c0750975) (w 0x1d4324422b80ea 0x9be03a877484af 0x170a139c0750c95 0x1d42e342a180ea)))))) (q (q (q (q (q (w 0xb6603a8ae2855f 0x2b721d4c0750c3d 0x1d414643fd80ea 0x105e03a8b58851b) (w 0x2e8a232c0750b15 0x1d45d3447580ea 0x127603a877c8937 0x238a250c0751775)) (q (w 0x1d45cd44bb80ea 0x162e03a8bf08ad3 0x5422d3c0751845 0x1d4543415180ea) (w 0x170e03a8c528b67 0x22b22e3c0750c4d 0x1d466e45c980ea 0x5ce03a81728b9b))) (q (q (w 0xca22e7c0750ca1 0x1d4125432980ea 0x55603a81548497 0xda230fc0750f01) (w 0x301c211407580ea 0xae401c43698f4a 0x189e0c78b748847 0x1bc2317c18f1849)) (q (w 0xfec1a946438eb2 0x8c00f80390e2e 0x6bc5038a250dce 0x1ba40f081f50272) (w 0x11403b809111de 0x18443ac86fb0dd6 0x94c09988bf0bfe 0xb5c4a28ce30492)))) (q (q (q (w 0x133c3ac87050dfe 0x1322011c643071a 0xce61a18339084a 0x8e19c88c30045) (w 0x3421c881112ad 0x1d243d544c9871a 0x2ccc0cd80df0902 0x24442f85d90dd2)) (q (w 0x25743ac807700ae 0xe3401184c90072 0x1c5c2f48b168c87 0xf6c1f08789081e) (w 0x132401c895d0eb2 0xbe4321838d0046 0x1bc443d86e68047 0x30b41f085390e0a))) (q (q (w 0x255c0b189550d9a 0xbf426883391186 0x343ac802310ea 0x4cc2f68023871a) (w 0x224380433982da 0x4e42fd40238046 0xce401189028113 0xce61b083d68047)) (q (w 0x255c1c689210676 0x8c0b1838d001a 0x215419c402385f2 0x255c24083230912) (w 0xce6011838d001a 0xcee244833b0ee1 0x25543c488570e01 0xe3419d847b081e))))) (q (q (q (q (w 0x25cc19c80570046 0x20bc24444c9871a 0xe3419c80570992 0x30ac26940238046) (w 0x332c40e433981ee 0x132640f87a30f72 0xe341eb83611179 0x120418883311206)) (q (w 0xe34241838d000e 0xcc61c6800d12ae 0x1d8a321c4d110e9 0x1bf2324c7290e6e) (w 0xc9c37f8be1109a 0x8c1c6875907be 0x192e321833100ae 0x16ea328c0f70f49))) (q (q (w 0x1ea429c82d10676 0x234c3c98b27058a 0x4cc58387a316fa 0x17fc2ed805702c6) (w 0xcc40b889ab0d46 0x1eea19dc6430046 0xa0c39f46739202 0x3f419d86730f72)) (q (w 0x58c09989a90ca2 0xcc40b886430c96 0x24043a642838046 0xa0a19dc74b0eba) (w 0x190c325833b17fa 0x5c40b181330046 0x1cc2141c33102da 0x4cc639823f0366)))) (q (q (q (w 0xac07b816302e2 0xe3414186c901fa 0x6ce011833100ae 0x1d8c26581a50cf9) (w 0x1d7432286b910ea 0x1d34480824f0dba 0x4cc01581b30e52 0x20bc0b6817102c6)) (q (w 0x8c1988057071a 0x19f443d8762834b 0x14e40de857507f6 0x1d7443a85330996) (w 0x1740998901049e 0x6941ed83e1105e 0x15c1c680230e96 0x5b43a681630e52))) (q (q (w 0x17ea0d9c33102e2 0xce45be8793124a 0x19f424483fb127e 0xc9c4178133001a) (w 0x3f40d981a507be 0x15c1c682830d92 0x6f619881710046 0x1e4c3d482dd0bf5)) (q (w 0x26a211fcb7d0e5e 0x4cc0de823f01ee 0x6cc0d2817102c6 0xe3414186c901fa) (w 0x8e011833100ae 0xf6c0118aed12b5 0xe34198805d00ae 0x8c5d78c5c8047))))))) (q (q (q (q (q (q (w 0x176579802303be 0x12c41f2826d137d 0x6e458b86d711ba 0x6ce0dc8762834b) (w 0x2d020dec243019d 0xe8c05c423f8b12 0x15ac2cb426d86aa 0x10141a94283853e)) (q (w 0xcc608e88a485bb 0x2aa219dc9d30bd9 0x924146437786ee 0xb4c146438d8166) (w 0xe3464089450162 0xb4c4d387b4871b 0x160436b44b185ae 0xa84146826f054a))) (q (q (w 0x15ae4a28ce3016e 0x1606160804d0585 0x16264d982851351 0x172a2f6c21f0b91) (w 0xe2c02e46438542 0x4043f246459766 0x19460dc874c8c97 0x1ed2336c48b0cd9)) (q (w 0x33d442f46738496 0x32643d2467b865e 0x1af622987088d4f 0x1292364c4e70ae1) (w 0x163c0d146cd99d2 0x17cc0f841a38a0a 0x14443ea41f185e2 0xf341cf88488a23)))) (q (q (q (w 0xf3642f865d07c6 0xa8c2c7c2630611 0x300c3fc46e784aa 0x188631088488e0f) (w 0x24e22efc2af0bbd 0x39c25e4717840a 0x4ee09d892a8e37 0xa843acc4db0b95)) (q (w 0x74c12782190ae2 0x17ec10c84ba8edb 0x1dc62ff85db0586 0x195a327c2af0c9d) (w 0x7e409d47758296 0x107e20f85fc8277 0x32da3bec3891075 0x27fc382897d0ac2))) (q (q (w 0xb441d83af088a 0x11342f487030836 0x69c18f844713e6 0x24045845305fa) (w 0x17cc5188700834f 0x1c0c14f897d0e0a 0xbf40158453088e 0x28220dc5e9063e)) (q (w 0x111c0d680a9076e 0x2860d3841b006e 0x6b40d5815b19d5 0x106e045810e834f) (w 0xd240d480a1034e 0x106a0d3c0090232 0x24045af441b8142 0xbf401580a118ca))))) (q (q (q (q (w 0x106c0d5813305f6 0x43a222c1ad0232 0x1041c947818142 0x1e04675815b168a) (w 0xbec4528445127a 0x6b4268841b0356 0x69c0508119000e 0x28618f855c8083)) (q (w 0x6b4223806d0155 0x30e45998037096e 0x21645aa40ab8082 0x2ac61c8b33089a) (w 0x57c23e40418082 0x12a434040ab882a 0x2ae25b80410156 0x12dc05580a11871))) (q (q (w 0x57c27081b28157 0x111a0d3c4b7082a 0x69c340831f8712 0x69e0558c390082) (w 0x308218fc31f1871 0x414050818704e2 0xc7c34080d1082a 0x12dc61c8041035a)) (q (w 0x2ac0d386e30b46 0x1bca050c041096e 0xec2055c11302d2 0xc9c3478447142e) (w 0x69e17e81df07a2 0x20ec49e8a250735 0x217c32e81a706da 0x17d403b83fb03b2)))) (q (q (q (w 0xdac06981ab0b4a 0x70401580130802 0x2ac02081df05fa 0x20ea0d3c0a1035a) (w 0x42c0d5805b08a2 0x37c47a4271835a 0xac200810f00c6 0x69c1388c6505fa)) (q (w 0x21c35841a78142 0x33ac2f4810b0356 0x6b40558041034e 0x56c35841a78142) (w 0x28405581a702da 0xfac01540a18082 0x69e0bd80ab85fa 0x1134138c02f0a2d))) (q (q (w 0xbc485431f8142 0x6dc0c3402f8216 0x86c41b86ca8737 0x4cc441865f0302) (w 0x6b403181ab0fca 0x6021d8c08f0082 0xec40178857006a 0x42c0d8402f8142)) (q (w 0x6060508270806b 0x822138c157197d 0x1b2c1df821b0a72 0x1dac2fa88970732) (w 0x9c43bc81df03b6 0xbc0508041035a 0x1b2a1ccc06d00c6 0x14c412782d7128a)))))) (q (q (q (q (q (w 0x77c0ed876b0f22 0x1ec44c187b88763 0xfec50f83eb0f5a 0x3441be81b7020a) (w 0x129c1dc83b102ae 0x6041cc8485192e 0x18c17e802b0082 0x28418f802f006a)) (q (w 0x3192017c1a700da 0x2ac0d6876b04e2 0x104036802f0766 0xbe0d3803500c6) (w 0xbe01784470361 0x258a01ac1591419 0x43c22687010e92 0x6b40ab8c9c8157))) (q (q (w 0x42c02080130082 0xa7c4be4105821e 0x217c32e8706836f 0x151c2a681a9064e) (w 0x1bd4006823305ee 0x6140c4827900ee 0x43c08581ab00a2 0x4140ac80a10156)) (q (w 0xbde0d381ad005e 0x21143418be90981 0x16c17b83bf07c2 0x6b40ac81ab00a2) (w 0x2ac082810f0216 0xc7e01780a1034e 0xc7c52284531265 0x16c17b83bf07ee)))) (q (q (q (w 0x1440c2818904f2 0x2ac087810b0356 0x6b4017810502b2 0xbc0878447034e) (w 0xedc2b0870080a3 0x111c0098271077a 0x42c0558051006a 0x6b40d3802f021e)) (q (w 0xb5c368402f8082 0x1466318bcc806b 0x16e5e6830311c1 0x2ae17982f1001d) (w 0x6cc16b85790955 0x114c1da8c0d13fe 0x194461c845d088e 0x41601780a1169e))) (q (q (w 0xbc60680410195 0x85c26588968313 0x1dc193860f09e2 0x1b7434a88371536) (w 0x307447741a783f2 0xac0fc81a716ae 0x6b42ff86110312 0xc9403689cd0ca2)) (q (w 0x4145998451089a 0xbc61c802f096e 0x69e2bc886a8313 0x9e65ab821b08d5) (w 0x164c27e856516a9 0x69c29c8579020a 0x1b140d98c0d0d9e 0xbde0178651108a))))) (q (q (q (q (w 0x194218fc5d104e5 0x27c43308b4f04f2 0x113422884470be6 0x27344d586a305ee) (w 0x62401780a1096e 0x114c61c41818302 0x30320c0c02f0302 0x19440d98453006a)) (q (w 0x626242802f0be6 0x1040d68099014d 0x6240368185155e 0xbc0d68451064a) (w 0x604226800d020a 0x12dc0178b3301a2 0x5d422c4099805e 0x12dc0d68ca1031a))) (q (q (w 0x121401a41819666 0x4140c085f30366 0x3034050865108a2 0x264340806508a6) (w 0xbc59984b70082 0x17cc46a81b2806b 0x227c5fc84b7090a 0x60659984b71356)) (q (w 0xc94050810502ea 0x114c606844d08a2 0xd4168802f0132 0x14e463c81a68143) (w 0x19402a83be82eb 0x60202acb33096e 0x6cc0ba805502fe 0x28c01e812b0156)))) (q (q (q (w 0x19401a82d10142 0x19443408325181a 0x114422984b71666 0x1040d68099089a) (w 0xbc61c8105005e 0x35c1738182805f 0x15612d82ce806b 0x1a040b0822305f2)) (q (w 0x7b403582eb0006 0x30e40178041035a 0x4f2001cb33096e 0xf40d68447197a) (w 0x2ccc61c8003001e 0x58401a84b7005e 0x6b40178c39096e 0x4401e8878801f))) (q (q (w 0x5740688035030a 0x1040d6800f0d02 0x2ccc25b8c39005e 0x1b422340038006) (w 0x30e425b8b330006 0xdaa001c02f05f6 0x4fa007c0df11ea 0x304a017c8450c6e)) (q (w 0x86c104403588a6 0x246c36582d3134e 0xd46538a570f22 0xc347802f0e1a) (w 0x73c33c81db03be 0x79c42286370bea 0xe7401ec1e503c6 0xc099815b0ef2)))))))) (q (q (q (q (q (q (w 0xd601a870c8083 0x158c1b3830b1075 0x1694207885906f2 0xf3401e868f0ef2) (w 0x3c02081ab00ee 0x1d9c0e280030bea 0xd2007c2fd0ed6 0x18944958767053a)) (q (w 0x78c0f281f90bfe 0x3c06e868b03ce 0xbf43b3876b03be 0x114c391400f85f6) (w 0x13bc19381a8806b 0xf636e869503f2 0xf426b83010ee1 0x56c09d8133002a))) (q (q (w 0x22c0e281190356 0x122c32b403d801e 0x10bc0be404185ae 0x1ea4017870f006e) (w 0x1e5c3b2879d0082 0xbf4001803d0f36 0x6ac0ad8133114a 0x3c04581c50232)) (q (w 0xf61a481a8806f 0x71408c81ab02b6 0x2404409406b8116 0x7140d5813300d6) (w 0x24f204cc1190116 0x1fbc268821715f2 0x56c01b8099007a 0x22940e281ab0266)))) (q (q (q (w 0xbec00781190116 0x26403587a08133 0xde007803705fa 0xe4a01ec1190079) (w 0x9c449893d11ca 0x7e40d484d1064e 0xdc3c9803d0f6e 0x46445281ab02b6)) (q (w 0xbf40e2800f0116 0xee40c2400f85f6 0x158c1b3832500da 0x25c01bc85906f2) (w 0xd3c01ec4110182 0x23c0ab81c50012 0xf2035c1130fca 0xf60078157038a))) (q (q (w 0x35423088591321 0x10b41cd409981a2 0x71404c80cf006e 0x44c0ab82fb05fa) (w 0x3c035803d012e 0x71422e8430801f 0x19404381c5014e 0x3e00780630216)) (q (w 0x51c3d182fd0eb9 0x8642c082c5049e 0xf63768448806f 0x1ae02f8479072d) (w 0x1c468834715a5 0x1894181892a8133 0x204c0fc85ff179a 0x16c07883288143))))) (q (q (q (q (w 0x101405080990fb2 0x41c099815b0fee 0x1e8c40187830116 0x1cfc17d87b905fa) (w 0x32e45af86ff037e 0x16e5ab81ad0006 0x18c06f85670fed 0xc65c805b0d96)) (q (w 0x1bfc0df873f16ae 0x11fc1fd843c8143 0x19bc0ac806301be 0x16c36580a110be) (w 0x32e437f81bf0e7e 0x28a053c00316ae 0x29c2ae803f06c2 0x1b2c03280870142))) (q (q (w 0x1bfc0df873f00b6 0x16e5ab81ad16be 0x61c1dd842d12c5 0x1960ab80d106fa) (w 0x158c13a82110021 0x8c404d809d18ea 0x155c04f85608023 0x194008827110f2)) (q (w 0x16c080864b1036 0x2d7c37f81bf0e7e 0x2fca008c1ad16ae 0xd54263405b92ca) (w 0x2372032c49b087e 0xac2043cb170316 0x1a74280409b85a2 0x74426409d84ae)))) (q (q (q (w 0xc4c1bd409f8036 0x13402787e08143 0x29e16b871c8147 0x7e4596856d0521) (w 0x30655b87fa8157 0x329a067c51512fd 0xa9c4bf86d70b52 0x2254141843c81ab)) (q (w 0x322a080c8390baa 0xa8203acb3f00ea 0xe8c3e04105843e 0x19bc1aa801d008e) (w 0x1dcc4d485f712fe 0x1ddc3f88b1710be 0x1dbc13641138ace 0xf1c4bf8b170fa6))) (q (q (w 0x26a42fb8047003a 0x1dcc42f866f087a 0x1ec433687be803b 0x270c323861e808f) (w 0x2c5c33789e306aa 0x1d4a08cc85f12fe 0x13c33d411b8236 0x3334372807b0332)) (q (w 0x225432d8a0b07ca 0x25fc58b80f510b6 0x1e642ff86dd0b82 0x6bc304407b865e) (w 0x93c20287b08257 0x225408080c0827b 0x332c4b687fc8183 0x20cc06087fb0c76)))))) (q (q (q (q (w 0x24aa060c42301ee 0x4fe27e8599108e 0x1a3a0abc0f71139 0x201c03d4159817e) (w 0x1b7434a892f102a 0x21fc3c7807482c3 0x1ecc3b4807a82eb 0x5f601c874d0f5a)) (q (w 0x1b7434a892f00f5 0x1e1c03a87f882ff 0x74c0e882408303 0x6263f181188307) (w 0x62e3b182d70ef5 0x202a0d3cadf0b95 0xf1423841a997ee 0xa9c0dd41cf9092))) (q (q (w 0xbcc5e1880c8377 0x13720edc3d905e2 0x1e4a0f1ca650d66 0x200a0f3c7b312ca) (w 0x82635484d50282 0x97c0b38021122d 0x1ee453f889106e6 0x250c65d85390a9e)) (q (w 0x8463d983c10ac2 0xf8410889af1865 0x228443381450c42 0x17641e0818f0cb2) (w 0x846042885f0cba 0x1c4c5308bc90365 0x2d5c0e3869303e6 0x89c23980f5090a)))) (q (w 0x1014203819d08de 0xc65c8651181a 0x26ac33a84e50422 0x217c33785d9031e) (w 0x17fc30880850306 0x33b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10256632915856673923083),(1,1761313),(2,1805962143481282566),(5,98967590600839),(7,118208171581585),(8,15704342561),(9,80274013634694),(11,136903090692231),(14,927789354141868054),(17,14698537099),(18,62871522074282909435568268),(20,113811735502881),(21,12214255649),(22,119861197004935),(23,30226503153603952943300633),(24,139104395567159),(25,9335151500564874297500),(26,136905305546776),(27,11585609178880546398219),(28,14362820694),(29,6752269527285920596103),(30,968387732626915470),(32,68725584125978),(33,50780788066544879878111366),(35,76170370253855138710290454),(40,8043492070644423024695),(42,56826413423925238221193362),(44,777501306705948881646967545906),(45,247615513834323594056525152287),(46,8670960626971927199878),(48,1666447868993413170),(49,716158662482206859),(50,8276094731445308154164325199904790),(51,9335174030107010637969),(53,1053958324973297819),(55,4464634540573118095392),(56,8523413693780991590568),(57,1490998),(58,3689758690139038810143),(61,31133529595748043731501087),(67,132499271778336),(68,270248416054075421),(75,16107430035),(76,70730683825116388485349511),(77,1441255792728006688),(78,3874275677622216785992),(79,58830784421895),(80,12175256455500754657290),(81,58830448975883),(83,562982392705581081),(85,886458763679773548575596142614),(87,68726725247035),(92,2028471242300489109506482273075206),(94,1810463),(95,16107921555),(96,5030634339836985465009780616855583),(97,120960977133715),(98,203424886579250),(99,1121528813870399654),(100,69823399137573463825432678),(101,126456119214201),(103,139096341544992),(105,7637668203529170501777),(106,68727597170713),(109,9150566931048664883227),(110,8523413693780991590534),(126,14362787926),(127,1139543211708235809),(128,1896081969415381014),(130,117571983826490480880926726),(131,5903674260600472608903),(132,50033080918045),(134,1630431714076123171),(135,10201727009),(136,50033617985567),(137,981832549670314006),(138,8523382168583600005267),(139,1058470171944542378),(140,3763586201033103753248),(141,8486484176286730403870),(143,16174940269),(145,68727597793372),(146,121509995208846),(147,409860005375066123),(148,61484056214735867737655289730950422562),(149,1328580582980009990),(150,65893320177534707198853134),(152,131957099651171),(157,56628808712247),(158,8043618133502381711411),(159,8596727706342914449446),(160,901329760961706433389148102732),(164,10551947481160811274251),(166,11585951427163391983671),(168,143611321533501596293037899782),(170,3189129079498501617188107814150684140422447110),(171,11437373171306787553311),(172,131956093304966),(176,8855473031128937660447),(179,3948053620326769246214),(181,131955624083656),(185,6490618679009301973763125131026438),(186,106394769735510513343004703),(188,5111761479097403665727648868548622),(189,102265050841121),(190,64685132245697428204240928),(191,69517035107528158507958303),(192,8855418995080771665951),(193,20267163662),(196,916141523424016281458671468576),(197,76171477040524195503800350),(200,10670751777),(201,1085481322938507406),(203,122414291183437625738649622),(204,1288047087694594062),(205,1288047087694561294),(206,614091105789558046791010213919),(207,1787947744971800582),(208,8043496572600890507354),(209,1135044011470151864),(210,4464571476434170953759),(211,117277610981842684645490720),(212,25234964581),(215,1823976541990764550),(216,1245217),(217,138549069316129),(218,1080981572138811544),(219,8389599287),(221,1441218405171699737),(222,7748326147773932134451),(227,1841990940500246534),(230,1058470171944542394),(231,104575478007445985117290511),(236,91819019944070),(237,76473708761182573553754232),(238,132506990534801),(239,124804368777350),(240,222108060123170),(241,76473450484243144698560669),(242,95117554827398),(243,3772978823959487820298184087035927),(245,1135039051452530730),(247,1396146124410241031),(248,1139543210299138205),(249,194620672491619),(255,1324114369164140550),(256,1012721393541430119660534218762),(257,8892371075658583056529),(259,1040455772025569414),(260,960750886905764945643340161100),(261,126455112851590),(265,128103306305670),(266,132506654941329),(272,1342130966965346314),(274,1085496717980688557),(276,238048227287073),(277,307039356319764441765379637276),(278,1693485965002088564),(279,130304208887976),(283,8855256894081488846898),(287,58830852251686),(290,14906662631545447956552),(293,2515288694123937499838899978289186),(294,1000367381845491118797169770530),(298,11289668611578937106450),(300,391843406298734606),(302,409868250168680467),(309,5111761487559958415194029906198542),(311,1747451636638908488),(313,1837523629186318408),(315,139102986379445),(317,136904768463029),(318,1540281106178695193),(319,58830784905258),(326,3800479667736824397834),(333,15089981642828732096546),(336,1751918947952836614),(340,9150125523854927757336),(341,66196436616743308373516302),(342,75264155630656302309892268),(343,1769933346462318598),(344,1441218405239021600),(346,4612095893826194300954),(347,1121530463137374361),(355,15054155518791203438630),(357,1139539913039519931),(364,14942272545964605792262),(366,50033618108438),(369,138550948626493),(370,37480390031619712922959900),(374,136901412724822),(390,15089589791725851959306),(391,76473450479741744094830799),(392,1040453024387555530),(396,43985767284767),(399,3689727158896883564578),(401,1139531116678127770),(402,14228750536),(406,981902930159788167),(408,968387731620216967),(411,12027664488512367419398),(412,26297162157928485549760538),(413,131953878876316),(415,1558357079889764378),(418,1085485721588998279),(421,66499000698567076326113426),(424,126458200121478),(425,47834259308566),(429,8560329705974331482318),(430,1441184320109928477),(431,1049465171377447046),(433,139104396083388),(434,128657693171867),(436,1080990366620385302),(439,13651612981694099316791),(443,13355924648407215857675),(444,132506990575761),(447,12175328519691929477130),(448,12987642854854053462048),(450,9335151512113035043005),(454,32342566154362915538526218),(455,8671005660219421343883),(462,50032946708506),(466,1396149423549374502),(468,262474119331511576285208133664),(481,13872496535064419958818),(483,391856600438267926),(485,886401339703400408729478545442),(486,43435876941838),(487,1504246261309030414),(488,1504245711217672206),(489,1974493),(490,264949393729511753329133477906),(492,139104396075196),(501,3959873569),(502,9335137998014544224463),(505,481941788937347086),(506,109407246106646),(508,1058466873409716429),(510,15089702383366206349318),(512,10200817688),(513,1116976278861160472),(517,16175136849),(518,12470404365078758055954),(523,15089589791726120427526),(527,1040449725315358862),(531,1414162721943052317),(537,132506923581645),(538,4888640140242243132118420277526729),(539,1139547611097555175),(541,188022327492678),(543,188022327394326),(544,1540278906820018198),(547,14430077081),(557,1080963976328306711),(558,1810641),(559,819754099772031030),(562,490950639137423432),(566,1032518460753602047669952765978),(568,1558296054712582170),(570,1824026575273435208),(571,711652309847171095),(580,139103053766856),(584,1139539913039593677),(586,4766911016672049768654339180806282),(589,1837537374155546696),(590,1823976542863245327),(592,14351814606019314769930),(594,16711868620),(597,68727262109756),(598,76473745650166570851860680),(599,193519348686880),(600,32342566046277625335595042),(601,6107160605),(602,70730241085243671794827402),(603,10604478497),(604,1139547061341356205),(605,3689614557359917580294),(606,43432857034774),(607,76171182131347190535807111),(609,23623073824),(610,193520221159456),(611,23622975520),(612,792357796619918102712984354848),(615,1917155),(616,1884387),(617,10551929453568162258970),(622,124806650757288),(623,69521278119894782356971552),(625,9335174032310597722319),(639,1693419988130259017),(640,197919140266056),(641,197920146923592),(646,1139514620849135674),(648,75264524651106169085329486),(649,1085494518957547689),(651,119856968712225),(652,8892375605650315198670),(660,8744815151213861757070),(666,1062978719843696715),(670,490950638600355874),(671,200119438647372),(674,1062978720111353899),(677,8670987640872774353051),(680,10551947481162623221791),(682,139104396075212),(684,1135039063399170220),(685,123617277286604794686095392),(686,121510733349021),(687,139104597410001),(691,6107619350),(692,14351832620417824284678),(693,1349340742479983736605079160512005069875527686),(704,1414163272303001611),(705,112443752373287389384572978),(708,18136064266755552825303066),(709,1837523629790265373),(710,16711778457),(711,1441182670641324064),(718,472934041403162658),(720,1085494517682487497),(723,14942272559708702466054),(729,307042076919304344603996602374),(734,1139544860908814445),(736,424),(737,32156760415885819247750630545068359802523874344966),(738,8486466158039661658246),(739,2028389531003455741867140741021714),(740,2028387053913787259697558139781126),(741,213311967100962),(742,15054128499942016802848),(743,143617366974359995321851920390),(744,224856839192610),(745,563016480049299488),(746,3449143),(747,3481903),(748,3514655),(749,3547451),(750,10551803346181526118429),(751,212942008510136900825406062598),(753,3318039),(754,2176968032515577339926),(755,3186971),(757,3318043),(758,17780452830677163919398518066245656582),(759,707150362641645626),(761,139103053611165),(763,17594266599438),(764,216060746170402),(765,32989308600346),(766,1040449725315334286),(767,432),(768,3187043),(769,7785300018),(770,30831297992210755663183878),(773,3186987),(775,56628540162062),(776,3547439),(777,3186995),(780,3350835),(781,3383607),(782,981902930159517831),(786,3547447),(787,981886983817388059),(788,1085481323139809415),(789,3416379),(790,98968060395688),(791,7600896313663080882198),(792,17594266632206),(793,37480390031619712855851036),(794,120410953392282),(799,3547457),(800,30790016974870),(801,3689583020615439302662),(802,1058466873409667279),(804,9297870667658014490654),(805,5866771764703640297614),(806,3219805),(807,1472695771055865862),(808,102265185058849),(810,3318091),(812,43432857034778),(814,3514703),(815,32438411862042),(816,113260301500449),(817,3285329),(819,3318099),(821,108207753123015370616922210),(823,3514711),(825,307041472308928677687792549922),(826,3416411),(827,3514715),(829,463918595677175822),(830,1139531116342493384),(832,711649014735487009),(836,3514721),(837,1035908187906162790),(839,131951194357894),(842,3449191),(843,3481959),(848,76170370343981558425452575),(849,3416427),(850,3481963),(851,131953879072819),(853,117277241934337131889868834),(854,539769060099315557196938428422),(858,3383667),(859,3416435),(860,3449203),(861,3039585),(862,1121514515318685720),(863,1139531116342476954),(865,1116972981198831736),(867,544999332760715296),(868,13651113089833116254247),(869,1053922586415644778),(870,136905372786903),(872,68727597662268),(873,8523328116590299766815),(875,8121122872),(876,9335169526511544582330),(877,1080982120351064202),(878,420),(879,15237947467412210933847),(880,56630956449871),(882,247614305056154502556540813318),(883,792374110107909430037184716818),(891,1855615551587426329),(899,100954161428939081547038734),(907,1040455773166428295),(909,355814609279770649),(910,32989040082969),(918,1441184320109936669),(921,986406530055766216),(923,68724845707293),(930,708177871660773688811612012558),(932,16175046861),(935,8154447287109207810198),(940,213313107951650),(947,819735405792378934),(949,837749804301860922),(950,916105249930725489107552845830),(952,3689619063158836772870),(953,5839044630),(954,4612100399624912068639),(957,9150404802557564420126),(958,8080597252170094690443),(962,1950089428668399638),(964,132505379938511),(966,75264266383184937218597068),(970,9335038907826619105480),(972,56630687948822),(975,14832722120),(983,85216111026218),(986,59380809392170),(993,9150666038282174070815),(994,1117024661197520928),(995,1751943688038268943),(996,963141228878298764383592112151),(997,9150666050928169631776),(998,8523328107241766830103),(999,936862535235395729),(1002,927840490828922958),(1008,58830449360938),(1009,203424282624101),(1011,1116994974383554617),(1012,1080983769818849307),(1014,8707921672962383143112),(1015,32439284351002),(1024,1139543210769096904),(1026,1053941280395296874),(1030,1116991675178483832),(1043,1504246261309063238),(1044,8634112167667311427626),(1045,8486484118005969707050),(1046,98967590625448),(1048,3383583),(1050,770202407363797126),(1051,1058459725644046478),(1052,3449209),(1053,986399382491603098),(1054,1139543211104665800),(1055,1085494518957400233),(1057,23622975519),(1058,413),(1060,6174670880),(1061,8670956116773820285063),(1062,58830784872486),(1063,4611951761595419590678),(1064,1058466873409683663),(1065,9150666051479267893455),(1066,76472638732920062094139546),(1067,116562259992721),(1068,132505379938449),(1069,3547423),(1071,428),(1072,37783211994004011390222378),(1073,114363101986887),(1074,9187518998432672465041),(1075,10551947470165694996494),(1076,1139531116342124698),(1078,8043712770668483002454),(1079,1396182408629731366),(1080,445884951620042758),(1081,139104596893867),(1083,1139543212648366288),(1087,193522435842080),(1088,9187564045424532250829),(1089,6862904954082770862138),(1090,9335137998013873062076),(1091,1040449725382910154),(1092,1139531116141191322),(1094,563016477834674208),(1095,1139539913509404845),(1099,129207784546474),(1100,16175136800),(1101,8670956116774760177821),(1103,3416445),(1104,86446239810705903323439126),(1105,1058466322848489614),(1107,113260302041103),(1108,1414163272303042586),(1109,1135044010932404326),(1112,1035947767908458579),(1113,1135026966689980494),(1114,1035930179346415677),(1116,1053929181136314398),(1117,98967590600871),(1120,109416420787265219343114270),(1122,8486340030308973068315),(1123,58829375496245),(1125,9335174025161289031864),(1126,9334975841487306236045),(1127,129206173802669),(1128,1040445877024596103),(1130,1711436585998450748),(1131,113812741693455),(1132,1630427866859126826),(1133,1067469673812541582),(1134,8121024568),(1135,981886983817609248),(1140,1121528812595175628),(1141,837748151007264798),(1142,1135043456143368222),(1143,1360145915297710094),(1144,1117021357562339383),(1145,1630414672786972770),(1148,1396148323836420118),(1149,136349642858551),(1150,1117021362931564587),(1152,58827831959578),(1154,9335137985368885264541),(1155,1414162722278686746),(1156,127008760782983),(1158,1612345298024710199),(1159,132506722214088),(1160,129207784136843),(1161,1810464),(1162,819742001720664094),(1165,1139543212648317098),(1166,8634067138824977891532),(1167,1085487370991165530),(1169,13651730146204387655762),(1171,8043618185727237677083),(1172,1139544862318485724),(1173,1396148323836420134),(1174,1121516168411824152),(1175,1612415116274950179),(1177,16645005492),(1178,963870386419859479),(1181,1116992773615460380),(1182,1058470170803519626),(1184,7600896314770914394139),(1185,139104396075216),(1186,58827899101234),(1187,1085497268072161425),(1188,1058466322848104590),(1189,1139531660124422176),(1190,1139531115805270173),(1191,138553096110173),(1192,1135043459364593742),(1193,1058466323049865370),(1194,114363102093451),(1195,986405979695562898),(1196,1121528813870358728),(1197,129207314800844),(1198,1085485721589465289),(1199,120410617782426),(1200,1139547061341741275),(1202,247615513834305568113009352727),(1203,1121528813870309583),(1204,139104396075069),(1205,1396182411850997810),(1206,96723400707168341942788128),(1207,139104060407869),(1208,16980476117),(1209,120960977649866),(1210,1139539913039519898),(1212,1396182408629755942),(1213,8892389116448727556303),(1214,8389599288),(1215,753696),(1218,68725584314442),(1219,203426093613138),(1220,1135043460169924701),(1222,8634067138824709456076),(1223,1441220603993653277),(1224,136905372786896),(1226,61964384938171274156474513),(1227,1504245711217672223),(1228,856725236208822013031818412063),(1231,1040449725517127830),(1232,1558314196654440474),(1233,1058470171944599757),(1234,1139539913509298381),(1235,558506282278354978),(1236,17594266632214),(1237,416),(1238,8388870173),(1239,8389353504),(1240,9335137998015013822650),(1241,32989308665882),(1243,753689),(1244,114363102478471),(1245,986372986628210710),(1246,8486466158589753508040),(1247,472934040799182882),(1248,1121523315976364201),(1250,1040455772629557383),(1252,11585037213481465954335),(1253,12618036867212570648598),(1254,126454441230369),(1255,9335137983717805637662),(1256,891425031574011810672575840326),(1257,1080966175754780699),(1258,11437373169657520209951),(1259,8707921672962785788108),(1260,1121528814205984976),(1262,1139544860908806301),(1263,9298240006267967611082),(1264,9298240006267967471818),(1265,188022595969094),(1266,9335137998015014060238),(1275,127558852821031),(1279,139104865845468),(1280,11807033183452638183479),(1281,1085494518957662409),(1283,1040455773166624934),(1284,1085494517682217105),(1288,13873572905823675138120),(1289,1378133375638200343),(1290,111838108835818465202454612),(1291,1085496717980950733),(1293,198468560125986),(1294,563013731203121184),(1295,8707921659766699933834),(1296,1058466873409265803),(1297,1121528814138876077),(1299,139104396075209),(1301,132505110683753),(1303,120960977158219),(1306,70730278001254219290099916),(1309,9187527987488173162550),(1313,1044962122311057576),(1314,1139544862318362829),(1315,139102986346675),(1316,9335174030106943537182),(1317,1085496718383489169),(1318,1540278906014392339),(1319,1085496717980852429),(1321,1121523315976560841),(1322,1044962122311319758),(1323,1441220604195176480),(1324,828762947891413043),(1325,1139547610493149365),(1326,1139547609687875765),(1328,7785431122),(1329,1612416766616059942),(1330,1139543211641249949),(1331,9298240006262598221958),(1333,130306826453197),(1334,1085496717980573866),(1337,68723436568618),(1338,1044962122311327951),(1339,1035945575999725770),(1343,837768498281513018),(1344,409860003831472142),(1346,1666400588180938805),(1350,810742502202261534),(1352,10551929453568162258958),(1355,9187564043226314358990),(1357,1058460275534569670),(1358,136905372598473),(1362,1139547061005811892),(1363,544759813907237043329574289551),(1368,6937156039043260865820726036471826),(1369,1711436585662898236),(1371,188022595969046),(1375,1139543211507310793),(1378,9335174030110165172429),(1379,200119438647371),(1382,6715331001493094449206),(1383,1135039612953886892),(1386,14020088505352482938909),(1387,8523413693231168536710),(1389,1116992771535577142),(1391,1441220608355901472),(1392,14020966716625668972576),(1394,1441184319908610073),(1396,8597119575042276073612),(1399,76171514199766513923932342),(1400,262466865186225991416331493382),(1401,120960977551507),(1402,1139544860908757149),(1403,767614100285683726121861111835),(1409,139104396075240),(1411,1053968768856514614),(1414,1058466873409249419),(1415,1139544861982433437),(1416,932325396946477086),(1417,136905372827879),(1418,1121528812259319953),(1419,655392),(1420,1712160),(1421,8671010166567827783815),(1423,9187564043225508806808),(1425,990912328639144093),(1426,1139544861982810317),(1427,1630362445917470779),(1428,1135026963468754974),(1429,1058466322915647630),(1430,13208332681419566997559),(1431,9335169515515353694236),(1433,10604380193),(1434,927841589400092687),(1437,1121528814205788361),(1438,120406858768467),(1439,3506207),(1445,24830951459),(1446,1062978719843827884),(1447,119857371365409),(1448,113813212414094),(1450,16107421729),(1451,128653464518689),(1457,13651576987533643063346),(1458,8486430102296889712670),(1459,1135044010865787060),(1461,13355924640160543039530),(1462,12322888959833724805134),(1465,1035941176207327271),(1467,9187564043226314096808),(1470,1053944579600334891),(1471,927827290380279867),(1472,7896044219949998620695),(1473,8486213926214093299735),(1474,1035926881885814886),(1476,1630433370859986986),(1477,1117019163639873575),(1478,132506722099345),(1480,11437373169657520111647),(1482,11437373171306787553299),(1483,9187564045425673085073),(1486,75264524660114467851583518),(1488,8744693534779314937998),(1492,1414189110893436978),(1496,8523413693231168536719),(1498,1855551773738754108),(1500,1139531116610969805),(1502,1085496717511073962),(1504,1747451634826797090),(1505,1139543212648358057),(1506,1747463182584586274),(1507,1121528813870096557),(1510,32989308706842),(1511,7504798598752546588773300688011298),(1512,1621361843598139471),(1513,61479310120980861655230881985303298082),(1514,1612416773058781222),(1515,13283268087715086483494),(1516,119857237147681),(1518,1288072926284996630),(1519,262471398731836522570574807046),(1522,136351656837177),(1523,11807033199946923212832),(1527,1139547609620979900),(1529,409860003831472150),(1530,562999985160060959),(1538,1044962121572728967),(1539,131956831862823),(1540,206716307046455),(1544,1117005969499996217),(1546,131953476337832),(1549,1080910095158149172),(1555,1612347497450889271),(1559,777502516148493539412584661112),(1560,131957100331051),(1561,708177872841491411418101317646),(1562,927843788423381007),(1564,10604445729),(1567,1135020366264770638),(1568,138554572505181),(1570,1585317101915709472),(1572,8671005666816961405067),(1573,9298140900131283918875),(1578,1135035761441079339),(1580,72846414748459278966325455),(1581,1085481323139833991),(1583,1139547061341610189),(1586,102264782405665),(1589,8671005660219421368459),(1594,55616380669045303061651592),(1599,1139539912234213546),(1600,58827831918618),(1602,50583642497050),(1604,1558296054712688714),(1606,1558295504688332826),(1609,9335137963375833579550),(1610,1117021358502240355),(1613,8043708259925788049435),(1615,9150287688078612226075),(1618,321),(1619,4026990624),(1620,1116992773749678110),(1625,199018785882147),(1627,136355549462585),(1628,14362001441),(1632,23624130592),(1634,1396146123604934675),(1636,136905372786720),(1637,11806479223651947700256),(1638,1540287703248683087),(1639,131955220013071),(1640,131955221053455),(1641,66498484090639526938230929),(1642,1058470170803470504),(1647,1116979579207491614),(1649,58827899101210),(1650,1116981228945211420),(1651,463914196288331787),(1652,136905372786893),(1654,1053968769124950074),(1657,224308425990216),(1659,1819512527466618890),(1660,1630433370859987042),(1666,12765556774406822780959),(1667,1135009366786129952),(1668,1135026965347516448)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ec169806f03fd 0x9cc2e586070a02 0x71c15082af0d3e 0x844cb406f803e) (w 0x93432a81af06fe 0x23bc108c241057e 0x22840a3814300de 0x1fec25783cd0cb2)) (q (w 0x6743f88b4f0f62 0x1a2430880850306 0x17fc35b85d90cba 0x13940c789ab10be) (w 0x974150419d8782 0x1e743d1826f06e6 0x88e42f85d90292 0x88c02d84a10411))) (q (q (w 0x31140e78487095e 0x26a40a4810d0d12 0x217c2ec81990102 0x4360a586588103) (w 0x1e9c41282d71151 0x17cc4998928839f 0x251c259873503e2 0x63c3d68a81114e)) (q (w 0x282428642098a82 0x12cc39883d90de2 0x32345a58bde8447 0xe42028c8501de) (w 0x1dc03c807f0bfa 0x2a0433b86b701be 0x52c42f89ab17e6 0x674104851b0446)))) (q (q (q (w 0x88e24e81e08413 0x176c4e482530492 0x1eb43ec85ff1502 0x89e0ce87d30ede) (w 0xe2118c3f118b1 0x1da4378823100ea 0x1d610482270f66 0x1dc2fe81890071)) (q (w 0x2fcc54086b701be 0x1d40c4c4e51356 0x1d61048227033a 0x8263ee896d0f2d) (w 0xc3c513879f0621 0x1fbc07985ec844f 0x1f643cb8bf31502 0x1f4c3b787ad1936))) (q (q (w 0x6743504257831e 0x6740c48d0684b7 0x1f7a03ac07504b6 0x1eb43ee87971996) (w 0x1f9c4be87be8313 0x1e2454d425b8f7a 0x9b6393844d088e 0x8c611382310df1)) (q (w 0x23ba137c91f1285 0x13ec1ee81f500ee 0x1934213849884e3 0x7fc14a86070486) (w 0xa5c15283d503ea 0xffc04382758502 0x3d413883270876 0x44c1d180df01de))))) (q (q (q (q (w 0x19bc1f8897f162e 0x217c30885db0df2 0x9bc26787f70bfe 0x1ddc27282310072) (w 0x1f443fd87b10fe2 0x44e2d1819d00ea 0x16b436a88390459 0x15e416b85610a72)) (q (w 0x1ff448f87b10ff6 0x1d40ce87d10226 0x1f4411380c08227 0x44c3cd87b1033a) (w 0x7d409f40c180ea 0xf0a09fca0714ea 0x3024263822d86b2 0x1b143fd829f0eee))) (q (q (w 0x2754311861b0d12 0x304267813f0072 0xa7c0ce87d109ca 0x44c3cd824f0ff6) (w 0x1ff2060c0750f62 0xa7c3d880c1111a 0x1d43fd81130f36 0x3060c7866080eb)) (q (w 0x44e2a081e30db1 0x1f6a03ac1b900e9 0x6763dd87f9021a 0x12842e541e380ea) (w 0x17f408c80388463 0x1eea137c0df00ee 0x9bc5f9427980ea 0x9be1e084e51502)))) (q (q (q (w 0x9e40f18075100e 0x78c03a87f883c7 0x1bc10840758372 0x217c32e81470286) (w 0x17fc30881830bee 0x78e25783cd0cb2 0x229c37a87030df6 0x26ac34186b70de2)) (q (w 0x118c272818f108a 0x1312108c0750a36 0x173213cc3e30926 0x782141c2a30ba2) (w 0x1a242e642a38546 0x6bc1518a570c7a 0x1afa151c0e5061a 0x289c19283850852))) (q (q (w 0x1b42153cc5f07b2 0x1efc39882e3092e 0x14f423a812285d7 0xa9c3df8adf03c2) (w 0x12bc0998c35079a 0x1da43d687bd0cb2 0x18fc28d818f0f66 0xa9e42286830bfe)) (q (w 0x15fc1248b6315c1 0x209452b82a30552 0x50c3a181db097a 0x19640998139028e) (w 0xa04405878b0fba 0x211436785ff0c7e 0x17ea17bc9ab0d6e 0x4cc0cc830b8476)))))) (q (q (q (q (q (w 0x16ec21482d108fe 0x251c24483251252 0x17fc42d8c5f0a82 0x1f7c40781e2861b) (w 0x14f20f1c8450d06 0x2b7c36885ad0926 0x78c16b8579061f 0x17fc308863f0306)) (q (w 0x69a0f1c8450d9e 0x1f4c3b787df0ad2 0x78c0d3c08500fe 0xc2a0f1c5ff0c7e) (w 0x19640cc87df05ae 0xa9c17b830d03c6 0x17fc4d5885b0d6e 0x1d423184e50422))) (q (q (w 0x63c17f42118a36 0x1832108c211054f 0x1adc0f142f7835e 0x20ea0f1c6591356) (w 0x1eea185cb0d092a 0x15f4530430d8422 0x6bc34981f303c2 0xfec347801507fa)) (q (w 0x274c43484a3161a 0x139409981470286 0x201c3c3818f0a36 0x84403a8659017e) (w 0x1f6c1088821061a 0x78c41043298422 0x1d428d846309ca 0x1f6c194830d0422)))) (q (q (q (w 0x15a45e242118422 0x18440d48183034a 0x21142ff80f50d8a 0x69604283c70cb2) (w 0xc362a083ed0ac1 0x1912194c0f70201 0x1d410889131632 0xd2632c87de8423)) (q (w 0x6cc1a7c2d711a9 0x8421aac48501fe 0x157432242118372 0xd861c583f10b42) (w 0xd9e19e83ef07ad 0x1b443ef80850e89 0x17fc2ec85db185e 0x9ca1b5c18f10be))) (q (q (w 0x85420b8325083a 0xdb41e689970042 0x12bc240862f010a 0x197434481330de2) (w 0xbac59f865918be 0x1da43d687bd0e62 0x85605e80750f66 0x21c4150875914c1)) (q (w 0x2d2c10281d9008a 0x37c07780f5052a 0x97c13b8a470d72 0xe401986dd0c5e) (w 0x1d420784130852 0x280c192403387f6 0x317c4c68033146a 0xce10884cf00ea))))) (q (q (q (q (w 0xf340c1873b00dd 0x4e40a3814311de 0x78c32c8085095e 0x211434184e5187e) (w 0x30bc31785ff0c22 0xb8c2ff836b0bb6 0x118c0c782150066 0xce05e821100ea)) (q (w 0x22ec005840f15ad 0x263421a81f1064a 0x2e2678c5f14ca 0x13944bf84750489) (w 0x211436285790f66 0x2cfc34484af0f7a 0x20fc00587ad0f7e 0x1df43994215899e))) (q (q (w 0x177a0b1c16308fe 0xa0c52b4245803e 0x9de31b868304e7 0x12f447782a30489) (w 0x19640a38143010a 0x1e2c3ee881d104a 0x17fc30882811016 0x4ac0ff42458872)) (q (w 0x51c0a18183003e 0x196404284bd11de 0x184414084e503c6 0x7c2fb412b8bfe) (w 0x69c2b483d503c7 0x29cc2fd85cb04a6 0x1f7c10d82d715be 0x4ac3e9876f0fb2)))) (q (q (q (w 0x914095c8450c6e 0x20fc019800b08c6 0x84403a80bd099e 0x65410085cc848b) (w 0x209432c83c7028e 0x1a0c405878b0fba 0x4ac42f85d9108a 0x2c23182450072)) (q (w 0xcc10a84cf107e 0x2e03a8211017a 0x1e9c3a1824f084d 0x1ccc4c640338f7a) (w 0x4ae2678a0318be 0x209412782d71289 0x18dc26487bd0f4e 0x8560058211108a))) (q (q (w 0x136c26a83171429 0x50c002806f0cca 0x60c1e6801f028e 0x21425e88ef0cb2) (w 0x1ae44228683095e 0x10e42ff86110dba 0x624264821504b6 0x1d423184e50256)) (q (w 0x2c4228637017a 0x317c48e412b8422 0x8540d2825a848b 0x4ac01c82450312) (w 0x139400588450c6e 0x2e05e821100ea 0x201c40d806f11dd 0x60c1e681470286))))))) (q (q (q (q (q (q (w 0x21432c84bd095e 0x1a0c2ff861109ca 0x20843dd87db108a 0x1192005c00b0422) (w 0x6e4005406f891e 0x14e44b78ce28017 0xdb435f85210266 0x12241928af30826)) (q (w 0x1c0c1f88271067a 0x20743de8bb911fa 0x1b0c08a85ff0c22 0x2f601184cf138a) (w 0x25141248ab10551 0x2f441282d714ae 0x26ac31b866f0d46 0x45401c884510be))) (q (q (w 0xa044e286c3015a 0x1ef403a8023099e 0x1c205ec211103a 0x1722095ca750a12) (w 0x134c54881470036 0x1754095803902ae 0x1e9c42f86dd0bb2 0x202c3c587bd017a)) (q (w 0x17da00dc211099e 0x12740b380bd81ea 0xa944d381e10a42 0x168c579894b06da) (w 0xd6404e412b815a 0x1efc2bc848f0b26 0x12141d180390256 0x1dac4bf8b17022a)))) (q (q (q (w 0x13943d987690f72 0x271442286c50046 0x4540ec409d899e 0x4564e28023140e) (w 0xdc24e80bd0541 0x2b418081e10b96 0x17fc2ed87830d96 0xde15284cf138a)) (q (w 0x11ec13a836d1965 0x37c07a83fb07fe 0xc9c52687730876 0x168c4a5803704e2) (w 0x8c267846309ca 0x19bc2ff85db0c22 0x12144d586a310be 0x16b41ac8464806f))) (q (q (w 0xb5c2bc848f0b26 0x211436786c5103e 0x18141ea40bd8746 0xd64115412b854a) (w 0xe8c52b872d0b32 0x754539878e834b 0x3d41ff81a50256 0xc9c52687730876)) (q (w 0xdc05e82710436 0x130c0d483e10746 0x18fc23184e5162e 0x1b1434185ff0c22) (w 0xa0442f866f108a 0x6c4d586a3013a 0x133c00581150072 0x167201bc0750422))))) (q (q (q (q (w 0x2c5c36b88dd0afa 0x27627287690fce 0x2f6039829f027d 0x2f401c832900e5) (w 0xdc04e86dd099e 0x6e00582110036 0x1d401189c502b1 0x844267800b0036)) (q (w 0x27609989ba806f 0x17643d380f709a6 0xca43d240bd90be 0xe401b80bd0dba) (w 0x133c03a801b10a6 0x6f2005c00b0422 0x1b419289450826 0x61c0c2833d05a2))) (q (q (w 0x1b3c308835504e2 0x133c08188450bfe 0x3445ab8651035a 0x2344340815f1872) (w 0x12dc0118b3307e2 0x2e0dc800a8037 0x4cc1b68b6b1901 0xfec10d86bf0cfa)) (q (w 0xb542c4835c806f 0x1d642286370272 0x26a205ec9bf11b9 0x15a42e5409d813a) (w 0x4ae0cc8183022b 0x18dc0cd81a71351 0x4fe42f85d9108a 0x6163d889990f59)))) (q (q (q (w 0x69632c8b7f19c5 0x97400a82a10d51 0xdcc0a480cb0282 0x1ee43c98ced188a) (w 0x1ec43b487ad0f7a 0x217c2ec88450d06 0x1fdc2a887d8834f 0x20a20dec85f0bb2)) (q (w 0x86c2b085391056 0x27940de8b1707c2 0x1a8c0d3800b09a2 0x2c26889e51356) (w 0xb5404441a78b46 0x6f626886d88113 0x244c24041d98016 0x1c1ca86590266))) (q (q (w 0x1eb43de87930196 0x12c40fd856a842b 0x1cec10d88ef095e 0xf340c1873f0e86) (w 0x2144628139028e 0x1a0c005818f0cb2 0x8ae2ff8611108a 0x63c3ec89410349)) (q (w 0x76410a81a58456 0x8ae00581a718be 0x202c40e88c70b95 0x1c01080cb0542) (w 0x12041b68395132e 0x196409981470286 0x2d2c42f865d097a 0x1ed2122c6dd0d72)))))) (q (q (q (q (q (w 0x1f5c10d84cd1246 0x1b7435c82450fb2 0x8ac251898d07f6 0x69c62f81d9042a) (w 0xafc2e3422b8016 0x16d416885390f6a 0x94c12485770b72 0x26341fd85750ade)) (q (w 0x1e8c58381a50946 0x8ac3d0879d0eca 0x76436e86b9042a 0x69600581a718be) (w 0x1ef40d3cca512d9 0x13444b089e483b3 0x1cec02d42158016 0x1d45bf81d30e72))) (q (q (w 0x189c0c288a90fde 0x17fc2ed885f0cee 0xac4319864080b7 0x1eb43de87e703ce) (w 0xa043d887b30ed2 0x16c0bb88450c6e 0x19dc0a5808080b7 0x95c3e8408190be)) (q (w 0x1fdc04283f2830b 0x61414080810fea 0x26ac351828100b6 0x1f9c067405b8016) (w 0x61614087bd0103 0x7f41bb80ed0c85 0x21bc26685e505a6 0x1cac39d893b0562)))) (q (q (q (w 0xa04019873d0e7e 0x1b742ea88450c6e 0x1d412785ff0bb6 0x23c426688168067) (w 0x16e41688ca70562 0xfec2ba85730aee 0x1ae44228637131a 0xcc39a41e78dba)) (q (w 0x93c03a81e70946 0x1a8c02d8c5f030a 0x2c0d282151356 0x293c2aa40338b46) (w 0xcc00584d100b7 0x26f467c856080eb 0x1bc41f8834518b6 0x6163dc87bd0196))) (q (q (w 0x2020d2c95d0f29 0x33b44d586a3030a 0x1d4019800b0f7a 0x147412e85b28103) (w 0x2fcc54080190fc2 0x79e58c83da830b 0x1dc351818506da 0x13340c2c9ab073a)) (q (w 0x205c40e814b1502 0x79a0fec00b0ff6 0x1c3148801072e 0x23443386f883cf) (w 0x217c2ec81e700ee 0x168c00581fd0196 0x79e04080750066 0x1e8c58381850259))))) (q (q (q (q (w 0x63c0f3879b124e 0x1d401985a30016 0x93c4e4412d8102 0x21a0c2c5ff0bb6) (w 0x168c0fe81e7853e 0x20409680750066 0x207447e87e0825b 0x4e4597848083fb)) (q (w 0x2844e842158266 0xf7c34c8653064e 0x1dc02582a1033e 0x26a40cc80f501de) (w 0xdb40d28039042a 0x1e2c40584630782 0x1b7434a885f0bb2 0x205c40e84cd03fa))) (q (q (w 0x2012050cc5f0016 0x7c40e480d90076 0x10ec39083fb0696 0x158419386f70a9e) (w 0xf7441e80390912 0xfc41a2808d18b6 0x1e8c06580090dfe 0x217c3378845031e)) (q (w 0x5437b85de8077 0x66c03984390196 0x1e2442a83dd00ee 0x4cc0a381430646) (w 0x32cc42f85d9108a 0x36619880ca811b 0x109c0dd82530bbd 0x1cbc25189fe833f)))) (q (q (q (w 0x147410f8539033e 0x1dc06c8b070fc2 0x2344d481990032 0x176442286370872) (w 0x32cc2ff85db10be 0x172c0828520811b 0xa9407a80ef134e 0xe8c0d480cf013a)) (q (w 0x23401c8b170986 0x1b1434185a31966 0x1d9a01dc03b108a 0x12144dc8af30196) (w 0xdb458b84c307c2 0x211434180230076 0x23614f80ce8077 0x2c4d586a30076))) (q (q (w 0x1d4040812d0142 0xee3dd80338066 0x60203ac0330339 0x32c19680390fc6) (w 0x172a040c6dd0d72 0x2860a585690fe2 0x7c050823d0331 0x21bc2f282d303a2)) (q (w 0x1e94127829f0562 0x211431b88210102 0x1b742ea885f0bb2 0xe7c578401f8016) (w 0x646428d0501de 0xcc00f80748103 0x58401c401f8076 0x28657285de80eb)))))))) (q (q (q (q (q (q (q (w 0x196409581470286 0x32c00a84bd19a2 0x211431b818f0502 0x17fc308885f0bb2) (w 0x10e440387870fb6 0x2c3ed80750f96 0xec019882101df 0x41626881cc8077)) (q (w 0x7c26881cd0075 0x94c146403b8016 0x5860bf8038825b 0x11ec1fd88c7134d) (w 0x1f8428f836d0742 0xcec61884cd0946 0x168c3c388151036 0x63c3dd89ab0d46))) (q (q (w 0x7c019803b0016 0xce4d787b0803f 0x1fec412814b0081 0x5fe29e85ac8077) (w 0x15e413c82d715be 0x18dc08687770ffa 0x43642286cf0d06 0x434459834f0fbd)) (q (w 0x21143678d090076 0x954030403b803e 0x196409980b108fe 0x47449e874f097a) (w 0x134414080cb000e 0x1842ad879280c3 0x5f42e68adf0c32 0x1ef43df87b70f5a)))) (q (q (q (w 0x18dc0c787b30ed2 0x1b7435c88450d06 0x180a030c00b003e 0x15fc1248ae1167a) (w 0x196409982830552 0x1e2c41287dd14ae 0x1b3c34186371016 0x1742086c281108a)) (q (w 0x1dfc40c85cd15be 0x19ec050411d8ffe 0xdb40a381430256 0x24f409f8659010a) (w 0x1764268880f0f1e 0x1c140861110be 0x17fc0658015023a 0x1e42286370d06))) (q (q (w 0xb5c2d7806f0b59 0x12bc003857904f2 0x211436786830a36 0x254416b830e800f) (w 0x434003876f0fbe 0x211436786370a36 0x12f43e485ca800f 0x295c127829914e6)) (q (w 0x202c3c588250f4e 0x25aa037c8450c6e 0x28640c87a9049e 0x2b7c2d687650a79) (w 0x15e4665827905ae 0x1c0c4806f0142 0x1b3c341863700c2 0x7c36e85d5108a))))) (q (q (q (q (w 0x134428d803b142e 0x26243ba40078016 0xb5c0e688250ff6 0x1ec201dc7bd104a) (w 0x1863df89af020a 0x241c16980490461 0xe406c87a90562 0x30cc5f9817500ee)) (q (w 0x1ff4625880f0f1e 0x21143418637031e 0x17fc2ed885f0bb2 0x124c3bb853c8093) (w 0x2b7c4bf85ad0956 0x18dc024857905ae 0x1840e688450d9e 0x2c28d84d10076))) (q (q (w 0x1fe2003c007003e 0x20842bc82d7143a 0x32c25f80ee8077 0x208c01d882109a2) (w 0x7c003800b0f76 0xec16b87c48077 0x1c00f87bb1046 0x212429d83e6800f)) (q (w 0x198c23a85cd0246 0xee30a86170c32 0x954024c28104b5 0x13fc2b880bb0076) (w 0x1a2436286b915be 0x298442286dd0c7e 0x33b42ff857910be 0x1ef43dc87bf0f6e)))) (q (q (q (w 0x1aa429f403b8f66 0x26e2030c6590ad2 0xdb403087df07e2 0x2c9c3f087050742) (w 0x1e3c065801518aa 0x1a8c40c881f099a 0x19a420640619356 0x3b421085d1030a)) (q (w 0x27542ba857105a6 0x93c14f82b10c82 0x189435c80610f52 0x17fc26686dd0c7e) (w 0x2094407878f103e 0x7c003803b1032 0x3a403240618016 0xf52037c5d10072))) (q (q (w 0x51c0a18249051a 0x1e2c4058ce3128a 0x18416b8817103a 0x2c00f80070076) (w 0x124c152817e8143 0x21144bf8ca70d9e 0x190a06cc78305ae 0x25140a3814303aa)) (q (w 0x16b426c80d919c6 0x211465386cf054a 0x36616b80cb002a 0x1e743b284ff063d) (w 0x123c14f82a50f42 0x25fc65386c50926 0x3642bc82d7108a 0xec03080a10af2)))))) (q (q (q (q (q (w 0x1e005801f000e 0x123c40a84ff1835 0x15e456f897f0926 0x18dc36288231042) (w 0x7c0058007108a 0x147c56387e0800f 0x1abc36085830576 0x1b7435c82d30ba2)) (q (w 0x7e2668ca70017 0x1f8400c804b035d 0xaf415d89a90332 0x784360858304a6) (w 0x217c2ec82d30ba2 0x22200cc6dd0d72 0xee42f85d90bba 0x26cc05982490b8d))) (q (q (w 0x1e241ee40619352 0x2861f086448113 0x36626184c7090a 0x211431b8adf0445) (w 0x1e0dc800681df 0x4164ec85430949 0x2162086ccc9000d 0x150443b855f0b0a)) (q (w 0x2164225835a823b 0xc92091c5051322 0x2964161413f8b0a 0x436086819c82eb) (w 0x1eec3d282d71799 0x265a0bec7e91046 0x50435482a10666 0x19743518c450292)))) (q (q (q (w 0x26ac12e86830bb2 0x1ee4422885f06e6 0x1da43db87ad19da 0x1a8c00580608293) (w 0x1f64030c9ab099a 0x16443eb87d30ede 0x52c32c817f800e 0x13442d189e50292)) (q (w 0x341c0a583488293 0x524683814b0082 0xf344d34041821a 0x2145d48b270492) (w 0x133400585ff0bb6 0x16443fe89e50fee 0x1f443f887770f62 0x24b20a4c7f509a2))) (q (q (w 0x1f443f887770506 0x18dc3d88a570d06 0x1fd43f88161108a 0x26ac35181490fa2) (w 0x106020810d000e 0x4360a381430519 0x2562020c0410339 0xe1c2524149889e)) (q (w 0x30120a4c1490902 0x1cc42f78161840a 0x20c434184c3092e 0x118c0a481330332) (w 0x6063df80070a0a 0x12f45c082b30345 0x1c21b818f0302 0x6063d6818f186a))))) (q (q (q (q (w 0x1414221840b0555 0x61628284cf09ea 0x63c2678c35152e 0x1eec0c080070f5a) (w 0x1a3442141818082 0x6741f08104833b 0x4cc042819910b6 0x2140c241058292)) (q (w 0x133c54b4105820a 0xab20a4c5051606 0x2a5c26781a31446 0x1c02081050292) (w 0x295c14b81a2820b 0x52431b87df030b 0x1c08286cd108a 0x151c59241058302))) (q (q (w 0xefa0a4c4a50b36 0x12242a38387119a 0xf84380844f094a 0x25d40b5419f94b6) (w 0x216c0cc8133089e 0x67c155819d081e 0x5240038041010a 0x2ba20a4c0070082)) (q (w 0x1a3c0b180690396 0x1c0405f84890e2e 0x12b4267845307c2 0x1c0c7850b0912) (w 0x14c021870080d3 0x58c24081cb00ae 0x1c5c0c7868f0712 0x1c24484ad1382)))) (q (q (q (w 0x1a41558041082a 0x10404284530a16 0x1c0828149099e 0xbcc0e580248087) (w 0x12b446685530b76 0x961f08701182a 0x94155844309e9 0x10c52d844f0912)) (q (w 0x2140a484cf1382 0x1c020818f08a6 0x15741354025820a 0x31040bc4043890a) (w 0x167c0ba405393a6 0x4cc0cc85f10c56 0x14c0b1830b0db6 0x142c28d818f0086))) (q (q (w 0x21427288ab05ae 0x277c240404389e6 0x299c1c8891100af 0x1c05f80430e2e) (w 0x2c34227855c8087 0x2fc347808500a6 0x1c0b0851b031e 0x9408281810086)) (q (w 0x1c5c0ac40438082 0x1a607082a280a7 0x1a45ee883104ed 0x208c0298723008a) (w 0x114c2678787100e 0x10400380250086 0x1632012c1050302 0x2fc0da8957070e))))))) (q (q (q (q (q (q (w 0x1c32c8133031e 0x10e01281050082 0x115c25183890959 0x6d44e98957096a) (w 0x19640c78133017e 0x3d41fe85cc808b 0x1e1c4038823078e 0x19644228683008a)) (q (w 0x1c01280430072 0x9608281810082 0x1f6a021c44f0911 0x1222012c105004a) (w 0x9944d34045953a 0xdb42b785750a3a 0x11423f848107f6 0x21644a187b919da))) (q (q (w 0x1b7435c87690c6a 0x1ec01c40458b46 0x4cc378804500a7 0x63c61a8659079a) (w 0x1163db87690f66 0x1a62688a170949 0x265c2bf83330b9d 0xfec1b6856f0aea)) (q (w 0x33b4051847f0902 0x2c466080690f72 0xa0432c84bd0266 0x1ae442f865d0ed2) (w 0x211434187bf0dba 0x1a8c02280530f6e 0x1ecc3b487b71356 0x26c41ec4045800e)))) (q (q (q (w 0x10e021800680a7 0xb4445a8bef1209 0x26dc18b849880f7 0x71c2ef867f02e6) (w 0x12041b689970042 0x4e40a381430306 0x18dc32e86110266 0x17fc32c84bd079a)) (q (w 0x10e4021884510be 0x168c022828108c6 0x7fc4774043810a 0x12041b6867b1026) (w 0x24bc15786071226 0x4cc0a3814301ea 0x196425e86950c22 0x10c01c86dd0bfe))) (q (q (w 0x1344140808500a6 0xeac2b04043808a 0x4cc3a48481075e 0x113c22583250cb2) (w 0x2062070c041000e 0x19ea082c7ff0b9a 0x25fc0828485145e 0x196409981470402)) (q (w 0x176434a892f010a 0x211442f86dd0d06 0x11402180e10072 0x5ca021c0250082) (w 0x60c403872301ca 0x114c0428659097a 0x21142ff86370c22 0x1d402187bb000e))))) (q (q (q (q (w 0x23ba021c0250086 0x1f4c02987d9071a 0x1162ff86110f5a 0x251447782490219) (w 0x1f7c03482d70fb2 0x17dc0cc8147008a 0x217c2ec87ad09a2 0x1f4c3eb85ff0c22)) (q (w 0xdc4c34045800e 0x1f642448a45099a 0x1eb4029844f094a 0x17ec124811480d3) (w 0x1f7c16b823b14e6 0x11403f806900eb 0x1eb43e987d709a2 0x1a8c36e86b90ede))) (q (q (w 0x158a022c0071356 0x85c42c8a6d0a22 0x2ea416084550fb2 0x1c5412f824905a6) (w 0x17dc07a80e90256 0x184442f85d90f5a 0x1f4c37a85ff0bb6 0x65400e4069800e)) (q (w 0x13442d1805302fe 0x1a403f80750f5a 0x134402080450072 0x1f6c3d6876f0fa6) (w 0x1572012c0250086 0x133c0914041953a 0xa9a021c505023a 0x29cc40c4045804a)))) (q (q (q (w 0x265c2448a2e80d3 0x2c5a03ac3270682 0x38636985f711ae 0x326272844b0191) (w 0x3964bd888112b5 0x163422b890f07f1 0x254c3b687ae81eb 0x7dc1fd840904d2)) (q (w 0x1ae40ab85750ae2 0x93c36e86410baa 0x1084206410581ee 0x2062086c5750ae2) (w 0x9fa08ac7f5135e 0x2dcc148412386da 0xb6c4a24139897a 0x193c19b41438492))) (q (q (w 0x51e07b80f301da 0x1fc128824702cd 0x1b742ea85f70522 0x1340d78cf68293) (w 0x3b407981950c1e 0x1ec44e587ac82af 0x92c48641618f6e 0x1d6c46084cd03f2)) (q (w 0x26ac35186dd0d2a 0x58e10d87470eae 0x180c29085770b79 0x1a8c242846708d2) (w 0x10144c2416b9356 0x1ec443f87be82e7 0x5b41c8895682eb 0x113c064400d801a)))))) (q (q (q (q (q (w 0x5b624b8ad48193 0x2c5c24280a1129d 0x28642f86890986 0x5e6393827d0ff9) (w 0x15e449586c90b29 0x11b4642417f849e 0x67629c85348303 0xd7a0cfc0031971)) (q (w 0xe3a013c0a9004e 0x31442840918122 0x1c3af40a9839a 0x21820d1c1bd018b) (w 0x14dc29682170a72 0x25f43b141a58716 0xa0465481a30353 0x25aa0d1c0070ec2))) (q (q (w 0x93c2ff88150c4a 0xfac3dd41b58f76 0x6d60da8820837b 0x21da0e5c4d10db2) (w 0x15dc27e892908ba 0x250a0fec6d711ba 0x3e40d741ff87e2 0x69455987f48403)) (q (w 0x1344127857902fe 0x186c35a889f1072 0xb5c31b86390c76 0x4ec40c417f9996) (w 0x5d209dc29f0f7e 0x21141f886831656 0xf0400386f111d6 0x6d40e5813b02fe)))) (q (q (q (w 0x156c2e6413b853e 0x1efc3d688450d06 0x12ea0bac7690f66 0xa3c43780fd01f2) (w 0x1c1467381f9001e 0xb5c0c4880f1032 0x329c31b862505c6 0xa040ba88450bfe)) (q (w 0x4ec14f81cb0346 0x6ac03b860e8277 0x1dc20bac133057e 0x3e40ba865f0576) (w 0x1894437828f01be 0x203c40c81f90bfe 0xa7c0cf81ad0f7e 0x5d60ba877082ff))) (q (q (w 0x4ec0e581b702fd 0x2f441e7413b8346 0x34c01087dd09de 0x2c411d80df10e2) (w 0x29cc14885810266 0x1a6c5eb824f179a 0x329c5f382990bf2 0xb5c405878b0502)) (q (w 0x176c31288450c6e 0x1a5442f865d0bfe 0x3e40ba417f8dba 0x1894147828b01be) (w 0x6b40cf83070bfe 0x211431b8a0102fe 0x209440b82d71716 0x72c09d87bd1016))))) (q (q (q (q (w 0x129209dc2810346 0x5fe2688175934a 0xa820c4c28105fd 0x2f040c08015029e) (w 0x1fe4347892b172a 0x1e1c04b87bb180e 0x129407e80910fc6 0xa0426881cd134a)) (q (w 0x1ae42ff86251356 0x53e0c4813b0dba 0x60626d84d50ae1 0x3f45ca80f90541) (w 0x339c14e872308a6 0x1a9c49582911782 0x20543dd8c070fb6 0x18941408787100e))) (q (q (w 0x53e09d814f0bfe 0xe2c25f89df00b9 0x7340be875e8347 0x5f6268814f0502) (w 0x5f60be80450ebd 0x37c0d2c13301a5 0xa443808bcd0e46 0x208c60382d7014e)) (q (w 0x1eec127814f0502 0x54a053c5ff0c4a 0x2c4057816d0916 0x2f3414c85e70a7a) (w 0x2f04148827919ce 0x301c3ed82d714ae 0x29c4118787102a 0x1ae40c0817d031e)))) (q (q (q (w 0x18dc34186cf0c4a 0x21142ff86dd049e 0x53c28d82810f76 0x2bc10b819c814f) (w 0x52c5948a73130a 0x67c5a78405056a 0x29a0a5c24f0366 0x2fd43fc40a7837a)) (q (w 0x5b629c8544829f 0x16c3df81cd0065 0x67605384d102fb 0x7e403c84a10d55) (w 0x206461987fd17e6 0x54a0d9c7630f1e 0x5dc2f384a1135e 0x74c14885cb0162))) (q (q (w 0xa645e680510b02 0x295c16b8a7303f2 0x6040e681b309be 0x211431b819d049e) (w 0x17fc2ed862510b6 0x134402d86dd0d72 0x8640934051814e 0x3f45ca80f90542)) (q (w 0x2f0414e872708a6 0x1ff40fc892b0522 0x1894140878f1032 0x1ae412781810bfe) (w 0x26b40a941278dba 0xa442f380b1135e 0x74c11c81b38b96 0x29cc14c8bcd0b02))))))))) (q (q (q (q (q (q (q (q (w 0x7340938a5705ae 0x63c0ce824f0302 0x29c268805b00a2 0x176c31288450c6e) (w 0x4ec36e86b90bfe 0x6762c6871880a3 0x3f438880eb008d 0x3ac3c240478502)) (q (w 0x5e43938671053a 0x13440a5865082f3 0x1efc0b987b0836b 0x23ac1f883da82e7) (w 0xf040b9836d0de2 0x6945e641cb833e 0x145c37c82d70342 0x26140b680ae8343))) (q (q (w 0x67c202824f14e6 0xc04881a10916 0x6d40c781cb024e 0x144268805b039a) (w 0x213a028c13b014e 0x1d52048c29d01d6 0x71c2e640af935e 0x5b65ca80f901d7)) (q (w 0x1f41f286e51999 0x19ec13c88270106 0x1edc3d687bf065e 0x211434187690f66) (w 0x68642f866f0cba 0x24ac5ca87c71781 0x1e3c40c81f90cf6 0x80414841b58fbe)))) (q (q (q (w 0x86411c81e1172a 0x295c539829903a6 0x18dc1278181036a 0x1ae42ff8625108a) (w 0x24f41b681a10dba 0x285c25280fd001a 0x14c028813b0502 0x6860c480a709a2)) (q (w 0x86411c81b31799 0x29cc16b829903a6 0x93c093818114ae 0x189442286371a12) (w 0x63c36e86b90bfe 0x6ce07c80fc824f 0x4ec0c481a1024d 0x49e05384d100a6))) (q (q (w 0x1dac1e880770c95 0x56c49e810706da 0x1eb4378800d065e 0x134432887b702f6) (w 0x8a40cf8003035a 0x100442f865d0bfe 0x3609380510382 0x3e407881511909)) (q (w 0x5cc0b0848b06ea 0x1da43d687b10f7e 0x6fc0dc800d0452 0x67c42f866f0bfe) (w 0x1442688053024e 0x2cb43d6400d814e 0x5a44a440518f6e 0x49e1788a8c814f))))) (q (q (q (q (w 0x208a09dc1fd0351 0x1eec14f888d019e 0x5320a8c1bd1042 0x53616b86250bb6) (w 0x96a0b0c3eb0f79 0x2c5a0b4c28103b2 0x332c3c78599045a 0x18dc272829f12da)) (q (w 0x340b488450d8a 0x1d0c5e9872c8343 0x139428d85a303b6 0x1ae40c088450c6e) (w 0x6d63c5824f0dba 0x3c06d8bbd088d 0x7cc0d9876c81b7 0xa4434980b101b6))) (q (q (w 0xa6410b82390ba2 0x295c53987031402 0x6d441281cf05ae 0x6040d087610f16) (w 0x18dc31285db0d72 0x93c42285ff0dba 0x139428d828102d2 0x36e0a8800d0422)) (q (w 0x212a0b4c3f10f9d 0x7f412d40938126 0x7ba0d0c7bd0fce 0xfac0d041b381f2) (w 0x36e06d81510502 0x329c3c382d30179 0xd6446e40bd853e 0x2f614f80bd162e)))) (q (q (q (w 0x2bd20a8c4a501b5 0x288450f41a1894e 0x151c24f83870b76 0x8dc14e8722836b) (w 0x3f42c687bb049e 0x6240da81510502 0x151c252415181b6 0x275c1d6888e837f)) (q (w 0x5d40df8b4d0a5a 0x163422d856682eb 0x2d342a382810ff2 0x6fe14080fd01b6) (w 0xeb4285813f10e5 0x223c66a8a430a5e 0x6fc0f681e90a92 0x36c006828102ea))) (q (q (w 0x244c2da413f82a2 0x5d62c384a50a8e 0x16d42db85f305e9 0x1eec12785710aee) (w 0x5d4252831b0a8e 0x132c06d86dd0d72 0x16dc3cf88ce82eb 0x93c2b885770b6a)) (q (w 0x152425287bb0636 0x36c36e81750d72 0xdbc3fc41758996 0x4fc0ba80fd0f76) (w 0x1b7435c828102a2 0x54600680db086e 0x6c20bac58d1871 0x124406d81b18b1a)))))) (q (q (q (q (q (w 0x2f620dfc1510006 0x72e0cf817b06de 0x6862c381a10361 0x1ae42b8813d14c1) (w 0x1524587413d8dba 0x4f42bb82b709ba 0x72c0d081c10802 0x132c36e86b9037e)) (q (w 0x67c00680db027e 0x6d409e413f82a2 0x138c54b84cb0b1a 0x157c599810f0aee) (w 0x14142a08877023a 0x544001819f027e 0x3f2087c00d01b6 0x15645a6411d894a))) (q (q (w 0x129454b413d821e 0x3406d813d01ca 0xe1c2a58056827b 0x15e087813d142e) (w 0x15d409983fb0905 0x1b7435c824f0fde 0x4f626582170a56 0x208c2bf876d14e5)) (q (w 0x15c42ff86250366 0x1ae412785750812 0x3f426587bb0dba 0x36c0878057094a) (w 0x36c589813f8502 0xf4c4b94151801a 0x4fc25281510a4a 0x1eea09fc05701b6)))) (q (q (q (w 0xe1c02b8533027a 0x1a9c2ba413d827e 0x29ac1fd86dd0d72 0x15c2658281027a) (w 0x36c09f8ce9027e 0xdbc5a74057801a 0x1b7435c819f0296 0x1fe44d78822827b)) (q (w 0x52e24583a8827f 0x194209fc10f027d 0xfd209ec10f027a 0xdb40d583df01be) (w 0x23ac64281730266 0x1efc3d8848b080a 0x63c0cf81ad0782 0x43c09f813d07d6))) (q (q (w 0x15c0de813e827b 0x43c2c68046827f 0x4fc4b3888100ae 0x52a023c00d01b6) (w 0x5e404887190e16 0x11c07e824f0b1a 0xa041e089671102 0x15c08784e50a36)) (q (w 0x11e00680db027e 0x203c3c7802f0e4d 0x3f41b78a96805f 0x1b7435c802f08a6) (w 0xa043df87df0ffa 0x15c08780db001a 0x612017c047027e 0xcc023c8450c6e))))) (q (q (q (q (w 0x43c06d800d005e 0x1bc2017c13f00ae 0xfac632858d172e 0x36c006813f005e) (w 0x2a435d84c6805f 0xe2c443831107c2 0xcc08280fc8067 0x73426587bb049e)) (q (w 0xce140800d027a 0x1d7c04980bf03c9 0xbc09e80230066 0xbc00680db1446) (w 0x3c4d687408067 0x208c02287010ebe 0xa4202bc10f0066 0x189411c821902da))) (q (q (w 0x29cc3c388070d06 0x3f43ed88450bfe 0x1eec127882300ae 0x288c019810f0502) (w 0x6f4017800d01b6 0x3406d802f1446 0xbe0988814801b 0x162019c00711d9)) (q (w 0x176c42286370562 0x15e127800d0bfe 0xe9202cc00d1035 0x246127894503f2) (w 0x18943dd8059102a 0x24403440598bfe 0x12b2034c24f0436 0x12b2049cbb90912)))) (q (q (q (w 0x2082054c4891112 0x25fa05ec4e5017a 0x294c05487f902d6 0x21a2054c133099e) (w 0x322206dcbef0832 0x36c3fc837302d6 0x1f6c380800f01fa 0xb543a080970152)) (q (w 0x24044a2813305a2 0xa0405e881b0436 0x164127885f0cee 0x1663dd8189001a) (w 0x206c127821b03d5 0x16600687bb00b2 0x61c21580d10831 0x1eb204bc4a310d2))) (q (q (w 0x1ec4646809906e6 0x4cc441815b0116 0x6f402c408b8f72 0xfc401387ce80b3) (w 0x27dc4954027971a 0x18942d184cf02c6 0x302427e875d0bfe 0x1d343b082811952)) (q (w 0x3400388450d8a 0x2f62c5897e8153 0x9a068c1e700b1 0x24440b4027811e) (w 0x17fc312881d0f7a 0x1c0a06dc00d01a2 0x23c5d84105801e 0x7d406f810f8356))))))) (q (q (q (q (q (q (w 0x24ac47c870319ca 0x1fea098c5ff0c4a 0x70c04b81e10b4e 0x3f40d9813111f6) (w 0xb441698133020a 0x133c02b824f1202 0x202c3de80a90502 0x17fc312878b103a)) (q (w 0x5dc06d800d01a2 0x1d0c16a8056820b 0x34606887bd020a 0x144378832702d1) (w 0x1463db8ced121a 0x340cf805907d6 0x2a436e8695020b 0x144c521413181a2))) (q (q (w 0x41c0698207069a 0x133c080808b01be 0x13f402c800d0502 0x31940bd8c090de2) (w 0x67c00181ad0152 0x1b1442f86770dba 0xfac0688131108a 0xc0c4a2408b81a2)) (q (w 0x34404581608153 0x34612382e48117 0xa2a069ca1b0a05 0x17fc3128ca701a2) (w 0x34416f83ca81a3 0x168c6768129194e 0x7e43d987690b22 0x22c36e86b90d2a)))) (q (q (q (w 0x2c7a080c00d0f6e 0x1534106858d094a 0x141427b8b1316ee 0x404098c4cf020f) (w 0x22c02c800d0502 0x9c18d83948203 0x714031807b129a 0x169c52487f5001e)) (q (w 0x8f40f087ef0256 0x1bf439e82d30472 0x7440fc81f701be 0x24ac47c872d194e) (w 0x184442286370062 0x6042ff862510b6 0x16436e86b9049e 0x18e006808b0202))) (q (q (w 0x2e5415083010b01 0x2f0422980fd01f2 0x24414887830e42 0x176c312828103f2) (w 0x1ae412781810bfe 0x251203dc29d0dba 0x18c03d88130602 0x22c080800d049e)) (q (w 0x16400682810262 0xa0409840638116 0x24602c808b001a 0x1b7434a81050ca1) (w 0x41452440f980c6 0x189402c803113aa 0x22c36e86950bfe 0x3e41278063033e))))) (q (q (q (q (w 0x4407c824f0152 0x18e0488063001a 0xb841e540498092 0x1a5442286370612) (w 0xa641e5408b8dba 0x1edc3df81f90116 0x1a543b487b319da 0x22e00680630dba)) (q (w 0x207c409807b0299 0x36c2c8808b00d2 0x3403185ff0c4a 0x164028865080f7) (w 0x1b7434a807b033e 0x17fc3128069001a 0x3403d801100c6 0xc9c53185628023))) (q (q (w 0x62a028c7890112 0x1a60318281000e 0x1d3203dc9af0fed 0x21a034c00700d2) (w 0x16414087bd0fce 0x3c0e2810e8113 0x23e438281f501be 0x4cc412829f10de)) (q (w 0x240412782d705c6 0x189400884cf00ae 0x211431b84c90bfe 0x1a4140800d00c6) (w 0xfac02440578112 0x133c577404980ae 0xa04008806300b2 0x1cc006c00d0092)))) (q (q (q (w 0x10544898aa68023 0xa601480ca8093 0x31202bc00d0f49 0x77a02bc05705fa) (w 0x1660e68023014e 0x18e00380290ec1 0x3641f089431651 0x217c3448b170986)) (q (w 0x26e2034c00700ae 0x32c58b83e10246 0x343a587610eb6 0x1d34034875d0436) (w 0x7143774089800e 0x22e0068acd0356 0x26bc1f089430f51 0x1643cd8057162e))) (q (q (w 0x1c3a02cc00d0112 0x6ec6718be7034a 0x1e4c045872f05aa 0x211431b800d0f4e) (w 0x10fc08580fc8117 0xf7437b83270e1e 0x21143d38b1707c2 0x22c06f885f0cde)) (q (w 0x22402b80590f46 0x23c3774059801a 0x166006808900b2 0x28400781c5004d) (w 0x1582007c6ef03fe 0x1e8c58c89b91712 0x164351800f16fa 0x22402b800d1356)))))) (q (q (q (q (q (w 0x3c17e8088801f 0x3c031802a801f 0x340c84027801a 0x3e007802700af) (w 0x221c138836d11b1 0x10ea013c21b0686 0x1d54193833d006e 0xf04267811904e2)) (q (w 0x217c337875709ca 0x26ac35185ff0c22 0xde58b83e10eba 0x17ac032800102a5) (w 0x78405b85d10bc6 0x21fc4d68adf19c6 0x1d8c16b80d514e6 0xf840138039006e))) (q (q (w 0x1a2431b86110d46 0x26ac4bf8b170cde 0x1d1c42f88450bfe 0x1a43ae821b0eae) (w 0x1d84007800d0e9a 0x3fc0894001800e 0x1b7c5da4027896e 0x1d8c594803305ae)) (q (w 0x80c1b08755004e 0x30e425b8b3307e2 0x67c3a6800d0e96 0x1c3af800f0002) (w 0x278c1938270804f 0x1d3400d8755099e 0x184442f866f033e 0x1d2c013875d0bfe)))) (q (q (q (w 0x459983f1001a 0x1c3b0800f018a 0x42000c01105fa 0x34143fc400f85fa) (w 0x24f433a836d0ebe 0x129401c8c491356 0x13440e68001134a 0x129401c401b8f76)) (q (w 0x1c14013c081106e 0x312c3fe80771352 0x19d42ec8c330f1e 0xf044d5885f029e) (w 0x734019c51b0002 0x1eec00d875f09a2 0x228c1b380948037 0x8c1c5805d0912))) (q (q (w 0x31fc4328834806f 0x16625280c90706 0x1d7c031c26f0ff1 0x5c01b87bb100e) (w 0x6e00d800105fe 0x5c1c5891300b9 0xca02ec00105fe 0x1d7c3dd805d0036)) (q (w 0x215c54d83248037 0x31d422a803f06a2 0x5c63586810206 0xacc59984b70006) (w 0x6e400d40339872 0x5c0ac401b8ebe 0xfe01182ff0002 0xbc3f480190589))))) (q (q (q (q (w 0x1e1c4038c311036 0x42c889ab0c56 0x6601f87bb0036 0x1d7c00c814f0f75) (w 0x8c0ac4019807e 0x18a00dc001002e 0x643dd801b100e 0x1d7c0dc875f05fe)) (q (w 0x6e268817d0033 0x19d43828077004d 0x1ff45f989ab1502 0x146c1e0878f1896) (w 0x134400c805b039a 0x15fc03740278002 0x16c42d684a5033a 0x1be40ee85390a86))) (q (q (w 0x19bc34487770fe2 0x26ac42f8bf5113e 0x9c16b80010032 0x6e26881cd0036) (w 0x163401c8b810139 0x25fc2428ac5094a 0x29fc2c385be804f 0x1e34532850d0a9a)) (q (w 0x1bc458a802711be 0x2c5c4bf83e1090a 0x9e00080190036 0xe439080e90139) (w 0x121456284a50b1a 0xfe58b897f07c2 0xdb4074827f0e3d 0x163401c8a77013a)))) (q (q (q (w 0x12141f08ac5094a 0x400c897f162e 0x6400d803f0436 0x1e32013c0270002) (w 0x2c5c24283e1158a 0xfe000801912fe 0x26f2013c0270036 0x124287853911e6)) (q (w 0x37c0998b8d03ba 0x19ac03b85f70332 0x33b43b586f107e2 0xbfc00b87b90f6e) (w 0x26ac35180230032 0x1b7434a885f0bb2 0x11fa024c01b0002 0x57c0618295019a))) (q (q (w 0x2c5439f820b0082 0x1bfc01d829707e2 0x5c40f86cb14ae 0x18dc011801905fe) (w 0x171201dc001108a 0xfc41f48095094a 0x9fc37e4041802e 0x86c1f8804106da)) (q (w 0x16e29c81dc8083 0x86c34580130f6a 0x86c08f87b48027 0x12740f1856880bb) (w 0x7841ea85cb19c6 0x1dfc3ff814305ae 0x4c056805d1032 0x5c024803b0082)))))))) (q (q (q (q (w 0x6c000801905fe 0x207a009c023004e 0x18440c401780f6 0x16443c7880f1896) (w 0x16c37c403b8002 0xec26f8bf50f6a 0x6468480170436 0x4e013801b0026)) (q (w 0x31c27a82931195 0x14141868bb9099e 0x22042aa401792ce 0x2f1c27185be8037) (w 0x270445d854f1322 0x243c00d84cf018e 0x141452d8017157e 0x2e34378401792ce))) (q (q (w 0x11c5c68704804f 0x5c0008505004e 0x417f80190026 0x73405787628027) (w 0x4c00c84d100a6 0x8c0208560804f 0xfc4d787628077 0x1ed429c803b0eaa)) (q (w 0x1d6c000801905fe 0x1d34013875d0436 0x11c3b140278026 0x1d3401380170077) (w 0x6417f80010026 0xdb459d89bc8027 0x86c3da827f0a72 0xc4e6803316ae)))) (q (w 0xfc44c88b3307e2 0x6417f8b330ca2 0x4417e80130002 0x34022874a8003) (w 0x943af40118002 0x4600780110002 0x46008805716aa 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1695930),(1,1761313),(2,1805962143481282566),(3,16644522015),(5,7342539321923370109861571934511138),(6,1523767),(7,1523871),(8,1966266),(13,9335174030111171854543),(14,927789354141868054),(15,60150082125196248050675467829314338848),(17,14698537099),(20,1035941726030602273),(21,12214255649),(22,119861197004935),(23,131957100691555),(24,139104395567159),(26,136905305546776),(27,76473229100791863128080518),(28,14362820694),(29,623997044324473731122588811294),(30,968387732626915470),(33,9335174030110903353489),(34,113262180171807),(40,108207753141029769126404134),(41,1139543212648317114),(42,56826413423925238221193362),(44,626472924181683594133886976134),(51,9335174030107010637969),(53,1053958324973297819),(56,8523413693780991590568),(57,1490998),(58,6774951275103083049049932136308767),(67,132499271778336),(70,139096341536800),(73,626472924366164547869358022856),(75,626463856463079548295373340825),(76,70730683825116388485349511),(77,1441255792728006688),(79,58830784421895),(81,58830448975883),(85,886458763679773548575596142614),(92,2028471242300489109506482273075206),(94,1837523628380651549),(95,16107921555),(96,113254932422687),(100,1121523315238363278),(101,126456119214201),(103,139096341544992),(104,2515266396392154876091689995599900),(105,4427691510631579942946),(108,1585396276149215264),(110,8523413693780991590534),(112,69823103854476721492582422),(114,9187564045425673199823),(117,7139717695721269563367513435226118),(119,309521583516890365980823404559),(122,75264524660127664608821401),(126,14362787926),(127,1139543211708235809),(131,9335174030110903517366),(132,50033080918045),(134,111838108754749273594544146),(136,50033617985567),(138,1135033564565127200),(139,1058470171944542378),(141,8486484176286730403870),(142,136902889357398),(146,121509995208846),(147,76471531734596662999621662),(148,61484056214735867737655289730950422562),(150,31133529469632411899060234),(156,6288116491816483679071803713773590),(157,8892389076309975171102),(160,901329760961706433389148102732),(161,68726657867829),(163,193140409412957761349448032266),(164,264949393581897268342676512790),(170,3189129079498501617188107814150684140422447110),(171,262474420308425724203454652439),(179,3948053620326769246214),(186,136902889160737),(191,9335174026812301435087),(193,20267163662),(201,1085481322938507406),(203,122414291183437625738649622),(204,1288047087694594062),(205,1288047087694561294),(207,704545),(209,9298240006267967594703),(211,9335137998007966294048),(212,1134993975636590622),(215,1823976541990764550),(219,8389599287),(227,1841990940500246534),(237,76473708761182573553754232),(238,132506990534801),(240,222108060123170),(248,1139543210299138205),(249,194620672491619),(257,8892371075658583056529),(259,1040455772025569414),(260,6490997545790706143291930548224032),(265,128103306305670),(272,1342130966965346314),(273,3689583020616311783439),(274,1085496717980688557),(275,9335137998015349579983),(279,130304208887976),(280,30225174866419711819833354),(287,58830852251686),(294,1000367381845491118797169770530),(298,11289668611578937106450),(300,391843406298734606),(302,409868250168680467),(310,623994626251401542333050617880),(313,7140200499893152200194079949324313),(317,136904768463029),(321,871547570278475301141528969241),(326,3800479667736824397834),(333,15089981642828732096546),(336,1751918947952836614),(344,1441218405239021600),(355,15054155518791203438630),(357,1139539913039519931),(364,14942272545964605792262),(366,50033618108438),(370,37480390031619712922959900),(374,136901412724822),(379,1346594981489491974),(390,1139543212648259791),(396,43985767284767),(412,26297162157928485549760538),(415,1558357079889764378),(418,1085485721588998279),(425,47834259308566),(433,139104396083388),(434,128657693171867),(436,1080990366620385302),(443,13355924648407215857675),(444,132506990575761),(448,12987642854854053462048),(468,262474119331511576285208133664),(481,13872496535064419958818),(485,886401339703400408729478545442),(489,1974493),(492,139104396075196),(513,1116976278861160472),(527,1040449725315358862),(537,132506923581645),(544,1540278906820018198),(547,14430077081),(559,819754099772031030),(568,1558296054712582170),(570,1824026575273435208),(571,711652309847171095),(589,1837537374155546696),(590,1823976542863245327),(592,14351814606019314769930),(594,16711868620),(599,193519348686880),(603,10604478497),(604,1139547061341356205),(606,43432857034774),(615,1917155),(616,1884387),(617,10551929453568162258970),(639,1693419988130259017),(652,8892375605650315198670),(660,8744815151213861757070),(670,490950638600355874),(682,139104396075212),(686,121510733349021),(691,6107619350),(710,16711778457),(711,1441182670641324064),(720,1085494517682487497),(736,424),(737,32156760415885819247750630545068359802523874344966),(741,213311967100962),(743,143617366974359995321851920390),(744,224856839192610),(745,563016480049299488),(746,3449143),(747,3481903),(748,3514655),(751,212942008510136900825406062598),(763,17594266599438),(765,32989308600346),(766,1040449725315334286),(767,432),(768,3187043),(769,7785300018),(773,3186987),(775,56628540162062),(776,3547439),(777,3186995),(782,981902930159517831),(786,3547447),(790,98968060395688),(792,17594266632206),(799,3547457),(800,30790016974870),(801,3689583020615439302662),(804,9297870667658014490654),(808,102265185058849),(812,43432857034778),(814,3514703),(819,3318099),(821,108207753123015370616922210),(823,3514711),(825,307041472308928677687792549922),(827,3514715),(829,463918595677175822),(836,3514721),(837,1035908187906162790),(839,131951194357894),(842,3449191),(843,3481959),(849,3416427),(850,3481963),(854,539769060099315557196938428422),(859,3416435),(860,3449203),(862,1121514515318685720),(867,544999332760715296),(870,136905372786903),(872,68727597662268),(878,420),(880,56630956449871),(883,792374110107909430037184716818),(899,100954161428939081547038734),(909,355814609279770649),(910,32989040082969),(923,68724845707293),(957,9150404802557564420126),(964,132505379938511),(972,56630687948822),(986,59380809392170),(993,9150666038282174070815),(995,1751943688038268943),(997,9150666050928169631776),(998,8523328107241766830103),(1002,927840490828922958),(1008,58830449360938),(1009,203424282624101),(1014,8707921672962383143112),(1026,1053941280395296874),(1030,1116991675178483832),(1046,98967590625448),(1048,3383583),(1051,1058459725644046478),(1052,3449209),(1058,413),(1062,58830784872486),(1065,9150666051479267893455),(1069,3547423),(1071,428),(1073,114363101986887),(1078,8043712770668483002454),(1079,1396182408629731366),(1080,445884951620042758),(1090,9335137998013873062076),(1099,129207784546474),(1100,16175136800),(1101,8670956116774760177821),(1103,3416445),(1107,113260302041103),(1112,1035947767908458579),(1116,1053929181136314398),(1120,109416420787265219343114270),(1128,1040445877024596103),(1130,1711436585998450748),(1133,1067469673812541582),(1134,8121024568),(1140,1121528812595175628),(1142,1135043456143368222),(1144,1117021357562339383),(1149,136349642858551),(1156,127008760782983),(1158,1612345298024710199),(1160,129207784136843),(1162,819742001720664094),(1165,1139543212648317098),(1178,963870386419859479),(1181,1116992773615460380),(1186,58827899101234),(1187,1085497268072161425),(1188,1058466322848104590),(1193,1058466323049865370),(1194,114363102093451),(1196,1121528813870358728),(1199,120410617782426),(1202,247615513834305568113009352727),(1203,1121528813870309583),(1204,139104396075069),(1206,96723400707168341942788128),(1208,16980476117),(1210,1139539913039519898),(1212,1396182408629755942),(1213,8892389116448727556303),(1214,8389599288),(1223,1441220603993653277),(1224,136905372786896),(1226,61964384938171274156474513),(1227,1504245711217672223),(1231,1040449725517127830),(1232,1558314196654440474),(1233,1058470171944599757),(1234,1139539913509298381),(1235,558506282278354978),(1236,17594266632214),(1237,416),(1239,8389353504),(1254,126454441230369),(1255,9335137983717805637662),(1256,891425031574011810672575840326),(1262,1139544860908806301),(1264,9298240006267967471818),(1281,1085494518957662409),(1283,1040455773166624934),(1288,13873572905823675138120),(1289,1378133375638200343),(1290,111838108835818465202454612),(1291,1085496717980950733),(1301,132505110683753),(1309,9187527987488173162550),(1316,9335174030106943537182),(1317,1085496718383489169),(1318,1540278906014392339),(1319,1085496717980852429),(1321,1121523315976560841),(1322,1044962122311319758),(1323,1441220604195176480),(1326,1139547609687875765),(1328,7785431122),(1338,1044962122311327951),(1346,1666400588180938805),(1350,810742502202261534),(1352,10551929453568162258958),(1355,9187564043226314358990),(1357,1058460275534569670),(1362,1139547061005811892),(1371,188022595969046),(1383,1135039612953886892),(1389,1116992771535577142),(1391,1441220608355901472),(1399,76171514199766513923932342),(1403,767614100285683726121861111835),(1411,1053968768856514614),(1416,932325396946477086),(1417,136905372827879),(1418,1121528812259319953),(1420,1712160),(1421,8671010166567827783815),(1425,990912328639144093),(1427,1630362445917470779),(1428,1135026963468754974),(1429,1058466322915647630),(1433,10604380193),(1434,927841589400092687),(1447,119857371365409),(1448,113813212414094),(1450,16107421729),(1451,128653464518689),(1458,8486430102296889712670),(1459,1135044010865787060),(1462,12322888959833724805134),(1473,8486213926214093299735),(1474,1035926881885814886),(1477,1117019163639873575),(1478,132506722099345),(1480,11437373169657520111647),(1486,75264524660114467851583518),(1488,8744693534779314937998),(1502,1085496717511073962),(1505,1139543212648358057),(1511,7504798598752546588773300688011298),(1514,1612416773058781222),(1515,13283268087715086483494),(1522,136351656837177),(1539,131956831862823),(1544,1117005969499996217),(1555,1612347497450889271),(1564,10604445729),(1609,9335137963375833579550),(1610,1117021358502240355),(1615,9150287688078612226075),(1619,4026990624),(1620,1116992773749678110),(1627,136355549462585),(1634,1396146123604934675),(1638,1540287703248683087),(1639,131955220013071),(1640,131955221053455),(1641,66498484090639526938230929),(1647,1116979579207491614),(1657,224308425990216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521676 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xb5c46a847503c1 0x25c41bc401395be 0x1d8c02988c10a72 0x1d1c3a684d10026) (w 0x26ac44f86a30eae 0x1a2425788450c6e 0x1d443b0801110be 0x295200bc001000e)) (q (w 0x2a340f885071406 0x41ec84b9099e 0x44006874b0406 0xbcc0934019800e) (w 0x12bc00987630032 0x211434486370d9e 0x1d1c3a6876110be 0x80c00087510eae))) (q (q (w 0x34003874b002e 0x21c3b040138022 0x4c003801119be 0x2f2009c0070dd2) (w 0x1a2415285d1095e 0x1d1c3b0885f194e 0x1d443a682d50eae 0x1c3948001000e)) (q (w 0x13c2fd40138026 0x86403e867b060a 0x2d407d85e1000a 0x217c3cc866f199a) (w 0x32c00a819f001a 0x1d34006874b0ec2 0x4c00087510e8e 0x30e409080070eb6)))) (q (q (q (w 0x133c28c40158026 0x446e813b09fa 0xc1c00387610022 0x1e00a80130006) (w 0x269a009c0010089 0x2c1b8894504c2 0x230410d801f0a46 0x168c029875d1172)) (q (w 0x1d1c3a685910022 0x1a8c3ad87510eae 0x2e26880011356 0x1a2431b82730ec6) (w 0x1d1c3a6885f108a 0x1af400087510eae 0x163200ac0070026 0xddc09640179346))) (q (q (w 0x22e40a18945109a 0x1c2400b875d0033 0xb5c52b87550506 0x13440058763135e) (w 0x18dc3ab87470e9a 0x26ac35188450d06 0x43a8800716ca 0x4c00a80390eb6)) (q (w 0x29244e789908017 0x2c008803b0022 0x2e009874d000e 0x13345938a2b09d5) (w 0x4e328801116ae 0x440038a170b19 0x543708b4e802b 0xcbc5b683e10026))))) (q (q (q (q (w 0x19742688c39139a 0x1a5c4d586a310be 0x304042819f0b82 0x2922009c0010016) (w 0x134400a401780ce 0x46a00ac00b1872 0x2d5a00fc0010006 0xb5c00f80150032)) (q (w 0x12dc59980170ec6 0x1d443ab874d0022 0x26ac3518b650eb6 0x2c0cf80010026) (w 0x1b40c64013800e 0x25642c6827b01ae 0x12dc159845716ce 0x2c01581ad1872))) (q (q (w 0x40218505001a 0x2ccc00380110026 0xa944d340018016 0x60078000800f) (w 0xba4000400b8572 0x3e1738000801b 0x2008c1710001 0x594000401382de)) (q (w 0x660ae8000802b 0x200fc2cf0001 0x2c110402585de 0xce0058254804f) (w 0x201cc2f90001 0xb34000403b85f6 0x1061648000807f 0x2021c2cb0001)))) (q (q (q (w 0x2c509404594ba 0x1265918000808f 0x1ab2029c00b05c9 0x226c00040578016) (w 0x176112800080b7 0x173a030c9dd0001 0x2c0aa40638016 0x602a800080cb)) (q (w 0x55a02ac00b0dcd 0x2c06840678016 0x2d458385748017 0x15ba034c0ed0166) (w 0x1b658387a915b6 0x2742037cc95102d 0x1ee25081470d32 0x19aa040c32705b9))) (q (q (w 0x263c3944089899a 0x22e3b089150ec6 0x4600980110d15 0x17541458b830c81) (w 0x1f0c3e540138dba 0x32dc5c8408f8ebe 0x67c015875f180e 0x23e36e85d5011e)) (q (w 0x19e2fb80670331 0xb44048c243003d 0x65c14c81e0812b 0x129407e80f71722) (w 0x33444d289490ff2 0x17642ea806700ee 0x23c268885f0dba 0x1e943af88070f0e)))))) (q (q (q (q (q (w 0x27628d8c07102a 0x1a407982df02cd 0x4a40058369194e 0x213435b86970ce6) (w 0xbc40d89ab0b82 0x1e9440a8c07013a 0x168c3c388070ebe 0xa2a005c08f0b22)) (q (w 0x88a04ec2470532 0x1fe44f0836d04ba 0x1dc66881a3106e 0x1e1c380851b00ce) (w 0xf2a050c8070ebe 0x175404e80a1005e 0x170436e85d90d2e 0x1e9440a8c0710be))) (q (q (w 0x13440058787100e 0x2d54005c08f0b22 0x15040208aa4811f 0x23c26880419236) (w 0x2360468b8a8143 0x78443782510939 0x29e3c1881d1006 0xdb433983df0edd)) (q (w 0x8fc3f0832709ae 0x21405384cd109a 0x175404e860f00ee 0x135c0b340a78dba) (w 0x19c03480f3047e 0x1ae442f85d90bee 0x74c36e85d5013a 0x29e05380a98476)))) (q (q (q (w 0x3cc0b3849d0481 0x21bc147825103c2 0x1ffc40b8813053e 0x23404e80a70efe) (w 0x17542e085d70b46 0x1c184408d8dba 0x14e41d08aa505a2 0x18dc2d187b50fc2)) (q (w 0x1542b84007908a 0x142ef857d0c2a 0x1a4010832f02ce 0x8ec5c685f70f2e) (w 0x1b7435c88450c6e 0x1e8c10e87650dde 0x8e427684fd09e2 0x170434b8b070f3a))) (q (q (w 0x1e9c3d180070f42 0x2343b287a1160e 0xb4410b809080ab 0x22e40fc80070516) (w 0x1d843ae89150ef6 0x1543a3875b0e96 0x23c05086dd0baa 0x1562198554800f)) (q (w 0x1bfc4028b150fb1 0x1dbc0ee86ea811b 0x1ed426b86730a72 0x2140468c27109a) (w 0x7e405481f90c1e 0x1c7a046c5c10d2e 0x1c6c07b809185da 0x1bf458a87d7097a))))) (q (q (q (q (w 0xc404680a1970a 0x324a046c0730b46 0x154046874b0062 0x23c26880070b22) (w 0xa3c03c8230800f 0x203c14f8067013a 0x217c2ec88250f1e 0x1560fc86dd0baa)) (q (w 0x217c2ec818300cd 0x7a033c5c10bae 0x26e416862d0136 0x13c426b81d701dd) (w 0x3b401e832709de 0x7e42e0869701be 0x19c14f828f00ee 0x1b742ea81f90a36))) (q (q (w 0x172c250828e807b 0x30443e9876f013a 0x1e404286dd0baa 0x3f414f8b908153) (w 0x1b742ea80a9007a 0x19c003805503f2 0x21c4278403d8a36 0xf741b6832704ba)) (q (w 0x25241f887fb07b6 0xf43ee8703013a 0x1dc03f808500f2 0x23c28d81f900ce) (w 0x1b742ea85c10d2e 0x205c0db8818807b 0xf6003803d015f 0x183c5c687c70ea1)))) (q (q (q (w 0x944059c01f042e 0x165443784fd0486 0xb8436285d50b96 0x211436e86e905a2) (w 0x1d8c48a81f9194e 0x1d5c3ad88ed0ec2 0x23c003803d0e8e 0x265c4a98c10807b)) (q (w 0xb6402785950f36 0x7ec14684e709d2 0x2d63d3879d0eca 0x2f6120804d004d) (w 0x180c2b883fb016a 0x172c30586130066 0x17dc0cc80b103c2 0x17643ce87650a36))) (q (q (w 0x2114362885f0cba 0x1b7435c85c10bae 0xf6c1b6825c8067 0x3bc4a483f10f36) (w 0x2b7c0198077166a 0x2b6c42286370dde 0x1e843a587a90f4e 0x23c01e87650f3a)) (q (w 0x8c40a4403d800e 0x207c4268673043a 0x7e44bc878f101e 0x78205ac6dd0baa) (w 0x87461381af09ae 0x183c033806901e6 0x1a5c2eb85f70306 0x7e44bc86b90b82))))))) (q (q (q (q (q (q (w 0xb1a060c6dd0baa 0x1a4079821d038e 0x1b7435c85f70c1e 0x30e2e0869703f2) (w 0x902062c28712f9 0x3144bc80c782ce 0x3bc26b8594818b 0x21143628069053e)) (q (w 0x3042bc86dd0d72 0x32e1f888628183 0xa3c14581d50181 0x1b742ea80b5053e) (w 0x64c3ee40b583f2 0x1c0c1938077010a 0x1bc40e890d0186 0x170434b80b50f16))) (q (q (w 0x190a05ac0af00df 0x183c3f0809f0096 0x309c27e88988097 0x1a5c05a875b0eba) (w 0xe9c05c409f8b82 0x18c13186d10b5a 0x8442640b58176 0x66405180b503f6)) (q (w 0x1b3c42f85d90bee 0x13fc36e86b90ae2 0x1b4205ac8450d8a 0x18c0e382630936) (w 0x2ec05a807f00f2 0x2b6c3d1857109fe 0x1b43d48b070f4e 0x1d943ce87a10e96)))) (q (q (q (w 0x1b7436286b9013e 0x1c047803d108a 0x18e07b811c807b 0x1b742ea81f90522) (w 0x2ee0fc8bd68173 0x3061f083f10701 0xf72066c3530239 0x30603b89490182)) (q (w 0x1a7405d84d50b95 0x1fc2c8849d0542 0x94428d806700f2 0x170434b80b9048e) (w 0x242068c0b903aa 0x17642fb8a9101ce 0x2c5437e409190be 0x28206ac0850fae))) (q (q (w 0xf4219805d01a2 0x2e72050c4d1011e 0x23c01e80a11632 0x19c26680c28143) (w 0x30e2e085d70306 0x15b437f80cb0199 0x127434e80bb099a 0x18c05c81d504a2)) (q (w 0x1a5c2c880510642 0x14603b81f90b82 0x2dc13081670095 0x1ec4d4828f0522) (w 0x1334613884d06ae 0x1443ec87d30ede 0x30c03f808500f2 0x170434b859103f2))))) (q (q (q (q (w 0x244025c6dd0baa 0x24097821280a3 0x8d45d08001014a 0x158c2b08233045e) (w 0x1f5c37e8b8507e2 0x14403b808501aa 0x2a1406940018096 0x22e4613890d06ae)) (q (w 0x1d5c3ad875d0ec6 0x1a5c35c80010e8e 0x1c05085c10dba 0x6047803d0b22) (w 0xc6419580210b85 0x664058856307c2 0x1a2432e85d90bee 0x2cd43b2879d10be))) (q (q (w 0x28ec3778b150f2e 0x263a5805d08be 0x15fc2b880470b1d 0x211431b879d051a) (w 0x1430a86dd0d72 0x33ca023c76503f6 0x8fc0108357038e 0x28c0238051909a)) (q (w 0x16442fb819900d2 0x217c2ec87a90eca 0x2c1c3d086dd0d72 0xfc404440478f46) (w 0x1ee03b8b350dde 0x1a5c00487a3008e 0x1e843a587a90b82 0x1344003803d0002)))) (q (q (q (w 0xc1c1474001811e 0x1e07b86dd0baa 0x2601581f9033e 0xf600089cd0002) (w 0x6a2004c0091399 0x13443b08041122a 0x10421981748083 0x25f4339404189a2)) (q (w 0x245414780f102ce 0x17543ab874712f2 0x7e442683350dba 0x11c04e80d2808f) (w 0x1d74613884d06ae 0x1b7434b85d50082 0x1d5c3ad81f90b82 0x67c015803d0e8e))) (q (q (w 0x51a000c08f0002 0xb64086403d86ae 0x2a440cc80ed0512 0x199c0fb823d0bee) (w 0x1b7435c885f0bb2 0x12742508cc48083 0x1754020824100f2 0x7cc2e086dd0bae)) (q (w 0x97c0f085cb0c02 0x1ffc3bf851b0002 0x8ec2fb40418eb6 0x225c2c6871f01ce) (w 0x1d6c2688041042e 0x13417b80268083 0x10602080ae804f 0x104026c00d07b1)))))) (q (q (q (q (q (w 0x302020c00b0002 0x2432047cb8d17aa 0x2e4193825110e2 0x97c2688a4f0182) (w 0x19c03c807f0002 0x1a242e086970a36 0x286005804110be 0x127425082510271)) (q (w 0x1dbc3e981e10b96 0x1754000825f0142 0x19c03c80850dba 0x3312050c51b0082) (w 0x30405440a581da 0x29443884f1064e 0x19c03f80790142 0x146c005800104be))) (q (q (w 0x1a5c42f868903f2 0x10436e85d50b82 0x1c7404a80128143 0x225c2c68709053a) (w 0xfc4294401389a2 0x1af407e409583ba 0x94414880f101c6 0x1dc04a87510f8e)) (q (w 0x1ba400982170c1e 0x2c000825f0b96 0x10436e85d503f2 0x4e05087570e8e) (w 0x94437484fd0165 0x3c2ca85cb0486 0x32a404588ed10de 0x1d1c3ab80130ec2)))) (q (q (q (w 0x2c000825f0142 0x2114362863703f2 0x13402086dd0baa 0x16a009c00b0002) (w 0x3f2020c8e9063a 0x1043cb84a50cf6 0x13c3cd872f142e 0x7ec14682d9026e)) (q (w 0x1e843ce876509a2 0x17dc0cc80b1017a 0x175c42f85d90a36 0x8f404740418b82) (w 0x1bbc3058041166a 0x412f81e10b96 0x1d2c3ce87650016 0x170434b885f0d12))) (q (q (w 0x1e6a020c0130f42 0x1dc59a89af1292 0x2b6c3a5825f0066 0x1e8400080410f52) (w 0x2c000804d0026 0x8f4052849c8027 0x27c0f080910067 0x1754005800104be)) (q (w 0x1d6c3ff877f0dba 0x49402240418026 0x4dc02982b0809b 0x66404884a1102e) (w 0x7842e580330bee 0x1ffc3ad80410b46 0x1764000825f0efe 0x1754422863710be))))) (q (q (q (q (w 0x13f456740338dba 0x1fc03c887109da 0x97c0f680a50186 0x1b742ea85c10d2e) (w 0x22e41e5404183f2 0x164402087470eae 0x2c000825f013e 0x7e400985c10d2e)) (q (w 0xf4c02240418066 0x9440108166808b 0x2134437828f0ce6 0x1d5c3ae8c931952) (w 0x168c02280a70e8e 0x7b401981f90082 0x1754005800104be 0x1ea019c0130dba))) (q (q (w 0x1063d185c10d2e 0x97c2c8828d00a1 0x2d2022c79d0eca 0x1143d3806d15b6) (w 0x17dc0cc80690146 0x217c2ec87a90082 0x1e743b286dd0d72 0x1e8c583874b0f42)) (q (w 0xa3401084f08083 0x66403480a3035e 0x1a5c42f85d90bee 0x11636e86b90b82) (w 0x8f411d867309e1 0x1042d181e1008a 0x1e843a58b070f46 0x1a5c01987650f3a)))) (q (q (q (w 0x97c00580130b82 0x7e4003400b8002 0x2a003c19f139a 0x26542c640098012) (w 0x4ec00780d70ec2 0x17541478935096e 0x7e418386dd0dd2 0xc00080090eb6)) (q (w 0xf2a004c00b0056 0x1d7445c81f9008e 0x1c3a387570eb6 0x97c00485c10d2e) (w 0x2c015819f0002 0x1e0058b550003 0x1c004c1330c61 0x3e45883388017))) (q (q (w 0xd1434580ad0445 0xf74193800f01fa 0x1dc37e83f11656 0x1344488825f0016) (w 0x19643eb87ff0efe 0x205a005c0070266 0x2e1400480d5036e 0x134402e88190016)) (q (w 0x3bc3814009800e 0x1fea005c6eb0df6 0x75c26a80ef1342 0xf6c193836d121a) (w 0x2c1f88b2b07ba 0x1dc527806300aa 0x217c33b851b00ce 0x26a407685c10d2e)))))))) (q (q (q (q (q (q (q (w 0x3bc22987dc8017 0x1f7c3e987150ede 0x39c07680fd0016 0x2403389a901ee) (w 0x146c00381330cb2 0x2ca4238400989a2 0x14dc08b836d0eaa 0x2e26880070266)) (q (w 0x183c03b80950dd1 0x2e3ad800b042e 0x5407e84a50115 0x14dc1b683930cf6) (w 0x24443078217112e 0x211431b84d1000e 0x217c33b800b0ea2 0x1102007c0090eb6))) (q (q (w 0x3c407540138156 0x4c019c7570e8e 0x4e3a8875b16ca 0x134401f88970949) (w 0xa2c12881ae8083 0x3f40208ca903c2 0x3c03e80830026 0x175404e800b0ea2)) (q (w 0x19bc33b86890d2e 0x7e442f85c10dba 0x1d1c3ab875b0ec6 0x1e6a004c0070012) (w 0x1dc59583db067e 0x176433b83f10332 0x196442f87970dde 0x4cc004874b0f52)))) (q (q (q (w 0x236c3f64009800e 0x113c252844b0706 0x3f40cc80770f86 0x4cc42f85d909a6) (w 0x4cc268819919a2 0x2442f85d9000e 0x243d280090ebe 0x134401f891a8013)) (q (w 0x3f40bf87c2801f 0x2400789a901ee 0x66466880070266 0x4cc007885f0bb2) (w 0x324a007c009000e 0x18dc3af805d12da 0x24268800f108a 0xf4276400980e6))) (q (q (w 0x1a5c3c3802f121a 0x2132007c1f90b82 0x1f643b78c27007a 0xd1400881148027) (w 0x19643eb88150dfa 0x12c037402f8266 0x176426980fd005e 0x1c004813310be)) (q (w 0x1e407e802f001e 0x19644d4819909a6 0x217c2ec80070266 0x9440b3402f8012) (w 0x183c06985790ae2 0xd5c36e86b9150a 0x1a5c61381f9109a 0x124324403d8b82))))) (q (q (q (q (w 0x17c1b2806b072e 0x84147403f87c2 0x1754069803d122a 0x1ae454287570e8e) (w 0x7e442683570dba 0xf62e08697184e 0xf7c5a8803f07b9 0xf2411d8522807f)) (q (w 0xf403b803f0ea2 0x17043b188b90d4a 0x7e43ae884d064e 0x24003802f0eb6) (w 0x123400c873c805f 0xdb4436868b08e2 0xf6c1ee89550022 0x1bf440a83f1068a))) (q (q (w 0x2132008c1330fae 0x134046403d8ce6 0x168c37f83f1014e 0xfc4375403f83f2) (w 0xc9c1ab83dd028e 0x1a5c01f8c27109a 0x4a01fc1f90b82 0xfc007401383f2)) (q (w 0x1dc03c80110026 0x26a432c819901fa 0x17fc42d813309a6 0x1b7434a885f0cee) (w 0x94401081ae801f 0x34c14f886f051e 0x17fc312809d03c2 0x309c1ab803d043a)))) (q (q (q (w 0x7e442686dd0d2a 0x1d6c3a387570eba 0x1c01785a3001e 0x1f6a004c0730012) (w 0x134c06f80fd0bfa 0x216c04280771352 0x324429400f8bfe 0x4e2b387f88023)) (q (w 0x3f43e18a530126 0x65403b84cf0022 0x866678009001e 0x27414f880b03c1) (w 0x189424e823d051e 0x65426781070bfe 0x281c04b87fa805f 0x23ec5f280250392))) (q (q (w 0x190449d81f5053e 0x2dc0a28135014a 0x18940998195005e 0x9626781070bfe) (w 0x216c4d484d30f99 0x74457b402f8bfe 0xbc01281d303aa 0x17fc312861100ee)) (q (w 0xf611e80a8804b 0xf201fc23d051d 0x240108107004a 0x242406e4021899e) (w 0x782008c011004b 0x8740d7809d100e 0x3cc07686250482 0x17fc30881830bee)))))) (q (q (q (q (q (w 0xc9c03a87068083 0x114c46e8820808b 0x1c8c02284f909fa 0x1040fa82870fb6) (w 0x4cc073885f0cba 0x442ff885b0332 0x133c2fb80f701fa 0x26c40640419036)) (q (w 0x1484027887104be 0xb441b185390a3e 0x8e427b83090a12 0x4cc01881f5050e) (w 0x19940a08a14808b 0xc5418b87d30d52 0x1284002887109b6 0x90404e821d02ce))) (q (q (w 0x10408385a3008a 0x18944228637099e 0x26ac35186dd0d72 0x18440c180f301da) (w 0x3dc2ff885b0332 0x21c40e40058bee 0x942fe404591e2 0x3dc07e8045000a)) (q (w 0x133c08385f701be 0x1600480210082 0x32a406740218ebe 0xc464984cf020e) (w 0x1cc0108009000a 0xc40d38c92800b 0x2c6c01b4021800a 0x86010875e804b)))) (q (q (q (w 0x12f441886370411 0x25a465340378336 0x1e2c4058bce8083 0xa7c14c82850d72) (w 0x146c2d180410dba 0x84004803709ca 0x22142b04037800a 0x2f0c3ea40418a82)) (q (w 0x229c4a38041001a 0x840048037010a 0x2c4c00285410062 0x3600480050a82) (w 0x25943fc8975088d 0x3f409988070e46 0x39c07b86590306 0x17fc2fb87db0c22))) (q (q (w 0xc60068021000a 0xd201bc25901f9 0xc201ac5f701ce 0xb2006c00d19a2) (w 0x32425280590086 0x9408887f8805b 0x3f400d803700ee 0x840048005005a)) (q (w 0x89c3e1401b801a 0x340108009000a 0x1f0c01040258036 0xfa016c01b001a) (w 0xc647d85ff0c4a 0x25b43fd81db193d 0xc342ff89a90c7e 0x9407e80f7005a))))) (q (q (q (q (w 0x14010800d0036 0x2a12002c0730012 0xb6434881e103e6 0x96401a80fc801b) (w 0x208c0db88208037 0x1d7c002801b0043 0xb63668036804b 0x15d2013c0270481)) (q (w 0x85c1fd82410512 0x285c5de895f0996 0x1b7435c85ff0c22 0x23ec4be8724806b) (w 0xd601a84470e4e 0xac402982470499 0x1ff4412810905b2 0x343fd403f901e))) (q (q (w 0x1f7a006c1b71016 0x4cc01a800d007e 0x184435c81990306 0x39c07985d90c7e) (w 0x17dc42f85ff0dba 0xb401b851b09ca 0x3601280050012 0x7a016c6cd0011)) (q (w 0x90c58980150a4e 0x263c32082d10e52 0x17fc31f829d0e3a 0xd6525858c803f) (w 0x1c2201fc5050dd2 0x7e282801f01ea 0x19bc00f8ab70ea9 0x11da00fc75310be)))) (q (q (q (w 0x1d4c54b801f007e 0x143b18025005a 0x1d82012c00d0012 0x1d8c012803f836e) (w 0x1292006c005001a 0x229c00485051496 0x3f407b801c804b 0xf40068cd1004a)) (q (w 0xcc00f401d801a 0x1f40168753152e 0x1d4442f86890106 0x1d7c00480050ec6) (w 0x1d8c01f800d003a 0x263a006c005003a 0x6a00ec5cb0532 0x6e002802119a2))) (q (q (w 0xa7c27284af0785 0x2114362885f0d12 0x17fc3088183104a 0x7242ae8cd2803f) (w 0x329c4c782d10e86 0x31a010c5ff0c7e 0x111a012c299050e 0x78416c87fb0042)) (q (w 0x1c0c0128ca705c2 0x60c40e880b0e4a 0x4cc07980e701da 0x17dc42f85d90332) (w 0x7c0db85ff0c22 0x2a4407e8a0315de 0x7e267885f0bb2 0x1f643ef80c50fb9))))))) (q (q (q (q (q (w 0x3b4079801f0fa6 0x17fc31286110bee 0x2bbc01e84cf15de 0x133c00280090036) (w 0x7e3af801b801a 0x7c010caef007d 0x1d8c00684cf0012 0x9a006c01b000a)) (q (w 0x132c1fd85750512 0x1e1c07e8011133e 0x3b407b80f30332 0x176430886b901be) (w 0x217c2ff86dd0bee 0x4401b401b8a36 0xc200dc01b099e 0x2400680c9083e))) (q (q (w 0x4c07e401f80ee 0x4cc0ca8949003e 0x3400d8077001e 0x29403240138012) (w 0x13ec1f081f50e6e 0x2fc347834711a2 0x217c2ec84630046 0x81a011c5ff0c4a)) (q (w 0x8c04c87f90102 0x3f40ca87870e02 0x4c2678011001e 0x208c00d807700fe) (w 0x3e0048005001a 0x2a6c53084470805 0x109406e87890996 0x267c30e826d07f6)))) (q (q (q (w 0x3f44bd834312ce 0x17dc06f80e701ee 0x24002800d001e 0x15c150801c8023) (w 0x110420287770ffa 0xc9c3f180fd149a 0x6540608949003e 0x1a2431f86b90266)) (q (w 0x17fc36e802f0cde 0x14006800f10be 0x1fc03c80770012 0x83c038400f8022) (w 0x382008ca0714ea 0x133c00880fd01ee 0x3e004800d001e 0xc4c50840118ebe))) (q (q (w 0x99c14d853d0d3e 0x20e42e986c70b56 0x1a143438497113e 0x1d8402d80d90e52) (w 0xe2c07285a111da 0x1d5c3a3800d09ca 0x3c00480050ec6 0x1b1a009c0110a36)) (q (w 0x2ca447687611952 0x34002800912ce 0x6e0098011001e 0xf042728b290751) (w 0x240028747001a 0x1d5400d87530a36 0x42006c00f0026 0x1d8c00684cf0042))))) (q (q (q (w 0x1cc0028009001e 0x260dc80058072 0x141454b8035099d 0x1e01c8006801b) (w 0x46a007c3f11321 0x1d7a008c003002a 0x4400340138012 0x3fc0304007896e)) (q (w 0x25f42cb87630aee 0x4401c89148023 0x2114362800d0ec2 0x1b1400840038006) (w 0x3c3b08ca9108a 0x2ccc25b8c390006 0xe400480050026 0x1400480070007))) (q (q (w 0x1d745888088800f 0xac000800b0032 0x19dc25b8039002e 0x1d6c36e869510be) (w 0x1c1f880090006 0x60028b330026 0x1d840148ca90021 0x211436280070002)) (q (w 0x1425b80130006 0x3b0012 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h23 h24 h32 h48 h55 h57 h59 h61 h95 h96 h97 h108 h112
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u88 := (R u24 Z1182 24)
  have u22 := (R u32 (R u24 (R u23 Z1184 23) 24) 32)
  have u20 := (R u32 (R u24 (R u23 Z1187 23) 24) 32)
  have u8 := (R u32 (R u24 (R u23 Z1190 23) 24) 32)
  have u56 := (R u32 (R u24 (R u23 Z1191 23) 24) 32)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4142,(R u1 Z8 1),(R u1 Z8 1)⟩,Z951,(R u57 Z2070 57),Z3495⟩,⟨Z318,Z1341,(R (R Z2326 u111 111) u125 125),Z3756⟩,⟨Z539,(R u32 (R u24 Z1617 24) 32),(R (R Z2670 u20 20) u56 56),(R (R Z3914 u8 8) u56 56)⟩,⟨Z717,Z1880,Z2981,Z4006⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4163 u56 56),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1048 u22 22),(R u34 Z2125 34),Z3577⟩,⟨(R Z400 u88 88),Z1404,Z2364,Z3801⟩,⟨Z565,(R u98 Z1739 98),(R (R Z2724 u55 55) u61 61),Z3935⟩,⟨(R u95 Z756 95),(R u34 Z1911 34),(R (R Z3119 u123 123) u128 128),Z4044⟩⟩,⟨⟨Z186,(R (R (R u23 Z1155 23) u31 31) u55 55),(R Z2196 u59 59),Z3620⟩,⟨(R u65 Z441 65),(R (R Z1469 u31 31) u61 61),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3849⟩,⟨Z628,Z1780,Z2781,(R Z3957 u56 56)⟩,⟨(R u48 (R u32 Z796 32) 48),Z1958,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4079⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1290 18),(R (R u108 Z2275 108) u112 112),Z3689⟩,⟨Z513,(R u32 Z1513 32),(R u98 (R u82 Z2586 82) 98),Z3885⟩,⟨Z652,(R u108 (R u98 Z1836 98) 108),(R (R (R Z2909 u88 88) u119 119) u128 128),Z3979⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),Z2011,Z3427,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4146 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z965 u87 87),(R u57 Z2080 57),Z3505⟩,⟨Z330,Z1355,(R u48 Z2331 48),Z3762⟩,⟨Z544,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2680,Z3919⟩,⟨Z721,Z1887,Z3010,(R Z4010 u56 56)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1070 u87 87),(R u98 Z2151 98),Z3589⟩,⟨(R Z404 u88 88),(R Z1418 u20 20),(R Z2377 u112 112),Z3810⟩,⟨(R u108 Z601 108),Z1751,Z2736,Z3940⟩,⟨(R u95 Z767 95),(R u34 Z1924 34),Z3196,Z4049⟩⟩,⟨⟨(R u1 Z206 1),(R u57 Z1242 57),(R (R Z2222 u111 111) u123 123),Z3639⟩,⟨(R u65 Z449 65),(R u95 Z1475 95),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3861⟩,⟨Z633,Z1792,Z2788,Z3962⟩,⟨Z814,Z1971,Z3321,Z4093⟩⟩,⟨⟨Z277,(R u18 Z1303 18),Z2285,Z3706⟩,⟨Z519,Z1533,Z2610,(R Z3897 u8 8)⟩,⟨Z657,(R u108 (R u98 Z1840 98) 108),(R u57 Z2921 57),Z3985⟩,⟨(R u82 Z906 82),Z2040,Z3445,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4152,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1011 82),Z2094,Z3543⟩,⟨Z341,(R (R Z1367 u31 31) u59 59),(R u48 Z2342 48),Z3773⟩,⟨Z550,(R u34 (R u1 Z1669 1) 34),Z2691,Z3924⟩,⟨Z725,Z1898,Z3071,Z4016⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1119 82),(R u108 (R u98 Z2158 98) 108),Z3596⟩,⟨(R u1 Z417 1),Z1429,(R u63 (R u48 Z2392 48) 63),Z3823⟩,⟨Z612,Z1764,(R Z2749 u119 119),Z3945⟩,⟨(R u32 Z780 32),(R u98 Z1938 98),(R (R Z3201 u61 61) u64 64),Z4055⟩⟩,⟨⟨(R u65 Z221 65),(R u57 Z1251 57),(R u108 Z2258 108),Z3651⟩,⟨Z486,Z1500,(R (R Z2538 u97 97) u121 121),Z3874⟩,⟨Z639,(R Z1796 u97 97),Z2795,Z3969⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1984 u55 55),Z3328,Z4104⟩⟩,⟨⟨Z293,(R u82 Z1319 82),(R Z2300 u61 61),Z3724⟩,⟨Z528,Z1545,(R (R Z2620 u55 55) u59 59),(R Z3902 u8 8)⟩,⟨Z664,Z1855,(R (R (R u57 Z2934 57) u59 59) u61 61),Z3994⟩,⟨(R u82 Z914 82),Z2047,Z3462,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4157,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u23 Z1037 23),(R (R Z2114 u97 97) u121 121),Z3561⟩,⟨(R Z352 u87 87),(R u32 Z1395 32),Z2354,Z3793⟩,⟨Z556,(R u34 (R Z1729 u2 2) 34),Z2699,Z3930⟩,⟨(R Z748 u31 31),(R Z1904 u97 97),(R (R (R Z3096 u44 44) u59 59) u64 64),Z4039⟩⟩,⟨⟨Z173,(R u24 (R u23 Z1130 23) 24),Z2170,Z3615⟩,⟨(R u1 Z424 1),Z1447,(R u63 Z2399 63),Z3837⟩,⟨Z621,Z1769,Z2753,Z3951⟩,⟨(R u48 (R u32 Z787 32) 48),(R u98 Z1948 98),(R (R Z3226 u125 125) u128 128),Z4060⟩⟩,⟨⟨(R u65 Z232 65),(R Z1283 u121 121),(R (R u108 Z2270 108) u112 112),Z3680⟩,⟨Z498,Z1506,(R u34 (R u18 Z2560 18) 34),Z3881⟩,⟨Z646,(R u34 Z1811 34),Z2805,Z3974⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2006 u111 111),Z3337,Z4109⟩⟩,⟨⟨(R u23 Z314 23),(R u82 Z1331 82),Z2320,Z3743⟩,⟨Z532,(R u127 (R u95 Z1592 95) 127),(R (R Z2645 u119 119) u123 123),(R Z3908 u8 8)⟩,⟨Z695,Z1872,(R u57 Z2966 57),Z3998⟩,⟨(R u23 Z935 23),(R Z2062 u112 112),Z3488,(R Z4129 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4143,(R u1 Z12 1),(R u1 Z12 1)⟩,Z952,(R u57 Z2074 57),Z3496⟩,⟨(R u23 Z319 23),Z1343,(R (R Z2328 u111 111) u125 125),Z3758⟩,⟨Z541,(R u32 Z1618 32),(R (R Z2673 u20 20) u56 56),(R Z3916 u8 8)⟩,⟨Z718,Z1881,Z2991,Z4007⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4164 u56 56),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1057,(R u34 Z2134 34),Z3578⟩,⟨Z401,(R u32 Z1406 32),Z2365,Z3803⟩,⟨(R Z588 u44 44),(R u98 Z1742 98),(R (R Z2726 u55 55) u61 61),(R Z3936 u56 56)⟩,⟨(R u95 Z758 95),(R u34 Z1916 34),Z3177,Z4045⟩⟩,⟨⟨(R Z191 u66 66),Z1235,(R u108 Z2198 108),Z3632⟩,⟨(R u65 Z443 65),(R (R Z1470 u31 31) u61 61),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3854⟩,⟨Z630,Z1789,Z2782,Z3959⟩,⟨Z804,Z1959,Z3317,Z4081⟩⟩,⟨⟨Z244,(R u18 Z1293 18),Z2276,Z3692⟩,⟨Z515,(R u32 Z1516 32),(R u98 (R u82 Z2587 82) 98),Z3886⟩,⟨Z653,(R u98 Z1837 98),(R (R (R Z2910 u88 88) u119 119) u128 128),Z3980⟩,⟨(R u82 Z901 82),(R u48 Z2013 48),Z3428,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4149,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z966 u87 87),(R u57 Z2083 57),Z3517⟩,⟨Z331,(R (R Z1363 u31 31) u59 59),(R u48 Z2332 48),Z3763⟩,⟨Z545,(R u34 (R u1 Z1663 1) 34),Z2681,Z3920⟩,⟨Z722,Z1892,(R Z3013 u121 121),Z4013⟩⟩,⟨⟨(R u65 Z126 65),(R Z1075 u87 87),(R u98 Z2152 98),Z3591⟩,⟨(R Z405 u88 88),Z1423,(R u63 (R u48 Z2385 48) 63),Z3813⟩,⟨(R u108 Z606 108),Z1752,Z2745,Z3941⟩,⟨(R Z772 u111 111),(R u98 Z1932 98),(R (R Z3198 u61 61) u64 64),Z4051⟩⟩,⟨⟨(R u1 Z207 1),(R u57 Z1245 57),(R u108 Z2252 108),Z3641⟩,⟨(R u65 Z450 65),(R u95 Z1476 95),Z2488,Z3866⟩,⟨Z634,(R Z1793 u97 97),Z2789,Z3964⟩,⟨(R (R Z826 u96 96) u112 112),(R Z1979 u55 55),Z3323,(R Z4095 u56 56)⟩⟩,⟨⟨Z287,(R u18 Z1305 18),Z2294,Z3716⟩,⟨Z522,Z1534,(R (R Z2615 u55 55) u59 59),(R Z3898 u8 8)⟩,⟨Z658,(R u98 Z1841 98),(R u57 Z2922 57),Z3986⟩,⟨(R u82 Z907 82),Z2041,Z3447,(R Z4120 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4153,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1012 82),Z2097,Z3553⟩,⟨Z344,(R u95 Z1372 95),(R u48 Z2343 48),Z3774⟩,⟨Z551,(R u34 Z1719 34),Z2692,Z3926⟩,⟨Z729,(R Z1900 u97 97),(R (R (R Z3092 u44 44) u59 59) u64 64),Z4034⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1120 82),(R u98 Z2160 98),Z3602⟩,⟨(R u1 Z420 1),Z1430,(R u63 Z2394 63),Z3830⟩,⟨Z618,Z1765,(R (R Z2750 u119 119) u125 125),Z3947⟩,⟨(R u48 Z781 48),(R u98 Z1942 98),Z3223,Z4057⟩⟩,⟨⟨(R u65 Z225 65),(R u57 Z1254 57),(R u108 Z2259 108),Z3665⟩,⟨Z491,(R u32 Z1501 32),(R (R Z2539 u97 97) u121 121),Z3875⟩,⟨Z640,Z1799,Z2799,Z3970⟩,⟨(R u18 (R u1 Z836 1) 18),Z1985,Z3331,Z4106⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1323 82),(R Z2302 u61 61),Z3733⟩,⟨Z529,Z1546,Z2624,(R Z3904 u8 8)⟩,⟨Z665,Z1866,(R (R (R u57 Z2935 57) u59 59) u61 61),Z3995⟩,⟨(R u82 (R Z916 u66 66) 82),Z2053,Z3463,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4158 u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u23 Z1038 23),(R (R Z2115 u97 97) u121 121),Z3572⟩,⟨Z380,Z1398,Z2361,Z3794⟩,⟨Z557,(R u98 Z1735 98),Z2700,Z3932⟩,⟨(R Z749 u31 31),Z1905,(R u108 Z3111 108),Z4040⟩⟩,⟨⟨Z175,(R u24 (R u23 Z1132 23) 24),(R (R Z2191 u44 44) u59 59),Z3616⟩,⟨(R u1 Z426 1),Z1452,(R u63 Z2401 63),Z3840⟩,⟨Z622,Z1777,Z2761,Z3953⟩,⟨(R u32 Z789 32),(R u98 Z1949 98),(R (R Z3227 u125 125) u128 128),(R Z4061 u56 56)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1285 u121 121),(R (R u108 Z2271 108) u112 112),Z3684⟩,⟨(R Z509 u66 66),Z1507,(R u34 (R u18 Z2561 18) 34),Z3882⟩,⟨Z648,(R u98 Z1826 98),(R (R Z2906 u119 119) u128 128),Z3975⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2008 u111 111) u119 119),Z3339,(R Z4110 u56 56)⟩⟩,⟨⟨Z315,(R u82 Z1332 82),(R (R Z2323 u111 111) u125 125),Z3745⟩,⟨Z533,(R u127 (R u95 Z1595 95) 127),(R (R Z2646 u119 119) u123 123),(R Z3910 u8 8)⟩,⟨Z702,Z1874,(R u57 Z2968 57),Z4003⟩,⟨(R u23 Z936 23),Z2064,Z3489,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4144,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z963,(R u57 Z2076 57),Z3498⟩,⟨(R u23 Z320 23),Z1344,Z2329,Z3759⟩,⟨Z542,(R u32 (R u24 Z1620 24) 32),Z2678,(R Z3917 u8 8)⟩,⟨Z719,Z1882,Z3003,Z4008⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4167,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1058,(R u108 (R u98 Z2145 98) 108),Z3579⟩,⟨(R Z402 u88 88),(R u32 Z1407 32),Z2374,Z3806⟩,⟨(R Z590 u44 44),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2732,Z3938⟩,⟨(R u95 Z762 95),(R u34 Z1917 34),Z3194,(R Z4046 u56 56)⟩⟩,⟨⟨Z194,Z1236,(R u108 Z2205 108),Z3635⟩,⟨(R u65 Z446 65),(R (R Z1471 u31 31) u61 61),(R (R u48 Z2459 48) u64 64),Z3858⟩,⟨Z631,Z1790,Z2783,Z3960⟩,⟨Z805,Z1962,Z3318,Z4083⟩⟩,⟨⟨Z275,(R u18 Z1297 18),Z2281,Z3703⟩,⟨Z517,(R Z1525 u22 22),Z2594,(R Z3895 u8 8)⟩,⟨Z654,(R u98 Z1838 98),(R (R Z2911 u88 88) u128 128),Z3983⟩,⟨(R u82 Z902 82),(R u48 Z2016 48),Z3437,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4150,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z998 82),Z2086,Z3524⟩,⟨Z333,(R (R Z1364 u31 31) u59 59),(R u48 Z2333 48),Z3764⟩,⟨Z546,(R u34 (R u1 Z1666 1) 34),Z2682,Z3921⟩,⟨Z723,Z1893,(R Z3015 u121 121),Z4014⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1107 82),(R u108 (R u98 Z2154 98) 108),Z3594⟩,⟨Z406,Z1424,(R u63 (R u48 Z2388 48) 63),Z3816⟩,⟨(R u108 Z607 108),Z1754,(R (R Z2747 u119 119) u125 125),Z3942⟩,⟨Z777,(R u98 Z1936 98),(R (R Z3199 u61 61) u64 64),Z4053⟩⟩,⟨⟨(R u1 Z211 1),Z1247,(R u108 Z2253 108),Z3642⟩,⟨(R u65 Z452 65),(R u95 Z1487 95),(R u57 Z2499 57),Z3868⟩,⟨Z637,(R Z1794 u97 97),Z2793,Z3965⟩,⟨(R (R Z828 u96 96) u112 112),(R Z1982 u55 55),Z3325,Z4101⟩⟩,⟨⟨Z288,(R u18 Z1306 18),(R Z2297 u61 61),Z3719⟩,⟨Z524,Z1535,(R (R Z2616 u55 55) u59 59),(R Z3899 u8 8)⟩,⟨Z659,Z1852,(R u57 Z2932 57),Z3991⟩,⟨(R u82 Z910 82),Z2043,Z3452,Z4122⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4154 u56 56),Z88,Z88⟩,(R Z1021 u88 88),Z2103,Z3559⟩,⟨(R Z347 u87 87),(R Z1391 u123 123),(R u48 Z2344 48),Z3787⟩,⟨Z554,(R u34 Z1724 34),Z2696,Z3928⟩,⟨Z735,(R Z1901 u97 97),(R (R Z3093 u59 59) u64 64),Z4036⟩⟩,⟨⟨Z139,(R u82 Z1121 82),(R u98 Z2161 98),Z3613⟩,⟨(R u1 Z421 1),Z1436,(R u63 Z2396 63),Z3833⟩,⟨Z619,Z1766,(R Z2751 u125 125),Z3949⟩,⟨(R u32 Z783 32),(R u98 Z1943 98),(R (R Z3224 u125 125) u128 128),Z4058⟩⟩,⟨⟨(R u65 Z227 65),Z1256,(R u108 Z2265 108),Z3668⟩,⟨Z492,(R u32 Z1503 32),(R u34 (R u18 Z2551 18) 34),Z3876⟩,⟨Z643,(R u34 Z1800 34),Z2802,Z3971⟩,⟨(R u18 (R u1 Z838 1) 18),Z1997,Z3333,Z4107⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1325 82),Z2307,Z3735⟩,⟨Z530,(R Z1547 u96 96),(R (R Z2641 u119 119) u123 123),(R Z3906 u8 8)⟩,⟨Z670,Z1867,(R (R (R u57 Z2938 57) u59 59) u61 61),Z3996⟩,⟨Z917,Z2056,Z3465,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4160,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u23 Z1039 23),Z2117,Z3574⟩,⟨Z383,(R u32 Z1400 32),Z2362,Z3799⟩,⟨Z558,(R u98 Z1736 98),(R (R Z2721 u55 55) u61 61),Z3933⟩,⟨(R Z750 u31 31),(R u34 Z1906 34),(R u108 Z3113 108),Z4042⟩⟩,⟨⟨Z184,(R u24 (R u23 Z1135 23) 24),(R (R Z2193 u44 44) u59 59),Z3618⟩,⟨(R u65 Z437 65),Z1453,(R u63 Z2402 63),Z3841⟩,⟨Z624,Z1778,(R (R Z2776 u22 22) u56 56),Z3955⟩,⟨(R u48 Z790 48),(R u98 Z1950 98),(R Z3228 u125 125),Z4063⟩⟩,⟨⟨(R u65 Z237 65),(R Z1286 u121 121),(R (R u108 Z2272 108) u112 112),Z3686⟩,⟨(R Z510 u66 66),Z1510,(R u98 (R u82 Z2577 82) 98),Z3883⟩,⟨Z650,(R u108 (R u98 Z1827 98) 108),(R (R (R Z2907 u88 88) u119 119) u128 128),Z3976⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2009 u111 111) u119 119),Z3341,Z4112⟩⟩,⟨⟨(R u23 Z316 23),(R u82 Z1334 82),(R Z2324 u111 111),Z3746⟩,⟨Z534,(R u127 (R u95 Z1598 95) 127),Z2647,(R Z3912 u8 8)⟩,⟨Z705,Z1875,(R u57 Z2969 57),Z4004⟩,⟨Z937,Z2065,Z3491,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4145 u56 56),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z964 u87 87),Z2077,Z3500⟩,⟨Z328,Z1349,(R u48 Z2330 48),Z3760⟩,⟨Z543,(R u32 (R u24 Z1623 24) 32),Z2679,Z3918⟩,⟨Z720,Z1886,Z3004,(R Z4009 u56 56)⟩⟩,⟨⟨(R u65 Z118 65),Z1069,(R u98 Z2148 98),Z3582⟩,⟨(R Z403 u88 88),(R u32 Z1413 32),Z2375,Z3809⟩,⟨(R u108 Z600 108),Z1746,Z2733,Z3939⟩,⟨(R u95 Z764 95),(R u34 Z1922 34),Z3195,Z4048⟩⟩,⟨⟨(R u1 Z205 1),(R u57 Z1239 57),Z2211,Z3637⟩,⟨(R u65 Z447 65),(R (R Z1473 u31 31) u61 61),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3860⟩,⟨Z632,Z1791,Z2787,Z3961⟩,⟨Z808,Z1965,Z3319,Z4091⟩⟩,⟨⟨Z276,(R u18 Z1299 18),Z2283,Z3704⟩,⟨Z518,Z1532,Z2598,(R Z3896 u8 8)⟩,⟨Z656,(R u108 (R u98 Z1839 98) 108),(R u57 Z2920 57),Z3984⟩,⟨(R u82 Z903 82),(R (R Z2034 u8 8) u56 56),Z3441,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4151,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1000 82),Z2091,Z3540⟩,⟨Z335,(R (R Z1366 u31 31) u59 59),(R u48 Z2341 48),Z3765⟩,⟨Z548,(R u34 (R u1 Z1668 1) 34),Z2690,Z3923⟩,⟨Z724,Z1894,(R Z3016 u121 121),Z4015⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1109 82),(R u108 (R u98 Z2157 98) 108),Z3595⟩,⟨(R u1 Z411 1),Z1428,(R u63 (R u48 Z2390 48) 63),Z3817⟩,⟨(R u108 Z609 108),Z1763,(R (R Z2748 u119 119) u125 125),Z3944⟩,⟨Z778,(R u98 Z1937 98),(R (R Z3200 u61 61) u64 64),Z4054⟩⟩,⟨⟨(R u1 Z212 1),(R u57 Z1248 57),(R u108 Z2257 108),Z3644⟩,⟨Z455,(R Z1498 u125 125),Z2511,Z3873⟩,⟨Z638,(R Z1795 u97 97),Z2794,Z3967⟩,⟨Z830,(R Z1983 u55 55),Z3327,Z4103⟩⟩,⟨⟨Z289,(R u82 Z1316 82),(R Z2299 u61 61),Z3722⟩,⟨Z525,Z1536,(R (R Z2619 u55 55) u59 59),(R Z3901 u8 8)⟩,⟨Z663,Z1854,(R (R (R u57 Z2933 57) u59 59) u61 61),Z3993⟩,⟨(R u82 Z912 82),Z2044,Z3460,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4156,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1023,(R (R Z2111 u97 97) u121 121),Z3560⟩,⟨(R Z349 u87 87),Z1394,(R u48 Z2345 48),Z3789⟩,⟨Z555,(R u34 Z1726 34),Z2697,Z3929⟩,⟨(R Z747 u31 31),(R Z1903 u97 97),(R (R (R Z3094 u44 44) u59 59) u64 64),Z4038⟩⟩,⟨⟨Z172,(R Z1126 u88 88),(R u98 Z2163 98),Z3614⟩,⟨(R u1 Z423 1),Z1440,(R u63 Z2398 63),Z3835⟩,⟨Z620,Z1768,(R (R Z2752 u119 119) u125 125),Z3950⟩,⟨(R u48 Z784 48),(R u98 Z1944 98),(R (R Z3225 u125 125) u128 128),Z4059⟩⟩,⟨⟨(R u65 Z231 65),Z1264,(R u108 Z2269 108),Z3670⟩,⟨Z497,(R u32 Z1504 32),(R u34 (R u18 Z2557 18) 34),Z3880⟩,⟨Z645,(R u34 Z1802 34),Z2804,Z3973⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2005 u111 111) u119 119),Z3335,Z4108⟩⟩,⟨⟨Z300,(R u82 Z1329 82),Z2311,Z3739⟩,⟨Z531,(R Z1548 u96 96),(R (R Z2642 u119 119) u123 123),(R Z3907 u8 8)⟩,⟨Z671,Z1868,Z2965,Z3997⟩,⟨(R u23 Z934 23),(R Z2061 u112 112),Z3467,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4161,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1043,(R u34 Z2122 34),Z3575⟩,⟨Z386,(R u32 Z1401 32),Z2363,Z3800⟩,⟨Z562,(R u98 Z1737 98),(R (R Z2722 u55 55) u61 61),Z3934⟩,⟨(R u95 Z753 95),(R u34 Z1910 34),(R u108 Z3117 108),Z4043⟩⟩,⟨⟨Z185,(R u23 Z1141 23),(R (R Z2195 u44 44) u59 59),Z3619⟩,⟨(R u65 Z440 65),Z1464,(R u48 Z2450 48),Z3847⟩,⟨Z626,Z1779,(R (R Z2779 u22 22) u56 56),Z3956⟩,⟨(R u48 (R u32 Z793 32) 48),Z1955,(R Z3229 u128 128),Z4064⟩⟩,⟨⟨(R u65 Z238 65),Z1288,(R (R u108 Z2274 108) u112 112),Z3688⟩,⟨Z512,(R u32 Z1512 32),(R u98 (R u82 Z2583 82) 98),Z3884⟩,⟨Z651,(R u98 Z1828 98),(R (R Z2908 u88 88) u119 119),(R Z3977 u56 56)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2010 u111 111) u119 119),Z3424,Z4113⟩⟩,⟨⟨(R u23 Z317 23),Z1337,(R (R Z2325 u111 111) u125 125),Z3749⟩,⟨Z536,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2655,(R Z3913 u8 8)⟩,⟨Z707,Z1877,(R u57 Z2972 57),Z4005⟩,⟨(R Z941 u20 20),(R u57 Z2067 57),Z3493,Z4141⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
