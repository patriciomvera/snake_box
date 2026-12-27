import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2577069 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (lf 1368227) (lf 139101174472861) (lf 1859683)) (node (node (lf 1171471) (lf 10201096216) (lf 1171471) (lf 1171471)) (lf 7315234859) (lf 8560262142083443769480) (lf 68727060930605)) (node (node (lf 99516339658901) (lf 15436374118) (lf 99516339658901) (lf 99516339658901)) (lf 8855301943827497287824) (lf 14430150867) (lf 136905641320629)) (node (node (lf 102815008776331) (lf 16107724912) (lf 102815008776331) (lf 102815008776331)) (lf 66524816023593) (lf 123709622395033) (lf 3383707))) (node (node (node (lf 1543626759) (lf 3309933) (lf 1543626759) (lf 1543626759)) (lf 30239724199943) (lf 106115490054320) (lf 1612345848116068390)) (node (node (lf 113810124955787) (lf 102265050841116) (lf 113810124955787) (lf 113810124955787)) (lf 26941189349415) (lf 14832738507) (lf 16175194319)) (node (node (lf 100615582834835) (lf 136351119769646) (lf 100615582834835) (lf 100615582834835)) (lf 102816619585683) (lf 14832804051) (lf 13872496542763149099064)) (node (node (lf 14832345237) (lf 15369683030) (lf 14832345237) (lf 14832345237)) (lf 136901614280857) (lf 14161633435) (lf 3178789))) (node (node (node (lf 84122371432583) (lf 3219847) (lf 84122371432583) (lf 84122371432583)) (lf 8486322021408760414342) (lf 1745101) (lf 66527500755017)) (node (node (lf 9731956873) (lf 95668115193886) (lf 9731956873) (lf 9731956873)) (lf 1071952929991475342) (lf 8781650092566125265038) (lf 132507057856721)) (node (node (lf 7895918115861830975622) (lf 12482797626) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12148170901) (lf 122610110881943) (lf 2072701)) (node (node (lf 122606218043535) (lf 16644874360) (lf 122606218043535) (lf 122606218043535)) (lf 11584825526706189451290) (lf 15101304989) (lf 3359031))) (node (node (node (lf 13624254603) (lf 13825605648) (lf 13624254603) (lf 13624254603)) (lf 1400875) (lf 7896134315035445444742) (lf 16040960203)) (node (node (lf 3422773267) (lf 12214255651) (lf 3422773267) (lf 3422773267)) (lf 106114751783081) (lf 132505178595473) (lf 134706483716275)) (node (node (lf 7969822186296669536392) (lf 123158187999296) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 100617327796375) (lf 66526426865689) (lf 1139544861982818492)) (node (lf 15101075613) (lf 68723839311925) (lf 14967038159) (lf 3178821)))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (lf 10773348927599370633250) (lf 9298010295745849426076) (lf 827491)) (node (node (lf 25840603750411) (lf 123155503644696) (lf 25840603750411) (lf 25840603750411)) (lf 7315365933) (lf 1679563) (lf 16175177933)) (node (node (lf 954862087519248530) (lf 16643981347) (lf 954862087519248530) (lf 954862087519248530)) (lf 63225610018867) (lf 133604958691475) (lf 139104933028053)) (node (node (lf 12550627467) (lf 16912449603) (lf 12550627467) (lf 12550627467)) (lf 94300641436780481642561560) (lf 9150593986187843240088) (lf 3424537))) (node (node (node (lf 4765048839) (lf 3457393) (lf 4765048839) (lf 4765048839)) (lf 96218610196615) (lf 811075) (lf 128108608643239)) (node (node (lf 113811198697607) (lf 13825703964) (lf 113811198697607) (lf 113811198697607)) (lf 1360113478899417126) (lf 15906513101) (lf 1958063)) (node (node (lf 118208171548823) (lf 13087719478) (lf 118208171548823) (lf 118208171548823)) (lf 6863008549520194945170) (lf 14564368533) (lf 136905641107641)) (node (node (lf 1302559) (lf 136353804124246) (lf 1302559) (lf 1302559)) (lf 136901614182553) (lf 120960373571738) (lf 3309861))) (node (node (node (lf 110511187435657) (lf 3383707) (lf 110511187435657) (lf 110511187435657)) (lf 3288670217) (lf 1630279) (lf 132506789404841)) (node (node (lf 97316510998665) (lf 13087522846) (lf 97316510998665) (lf 97316510998665)) (lf 62125695688749) (lf 53331750395921) (lf 1085498367919587536)) (node (node (lf 7896026205551422750854) (lf 123157785346106) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12685058197) (lf 999917878962176198) (lf 8389500989)) (node (node (lf 12953313437) (lf 133056342933606) (lf 12953313437) (lf 12953313437)) (lf 102816351084699) (lf 14832738461) (lf 3522871))) (node (node (node (lf 11476885643) (lf 126453501706256) (lf 11476885643) (lf 11476885643)) (lf 96218878664843) (lf 1646665) (lf 15906463915)) (node (node (lf 10403094675) (lf 12885426211) (lf 10403094675) (lf 10403094675)) (lf 132504104607919) (lf 132506252353737) (lf 134156727894194)) (node (node (lf 32437673631771) (lf 131954281152576) (lf 32437673631771) (lf 32437673631771)) (lf 828762948696850582) (lf 136903762043093) (lf 3187075)) (node (lf 15101075601) (lf 106115557187757) (lf 53332555800657) (lf 3293509)))) (node (node (node (node (lf 1335435) (lf 3260771) (lf 1335435) (lf 1335435)) (lf 1417385) (lf 1441187618913452080) (lf 1876195)) (node (node (lf 113809185431691) (lf 131951596797976) (lf 113809185431691) (lf 113809185431691)) (lf 15906218155) (lf 13893197963) (lf 15906480301)) (node (node (lf 30238650343447) (lf 100067235512366) (lf 30238650343447) (lf 30238650343447)) (lf 92487031301390908245950482) (lf 16309182611) (lf 9150688575524852891828)) (node (node (lf 51129237069837) (lf 1687653) (lf 51129237069837) (lf 51129237069837)) (lf 106115288719529) (lf 14967087307) (lf 3326235))) (node (node (node (lf 11208351879) (lf 3309941) (lf 11208351879) (lf 11208351879)) (lf 127004935774343) (lf 1859779) (lf 1071984270166999238)) (node (node (lf 7600842263877932630150) (lf 15369207836) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 97318524510375) (lf 15906480269) (lf 1974385)) (node (node (lf 100615985488019) (lf 12214640694) (lf 100615985488019) (lf 100615985488019)) (lf 3825639475) (lf 1761367) (lf 136905573990584)) (node (node (lf 157232243359758) (lf 131956428636256) (lf 157232243359758) (lf 157232243359758)) (lf 9150449853405299277976) (lf 53332555767837) (lf 3359023))) (node (node (node (lf 900812294652502150) (lf 9663963152) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637749927) (lf 127007486189767) (lf 136905372803241)) (node (node (lf 14027202705) (lf 10604027934) (lf 14027202705) (lf 14027202705)) (lf 62126769446959) (lf 62128917192721) (lf 1085497268139327664)) (node (node (lf 10268893333) (lf 131953878499386) (lf 10268893333) (lf 10268893333)) (lf 1499191) (lf 999917328870719638) (lf 139104664527069)) (node (node (lf 15100797081) (lf 136355548954736) (lf 15100797081) (lf 15100797081)) (lf 103366643761306) (lf 139103053652125) (lf 3391803))) (node (node (node (lf 86321394720907) (lf 138548129792016) (lf 86321394720907) (lf 86321394720907)) (lf 11611234443) (lf 14027399367) (lf 15235375275)) (node (node (lf 12013723795) (lf 1597603) (lf 12013723795) (lf 12013723795)) (lf 132503030833297) (lf 8855446076609906966728) (lf 2007157)) (node (node (lf 102815008792731) (lf 1687619) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558581) (lf 123709622509721) (lf 3285391)) (node (lf 1008911880251736208) (lf 139100906021045) (lf 193520556769360) (lf 3162451)))) (node (node (node (node (lf 873787397950750854) (lf 3457383) (lf 873787397950750854) (lf 873787397950750854)) (lf 1876141) (lf 106115557171377) (lf 1892455)) (node (node (lf 96217938927759) (lf 86871887822876) (lf 96217938927759) (lf 96217938927759)) (lf 15906349229) (lf 6241787981) (lf 139104127393965)) (node (node (lf 47830836371475) (lf 117659421818926) (lf 47830836371475) (lf 47830836371475)) (lf 133602945179827) (lf 7852499029) (lf 66527500640313)) (node (node (lf 14832345243) (lf 16242032754) (lf 14832345243) (lf 14832345243)) (lf 136901614297257) (lf 14832722075) (lf 3440927))) (node (node (node (lf 13356032135) (lf 3424633) (lf 13356032135) (lf 13356032135)) (lf 127005875298439) (lf 1745091) (lf 1071984270166769830)) (node (node (lf 44531361898505) (lf 136349911810076) (lf 44531361898505) (lf 44531361898505)) (lf 1071953480082866342) (lf 8781650092566125297862) (lf 1657386792527921232)) (node (node (lf 118208171532423) (lf 133053121708086) (lf 118208171532423) (lf 118208171532423)) (lf 7852204085) (lf 1540278906820018198) (lf 1024115)) (node (node (lf 10671579279) (lf 15436914790) (lf 10671579279) (lf 10671579279)) (lf 4094124059) (lf 12839492372788570325020) (lf 3522863))) (node (node (node (lf 2885902347) (lf 102264245534736) (lf 2885902347) (lf 2885902347)) (lf 12416524425) (lf 127008023109831) (lf 8855486620552901755048)) (node (node (lf 5570207763) (lf 133051511095326) (lf 5570207763) (lf 5570207763)) (lf 62126769446929) (lf 123709085573321) (lf 7852679219)) (node (node (lf 12416393365) (lf 12885450816) (lf 12416393365) (lf 12416393365)) (lf 1396146124410372118) (lf 66526963769431) (lf 139104597410012)) (node (node (lf 10537345169) (lf 138555109113976) (lf 10537345169) (lf 10537345169)) (lf 35738222026797) (lf 15101321423) (lf 3473729))) (node (node (node (lf 112711552868493) (lf 10939990040) (lf 112711552868493) (lf 112711552868493)) (lf 12550758539) (lf 15638077641) (lf 129757540335786)) (node (node (lf 14161436819) (lf 15033172003) (lf 14161436819) (lf 14161436819)) (lf 132504104607889) (lf 8855446076609906933904) (lf 68727597867061)) (node (node (lf 10537361547) (lf 15033983072) (lf 10537361547) (lf 10537361547)) (lf 66524816023607) (lf 136904298930389) (lf 3449251)) (node (lf 319523) (lf 106115557138589) (lf 123709890961617) (lf 3424599))))) (node (node (node (node (node (lf 286739) (lf 3375457) (lf 286739) (lf 286739)) (lf 1400995) (lf 139100905971869) (lf 13060808269526108487714)) (node (node (lf 17043571204107) (lf 13087473688) (lf 17043571204107) (lf 17043571204107)) (lf 4094042157) (lf 13893214411) (lf 13429734148748914294828)) (node (node (lf 117108525703317) (lf 16107462768) (lf 117108525703317) (lf 117108525703317)) (lf 8855301943827363070096) (lf 133605092925651) (lf 139104664576213)) (node (node (lf 10671579275) (lf 16241279043) (lf 10671579275) (lf 10671579275)) (lf 66524816023577) (lf 136904298930329) (lf 3211529))) (node (node (node (lf 2617368583) (lf 3285391) (lf 2617368583) (lf 2617368583)) (lf 56628540203047) (lf 1597507) (lf 1612345298024710182)) (node (node (lf 113811198697611) (lf 105563585773596) (lf 113811198697611) (lf 113811198697611)) (lf 26941189316623) (lf 15906480331) (lf 16175194287)) (node (node (lf 118207768879251) (lf 102266795671606) (lf 118207768879251) (lf 118207768879251)) (lf 133603213631667) (lf 16443416787) (lf 1693419987324829752)) (node (node (lf 14832607389) (lf 126458199326806) (lf 14832607389) (lf 14832607389)) (lf 106115288604825) (lf 122060556353738) (lf 3195173))) (node (node (node (lf 110510650499207) (lf 3277179) (lf 110510650499207) (lf 110510650499207)) (lf 1384489) (lf 1876173) (lf 66528037642281)) (node (node (lf 114908697059465) (lf 100066161770526) (lf 114908697059465) (lf 114908697059465)) (lf 1450033) (lf 8781650092016033906830) (lf 132507057856689)) (node (node (lf 7896026205551489900690) (lf 13087752250) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 16443154611) (lf 119311441649815) (lf 8389566557)) (node (node (lf 999886538786652302) (lf 16912449637) (lf 999886538786652302) (lf 999886538786652302)) (lf 103916399648939) (lf 16980353237) (lf 3424567))) (node (node (node (lf 10403045515) (lf 123154966773776) (lf 10403045515) (lf 10403045515)) (lf 32438747504683) (lf 8486430125394151096454) (lf 16040960171)) (node (node (lf 5570256915) (lf 12215148598) (lf 5570256915) (lf 5570256915)) (lf 97318524493969) (lf 132506252353741) (lf 134706483585203)) (node (node (lf 1269787) (lf 12885729344) (lf 1269787) (lf 1269787)) (lf 828762948696850582) (lf 66526963769417) (lf 1958111)) (node (lf 12953264273) (lf 35738221912093) (lf 14967038111) (lf 3195205)))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (lf 1384611) (lf 9298023808193998979228) (lf 860261)) (node (node (lf 25840603750407) (lf 10201374744) (lf 25840603750407) (lf 25840603750407)) (lf 11879686315) (lf 13758980235) (lf 16175177901)) (node (node (lf 954862087519273109) (lf 16644333688) (lf 954862087519273109) (lf 954862087519273109)) (lf 32439284424723) (lf 16309215443) (lf 139104933028021)) (node (node (lf 6862900449933387776138) (lf 16913031292) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 106115288719541) (lf 9150593986187843141784) (lf 3490073))) (node (node (node (lf 9597689991) (lf 3482023) (lf 9597689991) (lf 9597689991)) (lf 127005338443943) (lf 1630403) (lf 131407277777095)) (node (node (lf 113811198828687) (lf 117658213859356) (lf 113811198828687) (lf 113811198828687)) (lf 1360113478899417102) (lf 14027432077) (lf 16040911055)) (node (node (lf 100615582834823) (lf 13825916982) (lf 100615582834823) (lf 100615582834823)) (lf 8929043885775664726162) (lf 16443482325) (lf 136904835801273)) (node (node (lf 17044242358287) (lf 138552827412566) (lf 17044242358287) (lf 17044242358287)) (lf 7084382990303170461848) (lf 122059885199514) (lf 3326245))) (node (node (node (lf 110512261177481) (lf 83572547584016) (lf 110512261177481) (lf 110512261177481)) (lf 11879653543) (lf 56630687899719) (lf 136904835915977)) (node (node (lf 11879456909) (lf 13825720350) (lf 11879456909) (lf 11879456909)) (lf 35737416622121) (lf 62128917192777) (lf 1085498367919587504)) (node (node (lf 1253401) (lf 12483076154) (lf 1253401) (lf 1253401)) (lf 16443220149) (lf 999917878962176150) (lf 8389369917)) (node (node (lf 15100797085) (lf 136354877866086) (lf 15100797085) (lf 15100797085)) (lf 846779546229620890) (lf 16980353181) (lf 3178809))) (node (node (node (lf 13624369291) (lf 131951059927056) (lf 13624369291) (lf 13624369291)) (lf 11745468587) (lf 5436416071) (lf 16040878283)) (node (node (lf 12013707411) (lf 12886237248) (lf 12013707411) (lf 12013707411)) (lf 132503030849681) (lf 123709085524113) (lf 134156727763122)) (node (node (lf 32437673615379) (lf 133053792796736) (lf 32437673615379) (lf 32437673615379)) (lf 101167352037526) (lf 119311441764505) (lf 3195139)) (node (lf 864778000343957648) (lf 106115557187741) (lf 1585320401323098192) (lf 3342661)))) (node (node (node (node (lf 1597579) (lf 3342691) (lf 1597579) (lf 1597579)) (lf 1482921) (lf 175926223011896) (lf 1908965)) (node (node (lf 87420906365063) (lf 133051108442136) (lf 87420906365063) (lf 87420906365063)) (lf 12685025453) (lf 13893197963) (lf 139104396091597)) (node (node (lf 47830836387863) (lf 105564793733166) (lf 47830836387863) (lf 47830836387863)) (lf 92487031319405306755432466) (lf 8929188018558074372242) (lf 9298262528114529304756)) (node (node (lf 51131384569883) (lf 1876174) (lf 51131384569883) (lf 51131384569883)) (lf 106115288719513) (lf 14967087259) (lf 3522845))) (node (node (node (lf 13355835527) (lf 3342709) (lf 13355835527) (lf 13355835527)) (lf 100617059360903) (lf 11953940565911115726914) (lf 1071984270166999206)) (node (node (lf 7600842271574581174410) (lf 126454307012636) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 97318524510351) (lf 8707854109071898132620) (lf 62129722695729)) (node (node (lf 118208171532435) (lf 15369420854) (lf 118208171532435) (lf 118208171532435)) (lf 3557187605) (lf 1540279456911474758) (lf 1121530463204868280)) (node (node (lf 157232243326990) (lf 133055940280416) (lf 157232243326990) (lf 157232243326990)) (lf 1531963) (lf 68725987057741) (lf 3440943))) (node (node (node (lf 1006739467) (lf 10939924496) (lf 1006739467) (lf 1006739467)) (lf 12416589993) (lf 113812943986823) (lf 132506789159081)) (node (node (lf 7674638247921714299016) (lf 15369224222) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62125695688721) (lf 123709085573325) (lf 1990771)) (node (node (lf 10268893321) (lf 133053390143546) (lf 10268893321) (lf 10268893321)) (lf 1396146674501828646) (lf 1777753) (lf 139104664527037)) (node (node (lf 12953313425) (lf 138554572243056) (lf 12953313425) (lf 12953313425)) (lf 846779546229620890) (lf 9298167940976408625308) (lf 3350935))) (node (node (node (lf 95117487743115) (lf 85772107743256) (lf 95117487743115) (lf 95117487743115)) (lf 102816082649227) (lf 14564270279) (lf 130857723248842)) (node (node (lf 14161207443) (lf 1687587) (lf 14161207443) (lf 14161207443)) (lf 106114751733905) (lf 8265082710607389065360) (lf 68727597867123)) (node (node (lf 10671595675) (lf 1687747) (lf 10671595675) (lf 10671595675)) (lf 66524279136309) (lf 136903762043081) (lf 3293443)) (node (lf 1008911880251703440) (lf 103916399599773) (lf 123710025179345) (lf 3277139)))) (node (node (node (node (lf 1105927) (lf 3506535) (lf 1105927) (lf 1105927)) (lf 1876149) (lf 12953559225) (lf 57731273252903)) (node (node (lf 113810124972175) (lf 10469269532) (lf 113810124972175) (lf 113810124972175)) (lf 15906218125) (lf 7315529805) (lf 9298240007367613317292)) (node (node (lf 47830836371463) (lf 123156980039726) (lf 47830836371463) (lf 47830836371463)) (lf 102816485367955) (lf 6241820693) (lf 1693419988130267224)) (node (node (lf 121506572230805) (lf 16644685944) (lf 121506572230805) (lf 121506572230805)) (lf 136901614297241) (lf 14967005387) (lf 3473695))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 6715398561535624495238) (lf 1679561) (lf 1071983720075411622)) (node (node (lf 44533509398543) (lf 138548935098396) (lf 44533509398543) (lf 44533509398543)) (lf 8781442908838841073806) (lf 8191291231262545068174) (lf 1657386792527921200)) (node (node (lf 118209782210711) (lf 136351656640566) (lf 118209782210711) (lf 118209782210711)) (lf 4094074901) (lf 122610110882003) (lf 1024059)) (node (node (lf 14966579355) (lf 16108003440) (lf 14966579355) (lf 14966579355)) (lf 3959840811) (lf 15101305045) (lf 3277107))) (node (node (node (lf 9597722763) (lf 105562780467216) (lf 9597722763) (lf 9597722763)) (lf 15637881001) (lf 118211393151111) (lf 9150634525732254580904)) (node (node (lf 1812127763) (lf 136350046027806) (lf 1812127763) (lf 1812127763)) (lf 106114751783085) (lf 132505178595529) (lf 64329148424243)) (node (node (lf 14563877013) (lf 13087801408) (lf 14563877013) (lf 14563877013)) (lf 101717107957927) (lf 53332287348761) (lf 139104597409980)) (node (lf 12953297049) (lf 35738222026781) (lf 1827031) (lf 3506497))) (node (node (node (lf 112711552966797) (lf 100065759117336) (lf 112711552966797) (lf 112711552966797)) (lf 6862972516324592599178) (lf 14027399305) (lf 130857051963562)) (node (node (lf 7748434236364146507923) (lf 15033720928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7084346957107568115856) (lf 8855446076609772716176) (lf 112434676543674628493180980)) (node (node (lf 12550643867) (lf 1597541) (lf 12550643867) (lf 12550643867)) (lf 66524279136297) (lf 123709622493337) (lf 3482023)) (node (lf 352291) (lf 139101174472885) (lf 15101305049) (lf 3490135))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3408225) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1466531) (lf 139100905906333) (lf 16309346531)) (node (node (lf 17043571204103) (lf 13825671192) (lf 17043571204103) (lf 17043571204103)) (lf 3288702989) (lf 13893214411) (lf 13429788191944442740780)) (node (node (lf 954848893111279762) (lf 16241279011) (lf 954848893111279762) (lf 954848893111279762)) (lf 1466419) (lf 118211795902611) (lf 139104664576181)) (node (node (lf 12550660251) (lf 16241942642) (lf 12550660251) (lf 12550660251)) (lf 66524279021593) (lf 136903761928345) (lf 3522833))) (node (node (node (lf 4764852231) (lf 3375473) (lf 4764852231) (lf 4764852231)) (lf 56628003266567) (lf 581699) (lf 131407277777123)) (node (node (lf 96217938911367) (lf 10469531676) (lf 96217938911367) (lf 96217938911367)) (lf 25841409253391) (lf 13758980237) (lf 1958119)) (node (node (lf 87421443301511) (lf 105565330604086) (lf 87421443301511) (lf 87421443301511)) (lf 133602945163411) (lf 14832836821) (lf 136905641238745)) (node (node (lf 121508719730837) (lf 131955757547606) (lf 121508719730837) (lf 121508719730837)) (lf 136902151184553) (lf 122060556353690) (lf 3227941))) (node (node (node (lf 110511187370119) (lf 3391869) (lf 110511187370119) (lf 110511187370119)) (lf 3825541159) (lf 1876181) (lf 136905372803303)) (node (node (lf 11879456911) (lf 102265185058846) (lf 11879456911) (lf 11879456911)) (lf 35737416622125) (lf 1712209) (lf 132507057660081)) (node (node (lf 7896026202252887867526) (lf 13825949754) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12685090997) (lf 118211661586583) (lf 8389566525)) (node (node (lf 10671595673) (lf 16913309820) (lf 10671595673) (lf 10671595673)) (lf 103916399648923) (lf 14832803997) (lf 3473719))) (node (node (node (lf 11476787339) (lf 9664503824) (lf 11476787339) (lf 11476787339)) (lf 10994520700901422022666) (lf 8486466154191170060422) (lf 15906660555)) (node (node (lf 5570453523) (lf 12482723875) (lf 5570453523) (lf 5570453523)) (lf 132503030849705) (lf 123709085556881) (lf 133605898215603)) (node (node (lf 17044376608787) (lf 15369502784) (lf 17044376608787) (lf 17044376608787)) (lf 101167352135846) (lf 66526963769369) (lf 1949918)) (node (lf 15100747921) (lf 68723839311901) (lf 14966972575) (lf 3227973)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (lf 1417379) (lf 1581121) (lf 893029)) (node (node (lf 87420906365067) (lf 15369175064) (lf 87420906365067) (lf 87420906365067)) (lf 12684992683) (lf 13758980235) (lf 16980484301)) (node (node (lf 1237015) (lf 16912449571) (lf 1237015) (lf 1237015)) (lf 63225878470707) (lf 14430134419) (lf 139104664330421)) (node (node (lf 1286173) (lf 14362984534) (lf 1286173) (lf 1286173)) (lf 101717107974297) (lf 9150593986187708924056) (lf 3522841))) (node (node (node (lf 10134560903) (lf 3506545) (lf 10134560903) (lf 10134560903)) (lf 100616656707719) (lf 1663171) (lf 131407277777063)) (node (node (lf 6420178585566483398790) (lf 123155772080156) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1360113478899384334) (lf 15906611405) (lf 16040911023)) (node (node (lf 118207768879239) (lf 117659958689846) (lf 118207768879239) (lf 118207768879239)) (lf 8929061900174174208146) (lf 14832803989) (lf 136905574121688)) (node (node (lf 1288046537603203086) (lf 15369764960) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 9150449853405433594024) (lf 1810525) (lf 3162411))) (node (node (node (lf 110512261243017) (lf 85771570872336) (lf 110512261243017) (lf 110512261243017)) (lf 12416524455) (lf 12027736542807803314182) (lf 136904835915945)) (node (node (lf 114910844559501) (lf 117658348077086) (lf 114910844559501) (lf 114910844559501)) (lf 62125695688745) (lf 53331750363153) (lf 1085498367919390896)) (node (node (lf 10330573028832560988180) (lf 15369453626) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 16443154581) (lf 972895731106496662) (lf 68727329235005)) (node (node (lf 10671562897) (lf 138553901154406) (lf 10671562897) (lf 10671562897)) (lf 103366643826858) (lf 139103322218709) (lf 3211577))) (node (node (node (lf 13624500363) (lf 133050571571216) (lf 13624500363) (lf 13624500363)) (lf 102815948431499) (lf 4899528713) (lf 16040878251)) (node (node (lf 14161191059) (lf 1597475) (lf 14161191059) (lf 14161191059)) (lf 106114751766673) (lf 132505178546321) (lf 1099011914909499570)) (node (node (lf 32437673615371) (lf 136352327729216) (lf 32437673615371) (lf 32437673615371)) (lf 100617260679318) (lf 123709622509769) (lf 3227907)) (node (lf 1008893188419813520) (lf 139101174472891) (lf 193520556802136) (lf 3162439)))) (node (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (lf 1876137) (lf 175926223011888) (lf 1941733)) (node (node (lf 96216999387271) (lf 136349643374616) (lf 96216999387271) (lf 96216999387271)) (lf 15906250925) (lf 1663115) (lf 139104396091565)) (node (node (lf 47832447000599) (lf 13087653934) (lf 47832447000599) (lf 47832447000599)) (lf 102816619602099) (lf 6241820755) (lf 9298276040562678857908)) (node (node (lf 10478164998020038606860) (lf 15436726374) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 136902151184567) (lf 14832787659) (lf 3359007))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (lf 127005875364007) (lf 1646787) (lf 8781695141208057757862)) (node (node (lf 7600842271574514024582) (lf 131951865233436) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 96218744414351) (lf 131405666967751) (lf 62129722499121)) (node (node (lf 118209782145171) (lf 126456051843126) (lf 118209782145171) (lf 118209782145171)) (lf 7852171315) (lf 1540279456911474710) (lf 136904768684216)) (node (node (lf 1288046537603203086) (lf 136354475212896) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 4094124083) (lf 53332555702301) (lf 3457327))) (node (node (node (lf 1812062219) (lf 95667175669776) (lf 1812062219) (lf 1812062219)) (lf 11879653513) (lf 127008023060679) (lf 136904835670185)) (node (node (lf 1812111379) (lf 126454441230366) (lf 1812111379) (lf 1812111379)) (lf 62126769446957) (lf 132505178595533) (lf 7852679267)) (node (node (lf 12416393367) (lf 136351925076026) (lf 12416393367) (lf 12416393367)) (lf 1396146674501828630) (lf 53332287348821) (lf 139104664395965)) (node (node (lf 15100797073) (lf 136355683172466) (lf 15100797073) (lf 15100797073)) (lf 102816283967642) (lf 1843423) (lf 3375425))) (node (node (node (lf 112711552835723) (lf 86871619387416) (lf 112711552835723) (lf 112711552835723)) (lf 12550791339) (lf 15638012103) (lf 130857723248810)) (node (node (lf 12013756563) (lf 1687715) (lf 12013756563) (lf 12013756563)) (lf 132504104607913) (lf 8855378520966094717072) (lf 66528306159701)) (node (node (lf 10537361555) (lf 14362894422) (lf 10537361555) (lf 10537361555)) (lf 35737953558569) (lf 119311441666201) (lf 3326211)) (node (lf 1008911880117485712) (lf 139100906021037) (lf 15101321433) (lf 3342675)))) (node (node (node (node (lf 1006706695) (lf 3539303) (lf 1006706695) (lf 1006706695)) (lf 1026919682631073954) (lf 12953559217) (lf 1612345848116297798)) (node (node (lf 113811198713999) (lf 10940022812) (lf 113811198713999) (lf 113811198713999)) (lf 8707709976289488486540) (lf 6241755149) (lf 1974511)) (node (node (lf 47832447049751) (lf 15369355310) (lf 47832447049751) (lf 47832447049751)) (lf 133603213615283) (lf 7852433429) (lf 1693419988130267192)) (node (node (lf 103914386186381) (lf 16913121404) (lf 103914386186381) (lf 103914386186381)) (lf 106115288703129) (lf 14967005339) (lf 3490079))) (node (node (node (lf 40133852274697) (lf 3539321) (lf 40133852274697) (lf 40133852274697)) (lf 8486322024707362447522) (lf 1745097) (lf 1908841)) (node (node (lf 44533509398537) (lf 10603487262) (lf 44533509398537) (lf 44533509398537)) (lf 1071953480082866318) (lf 8781587041621250719886) (lf 1657386792527724592)) (node (node (lf 118209782145159) (lf 138550679928886) (lf 118209782145159) (lf 118209782145159)) (lf 12416622771) (lf 119311441748167) (lf 942139)) (node (node (lf 14966579351) (lf 16241279077) (lf 14966579351) (lf 14966579351)) (lf 3959840795) (lf 15101305037) (lf 3309875))) (node (node (node (lf 10403029131) (lf 9664225296) (lf 10403029131) (lf 10403029131)) (lf 15637749897) (lf 127007486173319) (lf 9150666052578913616040)) (node (node (lf 3422740499) (lf 138549069316126) (lf 3422740499) (lf 3422740499)) (lf 97318524526737) (lf 114912858284177) (lf 7718199347)) (node (node (lf 14563877001) (lf 13825998912) (lf 14563877001) (lf 14563877001)) (lf 101717107957911) (lf 66526426882073) (lf 139104597278908)) (node (lf 15100780697) (lf 68723839311931) (lf 1827023) (lf 3522881))) (node (node (node (lf 918828891648401546) (lf 102264782405656) (lf 918828891648401546) (lf 918828891648401546)) (lf 1417261) (lf 15638143177) (lf 1941613)) (node (node (lf 10182981059645553156114) (lf 1335397) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 8855234388183685070992) (lf 1728595) (lf 139104933028083)) (node (node (lf 102815008776339) (lf 1876163) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136281) (lf 136903762026649) (lf 3514795)) (node (lf 417827) (lf 106115557073053) (lf 15101305041) (lf 3539287))))) (node (node (node (node (node (lf 1138823) (lf 3440993) (lf 1138823) (lf 1138823)) (lf 1859747) (lf 7084401006900703232156) (lf 8929260084949279064226)) (node (node (lf 25840603766799) (lf 117657945423896) (lf 25840603766799) (lf 25840603766799)) (lf 7315267629) (lf 113813212455051) (lf 16980517101)) (node (node (lf 954862087250813074) (lf 16241680498) (lf 954862087250813074) (lf 954862087250813074)) (lf 32439284441139) (lf 16309199059) (lf 134706483601589)) (node (node (lf 12550627475) (lf 16644595832) (lf 12550627475) (lf 12550627475)) (lf 94298575369917379513745432) (lf 8265118743802991411352) (lf 3178773))) (node (node (node (lf 2617434119) (lf 3441009) (lf 2617434119) (lf 2617434119)) (lf 100617059377319) (lf 680003) (lf 128108608643271)) (node (node (lf 113810124955783) (lf 13087506460) (lf 113810124955783) (lf 113810124955783)) (lf 11142049619144025096206) (lf 14832771277) (lf 1958095)) (node (node (lf 100615985504407) (lf 12214362166) (lf 100615985504407) (lf 100615985504407)) (lf 133603213598867) (lf 16443449557) (lf 136905641238713)) (node (node (lf 8117414155484147122316) (lf 133055269191766) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 136902151184537) (lf 122060556288154) (lf 3260709))) (node (node (node (lf 92919001391241) (lf 3416479) (lf 92919001391241) (lf 92919001391241)) (lf 3825606697) (lf 1026937276964864194) (lf 132506789404873)) (node (node (lf 14026940559) (lf 105563719991326) (lf 14026940559) (lf 14026940559)) (lf 26941189365777) (lf 62128917192781) (lf 132506789224625)) (node (node (lf 7896026205551489900678) (lf 117660227125306) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 16443187381) (lf 122609976533143) (lf 8389501021)) (node (node (lf 10671595665) (lf 131956831289446) (lf 10671595665) (lf 10671595665)) (lf 103916399583387) (lf 16980353229) (lf 3506487))) (node (node (node (lf 13624270987) (lf 15369109520) (lf 13624270987) (lf 13624270987)) (lf 102816082665643) (lf 8486466157489704943750) (lf 15906660523)) (node (node (lf 10134659219) (lf 12483584058) (lf 10134659219) (lf 10134659219)) (lf 106114751783057) (lf 132505178579089) (lf 134156727894226)) (node (node (lf 17044376608779) (lf 126456722931776) (lf 17044376608779) (lf 17044376608779)) (lf 101167352135830) (lf 123709622509781) (lf 3162371)) (node (lf 15101075609) (lf 106115557187765) (lf 1843297) (lf 3260741)))) (node (node (node (node (lf 1204363) (lf 3539297) (lf 1204363) (lf 1204363)) (lf 1482915) (lf 35738222010417) (lf 958565)) (node (node (lf 96216999387275) (lf 126454038577176) (lf 96216999387275) (lf 96216999387275)) (lf 11611234445) (lf 1695947) (lf 16980484269)) (node (node (lf 17044108140563) (lf 16912769148) (lf 17044108140563) (lf 17044108140563)) (lf 63225610002451) (lf 133605092909203) (lf 9298276040563618513076)) (node (node (lf 33537051025429) (lf 15034073184) (lf 33537051025429) (lf 33537051025429)) (lf 136901614297269) (lf 14967087315) (lf 3244315))) (node (node (node (lf 10134610055) (lf 3539313) (lf 10134610055) (lf 10134610055)) (lf 127005875314855) (lf 1728707) (lf 131407143526567)) (node (node (lf 7600770206283894702214) (lf 10469810204) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1360112928808026126) (lf 14832738445) (lf 16040714415)) (node (node (lf 118209782161559) (lf 123157516910646) (lf 118209782161559) (lf 118209782161559)) (lf 1482805) (lf 16443416725) (lf 136905574121656)) (node (node (lf 157232243359766) (lf 126458870415456) (lf 157232243359766) (lf 157232243359766)) (lf 9150418326558640242840) (lf 68725987057749) (lf 3244331))) (node (node (node (lf 900812294115631238) (lf 86871082516496) (lf 900812294115631238) (lf 900812294115631238)) (lf 11342766217) (lf 118211393167559) (lf 136905372803273)) (node (node (lf 11879456905) (lf 123155906297886) (lf 11879456905) (lf 11879456905)) (lf 35737416622097) (lf 62127843385361) (lf 1085498367650955440)) (node (node (lf 10330573028832560988168) (lf 126456320278586) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 9002857885867424759956) (lf 999917878962077846) (lf 14020088509751603462204)) (node (node (lf 12953313433) (lf 133057014022256) (lf 12953313433) (lf 12953313433)) (lf 103366643826842) (lf 139103322218701) (lf 3359035))) (node (node (node (lf 7453250302387237781643) (lf 136349106503696) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12550774955) (lf 5436416009) (lf 16040681643)) (node (node (lf 10403111059) (lf 1335363) (lf 10403111059) (lf 10403111059)) (lf 132504104607917) (lf 132506252353681) (lf 133605831098546)) (node (node (lf 10404224881745549475850) (lf 138551351017536) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 1515577) (lf 136904298930391) (lf 3260675)) (node (lf 1008911880251736216) (lf 103916399665309) (lf 193520556802128) (lf 3211591)))) (node (node (node (node (lf 1597587) (lf 3424615) (lf 1597587) (lf 1597587)) (lf 1482925) (lf 175926222979120) (lf 2007269)) (node (node (lf 113809185431687) (lf 138548666662936) (lf 113809185431687) (lf 113809185431687)) (lf 12684992653) (lf 1679437) (lf 132507057627309)) (node (node (lf 30238650327059) (lf 13825851438) (lf 30238650327059) (lf 30238650327059)) (lf 100617462112403) (lf 5704933397) (lf 2039929)) (node (node (lf 12684861595) (lf 16107815024) (lf 12684861595) (lf 12684861595)) (lf 101717107875993) (lf 14832787611) (lf 3408159))) (node (node (node (lf 13355901063) (lf 3375481) (lf 13355901063) (lf 13355901063)) (lf 127005338427527) (lf 1679555) (lf 1044962122311188646)) (node (node (lf 1187857) (lf 133051376877596) (lf 1187857) (lf 1187857)) (lf 792729753094504590) (lf 131405532684431) (lf 62129454063665)) (node (node (lf 100615985488007) (lf 131953610063926) (lf 100615985488007) (lf 100615985488007)) (lf 4094107701) (lf 1540279456911376406) (lf 1121530463204868280)) (node (node (lf 10671579287) (lf 138553498501216) (lf 10671579287) (lf 10671579287)) (lf 4094124075) (lf 68725987057693) (lf 3506479))) (node (node (node (lf 2885804043) (lf 100065222246416) (lf 2885804043) (lf 2885804043)) (lf 15637815465) (lf 118210990497927) (lf 9150666052579048063144)) (node (node (lf 3422724115) (lf 131951999451166) (lf 3422724115) (lf 3422724115)) (lf 62126769446953) (lf 114912858316945) (lf 7852679251)) (node (node (lf 14563877015) (lf 138550948364346) (lf 14563877015) (lf 14563877015)) (lf 1396146674501730326) (lf 53332287348809) (lf 139104127525053)) (node (node (lf 15101075615) (lf 138554706460786) (lf 15101075615) (lf 15101075615)) (lf 1548349) (lf 15101321431) (lf 3440961))) (node (node (node (lf 95118293082253) (lf 10200834072) (lf 95118293082253) (lf 95118293082253)) (lf 11745452171) (lf 14564335817) (lf 130857723052202)) (node (node (lf 14161240211) (lf 14362632278) (lf 14161240211) (lf 14161240211)) (lf 132503030800529) (lf 8855446076609906966672) (lf 68727597867093)) (node (node (lf 102814874558603) (lf 15033172035) (lf 102814874558603) (lf 102814874558603)) (lf 35737953558553) (lf 136903762043033) (lf 3350935)) (node (lf 1335331) (lf 139100906021021) (lf 15101321425) (lf 3359063)))) (node (node (node (node (lf 4764803079) (lf 3244397) (lf 4764803079) (lf 4764803079)) (lf 1368103) (lf 12953526449) (lf 1612345848116297766)) (node (node (lf 96217938911371) (lf 100066027552796) (lf 96217938911371) (lf 96217938911371)) (lf 1433647) (lf 14027432139) (lf 16175194343)) (node (node (lf 87421443301523) (lf 131953073193006) (lf 87421443301523) (lf 87421443301523)) (lf 133602810945683) (lf 14564368595) (lf 1693419988130136120)) (node (node (lf 12684861589) (lf 123159664394326) (lf 12684861589) (lf 12684861589)) (lf 136902151184565) (lf 14966939803) (lf 3522847))) (node (node (node (lf 9740205152083120300038) (lf 3187075) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 8486285992611741450374) (lf 1876169) (lf 66528037642343)) (node (node (lf 10035389090457605750796) (lf 10940039198) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1071953480082833550) (lf 8781650092566125297806) (lf 1657386792259289136)) (node (node (lf 6715326495144419672198) (lf 105565599039546) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12685058227) (lf 119311441748119) (lf 207816020082746)) (node (node (lf 14966579343) (lf 16242221170) (lf 14966579343) (lf 14966579343)) (lf 3959775259) (lf 16980386013) (lf 3326259))) (node (node (node (lf 11476770955) (lf 13087408144) (lf 11476770955) (lf 11476770955)) (lf 8560118009301034123400) (lf 8486466157489772093634) (lf 16040960227)) (node (node (lf 5570224147) (lf 11678277678) (lf 5570224147) (lf 5570224147)) (lf 132503030849709) (lf 132506252353743) (lf 134706483716307)) (node (node (lf 14564139161) (lf 117660629778496) (lf 14564139161) (lf 14564139161)) (lf 101717107859607) (lf 66526963769429) (lf 139104060407996)) (node (lf 12953297041) (lf 68723570860061) (lf 1826975) (lf 3547567))) (node (node (node (lf 918828892453707914) (lf 105563317338136) (lf 918828892453707914) (lf 918828892453707914)) (lf 4094009387) (lf 15638012041) (lf 68727060930637)) (node (node (lf 86321931657363) (lf 1876131) (lf 86321931657363) (lf 86321931657363)) (lf 8855301943827497320592) (lf 12470512450370236071954) (lf 136905641320661)) (node (node (lf 10671579283) (lf 15436636262) (lf 10671579283) (lf 10671579283)) (lf 66524816023605) (lf 136904298930377) (lf 3547567)) (node (lf 811043) (lf 139101174472877) (lf 1013431976714764496) (lf 3244381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x246a4edc50b0a91 0x244a4eec86305a6 0x216a4efc2d305b2 0x277e4ef885505a2) (w 0x12fa4f0c477088d 0xaaa4f1c4c308e2 0x212440a49e5810e 0x1e564248794902b)) (q (w 0x27a60d789e78faa 0x26d24f5c83b0f65 0x1f524f6c9af0c7e 0x159444849ef9092) (w 0x2b24f8c9d11362 0x3bc1e749f380ca 0x27426b84be93eb 0x27e63bf87dc93ef))) (q (q (w 0x1e7420b877d0fb5 0x19cc36f85a293f7 0x27fe0b183ce93fb 0x1f5c500c83b1071) (w 0x281620b871d1407 0x209e41c883b104d 0x111a503c6050c61 0x21243d84a098aea)) (q (w 0x20e441d88069417 0x1c7c506c5f11073 0x284631f871a941f 0x6cc509c7951005) (w 0x20da50bc5f1142b 0x28045084a199092 0x287642488029437 0x20da50fca130be1)))) (q (q (q (w 0x18fc508861d102a 0x1f3e42487ce9443 0x288e4e384d110d1 0x289646b84d1109d) (w 0x8243f488010f51 0x287c0d74a278866 0x1ec64f787b09453 0x28643e04a2b882e)) (q (w 0x28b624785a29433 0x10b4517c4310ce5 0x28ce04081b29463 0x168a51ac2510cb9) (w 0x127c4f04a378a16 0x135c26e84469473 0x28ee192836689af 0x1e7a51ec8390e3d))) (q (q (w 0x20d440f479f8efe 0x1a1610486850f4a 0xaa23d2c2750581 0x9841e8481f8446) (w 0x29061918366947f 0x290e095823306d5 0x2092522c6df0ce5 0xc8c1e64a479416)) (q (w 0x292e16884169493 0x20ae3da882b0f35 0x22d2515ca2b0551 0x9d44624a4d87b6) (w 0x13442f84a4f9182 0x294e096854e94a3 0x24402d83010539 0x4410e80650146))))) (q (q (q (q (w 0x17c438c86be94ab 0x1f544018825082e 0x81419380188e33 0x296609d81c294af) (w 0x1c5252dc37906a5 0x190c35d4a5d868e 0x11dc2a74643859a 0x19c33b4a5f88e2)) (q (w 0xb7c3458a61857a 0x20ac0d84a6384d6 0x27fe1eb89fe94cb 0xca2533c1110365) (w 0xa443ad4a69867a 0x1f3c3ea4a6b851a 0x25842df896e8f9f 0x29be34386c894db))) (q (q (w 0x29c63bd87b50559 0x1cd2539c1b30f36 0x1bf43754a758aee 0x29e6343867294ef) (w 0x29ee20a89e70365 0x6253ec39d0439 0x202a4bac97511ee 0x2a063ed8a7f901a)) (q (w 0x2a1620a8a838bde 0x17ba3bcc7790f85 0x2a260d68a879426 0x2a2e0ba81790031) (w 0x2a2a3e8c8470fa1 0x2a2e0bd894311ce 0x2a36487898b0031 0x23ae4ad88eb0031)))) (q (q (q (w 0x23ee47d89790031 0x239e4a188e70031 0x111a547c1e7118d 0x111a548c5bd09b2) (w 0x29f2549c5cf0b9a 0x120c2d34a7d8746 0x15ac5044a958b8e 0x2a5e11a82b89413)) (q (w 0x1ed254cca810829 0x29c43ec47b58ef6 0x263c055891a94e3 0x2a761b783569537) (w 0x62a54fc4d3088d 0x62550c013002e 0x2a8e22388ff91fe 0x2a96216842f0b45))) (q (q (w 0x1c7a553c8490f81 0x27e420a4aa99406 0x2ab655387d49557 0x1df43e34aaf86ae) (w 0x2ace3ce83571563 0x2ad630a86170eb1 0x1e643fcc83b0ff1 0x1fda55cc537156f)) (q (w 0x2af641b8abb9092 0x20ba55fc7790f31 0x1f763ee86bf0efe 0x2b063ce8ab106b1) (w 0x62561c0ef0291 0x1ee2471c92911c6 0x8d41b6477f8efe 0x2b162e384468f73)))))) (q (q (q (q (q (w 0x24bc49685591275 0x2b2655d8802958f 0x1e72422c8471089 0x94410e479d8efa) (w 0x27be4f787f6908f 0x24bc4b083791369 0x1df440585ee9597 0x27144878a7c8efb)) (q (w 0x872566c3e907da 0x1dc43dd4acf85b6 0x8723b8c7a70626 0x10ca47bc9a111ee) (w 0x8141e64ad18fc2 0x185c3ad4ad38406 0x2b4c53e8ad58c2a 0x2714487821c94fb))) (q (q (w 0xe741d18a7d121f 0x8243bb87aa95a7 0x1eae03182c08eef 0xf4256bc6fd0e61) (w 0xb845674ad98312 0x108414583cc959f 0x1c044234adb87d2 0x80439887350c2e)) (q (w 0x2b7630b86e8908f 0xc1456fc3ed079d 0x2b8e03483cc95c3 0x282c4014ae5879e) (w 0x2ba60c281c295cf 0x23aa575c50d0a95 0x8141b64aed8142 0x9d415c4aef8402)))) (q (q (q (w 0x2bb6576895c95e3 0x2bce215842f0aa1 0x70a57ac2750ced 0x108257bc0ab0bca) (w 0x1bf43744af985d2 0x2bf6034801895f7 0x19d257fc305079d 0x29c420a4b018c0a)) (q (w 0x2c1637e872c9607 0x2c1e4d286451345 0x1f0a584c6930d99 0x8141b247c393d6) (w 0x69408449eb8402 0x11920d2c3490a5a 0xcfc1b24b0b8856 0x2c3e55c81b2961b))) (q (q (w 0x27ac11a8b0d159d 0x8d4356863893d7 0x2c3611a82c0959f 0x1cec46c83231189) (w 0x22ea588c8dd0e72 0x22ca589c3dd07b6 0x18ea58ac94f07b6 0x188258bc42b0862)) (q (w 0x27ec0d946218c7e 0x9cc3d583d09633 0x245400c47ab8ec6 0x2bbc00c4b1b91be) (w 0x66c0844aef95e6 0x620cdc0e90a5a 0x42247ac97311ea 0x185c3734b1d8682))))) (q (q (q (q (w 0x9cc15e4b1f8c22 0x14142a54b218146 0x80411f45058ad6 0x1b2c23c865a9647) (w 0xb8415f4b258d9a 0xc541e64b27844e 0x185c3974b2987ce 0xc841b34b2b8c26)) (q (w 0x11f43674b2d8242 0x1dec4144b2f88ee 0x24642ac89209663 0xa3414c86769667) (w 0x84410b83ae966b 0x2ce61678416966f 0xeb259dca470d75 0x8f259ec211042e))) (q (q (w 0xc141e64b3f849a 0x116c2614b4184c2 0xcf41a283ce9687 0x2d1e3e182ae968b) (w 0x1e845a4c83f0ecd 0x1c725a5c209000a 0x1bd438f4b4d8c7a 0x2d3e2b2871e8deb)) (q (w 0x2b2c0e7837d1111 0x10525a8c351136a 0x125a9c2ab0f62 0x2c2a3b3c7690ece) (w 0x1f041aa476988e2 0xdc26047818f02 0xd5c50c872296ab 0x130c3b484be9433)))) (q (q (q (w 0x2d5e29085d28ed3 0x22525acc3d70825 0x8f25adc37706f2 0x6142d2423d8402) (w 0x2d7e03685aa96bb 0x1c7a5b0c4db088d 0xdf45a74b6386fa 0x188e1118622969f)) (q (w 0x181e10386110c0d 0x19ea5b2c77b0f89 0x130a5b3c06900d6 0x11e42794b69891e) (w 0x19ea5b5c6cb0d9a 0x296a5b6c06500ce 0x105a5b7c417155a 0xb4c35f4b7186f2))) (q (q (w 0x18fc3914b7389a2 0x2dde343867496eb 0x1dee414877b0fb1 0xf5c3ae4829882e) (w 0x1a1c3ac4b798de2 0x2df61bc88c696f7 0x2b125bfc7570ce5 0x2e062d18ac58b86)) (q (w 0x16aa5c1cb3b0555 0x1c425c2c1870a1a 0x2ab41aa4b878a4e 0x1d725c5c4131713) (w 0x165c1e84b8d8686 0x2e460c385a4971f 0x2e4e3af834b0eb1 0x2e5614682930579))))))) (q (q (q (q (q (q (w 0x20625cbc24b0579 0x141c2d1481996ca 0x2e66291851296cb 0x1d7a5cdc3910841) (w 0x191c3644b9d8cfa 0x2e8652382aa973f 0x1d7a5d1c18507a9 0x10bc2d54ba58a56)) (q (w 0x20fc3f84ba7885a 0x2ea6379899c8fe3 0x16aa548c5bb1521 0x18f43914bab891e) (w 0x2ebe1f6875c975b 0x2ec648f82cf10d5 0x2ec25d9c29f05a2 0xdf44b64bb193be))) (q (q (w 0x15b4227854e976b 0x2ee62d081c2976f 0x205a5ddc50b0b55 0x2cec15648179076) (w 0x1aac22c84c29677 0x2efe2de85a6977b 0x168a5e0c5bd088d 0xf7c4514bc38b7a)) (q (w 0xd401c855087bf 0x2f1e2928446978b 0x2f2605586af097d 0x2bb64ae80a715d9) (w 0xc0a5e5c4a10b49 0x95c32d4bcd842e 0x111a32dc6c90d9a 0x101a5e7c5670ada)))) (q (q (q (w 0x116c2a84bd18526 0x111c29285a497a7 0x1f0e3e182a897ab 0x130a5ebc57f088d) (w 0xd1c3894bd9814e 0x2f025edc72d0e6a 0x157438f4bdd8b76 0x2f8618182be97bf)) (q (w 0xbfe180821105fd 0x1cb4398825b0cb1 0x2f8e13b82c08603 0x2a7a5f2c4950b55) (w 0x2e8435e44d989b2 0x2e863da82aa953f 0x2f9e35780ab0985 0xd9c5f4c24d1645))) (q (q (w 0x625f6c36d17d7 0x152243cc88310f2 0x1de41aa44b5896a 0x145a487e097df) (w 0x1bac4cc47e18866 0xc1c1858b4a9693 0x1d541a58714860f 0x82e10580188617)) (q (w 0x1ba2274c4e9088d 0xc8c1b64bf18c02 0x2fd619183d497e7 0x84c1c5823f06c9) (w 0x2fde1f483d0847f 0x168a5fcc5270eb1 0x1f0c1ac4bfb8a3e 0x2ff632a872c8f87))))) (q (q (q (q (w 0x2ffe3aa834b0815 0x17b2600c47308c1 0x20344164c039532 0x301e285854a980b) (w 0x30262e384890b4d 0x1b9a529ca0914a5 0x123c25c4c0b8a56 0x156c2f64c0d8d4e)) (q (w 0x30462df875c981f 0x304e32a85730e59 0x3056396825b0e61 0x305e2a884730a95) (w 0x2446488808710ad 0x273a3b8c7710411 0x34a60cc73d0a16 0x2c02257c4a7095e))) (q (q (w 0x2adc29a4b018d4a 0x2f2c2d54c1b835e 0x307608981ae9797 0xd9a60fc3230ddd) (w 0x11c431c4c21862e 0x18143734c2388f2 0xd5455f81b2984b 0x30a61f28412984f)) (q (w 0x30ae1a186e30e21 0xf3a554caa90825 0xbd43654c2d830a 0x30c632286ce985f) (w 0x2f5a564cac90be1 0x138c2744bd78af2 0xd0c1a583cc89d3 0x287e50f81b09867)))) (q (q (q (w 0x1c8a61ac169035d 0x283631f8565141a 0x3074089855b1571 0x2e5e5cb82c0986f) (w 0x18c25f4c398d5e 0x1a343394c3b80d6 0x202e602880a987b 0x19ea602c3230dd1)) (q (w 0x2ac43fd4c3f892a 0xd52620c3551563 0x31160d78c43957e 0x311e29a8ab70365) (w 0x47455ccab9035d 0x312e2ee89169893 0x2c8a626c27917e9 0xe5c1b54c4f8496))) (q (q (w 0x1fac2194c51845a 0x314e0b181ae8fd7 0x18ca62ac5ad0bd9 0x28743e04c578072) (w 0x28761aa85ed0f83 0x1fea62cc11d0365 0x9e452b47fb901a 0x31764fc8c2898b7)) (q (w 0x1f7c3e44c5f901e 0x318608e8b8a8f93 0x318e2a480370a95 0x319625f80330971) (w 0x1d9262fcc5f0bd9 0x14ac3738c678cbe 0x1d92634cc4b0b46 0x312c6348c6b8cc2)))))) (q (q (q (q (q (w 0x31b626f8c6498d3 0xd62637c3c904f5 0x118c2a44c718f92 0x31942324c7398c6) (w 0x284c0d844658972 0xd9c01a8b2298eb 0x1a46374c7786ca 0x128c62585a298df)) (q (w 0x24546348447095a 0x13442f74c69923a 0x31ee564853298f3 0x6ba63ec6a7122d) (w 0x119448b4c7f823a 0x128c254850b18fa 0x24546348507088e 0x1a9c2324c81923a))) (q (q (w 0x1a2428384469907 0x245c2ee8c80990b 0x187631f861c9903 0x321e40387f90a69) (w 0x1cd2644c39106c9 0x322e3268633049a 0x1c0422386910439 0x8bc3194c8d8a46)) (q (w 0xc643744c8f8c9a 0x2bf42d34c918e02 0x18cc33d82310a22 0x111c32684a3095a) (w 0x247446f8523191a 0x1a943028c69122a 0x31bc2d34afd9902 0x128c25686910cf6)))) (q (q (q (w 0x1a943028507088e 0x181457e86e918df 0x247448a8c691902 0x1f942194afd91be) (w 0x323640185ec8fcb 0x118257ecc4b15f9 0x324e31886330072 0x28d431d4c958c7a)) (q (w 0x319464a4a358c62 0x1a437880190e36 0x142c63785a70dd2 0x19ec25484ad0a22) (w 0x1a9428384470946 0x212441b8c4b0c0a 0x246459985330fee 0x13f448a88df0a16))) (q (q (w 0x28d4224892118d2 0x320430286a515fa 0x197462b47f7923a 0x1c5403482130032) (w 0x12b4374867b0b4e 0x111c63784a30d1a 0x246c28385110baa 0x237c57e8a350fee)) (q (w 0x18146348915123a 0x1cb23fbcc810d4a 0x32143fb48498c8a 0x1fde6348915123a) (w 0x1d9246fc6fd0eb1 0x121423249158d4e 0x24862448bc29233 0x196257ecac511bd))))) (q (q (q (q (w 0xc643754bc384a2 0x4bc2c64c578e02 0x10ca634c5490aa2 0x12242d147e98fd2) (w 0x1bbc1a1871498df 0x2f141b54c818dce 0x321641c871a978b 0x1cc264ac69d0ec9)) (q (w 0x14942d14c978afa 0x326e0c485aa9933 0xd5264ec5ad0bdd 0x1a9c3394c9f823a) (w 0x328e34e865a9943 0x168a652cc7d0ec9 0x170c3ac4ca78cd6 0x1c8c50184129953))) (q (q (w 0x1c0c2e687589957 0x312e6258ca48b9b 0x1d62652c5bb1459 0x12242234cad9526) (w 0x32c622c8548995f 0xf52659c6450d91 0xe0c5544cb582c6 0x32e61bb8416996f)) (q (w 0x32ee1b3803506c9 0x181a65ec3950e61 0x3ac58e46078862 0xcb6102832c81d7) (w 0x1c4211dc2010475 0x185c38947118c2e 0x119e21584668e27 0x118222fc42b08bd)))) (q (q (q (w 0x81419544618856 0x9ee101827a8657 0x902289c42f0a25 0x10ac23142418402) (w 0x1c3e30b870e88c7 0x2972194c2050651 0x185c38a4a5d8c2e 0x28e62168a388e2b)) (q (w 0x196232bc6130cad 0x184c32e46598c26 0x1a6e30a869a8cbb 0x29a254ac5dd1529) (w 0x176c5dd4a69840a 0x2eee2f28bc8963b 0x2cfa5d8c40d1761 0x10bc5cc4b3f8402))) (q (q (w 0x2e1e30b8b869733 0x30025e4c5e517cd 0x185c6154be78856 0xc2e295830a9803) (w 0x99237dc60f0df5 0x7f4189426583f6 0xc460fe83108627 0x13fa341c60d0d05)) (q (w 0x109422644ff884e 0x180e0ff8602889b 0x2c82282c1230a09 0x17845e94b218d5e) (w 0x2ede2eb8bb697a7 0x31b24fbc6af13ed 0x4ac6284c2b8bb2 0x28b62ee8a2c98a3)))))))) (q (q (q (q (q (q (q (w 0x2b4a531c6a314c5 0x10644f54acd959a 0x8fe107823e93d7 0x123b9c7730009) (w 0x1dac00247758eea 0x1db63b680048ed7 0x822002c76f0009 0x1e8c104476f8f42)) (q (w 0x1e8e3d382088f43 0x10ca104c7a90411 0x1f9c21947a78fc6 0x1cfe421873e8867) (w 0x1e2a3c4c83b0f11 0x1f7c3c2478b901a 0x1e363ef878c8f0b 0x1fb23c9c7df0f25))) (q (q (w 0x20fc3d647a9907e 0x1dae420876a8f5b 0x1e9a3d0c8410f41 0x20d43b647a79082) (w 0x1f7e41a87e48edb 0x123f1c8231021 0x208c3d140059046 0x10ce41184328f47)) (q (w 0x1fa23b9c8010ee5 0x1f4c3c847e59002 0x1efe3e987be8f23 0x623bac7d30ee9) (w 0x83c00c42018402 0x81e1038018841f 0x620fbc1f70031 0x81400c42038406)))) (q (q (q (w 0x8361068018840b 0x623e9c8ef0031 0x22fc00c47e791fa 0x1fb648080188fd3) (w 0x62400c9070031 0x227400c480d9206 0x208e48580189023 0x87200cc8530031)) (q (w 0x4410e400b8016 0x5600a821c8023 0x180a10ec8f10439 0x23fa214c6090852) (w 0x148c600460392fa 0xc2e30b830a8c13 0x7da103c431040d 0x108c3e941f791da))) (q (q (w 0x1f4e4bd87e68847 0x30aa10ec97d0439 0x23243f447e78d42 0x1fb64bf87ec8fd3) (w 0x2032400c9851001 0x229c408480d9302 0x208e4c388229023 0x29f200cc85f0031)) (q (w 0x17543b2483587da 0xca241fcc7d1077 0x2c10248418472 0xf6c20948438022) (w 0x240798bec90a7 0x10543bd86bc913b 0x22fe3b987bc914f 0x23b638f8abd0a69))))) (q (q (q (q (w 0x23be3cc8a010e45 0x196a478c7c906a9 0x1484605465b8d26 0x1ba429186ee91fb) (w 0x240634f876491ff 0xf3a481c6ab0ec9 0x2cc435e417182e2 0x105c5018722920f)) (q (w 0x1b24161863d1217 0x2c58d497b8d9a 0x2fc24bec011002a 0x4c41b34a03860a) (w 0xfb43af4a7d864a 0x2fc6125836495a7 0x14d40b184fd0b49 0x306a600c113183a))) (q (q (w 0x4544764c0b8226 0x30ae4f3841291db 0x1a6a636c5230eb9 0x32fe33d8c7d8522) (w 0x45429a4cc18ce6 0x1ae633e86b89987 0x23b2662c0310401 0x44c62348ed86fa)) (q (w 0x2de438f4cc78aba 0x2aec4fc88370826 0x1f944104b798ffa 0x123c2d346838d06) (w 0x332635287649043 0x1c7a665c1850b4d 0x289a666c3550db6 0x245233fc6810cfe)))) (q (q (q (w 0x58c2d246818bb2 0x1c243ac4a27983a 0x33062478cc0999f 0x105a668c16318fd) (w 0x3e444e47dd8fba 0x334e1a5875e913b 0x2bfa66ac34b0e21 0xcc2a84aff82c6)) (q (w 0x1d6466a875e99af 0x247648e897c99ab 0x25f62f181290a95 0x2fe266cc0e30ee9) (w 0x11c43644bf98a4a 0x11e43654cdb88ea 0x4a42a74cdd8d9a 0x281e3528a0699bf))) (q (q (w 0x19ca670c6051901 0x33963528ce38c0a 0x1c6c39183390df5 0x33a638286e899cf) (w 0x13fa675c22f06d5 0x37e299853701be 0x16e63ef87ff0b71 0x1f7e34484890ce5)) (q (w 0x17b23ffc69d14dd 0x33b62098a6f9502 0x2f92677c12f180d 0x12542d34cf18312) (w 0x31ea67ac18919e7 0x1b5c5084cf78892 0x62424a85a899f3 0x33f6075816099f7)))))) (q (q (q (q (q (w 0x14d267fc6d70a69 0x60c2d34ac99592 0x11d43194d01892a 0x1e7c0d74d038c76) (w 0xfb41e84d05821a 0x342664385ec9a0f 0x342e1f686870ebd 0x17b2686c3db1805)) (q (w 0x29145bd4d0f8b6e 0x25ea522c69d0d0e 0xcfc1954d11898a 0xf5468ac3d11a27) (w 0x346622b854e9a2f 0x6ba68dccdb0a91 0x11f43ff4d1d950e 0x176c3b24d1f88ee))) (q (q (w 0x346a691c69d1a43 0x346e34e86871a3e 0x1ba2692c37d1419 0xf42693c705063a) (w 0x34ae13c8d2982ee 0x34b62d380f70a25 0x11042de84891242 0x3d41b34d2f8baa)) (q (w 0x19cc137869a9a63 0x9bc1e84d338cf6 0x335269bc3e91a6b 0x1a4c66a4d398d1a) (w 0x34f619183649a77 0x111a69fc5b70bdd 0x31f22e2c5c90b8a 0x31f6339867b095a)))) (q (q (q (w 0x8ea6a0c3950841 0x350e31986310072 0xdb41b5833d0659 0x351e3ab83d09a8b) (w 0x19ca6a4c36f0e5d 0x193c2234d4b8d12 0x15cc2b484469a9b 0x353e034827a8ad3)) (q (w 0x3546339867b0d22 0x324a6a9c64b0c61 0x111a6aac63108e6 0x27826abc5850afa) (w 0x1b224f0c525094e 0x1c4c3984d598d12 0x34b669685a29ab7 0x104a6aec3a70e69))) (q (q (w 0x10043af4d5f87ba 0x1c2c1c7872e9ac3 0x30f62448c3c9ac7 0x359634783f50ebd) (w 0x359e38583f10eb9 0x19e26b4c5db1991 0x3024346875f078e 0x3d41954d6b8912)) (q (w 0x1d4c6b6c3cd07a2 0x1d8c6b54d6f8cc6 0x1a943034d6b987a 0x35ce6b587651ae3) (w 0x1cc26bac32106d9 0xc541e74d77871e 0xd2c3894d7987de 0x35f6202875e9af7))))) (q (q (q (q (w 0xe6439a4d7f8d1e 0x1cd26c1c64d1b03 0x19443658d8584a6 0x1c4a6c3c6870d3a) (w 0x1ffa6c4c6590426 0xdc5f34d8b89d2 0x35662748d589b1b 0xf326c7c7011aed)) (q (w 0x364e1918d9184de 0x1d726cac5110ddd 0x128c2d14d978532 0x171c46f4d99895a) (w 0x176c6cc85689b37 0x129c2234d9d8a16 0x368619183ce9b3f 0x368e380831d0dd5))) (q (q (w 0x366e2b48d9d1b35 0x1d6a6cec18507a1 0xfa42104da58d2a 0x36a61918c769b4f) (w 0x34b26d5c5bf0bfd 0x36b66608c7d0882 0x111a6d7c2570cb1 0x11cc2324db18d12)) (q (w 0x147c5164db38972 0x36de2418d2c9b6b 0x9ea6dcc485088d 0x1c241804dbb8522) (w 0x24458d4dbd887a 0x1a3c3ad4dbf812e 0x1a2c17886cc9b83 0x371650a85ee9b87)))) (q (q (q (w 0x371e29585231459 0x330a54ec11d1539 0x11046db4cc38ab6 0x2b1466784469b6f) (w 0x36b62478dac999f 0x17bc6e4c80b0d79 0x34e669c84469b97 0x19ec6e6c065097d)) (q (w 0x36d26e7c6a70926 0x12146a54db58a4a 0x14c5a54d4b8d4e 0x20e42f64053850a) (w 0x1b6e36d8354850b 0x111a41cc4c50ffd 0x142c3734dd18a12 0x37562508bc69ba7))) (q (q (w 0x152a6ebc1891899 0x1b9a6ecc50f026a 0x61c2d54ddb8dfe 0x13545b04ddd8a22) (w 0x10ec2428c8289ab 0x320e28386e696c3 0x1a1c68f8bf9088d 0x378635087649bbf)) (q (w 0x14da6f1c32707a9 0xf142d24de58892 0x1c0c283875d0dda 0x379e3f288308ddb) (w 0x32c26f4c5590be1 0x11642f0854f01e6 0x18c423e8a3488b3 0x321664285f09963))))))) (q (q (q (q (q (q (w 0x1cd269dc4411a75 0x354a6f5c64d0752 0x1d926a9c6ab08a2 0x12a42234ded8bba) (w 0x37c608e8c1a9bdf 0x1afa6f9c6ab1bd9 0x1344528880b9016 0x337e5048cde9beb)) (q (w 0x2aa26fbc63f0d7d 0x113c2a44df98de6 0x2a4c69c4dfb8a16 0x37f638587309a73) (w 0x37fe3ac89e10e59 0x1d72700c111184d 0x1c143ad4e038e0a 0x381e07c85129c0b))) (q (q (w 0x1c4a704c3a50e69 0x38363978e0b8a4e 0x37262688dc914a1 0x1f2405c80b0be1) (w 0x18f435f44a5894a 0x28d63028a349c1f 0x384601a80f30401 0x33ca709c48f18c9)) (q (w 0x9e41e84cf38b5a 0x385e13b86769c2b 0xaaa70cc27307a1 0x14442d54e1b84c2) (w 0x16dc62f4e1d891e 0xf942db8c0298bf 0x38861c1893a9c3f 0x24da711c27507a9)))) (q (q (q (w 0x181433d4e2585b2 0x38a653f8a509c4f 0x1052715c73b1245 0x9e41ea4e2d87ca) (w 0x38c624784be9c5f 0x38ce2b2838319d9 0x822584c4e71611 0x16aa71ac2c50596)) (q (w 0xcfc1ea4e37830a 0x444714e3987a2 0xf4271dc933002a 0x2c71d4e3d82f6) (w 0x149c28f86e69c77 0x390604a82be9c7f 0x38fa721c27507a1 0x47c0e14e458c0a))) (q (q (w 0x904160411f82fe 0x2aac3fe4e479872 0x392601c82c09557 0x168a5e0c5251781) (w 0x1d72725c5a701ee 0x44c5874e4d8806 0x393e1158632961f 0x162a728c31d0799)) (q (w 0x339a2c4c589087a 0x24cc71d458b9bce 0x379e19383ce99cf 0x242e168863f1215) (w 0x12fc632809111c5 0x177424786a71bba 0x131426888571256 0x1ce449c873b1246))))) (q (q (q (q (w 0x338c3028cbe9c77 0x394e23e8446997f 0x18143528e451aaa 0x238c52b8d949cab) (w 0x1c043744e579252 0x8ac15c4e59863a 0xf4407a83cc9cb7 0x397e14986cc9cbb)) (q (w 0x39860778c3b11c5 0x20c4189873b0df5 0x26ca418c3350f7a 0x1cec39c89490646) (w 0x399656285a49cc7 0x16aa733c21f0559 0x36241804e6981de 0x136c25c4bdb97b6))) (q (q (w 0x39ae1a1832a9b13 0x153a736c67d0d79 0x2862737c5491c22 0x18c431d863d043e) (w 0x84416f8b249ce3 0x39d63bf82aa9ce7 0x127c2794e7784c2 0x2f565e58bd4893f)) (q (w 0xf5273cc33f0815 0x2abc20b4e7b86c2 0x39f60788204955f 0x16ac2d385211b3d) (w 0xca273fc4711b3f 0x3a0637786e70686 0x152c741c47308c5 0x142c3774e858aa2)))) (q (q (q (w 0x1b9c1a186ee9d0f 0x9fc5a54e898a16 0x3a2419486ee84ff 0x8d41b54e8b8a16) (w 0x80c10082c09d1b 0x10ac2168bc89d1f 0x3a460af81f49793 0x8ea557c377155d)) (q (w 0x3a4e318863b04a2 0x19ca74ac4ad0d35 0x25126ddc67b1b76 0x3a5e182830d07aa) (w 0x39fe2618e7f097d 0x19ea74cc455088d 0xcb41b34e9b891e 0x2c8c109824d1d3b))) (q (q (w 0x2cac4e04e9f9a8a 0x1dbe3d6876e9d43 0x1d6a3d6c4a709f5 0xb4465c4ea38686) (w 0x1ec63d882a89973 0x153a752c2ef1b4d 0xd4a753c47d08ea 0x3262754c7d5154e)) (q (w 0x1a746dd4c998cd6 0x3ab606988609d57 0x3a0a6bdc7551af5 0x3a0e2a8854b0066) (w 0x12242d384ad0cf1 0x3ac614c869a9d5f 0x3ace01880330c75 0x15442a5845517a9)))))) (q (q (q (q (q (w 0x18f435d4eb595e6 0x3ae61688b529d6f 0x203a75dc3d716a5 0x3cc0e14e779cee) (w 0x172c2d34ebd82fe 0x4c44ba4ebf82e6 0x131435e4ec1826e 0x14842d34ec38cfa)) (q (w 0x512762cc9b0a26 0x28420a2c007001e 0x4dc73e4ec78aba 0x144a764c36b06ca) (w 0x88c4d74ecb8a42 0x111c2838e649d9b 0x170c6368e649d9f 0x18ca636cba7087a))) (q (q (w 0x87c1544ed18c8a 0x3b5604081c29da7 0x36c276bc6990ebd 0x193c3644db1965e) (w 0x86c729872e9db3 0xca2729c32914d2 0x128419f86790786 0x3b6e34687590eb6)) (q (w 0x1d6c2ca83c30cf1 0x1d5c5c74edd8eb2 0x19ec3b185a6971f 0x19842cd87649dbf) (w 0x1d741e28ede9dc3 0x163c3ae4b8f971e 0x2e3c33183c30eca 0x1cbc5348edd1dc2)))) (q (q (q (w 0x3b6c217844708fa 0x1bf437486e701f2 0x3b741944b8f9c7e 0x3e45c7821b0c2a) (w 0x2e3e37e86e90dce 0x210c34783f50eb5 0x1cb4534833d0c26 0x3e45c78731182a)) (q (w 0x1bf437486e7085e 0x19d4251867a971f 0x254439d89d29db7 0x3b7e39d899c9dbb) (w 0x1182771c73b12dd 0x9dc6e78e930a7a 0xb445c1453d800e 0x2044cb895d1707))) (q (q (w 0x21c4304ee581a6 0x55c01d4ee79196 0x161c22f8ee50166 0x1fdc2ea85dd0bbe) (w 0x19cc29d867d0962 0x38fc223863d0eca 0x184c5e186e7085e 0x11f432c825704ba)) (q (w 0x3b9c25785a68167 0xf9475c4ee58102 0x3ae64db88ad12c2 0xaac774c2d112b9) (w 0x3ae42f6880f0efe 0x169c2d685bd0b92 0x97412b8ee50aa6 0x38fc23e84470cb2))))) (q (q (q (q (w 0x3bae30986e7085e 0x3bb635f84d110c1 0x15bc0a1845f0075 0x3bac625445f8b06) (w 0x47458e89a49dd7 0xabc3d9877906b2 0x24dc46b89c70446 0xc146258ee51dd6)) (q (w 0x10bc71f84470dd2 0x95c12e86130dce 0x161a772c47d0cb2 0x4e409285a70b7a) (w 0x184c217847d088e 0x16f42e48eb89dd7 0x282c4128eed0b4e 0x18f44cb89df0556))) (q (q (w 0x11f4309842f088e 0x3bac0e180930102 0x3b9462586e71c7e 0x122405987630d4e) (w 0xf2462d83c30842 0x2e3c130827504f2 0x10bc71f84470e56 0x84c19482570c26)) (q (w 0x1b9c07c847d0cb2 0x3b3449740b38dd2 0x3b6c3b18eae9d73 0x10bc71f847d088e) (w 0x29ca766c6130dce 0x263411182d1023a 0x232c495899512ba 0x235c6f889a49dcb)))) (q (q (q (w 0x34c0408ee5126e 0x47429a4ee583e2 0x257c65c88869dd7 0x1e543fc87d51dd6) (w 0x2aba777c1b10f32 0x21d408a82d10446 0x3bbc46688c711aa 0x117c04089971256)) (q (w 0x1fdc772858308bf 0x5ec33c82050962 0x142c2cb8cf5030a 0x154c27e842f0912) (w 0x1b9c07c82130652 0x1a9c35487630dd2 0x9745e181631db6 0xca476683c50842))) (q (q (w 0x95c37480f90426 0x111c059872b0cb2 0x1b9c2178e3f08fa 0x12245df40b38c26) (w 0x96422f47f78baa 0x19e4348800b074a 0x58c1e48185040a 0x2f0424487f719ea)) (q (w 0x2cfc41f899317ae 0x17542c187650d52 0x13f4217857f0d02 0x1cbc534833d0aa6) (w 0x142c37480f90166 0x9bc33c42598dce 0x161c1d488430d22 0xcf421d84430912))))))))) (q (q (q (q (q (q (q (q (w 0x20fe0af858688bf 0x2efe08a8c411985 0x268c4d78935111e 0xd4c5588cc29d9b) (w 0x24ac4c688850446 0x1aa4766898f122e 0xc142cd848f0eca 0x2212558c36f09fa)) (q (w 0x263448a898f177e 0x1d8c3538bbf9256 0x20fc2c28ab11a66 0x2e3c285825908be) (w 0x38fc27e842f060a 0x2cc3978a6906de 0x2ce37486e701f2 0xcf469b83a51085))) (q (q (w 0x1c5f38e9284b3 0x2cc435d445f84f6 0x5a44544ab19012 0x3b364a28cc39196) (w 0x2524772c73b136d 0x22a45588d0e9ddf 0x37c446b4ab1933a 0x3b347778ab1160e)) (q (w 0xafc161892b0c7a 0x9dc1028eb3046e 0xc741a081a708be 0x1a443268843067e) (w 0x355430a867d0962 0x177c6728cbf0cf6 0x16742c785d50bba 0x3324352853b0b36)))) (q (q (q (w 0x13f42178b8f0c32 0x154c37486e701f2 0x19cc25484f088bf 0x1d8c2f9859b0bba) (w 0xca229dc4770dce 0x367c33c82130792 0x2cac24484a90cb2 0x10bc41f84f10e5e)) (q (w 0x9ea41fc47701f2 0x1a41e48329042e 0x28e425485a70cf2 0x20fc2fc899317ae) (w 0x1b9c07c842f0a16 0x1aa448a8e3f0dd2 0x117c059853b0eca 0x2cbc129872e8167))) (q (q (w 0x185442184470caa 0x19cc33d8e5904de 0x1a743ef859b1ca6 0x10bc71f80b3192a) (w 0x2ce37486e701f2 0x117e34e868b0ce9 0x1aec49b8c591349 0x1f543ec87951662)) (q (w 0x474613453b882e 0x19d477086e68bf3 0x210c534826f0cf6 0x184c60a8731067a) (w 0x10bc07c80b30e5a 0xf4241fc6e90dce 0xa6c14b86790b42 0x31844ae4a3984de))))) (q (q (q (q (w 0x2ac6465898d1256 0x22a44ae8c5d105d 0x265c4ef8eed133a 0x49401d8093131e) (w 0xeac1eb83f31562 0x9641e885ff040a 0xc142d08595092a 0x210c137863d06de)) (q (w 0x29a42178613067a 0x235a12ccb3f01f2 0x1aea558c9370bf2 0x30a444c4b079dd2) (w 0x1e7c0d888dd118e 0x2ac4583882f13f2 0x2334168853a9563 0x14ee55889a512be))) (q (q (w 0xdbc29d83a7177d 0x34c773453b9896 0x17fc625853b0102 0x58c2cb818502f6) (w 0x19f414c829507a2 0x374c51c82590cf2 0xc0423a847f08f2 0x1d8c35486a70d4a)) (q (w 0x210c137845f107e 0x29a419e863d0c26 0x2cc3988c150e5a 0x13f42178305171e) (w 0x2ce37486e701f2 0x169a12cceb107a1 0x14ee036806918fa 0x200241fc6a917c5)))) (q (q (q (w 0x28e64df80110016 0x2ac633e85ad15a5 0x2cfe17082db0015 0x2efe17082db1085) (w 0x2534008800b11cd 0x80c10082b897c7 0x317610e80110016 0xc40318e5d0fd1)) (q (w 0x3312630c2bd0572 0x331615e82b900c6 0x80a5f1c01517c5 0x6041e84df1843a) (w 0x3ac672e8cc49ca7 0xf4262ec01518b9 0x31741338eb19d62 0x1fa2770c8c911a6))) (q (q (w 0x54469800b0022 0x14ac3884eed91a6 0x3bce3af8ef18eb6 0x2c008801511d5) (w 0xb7c6624ef592ca 0x4ac1b64ef78d46 0x23fc52e4ef98466 0x2944754efb8dd2)) (q (w 0x3bfe35182b89dfb 0x25f277ec09f1df9 0xa1438f497d82be 0x5f40c088ea850b) (w 0xf5414683ce9e03 0xcf41ad83ac9e07 0x3e42d54f05849a 0x3c2668184609e0f)))))) (q (q (q (q (q (w 0x18ca785c6050c75 0xd141e64f0d8c0a 0x94c12682b89e1f 0x1a3c7788d649e23) (w 0x205430f4ef187ea 0x3c561fa8d6c9e27 0x1d625d2cba50e21 0x9ac1604d979b2e)) (q (w 0x39ce3518e729e2f 0x1a3c33a4f198d2a 0x3c76354826b1e37 0x3c7e1338b9507a1) (w 0x1c3a787c33d1e1d 0x13444cb470f974a 0x39be0af8e6e974b 0x3c860fa856f0761))) (q (q (w 0x1b3a791c6a90ec9 0x13445064f2589d2 0x152c39486ea941b 0x3ca634386ca9e4f) (w 0xae4052824d0481 0x143c74240a5857a 0x3cb609d8aee9e57 0x2bba797c23306d9)) (q (w 0x4ec2f1808d0126 0x3cce35286389e63 0xf3a79ac0330385 0x2c40e14f378656) (w 0x4e479a4f399cfa 0x9b41e84f358bc6 0x3cde5a28f369e77 0x21b25d4cba91331)))) (q (q (q (w 0x1d6a79ec8710de6 0x1aa43d24f3f8dfa 0x3d0613a867a8f4b 0x3c427a1c6eb12d5) (w 0x295c77d4f4584ea 0x3d1e00780170012 0x37227a4c2751dfd 0x318c09f4f4b8aca)) (q (w 0x8dc15f4f4d8a96 0x8a47204f4f9d66 0x8a404a82b69c83 0x13ac2234f5185c6) (w 0x1b0427844e589ca 0xafa275c4a908f2 0x1d8c360c02f006a 0xdac1b28e7d1ea7))) (q (q (w 0x3d5e562875e9eab 0x23127acc28d0522 0x3b827adc73b04de 0xa543548211042e) (w 0x9ac22f4ee18532 0x1cc423e8bc29ebb 0x2f0c39a4f5f8e5e 0x3d7c3898527087a)) (q (w 0x12540bc85a69ec3 0x13dc21d84f89ec7 0x13e612986ca89ef 0xd2c6198069079d) (w 0x25c3f44f658686 0x18fc35d4f678122 0xbc417b8eec9ed3 0x38f61fb8e3c9ed7))))) (q (q (q (q (w 0x111a7b6c3ed0841 0x23143ef831d11fe 0x232439c873b11b2 0x334c5bd4f6f91a6) (w 0x3dbc46e8cd38d0e 0x2e7e34f8b9e9edf 0x3dc6322869f0d95 0x232a7b9c69d19b9)) (q (w 0x1cf446c4f7589b6 0x13a43ac87031eef 0x3d5c1fa88c51526 0x232446986951eea) (w 0x3d5c1ff840503e2 0x232446986951eea 0x3dee035818a9ef3 0x176c28285a31cca))) (q (q (w 0x15642b288cd10ea 0x2324365863d190a 0x148c37888db11a6 0x333c34e85c30eb2) (w 0x13bc27388cf088e 0xfd420282931ef2 0x23242628f751eae 0x1d6a277c69511a6)) (q (w 0x2b12282c70b07e2 0x1a1c2824f758c9e 0x3df64f087fe9ef3 0x194446988c91b0e) (w 0x3e061d28f6c9eff 0x17fa7c1c3f703d5 0x20e42f84f8589d2 0x1b2a41cc7db14fe)))) (q (q (q (w 0xf5c20a82c30d3a 0x154c34388390ebe 0x3db241cc6511efe 0x20e44638f8785ea) (w 0x1ca67bf8b7b0e52 0x1d7c5698f6b1f05 0x160c27186930da2 0x232439488cf17ae)) (q (w 0x361c7bf865111a6 0x3dda394cf791dda 0x305439488c50dfa 0x20e6385872c8e53) (w 0xd147b5cac50eb9 0x1c2c46988c91eef 0x1a1c3ad4f798c9e 0x20e47bc87309eff))) (q (q (w 0x1ca63948eed0e16 0x193c562872516f5 0x20e639488d31192 0x1ca446988c91ef9) (w 0x2a642f84f799072 0x2fe41eb84e9119e 0x154c46988c91eae 0x1b144638477098a)) (q (w 0x2a663ff82c305ea 0x203c4fc8d490825 0xe943974bf98be2 0x1d741eb8bf9118e) (w 0x2f5c22388cf0e12 0x232454c86cb0d26 0x11dc262855311a6 0x1ca4776869d0ffe))))))) (q (q (q (q (q (q (w 0x2dea394cf791072 0x1ca67bc87290e16 0x169241cc4ed088d 0x11cc5034a9982f6) (w 0x3c6dd4bf988fa 0x3bb4117822b0652 0x1b9c377870118b6 0x352630286a51192)) (q (w 0x3e43f485dd0a75 0x1fa42ee853c8a77 0x3bb411785110d4a 0x352429d86e90e02) (w 0x12a430286a51db6 0x1214672868d0d22 0x23244698e45088e 0x1b9c29d86e88a7b))) (q (q (w 0x1c9429e86328a77 0x1214672868d0a76 0x232472284471a96 0x117430286a511a6) (w 0x322c776453b88a2 0x14f630286a50e02 0x12a46e7c5dd1b9d 0x3de62498ce50c0a)) (q (w 0x2e3c18c8c8f1dd9 0x1fa42498f79197e 0x14f4374884901f2 0x117430286a50a76) (w 0x1fa42428dd08a77 0x14ec148827119c6 0x117435288d31192 0x14243f4453b88a2)))) (q (q (q (w 0x19ec76d8493088e 0x1a9446988c90a76 0x1426228845d0c0a 0x3bb429dc64d0c65) (w 0x121467286911a92 0x1bfc38084471db6 0x234c46485090dce 0x114422e86050d4a)) (q (w 0x14446e787e88a13 0x3394254868d1902 0x18144698441090a 0x23f42838a2c890b) (w 0x11442848485088e 0x181446988c908ba 0x14262ed8eb4890b 0x1fa2242c4851195))) (q (q (w 0x237229ec511092a 0x15744764d498e76 0x1a3c5358b0091db 0x1ba418c8c8f1dda) (w 0x181435286fd171e 0x1a243238446991f 0x197421d8cbe9b9f 0x1c046e8c7051b9e)) (q (w 0x3bb418c86e911fe 0x9dc1388ce51d26 0x234c464800700da 0x1814352863b04a2) (w 0x1fa2138c485140e 0x1ba413d80f9046e 0x39663808e590dce 0xc743f4823704f5))))) (q (q (q (q (w 0x3ad637386e901f2 0x396475a87071ba1 0x232414886691dda 0x1a9431d825111a6) (w 0x9c42428a070c0a 0x9ec2d083ce9ba3 0x32041a58dd119c6 0xd0c38288d30e0e)) (q (w 0x9c410b8e591d6a 0x181435284850c76 0x2a3e54788ce99c7 0x338c14f873b149d) (w 0x85c75a870511ba 0x9c424286050c76 0x21043f44a4f8d4a 0x293c7ad8eec9083))) (q (q (w 0x1814352863b04a2 0x3a4a671c485140e 0x18ec4208009064a 0x9c41358d951083) (w 0x9445278eed04de 0x281c30286a50c76 0x13bc3664d95890a 0x1344547887489df)) (q (w 0x1c7435f837d06f2 0x1ecc5058a01104a 0x230c42782d30552 0x1fa4759823901a6) (w 0x19746ca847908fe 0x1bf446d84ef11ae 0x1ba43788ce311ba 0x9ac13788c11082)))) (q (q (q (w 0x293c776828b051e 0x18f413082711ba2 0x1a9431d8251043e 0x9c62428a070c0a) (w 0x1ddc2b088330df5 0x190c391871d0592 0x2a9c59888370d76 0x21d41be83530f8a)) (q (w 0xa7c749803502c2 0x18ec10f88d1117a 0x8dc29e45619186 0xcf41a085611182) (w 0x1b9c37483050632 0x3bb423f832f0e0a 0x236c46b865d1962 0x1d0464786870d1e))) (q (q (w 0x94431e86d311a6 0x19ec2428a070c76 0x181413886750cfa 0x3b84194453d8d4a) (w 0x2cea2b0c217046a 0x34c4278ee705a6 0x18f44208b6d0926 0x121431d821f140e)) (q (w 0x9c433a867d0cf6 0x190e46086a50c0a 0x9941b9837b0edd 0xaa4156835300ae) (w 0x1aec417877f0f92 0x3acc069884f05a6 0xecc19188c31d26 0xc142b088c10c86)))))) (q (q (q (q (q (w 0x11e423f87150dd2 0x22f446d865d087a 0x94410f863d11a2 0x19f42428a070c76) (w 0xa5413e821711ae 0x14f476d869b0536 0x1a9430282710cea 0x111c37f8c8286f7)) (q (w 0x3b6c2428a070c96 0x234c30286a504e2 0x3dba1bdc37b1192 0x117c6e78eed11fa) (w 0x234c464837b0c8e 0x1214503863b04a2 0x1a9430282710cea 0x3bb418f88fe86f7))) (q (q (w 0x234c464845f1b9e 0x1214503863b04a2 0x1a9430282710cea 0x1bfc51a447f86f6) (w 0x111a29ec6a5087a 0x1a3c29e8c810c96 0x3e418f86e71dda 0x18ec12888d31192)) (q (w 0x3b6c33a8485140e 0xdec30286a504e2 0x1a3c38a437b88fe 0x1c1434d453d9dda) (w 0x111c325853d042e 0x11fc1bd86e911fe 0x94413886751db6 0x18142428a070c76)))) (q (q (q (w 0x9c646988c90d4a 0xfec1bdcd491189 0x1d8c25e447f87ce 0x1cd446d44858976) (w 0x1b3a25dc5530ab2 0xe546d344bd8d42 0x1586599891a8a7b 0x190e4aa855d10f9)) (q (w 0x191e49d855d10f5 0x210643c855d1045 0x222245ec3950e69 0x26d2460c5590aba) (w 0x234646088950ab6 0x246e4cf8565110d 0x1b8c51ac0f90659 0x110427a4a4f8686))) (q (q (w 0x246c4d44a8f887a 0x156c4c64b3391a2 0xd0c1b24b3b910a 0x323e57789749907) (w 0x32c62a4847518e5 0x338e16d83ff0841 0xae26cac5e10ec9 0x3c41964dcf80ca)) (q (w 0x25b26e8c36b06ca 0x9dc5304e598ab2 0x373e6e782be94c3 0x236275ac4b100f9) (w 0x149c6d8427184e2 0xafa6d8c7350e5e 0x1cd2770c25704a2 0x1cb27b7c54908ea))))) (q (q (q (q (w 0x185c22286130b0e 0x9cc73e4f79887e 0x16927bec3cf07a2 0x9d46194f838b5a) (w 0x3e2e0b4889e9f13 0x161a5e0c56d1781 0x38427c6c43b0882 0x14ac6bd4e11885e)) (q (w 0x18603084a49af7 0x36fa252c6131785 0x176c4ed4bc3813a 0x1f7e34e87de93b7) (w 0x32ca57ac6a915e9 0x4ec7604cb38d3e 0x29662f18a589b7f 0x3afa5dec5e11779))) (q (q (w 0x230448d4ebf8bbe 0x246e2168dd49183 0x32a204dc09b1ecd 0x177c08f4ca98e06) (w 0x210e00a8842823f 0x3af2418c6d91061 0x177448a4dd58bbe 0x396e3568e5a9d7b)) (q (w 0x3ca2760c2191e31 0x4f47974f198d3a 0x37ee2f08dfa9e53 0x2982778c2171de1) (w 0x15cc7b74a618d52 0x294e0068a529e5f 0x36f2640cb1f1901 0x1abc7234dbd888a)))) (q (q (q (w 0x337e2f18cde9c8f 0x31b26cfcba71b3d 0x2cac7af4c6d888a 0x246621d89189ebf) (w 0x19fa6acc69d1ab1 0x1a9c6d6467f8c1a 0x1bb62e186ec9b5b 0x3c8273fc5dd1cfd)) (q (w 0x2e9c5ea4f2182be 0x50c004814697ab 0x51e2ea89208287 0x210a490c5dd1819) (w 0x17646524843843a 0x32963538cc0981b 0x32fa660c5c71ad5 0x8647394cbf8d4a))) (q (q (w 0x24662ee89189ad7 0x35ca6d6c5dd1b59 0x78c0a14d738b8e 0x25345f1414383a6) (w 0x23fc38a86e897c7 0x335e0178cd69ce7 0x3d9e00380090315 0x1082586c6ad1619)) (q (w 0x317448e4f6f966e 0x1b3c36686130532 0x3e461c584209f1f 0x2f5c65e4f9398ba) (w 0x4c00b88ea9f2b 0x3e660988c209f2f 0x3e6e040821f057d 0x3e761c8838b1239)))))))) (q (q (q (q (q (q (q (w 0x3e7e19680091645 0x3e8630986150d95 0x3d7a7d1c02f06d5 0x9a41064fa5846a) (w 0x3e5c18c83251dea 0x3e5e10e820084d3 0x3e941b54fa78022 0x18cc681865c9f4b)) (q (w 0x273431f89d89f53 0x3eb62ef87649f57 0x110429084f50bfd 0x1b413d4faf887a) (w 0x1d6a7d8c6750ce6 0xd2c3974fb38832 0x1abc0548b549f6b 0x1cbc1a1836696ab))) (q (q (w 0x19d476d869a9f6f 0x272431f89d49f73 0x3ef600a8e8e9f77 0xb8410e8b3f0022) (w 0x544114b3f85b6 0x3efe4e0800b0022 0x34c2784cf090c75 0x124c3b44d318262)) (q (w 0x124473f4fc1800e 0x36fc2f18af29f87 0xf427e2c00d12ea 0x13ba630c27518c2) (w 0x148c2a544ef8d2a 0x4fe077813e9f8f 0x169a7e4c26b1dfd 0x12c403f4fcb8baa)))) (q (q (q (w 0x3f3603183d08963 0x3f3e1f483e718b9 0x2e6a7e8c2ef0a79 0x4bc1b34b9b85ea) (w 0x3f5633386ca9fa7 0x3bea7ebc5d70ec9 0x1a543af4fd98646 0x1a543878da49fb7)) (q (w 0x3f7e14883cc9fbb 0x19fa7f0c0370281 0x92c69e44cf899e 0x1bcc4e24fe39b52) (w 0x81a7f2c9c1137e 0x18440058011002a 0x3fa618a88429fcf 0x447f5c0150401))) (q (q (w 0xb6c6d34fed843a 0x3fc629187129fdf 0xf9c59482b10841 0x3fd631e87369fe7) (w 0x2f6a7fbc2e10841 0x10ac25c4ff98a56 0x18fc38e4db39b66 0x61c78383ce9ff7)) (q (w 0x9d43548eb09e0f 0x10b421b8d329ffb 0x17742d54d338862 0x40062858c629fff) (w 0x59e0b381650ee9 0x1fa2801c17b0b4d 0xf42802cb2d1486 0xaf2803cfe907e6))))) (q (q (q (q (w 0xf52804c6a305d6 0xc541e55007a00e 0x254160500b87de 0x19dc6b88678a01b) (w 0xbb41798fe89ae3 0x404607783d4a01f 0xd41b3501386ce 0xd9a80ac3231a7a)) (q (w 0x405e01a822d1fd2 0x1d7280cc3470dd1 0x2f1a80dc6090b2e 0x152c2a88af308e6) (w 0x9bc5248ef0978f 0x1494398501d87d2 0x4ac0b0501f8e12 0x3e8e0188fa2a043))) (q (q (w 0x408e23c84770e69 0x15bc812c5830281 0xc8c18a8712a04f 0x40a611982c08e27) (w 0x404a805c1772015 0x1aa433d50138642 0x1e943548b6ca057 0x3ee414a8674a05b)) (q (w 0x40c6169884ea05f 0xd92819c13506cd 0x13f47c15035846a 0xdac1178fe89f07) (w 0x18fc30f503786ce 0x383670688bca073 0x4f41b5503b8ca2 0x33160c38cc4a07b)))) (q (q (q (w 0x119281fcebd1195 0x177424789210856 0x410639c827088cb 0x410e3978e0b0e69) (w 0xdf42ae81151431 0xc3618683549433 0x41167878f111fcd 0x411e1c783991fcd)) (q (w 0x2c72824c3f1079d 0x21e2825c06900da 0x1042826c131026e 0x5443c504f94e2) (w 0x2234005888d0022 0x414e3b18f4ea0a3 0x41561cb822706d5 0x415e00a800b0405))) (q (q (w 0xd9c1a2824d043a 0x3f9c739505986da 0x23d282dc3950722 0x264c00a80110016) (w 0x1b3c34984f2a0bb 0x88c495505f8d96 0xbd42105061932a 0x4c2168dbaa0c7)) (q (w 0x111c3498f56a0cb 0x1bf4384860720ca 0x1d6c361872ea0cb 0x41a618b8364a0cf) (w 0x3b241b5812b03d9 0x419e8338420a0d7 0x44005820316ed 0x1c2c7f3821d002a)))))) (q (q (q (q (q (w 0xbbc83190670c2e 0x2f8a831c69d0842 0x28e41f690678e7a 0x547f3884315f6) (w 0xfec1ff87171d42 0x1bf43975063a0c6 0xbd43288f18a0db 0x139c2235063a0c6)) (q (w 0x200439e88e6a0df 0x41ce1f683cca0e3 0x80c5bbc69d16ed 0xe7c1d2821d1fce) (w 0x9ec5bb5075a0c6 0xe7c1d28fe70766 0x1d6a83bc29f20c6 0x41dc4a6907987da))) (q (q (w 0xe7c83a800b0c2e 0x41d63439063074a 0x185c3098fb31e31 0xe9434390750022) (w 0x3c627d9d063073e 0x3ecc00a86130832 0x1d6c831839f074a 0x1a1c7d980150c2e)) (q (w 0x3ece83183a5073e 0xba43518fa118b9 0xe941cf8fb3123a 0x1c9c78c4fb3a0c6) (w 0xffc17790630eb6 0x2722393c6871f66 0x4444434fb38e7a 0x172c0f64887823a)))) (q (q (q (w 0x5400588faa0eb 0x44c4a350778022 0x24b283dc87d118a 0x24b6443887b0226) (w 0x41da83ec0110031 0x2b9c1555077935a 0x41fe00a8a3895cf 0x420649d82231395)) (q (w 0x169225ec4e10979 0x176c2858bcb178e 0x11d423e89da89c3 0x11c423b89daa107) (w 0x421e08e8356a10b 0xab4154805704fd 0x422e0958e7ca113 0x1b5638e86d50c3d))) (q (q (w 0x296c30f86f11405 0x28043bc88170e3a 0x280e1c1890a8e3b 0x187a78dc26f1e35) (w 0xb4420a48199032 0x423e80b836aa11b 0x263a848c39506c9 0x1cf44d950938bba)) (q (w 0x386e3da8e1aa12b 0x425e4db87391365 0x426616780871631 0x13a3dfc7bf1065) (w 0x1cb2027c47b0186 0x25a2061c6170c26 0xae223dcbb313be 0x3202419c3cd06b6))))) (q (q (q (q (w 0x426e218842f0872 0x42761d083a920b9 0x32e284fc3230dd5 0x38c25c4c3771712) (w 0x251a718c6a70bba 0x112449050a18e76 0x429639c89a6a147 0x1aea853c5af0fc9)) (q (w 0x15c13248299052 0x42ae85289aaa153 0x42b62d985af0fd5 0x42a615490a90559) (w 0x34f47398f651c21 0x30141918c1f1482 0x16cc8534a419fb2 0x8e4095836aa14f))) (q (q (w 0x42c63698dd0a15f 0x3ea2845c4952115 0x2082859c6331dc2 0x88c30f482182f6) (w 0x2b6613c8ad8a16b 0xaf2850d0a11355 0x1cf44d350b784ee 0x17bc0b18c74934f)) (q (w 0x42ee7598f08a173 0x1cba3f3c48f0fcd 0x160c39850bd8c8a 0x1814115853aa17f) (w 0x58c73f453b8d52 0x22ae0b488aaa183 0x19da861c0690315 0x2462862c6890912)))) (q (q (q (w 0xe7c39850c789a6 0xcf457c50c98e02 0x192478c50cb867e 0x2d363788b4ca19b) (w 0x2b12867c5bf19a5 0x1baa868c75719ba 0x1e540d850d38b1e 0x1e541de81aea1ab)) (q (w 0x1e641da8beea1af 0x13642ff4bef835e 0x436e4d38946a1b3 0x169286ec33f1719) (w 0x1aa47d650df8baa 0x438e3518764a1c3 0x12fa872c6fd0eb9 0x1ae23d6c9e30f5a))) (q (q (w 0x1bc42ff8759098a 0x33747ab46b98aa6 0x2cbc2568446a1cf 0xbe425e50e98d9a) (w 0xabc0d58358897b 0x43b675e898ca1d7 0x2e3a877c70909a9 0x177c0e150f18c0a)) (q (w 0x1a7c6118b9ea1e7 0x3374654906ea1eb 0xb0c156506f8d9a 0x22c0448772a1ef) (w 0x43ee07c8328a1f3 0x43f6343869d0d99 0x43a287fc92d1199 0x20ac15550e98a4a))))))) (q (q (q (q (q (q (w 0x440e3028f08a203 0x19ec5b680691cfd 0x441e1358676a20b 0x442614582950ced) (w 0x1b3436786971a99 0x139e27388388d2f 0x399c1b546978d2e 0x29ec3ea810d1416)) (q (w 0x1b0473e4839882a 0x8d474683651b9e 0x3d7c1a18f608d83 0xd1c1a2875a9a9b) (w 0xc6438290d29ccf 0x3d566e78f54a1a7 0x25d2885c7df199d 0x11f46d7510d8242))) (q (q (w 0x3daa6d7cad720da 0x11f4398510f8c96 0x44466b1870b0cb2 0x1814889c31919d1) (w 0x16b433e88dea22b 0x154c31e8c030d76 0xd9288bcad720da 0x111a88cc33f068a)) (q (w 0x89c6e846538ca6 0x87c086836aa237 0x1984696511d8366 0x36c4365511f8e12) (w 0x25ac52d89389b63 0x448e1bc8412a243 0x7c2892c379113d 0x22fc18951278bbe)))) (q (q (q (w 0x44a63a18aa8917f 0x20dc209874d0e3d 0x44b613a82bca257 0xde420983d718c1) (w 0x1e7c4958c59118e 0x23ba630c80f13f2 0x1b3c1bc8c590c7a 0x2e944ae892b1196)) (q (w 0x177463085f1098a 0x17744cd48ef8102 0x69a477c8ef18c3 0x15646304eb59d6a) (w 0x71489688ef225f 0xb3c5b848efa24e 0x44b62ee892a96e3 0x1e54898cc591195))) (q (q (w 0x2dc44ae51338faa 0x44b42ee8ee72266 0x44de625913598c2 0x23be89381c511de) (w 0x21463f8cd91dd5 0x23cc46587eb0106 0x14642d984cd12e2 0x1c7c2f685f10c16)) (q (w 0x2aec5008a7f0e46 0x1f5c3ed91330f2a 0x25741bc84170faa 0x20e161912d0bba) (w 0x20c042c5dd1339 0x714477912f18c2 0x87c1534083a24e 0x4341e8836b04c2))))) (q (q (q (q (w 0x6c40d983d702c6 0x27e43bf879f082a 0x18f43a1871a91df 0x9cc47a4cd98d9e) (w 0x89c11990072273 0x2cb44c989731eaa 0x2e9289dc5dd02f6 0x17b42f884c519b2)) (q (w 0xb3c477880f107a 0x232c2ee913b1896 0x8cc89c4cd98bba 0x3b9c62582bf057a) (w 0x2cb42ee8cd90102 0x44e62ee895c99b3 0x3d5266ccc6119b2 0x21289dc00d0466))) (q (q (w 0x9cc6944cd999b2 0x9cc805905c9a53 0x265c47a82df05ca 0x290c5968a510bba) (w 0x34a42ee88f4a017 0xb0289eca43165a 0x4154139810d1466 0x3bd446388eb0496)) (q (w 0xf5c1f78293082a 0x203c4fc879f227a 0x290c1618b2d2016 0xbec14590069467) (w 0x44f639c8998a017 0x264c805824b1a7a 0x3364519817b0bba 0x1ce44b54a33810a)))) (q (q (q (w 0x20c8978a3299b3 0x17b2897d127038a 0x1d3638f84130e9a 0x1e5450087d51006) (w 0x20dc3a6513f8f32 0x1f1c5538a7f0faa 0x31647cd90868e9b 0x2aa437c83129f37)) (q (w 0x141eb87bb1bf2 0x8c18280e1079e 0x421c1aa816300aa 0x213c08e8c5918fe) (w 0xde489f874d0bbe 0x214442e83b310ae 0x162ac885b10e2 0x44bc3ddc5dd10c1))) (q (q (w 0x217655f908690a3 0x20c002c00510dd 0x99c0548df08107 0x2c846ba82b9057e) (w 0x3a3c7a389be957f 0x41646fc821d1fce 0xf5c1f982b51e8f 0xd6c11983cf07aa)) (q (w 0x2afe1b78b21157e 0x2c8615c826720b9 0xfcc15a82731e8d 0x8cc1e783d507ae) (w 0xdbc55f8b2106b6 0xb7c4e74abf82f6 0x2c866ba8bf31472 0x8cc1588a8b07a9)))))) (q (q (q (q (q (w 0x29443798b2106b6 0x1f6c5008a7f0e3e 0xecc16184170fae 0x17b255fcabf06de) (w 0x280453f871f0e86 0xb3c20b87d70fb6 0x7c41b78abf1896 0x99c1f98832957f)) (q (w 0x8041b64b2198ba 0x87400a800b0022 0x38a43ed4f479fd2 0xb0c16f841713a6) (w 0x2c864e2836f1642 0x274c262900b0d9d 0x29442f881630c7a 0x280453f81b10e46))) (q (q (w 0x1f543eb87db0f2a 0x312c1678087082e 0x271446e8f471642 0x7c41b78559157e) (w 0x2c860bd9006957f 0xa3c0d34e2984ce 0x58c803d0072017 0x105c3ea87950362)) (q (w 0x38a462582cf010e 0x270446d8fbf07e6 0x38a60f8836f157e 0x5ec803c3f3200d) (w 0x38a44b28ef520b3 0x15644cd4e2983e2 0x38a28a0c5ed225f 0xe5c0ac81550bbe)))) (q (q (q (w 0x38a64288083071a 0x3d1c2ef905903e1 0xe5c1c68e2910ce 0x21440aa81590106) (w 0x3d4404788e28107 0xb8c13a82bd1cba 0x31fc62f889890a3 0x58c4288379227e)) (q (w 0x104a428c5591c86 0x1f5463f85ed0326 0x1f1c553879d14fe 0x28045d6825e9c53) (w 0x3e6c8438799043e 0x22ec46e83791c52 0x11c2058851127a 0x1564109821105c6))) (q (q (w 0x31fc57f835490a3 0x4741bc913f0e9a 0x15642058eed19ce 0x2eb639c893895ff) (w 0xde447181871bc6 0x448484d8a569f37 0xf541eb83051bf2 0x6c43f4505987a2)) (q (w 0x1d3482c8163030e 0x23c10f8f9b227e 0xaf415c8081012a 0x388a7cdc2dd04ce) (w 0x4640295059863a 0x6c40d781950236 0x1ce449c905902c6 0x17b4407879f0f26))))) (q (q (q (q (w 0x230c2db83e51c3e 0x24c44708927113e 0xcbc2ac83790702 0x41646fc893880a7) (w 0x1e920cac89f07ca 0x421c0408793843e 0x1d3489f819518b2 0x226444f8cd10ab2)) (q (w 0x2bfc029913f18be 0x102a029c5591f36 0x6561e783d5051a 0x14e42880530109) (w 0x20c0e681d918c2 0x1db43c7816e90a3 0x224470c0e10f1f 0x6bc452889b0442))) (q (q (w 0x317c84383550366 0xde408e913f0e9a 0x317a110c559225a 0x884461889906f2) (w 0x1d361d980850ab2 0x316463f816521f1 0xdc44078e350f3e 0x16dc70f8c5f0bda)) (q (w 0x312c3a68c609133 0x7340ec913910a2 0x6241ea48518106 0x89c16e8fe9114b) (w 0x9cc04782c1057a 0x24c64588811124f 0x2bfe69e8dcf1001 0x28e4400808f1e3d)))) (q (q (q (w 0x388a668c1950646 0xaf2668ccd1062a 0x43404083670792 0x37e60b181af0362) (w 0x33446fc81892009 0x1e7c39c8aff044e 0x387c2f682c3101e 0x290c59689310b6e)) (q (w 0x27144938a8c9263 0x290c59685591262 0x24c60868c52924f 0x1f541b383d50f2a) (w 0xb0c16e84151fd2 0x23c16082bd044e 0x236c41183e504e6 0x249c4e089d91172))) (q (q (w 0x22da493cb2d1486 0x20ac1574aff8e72 0x22a2629c1b31057 0x26f45a54cd18bba) (w 0x13f421386eb120a 0x14d4044808b02ca 0x4341a581b3035e 0x5961b38195079e)) (q (w 0x31442058e151001 0x422c1b54df98422 0x2c9436584310c52 0x1a2c137845f1ae2) (w 0x26fc4e78df91fd2 0x3e6e5968323062a 0x59409582790fd1 0x2cb47cd836707aa)))))))))) (q (q (q (q (q (q (w 0x260c3b98e3482cb 0xd9c1918905137a 0x224045810d0232 0x1fa24dec1b1035e) (w 0x26f446c8189202a 0x2aec39c816502c6 0xdfc40788030f3e 0xb0c16882cb058a)) (q (w 0x16dc70f8c5f0bda 0x249c6258b2d19a2 0x13f484f41658ab2 0x249e14883d08597) (w 0x125459a49bd8532 0x3e6e13c83d10816 0x8020b2c1650109 0x261c69e9015189a))) (q (q (w 0x416639c89d4a00b 0x5944ec8b2d200a 0x802802c1d9039a 0x34f480a908b8312) (w 0x27648029059130e 0x2cb40e681d902ca 0x1ce427e8f4282cb 0xf3c086834b0a6a)) (q (w 0x3d0e4b78367032a 0x3d0a802c32319b1 0x1e7c80283671262 0x17b44018abb101e) (w 0x25bc45185b70ab2 0x594463893192da 0x20c0e681d910a2 0xdbc62f8cd090a3)))) (q (q (q (w 0x652668d1390ab2 0x33440424f43968a 0x2144802cc6119a3 0x29ca041c08303b2) (w 0x20c8494851810e 0x5bc3c887f48107 0x14e20b7c0e309fe 0xd62212c425084e)) (q (w 0x312a3c8c1fd03f2 0xafc625512184ea 0x20410f82a3227f 0x38445f51438586) (w 0x1e9462548bf83fa 0x24441678b52a28b 0x98442b82751896 0x45262ee8ee6a28f))) (q (q (w 0x451c62c914ba242 0x9d41678c4aa29b 0x38d4890486590ca 0x2b443f884ff0006) (w 0x16cc2d7846b214e 0x17b477585370be2 0x104c1b8811d084a 0x1a0a001c41510ca)) (q (w 0x17bc14386b50936 0xb1489042878e9e 0x1a0c3c887768d07 0x1cc43788287215a) (w 0xc2a985570aaa 0x104c123837110ca 0x1f544018425082a 0x1e5442287790ff2))))) (q (q (q (q (w 0x4748a687970f32 0xf3c1eb8739228e 0x1944367468387aa 0x131415c8bb10d6b) (w 0xb0c39c85f10006 0x2bc45d84003882a 0xc2a987350ca2 0xd6420a821f0586)) (q (w 0x1de43fc87d51006 0xe08e87990f2a 0x2048a48b971895 0x210c001914d18b2) (w 0x34d2001c3051656 0x1a0c896800307e6 0x1e4628985a88007 0x69c39880610afa))) (q (q (w 0x40418e83430636 0x2e923f8c21707de 0x194435d886b0bba 0x103c2a987350c7a) (w 0x200c1aa85ef0bda 0x1e6c3ca87791662 0x44b408e8c590f32 0x2194137884290cb)) (q (w 0x1d2c3a483d12296 0x14c43f8800307ae 0x1a0e34183051656 0x1a0a3f8c5531919) (w 0x5ec04181c503b2 0x2b462ee88ca8d07 0x31fa341c1c50d06 0x1e02621c11d1886)))) (q (q (q (w 0x104c67387d5023a 0x1f23c0c3d707e6 0xa3c02f88430886 0xc143c083d1034e) (w 0x31fc02a88e0991b 0x316484384250046 0x4743ca8aa71576 0x104c67381fd0faa)) (q (w 0xf3c1eb83f30f02 0x6341d9817b191a 0x5ec80583d08f03 0x5643c08eed07e6) (w 0x1a0c1b783a10752 0x5660ec81c50106 0x1cd437086511f71 0x56404246838e62))) (q (q (w 0x1e060518c3882b3 0xdac12890071fd1 0x1cc4397815702b6 0x2a470c39b1656) (w 0x69a61ccc51200e 0x29ea646c3d100be 0xae46258bb12292 0x95c328836b021a)) (q (w 0xfcc1e18fe904a2 0x30e41028c8d07ae 0x382c21c81030e6a 0xc8c18a88e10e26) (w 0x2cb459581d9038a 0x446f841038736 0x55c095873504a2 0xd9c1b283ef07e6)))))) (q (q (q (w 0x5ec08183d5079e 0x20c1cd8b2d1656 0x714588410382b2 0x3bb4128873491c3) (w 0xd941f783f302ae 0x5ec47083cf06ce 0x5641cd81c50206 0x21c53d41038106)) (q (w 0xfbe348867682b3 0x1b8433d48e19aae 0x2cac47087311873 0xf245958843001a) (w 0x238607a832b0b3e 0x38d2341c2110d05 0x1f945c5841506e2 0x1d2c457889b113e))) (q (q (w 0x17b423585b70b5e 0x1fe43ea88030a6e 0x306c3cc8795084e 0x24da2d7c1af1452) (w 0x387c33b82d10d12 0x125c2d7811d113e 0x312c34185531aae 0x2cac0b188e11ea2)) (w 0xcac2cf83c9060a 0x2d7c00d01ea 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,102444611662075221638757088729912364911068886183221834324281622559),(2,41875712456985848471258183993446293520),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(39,941344690694856838),(41,103679242340181628685773613161027091826320836358196869386000326721),(48,111611974123661),(65,41875712494133722384713245761064869975),(66,16913260668),(77,932325396946477086),(82,589328978760583911203012952223),(89,1121530463943147702),(97,16711983320),(111,103375628089503363965288518),(117,116560246309013),(129,2810217881051074653321629023489362501997092929),(143,87421443268750),(159,6715326496793754263686),(161,963876435344416913),(162,963870386017198219),(163,15101214925),(172,19647258394225191952760849),(178,23021416404352208192779197384590439208324673757249),(179,123615100178952994481725446),(183,34457485285851971472023562),(184,846779546229530781),(202,76169411027718040785748122),(205,121508115734677),(210,121508719665298),(251,80273610948643),(256,873790146729820294),(257,873792345753075846),(258,873796743799586950),(259,124804368777350),(260,14905419600110310195234),(261,873791246241448070),(262,873793445264703622),(263,873797843311214726),(270,107214464712872),(272,303562114394746635998505746185992393842719),(285,819750800968704134),(286,1035927981531660455),(287,69520355895311878990446726),(288,1035927981128999046),(300,76171182140342293014855834),(306,1342104577746755594),(308,4929100957977402469016370397888576),(312,127004197142558),(317,837765199746654346),(319,16616688737389691836617105506075492358),(322,4464634536726975152184),(323,4237620726064983519519004713922577069223936049),(357,1099011912292032595),(383,1080969475564880016),(384,75264635363109006095352008),(387,16616688732438838669006218255830958086),(389,136355885326525),(390,11437499272096421175318),(392,11289920813158069854226),(393,11289920815357093109778),(404,837769598330101906),(405,1089971177462849682),(406,1089973376486105234),(445,138550948642846),(495,7084252354570109820987),(503,1071969424813433002),(529,80273610948675),(530,188022327369750),(532,23757471843),(537,14794739153262386675778),(550,1468229558448218118),(556,1040450275608486035),(559,132506319167658),(560,963883583378350214),(561,1035941177416278150),(562,8781686124661746294984),(563,1035945575865442438),(573,8855301942176215605295),(575,869298644079329310),(578,936862535504150670),(591,8265082710607321956496),(594,1080992019110232231),(599,8154384215269987958920),(600,1067447680156934282),(602,72241509049238551336198351),(605,70124486651089690659840030),(606,1085495067438227601),(615,20771479616320842147974504603294384145),(618,8892357580805304344770),(619,8412670175645416308881),(620,8412728724089973891266),(624,1094500068206264470),(626,8412728724089973784721),(627,8892357580805304238225),(628,8892357587952331268290),(629,1067481219825541326),(631,76473450493222303252594718),(635,1080987069898670224),(636,8892402629997260906665),(639,1522279351851835410),(642,1139547610761617589),(644,8523422700980447428758),(649,1089988771796639890),(669,1121529913381609641),(670,9187347846252058771629),(688,9150593984535890436142),(692,9187505488733838868674),(708,1117015867454570648),(709,511805285337479959051515661745160391819330),(727,6957799543823624017949898607246145681716757484319749430253703341709729823),(732,307039356319737415769300418588),(738,1026942224498704541),(742,1139544312227045589),(764,3209985700644520189966),(769,125903880405126),(771,16242229475),(772,136355885244595),(782,13208413754460270772294),(784,13208413754460270542886),(785,13208332681418425950255),(801,9150422813659485626426),(803,9150404799260976144438),(809,72846377841457033391915177),(811,1117024664621465768),(812,1080992019110232232),(813,5132063720829920483788770644697288),(814,1117024664621220008),(831,2535581007851665260734022372622370),(832,1843407),(834,307042076661049923723839471650),(843,5050916750347700426093199841665169),(845,1135039063399170220),(858,9187564047073396785321),(860,7464553199813961816979552584138841),(864,71939609536631984769859759),(874,931039112868091513011654033446),(877,93696068076206599713513494),(886,9335147000266197999803),(890,13872496542212319518776),(893,13724936101522781667380),(903,9150688575525389566132),(904,1117027414004367540),(905,9298262511619103187123),(906,1135043461982617780),(908,124523824041332732282282032),(910,8539496118570289373311757392994342),(915,139104932995265),(916,9335174030106943537182),(927,219910647988282),(934,343041681879949729516526849528963789234223),(947,14351864145614343323654),(948,589328980125787104889837568134),(949,14499438098204019736582),(950,14647012050793696149510),(951,11031603344631304355874),(952,2312442300355490579888528234397714),(953,14942159955973048975366),(954,15089733908562725388294),(955,15089887040847405711394),(956,3449143),(957,3023169),(958,235851754471504),(959,3547439),(960,932341341543014539),(962,3547409),(964,3449113),(965,3514649),(966,3547417),(967,163425615864559321056148537350),(968,73148129617964379319517330),(969,102816082411559),(970,3383583),(974,3514655),(975,3547423),(976,14499591230488700059682),(977,14794739135668052885538),(978,102816082608270),(979,14499591248083033849922),(980,3187015),(981,8228094636420488282251),(982,4868367632043137990955483775762574),(984,1445681871819456550),(986,3481903),(988,1040432131183337622),(989,14966456336),(991,3055923),(992,2892087),(993,16624574910307145563291670),(996,3547447),(999,2629947),(1000,3416379),(1001,80273610948709),(1006,4169432579004432842800),(1007,16175087821),(1008,2028448957264014187361744988487686),(1009,3285347),(1010,14942313105852063088706),(1011,132506252337287),(1012,711649014735487006),(1013,15052993570294320398402),(1014,1035908187906162790),(1016,226513958740060),(1019,15101173914),(1020,3449175),(1021,3514711),(1023,139104396050640),(1024,1089951383434608754),(1029,4169432588351825379376),(1030,1080944184179867760),(1032,702641815480746012),(1034,3383655),(1035,3449191),(1036,1400676665629884454),(1039,11142297321521979711530),(1040,999920077448372381),(1041,1116972981198831736),(1043,3088753),(1044,4169450606597081858096),(1045,1292558934397468686),(1048,1819518576525467666),(1049,589316285113278448538756702378),(1050,9334921798841869369497),(1052,455617245211614282398937899022),(1053,1949921),(1055,96218408665227),(1056,74959009283906837427200087),(1057,1026919683100868776),(1058,3416445),(1059,9187573042176412975271),(1060,1121530463808970968),(1064,1771099121151404851217),(1065,1441187618846343197),(1070,10588822942266880737311),(1074,1526532443922667623269760642228378645273532211793808842766),(1084,684627416971264024),(1091,963853886832238615),(1100,1393932703973606838090110557843725881803268125),(1102,1035943925054292115),(1106,102816283967627),(1107,4169450593402942357552),(1109,7895909072372517560347),(1118,1121523865061171383),(1119,282270278373146871828672757766),(1120,1008923974476701785),(1128,1117015863091470423),(1135,1139547611231781084),(1137,819735405792378934),(1139,837749804301860922),(1141,864771402066083904),(1142,4464634531228745654297),(1143,8782746403573205529156259024199694),(1144,1950089428668399638),(1146,113259496685702),(1147,963869287847886934),(1149,1008886590141939808),(1150,133605831188693),(1151,133605831123122),(1152,16175128798),(1153,15503966415),(1155,1914091971287842864),(1157,36574175471422335386845231),(1159,1135006073687965820),(1160,6715398548333900587023),(1162,1818831),(1164,71939572733229025648550082),(1165,1026942225639629000),(1166,810743601982406702),(1168,13960339654),(1171,1067456478330593434),(1174,963870386016215063),(1176,343045835818860992656294989149569322319903),(1210,963850593868234838),(1213,596759038729620380977033912376),(1214,968389381022015641),(1235,133055268962363),(1246,130304678666394),(1261,133605160050886),(1262,8264925050529462878257),(1263,864786795631353905),(1264,1026942225639678146),(1265,8781650092016033931406),(1266,11142049619144025038865),(1267,2629919),(1268,176473696845846),(1269,69823878667341090608521391),(1270,9150621011627119288416),(1271,2810177),(1272,9150666047626010296409),(1273,6420237140058287759494),(1274,846779546229465235),(1275,8191286726563405881489),(1276,3547457),(1277,157784281120816),(1278,74055672641002328379064522),(1279,102816283074587),(1280,3449209),(1281,36574175471422335386771481),(1282,4464634540573453647920),(1283,133606233923782),(1284,8412692696941886718105),(1285,3383599),(1286,36574175471427282584936465),(1287,4464634536726706651192),(1288,13872496542763753201752),(1289,2892063),(1290,194065882857486),(1291,3579064711049407283214),(1292,4464580488031405129753),(1293,15532703509397612847192),(1294,29319845722911877269700630),(1295,3579064711049407315982),(1296,36574286196931022469922886),(1297,8855473062466563088465),(1298,8855148803293056737310),(1299,86446387447722085613559833),(1300,3579064711049407315990),(1301,2398328957552807985190),(1302,14765670607),(1303,130857723052227),(1304,15973843139),(1305,1544941102567041347708904939311636992131976807992452120593),(1306,1089987120784113843),(1307,1094496770007425226),(1308,8929034874177625145458),(1309,1094475876802936979),(1310,1589837196700614712),(1311,103366643630123),(1312,9298276039463032807607),(1313,828762948495417479),(1314,9335147008512400974026),(1315,3023151),(1316,1094478076094898346),(1317,1441214007528063023),(1318,8855139778499468304443),(1319,134704335896755),(1320,1585329197751664657),(1321,68916963040788673358667911),(1322,39881627086777164891029225775240962187),(1323,8965991420966902775942),(1324,968374535870169230),(1325,11437526296992653131814),(1326,1135043461982617785),(1327,999917328803635350),(1328,129754184671371),(1329,132502896615563),(1330,166578092195854),(1331,1288059732078305294),(1332,837771247731761298),(1333,139104596893867),(1334,995401079087431744),(1335,176478126571608),(1336,1445681871819423758),(1337,1771099121151404851214),(1338,1121523864993988761),(1339,1139547611231568050),(1340,1139543212849643722),(1341,2398346971950243561486),(1342,1094475876803010707),(1343,3514721),(1344,2892097),(1345,176478126571600),(1346,3579082725450198777904),(1347,157786428899408),(1348,29319845686869334409003022),(1349,86322065752122),(1350,1134987379708313724),(1351,1080981022584717456),(1352,8412728729037776216258),(1353,9335079445721964413122),(1354,139102114128026),(1355,8781690611216795689130),(1356,999920077649698973),(1357,1008893737302753326),(1358,11437814539463432650783),(1359,34156139261147557071765518),(1360,878304192523108507),(1361,64080595611984007657504902),(1362,14899970243),(1363,3383607),(1364,4464634531777360658488),(1365,188570606731312),(1366,2629943),(1367,2398324453952576495638),(1368,1139516821147066461),(1369,1292563883072208918),(1370,16980418780),(1371,2810143),(1372,3247018808625449877526),(1373,3383639),(1374,3088727),(1375,849340353250774032176020913722301929332650629767159016161376721182737),(1376,1292563332980850710),(1377,7896026205551691227270),(1378,1139536064882999490),(1379,9150593984536427307062),(1380,3579064714901121007638),(1381,9150593972441799458873),(1382,7121285487298574753916),(1383,1044962120432017583),(1384,14966571038),(1385,1139540462862344379),(1386,16980418748),(1387,1139547611231617208),(1388,12617998475),(1389,869297544769192109),(1390,133606032556210),(1391,1139516821147631770),(1392,1139516821147435059),(1393,846779546229497995),(1394,103366643826827),(1395,1589797059895312398),(1396,999901932284985486),(1397,999917878961684627),(1398,864778549428609088),(1399,67103315912804819283296390),(1400,1071959527463968934),(1401,122060220686486),(1402,129755929600175),(1403,932341340804694166),(1404,1085473625686343855),(1405,1139547611231699122),(1406,76473745663678469782438082),(1407,133051376967708),(1408,133606502359210),(1409,2398346971951317434382),(1410,1139547611231748312),(1411,111228776327857510518947887),(1412,9335137999662871871633),(1413,1035945575462789254),(1414,1040432130981970062),(1415,3247018808625449869326),(1416,1135007723425087518),(1417,1134992872366907451),(1418,8486340029205837258813),(1419,130857387450534),(1420,2398328957551734079502),(1421,783706608773414958),(1422,133605092835482),(1423,16309330130),(1424,8412557571358597644445),(1425,1035923583082487942),(1426,614091106047893552814687125672),(1427,8781519474430888452238),(1428,869297544702107818),(1429,16711983288),(1430,842274297670213779),(1431,1085498366644265136),(1432,3481969),(1433,1117015867252736089),(1434,130855441244333),(1435,1116994424628682904),(1436,1441187618644942865),(1437,963883580156289113),(1438,1116998273120780461),(1439,71939498851661743459262606),(1440,103366642786347),(1441,71939277589826895831220359),(1442,102816753819802),(1443,1400645325454360590),(1444,1098993771625201778),(1445,2028404384168011861222355525255174),(1446,1693488165703065656),(1447,13872496542762679066649),(1448,9150593954294085918775),(1449,2398346971951317467150),(1450,8191291231260732743815),(1451,9298167940976341516444),(1452,175934544551992),(1453,1116976274834137143),(1454,999920077649698975),(1455,999914577474044043),(1456,69521425946094587946311874),(1457,13872496542762075086873),(1458,1094496770007408842),(1459,130857051578507),(1460,1071978770998018190),(1461,596759038729692485308101558416),(1462,130857051480203),(1463,36572404372303933834919974),(1464,11806461178466844139537),(1465,13577312602189237444625),(1466,13872496541113814548536),(1467,139104396001450),(1468,103674724075314193145274424),(1469,139104597450972),(1470,7084261359569871495198),(1471,9335124482267993948349),(1472,76472970805837486410498242),(1473,34156139369243293977493518),(1474,999917328333758611),(1475,1117027414004408500),(1476,34154552728568326877552662),(1477,2398346976349900914710),(1478,1139531664621740211),(1479,1139547611231699126),(1480,999920077649698963),(1481,139104060407989),(1482,1071960626908471438),(1483,1071952929991499918),(1484,1103514963975757970),(1485,1085473625686335657),(1486,139102986403949),(1487,1085497268072218825),(1488,1914056233065988110),(1489,102816283967647),(1490,1080977166776803345),(1491,14899765402),(1492,1135040160829743221),(1493,122059885240474),(1494,133053121798198),(1495,1139544860908855483),(1496,1080959577744744497),(1497,1080943079768596527),(1498,9150449786876590481433),(1499,1013428127551529110),(1500,8191304739859517849742),(1501,936862535503962271),(1502,1040449725315760270),(1503,564559297937638673671957897362),(1504,8412728729038313152706),(1505,932325396946477102),(1506,67103316034420703403098247),(1507,68916963067816319242567830),(1508,113812541137055),(1509,122059885224090),(1510,8855301946026721869968),(1511,8412728726839155589314),(1512,7084401006900703273116),(1513,968389382498336903),(1514,8412715216039937900698),(1515,9187505493132019597506),(1516,71939277553795349764890759),(1517,5111783787408652626005325860470984),(1518,1026944424931295426),(1519,13872496542762007986201),(1520,4868367622369997219397697046446222),(1521,837768498281513018),(1522,122059884806283),(1523,977398780709625990),(1524,1035929630799093894),(1525,69519986937908557633470598),(1526,8486326530506415587462),(1527,18438295717155610424459286),(1528,828762948696940713),(1529,1094477526070509718),(1530,1094477526070542490),(1531,869297544030929050),(1532,133606166700233),(1533,999920078119674058),(1534,1121530462131003561),(1535,9039899997201130422428),(1536,846837433258647763046405234713),(1537,3579082729848245289008),(1538,1099011914909311159),(1539,1094496769738989718),(1540,139103120760986),(1541,3247018815222519644185),(1542,123709354033359),(1543,1585320401323089945),(1544,139104597319868),(1545,1121530462063894697),(1546,136905573990569),(1547,999917328870744214),(1548,1080982122229792827),(1549,3247018815222519644182),(1550,1288077324264357913),(1551,1094498968359362743),(1552,828762948898046099),(1553,1071983718934585510),(1554,134156727935186),(1555,2066283061724846407694),(1556,1441220604597829661),(1557,157784281153592),(1558,103366643826847),(1559,8892402629997260972201),(1560,9187564047074940551344),(1561,134702725243050),(1562,1288061931101593622),(1563,3579060201952221806617),(1564,9039999101682572484778),(1565,8781650092566124912779),(1566,139104194674893),(1567,130857051701387),(1568,1544765462205054998),(1569,3209985700644520189978),(1570,2066283061724846440470),(1571,3247018815222519611406),(1572,3247018808627060531226),(1573,1425454),(1574,1094477526070411403),(1575,1035925232752582790),(1576,100616656593031),(1577,1734183115005848895502),(1578,193528878342232),(1579,1121529911972389045),(1580,1288077325875011598),(1581,8965991420966903046278),(1582,71939498793112749145948328),(1583,4612122915974116999197),(1584,16644825208),(1585,999917878962176135),(1586,8781650092566125297799),(1587,15906660574),(1588,5030592245946530158944270576828599),(1589,15906619595),(1590,1139532765811146906),(1591,122060556353741),(1592,1950088878576943126),(1593,569519521424225367597751271618),(1594,194065882890254),(1595,8486331036855090659496),(1596,1585329197751697425),(1597,3579064714901121007686),(1598,9298240007917235052746),(1599,1288077325875011610),(1600,9298276039463033012434),(1601,1103483076057931942),(1602,4464634540575601393744),(1603,1589819052812550166),(1604,869295345343209638),(1605,9187550532427432263849),(1607,67102135172563114608607318),(1608,1121529913046130869),(1609,589329584920792352575284904130),(1610,1974494),(1611,1121530461929537689),(1612,8818566106408933826770),(1613,999914579554689163),(1614,193528878342224),(1615,11437373169657520209951),(1616,129757540376778),(1617,74962293209726508034818248),(1618,1135039062660997324),(1619,1076485120411271378),(1620,139104530301141),(1621,4464580488581832212536),(1622,76473561164708137047490754),(1623,1026937276897755330),(1624,576949579732942313738684973250),(1625,1121528814205984976),(1626,102816283967515),(1627,4464634531777360658457),(1628,11806425149669825175577),(1629,101167352135815),(1630,1121530462130938039),(1631,9298253519815964197066),(1632,139103389196475),(1633,927828395126382619),(1634,71938244446040934288015515),(1635,4464503924087350042638),(1636,1892574),(1637,999920077112828063),(1638,7626953570371634206016490371997718),(1639,76473745632148872733720770),(1640,623989184498658150131207774295),(1641,139104395952309),(1642,9335169527061367455956),(1643,999917328870269063),(1644,133053792886848),(1645,1085498367919333575),(1646,1085498367919333552),(1647,68916704736828746720600217),(1648,76171477315283916290687186),(1649,1139516820946280621),(1650,133606502359242),(1651,819754099772031030),(1652,1139544311555596466),(1653,1040432681274646678),(1654,3579082729848245289016),(1655,8966117537701804040345),(1656,122059885076619),(1657,122056126586973),(1658,122060556165259),(1659,7342241038884607246416),(1660,113643491673817066601381971),(1661,120960373448843),(1662,534854176828931903333271257224),(1663,12618099930801560543254),(1664,122060555935883),(1665,1071983720075436198),(1666,238054401105946),(1667,1139516821147566234),(1668,3579082729849721864214),(1669,1139543211641413819),(1670,29319845722916825340444701),(1671,1585335794821431325),(1672,596759038729228549667041058872),(1673,1089975025887764626),(1674,73146911988722182323912850),(1675,8929066404872709161106),(1676,8191327264457543041159),(1677,9335137990867450216649),(1678,3579082725447916797974),(1679,139104395927753),(1680,1949911),(1681,1974487),(1682,36574175471427284195794969),(1683,1139544311555645621),(1684,846779546028187787),(1685,103366643654795),(1686,8929224051753341321418),(1687,133056008208589),(1688,828762947421692051),(1689,1135039063466205371),(1690,103366643785882),(1691,106115422855322),(1692,626472622208469602207538938050),(1693,9335169527061703000269),(1694,1094477526137757862),(1695,1585335794821365789),(1696,1121502422705299632),(1697,71939646596776408078729384),(1698,8929061901822569136274),(1699,9335119975917305544858),(1700,138549068783646),(1701,132506319446221),(1702,5111783787408652626005323712716967),(1703,837765199746654363),(1704,71939425118740739381379227),(1705,1121523315976560841),(1706,589329584920792354225089265858),(1707,9187505488733100589209),(1708,72846340947976033335353538),(1709,76171514204260216671240372),(1710,1121523865061171353),(1711,1441220604597854264),(1712,1139540462862344349),(1713,1139547610493149365),(1714,139102986395821),(1715,1139547609687875765),(1716,1892567),(1717,9150670557827942441133),(1718,8929070911221921120426),(1719,626471715514154437426950881460),(1720,133056746307754),(1721,1139543761531543739),(1722,842273746773524627),(1723,1121530462130856117),(1724,842273747780214938),(1725,134706416558269),(1726,1139540462862180509),(1727,139102986281117),(1728,1121523865061089449),(1729,1121523315305275561),(1730,1121523865061040297),(1731,1139547611097399465),(1732,72846562281873423809978566),(1733,76473450466229296280797378),(1734,977398780709626007),(1735,1121529912375042229),(1736,103366643826861),(1737,1094478076094898349),(1738,15973671119),(1739,139104597278893),(1740,130307027779789),(1741,76473745663674070997852354),(1742,103366643761311),(1743,8412715211641354518682),(1744,1094478076094898330),(1745,1121529911972421813),(1746,1139544862318100653),(1747,869297544769175725),(1748,73450729886136926427529384),(1749,1139534415682797776),(1750,9298249016216001364175),(1751,76473745663680668939780273),(1752,616566986126446297864182628528),(1753,589328980125800619537413562570),(1754,14564368591),(1755,8929224051753341280461),(1756,8412670174545636294850),(1757,8781668103664690380938),(1758,9335174029561080512725),(1759,824246153117778006),(1760,139104597016749),(1761,1085498366040055953),(1762,3579082725447916765198),(1763,16443416783),(1764,4169450602750334599185),(1765,4169450602750603296816),(1766,71939277558301698439864459),(1767,1071953480082833547),(1768,8929061902373466046630),(1769,134156727894231),(1770,116009148244110),(1771,133603213631627),(1772,8966117537701804040339),(1773,1121529913046376658),(1774,1094496768799236243),(1775,9335137994166119268546),(1776,16175055055),(1777,1094477525197996179),(1778,1540340479873966102),(1779,1094478076094660755),(1780,1585333595798167632),(1781,1121523315305160857),(1782,1949903),(1783,8744783628215627874498),(1785,1892559),(1786,4169432588351825117201),(1787,13577348635934461657136),(1788,2810223320251303146840459137068317138404655218),(1789,1094493471136932041),(1790,1139547609419415733),(1791,626472924513747514806054297794),(1792,2066283061724846432270),(1793,1139544311153000629),(1794,1139544312226742453),(1795,1089988771796639923),(1796,1121523865061171369),(1797,1135041812513890484),(1798,623997044361371742119478616244),(1799,1657452763560935472),(1800,116009685147786),(1801,1071978771065200775),(1802,103366643630219),(1803,1071986467243679883),(1804,846779546028163211),(1805,1914123853098246158),(1806,1094496769134510227),(1807,4612122915974116933661),(1808,9150404751430072582169),(1809,102816284008602),(1810,8855256846250518388753),(1811,1094505566838538410),(1812,6308069573702868923376358681468957),(1813,102266796220470),(1814,1441220604597764125),(1815,102816283836555),(1816,13960339598),(1817,4464548965583463874585),(1819,999914579554689183),(1820,102816485294234),(1821,6715177854912615292982),(1822,139100771664029),(1823,133605831155925),(1824,8781442908838773792903),(1825,103366643802266),(1826,133606166700245),(1827,69520872399639044158505094),(1828,8781546491630270398599),(1829,122060556288147),(1830,1139544860908757149),(1831,8781695141208057569449),(1832,1094478076094881962),(1833,846779545692659851),(1834,601708682971470254828078858434),(1835,73450582312183234219262006),(1836,9150449805020680085568),(1837,1040428282691272873),(1838,103366643761299),(1839,8892402629995650326701),(1840,4827763193918320661489088323436598),(1841,1008906933858443360),(1842,76472970805837486276231322),(1843,139104060121269),(1844,999914579554394259),(1845,1103514961828012178),(1846,1657454962584191024),(1847,549710364511297581606077931658),(1848,4827785482278861670450123736801302),(1849,9298276039463032750258),(1850,1950085030084952078),(1851,1589864679927570446),(1852,9298023808193931870364),(1853,6899906535768877908119),(1854,873796744135131270),(1855,71939498914724234011033742),(1856,8966135548799832473746),(1857,69521425950599287017750671),(1858,69521425950599287017750662),(1859,133605831139506),(1860,133605831139509),(1861,8966135551548611543186),(1862,1040432681274695830),(1863,71938244391981243870298246),(1864,8265118731706551206032),(1865,71939609680754869359984774),(1866,1135039063399309484),(1867,7600824254975101558835),(1868,69823878766432928203858114),(1869,130857052004522),(1870,73146875104243433853862034),(1871,599232499111764944048062873734),(1872,15369437304),(1873,1139540460714762419),(1874,1085473625619234989),(1875,1049460773398061206),(1876,1445686270402904102),(1877,8892348568106947690634),(1878,62871743471230694559121424),(1879,1017935575335125146),(1880,71938244450550581296488618),(1881,1071983720074961031),(1882,4807475826508591366795195292188810),(1883,1657452763561164848),(1884,8486511180284925698087),(1885,6973162020229423120398),(1886,207),(1887,139101778206877),(1888,9335169526511208620205),(1889,1657454969026912304),(1890,599230082293228958457462407307),(1891,113643491678320666228744217),(1892,7158165463547197513866),(1893,1089992620221554834),(1894,927843788424183835),(1895,626471110534659216713761439898),(1896,9187564047074940698790),(1897,1360178899908419626),(1898,999886538786652175),(1899,1139531665762648237),(1900,9187564047075276095689),(1901,130857051988138),(1902,138554572750960),(1903,16913121339),(1904,1071984816164249742),(1905,138551350526011),(1906,138553498271803),(1907,927828394320977935),(1908,927847083938291759),(1909,12617969311018801094687),(1910,810742502202261534),(1911,138553499009120),(1912,1139547061408456877),(1913,9335169527061367193780),(1914,864790096045736000),(1915,72844938756707061037490322),(1916,824256600088977543),(1917,9298276039463032791218),(1918,7084337941660231131200),(1919,1085464278964977830),(1920,7084391984856363483200),(1921,102816283992218),(1922,1116998273120755879),(1923,999910180568653971),(1924,71939609680763667063554182),(1925,1094505566838505638),(1926,1094505566905884838),(1927,102816753819818),(1928,1071958427885191337),(1929,1860043827621675046),(1930,76473487157030168680571050),(1931,1071952930192801934),(1932,139104396050608),(1933,1139541562776576173),(1934,139103388950701),(1935,8781492448434943377550),(1936,537330963897042314827213799568),(1937,1818799),(1938,596759038582136557562832109744),(1939,616567589998983723730190352534),(1940,968374537145409671),(1941,601708380518645410685210747014),(1942,67103315912809767085621382),(1943,9187478466036227449016),(1944,7932924197847889485967),(1945,127558852591782),(1946,968383331963191431),(1947,73146948904731627220058258),(1948,36890255539784608810526375036708798598),(1949,846779545893945483),(1950,9298248963432396005392),(1951,1139547611231781052),(1952,1071980969685639343),(1953,76169411027720789564817562),(1954,1071959528067948713),(1955,68915671624575129729958038),(1956,1085470326346080422),(1957,36574175493945280184918033),(1958,549710667370013839713662861458),(1959,8781690634856295686279),(1961,1004399485672153223),(1962,589326863472449989976341733542),(1963,9335115476166841483452),(1964,9335079431976256905387),(1965,779216754383495198),(1966,132506319184045),(1967,9187577558973266985127),(1968,5111783787408652626005323712725159),(1969,122060555919499),(1970,134702725243019),(1971,837756402579759239),(1972,13577348635934797389872),(1973,9335151504963860447420),(1974,1139516821147680944),(1975,74960522106096258035064984),(1976,1121528814205984944),(1977,132506990485680),(1978,76473745654669621260427458),(1979,76473561128663944785240245),(1980,1121522216330772632),(1981,7490215850328657715346),(1982,58639839069350577686372486),(1983,139104597450940),(1984,9335174003719671251113),(1985,122056126210131),(1986,596756016009306079611686912194),(1987,9335137974922652352681),(1988,134702725243055),(1989,6715317436811363737627),(1990,1008925627905581208),(1991,596759037696517176897878425646),(1992,869298094457921712),(1993,4827778044664619290737872855204008),(1994,616567892451844588970341572791),(1995,54408008319316225365721222),(1996,828762948898119827),(1997,623993717970490725386356473995),(1998,7121276478999942758446),(1999,599232499111751435999570624679),(2000,132507124932784),(2001,101167351849095),(2002,75264635363083714307678358),(2003,68915413320611904489668742),(2004,74962256325246109491724454),(2005,9298276032309361516649),(2006,1949855),(2007,594279229125663118201359810704),(2008,8781713152855103619244),(2009,133056342835259),(2010,1121523863249158325),(2011,9187523484988258820246),(2012,9298240007917234651306),(2013,9150675058121249792105),(2014,39549157744366023161490262293113553030),(2015,1116991675178483832),(2016,71939572769261121201881227),(2017,71939498914719833280069771),(2018,7195054434899507363926),(2019,9039904513996642492566),(2020,1085464278965002406),(2021,123709823729818),(2022,846779545692528779),(2023,589328374592853540312551121064),(2024,9187564022332975931565),(2025,968375087236792473),(2026,8892402627797902033067),(2027,15973753047),(2028,76171477315281164759933111),(2029,1139543211641372845),(2030,76473708765689468830515373),(2031,1067456478330634413),(2032,7896102766745155199122),(2033,73450729886136926427553966),(2034,1135043461781430389),(2035,124806650757288),(2036,8412557571359201657000),(2037,564559297457987292910505246854),(2038,8412526040113757872262),(2039,869297544769167533),(2040,1135041812513841332),(2041,58337570707452373950128295),(2042,1121530462130864233),(2043,869298094524981417),(2044,41875732793879927379801613684080050376),(2045,13872496542763753201720),(2046,873801694353686703),(2047,115462614106266),(2048,1094496769738989703),(2049,999920077112828061),(2050,623996741428760415276200894551),(2052,1085463728873414798),(2054,8781438402490166026375),(2055,68915893003520062491336849),(2056,842270998262898835),(2057,842274297670353043),(2058,1094477526137757831),(2059,68915671629080378624761991),(2060,1094498966681591986),(2061,9335169510015715664027),(2062,9335169500120043937965),(2063,1139547609755197624),(2064,65288783485251954930679943),(2065,136903225057464),(2066,616562149648323484972597002374),(2067,75263934283211826116313222),(2068,8781474434036232470663),(2069,124258371362986),(2070,1017916331868340363),(2071,9298240007917234692266),(2072,5829819707764255350814),(2073,968375087236792467),(2074,1040432681274720431),(2075,69823878640316744065187990),(2076,13208413754460270772262),(2077,5111783787408689352836095596200105),(2078,968375087236694151),(2079,1294366),(2080,127004197232670),(2081,9298280542513306992820),(2082,71939461931154746920763562),(2083,1121521114201645228),(2084,1139513522210095258),(2085,133605092581515),(2086,6752224486891466080280),(2087,19647258430254539801411598),(2088,810742502202212376),(2089,8523413698176957669511),(2090,824254950418882710),(2091,68915929865476964667949194),(2092,136355683213432),(2093,623995229164649726271867469996),(2094,113261778665640),(2095,5132046388762454735791372732072080),(2096,1035941176207073319),(2097,1139547611097211064),(2098,344407132515145642464646837150299708670126),(2099,837768498281513075),(2100,828762948898177171),(2101,4543740127570556860798074595917959),(2102,1139547611231748280),(2103,5132051341429527657007618477916305),(2104,1089973374204067974),(2105,1139516821147631786),(2106,9335061429120203423888),(2107,1008905284121591904),(2108,1139544861982597307),(2109,7896044219949998620695),(2110,564555065922452710034360025104),(2111,8929251051358054056050),(2112,9150620988537844391975),(2113,133606300901577),(2114,133605092892873),(2115,11437373169657520111647),(2116,3367548648892260790728930442054176270729756678),(2117,7158178965549248299142),(2118,1441214007528095791),(2119,68915671629080378624622727),(2120,1121502422369714342),(2121,15034212448),(2122,133055940132923),(2123,138554707279968),(2124,2398328957001978265617),(2125,138555110088899),(2126,1121509569329463449),(2127,1099011913835569335),(2128,138552827920470),(2129,13960339527),(2130,133055269281878),(2132,91284893901607603404111910),(2133,138554707198038),(2134,123315045737123898500644930),(2135,1040432681274515591),(2136,6863017558368784269427),(2137,614090803816416128956676489358),(2138,13208337187768711438383),(2139,1071953480082636939),(2140,5718927562596719779854),(2141,71939609680763667063554191),(2142,1121530463808970936),(2143,1121530462734844057),(2144,71939498914724234010935323),(2145,6862958997828122402962),(2146,132507124736170),(2147,71939572782771920084508866),(2148,1121529912375124149),(2149,1085473625216540847),(2150,1139543212379472041),(2151,139104395993269),(2152,626470506440711321816575484080),(2153,9335146998616863203509),(2154,227051231723534),(2155,1860019085119840278),(2156,564568668182832007651624870082),(2157,133055269781590),(2158,139102986346675),(2159,123709823795354),(2160,1433759),(2161,16175055023),(2162,1139547611231649980),(2163,626470506440747354461885137072),(2164,596759038434531075377449156784),(2165,6288294709540321106910483858055195),(2166,1753174),(2167,626472924550663518751311913154),(2168,1139547611231740086),(2169,87421510402190),(2170,1085497268072161446),(2171,1360184397399375886),(2172,122406174417886809864421391),(2173,950361788171845811),(2174,139104395854000),(2175,7896026205551489368087),(2176,1292559484488859662),(2177,73451025232216983602512006),(2178,71939499000295376247341195),(2179,1071986467243679917),(2180,130855441146029),(2181,626472924403067048164639441090),(2182,64684283546847403920375894),(2183,626472924513734003457416249532),(2184,626472924366146514227314466984),(2185,1139544311555612853),(2186,1139544311891157173),(2187,61149619872303442622764128263282851888),(2188,103916131229862),(2189,73146875104243433854066857),(2190,10552366373101231136782),(2191,5132066197919072488653884682371286),(2193,1441218405574606903),(2194,6715317470896962609180),(2195,1008928924963668112),(2196,37783396393906147640705080),(2197,1020159311048953521966351392824),(2198,14966767670),(2199,1117005963795832919),(2200,10552465438552359362574),(2201,11843737523712027975694),(2202,5030589760998290212734465791614993),(2203,5030589760998290284799760236470289),(2204,14966849600),(2205,71939314343690258917744775),(2206,16242032765),(2207,1071953479478657070),(2208,12987624833855320195159),(2209,130845172359183),(2210,102815478431790),(2212,1004389587986276367),(2213,8228090124023626858511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577069,get4 s2577069 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577069 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16bc341c2070cf5 0x16be2cf80f50792 0x17742d7831d2279 0x6ec08181f10312) (w 0x167c59a45af8106 0x22a2344c3cd0816 0x2c1c45a489b87ca 0xa1a457c3e50e92)) (q (w 0x1054143c74f0c1a 0x19447a98c4b115e 0x1cd40b0863d04ae 0x17b42a985570aaa) (w 0x2cc43ea8803084a 0x1e6c3ca88450ff2 0x47463f87970f32 0x2cac137800b1256))) (q (q (w 0x16dc454460d8082 0x1bfc084860d115f 0x1bbc37582070de2 0x23863288db08c1b) (w 0x183489e4c8d85ee 0x1a42ee859d030e 0x44f2306c1630d12 0x18342ee859d1b46)) (q (w 0x40c0f880830b5e 0x11c0b045af8376 0x99c1688c4a8c1b 0x16be2d780848d13) (w 0x1a5c1e686891169 0x3f9c37f82c307ae 0x30a420b84130862 0xc143ea86ef0dd6)))) (q (q (q (w 0x2c7c63f8c430f2a 0x58c2ee859d1256 0x1f546148afe8d13 0x17744958c7f0f2a) (w 0x2732344c1630d12 0xb4411189d31ee2 0xf3413382911896 0x105c20982c307ae)) (q (w 0xc143bc87d5210e 0x31fc62187990f2a 0xea4344893d121e 0x20c2d7836f0742) (w 0x6ec08181f102c6 0x34222d7c1bb15a2 0x368c39884fd0aa6 0x125c22346898e02))) (q (q (w 0x203c8a18c70892f 0x2bfe2a985ed1806 0x155439886f1050d 0x10542f685530aae) (w 0x1fe43ea8803084a 0x1e5c3cc8795108a 0x31c614c8674850f 0x32ba6f8c26f07a2)) (q (w 0x10b46f888430caa 0x1bfc37086e30b52 0x65459587310e6a 0xf941438c5915fe) (w 0x1a240ca83051152 0xf52344c5dd023a 0x2bfe13a83d11cf2 0x1a262ee86892279))))) (q (q (q (q (w 0x1a22657c2752019 0x40c2d785dd115e 0xa1c0d946898106 0x1a26344912c9c6b) (w 0x22c41eb8d351085 0x2a9c3ea8c290826 0x22c6182811d06aa 0x131471d8dc3126d)) (q (w 0x30a43ed8a7f0bde 0x227c67385b71b87 0xe841d481951162 0x6a40f8868906de) (w 0x16be2d781030106 0x12243708d570e61 0x102c14c8b350cea 0x102e0ca8b2b07a2))) (q (q (w 0x111c344c6550e69 0x449c0e68ad09c77 0x230a2d7c5af0206 0xa4c7b84f518bbe) (w 0x12246ab4f538532 0x16be2d78084a00f 0x6541b381571b1d 0x4082805c39b0646)) (q (w 0x10e429782050082 0xe6c59687310e26 0xd2c0ab8730a01b 0xe6c0ca83cf06ce) (w 0x22dc80a8810a043 0x2c3488446916f 0x16142be800d18a2 0xf2480688011ae2)))) (q (q (q (w 0x2cb45958323062a 0x16dc14350a78736 0x43409587e9035e 0x22dc1f290a706ce) (w 0x6ec0f881890b3e 0x1ce41cd8b2d02c6 0x348038b34916f 0x9bc400900d07a2)) (q (w 0x37e47f491271f36 0x22dc8059021062a 0xe6c5968b2b0e72 0x4ac0c48a8c916f) (w 0x22dc1cd8b2d06ce 0x2a3485786069bf3 0xf240c4859f0cf6 0xe6c5968df90646))) (q (q (w 0x9bc1f74df9916e 0x355c7f48489200f 0x2a34806800d18a2 0xc542ef8f9b03e2) (w 0x2cb445b8df92042 0x40c2d7839b1656 0xb02041d1390106 0xb3c0ac41038152)) (q (w 0x20e041909282b3 0x16be1e8841d0579 0x154c3b380e30a69 0xd0c1c487310f96) (w 0x8c15f8b3f065e 0x15410f81f9048a 0xd641aa84250102 0x103408e8c5918fe)))))) (q (q (q (q (q (w 0xcbe5958717060a 0x26721c4c55910dd 0x4504212c8a90b6e 0x1f2e17a88e08ecf) (w 0x2652470cba510c1 0x154c6ae88e10c8a 0x22bc6fcc5ef0bda 0x1de440183590446)) (q (w 0x47462c87990f2a 0x3e6e18291491256 0x432c6ae86511085 0x17bc2f688e10aa6) (w 0x2aec197892aa017 0x203c401879f0f92 0xcbc457900a865f 0x52c7cd8c4b1fde))) (q (q (w 0x26741d387171d42 0x30cc82e432f8bba 0x1cc4157865104c2 0x23842a982231aba) (w 0x200c2f785ed1bf2 0x31643cd87950f6a 0x2b6c8a4892b074e 0x19447c748af874e)) (q (w 0xba457c8d5d07ce 0x17b426288e10aa6 0x32d26fcc3a70bde 0x24ac62c8c7f2296) (w 0x312c6fc880f0f3e 0xcbc2ee8425115e 0x2b440e781e303b6 0x16bc625432f839e)))) (q (q (q (w 0x204773914b02c6 0x24ac2d7cc5918fe 0x17743b3880f0f3e 0x78c0ed832f15a2) (w 0xa2c5fb432f839e 0x3d9400848af9b4e 0xc8c2ee913c996b 0xcbc6fcc5dd133a)) (q (w 0x20027c7c0831ecb 0x32d4400ca8d0e72 0x357465e884704a2 0xd9456d81570256) (w 0x2cb45958f8f06ce 0x3e3e041832f0726 0x3e5a7cdc5dd1331 0xf545938ff304e6))) (q (q (w 0x20477381631896 0x203c3cf81b3035e 0x43456d83650ece 0x4ac2ee8f9786ce) (w 0x76c7c78df906ce 0xe4c59681cf03c6 0x73c81f8083065e 0x15644e840838106)) (q (w 0x20e04190929bf3 0x18e27c7ce63136d 0x1d24432500b8c9a 0x2cac18288430006) (w 0xc747cd4003a296 0x16b413787390006 0x6641e89139010a 0xe04181f10346))))) (q (q (q (q (w 0xd52432d14318b1 0xde450e47c18f82 0x24f44ec811d0ab2 0x17748a04a1d92de) (w 0xf4413a91369f37 0xc0f881a30332 0xe00180050106 0x2bd41e882991cf1)) (q (w 0x14ac24b400584ea 0x1cd439887eb0caa 0x155c2aa826f0016 0x22642058c5b0aa6) (w 0x23cc4c8897302ce 0x38d463f808b12e2 0xc7445483e5050e 0x2cac2c985dd0b5a))) (q (q (w 0x146258999023a 0x1ce42c985910bba 0x177449585dd12ba 0x214041800303b2) (w 0x8840298c4a800b 0x266c110d1390766 0x7642ee8005143a 0xc1404185ad0006)) (q (w 0x6641e7400395a2 0x300c66c40058346 0x316404084af0586 0x16b42f6880f0f3e) (w 0x5742e98085175a 0x368c39885530a4a 0x2ffc1eb858f03e2 0x164c0ca8217079e)))) (q (q (q (w 0x20c2ef8003000a 0x886110905882bb 0x2764029874d1895 0x7c40ae91390442) (w 0x85c1e78bff0dd6 0x142c78593032a 0x14e04185df0006 0x14c46c873911b9)) (q (w 0xf3c10b8bff0dd6 0x142c78593032a 0xe04185df0006 0x99c14886cd1761) (w 0xb0c05d88671086 0x1f542f78417098a 0xd543e38aa714fe 0x14e182811d0bf2))) (q (q (w 0xf44029826f19cd 0x7c489c81a30332 0xdbc04185df0b5a 0x14e00183a90742) (w 0x339a05dc8b112b9 0x2ec492889f1b86 0x7642ee8593010a 0xdbc04185ad00a6)) (q (w 0x14e00183a90742 0x14c00285930329 0x14e00180830742 0x312c2f680870711) (w 0x2043e382bf14fe 0x2ee08e85f906aa 0x27e47a48e25082d 0x17b489a880f1896))))))) (q (q (q (q (q (q (w 0x2ec4928857158e 0x177c2d6853103b2 0x3c14182836f0106 0x14c19e83ad04a6) (w 0x14c00190050006 0x142c98f4280a7 0x2ec0298ad08177 0xe04185df0006)) (q (w 0x3fa2029c52b0e25 0x55c1b5825104de 0xe6c75087310e5e 0xf4400180530e2e) (w 0x57604181990346 0x6441185591465 0x3e6a110ca431a52 0x21c16788ef101e))) (q (q (w 0x1eea143c55910de 0x76400185df1466 0x1564143896c8817 0x88462585ad0816) (w 0x177c00181a303b2 0xc8c82c42218106 0x17b479e8a3c850f 0x16b41438559157e)) (q (w 0x20c0ec83150bbe 0x8841cb815506de 0xc190815d0646 0xa1c1378ef4850f) (w 0x6640d183d1062a 0x57411083970106 0x2762143c0030642 0xa1c4b78871157e)))) (q (q (q (w 0x5741108155072e 0xc5419085df03b2 0x401c7f4415d8006 0x1cbc0ab836b04a2) (w 0x14942e987171d42 0xc029839b0e62 0x886041815d0b22 0xc143c1651261)) (q (w 0x8842ef815d03e2 0x125e82c89d88817 0xc191840b19a2 0xa1a0aec22102ba) (w 0x2ec0f885932042 0x20c2ef815d000a 0x2c44001415d8006 0x592110c15d0bbe))) (q (q (w 0x1405d81f1116e 0x57446e88c70442 0xe04185df0006 0x35ec39840059eca) (w 0x40fc7cb88470177 0xd941e781570256 0x2cb4457800506ce 0xcbc1c985dd0b26)) (q (w 0x177c00181db03c6 0x2e2a001d0930106 0x161a002c377022a 0x1cbc292808388fa) (w 0xb7415e415d8e62 0x2d6c710887a82cb 0x2d6c5da887e8443 0x24b408a8874850f))))) (q (q (q (q (w 0x9bc22f440b8a62 0x1d3639c8892895f 0x44f44ce47bb912e 0xafa458c5dd1133) (w 0x415a45bc2e3044e 0x1d6a477c21d0022 0xe8439849318c2a 0x1a3403e4a1d8e16)) (q (w 0xa4400780ff034e 0x28ce872875f0656 0xcac07580f102c1 0xea460a8ad70e12) (w 0x28744218a1d008e 0xea40b04a3d8186 0x10b46dc4abf808e 0xfc483b4ad18ce6))) (q (q (w 0x1dec35d4b5b87ea 0xdfc1f182088ef7 0xb4452584150702 0x2eb634389d087c7) (w 0x27e43cf8865082d 0xe347a348658ec6 0xfd47ef4bb5872e 0x2ed65da836697ff)) (q (w 0x316e37885ad0509 0xf3a668c75b0ebe 0xfdc0bd8d671466 0x28ce0f88e3d0b96) (w 0x2b1420a83d721c9 0x1aec417897313f2 0x1cbc56b863d0b0a 0xb4437e867d0c2a)))) (q (q (q (w 0x34a64b98d5699b3 0x1854347868d147a 0x36e63b1800303b2 0x2c7c37384311aad) (w 0xfd42c785c7147a 0x370e37e8f3f11be 0x16a269ac3f51a69 0x2cac6ab8ac50912)) (q (w 0x34d451e858502be 0xcac00b818701f2 0x7646dc85051b86 0x17743b180031466) (w 0x18f484e872e82bf 0x10543ec8b31160e 0x95c0694a3d85a2 0x1cd4561802f09d6))) (q (q (w 0x34a41d48047157e 0x1d7447787090212 0x164c0c384b11ace 0x14c41e683cf15ca) (w 0x2afe3468bff0c2a 0xf5c3a98a3d132d 0x19f45ff8687157e 0xc6258a3303b2)) (q (w 0x2afe0af85dd0ec6 0x2c1e3af8593079d 0x1d8c32882f70d95 0x36e64df907e9a53) (w 0x193431c85531bc9 0x87c11189951bd6 0x58c1ea82610552 0x24ac82e811d18fe)))))) (q (q (q (q (q (w 0x1e545058abb0ec6 0x370e16884150faa 0x34a682e8d29132d 0x1d8c7f388ef0ce9) (w 0xfd46e18d289bcb 0x2afc2828b0707ae 0xc6258a3302be 0x17744ae85dd0ec6)) (q (w 0x249a0afc5dd1196 0x2b9c2f7492787ea 0x1d7c1e885ad04c2 0x57e2ef815e9467) (w 0x215a55fc3f51fb5 0x16a2694c86f06f2 0x1d7c3048dc38cd2 0xfdc0bd875d079e))) (q (q (w 0x388671e86098b96 0x13f436e86f11691 0x1ff441e8eeb0e3e 0xd5c1aa8865060a) (w 0x4741bc85591c52 0x232c495899b1152 0x241e483879a90cb 0x2d2671085df10c9)) (q (w 0x389620985ad14dd 0x57c4c78b4912b9 0x57e3b180030bba 0x43943af8b991b85) (w 0x172c1fb817b0eba 0x195482e4b499c7a 0x1c24346868f088e 0x2cac50e87350e62)))) (q (q (q (w 0x6242d44e2992e6 0xc54421822d0402 0x2b1428986990946 0x15f46ab836706d6) (w 0x336471481570b0a 0xe6c5968b2b0a62 0x1a1c4cb44a392e6 0x39f2251cc4b0946)) (q (w 0x5847f4812b04da 0x111c39a80490caa 0x28bc1cd8b2b1aae 0x171c29583d10212) (w 0x1d6c58385910b26 0x2cb45a487630ebe 0x28be28285310736 0x9e466cc4950ced))) (q (q (w 0x1d8c82e8c5111ea 0x38a6282839b165a 0xd9271ac76319b1 0x2c0088f058402) (w 0x28bc1fa8e289e7b 0x23ea251c95d0946 0x128c0f84a2f95b2 0x57c1cd8b2d1692)) (q (w 0x17743b180030a62 0x249c77944a38bbe 0x2b541e788430646 0x34a5a4c3f5124f) (w 0x13c410280411f46 0x2924388843d0872 0x2ffc14d8699052a 0x2cb410b8291157e))))) (q (q (q (q (w 0x82a020c75f0eba 0x210c80b87110872 0xd9c1b58323062a 0x1a6409588f48d33) (w 0x164c0c4875d0082 0x23d2020cad5165a 0x249c628869984f2 0x1041e883cf062a)) (q (w 0x32ec3414041965a 0x6242cf83c7078a 0x13f464346838ec6 0x1a6634c83d4990f) (w 0x38a65968323202a 0x1d8c81b8607187d 0x2aac29a4f439326 0x33ec4cb84fd05a2))) (q (q (w 0x43471a87570d0e 0x156462888f51e86 0xf5c596899b20ba 0xc1e183f107ea) (w 0x32ec34c4aab8ec6 0x1043418e291556 0x2cb43b180031896 0x38840f885dd12ba)) (q (w 0x177c3b180030946 0x1062ee898f02be 0x249c7a385931ac9 0x1564712468395aa) (w 0x3d1c7df8ef5156a 0x1a0c1eb83f516b6 0xdbc0aa8397071a 0xc0af84a30082)))) (q (q (q (w 0x8445a440418ec6 0x57e2ed898c82ab 0x10602084a38bba 0x267a341c52f01d5) (w 0xf944e946998bb6 0x23bc1ea4aab916a 0x1d8c8734b499086 0x16d42d887ea96b7)) (q (w 0x389635f89968b6b 0x5625dacfe91769 0x2e82714c3dd023a 0x42d25d0c79b076e) (w 0x26727a1c6010c7a 0x24ac4a288611c52 0x177c4624e29a1da 0x35262ef8d489e93))) (q (q (w 0xaaa714ce291e92 0x21841678159076e 0x47462c879b0f6a 0x24da7b2c1a91dce) (w 0x2dec1eb867d147a 0x35fc37e90e511be 0x172c7b2873d1272 0x43b40d481f1128a)) (q (w 0x28f446b49399c52 0x237c39483d70cfa 0x23646bf86fd21ca 0x177c0f885cb0e7a) (w 0x177471489391e92 0x251249cc0411896 0x3d0c4ca4a3d9dbe 0x43c45c7836f0e5e)))))))) (q (q (q (q (q (q (q (w 0x1f544cc84130dfa 0x1e643ca873d102e 0x47445483db186a 0x235c27787289c53) (w 0x3d0e3b182c305a2 0x25144958e291195 0x7340ec8c4b147a 0x10487685dd1272)) (q (w 0x25147b2892a9273 0x44cc5b84e29a1da 0x177c77388db109e 0x312c2ee8e291ea2) (w 0x2dc649c804121da 0x33b62ac837919d9 0x17748768865131d 0x24e45b881d9039a))) (q (q (w 0x17744a24865a272 0x101442149398082 0x19443228c7720ca 0x1cd43988a1d0c9e) (w 0x2dc61cd8b2b0ec6 0x1cf41eb90e51331 0x20e60d48ee71072 0x1d746cb84031085)) (q (w 0xd9c82f86510e4a 0x2ec45b881570b0a 0x7c42e588390586 0x6a41cd8b2b0ec6) (w 0x24e42ee8edf1896 0x2bf241cc04110ca 0x16146ab89970d26 0x1cf44cc8ad7222e)))) (q (q (q (w 0xf6c20a87d91662 0xe6c59589731152 0x1a1c2c28afc96e3 0x265c39e899915ae) (w 0x2dc41688b2b12e6 0x177476f883903b2 0x24e4432839b1896 0x154c31e8df49073)) (q (w 0x235a5b8cad720da 0x172c37e8b7116f6 0x7c44278f4311b2 0xe6c6a4873d0bbe) (w 0x312c43289391072 0x21940e688ca90cb 0x20e684988390bba 0x4352432c22f1ba1))) (q (q (w 0x10545a987d5077e 0x16d423580de9273 0x6c206fc7750fea 0x6a47738ba10772) (w 0x1fd60d48ee71272 0x1bc431e84c51909 0x172c5bd8f1921fa 0x21bc2ac873b10e2)) (q (w 0x1fd416182cf1762 0x25140d490ed03e2 0x10462588390bba 0x2e861ed88a88feb) (w 0x16c408c873d01bd 0x15646868c350be2 0x25c447989911152 0x24e404580891336))))) (q (q (q (q (w 0x1f6c3ca8abb14fe 0x37e5d084150faa 0x26744cc868720dd 0x25cc4cb873b0e7a) (w 0x24e616187631326 0x1c6a5d0d0fd132d 0x24e2305c60f0c16 0x1fd40ec80df05a2)) (q (w 0x1048768c4b128a 0x17744c785dd1072 0x37e2ef88ca8083 0x44e4020860f8bba) (w 0x43f466e849e8083 0x1fd63b186870cee 0x1cd2020c5db0081 0x2ffc47748398c8a))) (q (q (w 0x10ac3184939879a 0x2ab48434bb18862 0x35261d08fe697ff 0x154c2f48e0f0e69) (w 0x383e5ff84168bd3 0x31da3a5c74b2251 0x292c5554e299fd2 0x1d8c6f84aab8826)) (q (w 0x447f490489be3 0x6240c388f49e87 0x3cee1f98f3a9e93 0x3d46005801520f9) (w 0x2d261f883f51691 0x16a27b2c3431085 0x10e421684370ba6 0xf5c14e4f97885e)))) (q (q (q (w 0x3e6e3848730853b 0x3b5a7edc6510e69 0x37427efc4050ba2 0x401639a8ad704a2) (w 0x3c1279ec8431e79 0x16b46694f05840a 0x40365038994a00f 0x408636689bd1fd1)) (q (w 0x415e34784051e7d 0x33aa584c7631611 0x2d1c1ac4ceb872e 0x41663898730968f) (w 0x3bca82fc7632175 0xea47ed4ea39d46 0xe8438087309fb7 0xde42ac8722a0cb))) (q (q (w 0x41f689288b8a0df 0x41fe49583791335 0x3232853c5cb0ebd 0x2032646cb2b0ec6) (w 0x42d6008800b002a 0x1d8c33a828d1f61 0x1b9c87d86e8a1ab 0x4c2168eaaa1cf)) (q (w 0x1d8c78d4eab8862 0x111c3468ad0a1f7 0x38ee6de8e3a95a3 0x1cba88bc30506b1) (w 0x445c1e651218e02 0x449627e85a8a22f 0x1d7a893c6e10e5d 0x19cc86a91298b22)))))) (q (q (q (q (q (w 0x167c1ea51338ec6 0x44de39e893ea26b 0x23ba89ec73b127d 0x39dc68351438516) (w 0x39de2d685930bda 0x1028a3c3ff1fb9 0x5a40d8514b839e 0x25447fd8954a29b)) (q (w 0xfec7f3514f929e 0x454e17a915187fe 0x45561ff83fb1f7d 0x24e656a8939160d) (w 0x203c3cf81b11195 0x40c681888d6a2af 0x1dfc3cf82ad0362 0xcfc1a586e8a2b3))) (q (q (w 0x87400a8f3ca2b7 0x4bc67e8fd29e7b 0x1c14869875c99fb 0x84c10b82fca1a7) (w 0x327664e875ea2bb 0xdaa8afc1e30081 0x4bc4c651618496 0x265c1698860a2c7)) (q (w 0x459e30a90d4a2cb 0x34ec03486df0b51 0x2b14279827b16f6 0x108466e8671051a) (w 0x3aac3b187f521fa 0x1a1c89986110e4e 0x1c11d8c22a2d3 0x19dc303827b173e)))) (q (q (q (w 0x3f9c2c88ac50e0a 0xbd4177875f0eb6 0x3aac3b19169083a 0x28f434391330c22) (w 0x28e211dc04103c6 0x18543a9801521ce 0xfec1ff915121aa 0x15645b8899a9473)) (q (w 0x47451482d31332 0x2e8476688610e7a 0x43b446589451256 0x13dc62581cf03b6) (w 0x1040f1823b11c2 0x1af44cb4b718bb6 0x16b43af8ba18cfa 0x1e5459888030bde))) (q (q (w 0xb0c0f188e10f36 0x3e2c4914c23883a 0x232c6118c590362 0x73c0f18ee703b6) (w 0x2dc402084a31896 0x8ee4c78a3d0476 0x3f9c3fa8cdd1eb1 0x44cc0f1841f0c22)) (q (w 0xe741d187630d0e 0x1cec4874b719d56 0x1cec4eb4f5997c6 0x1ce44a94f8b8e7a) (w 0x25124a9cf8b12ae 0x2c9424f8ce51f16 0x3d6434586cd19ba 0xe741d187631f42))))) (q (q (q (q (w 0x8ec5b883a703c6 0xbbc7ac516b8082 0x2dc41ce83a322d6 0x28e25b8c0410476) (w 0x455a51cc3ff20ce 0x201c500914f1986 0x263c77388e10bde 0x16b4378870f0c0a)) (q (w 0x1a3c899875f0eb6 0xdbc51c81db20ba 0x2dc4625839d0746 0x452c020823b074e) (w 0x31647154a39a2be 0x1d9c407879f133a 0x3b9c2ed90ed1196 0x457c51c81db1dde))) (q (q (w 0x8ec1d38c4b2296 0x9bc3fa423b8082 0x1fd60f18f6d106a 0x1d8c51cc00302bd) (w 0xc4c647f58fea 0x37941a18b0696e3 0xfb4343875b15aa 0x8ec3fa82f505de)) (q (w 0x8ec3b18a390082 0xf9c1f4905c8feb 0x34dc2cf91089473 0x10840f182fd1987) (w 0x8ec02087631472 0xcbc47b4a398fea 0x1d8c41a90770bb6 0x35945b8432f873a)))) (q (q (q (w 0xcbc69b85db0b26 0x8ec02087631472 0xfb43b18b70865f 0xe76020823b0bb6) (w 0x28e6130867d153d 0x154c1308ae70be1 0xb0c8368d5d1ada 0x39dc5ce4a9f8842)) (q (w 0x213c46685591b92 0x2b9e2ed88d711b6 0x24dc4d28c230b5d 0x30e43ae4c238ec6) (w 0x35b41e685930b3e 0x28ca61cc7631a0e 0x6c435e81630cfa 0x176c54f8ae71846))) (q (q (w 0x20943db879d11c2 0x30e413082ab1416 0x10841618c4b1dce 0x176c109876316e2) (w 0x78c1ce842104ae 0x1fd419783a32296 0x1e6a3fac0410476 0xc2d78c391c36)) (q (w 0x1fd449788cf133e 0xe7421082c30bb6 0xe8c8a581e31dce 0x312c11d832f0426) (w 0x237211dc0410ec6 0x3cf2197ca732082 0xfec8a891330c2a 0x484100439d87fe))))))) (q (q (q (q (q (q (w 0xe8e1b383651976 0x16be1b5906b1cf9 0x1fd642c81691099 0x8ec1c9839d1479) (w 0x1df43db4a338082 0x2e7c10f82a7098a 0x19dc303836504c2 0x2b1484987050686)) (q (w 0x18447f385ad0b22 0x1a1c899875f0eb6 0x3aac1618c4b0ec6 0xcba153c42105de) (w 0xd9463b810d043e 0xa9c21082c306ce 0x28cc62581e31dce 0x10411d8393039e))) (q (q (w 0x1d9c7c58946865f 0x3f9c3618319117a 0xaac130867b1c6a 0xbbc2ed82c30ec6) (w 0x1e543da8803092a 0x3b9c58881b30f36 0x4340ab8eef03c6 0x78c1c9836b0b5e)) (q (w 0x355c30387de8efb 0x2a7e1c990bd197a 0x2a7a455c8ab128d 0x2cac42183430632) (w 0x1d9c4554a9f8726 0x22ae3ce8a7f0362 0x2c4445587b70559 0x87c54f8eef1dce)))) (q (q (q (w 0xbbc153832f0efa 0x108416181db1d56 0xe4c51981e31dce 0x312c020823b039e) (w 0x17a44cb42a78bb6 0x232c2f785f11156 0x29fc0f18ee711c2 0x1edc5058825131e)) (q (w 0x16bc3af821f055a 0x38d421685910746 0xbf414582952212 0xb0c77385db054e) (w 0x28cc0ed842103c6 0xe4c3b18c4b039e 0x31da153c0410476 0x348464986750786))) (q (q (w 0x87421f86130c2a 0xf9c1f48f3d1fce 0x3d241e7432f8ec6 0x2b5400145af9976) (w 0xc543b18fe911ee 0x108469085af1986 0xe4c3b182a7065e 0x82a153c0410476)) (q (w 0x37d2197c42d092a 0x213c46688db0ab2 0x38922f4d03111ae 0x6cc3cd8b3122ca) (w 0x401412f863d0bd2 0xdac086815702a6 0x54e4708ee70426 0x1edc3ce8ecd0361))))) (q (q (q (q (w 0x87c4659165055a 0x10242ed8ee702a6 0x45a44c782130422 0x76c20481e30726) (w 0x10411d81cf1896 0x54e15382130422 0xaac1308ba10ced 0x6cc3cd8b310f6a)) (q (w 0x3b9c3b188e11196 0x434090832f131e 0xb0c17a824b06d6 0x31441c981530bd3) (w 0x312c15381cf03c6 0x10820a9c0410476 0xe4c62581530bd2 0xa9c0e781e318a2))) (q (q (w 0x33f20a9c0410476 0x10b4504849f087a 0x3ee433d8edb0d9e 0x181c7b684210786) (w 0xc8c1258251049e 0x4bc7e9836b19d6 0x78c10a82110ec6 0x42922f4c39303b6)) (q (w 0x26ac4ba8189189a 0x2cb462887630006 0x1df61f685e90726 0x1af42f88df91349) (w 0x1e6c3ca8b311006 0x23847738ae70366 0x247c2b08dc89157 0x19f451788ab10aa)))) (q (q (q (w 0xc8b145619d46 0x4340ab8d5d0ac2 0x92c2d78d3d06d6 0x108416182f504ae) (w 0x54c59685e90efa 0xa9c62881e3039e 0x1043b1823b0726 0xffc1fd8f3c8007)) (q (w 0x54e0ab836a8083 0x1082001c5dd0005 0x5743ae423b85de 0x37422b0c70b054f) (w 0x17a6117864d20da 0xbcc17685611e79 0x1aea2b0cd4103da 0xbe40f642a18542))) (q (q (w 0x3c47f0477d8842 0x22ae4018c5490ab 0x42d2466cad51e79 0x1a1c668491f9376) (w 0x18fc80649759f7e 0x303c2d8858b0c7a 0x112450088031332 0x1e5426584c70e7a)) (q (w 0x30d45148c370f32 0x25c4454899b1d9a 0x28be08989451322 0x2a7e4428a33932e) (w 0x179c14f80031666 0xbd487e4ae7931a 0x181c3818b7a96e3 0x3aac86a8ac5088e)))))) (q (q (q (q (q (w 0x13b410a90cd0d0e 0xbd40f68b0916e2 0xa7c001874115ce 0xfb41ce83ed0bce) (w 0x1cf44e7439d853e 0x2214517895109db 0x108480785ae945f 0x16bc51790da8b5f)) (q (w 0xbcc466821b21a6 0x1df421081ed05da 0xa7c0018b33073a 0xa821cec5e70e82) (w 0xf0446f861f0cfa 0xc142d6863d0c02 0x17b483686fd0dce 0x2cc4401899914ee))) (q (q (w 0x1cf427e87d1102e 0x1e5c3cc879b0f2a 0x3b344ca8c351816 0x44c4a289971152) (w 0x179c14f8003110a 0x1e5e8ab85f08543 0x17a42a982a11319 0xfb41fd8041200a)) (q (w 0xe747bc906307ae 0x15842f3829f0006 0xa7c001839d1ef2 0xffc82e40418bce) (w 0xa7c0018a9e8543 0x2d6a1cec7410bce 0x86417786951d56 0xe7614f839d12ea)))) (q (q (q (w 0x24e42c98d651fd1 0xdbc1ce8ad5124e 0x179c14f80031666 0xe2c1ca83910542) (w 0x266a020c98d0082 0x102150c8850aca 0x4172020c8cb0bb6 0x2daa1cec5cb1afe)) (q (w 0x3f7c0ef869505de 0x15944aa45618ec6 0xe2c1c8839c8fa3 0x6643af439d8082) (w 0x1e7c88e82ac924f 0x238464e49398efe 0x10042f38561052a 0x233620088cc8ac3))) (q (q (w 0x401c4bac2a10bd9 0xc17e8727119a 0x203c2b085e7053e 0x1586200842103be) (w 0x1cd43af8e6d13e1 0x17c42f785530b5a 0x158417a825711c2 0x3b9c49c880f105e)) (q (w 0xe7421081df0586 0x10042f3829f0006 0x18fc6fa40418082 0x15865ce8dc8873b) (w 0x17744ae80411195 0x23361c78dfc8083 0x3fa44f8c8ef20e5 0x458254fcad5145f))))) (q (q (q (q (w 0x2b9e1c88421037a 0x102433c8671ea1 0x18fc4b340418bbe 0x389c1488ce49613) (w 0x225c2b289d896d7 0x1f463e8887c96e3 0x28f25cec73b1289 0x176c5994b9f8bba)) (q (w 0x3b3460e4ba18bce 0x44c61a4c23910a 0x183c2ee8c229873 0xc251880f0f3e) (w 0x228262ac5e7053e 0x1cec42c4cc38e76 0x33ae21285ec99a3 0x357643e873d1125))) (q (q (w 0x23826fcc79f1845 0x232a70dc5f10bba 0x4172712cee71272 0x39b6177817b1af2) (w 0x39b417e817b115d 0x179c14f800303da 0x39de0ef8cea9cdb 0x154c5d080c30b5d)) (q (w 0xa7c0018e6d1cee 0x17742108b9f0bce 0x1d8c7d090209cdb 0x39dc177905c9cef) (w 0x57c3b3817b079e 0x13141ca838b1c36 0x77c2124e778be2 0x2e842f68e771d47)))) (q (q (q (w 0x2e7c2f3829f0006 0x39b62ee8e6d072a 0x5ec4578d791e79 0x3b9c0f6893911a6) (w 0x16ba469c29f0006 0x108416188d31326 0x57a2d7c5e70bba 0x234e0d788850226)) (q (w 0x1ce446c8f5b1491 0x34dc0b188d311ba 0x179c14f800320ba 0x203c2d7838b0f3e) (w 0x16be2ee8b9f1cda 0x1dfc155817b147d 0xc5d085f1101e 0x3b9c47085e7053e))) (q (q (w 0x7b469e8e0d0bba 0xbcc17a824b04ae 0x84c1c884210586 0x179c14f80030b5e) (w 0x1a6c7d845af973e 0x192c2a085870882 0x32f43978629217a 0xd2c88c836718ee)) (q (w 0x24e63b18217067e 0x176c51fcb3b19d5 0x35e62f3829f0006 0x1e7c2518c2306f5) (w 0xa7c0018d79101e 0x3cf42d783fd0bce 0xa7c0018b2b1272 0x228249cc5af0bce))))))))) (q (q (q (q (q (q (q (q (w 0x1bac7c589570b6e 0x17b4298814101e6 0xa7c0018ba10946 0xd9c65d8c550bce) (w 0x16bc1fc833f0696 0x3cf47f391669af3 0x2e846754e6d853e 0x179c14f800318aa)) (q (w 0x35e473683fd18ab 0x24e62ee85af1272 0x185c6028739137d 0xfa479e890f1fce) (w 0x24e62d7893907ce 0x177462a83fd1eb1 0x315639c8db8937f 0xfa44878fe71fb2))) (q (q (w 0x24e41c58395137e 0xbd435a49398b5e 0x1d8c2f88e1b098a 0x68c19785a88d6b) (w 0x1cbc7068a4f064a 0xdac1b38251045a 0x234c0d98163021a 0x84c2f3829f0006)) (q (w 0x77c77383eb0722 0x1f2c8188e24937f 0x203c3cf89bf1192 0xe4410a87630d6a) (w 0x1ad649c81df0b5e 0xa7c00185db1675 0x255235ac6b50bce 0x1b9c378871b0e76)))) (q (q (q (w 0x14d427e85a90cca 0x6cc3cc8a010ff2 0x3b9c0af899d021a 0x65c0ef836b1ba2) (w 0x1b34367863d04a2 0xe44109876305ea 0x13142d783eb1272 0x2e842f685ad0be2)) (q (w 0x179c14f80030d6a 0x1ad45d081df1c36 0x57e2f3829f0006 0xdac10f83bf055d) (w 0x6cc0d8810d20f6 0x57c407877f0f3e 0xfac2f3829f0006 0xe440ef8ee70b5e))) (q (q (w 0xfac1bd85db1272 0x38320afc5dd0b5e 0x84c12582571a7a 0x1acc30f46b58722) (w 0x984300874f0552 0xf5437789950de2 0x13f410f822f1ebe 0x44c29a8d3d0646)) (q (w 0x22144c689971332 0x1f2c212899d0e72 0x211446981631f2e 0x1dfc3cf8abb102a) (w 0x28fc4078803100a 0xf5c14f80030ec6 0x102481f8391042a 0x24e4108821302be))))) (q (q (q (q (w 0x2cec2ed85af0bce 0x179c14f80030bb6 0x57c51f46b38bba 0x179c14f80030bb6) (w 0x39cc3338c2e8e9f 0x34f4191825107aa 0x1ce41c882131332 0x58c4ce86b30ec6)) (q (w 0x1d3c407879f11a6 0x84c0af8409207e 0xc2d789390422 0x40e2402c5e7053e) (w 0x8bc73989950c02 0x266469e8323043e 0x1ce4109899b132e 0x200c40a899d100a))) (q (q (w 0x57c20483910e9e 0x16bc49c82110426 0x57e2ef85dd0d66 0x26522d7d1191ba1) (w 0x266c4308997141a 0x44f44b746b3910a 0x1040af91388e9f 0xd9c11c81408083)) (q (w 0x210a0afcc7706ca 0x3af45ce42399d42 0x169c6328a8a900b 0x330c350873b091e) (w 0x203c3cf8c00908b 0x234e2f888031576 0x169c63280631519 0x123c3538e311c96)))) (q (q (q (w 0x39fa49cc8d3098a 0x123c35381630102 0x203c3cf8c1d0366 0x267449c85ad0bda) (w 0x27144c588dd0226 0x238450b49bf900a 0x210c57d4a179dce 0x365c1fd91511517)) (q (w 0x161a57dc6fd21ca 0x41b456b8e3f0caa 0x18bc64880149803 0x34f46d48adb02be) (w 0x1d941ca8b2b0646 0x30be3368c1e82bf 0x330e44e80ef1bc6 0x1d941b3822f0282))) (q (q (w 0x35e61918d3d202a 0x156c2068041137d 0x161c8a88e3e937f 0x2b5c0ae847d21ca) (w 0x25126f1c6fd20da 0x38964cc8e1b8e7a 0x52c2f389bf1bc6 0x39b675e83950a62)) (q (w 0x39de20680411991 0x325450b81df1465 0x1d0473681130ab6 0x26fe4df840d0082) (w 0xbb414a90a703d9 0x24544df4e6d8842 0x451a4dfc40d0082 0x1a1c7d84f51842e)))))) (q (q (q (q (q (w 0x3d443038f5b8d3a 0x18145204f8b9202 0x3e5e1f48d929483 0x29046d4838b20ba) (w 0x26fc0af8915053e 0x1034020814b0a62 0x245444c415f853e 0x3f7e20680411fa7)) (q (w 0x13f4617415f82be 0x29241e781631816 0xfb42ad83230eca 0x5ec1c5877c9fc3) (w 0x3fa41e683cf11de 0xfb456a87271ea2 0x1e6436b8a1a8efb 0xf3c0b18c1d1816))) (q (q (w 0x2b54778899b1fd2 0x403c63b46d787da 0x1b5c1ca8d411437 0xa7c6648995132e) (w 0x26641f68ad50ab6 0x285c20680411fc2 0x3f843be81130ab6 0x26fc0af840d0082)) (q (w 0x57e75e85e70296 0x1b5e20680411929 0xdac1b288550c75 0x39a242ac22f0c0a) (w 0xd9c1168141113a 0x31f24dfc3911912 0x39a62d385ab0dca 0x28a422484c51241)))) (q (q (q (w 0x26fc7348163186e 0x52c24786a710aa 0xe44089855b0a62 0x10414f8a3d1bc2) (w 0x24e242ac15f081a 0x63446984c5108a 0xbd421084090346 0x84c2ad840d0082)) (q (w 0x215444c83910422 0x2194303484582be 0x21146d648658426 0x215443285311132) (w 0x168a422c15f0722 0x5743ac86e70cca 0x28cc60586fd09fa 0x14c40a585e71d9a))) (q (q (w 0x285c0ef87410ab6 0xe44089855b192a 0x1034020884502be 0x21162068041122a) (w 0x211442acebd1c49 0x10414f8d78908b 0xe44298814b081a 0x2da2432c84502be)) (q (w 0x3c40a0845d1f46 0x181c117903706ca 0x85410886a71b5a 0xe44298814b1bc2) (w 0x103402088651132 0x381a432c84502be 0x172c54c83cf18da 0xbcc0f688d382f6))))) (q (q (q (q (w 0x21941f68fe11eda 0x14c40af8391108a 0x52c20680410bce 0x144797897482bf) (w 0x13143ca80d31006 0x3a140868d1d035e 0x3d9c176807300c6 0x16b40cc81ed0316)) (q (w 0x179c2d585a302c6 0x83409e8bc480a3 0x210c028842d092a 0x3a12028c50b163e) (w 0x1ce1b585510072 0x16b40d78a1312e9 0x1bba422c5a302c6 0x449a432d0910c5e))) (q (q (w 0x18ac4ed49398c4a 0x150c31b462b917a 0x374c315872506c2 0x18ae28588651272) (w 0x6ba31bc8450b55 0x38fc64047259d9a 0x297429585a2908b 0x219677d86eb0cd6)) (q (w 0x16342e28ca71c7d 0x152c7428f6708ae 0x21941ae84e10aa2 0x2c7c3b2909b1992) (w 0x14485048658a16 0x332463b8319064a 0x1034020814b02be 0x179c4324051853e)))) (q (q (q (w 0x10402890a1072a 0x1460af814b081a 0x58c2d691570bdd 0x4282432c5ab0b46) (w 0x1fc44ed493982be 0x3cbc0d784630f2a 0x168c31b81630b5a 0x4f409a832f163a)) (q (w 0x142c6648073021a 0x24e44bac3910fe3 0x52c206804100a2 0x24e66e38a5c80a3) (w 0x1424dfcdc70e29 0x1462068041122a 0x32f439785730cb1 0x1cec4c54a33872a))) (q (q (w 0x293c3974a5d9286 0xd9c1b5807304a2 0x30de1c5905a978b 0x33246d489751af1) (w 0xc8c7cb8c37122a 0x10414f805112eb 0x28ca028c14b081a 0x243a519ccc9192a)) (q (w 0x3edc706490f98aa 0x1cec4ec4cbd872a 0x273a703c9551bc3 0x2672734c9d30e72) (w 0xe474f4efb8e72 0x153c6a2c89d1a8a 0x38a274fc5530a96 0x3cbe1ca8b2b1fa2))))))) (q (q (q (q (q (q (w 0x3ede7f4900f1b4d 0x3edc1b28adb1f4d 0x1dfc87b84209f4f 0x17c40f6880f07d6) (w 0x3ede2f38ee711c2 0x356a028c0511131 0x383432c843d08fa 0x356e1ca8c77062a)) (q (w 0x3f8620680411229 0x142802c315121d 0x84c81d40519fc2 0xffc11d50078722) (w 0x210c0058bec8477 0x40862858072a01b 0x4410e800b1fd5 0xcb41fd8b8c9fd7))) (q (q (w 0x1df41c88f86971b 0x378c315836a8efb 0x18ae836864d0c5a 0x18dc2d2806b1cf9) (w 0x2bec2858aa518ee 0x2ad409e810d0fe2 0x1e5440185ed0b5a 0x263450b81df0e4a)) (q (w 0x4342068041053e 0x39b61ff8e6c8fe3 0x103402089150fe1 0x3a1c33586368fe3) (w 0x197c3af4f878a16 0x3e1c4c6503ba2a2 0xd7448a810d0296 0x57c0a587f1072a)))) (q (q (q (w 0x103402087650dae 0x26323f8ce7700a2 0x3e1e20680412042 0x25426e0c3ff1b81) (w 0x57c7c34c199832 0x16327c3c7f11cee 0x16362a5855108e6 0x3e1a820c6fd1ebd)) (q (w 0x3e1e2068041122a 0x11cc7b38ac51afd 0x152c2a884e1201a 0x2bcc2858b1f1d0a) (w 0x1fc414f840d0082 0x263402883910716 0x24540af8e771f0e 0xa823f8c40d0082))) (q (q (w 0xa8258fc55315ae 0x10448a8b1f072a 0x1440a587f1081a 0x28cc1a1832c8fe3) (w 0x14fc45e4a3398ee 0xcbc6e885a304a2 0x17b42d68a330426 0x77c39287951006)) (q (w 0x43409e8135142e 0x2c7e2068041053e 0x2f14039889d1465 0x1034020829f163e) (w 0x18c02e80d29467 0x92c100832f0b4e 0x2e341b28c77049e 0x17c42d684c5154a))))) (q (q (q (q (w 0x1c943ca88030bda 0x4f409a8a1703be 0x1034020829f021a 0x251439e8fba963f) (w 0x202460c8b310d76 0x1d6c16185ed0cfa 0x2e341fd8f910b5a 0x1cc44e8a4f065a)) (q (w 0x10340208b1f06ce 0x3702519ca33053e 0x1c3e1ff868f0e1e 0x1c3c58fd0671b71) (w 0x28cc1c583950722 0x241964a33a1b6 0x37441288b2318ee 0x2e3645e87310e16))) (q (q (w 0x1f445e2c73d13a9 0x36e41ca8b8c9b73 0xa7c51985530aca 0x1b5c028815f0296) (w 0x1c423f8ce770fe2 0x1fc2519cb871f8e 0x405410147f19fc2 0x23bc217889d0722)) (q (w 0x3e5c3369113183e 0xc8c1e7806915aa 0x39dc6dcc3ed1492 0x10340208765053e) (w 0x3eda7c3c0510fe2 0xd9c1b5900f043e 0x403c11f8fa69f6f 0x285c09e813505e6)))) (q (q (q (w 0x35047db810d131a 0xfb456a829f072a 0x286e1798a1a847f 0x3db47db810d142e) (w 0x3e9e1f68ad5053e 0x3e9c1c58391145d 0x8fc1f68ad51de2 0x66469b423f9cee)) (q (w 0x403c7f481ed1aca 0x350445e825718ee 0x28be1f68ad5072a 0x3fa27dbc5ad19e9) (w 0x3db41b3836b0496 0x40327e3c3ed15aa 0x28bc150505b8722 0xa7c73b823f0aa6))) (q (q (w 0x1b5c0af814b0bce 0x3f847c380510fe2 0x10448a88ca80a3 0x3cba028c051081a) (w 0x1cec44b415fa00e 0x150c5f3423f90fa 0xa5417e47f1806e 0x2f9e0908c20945f)) (q (w 0x30868ae834b1a81 0x103402089151479 0x2dce31f8b729e5f 0x2c8a7c3c0631f81) (w 0x3e7c6e84fe18072 0x27944254f9f98ee 0x100421081df0586 0x198452785a2a0c7)))))) (q (q (q (q (q (w 0x1d743af824b1912 0x1d9473685cb05fa 0x103402085e7053e 0x76c0ef84210dae) (w 0x35fa527cf2f0802 0xe448288c898b96 0x1440ed8a4f0716 0x24544424a4f9e5e)) (q (w 0x39b6028840d0082 0xe4c56b904102a5 0x419e097902082a7 0x1b9c2178ac515f5) (w 0x54c326864b0c4a 0x54e1c9906d0dfa 0x54c312c9151335 0x39b41c98ea1192a))) (q (q (w 0x3cbc20680410eca 0x2384773879682a7 0x39b45278ecd03c6 0x15644c6464b8dae) (w 0x24540a9864b0f2f 0x419a0a9c40d0082 0x10448a81530726 0x54e73b8e6d081a)) (q (w 0x3892325c2d31be9 0x1034020891502a6 0x293e5e2895482a7 0xa7c44b89750e99) (w 0x54c028840d0082 0x22f46eb882292eb 0x2cb41b3825102ae 0xc8c69e90151b52)))) (q (q (q (w 0x25d41c98e77053e 0x14c2d24afb82a6 0x55c09787311732 0x1084848836b078a) (w 0x356c10986b51ec2 0xa7c595815f165a 0x54c1c9840d0082 0x39dc4ba8afb092e)) (q (w 0x36a66eb820095f7 0x39b667a8ecb19e1 0x78c8b18559142d 0xd9c08689150d3a) (w 0x103402083230eca 0x54c4ba839315f6 0x80c33d49759fbe 0x299653282aa942f))) (q (q (w 0x18bc6748adb11dd 0xc8c69e8a491fc6 0x3db41f68ad50eca 0x2b4c0cc8d0695f7) (w 0x1df417e8a2f0516 0x1df60f68f6d15f6 0x22f42a989151f4d 0x54c4ba840d0082)) (q (w 0x16406d878e9ec3 0x418c0d881b3044a 0x20bc3bf879f055a 0x223c7b0889516e6) (w 0x95c17a88911cee 0x212c0c680870efa 0xa7c43b888103da 0x14420680410bce))))) (q (q (q (q (w 0x25d47b682c30766 0x16b485c422582a6 0x3b9c1458ad31a0e 0x240c17e8a2f11c2) (w 0x1034020829f1202 0x1df60a989751eda 0xfb456a8ea51c51 0x39de2cc8d709c53)) (q (w 0x28bc1458ad31a0e 0x2bec3be8e2905fa 0x3db42068041053e 0x21923bec15312ea) (w 0x341c4708ee72036 0x3bcc3318661122a 0x3f1c1b28157117a 0x84410983ed0eca))) (q (q (w 0x8941258d3d04ae 0x1df417a840d0082 0x8964ba81531eda 0x8940f18ebd1109) (w 0x4074828422580a2 0xe2c1c983950722 0x54c0288975044a 0xbd47144051a07e)) (q (w 0x3f1a0a9cf6d1202 0x8961c988bd02ae 0x3c123bec13b2041 0x2692432c42d0922) (w 0x251a4bac8910ab6 0x1cba57dc87d0ab6 0x274a610ce0d1842 0x274c7d588710c96)))) (q (q (q (w 0x163464c8e3e9c53 0x70a64cc50b2002 0xa6c2584f618142 0x13e015804e8963) (w 0x11ea7d3c5db2001 0x49c826447b853e 0x389e3528e269f57 0x3cea205c3510815)) (q (w 0x1a945b54f3b82ee 0x3f160098fc496d7 0x32d25b4c5dd16d1 0x1abc0814cb58c2e) (w 0x40063b1913a8207 0x3d4280dc1a92291 0x85c3874f518e4e 0x246621b89188e1f))) (q (q (w 0x2d826acc4431ab1 0x3c44fa4b61886e 0x3f063538fc093eb 0x4112232c6a708c9) (w 0x1ab436050218d52 0x411621b90c68d83 0x5527aac7631ea9 0x1c9c8034155842e)) (q (w 0x39b60078e6ca00f 0x3f72592cfa11649 0x147c7d74fdd842e 0x17a61cc85e89f5f) (w 0x1a5a0fec1fd060d 0xe5470643078432 0x234e1fb88d28d2f 0x3532706c59907a1)))))))) (q (q (q (q (q (q (w 0x3e846d84d4d9656 0x162e305858a9b63 0x2da2305c0171f89 0x10dc6ac4b698d4e) (w 0x32be3548cae9ab3 0x17a2736ce6d12a5 0xe2c7f945e98426 0x3fce7d090e89f8b)) (q (w 0x1f2a183c2f1060d 0x39b440047cb842a 0x418e0338ec4a09b 0x161c21a8c4d1e09) (w 0x211c6648f5f0dfe 0xf3c1f48d3d202a 0x19b473950678646 0xf541f3876520ce))) (q (q (w 0xd9c53e81b7079e 0x364a833c323039e 0x419c835cc370836 0x4c482650678646) (w 0x179c36b9067026e 0x144797840d0082 0x3e8c73680b0a09b 0x74c48a904d0386)) (q (w 0x144206804120ce 0x3cbc14f86d70bce 0x4dc09882029cdb 0x3cbc0c28e6ca09b) (w 0x34dc8024e6d80a2 0x106c1c88185079e 0x3cbc36b90671cda 0x179c206804100a2)))) (q (q (q (w 0xc8c83583668daf 0x3cbc36b813b1fbe 0x3d2c40646d780a2 0x39b643c80191046) (w 0x3bcc797c6630ec9 0x10468383cf062a 0x3f7e36b83ed081a 0x3f7c0db901d1f8d)) (q (w 0x3b227efc6d700a2 0x1c242c3843516be 0x95c39787351732 0x22bc47783210496) (w 0xfb456a8d07079e 0x45740c28f6d039e 0xa7c7b68fdf0e4e 0x1b5c20680410bce))) (q (q (w 0x23ba5afc05103a6 0x3bcc6ce8fdf8522 0x2d7c1c8838b072a 0x1b5c1f68ad500a2) (w 0x27c642189f096bf 0x255442c82d30739 0x2722802c951129e 0x21b44e789d516e6)) (q (w 0x419e404873d1662 0x419c2f8506b8bda 0x16b42d3848f11c2 0x3e2c664900520d6) (w 0x1b5c2068041053e 0xfec8ae8f90a0cf 0x10448a8e24a0d7 0x169a5afcb5f081a))))) (q (q (q (q (w 0x2dcc4ca486590ca 0x265c2f888091662 0x3254470899b10c2 0x179c5998cc9122a) (w 0x103402081cf03a6 0x197c46f50a580a2 0x1bf46f1815d1802 0x179c0e790a5072a)) (q (w 0x1b5c5af876500a2 0x3f1a5afc40d0082 0xfb456a901d20b6 0xe446988e9c9bc7) (w 0x41ac6f18b1f20ce 0xa7c028813b03a6 0x10340208cc90e1e 0x378c74f86d716be))) (q (q (w 0x41ac20680411992 0x2d7c028813b03a6 0x3a12698c29f0dae 0x34c464cc50b1932) (w 0x179c48a8cc90eca 0x2d7c09d840d0082 0x1ca698c051039e 0x403251ac367146a)) (q (w 0x28d41c8841b1262 0x325469849319466 0x22ba51ac40d0082 0x34c609d8fc7030a) (w 0x3ce42a884b70ec9 0x3c07a80f914b2 0x182c698832d0012 0x4ec1ca83670a62)))) (q (q (q (w 0xcb60e9872720d6 0xcb43b2862b2081 0x28d41ca872706d6 0x1042f3829f039e) (w 0x2d7c09d86d7081a 0x103684b832d80a2 0x1be437b8385099d 0x1c6c39186bb0d7e)) (q (w 0x12de39e8948870b 0x75c267c915131d 0x1a044ce460b865a 0x3eec1c2462b8e72) (w 0x1e6c5008b311992 0xb4c08981b30f32 0x241444989cf010e 0x23644c189d710da))) (q (q (w 0xe1624b90ab0c56 0x42ac315c55d0f75 0x24821c2c497070a 0x11244ce86f789be) (w 0x21c444b8087161e 0x1be61c2873911ba 0x2c3c22486f71331 0x23644368893010e)) (q (w 0x42ac31583850df2 0x10340f481e7092e 0x35e463b43858c16 0x3e5c5208497986e) (w 0x26dc39d8e631292 0xcb41c2860b053e 0x26c44ee8a728c57 0xd9464a810d043e)))))) (q (q (q (w 0x218c0438e6306ce 0x26dc315839303c6 0x182c196829f119e 0xc8c7cb84968c57) (w 0x1cec4a287650d4a 0x79c14f8681133a 0x182c1c2862b092f 0x18ae39e88c4870b)) (q (w 0xcb446786811195 0x234c0f646f78c16 0x9840b18d068df3 0x1dfc3cf82ab0362) (w 0x27b433e86bb105e 0xb0c8ae89b11de6 0x1be41c98f6d02a6 0xcb414f8863010e))) (w 0x54e1c283ed0c16 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,123160269013145),(2,3210026235790281293849),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(32,1004403328727646255),(39,114910240563337),(40,869295344000442415),(41,9298262516566905512115),(48,111611974123661),(57,569519521387309359251695526038),(65,8597191663976556691608),(66,16913260668),(77,932325396946477086),(82,589328978760583911203012952223),(89,1121530463943147702),(93,9187568541327712297144),(97,16711983320),(111,14966964254),(117,116560246309013),(129,932341341542989959),(143,87421443268750),(159,6715326496793754263686),(161,963876435344416913),(162,963870386017198219),(163,15101214925),(169,2765621836168825426260673027931518858959380511),(170,9335169496821240537242),(172,2398346971400487747601),(174,75264635291046463315312792),(175,5111783787408689519474229879693486),(178,8781438404139701903502),(179,123615100178952994481725446),(183,34457485285851971472023562),(184,846779546229530781),(202,76169411027718040785748122),(205,121508115734677),(210,121508719665298),(251,80273610948643),(254,2028404386284037923462673126735878),(256,873790146729820294),(257,873792345753075846),(258,873796743799586950),(259,124804368777350),(260,14905419600110310195234),(261,873791246241448070),(262,873793445264703622),(263,873797843311214726),(270,107214464712872),(272,1116992773347090489),(274,626472924070831977511016300697),(284,6789212565475876470904),(285,1139543209829400749),(286,1035927981531660455),(287,138550948593688),(288,1035927981128999046),(300,76171182140342293014855834),(306,1342104577746755594),(308,4929100957977402469016370397888576),(312,127004197142558),(317,837765199746654346),(319,16616688737389691836617105506075492358),(322,4464634536726975152184),(323,1116998270905163831),(334,8707655931444491026493),(336,1117005967486885977),(339,626472924513693461712236642456),(357,1099011912292032595),(383,1080969475564880016),(384,75264635363109006095352008),(387,75264524673627466696597649),(389,136355885326525),(390,11437499272096421175318),(392,11289920813158069854226),(393,11289920815357093109778),(404,837769598330101906),(405,1089971177462849682),(406,106115153797167),(407,111611772813446),(445,138550948642846),(450,76171477220698975918022703),(452,9150233632238566301712),(462,36574175471427284732608529),(465,7158165463548002771082),(495,7084252354570109820987),(497,8194885798074592952549515871928349),(503,1071969424813433002),(517,711652309847171095),(518,9298249007417693495343),(529,80273610948675),(530,1135020366264803421),(532,23757471843),(537,14794739153262386675778),(550,1468229558448218118),(556,1040450275608486035),(559,132506319167658),(560,963883583378350214),(561,1035941177416278150),(562,1035945575999725768),(563,1035945575865442438),(573,1080969473349263407),(575,869298644079329310),(578,936862535504150670),(587,5111768926989582313216361828171823),(591,8265082710607321956496),(593,1826902),(594,1080992019110232231),(599,132506319282349),(600,130302598029450),(602,72241509049238551336198351),(603,123157785501792),(605,70124486651089690659840030),(606,1085495067438227601),(615,15034204256),(618,8892357580805304344770),(619,8412670175645416308881),(620,8412728724089973891266),(624,1094500068206264470),(626,8412728724089973784721),(627,8892357580805304238225),(628,8892357587952331268290),(629,1067481219825541326),(630,133057014005819),(631,76473450493222303252594718),(635,1080987069898670224),(636,8892402629997260906665),(639,1522279351851835410),(642,1139547610761617589),(644,8523422700980447428758),(649,1089988771796639890),(669,1121529913381609641),(670,9187347846252058771629),(688,626464157734965955508469891089),(692,9187505488733838868674),(708,1117015867454570648),(709,62476231120297846563851675032787419202),(710,614085967522769794793001386134),(727,8929075414271926919334),(730,123314123386407213708361757),(732,307039356319737415769300418588),(738,1026942224498704541),(742,1139544312227045589),(756,9335174024610325127337),(764,3209985700644520189966),(769,125903880405126),(771,16242229475),(772,1139547057717338269),(773,999905232430555183),(774,65288783422201560281809041),(775,1826846),(782,13208413754460270772294),(784,13208413754460270542886),(785,13208332681418425950255),(786,16644817016),(789,102265185525790),(795,5030587290559263472118067659792406),(801,9150422813659485626426),(803,9150404799260976144438),(805,4169432588351825109009),(809,72846377841457033391915177),(811,1117024664621465768),(812,1080992019110232232),(813,5132063720829920483788770644697288),(814,1117024664621220008),(831,2535581007851665260734022372622370),(832,1843407),(833,134702188167317),(834,307042076661049923723839471650),(836,1121515067961442473),(843,76171514204269011489185972),(844,123160268374102),(845,1135039063399170220),(857,614090803521155593102628233272),(858,76171513983567890065268905),(860,7464553199813961816979552584138841),(864,8523269561548874842287),(874,931039112868091513011654033446),(875,1135013221251162159),(877,93696068076206599713513494),(886,9335147000266197999803),(890,13872496542212319518776),(891,999905232429637662),(893,13724936101522781667380),(903,1139547061408506029),(904,1117027414004367540),(905,9298262511619103187123),(906,1135043461982617780),(908,124523824041332732282282032),(910,8539496118570289373311757392994342),(914,86445796998760756905500694),(915,139104932995265),(916,9335174030106943537182),(927,219910647988282),(933,4612231005115496538168),(934,133051108532248),(935,138551351525440),(947,106394770402106484743479383),(948,589328980125787104889837568134),(949,14499438098204019736582),(950,14647012050793696149510),(951,11031603344631304355874),(952,2312442300355490579888528234397714),(953,14942159955973048975366),(954,15089733908562725388294),(955,15089887040847405711394),(956,3449143),(957,1445717610041507888),(958,601708380518645410687492743327),(959,3547439),(960,932341341543014539),(962,3547409),(964,3449113),(965,3514649),(966,3547417),(967,163425615864559321056148537350),(968,73148129617964379319517330),(969,102816082411559),(970,3383583),(971,963883578075914329),(974,3514655),(975,3547423),(976,14499591230488700059682),(977,14794739135668052885538),(978,102816082608270),(979,14499591248083033849922),(980,3187015),(981,8228094636420488282251),(982,4868367632043137990955483775762574),(984,1445681871819456550),(986,3481903),(988,1040432131183337622),(989,138554706690072),(991,3055923),(992,1589801458478759958),(993,16624574910307145563291670),(996,3547447),(997,75264524673617571024928937),(999,2629947),(1000,9150422813660022513722),(1001,80273610948709),(1006,4169432579004432842800),(1007,16175087821),(1008,2028448957264014187361744988487686),(1009,3285347),(1010,14942313105852063088706),(1011,132506252337287),(1012,711649014735487006),(1013,15052993570294320398402),(1014,1035908187906162790),(1016,119310837670039),(1018,6862891436128740794384),(1019,15101173914),(1020,3449175),(1021,3514711),(1023,139104396050640),(1024,1135040156803350662),(1026,1523837),(1029,4169432588351825379376),(1030,1080944184179867760),(1032,702641815480746012),(1034,3383655),(1035,3449191),(1036,1400676665629884454),(1039,11142297321521979711530),(1040,999920077448372381),(1041,1116972981198831736),(1043,3088753),(1044,4169450606597081858096),(1045,1292558934397468686),(1048,1819518576525467666),(1049,589316285113278448538756702378),(1050,9334921798841869369497),(1052,1121528813870317752),(1053,1949921),(1055,96218408665227),(1056,74959009283906837427200087),(1057,1026919683100868776),(1058,9298276039463033053394),(1059,9187573042176412975271),(1060,1121530463808970968),(1064,1771099121151404851217),(1065,1441187618846343197),(1066,1982650),(1070,10588822942266880737311),(1074,549711876000568456122660438150),(1075,810742502202146832),(1084,684627416971264024),(1091,963853886832238615),(1100,16913416398),(1101,927827293534429245),(1102,1035943925054292115),(1106,102816283967627),(1107,4169450593402942357552),(1109,226514227175512),(1111,869297544769151130),(1112,16913416415),(1115,8781474434036165386382),(1118,1121523865061171383),(1119,282270278373146871828672757766),(1120,1008923974476701785),(1126,1139547609419407541),(1128,1117015863091470423),(1135,1139547611231781084),(1136,1080977169931051089),(1137,819735405792378934),(1139,837749804301860922),(1141,864771402066083904),(1142,4464634531228745654297),(1143,1026919682631098536),(1144,1950089428668399638),(1146,113259496685702),(1147,963869287847886934),(1149,1008886590141939808),(1150,133605831188693),(1151,133605831123122),(1152,16175128798),(1153,15503966415),(1155,1292595222710714416),(1157,36574175471422335386845231),(1159,1135040159085330600),(1160,6715398548333900587023),(1162,1818831),(1164,8781686124661746294989),(1165,1026942225639629000),(1166,810743601982406702),(1167,1080962878159519856),(1168,13960339654),(1171,1139540460714565787),(1174,963870386016215063),(1176,189339732067377735097875450303686056858171331231187094),(1180,1135043461982576825),(1193,16913416378),(1210,8855401009271242760281),(1213,596759038729620380977033912376),(1214,968389381022015641),(1235,133055268962363),(1246,130304678666394),(1247,1135043461982576820),(1261,133605160050886),(1262,8264925050529462878257),(1263,864786795631353905),(1264,1026942225639678146),(1265,8781650092016033931406),(1266,11142049619144025038865),(1267,2629919),(1268,176473696845846),(1269,69823878667341090608521391),(1270,9150621011627119288416),(1271,2810177),(1272,76472970675220451356410024),(1273,6420237140058287759494),(1274,103366643605651),(1275,8191286726563405881489),(1276,3547457),(1277,157784281120816),(1278,74055672641002328379064522),(1279,102816283074587),(1280,3449209),(1281,36574175471422335386771481),(1282,4464634540573453647920),(1283,133606233923782),(1284,8412692696941886718105),(1285,3383599),(1286,36574175471427282584936465),(1287,4464634536726706651192),(1288,13872496542763753201752),(1289,2892063),(1290,194065882857486),(1291,71939425105225539768107142),(1292,4464580488031405129753),(1293,4665518767835369038365595478114449),(1294,1139547609419391129),(1295,3579064711049407315982),(1296,36574286196931022469922886),(1297,8855473062466563088465),(1298,8855148803293056737310),(1299,86446387447722085613559833),(1300,3579064711049407315990),(1301,2398328957552807985190),(1302,14765670607),(1303,8855504605810728960144),(1304,15973843139),(1305,74962440810696296556298390),(1307,1094496770007425226),(1308,71635164107590728847581198),(1309,1094475876802936979),(1310,16913121466),(1311,106394770248984097413333089),(1313,828762948495417479),(1314,9335147008512400974026),(1315,3023151),(1316,1094478076094898346),(1317,1441214007528063023),(1318,8855139778499468304443),(1319,136355683713144),(1320,1585329197751664657),(1321,68916963040788673358667911),(1322,39881627086777164891029225775240962187),(1323,8965991420966902775942),(1324,968374535870169230),(1325,11437526296992653131814),(1326,16913031354),(1327,999917328803635350),(1328,129754184671371),(1329,132502896615563),(1330,1771099123350428139534),(1331,1288059732078305294),(1332,837771247731761298),(1333,139104596893867),(1334,995401079087431744),(1335,176478126571608),(1336,1445681871819423758),(1337,1771099121151404851214),(1338,1121523864993988761),(1339,1139547611231568050),(1340,1139543212849643722),(1341,2398346971950243561486),(1342,1094475876803010707),(1343,3514721),(1344,2892097),(1345,176478126571600),(1346,3579082725450198777904),(1347,157786428899408),(1348,29319845686869334409003022),(1349,626472924476817994559859818664),(1350,1134987379708313724),(1351,1080981022584717456),(1352,8412728729037776216258),(1353,9335079445721964413122),(1354,139102114128026),(1355,8781690611216795689130),(1356,999920077649698973),(1357,1008893737302753326),(1358,11437814539463432650783),(1359,626455997486016870419141066920),(1360,878304192523108507),(1361,64080595611984007657504902),(1362,14899970243),(1363,3383607),(1364,4464634531777360658488),(1365,96723363809133160428929071),(1366,2629943),(1367,2398324453952576495638),(1368,1139516821147066461),(1369,1292563883072208918),(1370,16980418780),(1371,2810143),(1372,3247018808625449877526),(1373,3383639),(1374,3088727),(1375,1139543211641364653),(1376,1292563332980850710),(1377,7896026205551691227270),(1378,1139536064882999490),(1379,9150593984536427307062),(1380,3579064714901121007638),(1381,9150593972441799458873),(1382,7121285487298574753916),(1383,1044962120432017583),(1384,626469599377402717224318861506),(1385,1139540462862344379),(1386,16980418748),(1387,1139547611231617208),(1388,12617998475),(1389,869297544769192109),(1390,133606032556210),(1391,1139516821147631770),(1392,1139516821147435059),(1393,846779546229497995),(1394,103366643826827),(1395,8228117154968917844127),(1396,999901932284985486),(1397,999917878961684627),(1398,864778549428609088),(1399,67103315912804819283296390),(1400,1071959527463968934),(1401,122060220686486),(1402,129755929600175),(1403,932341340804694166),(1404,1085473625686343855),(1405,7896044216647773003834),(1406,76473745663678469782438082),(1407,76169411027715291604025498),(1408,133606502359210),(1409,2398346971951317434382),(1410,1139547611231748312),(1411,9335115473417257050290),(1412,8486367031562886520896),(1413,1035945575462789254),(1414,1040432130981970062),(1415,3247018808625449869326),(1416,1135007723425087518),(1417,1134992872366907451),(1418,8486340029205837258813),(1419,130857387450534),(1420,2398328957551734079502),(1421,783706608773414958),(1422,133605092835482),(1423,1089973376486047912),(1424,8412557571358597644445),(1425,1035923583082487942),(1426,74962293218737005958398120),(1427,8781519474430888452238),(1428,869297544702107818),(1429,16711983288),(1430,842274297670213779),(1431,1085498366644265136),(1432,3481969),(1433,1117015867252736089),(1434,130855441244333),(1435,1116994424628682904),(1436,1441187618644942865),(1437,963883580156289113),(1438,1116998273120780461),(1439,71939498851661743459262606),(1440,103366642786347),(1441,71939277589826895831220359),(1442,102816753819802),(1443,16624574905800796888285198),(1444,9335079425928473149594),(1445,2028404384168011861222355525255174),(1446,1693488165703065656),(1447,13872496542762679066649),(1448,9150593954294085918775),(1449,2398346971951317467150),(1450,8191291231260732743815),(1451,9298167940976341516444),(1452,175934544551992),(1453,626470506366924346621248897200),(1454,999920077649698975),(1456,8486502190685374505165),(1457,13872496542762075086873),(1458,1094496770007408842),(1459,130857051578507),(1460,13893157006),(1461,133606166577325),(1462,130857051480203),(1463,36572404372303933834919974),(1464,9298275989428407902297),(1465,111225640025575111036100625),(1466,13872496541113814548536),(1467,139104396001450),(1468,103674724075314193145274424),(1469,139104597450972),(1470,7084261359569871495198),(1471,9335124482267993948349),(1472,76472970805837486410498242),(1473,34156139369243293977493518),(1474,999917328333758611),(1475,1117027414004408500),(1476,34154552728568326877552662),(1477,2398346976349900914710),(1478,42041886285921773965133092213197562030),(1479,1139547611231699126),(1480,999920077649698963),(1481,139104060407989),(1482,1071960626908471438),(1483,1071952929991499918),(1484,1103514963975757970),(1485,1085473625686335657),(1486,13825949821),(1487,16913260730),(1488,1117015313335722073),(1489,102816283967647),(1490,1080977166776803345),(1491,14899765402),(1492,1135040160829743221),(1493,122059885240474),(1494,1139547061072363632),(1495,1139544860908855483),(1496,130857454854339),(1497,1080943079768596527),(1498,68915671624570731414888598),(1499,1013428127551529110),(1500,8191304739859517849742),(1501,936862535503962271),(1502,1040449725315760270),(1503,564559297937638673671957897362),(1504,8412728729038313152706),(1505,932325396946477102),(1506,136355683172411),(1507,68916963067816319242567830),(1508,113812541137055),(1509,122059885224090),(1510,8855301946026721869968),(1511,8412728726839155589314),(1512,7084401006900703273116),(1513,968389382498336903),(1514,8412715216039937900698),(1515,9187505493132019597506),(1516,71939277553795349764890759),(1517,5111783787408652626005325860470984),(1518,1026944424931295426),(1519,13872496542762007986201),(1520,4868367622369997219397697046446222),(1521,837768498281513018),(1522,122059884806283),(1523,828762948898070675),(1524,1035929630799093894),(1525,69519986937908557633470598),(1526,8486326530506415587462),(1527,18438295717155610424459286),(1528,828762948696940713),(1529,1094477526070509718),(1530,1094477526070542490),(1531,869297544030929050),(1532,133606166700233),(1533,999920078119674058),(1534,1121530462131003561),(1535,11843201539279130247199),(1536,5132066197314019215469570044534936),(1537,3579082729848245289008),(1538,1099011914909311159),(1539,1094496769738989718),(1540,139103120760986),(1541,3247018815222519644185),(1542,123709354033359),(1543,1585320401323089945),(1544,139104597319868),(1545,1121530462063894697),(1546,136905573990569),(1547,999917328870744214),(1548,1080982122230399088),(1549,3247018815222519644182),(1550,1288077324264357913),(1551,1094498968359362743),(1552,41875732786451682385864962162726125712),(1553,708163969013848120577982390303),(1554,134156727935186),(1555,2066283061724846407694),(1556,1441220604597829661),(1557,157784281153592),(1558,103366643826847),(1559,8966194095595055407275),(1560,9187564047074940551344),(1561,134702725243050),(1562,1288061931101593622),(1563,76171292622637906039029932),(1564,10551929455767118389273),(1565,8781650092566124912779),(1566,139104194674893),(1567,130857051701387),(1568,1544765462205054998),(1569,3209985700644520189978),(1570,2066283061724846440470),(1571,3247018815222519611406),(1572,3247018808627060531226),(1573,1425454),(1574,1094477526070411403),(1575,1035925232752582790),(1576,100616656593031),(1577,1734183115005848895502),(1578,1089970077414260861),(1579,1121529911972389045),(1580,1288077325875011598),(1581,9039899958162292932664),(1582,71939498793112749145948328),(1583,4612122915974116999197),(1584,16644825208),(1585,999917878962176135),(1586,8781650092566125297799),(1587,15906660574),(1588,5030592245946530158944270576828599),(1589,15906619595),(1590,1139532765811146906),(1591,122060556353741),(1592,1071980968813109418),(1593,569519521424225367597751271618),(1594,194065882890254),(1595,8486331036855090659496),(1596,1585329197751697425),(1597,3579064714901121007686),(1598,9298240007917235052746),(1599,1288077325875011610),(1600,9298276039463033012434),(1601,1103483076057931942),(1602,4464634540575601393744),(1603,1589886672844808214),(1604,16979959965),(1605,9187550532427432263849),(1606,75264524606063576010268817),(1607,67102135172563114608607318),(1608,1121529913046130869),(1609,589329584920792352575284904130),(1610,1974494),(1611,1121530461929537689),(1612,41210997086670939694111912980561199254),(1613,999914579554689163),(1614,12987647368352238411856),(1615,11437373169657520209951),(1616,129757540376778),(1617,74962293209726508034818248),(1618,1135039062660997324),(1619,1076485120411271378),(1620,139104530301141),(1621,4464580488581832212536),(1622,76473561164708137047490754),(1623,842269348726972551),(1624,576949579732942313738684973250),(1625,1121528814205984976),(1626,1103484724587069579),(1627,4464634531777360658457),(1628,11806425149669825175577),(1629,101167352135815),(1630,76171514204269011489185942),(1631,9298253519815964197066),(1632,139103389196475),(1633,601711100896761335347867213971),(1634,71938244446040934288015515),(1635,4464503924087350042638),(1636,1892574),(1637,999920077112828063),(1638,7626953570371634206016490371997718),(1639,76473745632148872733720770),(1640,102264246083600),(1641,139104395952309),(1642,9335169527061367455956),(1643,999917328870269063),(1644,130857722790027),(1645,1085498367919333575),(1646,1085498367919333552),(1647,68916704736828746720600217),(1648,76171477315283916290687186),(1649,1139516820946280621),(1650,133606502359242),(1651,819754099772031030),(1652,1139544311555596466),(1653,12987642848257789141080),(1654,36573585126071831024336951),(1655,8966117537701804040345),(1656,122059885076619),(1657,122056126586973),(1658,122060556165259),(1659,7342241038884607246416),(1660,113643491673817066601381971),(1661,120960373448843),(1662,534855084556336815274632355976),(1663,12618099930801560543254),(1664,122060555935883),(1665,1071983720075436198),(1666,238054401105946),(1667,1139516821147566234),(1668,3579082729849721864214),(1669,1139543211641413819),(1670,29319845722916825340444701),(1671,1585335794821431325),(1672,596759038729228549667041058872),(1673,1089975025887764626),(1674,73146911988722182323912850),(1675,8929066404872709161106),(1676,8191327264457543041159),(1677,9335137990867450216649),(1678,3579082725447916797974),(1679,139104395927753),(1680,1949911),(1681,1974487),(1682,36574175471427284195794969),(1683,1139544311555645621),(1684,9150404794861318774800),(1685,103366643654795),(1686,8929224051753341321418),(1687,133056008208589),(1688,76472491059874535176593567),(1689,1135039063466205371),(1690,139100771688602),(1691,106115422855322),(1692,626472622208469602207538938050),(1693,9335169527061703000269),(1694,1094477526137757862),(1695,1585335794821365789),(1696,1121502422705299632),(1697,71939646596776408078729384),(1698,599232500034174211926862971030),(1699,9335119975917305544858),(1700,9187500967539139477657),(1701,132506319446221),(1702,623997044361407791257462661287),(1703,837765199746654363),(1704,71939425118740739381379227),(1705,1121523315976560841),(1706,589329584920792354225089265858),(1707,9187505488733100589209),(1708,1085495068646342861),(1709,41875732786451682312077987517155360936),(1710,133053390454808),(1711,1441220604597854264),(1712,1139540462862344349),(1713,1139547610493149365),(1714,139102986395821),(1715,1139547609687875765),(1716,1892567),(1717,9150670557827942441133),(1718,8929070911221921120426),(1719,626471715514154437426950881460),(1720,133056746307754),(1721,1139543761531543739),(1722,842273746773524627),(1723,1121530462130856117),(1725,134706416558269),(1726,1139540462862180509),(1727,139102986281117),(1728,1121523865061089449),(1729,1121523315305275561),(1730,1121523865061040297),(1731,1139547611097399465),(1732,72846562281873423809978566),(1733,76473450466229296280797378),(1734,977398780709626007),(1735,1121529912375042229),(1736,103366643826861),(1737,1094478076094898349),(1738,15973671119),(1739,139104597278893),(1740,130307027779789),(1741,76473745663674070997852354),(1742,103366643761311),(1743,8412715211641354518682),(1744,1094478076094898330),(1745,1121529911972421813),(1746,1139544862318100653),(1747,869297544769175725),(1748,73449401720563068510027910),(1749,1139534415682797776),(1750,9298249016216001364175),(1751,76473745663680668939780273),(1752,75264524673638461812965552),(1753,589328980125800619537413562570),(1754,14564368591),(1755,8929224051753341280461),(1756,626471110940523609084204081326),(1757,8781668103664690380938),(1758,9335174029561080512725),(1759,824246153117778006),(1760,139104597057709),(1761,1067474072060125338),(1762,3579082725447916765198),(1763,16443416783),(1764,4169450602750334599185),(1765,4169450602750603296816),(1766,71939277558301698439864459),(1767,1071953480082833547),(1768,8929061902373466046630),(1769,134156727894231),(1770,116009148244110),(1771,133603213631627),(1772,8966117537701804040339),(1773,1121529913046376658),(1774,1094496768799236243),(1775,9335137994166119268546),(1776,138555109081147),(1778,8707890146113576337576),(1779,1094478076094660755),(1780,1585333595798167632),(1781,1121523315305160857),(1782,1949903),(1783,8744783628215627874498),(1784,1017936123883004058),(1785,1892559),(1786,4169432588351825117201),(1787,13577348635934461657136),(1788,1072118340563749921398324912159),(1789,1094493471136932041),(1790,1139547609419415733),(1791,626472924513747514806054297794),(1792,2066283061724846432270),(1793,1139544311153000629),(1794,1139544312226742453),(1795,138555109621880),(1796,1121523865061171369),(1797,1135041812513890484),(1798,995407130697097386),(1799,26296534905579585715617823),(1800,116009685147786),(1801,1071978771065200775),(1802,103366643630219),(1803,1071986467243679883),(1804,846779546028163211),(1805,13825949811),(1806,1094496769134510227),(1807,4612122915974116933661),(1808,139104865443997),(1809,102816284008602),(1810,16242032826),(1811,133606166577322),(1812,5111781310923741823189236738359343),(1813,102266796220470),(1814,1441220604597764125),(1815,102816283836555),(1816,13960339598),(1817,4464548965583463874585),(1818,129757338747019),(1819,999914579554689183),(1820,102816485294234),(1821,42041886280970014250817021570335572137),(1822,139100771664029),(1823,133605831155925),(1824,8781442908838773792903),(1825,103366643802266),(1826,133606166700245),(1827,69520872399639044158505094),(1828,8781546491630270398599),(1829,122060556288147),(1830,1139544860908757149),(1831,8781695141208057569449),(1832,1094478076094881962),(1833,846779545692659851),(1834,601708682971470254828078858434),(1835,73450582312183234219262006),(1836,9150449805020680085568),(1837,1040428282691272873),(1838,103366643761299),(1839,8892402629995650326701),(1840,4827763193918320661489088323436598),(1842,76472970805837486276231322),(1843,139104060121269),(1844,138554707411056),(1845,1103514961828012178),(1846,41210936024015171509375167394665472048),(1847,549710364511297581606077931658),(1848,4827785482278861670450123736801302),(1849,9298276039463032750258),(1850,1950085030084952078),(1851,1090000867028189339),(1852,9298023808193931870364),(1853,6899906535768877908119),(1854,873796744135131270),(1855,71939498914724234011033742),(1856,8966135548799832473746),(1857,69521425950599287017750671),(1858,69521425950599287017750662),(1859,133605831139506),(1860,133605831139509),(1861,8966135551548611543186),(1862,1040432681274695830),(1863,71938244391981243870298246),(1864,8265118731706551206032),(1865,71939609680754869359984774),(1866,1135039063399309484),(1867,7600824254975101558835),(1868,69823878766432928203858114),(1869,130857052004522),(1872,15369437304),(1873,9298086860785455997021),(1874,1085473625619234989),(1875,1049460773398061206),(1876,1445686270402904102),(1877,132504238899374),(1878,62871743471230694559121424),(1879,1017935575335125146),(1880,71938244450550581296488618),(1881,1071983720074961031),(1882,4807475826508591366795195292188810),(1883,1657452763561164848),(1884,8486511180284925698087),(1885,6973162020229423120398),(1886,207),(1887,139101778206877),(1888,9335169526511208620205),(1889,1657454969026912304),(1890,599230082293228958457462407307),(1891,113643491678320666228744217),(1892,7158165463547197513866),(1893,1089992620221554834),(1894,927843788424183835),(1895,626471110534659216713761439898),(1896,9187564047074940698790),(1897,1360178899908419626),(1898,999886538786652175),(1899,1139531665762648237),(1900,9187564047075276095689),(1901,130857051988138),(1902,138554572750960),(1903,16913121339),(1904,1071984816164249742),(1905,138551350526011),(1906,138553498271803),(1907,927828394320977935),(1908,927847083938291759),(1909,12617969311018801094687),(1910,810742502202261534),(1911,138553499009120),(1912,1139547061408456877),(1913,9335169527061367193780),(1914,864790096045736000),(1915,72844938756707061037490322),(1916,824256600088977543),(1917,16913121395),(1918,7084337941660231131200),(1919,1085464278964977830),(1920,7084391984856363483200),(1921,102816283992218),(1922,7158165463545855164550),(1923,999910180568653971),(1924,71939609680763667063554182),(1925,1094505566838505638),(1926,1094505566905884838),(1927,102816753819818),(1928,1071958427885191337),(1929,1860043827621675046),(1930,76473487157030168680571050),(1931,1071952930192801934),(1932,139104396050608),(1933,1139541562776576173),(1934,139103388950701),(1935,8781492448434943377550),(1936,537330963897042314827213799568),(1937,1818799),(1938,596759038582136557562832109744),(1939,616567589998983723730190352534),(1940,968374537145409671),(1941,601708380518645410685210747014),(1942,67103315912809767085621382),(1943,15906619563),(1944,7932924197847889485967),(1945,127558852591782),(1946,968383331963191431),(1947,73146948904731627220058258),(1948,36890255539784608810526375036708798598),(1949,102815948316811),(1950,8412544060560386654376),(1951,1139547611231781052),(1952,1071980969685639343),(1953,626466575550026989830371754123),(1954,1071959528067948713),(1955,68915671624575129729958038),(1956,113262248288390),(1957,36574175493945280184918033),(1958,549710667370013839713662861458),(1959,8781690634856295686279),(1960,1139543762806513837),(1961,1121528813870096557),(1962,67404772608979124358602918),(1963,9335115476166841483452),(1964,1135009372759752872),(1965,9335137993064527020204),(1966,132506319184045),(1967,9187577558973266985127),(1968,8191286701271417012363),(1969,122060555919499),(1970,1103507265045233832),(1971,837756402579759239),(1972,13577348635934797389872),(1973,9335151504963860447420),(1974,1139516821147680944),(1975,74960522106096258035064984),(1976,1121528814205984944),(1977,132506990485680),(1978,76473745654669621260427458),(1979,76473561128663944785240245),(1980,1121522216330772632),(1981,7490215850328657715346),(1982,58639839069350577686372486),(1983,139104597450940),(1984,9335174003719671251113),(1985,122056126210131),(1986,596756016009306079611686912194),(1987,71939572769261121201987723),(1988,134702725243055),(1989,626472622208528147352152129710),(1990,1008925627905581208),(1991,1135030263682064480),(1992,869298094457921712),(1993,4827778044664619290737872855204008),(1994,616567892451844588970341572791),(1995,1094480824873967789),(1996,828762948898119827),(1997,1139547609419653304),(1998,7121276478999942758446),(1999,599232499111769452597506064552),(2000,132507124932784),(2001,101167351849095),(2002,75264635363083714307678358),(2003,133605160050823),(2004,74962256325246109491724454),(2005,824246153117777944),(2006,1949855),(2007,72543851211627149206864016),(2008,8781713152855103619244),(2009,133056342835259),(2010,1121523863249158325),(2011,122058341179485),(2012,9298240007917234651306),(2014,39549157744366023161490262293113553030),(2015,1116991675178483832),(2016,8486502190685306863755),(2017,71939498914719833280069771),(2018,7121285486199667286183),(2019,76471679376112044857458838),(2020,1085464278965002406),(2021,123709823729818),(2022,846779545692528779),(2023,589328374592853540312551121064),(2024,9187564022332975931565),(2025,16913416414),(2026,8892402627797902033067),(2027,15973753047),(2028,76171477315281164759933111),(2029,1121528812863299737),(2030,9335169527061702738093),(2031,1067478468093370536),(2032,1035937327380496551),(2033,73450729886136926427553966),(2034,1135043461781430389),(2035,124806650757288),(2036,8412557571359201657000),(2037,1026919682631073959),(2038,8412526040113757872262),(2039,869297544769167533),(2040,1135041812513841332),(2041,72846562277375322143342768),(2042,1121530462130864233),(2043,869298094524981417),(2044,41875732793879927379801613684080050376),(2045,13872496542763753201720),(2046,873801694353686703),(2047,115462614106266),(2048,8228076619823022727303),(2049,999920077112828061),(2050,5030631862444568712879145958719535),(2051,9187568552321285021865),(2052,1085463728873414798),(2053,9187550532425552830630),(2055,68915893003520062491336849),(2056,842270998262898835),(2057,842274297670353043),(2058,1094477526137757831),(2059,68915671629080378624761991),(2060,1094498966681591986),(2061,1004381884895191055),(2063,1139547609755197624),(2064,8375664084311025746090),(2065,136903225057464),(2066,616562149648323484972597002374),(2067,75263934283211826116313222),(2068,8781474434036232470663),(2069,124258371362986),(2070,1017916331868340363),(2071,9298240007917234692266),(2072,8855148803289835233310),(2073,968375087236792467),(2074,1040432681274720431),(2075,69823878640316744065187990),(2076,13208413754460270772262),(2077,9335128986417309950120),(2078,968375087236694151),(2079,1294366),(2081,9298280542513306992820),(2082,8781686130709462900941),(2083,1121521114201645228),(2084,1139513522210095258),(2085,133605092581515),(2086,7158160953350030549130),(2087,19647258430254539801411598),(2088,810742502202212376),(2089,8523413698176957669511),(2090,824254950418882710),(2091,1139547611231264925),(2092,623997043402050974995499638963),(2094,113261778665640),(2095,69823805015486530030190735),(2096,1035941176207073319),(2097,599230082293161386320573096075),(2098,1121529912375025817),(2100,828762948898177171),(2101,76473413397076021429518480),(2102,1139547611231748280),(2103,113643491624268673533354039),(2104,1089973374204067974),(2105,1139516821147631786),(2106,9335061429120203423888),(2107,1008905284121591904),(2108,1139544861982597307),(2109,7896044219949998620695),(2110,9150404801458388541468),(2111,1117005969499889721),(2112,9150620988537844391975),(2113,133606300901577),(2114,133605092892873),(2115,11437373169657520111647),(2116,3367548648892260790728930442054176270729756678),(2117,7158178965549248299142),(2118,1441214007528095791),(2119,68915671629080378624622727),(2120,1121502422369714342),(2121,15034212448),(2122,133055940132923),(2123,138554707279968),(2124,2398328957001978265617),(2125,138555110088899),(2126,1121509569329463449),(2127,1099011913835569335),(2128,138552827920470),(2129,13960339527),(2131,139104060145821),(2132,91284893901607603404111910),(2133,138554707198038),(2134,123315045737123898500644930),(2135,1040432681274515591),(2136,6863017558368784269427),(2137,614090803816416128956676489358),(2139,1071953480082636939),(2141,71939609680763667063554191),(2142,1121530463808970936),(2143,1121530462734844057),(2144,71939498914724234010935323),(2145,6862958997828122402962),(2146,132507124736170),(2148,1121529912375124149),(2149,1085473625216540847),(2151,139104395993269),(2152,626470506440711321816575484080),(2153,9335146998614648610997),(2155,1860019085119840278),(2156,564568668182832007651624870082),(2157,133055269781590),(2158,139102986346675),(2159,123709823795354),(2160,1433759),(2161,16175055023),(2162,1139547611231649980),(2163,9003105606937009897652),(2165,6288294709540321106910483858055195),(2166,1753174),(2167,626472924550663518751311913154),(2168,1139547611231740086),(2169,87421510402190),(2170,1085497268072161446),(2172,122406174417886809864421391),(2173,1139534965505482925),(2174,139104395854000),(2175,7896026205551489368087),(2176,1292559484488859662),(2177,73451025232216983602512006),(2178,71939499000295376247341195),(2179,1071986467243679917),(2180,130855441146029),(2181,626472924403067048164639441090),(2182,64684283546847403920375894),(2183,626472924513734003457416249532),(2184,626472924366146514227314466984),(2185,1139544311555612853),(2186,1139544311891157173),(2187,93698687838172068329078806),(2188,103916131229862),(2189,73146875104243433854066857),(2191,5132066197919072488653884682371286),(2192,1121529913448792245),(2193,1441218405574606903),(2194,120959836307539),(2196,1139540463063752892),(2197,1020159311048953521966351392824),(2198,14966767670),(2199,1117005963795832919),(2200,10552465438552359362574),(2202,1004414329884655786),(2203,105565599457344),(2204,14966849600),(2206,105565599539264),(2207,1071953479478657070),(2208,12987624833855320195159),(2209,1026919682966642856),(2210,102815478431790),(2214,1288061931101593614),(2216,1139535513248047272),(2217,9335137993614752719025),(2218,9335169500120178032760),(2220,1072128615400135867292757213198),(2221,133605830926517),(2222,1080963428250927248),(2226,1080977169930657839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577069 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x263c49080c716d1 0x430460e40c78892 0x263c3cf86a7091e 0x2c3c29b80810ffa) (w 0x2ccc4448113018e 0x1bdc664815303c6 0xcb44cf8979135a 0x31e19689b3096e)) (q (w 0x1c442ff8dc7151d 0x54e2df8c11170e 0xa7c1f68c9520d6 0x1be606381e9070a) (w 0x1c46436873d10b1 0x25444a78cf90a69 0x21b639e864312aa 0x331c27e8a2d1331))) (q (q (w 0x28043fc886d13aa 0x21b608981b30f32 0x21b2449c73d10f9 0x16fc3888d5d010e) (w 0x1be47c58cc921b6 0xa7c06381e903ce 0x133a063c6f7070a 0xc947bd44cf865a)) (q (w 0x1be637785a50b46 0x302c66380870fe9 0x19ac37c47f58aba 0x21b627e85bf0b46) (w 0x221443687f51335 0x33243408db9131a 0x133c0f081e903ce 0xa7c37b80c70eca)))) (q (q (q (w 0x17fa063c3850c16 0x2f5c7ca84f500a6 0x5040068d2f1d7a 0x1954848836b0642) (w 0x57c6108d5b04a2 0x7a41ca8b2b053e 0x133c0eb80c703ce 0x2b4a0afccc912a6)) (q (w 0xfb42df8c11223e 0x31c267815f0eca 0x34bc5528cce870b 0x17ec1258d410ea6) (w 0x2e347cf8f5f0afe 0xe5459583851ba2 0x7a4063872720d6 0x332414f815f099e))) (q (q (w 0x133c0eb849682bf 0x10bc373438582be 0x1a3432f8bd7092f 0x2b5c37e85fb0eb2) (w 0x2cac0af83850eca 0x31e26780c7072a 0x42420afc643128d 0x2c00880150402)) (q (w 0xf9c35a821d0472 0xa4c1ca8b2b0e2e 0x84c12b8696870b 0x182e14c8fb889eb) (w 0x4400a82011e11 0x2212321c21d0016 0x265c4cd89951d8e 0x3da44138a108d6b))))) (q (q (q (q (w 0x89c3548af08def 0x209e19082048feb 0x21b611a86ad1f51 0x234e4a385591291) (w 0x1aa413a8d331d61 0x24167918c4a91b3 0x15744474983818e 0x2c5c360499f9346)) (q (w 0x3f024d1c2350d5a 0x1aa433a49b38146 0x275e3548c4a93ab 0x26ae4db85591355) (w 0x251e4a3907b0a69 0x28d64e382d310d1 0x405469e90331b51 0xc8c84d8f97186e))) (q (q (w 0x31a24c1c9831fa6 0x312a520c42b0872 0x92c7cf440d881a 0x13444254a8f9ba2) (w 0x45745474b5f8aca 0x260c48a8b9c951f 0x260c48a899c9307 0x51c5e78c729307)) (q (w 0x84c88d4b8d8a16 0xff416d8420973b 0x30860638c4a87fb 0x7b46958e6d11f5) (w 0x41ac779867d02a6 0x4bc09e81351436 0xb0c20f8d311f8e 0x308438783ed15aa)))) (q (q (q (w 0xe4454f41539306 0x1c3c0a98f6d1f22 0x1d920a9c98307da 0x32544c181531b72) (w 0x42544a441539e46 0x107c54781e91437 0x2c7a547cc4b065a 0x2a3c2108f910722)) (q (w 0x2a3e4c181530e1e 0xb4c2ff882f1d85 0x306429f915919aa 0x169c2d181631f5e) (w 0x3b9c38885bf065e 0x4d410f8a1b03d2 0x16bc7cf813b027a 0x1c3c196841b1262))) (q (q (w 0x54c62580c7122a 0x16be4c18a8f07f6 0x31da37cc5bf0df1 0x142c37c470f97e2) (w 0x24c6196898e8df3 0x78460886e10df1 0x1084387877d1262 0x312c06389151306)) (q (w 0x263a387c5af02a6 0x40ec37c477d83ae 0x1df44c781e10b7e 0xcb448a870f0722) (w 0x1d940a98c4b018e 0x3262387c9830b5e 0x31c09d81d7039e 0x421402580d28efb)))))) (q (q (q (q (q (w 0x2c745c0806300ba 0x4d40f688fb065e 0x142c039812f027a 0x12e4d6897920ee) (w 0x142c2df8ca70df1 0x24543be804b0eca 0xfec1ff841d0836 0x31c196870f0802)) (q (w 0x16bc3b281531896 0xfec7c8404b9306 0x12e791804a818f 0x23dc7df855920ed) (w 0x100661188ca82a7 0x213a20dc73d129d 0x16be46d88cf073a 0x26c237cc73d12a1))) (q (q (w 0x1c3e4e889a50ab2 0x234a3bec73d12a9 0x286c5278559134e 0x234e469895491ef) (w 0x12a498ca010b15 0x40ca025ccc9192a 0x3bc10149838642 0x5c0778f7c934b)) (q (w 0xac41e649a78282 0x99c4774a8f86ca 0x10d42178a40953f 0x2a3e7f48a8e9483) (w 0x2fc628584950c6d 0x373a610c08f216d 0x80c7dc4c23844e 0x1bac293858c986f)))) (q (q (q (w 0x143c6ec8325026a 0x31a609a8aea8b1b 0x23ac4068a0310f1 0xe0c43c4c778fda) (w 0x1c40f74ca791d6 0x93c591407181a6 0x34ae77482a899f3 0x28045258b090e45)) (q (w 0x17c4407880713f2 0x181c6d688989613 0xc8c5f58bf29133 0x5040c08c4c97e7) (w 0x312c5f98cc318ee 0x2ccc02587650d52 0x4012661c8990bce 0x34c66258e290e76))) (q (q (w 0x4346758c870b55 0x71c0e18915092a 0x321e8768d31011a 0x2aec48a8edf128d) (w 0x13f42d685ed1006 0x2ccc24a85ab0b4e 0x2ccc6618c870bce 0x5e40f749478bce)) (q (w 0x12c4a385e70306 0x201c50086b4928f 0x16ac2d6848f0bda 0x144437586f10b4a) (w 0x84c59146b5864a 0x24e649c89bf06d2 0x33ac4658df9101d 0x3bc0bf81751272))))) (q (q (q (q (w 0xc9428886eb0d6a 0x43b4625894718ee 0x2ccc44c8cc30096 0x96235acf230bce) (w 0x125413c8d711d5e 0x2fb212cc6070312 0x31da44cc321026a 0x2dc249ccc4b04b2)) (q (w 0x226449c85650e9a 0x1d3679186b50096 0x21e249ccdd718ed 0x312c49c85651bae) (w 0x1d343b286a90b1a 0x1d3635a804b0bce 0x21d44638b131c65 0x18dc0bc85ad118a))) (q (q (w 0x43409d8b1d0b46 0x245463b8c99092a 0x179c690850b0b1a 0x312c35a89530096) (w 0x2dc22c6cf230e9a 0x1d342c687d10e76 0x2cb45f48d748b1b 0x96440046378242)) (q (w 0x966791858d0c6e 0x1ad63a287431805 0x426c1038fd91e09 0x1d9435486371bae) (w 0x254c12cc58d04b2 0x1d243a38c028e87 0x1cec35a894f0dee 0x1d1e0488fc08d6b)))) (q (q (q (w 0x1ad44ab8ebd1dbd 0x12c625874f05a2 0x96476e8f2304b2 0x156467790ec84b3) (w 0x16343a182590aa6 0x16365f58d7484b3 0x1ad61e883f51e85 0x3b123a1c2731149)) (q (w 0x1f46626874d892a 0x3c04098813b11d6 0x2b1426e84849003 0x12447ff85a70a8a) (w 0x25944ae84dd8122 0x18fc325885b12b6 0x23ac0a081891896 0x25722a2c87f0aca))) (q (q (w 0x151407780f31756 0x35c22a2c9671002 0x33d424a88019a8e 0x15144758bf304f2) (w 0x392a452c8eb0312 0xf3c24786a716fe 0x2294190895d030e 0x15162a28bf30c0e)) (q (w 0x49c0e1863715d9 0x6243e848a59e02 0x1f46097812111d6 0x216c49cc74712b9) (w 0x251e4b3863f0c96 0x169c50481a502c1 0x25740d2c491152a 0xf4435a8397008e))))))) (q (q (q (q (q (q (w 0x2594475894704f2 0x192c42d87d112b6 0x312c31b89670c7e 0x6240c388ea8fa3) (w 0x6442dc47d18fa2 0x6c405f85ef093a 0x20b43cf878514fe 0x21c2688b73105e)) (q (w 0x256462589df10b6 0xe5c30640bf92c6 0x1ad41368f428323 0x11c0ec8cfc893b) (w 0x2fc280849d072e 0x4bc2a588eb0312 0x157c2b1895f0c6e 0x231c3e885530ab2))) (q (q (w 0x259c4b28741114a 0x11e12c804b0a8a 0x242c32583831095 0xe0c58440bf8c7e) (w 0x151605f888f1446 0x21a446a83832131 0x137205fc0bf111e 0x1e540d944dd8026)) (q (w 0x223426e88848abf 0x26522b1c90b0706 0x2fc2b189b909ba 0xb447db8c02817f) (w 0x158c1eb8e148ac7 0x7ba2b1c0471896 0x7ba2dcc5e70262 0x2d4c04085b90386)))) (q (q (q (w 0xf3c13083d707ee 0x158c63b832107aa 0xb4412c85e70096 0x31da2dccc4b008e) (w 0x12c2dc8189030e 0x21c2af45b99896 0xb445af884b0e32 0x223426e455f8aca)) (q (w 0x157e43a855f0542 0x15942f38b330276 0x111a306c189021a 0xa8435ac44f152a) (w 0x159444688830a02 0x179c599854f0a96 0x21e430681890aa6 0x16e42b28b331132))) (q (q (w 0x11c62582590bce 0x18361308eba8b73 0x1d323c2c3d5079e 0x4bc626874d801e) (w 0xf3c19082028fa3 0x18dc782482d87a2 0x2652452c90b06de 0x16b42d388a5091e)) (q (w 0x2e9c41683d71806 0x312c02382d10ac6 0x22960c485638b72 0xf8c2f685190fc9) (w 0x28043ea88031422 0x1e643ca84c70996 0x2e0a1f1c1af1452 0x19ec33e808104c2))))) (q (q (q (q (w 0x123c35386730ed2 0xf8c0868aef11ea 0x108c3f488110c7e 0x81c3f687d303ee) (w 0x22940c3818502f6 0x312c023856302c6 0x3b14248898c83ef 0x108e007812f189a)) (q (w 0x19c03288010b4d 0x6440f845198386 0x185424a8d708323 0x14040758191093a) (w 0xf5471e874d0a96 0x108c5f9851904f2 0x16e412c85e70096 0x6460fb85590aa6))) (q (q (w 0x3b4a211c12f2219 0xe5c3ea83631416 0xfd413088ef082a 0xf5482489a107ae) (w 0x5c1908899105a 0x9640c88423191e 0x16e4625804705a2 0x323a023c1f70ab2)) (q (w 0x11c0c48423030e 0x11e2dc81f70ab2 0xf441eb8fb71c65 0x12c4b4889104f2) (w 0x30245044191808e 0x694742850119fa 0x4c13c83d11c7a 0x1d341b58cf9001e)))) (q (q (q (w 0x26ec24e839717e6 0x11c12c81910fa2 0x16b444e85a48323 0x1ec420a41a59c66) (w 0x69431b889083ef 0x203400b882d07ae 0x11c02589690322 0x6960c3880c8323)) (q (w 0x11e02381910312 0x216c0468fc112b9 0x312c4b3863f0c96 0x33cc686408d8276) (w 0xe0c43e88730323 0x22ca1b1c2d11216 0x71c1b1894f0322 0x2ccc04682d10a8a))) (q (q (w 0x312c2f3804b0276 0x13744ae408d808e 0x18fc2b2864b10b6 0x6464b2896710fe) (w 0x2fc08685650abd 0x12c04681410322 0x4340078c4b04b2 0x16bc3a388ca811b)) (q (w 0x343442640bf8bce 0x12442d385ad0b96 0x34220c8c85910c2 0x16ac2d384fd0b5a) (w 0x43b42ac8495038f 0x236086808d025e 0x12fa1b1c9f91495 0x137604884930d4e)))))) (q (q (q (q (q (w 0x1cf44b584e11271 0x14664b2864b10b6 0x13842a2c73d12d5 0x18fc28c855921da) (w 0x14664b28967127e 0x16b42e58d0d1151 0x13744a284950b4e 0x192c40584c50322)) (q (w 0x35120c8c63f05a2 0x157e2a5854f0a16 0x6442a9855921da 0x2c5460141919896) (w 0x26522b1c5ad0b96 0xb442b185a70922 0x152c2858fb28b73 0x16e42a9855921da))) (q (q (w 0x23428c8191129e 0x11c62582590096 0x1cf470e896a811b 0x12c475893f12ba) (w 0x1c420c8c08d008e 0x357200cc01914fa 0x146665388851c3a 0x108c47a848f038d)) (q (w 0xda22dcc10d0242 0x36ea31bc2050402 0x181c388c48f0d4e 0x12023e8ca3b0f63) (w 0x124591825102b6 0x3b3c1b4846701f6 0x302427083250a22 0x264c430873d1332)))) (q (q (q (w 0x16e431b87d1128a 0xe0c2628ba70a32 0x242c325880b06de 0x126625863f05a2) (w 0x83c21184e1163d 0x21e4301820b041a 0x15948768a4118d2 0x12c02485530ab2)) (q (w 0x376487640498bce 0x16942b185530ab2 0x1fb439e89c90a22 0x11c12c8049129e) (w 0x312c0c882d1011a 0x131426e895c8093 0x1f340878386811b 0x8243d081b121f2))) (q (q (w 0xce416682c90f3e 0x2c244058a29101e 0x216c04685f1190a 0x23a44b189590c96) (w 0x21fa046c9670c7e 0x15642b290ed19de 0x60c463808d0aa6 0x312c1a8873d12d6)) (q (w 0x43b2046c93f02c6 0x6462a985590a96 0x1314224892112b9 0x18043788c851442) (w 0x1cf44b586ef0dd6 0x3d407780f70322 0x18fc49f808d11d6 0xf8c439408d92ce))))) (q (q (q (q (w 0x222c43b888110ea 0x168a19cc90b0706 0x6bc27e87951156 0x4bc87680bf1836) (w 0x2fe168810d0672 0x34a19cce3110c1 0xce41b58c4f19f2 0x202c1b784c5017e)) (q (w 0x58c31f890b0c96 0x60c02e806b05a2 0x11c046806302f2 0x176024804b1896) (w 0x27242858fc11329 0x253c2b1873d0b46 0x18c03582d100ba 0x9646258047011a))) (q (q (w 0x2e0202ec0490096 0x35745f8850b1bf6 0x434097888d10ea 0x1594876855f0026) (w 0x60c02e85530ab2 0x964023804900d6 0x306c27e8a2c80bb 0x62c3f484230b96)) (q (w 0x3bc7d5887911ea 0x21e205fc163021a 0x660bf8019039a 0x180437890a31441) (w 0xce63d886ef0dd6 0x10542d889310fad 0x22a439e83db1a1a 0x3dc19c894512e2)))) (q (q (q (w 0xce631f818b01ea 0x5d42e58aa50c6d 0x132c05f80190672 0xdbc1c184c5098e) (w 0x18fc485864b1016 0x265200cc2d10e82 0x1fb42b180f7145a 0x6662582d10032)) (q (w 0x2fe077842310f1 0x64407b850b20e1 0x15642b290ed017e 0x124046805d0032) (w 0x660258259008e 0x34345d98747132d 0x1c3c2d685cb116a 0x273c24a8b1d0b4e))) (q (q (w 0x312c12c85e70e7a 0x11c4a8804b12d2 0x30645c040498032 0x26ec7188fc1210a) (w 0x254439e89cf0026 0x1240358063132e 0x126023801904b2 0x1bbc2d5866b0ec9)) (q (w 0x1cf44e783250a22 0xd9a02ec80d12a2 0x1bc41ed8aa906de 0x273c0ba86eb116a) (w 0x3bc07b81910e7a 0x124406805d01ea 0x11c4a8804b12d2 0x9dc61f40198032)))))))) (q (q (q (q (q (q (q (w 0x62024c6a9008f 0x1abc26140199e46 0x1ae09a8d7480bb 0x23613a832107a9) (w 0x169205fcebd1d09 0xfdc41641918b96 0xce62e588b884b3 0x266a1b4c6a91841)) (q (w 0x643124387891e 0xf8e0368dcc8033 0x1632211c08f2011 0x10b410244cb8642) (w 0x23413a83d50cf6 0x137632d8446811b 0x3f7228cc2e51845 0x157e7ad8b77051a))) (q (q (w 0xb942b1c2270571 0x1a2c6b5458d8d46 0x2ddc1468f5a8b73 0x1b40078ec48c07) (w 0x1b65d38d9d105a 0x62312ce191059 0x135425c4637992a 0x3d407b86ee8c97)) (q (w 0x36740328a5881ef 0x4d4270406d80da 0x365c203875c8cb7 0x1d1e37e85bf0e1f) (w 0x1e862478d9f1241 0x39fa3d8c1d11109 0x181a3e6c48f0d4e 0x1a9c5b48dbb08ba)))) (q (q (q (w 0x2a7a3e8c007091e 0x1f4e15f82c104a6 0x32b23f2c17b034d 0x3d823f6c43b0d1a) (w 0x19546c048018306 0x3c0c48ec49023 0x10ac21684b890ef 0x10bc215854890f3)) (q (w 0xdb409383b09103 0x82c10082051e0a 0x1854364488b841e 0x6242d3488d8c26) (w 0x11d4231448b8916 0x124461d85a688c7 0x292c1688a70914b 0x24c62868b909157))) (q (q (w 0x120e2168483179d 0x1f7249cc49110ed 0xdbc7fa494785b2 0x26fe20590fe9343) (w 0x23ba4e4c1e91dcd 0x3fe418049cf85de 0x2f3c285814693bf 0x159e2b38ab51a72)) (q (w 0x30da510c55d1109 0x3a62511c207041a 0x203251dc9db1102 0x15220bec17d0302) (w 0x26042234a4188e2 0x5c7404a719376 0x36ea53ec431085e 0x60c5f24a959792))))) (q (q (q (q (w 0x2c261438924953f 0x2c56019802f0a9d 0x39c20f5c12f03d5 0x19446c04b5f86fa) (w 0xc06061830096e3 0x6ba529c45714a5 0x1a1c7b94ab39566 0x137634e84dc96e7)) (q (w 0x30d25bfc13d1a31 0x23c25c1c3db1856 0x29344b448f1a1ae 0x2eae1108416949b) (w 0x215a44dc89b1339 0x210a5e4c8690446 0xf441e7831d04ce 0x1ab4115900a97cb))) (q (q (w 0x22145378cb897d7 0x263c4ae89971256 0x2fc679d801094df 0x3ac260cc2570571) (w 0x308620982c307ae 0x308e25684a115e9 0x31ca38ec3790e39 0x24da290c5210a4a)) (q (w 0x2aba4e3c9c70446 0x14ac1804c2b8222 0x30866108416986b 0x273a359c6b3131d) (w 0x1a1c7ab49cf85ea 0x94c6d74c3795aa 0x2a2e7f38a8a987f 0x1a66d080691491)))) (q (q (q (w 0x6bc63bc9e72119 0x321e4ae88cb132e 0x266a64cc3d714f5 0x4d41014ba99752) (w 0xd9a653c36d1e52 0x32b67a38fe91e1e 0x32b41138f1106d5 0x35dc0084cad8ec6)) (q (w 0x95c6e74cb5996a 0x1d8c65a82271b02 0x81401782c0996b 0x40a2661c32106c2) (w 0x19447044ceb805e 0x125e218849699df 0x24b649689bf1185 0x2d1a4dfc3190471))) (q (q (w 0x44243664b478446 0x2adc29c4cf38d16 0xcc0158480956f 0x24ac2fc88ca99f3) (w 0x2a845d34cfd931a 0x342601882409543 0x27d205dc0bb0bfd 0x405c0a0801507ce)) (q (w 0x2cac7f483672122 0x34361ca8fd1200e 0x1cc268cc3470755 0xae2641c38f1906) (w 0x19c57a4d3184d6 0xa2c14a8b0d1986 0x3a3436083651ba2 0xe126a2c2350d5a)))))) (q (q (q (q (q (w 0x1dc0f7438587da 0x39ec15b407781a6 0x12726aec2730312 0xa6c0d34d6b8312) (w 0x35de88081b28537 0x3c0a04d79810e 0x38c3f04d9f800e 0x3543f040e38a2a)) (q (w 0x91413f451b8a36 0xaac06d8059004e 0x1dfc0d981b1055a 0x30c2013c3370f3e) (w 0x1a5472f40598d3e 0x916384884881b7 0x9fe659829500b1 0x105219bc68b1ee1))) (q (q (w 0x9e4fc8417004e 0x43c0a680d5035d 0x1f860c08e2e81ab 0x2e5e3548275172d) (w 0x41a618c4890ad1 0x69c294834102b6 0x3c1e883cf00be 0x1c343ac405f82ee)) (q (w 0x1bec3df831282ef 0x1bee1f2908c8627 0x104a386c5650bd9 0x11cc49047bf93de) (w 0xb4c4f249ef88ee 0x11e303804693cb 0x359469ac5931a69 0x442414991289b53)))) (q (q (q (w 0x21fa6d6c7630d1e 0x177c3a64daf83a2 0x36e655d85348e9b 0x36ee08180a30409) (w 0x5026e6c3212021 0x2b144b74dd199d6 0x378e356863a9bb3 0x18ea165c6f10595)) (q (w 0x1044b04df9846a 0x38562cc84849c13 0xe341b345fd8bfa 0x38760b48c429c33) (w 0x138c6ac864909b9 0x362a271c43b0882 0xd143ae46538ca6 0x38a638587311ab3))) (q (q (w 0x21ba394c72911b5 0x3ef2717c89503ca 0x23ba72fc0110016 0x398e60a8731068a) (w 0x1cba736cf0f1ad9 0x1a7c5d84e7b88fa 0x8845844e7f8c8a 0x3a3607788ea9613)) (q (w 0x3a6638583451821 0x13a274ec69d1461 0x324a74fccb30c2e 0x1a1c8854eaf9762) (w 0x35f634a8d7c9d77 0x3a7e42482451d3d 0x1f6c64eca7f1939 0x263c16f89171672))))) (q (q (q (q (w 0x3a7c7b884c510c2 0x1a5413f83071ea6 0x2ec4122895d20ba 0x1c2c6c386450d3e) (w 0xc1e41c836f1092 0x2c3498d531545 0x32cc7f380150022 0x1c2c18384d504fe)) (q (w 0x1a7c5d88d870c2e 0x5642482450c8a 0x22347f388ef16ed 0x91635087ff0ca2) (w 0x3cfc13fc60716ed 0x1b34122828b01b6 0x1cc2122c6a10d0e 0x193c122870b1eee))) (q (q (w 0x54350888d0ffe 0x9142ee8878848b 0x185c87742458d42 0xf5c1618a84860f) (w 0x26b456a8fa10b5a 0x1cda349c965156a 0x2b1227cc65109f2 0x1cf44c24879843a)) (q (w 0x136c56289859286 0x1a8426284df0d26 0x21e41a283f115ae 0x131426f869309b6) (w 0x1a843ab875509f2 0x1d5c24b8afc89f3 0x1a8426286930eaa 0xa3413f84df09b6)))) (q (q (q (w 0x28c47ab427f89f2 0x136c13f84f98d0e 0x1a8426284df0d26 0x28c41838b7a84ff) (w 0x914350827f0d0e 0x3dd43ac4245802a 0x264c4b9827f8e5a 0x2dc4466905d0d2a)) (q (w 0x25141378b76860f 0x1bf430389990e7a 0x2dc4466905d060e 0x264c4b98eba860f) (w 0x54122830689bf 0x1edc1eb8c9c860f 0x245c83082a903ee 0x13144a2898f04ea))) (q (q (w 0x3b6439e8d8b0586 0x98421e864f16e6 0x2e3c5bb84df1332 0x1a1c4ae899312e6) (w 0x1bf413f44df8d3a 0x25cc34384df0c0e 0x5412283071326 0x365c2ca8678802b)) (q (w 0x96c82e868f14d6 0x1bf43738b8f071e 0x28aa122cad7160a 0x9d448b906105a2) (w 0x9fe39e894504c2 0xd4c46581851d2d 0x1f545578aa70222 0x418416883d70822))))))) (q (q (q (q (q (q (w 0x9fc4ea89171ada 0x14141b7909d110a 0x24ac4cc873d128a 0x417432a8d810e6a) (w 0x141400a899712ba 0x33044c98973199e 0x9144cc873d128a 0xfd4706867884ff)) (q (w 0x251413f826f1aca 0x9fe12289990e7a 0x2ff43988f0f20b9 0x264c4b98751158a) (w 0x204422343078d1e 0x359c3848e6b20ba 0xf3472e83070eba 0x1a3c660899312e6))) (q (q (w 0x9144cc873d128a 0xfc460a905c860f 0x1cf44a283070ea6 0x9fc34782451332) (w 0x137e3a98e62860f 0x183c0018c2b1109 0x24ac83087650baa 0x3f7c22386551b02)) (q (w 0x25cc3ae8d670e12 0x266439e89451326 0x268435d4693922e 0x20463ea8825082e) (w 0x41844668c151fbd 0x1d444088a0b0552 0x245c16884df0d26 0xc1c130866304ea)))) (q (q (q (w 0x330413f867d0d1e 0x9144cc873d128a 0x544cb899312ba 0x20948308f1284ff) (w 0x19f434786bb208e 0x2cea183c601132a 0x187c2f690610736 0x205453f9083131e)) (q (w 0x415c3ea87db0e8e 0x16b47f3841107ea 0x3cfc46f8e6707ae 0x26544ae82d1060e) (w 0x18f41b786070c02 0x1644791430784b6 0x237c7338fe7166a 0x1aa412d84df9e7e))) (q (q (w 0x1a4c33e88288d27 0x1a4e31e836f12ba 0x26344c7855b038d 0x3a642cb858f110e) (w 0x439437588cb2106 0xcf449580a5110a 0x3f9c823909d068a 0x1bf434786650cce)) (q (w 0x137c354825b0c0e 0x245c35486930586 0x1bf412d8301060e 0x9fc3038ad7160a) (w 0x912052c015132e 0x396c5a442458c0a 0x9fe3568cc51d62 0x1c2c183cf0f0e61))))) (q (q (q (q (w 0x41743268d8489bf 0x3c8c6d4827f09be 0x266439e894504ea 0x9fe4c98973048a) (w 0x1c2c1f8910f0e59 0x35c42c88cc889bf 0x2514347826f1aca 0x29412289990e7a)) (q (w 0x29bc2ad898e8d27 0x1d1e44285ad0b7e 0x20463af86671ad9 0x2aec5c486dd0a71) (w 0x20441eb84110faa 0xb444c681150e8e 0x1cf44a2895d132e 0x14e6442892b1332))) (q (q (w 0x176c22a8d73088d 0x93431c84490a72 0x305439a870906de 0x19346c18c8b1bd6) (w 0x251426f869320ba 0x1a9412289990e7a 0x54052827f122e 0x3d52052c99312e6)) (q (w 0x18c2122c399044e 0x257213fcc9308e2 0x44c29a4455a0fe 0x77444244df8aba) (w 0x417c77086328a73 0x592318c7631f52 0x2cfc15f416584d6 0x27fc60e46938ec6)))) (q (q (q (w 0x1d1e4fc879f0826 0xcfe1a5833f0dd5 0xd2e3b1826b18e1 0x1082408c3911fed) (w 0x20a67f78811151e 0x3ffa43cc21b07ce 0x363439a4887891e 0x18a415c491786d6)) (q (w 0x27ec0d846c78d8e 0x192434f86ce9343 0x105c35b85f093f7 0x28043ea88030e46) (w 0x4224ffc7990f2a 0xd147da4a2b8a5a 0x2a1622e820294df 0x99c1f482db1d61))) (q (q (w 0x2a8e1cf9120951f 0x161a230c03308c1 0x346439a4aaf8006 0xa8c1ab4b398e5a) (w 0x2d2614a8b008547 0x1bba5b8c1e70005 0xc748ad83cf0b3a 0x43ec14a88d89713)) (q (w 0x342415c4c718532 0xb446154c93857a 0x33062ef8cc8993b 0x3082684c0f90655) (w 0x2bd2610c2750d52 0x36da57ac68d0912 0x1c2426c4d198bba 0x40a6a9c5ff0eba)))))) (q (q (q (q (q (w 0x2ac435e4103846e 0x41e2558c4d118f2 0x30cc3ad4d858cfa 0x9d45bb4d8787e2) (w 0x36367338ef29b17 0xafc31a847108c1 0x1a8c324822b13f6 0x11c66ab873688c3)) (q (w 0x1b24161863d1409 0x371c5bd49fb8d9a 0x365e0bd85a8940b 0x36a685e8e0b1071) (w 0x1baa6dbc6871ccd 0x41246e3cbaf0b2e 0x3a5e18e8e638e0a 0x1bba74cc0030ec9))) (q (q (w 0x1d9274fc3cf0b2e 0x12248014eb196e2 0x3b162ea8c949d87 0x1faa763c1b31185) (w 0x17c23f5c5550aae 0x1cf44914ed38ab6 0xa0c19d8b4a9db3 0x3540a68249003a)) (q (w 0xa0e0d9814f082e 0x12fc26084731235 0x11ce2b685668677 0x3974260c1891019) (w 0x159e11989810c4a 0x18942b382730349 0x247a2b3c2331302 0x89c2b383f107ea)))) (q (q (q (w 0x247c1a283668acf 0x246e11389bb1fd2 0x6c404086a91729 0xdbc61487d50f2a) (w 0xf140be88d706ce 0x159c4e9823302c6 0xfcc45a83e912d2 0x2fd4734417d9236)) (q (w 0x159c48d828d02fa 0x8cc4c0862482fb 0x292473448b582fa 0x159e133856702fa) (w 0x159c7f48ae30349 0x22d40be82271376 0x6961b5817d8466 0xae47888293123d))) (q (q (w 0x5f42b3c6a9068a 0x189245ac1a504e6 0x260435482c100c6 0x5f413988b5000e) (w 0x1f4c0548996916b 0x26ec0d2831502fa 0x1aa445a8321101a 0x247a0bec17d06da)) (q (w 0x104a0d2c38d072e 0x94c3fa42838506 0x23c18147d3923e 0x9cc406cdcf0582) (w 0x1ac09889a6916b 0xf2a035c17d005e 0x1ac107827300c6 0xd741af8981005e))))) (q (q (q (q (w 0x1f4c3d2834502fa 0x1ae0d2817d06be 0xf320d2c9e90825 0xd7403582670ace) (w 0x1ae1b2817d06be 0xf5403582330981 0x235a035c17d1b9a 0x2efc04f896914f6)) (q (w 0xae466180810586 0xc541b086a90582 0x26ec4c083d700d6 0x1ae0be8dcd021a) (w 0xd8416080631985 0xf341e886a906bf 0x9d40be898100d6 0x25541bc893e80d7))) (q (q (w 0x1f8413c8d1482fb 0x84434a8b248797 0xaa616882a88983 0x1d442e58c1103d9) (w 0xb9472d45678eae 0xfe124803e8fa7 0x9263b18fcf1f25 0x20ca43cc38b10f1)) (q (w 0x3fbc16d826707d2 0x377c00a48338ec6 0x124c13b902a802b 0x13545628a049237) (w 0xee45a944db89b6 0x241c0d849a794ca 0x82a4ddc08709a2 0x123c45280331c96)))) (q (q (q (w 0x44124f4c9211c62 0xedc63b4a05891e 0x2b8e16889a70362 0x5825a5c5cb2005) (w 0x95c3ff4045808a 0x3b40b04cc3a1fa 0xea453a851301e6 0x10f421d804d1aae)) (q (w 0x1a9c4f1404d8caa 0xfdc8534a75891e 0xddc0888b189a2b 0x1d746198d6c9633) (w 0x2dbe1bc8b6e9b9f 0x582770c5650509 0x98453240c18182 0x1e141e681631e27))) (q (q (w 0xf5c63b81b09e53 0xb443c28f2902c6 0x15ec2c08d388f0b 0x5c61fb81708af7) (w 0x394a2c0ccff17bd 0x1bc41424c7784f2 0x342c62d8f7e9ca7 0x1b6436e88ec98b7)) (q (w 0x342e50981ae91db 0x1414385868d08e1 0xddc1ab44718742 0x2b463538ad09e53) (w 0x1b5279dc82f0d7d 0x316236ac81d107a 0x35c255bc11d156e 0x12c6258807f0912))))))))) (q (q (q (q (q (q (q (q (w 0x2d5e2d38b570b55 0x5027a1c9e11fe5 0x1fd27a3c56f217e 0x35c27a9d04304ae) (w 0x110473e869b00ce 0x10845ed83c30872 0x360c12b86551eda 0xbc1918211200e)) (q (w 0x2f6e45e835d1656 0xa2c8078fcd0159 0x210c6d38fef07d2 0xbc18a8bdb1b07) (w 0x360a5edc35d1656 0xd74595802f062a 0x2b40318d069b07 0x2b67c0900f13e6))) (q (q (w 0x312c4f9c6d71f1d 0x2b47058f471ee7 0x360c1ae8b2b062a 0xc8c190802f17b6) (w 0xb847b68f52815b 0xc541918d83015a 0x181c81640ad86ba 0x1a6a5edc3610646)) (q (w 0x1ccc6b887130882 0x2f6c5f5864d0fe2 0xd7419182110b1a 0x1fc6051806704e6) (w 0x1ab46d48d451169 0x11f482c48b58026 0xc8c8218659087a 0x2fae1ae8bdb862a)))) (q (q (q (w 0x3bfc16f8b2b1085 0xc8c3f888b517d6 0x9cc1b0835d062a 0x210a04fc09f015a) (w 0xc542c68eff05be 0x1fc63548f408b1b 0x22d62a09025155d 0x2fae00185db0281)) (q (w 0x1fc41908d458baa 0xc84102842d040e 0x360c48a88f49b07 0x177c71b4d838642) (w 0x814216842f1c6f 0x161a6c1cd830642 0x15fc0f94eff8baa 0x1cd439785271dfe))) (q (q (w 0x33ac8a188b704ae 0xd8418a90010d26 0x4f40958fa3026e 0xd7459587631b06) (w 0xfdc2e587e48d27 0x32e17981ef0196 0x263c196801505fd 0x97c62585dd0196)) (q (w 0x11f421d8b2b001a 0x1d7c0cc81ee8197 0x1dc8a1829507a2 0x403c7b6407787ea) (w 0x7b203bc31500ee 0x22bc7b68a2f124e 0x7cc12fc3f50e4e 0x32c03bc00b00ee))))) (q (q (q (q (w 0xd84191847d2086 0x2cac0168fa3026e 0x41c1ae90230d26 0xc846c1812b087a) (w 0x195403b40cb862a 0x32c39887350e26 0x2cac0168fa3026e 0x10f41ae90230d26)) (q (w 0x175418a8d830256 0x5642588eac80ef 0xf5c1e183f704ae 0x1c247b5872f0082) (w 0x3aec421844709e2 0x1ce44ce8f1b187a 0x1774307898f1332 0x3e8c006810d062a))) (q (q (w 0x175403b8763005a 0xc8c303835d1656 0x1063498c4b1b06 0x572065cac51ac9) (w 0x32c458405380a6 0x18ec799864d1fce 0x1d8c59580770082 0xd841ae83150646)) (q (w 0x1066c18037001a 0x3fc4289851f0e61 0x4dc19681ee80ef 0xc8418a80771532) (w 0x4ac09e80530646 0x14e020835d1b06 0x169c5cc86610eb1 0x19bc2d540cb8b4a)))) (q (q (q (w 0x5743aa851307a2 0x39da065c0cb203e 0x1d72083c15d0ea2 0xf24083875f223e) (w 0x14c065c0cb078a 0xd7419083230eca 0x360c020813d0256 0x14c191909680a7)) (q (w 0x14c065876480a7 0x4ac020835d0642 0x45146c1813d0646 0x360c1ae8fa306c2) (w 0x32e3ba87ea80a7 0x2efc15b83c30841 0x1d7c33085a2820f 0x19545ee85a483e7))) (q (q (w 0x8e434b8077078a 0x1c5c29e8f6d0842 0xd740068b2b027a 0x1040298321062a) (w 0x2f6a11cc3231b06 0x4dc68684f51992 0xc8c6c1812b027a 0xbfe020823906ba)) (q (w 0x30442df8b9903e5 0x104190876505fe 0x360c09e832300a6 0x3b5a0f9c239070a) (w 0x36aa11cc5cf07ea 0x2f5c6de84472046 0xbfe6978b2b001a 0xc8c6c1813d1a5d)))))) (q (q (q (q (q (w 0x3ba4734438580a6 0x332448a82ff1896 0x4f40f983610f4a 0x14c02083231f46) (w 0x231a0f9cd8306ba 0x39a2258c8d705a2 0xc8c6c1813d05fe 0xd7402980411992)) (q (w 0x42ac51387ba89e3 0x1afc417879f1622 0x17fc26281f309e2 0x19541c28bd713be) (w 0x410c03b8bdb0c7a 0xc841918cc905fe 0x4f4095800d062a 0xd740298b2b0082))) (q (q (w 0x10464a8d83026e 0x14e1eb83d08083 0x3b4203bc2730b19 0x377c41c41f38d3e) (w 0x1a1c6b88607091a 0x4c191827916ee 0xbfe1ae8b2b0082 0xe162b48d570281)) (q (w 0x36a4303826d08bd 0x10459586511086 0xd7419182ff2086 0xf940ac42ff862a) (w 0x259c4e688b310d2 0x117e2ef8b5c82b3 0xc8c09d81810e99 0x14fc5fe44f18082)))) (q (q (q (w 0x326c24e8ac50eaa 0x176c033809f0b4e 0x62400380130c4a 0x35ec24544f58082) (w 0x95c39a872f070a 0x13d46ae82931086 0xc8c0c485db0c4a 0x4c00383150642)) (q (w 0xd7459584f10082 0x13c402080070282 0x1892245cc4b0642 0x10400980070312) (w 0x95c5ed44f59896 0x410c04f8b0d056e 0xd841ae83150646 0x27e020827305fe))) (q (q (w 0x9cc16087631795 0x14f61b08041078a 0x14f4033805b0965 0xe145cc8d7b0ea6) (w 0xb8c39a872f09ee 0x1c190832304ae 0x122c09782ff0026 0xd7459583c5093a)) (q (w 0x312c04f84f50082 0x418c15b405b89e2 0xf1424e805b048a 0xd84190832309ea) (w 0x4bc1ae8b2b0026 0x27c02082730916 0x1954732405b9896 0xf141fa849d196a))))) (q (q (q (q (w 0x27c59580410026 0x4bc85f8b991896 0x160c39a83230642 0x13d41ae848b00b6) (w 0x17e2e8805e80b7 0x102122c53f1935 0x382c7a342b795b2 0x13d677489968917)) (q (w 0x128445a824510ed 0x1cbc1c2852508fa 0x4c0038d7b0e62 0x2fac67a42459656) (w 0xa7c15b8245000e 0xc8402084f100b6 0x35c2250c35d0646 0x3fc486f448d891a))) (q (q (w 0xc54003848b0e62 0x16c14f82450942 0xc841ae804109e2 0x16e15b83c50646) (w 0x1cc2122c5791f35 0x1234223448b9e8e 0x1d4c81387350caa 0x16c24e82450916)) (q (w 0xadc1e183c50942 0xd7419083231656 0x13c40208013000e 0xade470898e80b7) (w 0x1d947f884b50281 0x122c81381e70176 0x1447c7448d8bb2 0x16c003848d1896)))) (q (q (q (w 0x2cac27880ad020e 0xc841b080410026 0x14618a835d0646 0x240a246c4931779) (w 0x2f6c246814116e2 0x410c028842104ae 0x16c17f80070646 0x2cac27880ad020e)) (q (w 0xd741b080410026 0x35aa028c321062a 0x17c0f640ad9656 0x95c45e8225070a) (w 0x4c00380ad0422 0x17e1f68f6d1656 0x176481385bf1aa5 0xfb47b6900f00be))) (q (q (w 0x4c003832100a2 0x2cac02d84f10082 0x29542fe405186ba 0x2a4c32a8475093a) (w 0x136405d85ff0ea2 0x122c81382450e6a 0x2cac00980070bb2 0x11d470a849c80bf)) (q (w 0x2b1459590230caa 0x2b639a8b2b0026 0x2ee00185e10281 0x2192083c0070f56) (w 0x2b4112c0070312 0xbfc028805f020e 0x16c191831506ba 0xc841b0804109e2))))))) (q (q (q (q (q (q (w 0x9162a18b0a815b 0x91424284a91ead 0x2b41c2843b090e 0x1c1b081071206) (w 0x14402f8b2b0026 0x10417f84f100b6 0xc8c190831506ba 0x1bc2558484815b)) (q (w 0xe1421d8487048a 0x892083c013000e 0x240c08387311af6 0x12743c080bb1656) (w 0x1c05683c3078a 0x16c028805f1656 0xd7402082ff09e2 0x2b61918321062a))) (q (q (w 0x2b405180bb1229 0xc54190832300be 0xbfc020800706ba 0x17e278805100b6) (w 0x2ea056c91500b5 0x17c04f80ad0baa 0x10400384f100b6 0x36a459140418642)) (q (w 0x1944821405b86d6 0x864487405f8732 0x2fc42ea81ee813f 0x16c1cd8395013e) (w 0xc8c020800700be 0x17cc279405b862a 0x10fc22180c3111a 0x17dc0f8409f8ec6)))) (q (q (q (w 0x3bdc16f89bd0d9a 0x32b45f8835b1d4a 0x9cc211809f00ee 0xc84191805f00b6) (w 0x4c3b18041062a 0xe64487405b8bba 0x10418a832306d6 0x27e81b8d4c80ef)) (q (w 0xc8c03b835b1656 0x26f471a40778082 0x16c03b826d0312 0x27c1b5405b8bbe) (w 0xc8c421839900be 0x3de202fc041062a 0x22ba03bcb2b0736 0x103204fc3950376))) (q (q (w 0x3bc2056c8330646 0x3bca05dc323072a 0x369c14a900f04be 0x84418a83230176) (w 0x20cc00183e90432 0x27c0dd81548177 0x7b204fc0ad0176 0x3f1c80780511c42)) (q (w 0x2b9c1c880030842 0xfb456a88431022 0x27cc028c09f062a 0x32142ed8152815b) (w 0x21b426889b90c7e 0x27047f289ad10ce 0xb9c170806b0c22 0xc8c0568c4b1052))))) (q (q (q (q (w 0x1084028809f062a 0x41dc196891c815b 0x10840568b9b05d2 0x158a056c09f062a) (w 0xc8c3b1890f05c2 0x2b41e18f73062a 0x2752056c051013e 0xe4448740bb84ea)) (q (w 0x27c18a8323015a 0x3a8402f40ad80a2 0x1440568717072a 0x89c79e4051813e) (w 0x39fc699409f90f2 0xf9c13c89f5041e 0x1d8c79e8b231652 0xe5438b8ea1013e))) (q (q (w 0x23ec1968b1a815b 0x32ec1b38ae513ea 0x1b5c849410780a2 0x27c08383ed1896) (w 0x27e028836515b6 0x86c3088c0518a9 0x41e44e2821515b6 0x14404f86170c2a)) (q (w 0x301483c890e813f 0x184430b82190c2a 0x41e04f83910716 0x92447784190799) (w 0x54e1c8838b1066 0xe2c83b832d1f39 0xfa46c841558722 0x144083815302aa)))) (q (q (q (w 0x181c33a4051813e 0xd0c1b290350562 0x1d8c3828e67018e 0x338c79e409f8eb6) (w 0x54e3b18d20820f 0x2ccc083836f1ca5 0x27c083839302a6 0x20443ad875f0b5a)) (q (w 0x163c373409f95aa 0x89c1c88f54820f 0x41c7f3815585c2 0xfec1ff8755092e) (w 0xe445188f548377 0x8963b182e1044e 0x1d8c62e84191e79 0x2ad40dd8b1e848b))) (q (q (w 0x8941ff83fb048a 0x3d5204fc051013e 0x89c1c88b9d092e 0x1d4c1fd824505c2) (w 0x41420ddc61507fe 0xe4c48f88671e96 0x3cf416182e905ce 0x159a122c76318ba)) (q (w 0x31c17382498256 0x437404f836b037a 0x372a12fc38b06ca 0x20fc051826d91c2) (w 0xb0c33e825f1e0a 0x2be483480c705ce 0x16b4028809f0376 0x97e1c5836521ba)))))) (q (q (q (q (q (w 0x28c04088e11b89 0x9247824273907e 0xb9c12f88d704e6 0x6f40869069018e) (w 0x27c0dd8af906d6 0xd9486e85ad00a2 0xd9418c89850716 0x19ea124c0510716)) (q (w 0x1d8c12fc431085a 0xd3c3a88eb484e7 0xd9c0f680ef01ce 0x3c1418b8f9917ce) (w 0x1d74382804681cf 0x5440f640478ec6 0x11c3a8834f0342 0x9b2023c367037a))) (q (q (w 0x437430385ad1236 0x8d416180470632 0x2be4158827301ce 0x31c17382490466) (w 0x19f440882450716 0x27c02881bb0c2a 0x11c18c84ec82a3 0x9cc073815112a2)) (q (w 0x92411982350562 0xe2c0638af905ce 0x204433e8615048a 0x1a3c028809f0376) (w 0x30e419c4047813e 0x1e7c7d689a911b6 0x25543b185ed101e 0x11c2d6889500a2)))) (q (q (q (w 0x1a3c3af81531666 0x27e671839307fe 0x4340de81af11b5 0xd9c4df8bc481cf) (w 0x31e4407879f01ce 0x2be417389d110de 0x20447df838b018e 0x27c028804712aa)) (q (w 0x45540dd822481cf 0x172c5d0856082a3 0x380c52741a183b6 0x22e40b480e70b5a) (w 0x21bc2ef88db0342 0x2be416182e713a2 0x20447df838b018e 0x11c4aa809f02a2))) (q (q (w 0x25546f0804780a2 0x426c7aa409f80a2 0xb841138391173a 0x54618c8e1881cf) (w 0x1d8c21081bf1729 0x11c51e41a185b6 0x34c20dfc5dd00a2 0x29840574245846a)) (q (w 0x2bc0f18a3e8493 0x1e544018a610bb6 0xa640d0900107fa 0x35045ca839519c6) (w 0x6fc2ee82db0ec6 0x22ec8a688dc84db 0x78c124427392ae 0x23140d985db20f6))))) (q (q (q (q (w 0x9cc14c82db0e76 0x6843b18b950102 0x40042ee8ce307fa 0xb6c02883951a82) (w 0x3b920d0c1bf04da 0x25241ca81bf99c6 0x2522124c0510342 0x6fe0d08051037e)) (q (w 0x280439181531181 0x30e434c41538f32 0x32244db426d9292 0x233c13688ad0e76) (w 0x25244f681530bbe 0xe4c1228889136a 0x1d8c4d881bf06de 0x92402881a105b6))) (q (q (w 0xffc34a8b5a82a7 0x25240a9873b136e 0x86416d81a112f2 0x434c83b415380a2) (w 0x26dc50d81531022 0x68602889490e76 0xfec0dd822520ed 0x54c39d89b70342)) (q (w 0x38420d0c0511292 0x1d8c19f859b1c2e 0x91611a883e837f 0xc647d2804712a5) (w 0x1441b390cb0686 0x2732124c38b0342 0x21c2136c94f0e76 0x9ce4d589d3073a)))) (q (q (q (w 0x254442c88d30739 0x176c13682730e76 0x6840288047013e 0x27e17382e90586) (w 0x176c28381570105 0x254c62b8d8f1546 0x55c153408380a2 0x20c466870b0a82)) (q (w 0x9241c5841d013e 0x200c3b390a0813f 0xaf404081b30f2a 0x456c0df85dd0cce) (w 0x1443b1847f12a6 0x10841fc91190342 0x4340de809f018e 0x924041838b0492))) (q (q (w 0x20e2ed809f018e 0x1a6c22084ad0f21 0x11c15980670cee 0x83c641824500c6) (w 0x54c521812f02ae 0xba483482490342 0x8d43b18b170d82 0xe2c04190350632)) (q (w 0x199c3ad8952813f 0x5046e880370c76 0x41a410d89eb00a2 0x27c81a83190686) (w 0x2c5c3608249037a 0xe2c04182350ec6 0x1dc79e40838bb6 0x1de0418153072a)))))))) (q (q (q (q (q (q (w 0x14402380e71eb1 0x11e04181a102a6 0x70400b81db0281 0x6ec204900106d6) (w 0x89c593822502aa 0xe5403b881105c2 0x54c04185db008e 0x424a023c0510ec6)) (q (w 0x11e0238c4b065a 0x23ba03bcee714e5 0x3c5a041c24d168a 0x8d43568f091d66) (w 0x31e08a8536813f 0x17943b240e78ab6 0x41cc70690dc825f 0x89c7f4415387da))) (q (q (w 0x5561b583671fde 0x3f845698fa30bf9 0x240c5fb8d5b189e 0x55e1ca8da70422) (w 0x686215842d0985 0x26c44ee8a73119d 0x1bf43f68f948377 0x1cf439d8999133a)) (q (w 0xe54595894512e6 0x2454196898f0096 0x232a0decf231896 0x263c8b281d700ee) (w 0x11e2ea804680ef 0x14479141bd837a 0x14426741bf837a 0x6fe0df8c4b037a)))) (q (q (q (w 0x89c1198fc51fd9 0x3fbc0aa804106ca 0x6f402583951656 0x12a0aac1bf0baa) (w 0x6fa0e0c1bf0baa 0x1041b542259076 0x9261ca9091048b 0xe546a6862d1979)) (q (w 0x165c5e3898c84e7 0x1dc46588850226 0xa2c457875f02ae 0x3f1c7b68239052a) (w 0x179c020827307da 0x2cac0aa8c4b0baa 0x75c0f481e7072a 0x924112821f037e))) (q (q (w 0x1da0abc1bd0382 0x1de1b3810d122a 0x312c2ea85e702ae 0x6fc0f4839502aa) (w 0x6f40e08249043e 0x55c191807682af 0xe540f48249043e 0x17540aa8c4b0382)) (q (w 0x1de0de81bf0bce 0x17d402841558d3a 0xe5442381550eca 0x6f403b8fd10492) (w 0x401c0568c9480a3 0x17c80b836700a2 0x2cac39382491fa2 0x12c03b81bd072a))))) (q (q (q (q (w 0x3a7c3af4047808e 0x14616881f68097 0xa340418fe715b9 0xd14126832317ea) (w 0x81c2178c1e80bf 0x29244fa80778406 0x25b45ef887e815b 0x1e5450087d50826)) (q (w 0x3cc61741558f32 0x17c6d041579b9a 0x17e191836706da 0x3dc354862f17e5) (w 0x240ab836d00be 0x39bc4c641578646 0x6bc0878119110a 0x1ebc0c2876d1196))) (q (q (w 0x282c15490a900ae 0x104413e87d50f2a 0xb441eb8fe7209e 0x265c4ae8a491e1e) (w 0x2454336897111e6 0x2fa47f080070036 0x10c4354862f1896 0x1d9464a83b3008e)) (q (w 0xd9c126836f043e 0x17c0b1832306da 0xa642d08678821f 0x2c60f805f078e) (w 0x93437483470c2e 0x364c191836d06ce 0x185c1b6824d0016 0xc8c1b386e9068e)))) (q (q (q (w 0x17c3b281572116 0x43c60f842f06da 0xdbc80a410f8646 0x1e543ea8b591e92) (w 0x58c4ae88cb035e 0xfd419183f3032a 0x4343538047042e 0xfd41f98195030a)) (q (w 0x6561918047042e 0x6f65fa8c4d00ed 0x43c0ab8137030a 0x245464341bf8eca) (w 0x43402386a91896 0x1d940df8c9507ae 0x55c0de810f02c6 0xb2c26f41bd8eca))) (q (q (w 0x1f542ae8abb1552 0xb441cc84111336 0x41744658885131a 0xdbc023899712ba) (w 0x21fc605895e8383 0x1a9c0e04225918e 0xd1435490151896 0x6f480a812b027a)) (q (w 0x32541eb8195037e 0x12a0cac10f0eca 0xe643368e730cc6 0x12e52483230426) (w 0x6f61d8866d2031 0xe3c6c9891520b9 0x4054095804b037a 0x6540348a49015a)))))) (q (q (q (q (q (w 0x11c1918765021e 0x43e10b8f148097 0x292a0cac5c71a75 0x1a8c36741bd9d52) (w 0x7062ac85ec837f 0x33fa11cc24506c9 0x29c0e142459576 0x10f42808e648493)) (q (w 0xac61618a7a84e7 0x2dfa0dfc651037d 0x8e2159c4470ad2 0x1bda116c22d0732) (w 0x1a8432542cb85b2 0xc5e2ef8d4485ff 0x3f7a034c0690159 0x25043c740ad8c2a))) (q (q (w 0x15400e818f11ca 0x3540a7814d0772 0x1e7c3c684130366 0x306c29a87fd13f2) (w 0x141c375418f8226 0x292c625432d8e06 0xd7635185188673 0x28da1b0c5db18d1)) (q (w 0x1bf437343858bb6 0xe462ef8cca8717 0x24c21c9c6a51e19 0xe345f343958bb6) (w 0xec60048898873b 0x20021e1c6a11b11 0x17947b043f38bba 0xfee34e90c487f3)))) (q (q (q (w 0x393a124c5e50491 0x2426543fd8d5a 0x10362ee88a48813 0x294a208c5dd1271) (w 0x1a7467944198876 0x2ee63880ba8847 0x9ca23fcfa11e85 0x22046394273888a)) (q (w 0x121e5d88d54888b 0x1f2a245c8811961 0x6a4392448d874a 0x128621586b48927) (w 0x1482046c6a90119 0x85432944ab887a 0x110e22184e2896b 0x397a13fcbb104fd))) (q (q (w 0xf241af421d843a 0x132e3538a0486bf 0x13200ac7270029 0x1a7c363404d842a) (w 0x11c610d8470899f 0x1b2271c5830af5 0x109c071406d8302 0x606172846081c7)) (q (w 0x2e321e5c00f0795 0xb4c4dd44278bae 0x9d435482bc88c3 0x13c638b863689db) (w 0x2ea20cc43f0831 0x176c13940bb895e 0x14662ee87a084e7 0x110a255c4390955))))) (q (q (q (q (w 0x4c2654437886e 0x13621a804c8887 0x1b2265c38f2221 0x176c51d406d8bbe) (w 0x11ce2b784728a43 0x3e9a29ec5711f4d 0x15462c453f8aee 0x19146d845418f1e)) (q (w 0x147406b83128a87 0x2d8c0a68355066a 0x1e342ae811506fa 0x2aec41b87fd0f92) (w 0x1f542a98db881af 0xcd631f8a188627 0x371c1e7451d8446 0x1564142456187da))) (q (q (w 0x159e2408ac48ac7 0x3f9a0c7c55d031d 0x230a2bcc3f507e2 0x2a040e0457b96fa) (w 0x163646388cf0826 0x12fa2e7c6f1175d 0x27c22e8c9e31bde 0x33222ebc3ed15aa)) (q (w 0x1a7c2a145e18baa 0x1c3446d45439cfe 0x40bc15e45f3919e 0xff412b8e5a8beb) (w 0x17f61358c928bef 0x189628783270ddd 0x18b6004800f015d 0x236a317c331117d)))) (q (q (w 0x5f4491464b8af6 0x149e293871482fb 0x194e872829911bd 0xda2336c3791abd) (w 0xb6442742dd85ba 0x1d8c720469391ae 0x94c69e469785c6 0x19da34cc2270fea)) (q (w 0xa8450146a39e26 0x26544cb88851336 0x22841f289568d6b 0x1c1472643e59626) (w 0x144419386ea8d83 0x1b3e1bc8b8a8d8f 0x16aa36bcdbb0581 0x386c5a71d96))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,123160269013145),(2,3210026235790281293849),(5,1026919682631073927),(8,1026919682631073931),(10,9335174030110702010562),(12,74962256289212361784475745),(19,8782530966338704686193726175043598),(31,9740205157030922625030),(32,1121499123834839191),(34,65289410679054060817121415),(35,1581239),(36,15168037003),(37,133605562474679),(38,9187568535829147361433),(39,114910240563337),(40,4169256927622641041446),(41,102815746965565),(44,1121528813870252208),(45,76171514118675878886400139),(46,8191286724913870004366),(47,1094477526070411414),(48,111611974123661),(52,8965964399369407094918),(53,1080966727188471920),(54,73146948904730526164803718),(56,37222603098597377640259602120770150536),(57,569519521387309359251695526038),(59,73449143448125039587704966),(65,68915671633577930871070874),(66,16913260668),(70,68311208714765065155330182),(77,932325396946477086),(79,69823804974949733793915053),(82,1139547609419595968),(86,130304208887976),(89,1121530463943147702),(93,1017936123883020461),(95,8486502191235264069766),(96,65288783350142316842197135),(97,16711983320),(99,12617969311017995788313),(101,16617317561422626556905373725637033990),(106,86448526675474818955157523),(107,849264348114804446113095409689),(109,9335137999663073304749),(111,14966964254),(113,2028471242300489109506482273075206),(115,12618009843414642122777),(117,116560246309013),(123,133605830647955),(129,1040445325121503367),(131,1099011914909606109),(135,9335142475223409205418),(143,87421443268750),(151,15973605535),(159,6715326496793754263686),(161,963876435344416913),(162,963870386017198219),(163,15101214925),(168,1094475326912929942),(169,9334966838136812249258),(170,710652543034858720026270597176),(171,1094506113641406611),(172,5111736730572487595988783275958294),(174,75264635291046463315312792),(175,9150548933144977547322),(178,1071952930192629902),(179,123615100178952994481725446),(183,34457485285851971472023562),(184,1139513522008613021),(187,1139540462862508213),(190,9150449853955188408377),(192,72846304045474638944657577),(199,460550267830307604527801688089),(200,1139532765609566362),(202,1139547061408899277),(205,121508115734677),(208,1071978770997993614),(210,2398346976348290105366),(221,39881383564149585715570954143646531598),(222,34154552733074675485499430),(223,9187564030578574876841),(224,1585333595798208599),(227,67102836166825372690341910),(245,64986847178256226305892496),(249,1121528813870399654),(251,2398346971951317467174),(254,2028404386284037923462673126735878),(256,873790146729820294),(257,873792345753075846),(258,873796743799586950),(259,124804368777350),(260,14905419600110310195234),(261,873791246241448070),(262,873793445264703622),(263,873797843311214726),(270,71939498793112199188775054),(272,1116992773347090489),(274,529896371083339982676804763674),(278,1121499123834757255),(284,1121499123901980838),(285,1139543209829400749),(286,1035927981531660455),(287,138550948593688),(288,1035927981128999046),(290,15237537589268316872726),(292,932332544376094855),(300,626456299680560257235109888134),(303,15973507242),(306,1342104577746755594),(308,4929100957977402469016370397888576),(310,138553901662310),(312,127004197142558),(313,1139528917520498842),(317,837765199746654346),(319,71939646596776410226499790),(321,29233222134314316329596799643072931737703702249482),(322,4464634536726975152184),(323,1116998270905163831),(333,71636972226331059042861204),(334,8707655931444491026493),(336,1117005967486885977),(337,93693817303194937204064271),(339,626472924513693461712236642456),(340,11142342363015744405542),(344,6530440169056389742606),(345,5050884559070496112407118083448967),(347,1080987069696835665),(357,299616552525281456820524163089),(366,96218878451851),(383,596756015898580572025390678210),(384,9187577558973267247304),(387,9187577545776241746090),(389,136355885326525),(390,11437499272096421175318),(392,11289920813158069854226),(393,1445774783236685846),(395,1004398384549871750),(404,837769598330101906),(405,1089971177462849682),(406,139104530112690),(407,111611772813446),(410,36574175471421784959795225),(411,1121528813869990061),(412,1441247545854009400),(413,589328375662908828270603133070),(415,133604757184693),(421,1017936124017238189),(430,1085468127255666827),(431,589318098501998861084173492375),(432,118761685704851),(433,1950120765420929071),(436,96768768483467),(445,138550948642846),(450,133605428486346),(451,16644661368),(452,9150233632238566301712),(453,1139547611231699154),(456,120959836577951),(457,133606233923750),(458,120960708993171),(462,100617461899411),(465,7158165463548002771082),(472,8486470650642897944723),(481,8892330556458291241158),(485,8929066404871970963595),(495,7084252354570109820987),(497,8781650092566125043851),(498,1135009371148263485),(503,1071969424813433002),(505,113810125013131),(508,932332544376094859),(509,16174915754),(510,1044962122311000233),(512,86445796998760756906491991),(516,8486344547653704138899),(517,711652309847171095),(518,1071977671553573003),(520,1089988771460898955),(524,999917328266371207),(525,126456320385126),(529,132505111445677),(530,1135020366264803421),(531,601708380740051380517559926978),(532,23757471843),(537,14794739153262386675778),(539,9335169526510873321641),(545,125359493865611),(546,69521425955105635693084872),(550,1468229558448218118),(554,1117005970171936825),(556,1040450275608486035),(559,120960373448863),(560,34156139337708199907377169),(561,1049465170840576134),(562,1035945575999725768),(563,1035945575865442438),(568,76473745614115781385560217),(569,9335065932174034919618),(573,1080969473349263407),(575,8892402621749917139120),(577,8412728726839155613899),(578,936862535504150670),(579,71939646596776410427867342),(581,70428415494743934782554318),(582,9187564047072457400489),(585,10552465453950152466454),(587,16376553667),(590,76472970648196653763477643),(591,8265082710607321956496),(592,76472970774313388866068634),(593,1826902),(594,1080992019110232231),(597,8486502194534135013582),(599,132506319282349),(600,8855301933373747224606),(602,76473450434695301386748073),(603,123157785501792),(605,70124486651089690659840030),(606,1085495067438227601),(608,76473708761184222754242733),(613,76473745650164369345388712),(615,72846377854976078946623658),(618,8892357580805304344770),(619,8412670175645416308881),(620,8412728724089973891266),(621,9335137994165582422210),(622,5132063720829625326867595944067266),(623,12618117929806504124441),(624,1094500068206264470),(625,76473487341701395385958553),(626,8412728724089973784721),(627,8892357580805304238225),(628,8892357587952331268290),(629,1067481219825541326),(630,102816149790862),(631,76473450493222303252594718),(632,8486502173637977514081),(634,1080977173151883311),(635,1080987069898670224),(636,9335137999664415572156),(639,1522279351851835410),(642,1139547610761617589),(644,8523422700980447428758),(649,1089988771796639890),(652,1026934527917342874),(653,16617236399593237087901235419493253126),(654,36574175471421784959868953),(656,73450766964290252902662348),(659,1135043461982658740),(668,123708883836952),(669,1121529913381609641),(670,1094498418938814599),(671,1121529912307687559),(672,389297484450790414671770269821277091020806),(673,1121528813870055600),(674,133053792387131),(687,76473708765689471380701358),(688,9335151513209727836338),(689,4464634536726975143992),(691,5132024102819027185512532359528584),(692,9187505488733838868674),(700,1139535512979595432),(701,7084369466306188484638),(704,7627032798534148470356282938957846),(708,1117015867454570648),(709,62476231120297846563851675032787419202),(710,4543735167950094162212434165039134),(727,5030592226601097161536542526013470),(730,123314123386407213708361757),(732,1117025214175502509),(738,1026942224498704541),(742,1139544312227045589),(743,1139531664957333621),(744,4827800338164681858429272003723406),(747,9334921798841533825192),(752,1892577),(756,9335174024610325127337),(761,106394622720041111435591705),(762,76171182144857986464825486),(763,1040455770481967273),(764,3209985700644520189966),(766,71939572589096243238903976),(769,9335137993064728445102),(771,16242229475),(772,1139547057717338269),(773,76171182144864037201485994),(774,6973639411135840378894),(775,1826846),(782,13208413754460270772294),(784,13208413754460270542886),(785,13208332681418425950255),(786,1094498968694907027),(789,102265185525790),(790,927828394523099279),(791,282270278373169389826809610246),(792,5030631862748276263157399928823974),(795,9150621010532305518689),(801,4827785482884358016825210912997544),(803,9150404799260976144438),(805,9150449851754554531870),(809,1139547611231649965),(811,1117024664621465768),(812,1080992019110232232),(813,8966144558747664728211),(814,1117024664621220008),(822,11806479223652350386231),(831,2535581007851665260734022372622370),(832,1843407),(833,134702188167317),(834,307042076661049923723839471650),(836,1121515067961442473),(841,8855148803290908991518),(843,1004398935513636999),(844,1094477526070583465),(845,1135039063399170220),(849,589330792775899078374667272206),(857,614090803521236687583272108088),(858,614090803521155593099473854511),(860,7464553199813961816979552584138841),(864,1139544311152943261),(867,134156727574675),(871,4464404832802530803734),(874,130568453148416927244681254),(875,589322027769149009063056818322),(877,93696068076206599713513494),(886,9335147000266197999803),(890,13872496542212319518776),(891,36574286196933771584536624),(892,131953878524016),(893,11806479219254303776797),(902,8929224048454000656530),(903,76473561092630749182853276),(904,1017927327722881162),(906,1135043461982617780),(908,124523824041332732282282032),(910,1042418959786412277015595376678),(914,86445796998760756905500694),(915,139104932995265),(916,9335137963375833579550),(927,219910647988282),(929,102816284008587),(931,1072112597870639041122626953241),(933,4612231005115496538168),(935,138551351525440),(947,106394770402106484743479383),(948,589328980125787104889837568134),(949,14499438098204019736582),(951,11031603344631304355874),(952,2312442300355490579888528234397714),(953,14942159955973048975366),(954,15089733908562725388294),(955,15089887040847405711394),(956,3449143),(957,1445717610041507888),(958,136351925076083),(959,3547439),(962,56523849616816649693028366),(964,3449113),(965,3514649),(966,3547417),(967,163425615864559321056148537350),(969,102816082411559),(970,3383583),(971,963883578075914329),(974,3514655),(975,3547423),(977,14794739135668052885538),(978,102816082608270),(979,14499591248083033849922),(980,3187015),(982,4868367632043137990955483775762574),(984,123708883853336),(986,3481903),(988,1040432131183337622),(991,188570606731320),(992,1589801458478759958),(993,16624574910307145563291670),(996,3547447),(998,1026934527514329230),(999,2629947),(1000,8929156479064548163719),(1001,1085494515534741673),(1006,4169432579004432842800),(1007,16175087821),(1008,102816283877515),(1009,3285347),(1011,132506252337287),(1012,711649014735487006),(1016,124258371461295),(1019,15101173914),(1020,3449175),(1021,3514711),(1023,139104396050640),(1026,1523837),(1029,4169432588351825379376),(1030,4868367622369997219398796692471947),(1034,3383655),(1035,3449191),(1036,1400676665629884454),(1039,11142297321521979711530),(1040,999920077448372381),(1041,1116972981198831736),(1043,7158178974346951868550),(1045,1292558934397468686),(1046,58639839069354975732777094),(1048,1819518576525467666),(1050,9334921798841869369497),(1052,1121528813870317752),(1056,74959009283906837427200087),(1057,1026919683100868776),(1058,9298276039463033053394),(1059,9187573042176412975271),(1060,1121530463808970968),(1064,1771099121151404851217),(1065,1441187618846343197),(1066,1982650),(1070,10588822942266880737311),(1091,14094557338),(1093,614076899472173896322188918918),(1097,102264782872600),(1101,1135020366264541245),(1102,1035943925054292115),(1107,4169450593402942357552),(1109,4169256925423617753102),(1115,8781474434036165386382),(1119,282270278373146871828672757766),(1120,1008923974476701785),(1128,1117015863091470423),(1132,9298239980426826743983),(1135,1139547611231781084),(1137,819735405792378934),(1139,837749804301860922),(1141,864771402066083904),(1142,4464630027627306311705),(1143,1026919682631098536),(1144,130881457249631660283256854),(1146,113259496685702),(1147,9150675054829426393177),(1149,1008886590141939808),(1150,133605831188693),(1151,133605831123122),(1152,16175128798),(1154,1818670),(1155,1292595222710714416),(1157,36574175471422335386845231),(1160,6715398548333900587023),(1163,616564265157791339876579729574),(1164,8781686124661746294989),(1168,13960339654),(1174,963870386419859479),(1187,4169432579004432842769),(1193,16913416378),(1210,8855401009271242760281),(1213,596759038729620380977033912376),(1214,968389381022015641),(1217,968376736571383955),(1218,16241942714),(1231,8486466127797655748697),(1232,2398328957551734112270),(1233,1040432681274704047),(1234,7158106901357872103558),(1235,19647221500737045271928846),(1237,9298167937122211668057),(1241,8486502190685307134091),(1251,8855473083357954695207),(1252,8301962680806012215311),(1255,8892357570357997478059),(1259,1957934),(1261,133605160050886),(1264,1026942225639678146),(1265,8781650092016033931406),(1266,11142342353119804121105),(1267,2629919),(1268,71939277612345444059857065),(1270,9150621011627119288416),(1271,14564319433),(1274,103366643605651),(1275,8191286726563405881489),(1276,3547457),(1277,596759038729620380978912960568),(1278,74055672641002328379064522),(1279,86744892178375571109584952),(1280,3449209),(1281,36574175471422335386771481),(1283,133606233923782),(1284,8412692696941886718105),(1285,3383599),(1286,36574175471427282584936465),(1287,4464634536726706651192),(1288,13872496542763753201752),(1289,2892063),(1290,194065882857486),(1291,71939425105225539768107142),(1292,4464580488031405129753),(1294,1139547609419391129),(1295,3579064711049407315982),(1296,927825094242934871),(1297,76171182144840392332361862),(1298,8855148803293056737310),(1300,3579064711049407315990),(1301,995394484165582994),(1302,14765670607),(1303,8855504605810728960144),(1304,15973843139),(1305,74962440810696296556298390),(1306,8855473062466562695215),(1308,71635164107590728847581198),(1310,16913121466),(1312,8191327264458147504329),(1313,828762948495417479),(1314,9335147008512400974026),(1315,3023151),(1317,1441214007528063023),(1318,8855301932278463569979),(1320,1585329197751664657),(1323,8965991420966902775942),(1324,968374535870169230),(1325,11437526296992653131814),(1326,16913031354),(1327,999917328803635350),(1329,132502896615563),(1330,1771099123350428139534),(1331,1288059732078305294),(1332,837771247731761298),(1333,139104596893867),(1334,995401079087431744),(1335,136904768463029),(1336,1080980472493310064),(1337,1771099121151404851214),(1338,122059683864718),(1339,1139547611231568050),(1340,1139543212849643722),(1342,133603750527158),(1343,3514721),(1344,2892097),(1345,176478126571600),(1346,69823103931114340545085578),(1347,157786428899408),(1348,29319845686869334409003022),(1349,76473745663674068514472104),(1350,1134987379708313724),(1351,8781523983528879317165),(1352,8412728729037776216258),(1354,589327770646511118255704498314),(1355,8781690611216795689130),(1356,999920077649698973),(1357,1008893737302753326),(1358,11437814539463432650783),(1359,122059884847243),(1360,999906332143501468),(1361,1121529913448865973),(1362,14899970243),(1363,3383607),(1365,96723363809133160428929071),(1366,2629943),(1367,67708074123674889355853998),(1368,7464798320403150999799123879002129),(1369,2066283055127776673814),(1370,16980418780),(1371,3210102802481504575502),(1372,3247018808625449877526),(1373,3383639),(1374,3088727),(1375,1139543211641364653),(1376,1292563332980850710),(1377,7896026205551691227270),(1378,1139536064882999490),(1379,9150593984536427307062),(1380,3579064714901121007638),(1381,9150593972441799458873),(1382,7121285487298574753916),(1383,1044962120432017583),(1384,76472970823852984767152322),(1385,1139540462862344379),(1386,16980418748),(1387,1139547611231617208),(1389,869297544769192109),(1391,1139516821147631770),(1392,1139516821147435059),(1393,34154552746581075045859342),(1396,999901932284985486),(1397,999917878961684627),(1398,864778549428609088),(1399,67103315912804819283296390),(1400,1071959527463968934),(1401,122060220686486),(1402,139101979762863),(1403,932341340804694166),(1405,7896044216647773003834),(1406,76473745663678469782438082),(1407,76169411027715291604025498),(1408,133606502359210),(1409,2398346971951317434382),(1410,1139547611231748312),(1411,9335115473417257050290),(1412,1116998272919207993),(1414,1040432130981970062),(1415,3247018808625449869326),(1418,999917878961627271),(1419,130857387450534),(1420,2398324453952106733582),(1422,133605092835482),(1424,8412557571358597644445),(1426,74962293218737005958398120),(1429,16711983288),(1430,842274297670213779),(1431,1085498366644265136),(1432,3481969),(1433,1117015867252736089),(1434,130855441244333),(1435,1116994424628682904),(1436,75264192533143952200892568),(1437,963883580156289113),(1438,1116998273120780461),(1439,71939498851661743459262606),(1440,103366642786347),(1441,71939277589826895831220359),(1442,102816753819802),(1443,31131869222130632009891854),(1444,1094501714923724970),(1445,1139532765072941213),(1446,1693488165703065656),(1447,13872496542762679066649),(1448,9150593954294085918775),(1449,2398346971951317467150),(1450,8191291231260732743815),(1451,76170591776977940905164954),(1455,4827785482278861670450123669446678),(1456,8486502190685374505165),(1457,13872496542762075086873),(1458,1094496770007408842),(1459,130857051578507),(1460,13893157006),(1461,133606166577325),(1462,130857051480203),(1463,4464404830053416173606),(1464,122608499933337),(1465,139104395796656),(1466,13872496541113814548536),(1467,139104396001450),(1468,103674724075314193145274424),(1469,139104597450972),(1472,76472970805837486410498242),(1473,2398342472748662759446),(1474,999917328333758611),(1475,1117027414004408500),(1476,1094498969231777973),(1477,2398346976349900914710),(1479,1139547611231699126),(1480,999920077649698963),(1481,139104060407989),(1483,102816082632846),(1484,1103514963975757970),(1487,16913260730),(1489,102816283967647),(1490,1080977166776803345),(1491,14899765402),(1492,1135043461781241973),(1493,11807033199947460124720),(1494,1139547061072363632),(1495,1139544860908855483),(1496,130857454854339),(1497,1080943079768596527),(1498,68915671624570731414888598),(1499,1013428127551529110),(1500,8191304739859517849742),(1501,936862535503962271),(1502,1040449725315760270),(1504,8412728729038313152706),(1505,932325396946477102),(1507,68916963067816319242567830),(1508,8486322008206566809616),(1509,122059885224090),(1510,8855301946026721869968),(1511,8412728726839155589314),(1512,7084401006900703273116),(1513,968389382498336903),(1514,8412715216039937900698),(1515,9187505493132019597506),(1516,71939277553795349764890759),(1518,1026944424931295426),(1519,13872496542762007986201),(1520,4868367622369997219397697046446222),(1521,837768498281513018),(1522,73450656103665879947215002),(1526,8486326530506415587462),(1527,18438295717155610424459286),(1529,73450729886136376067539078),(1530,1094477526070542490),(1531,869297544030929050),(1532,133606166700233),(1533,999920078119674058),(1535,11843201539279130247199),(1536,5132066197314019215469570044534936),(1537,3579082729848245289008),(1539,1094496769738989718),(1540,139103120760986),(1542,123709354033359),(1543,1585320401323089945),(1544,139104597319868),(1545,1121530462063894697),(1546,136905573990569),(1547,999917328870744214),(1548,8781699614017601216678),(1549,3247018815222519644182),(1550,1288077324264357913),(1551,1094498968359362743),(1552,11806790008317904691256),(1553,121509793718447),(1554,134156727935186),(1555,2066283061724846407694),(1556,1441220604597829661),(1557,2398324453952576544793),(1558,103366643826847),(1560,9187505488733838860482),(1561,134702725243050),(1562,75264487744115471537578184),(1563,1139543210299244732),(1565,8781650092566124912779),(1566,139104194674893),(1567,76473745663680668939722921),(1568,1544765462205054998),(1569,3209985700644520189978),(1570,2066283061724846440470),(1571,3247018815222519611406),(1572,3247018808627060531226),(1573,1425454),(1576,100616656593031),(1577,1734183115005848895502),(1580,1288077325875011598),(1581,5132046375160415784968385706262584),(1582,71939498793112749145948328),(1583,4612122915974116999197),(1584,16644825208),(1585,999917878962176135),(1586,8781650092566125297799),(1587,15906660574),(1589,15906619595),(1590,1139532765811146906),(1591,122060556353741),(1594,194065882890254),(1595,103366643671179),(1596,1585329197751697425),(1597,3579064714901121007686),(1598,9298240007917235052746),(1599,1288077325875011610),(1600,9298276039463033012434),(1605,9187550532427432263849),(1606,75264524606063576010268817),(1607,67102135172563114608607318),(1608,1121529913046130869),(1609,71939572589096243238879400),(1610,1974494),(1611,1121530461929537689),(1612,6973162020228349214734),(1614,34154552728566677006180377),(1615,11437373169657520209951),(1616,129757540376778),(1617,74962293209726508034818248),(1618,1135039062660997324),(1619,532372856547274895651708911754),(1620,139104530301141),(1621,4464580488581832212536),(1622,564568062428483459448483168406),(1623,842269348726972551),(1625,1121528814205984976),(1627,4464634531777360658457),(1628,11806425149669825175577),(1631,9298253519815964197066),(1632,1892511),(1633,139104395853993),(1634,71938244446040934288015515),(1635,4464503924087350042638),(1636,1892574),(1638,7626953570371634206016490371997718),(1639,76473745632148872733720770),(1640,102264246083600),(1641,139104395952309),(1642,9335169527061367455956),(1643,999917328870269063),(1644,130857722790027),(1645,1085498367919333575),(1646,1085498367919333552),(1647,68916704736828746720600217),(1648,76171477315283916290687186),(1650,133606502359242),(1651,819754099772031030),(1652,1139544311555596466),(1653,8781474434036232544391),(1654,36573585126071831024336951),(1655,1121528812863496361),(1656,122059885076619),(1658,122060556165259),(1659,7342241038884607246416),(1660,8560262142083443318919),(1661,120960373448843),(1662,64685132227683026540576782),(1664,122060555935883),(1665,1071983720075436198),(1666,238054401105946),(1667,1139516821147566234),(1668,1089987120515678387),(1669,194065882890262),(1671,1585335794821431325),(1672,596759038729228549667041058872),(1673,1089975025887764626),(1674,139104060137629),(1675,8929066404872709161106),(1676,1089992070465708237),(1677,9335137990867450216649),(1678,3579082725447916797974),(1679,139104395927753),(1680,1949911),(1681,1974487),(1682,36574175471427284195794969),(1683,1139544311555645621),(1684,9150404794861318774800),(1685,91281500304216125042147366),(1686,8929224051753341321418),(1687,133056008208589),(1690,1139533316103823533),(1691,106115422855322),(1692,626472622208469602207538938050),(1695,1585335794821365789),(1697,71939646596776408078729384),(1699,9335119975917305544858),(1700,9187500967539139477657),(1701,132506319446221),(1703,837765199746654363),(1704,71939425118740739381379227),(1707,9187505488733100589209),(1708,1139544860908789941),(1712,1139540462862344349),(1713,1139547610493149365),(1714,139102986395821),(1715,1139547609687875765),(1716,1892567),(1718,8929070911221921120426),(1719,626471715514154437426950881460),(1720,133056746307754),(1721,1139543761531543739),(1722,842273746773524627),(1723,1771099123350428106766),(1724,1771099123350428106769),(1725,134706416558269),(1726,1139543211641249949),(1727,139102986281117),(1728,1121523865061089449),(1730,1139544859096866925),(1731,1139540460647653546),(1733,1139543212044017839),(1734,9335169527061367193785),(1736,103366643826861),(1737,1094478076094898349),(1738,15973671119),(1739,990907380299948189),(1740,130307027779789),(1741,76473745663674070997852354),(1742,103366643761311),(1743,963857191877664907),(1745,1121529911972421813),(1746,1139544862318100653),(1747,869297544769175725),(1750,139103187640493),(1751,1013415479945461784),(1752,75264524673638461812965552),(1753,589328980125800619537413562570),(1754,14564368591),(1755,139104395665589),(1758,9335174029561080512725),(1759,824246153117778006),(1760,139104597057709),(1761,1067474072060125338),(1764,4169450602750334599185),(1767,76473487305652255388516522),(1769,134156727894231),(1770,116009148244110),(1771,133603213631627),(1772,68916926079741033567977536),(1773,1121529913046376658),(1774,1094496768799236243),(1775,9335137994166119268546),(1777,1040455772025512102),(1778,8707890146113576337576),(1779,1094478076094660755),(1780,1585333595798167632),(1781,1121523315305160857),(1782,1949903),(1784,1017936123883004058),(1785,1892559),(1786,4169432588351825117201),(1787,13577348635934461657136),(1788,8781690634857772146863),(1789,1094493471136932041),(1790,1139547609419415733),(1791,626472924513747514806054297794),(1792,2066283061724846432270),(1794,1139544312226742453),(1795,138555109621880),(1796,8265145753304180457519),(1798,995407130697097386),(1799,26296534905579585715617823),(1800,116009685147786),(1801,1071978771065200775),(1805,13825949811),(1806,26296313544650701335158813),(1807,4612122915974116933661),(1808,139104865443997),(1809,102816284008602),(1810,16242032826),(1811,133606166577322),(1812,1139547609688113333),(1813,102266796220470),(1814,1441220604597764125),(1815,1117016410699268112),(1816,13960339598),(1817,4464548965583463874585),(1819,115462278439071),(1820,102816485294234),(1821,42041886280970014250817021570335572137),(1822,139100771664029),(1823,133605831155925),(1825,103366643802266),(1826,133606166700245),(1827,69520872399639044158505094),(1828,8781546491630270398599),(1829,122060556288147),(1832,1094478076094881962),(1834,601708682971470254828078858434),(1835,73450582312183234219262006),(1836,9150449805020680085568),(1837,1040428282691272873),(1838,103366643761299),(1840,4827763193918320661489088323436598),(1841,9335146982121907069106),(1842,76472970805837486276231322),(1843,139104060121269),(1845,1103514961828012178),(1846,8929070911222122463402),(1848,4827785482278861670450123736801302),(1849,9298276039463032750258),(1850,1950085030084952078),(1852,9298023808193931870364),(1853,1121530462198112440),(1854,873796744135131270),(1856,8966135548799832473746),(1857,69521425950599287017750671),(1858,69521425950599287017750662),(1859,133605831139506),(1860,133605831139509),(1861,8966135551548611543186),(1862,7084247865269100265536),(1863,71938244391981243870298246),(1864,8265118731706551206032),(1865,71939609680754869359984774),(1866,1135039063399309484),(1867,1139544309341053109),(1868,130856917516441),(1869,130857052004522),(1870,16175169731),(1872,15369437304),(1873,9298086860785455997021),(1874,1085473625619234989),(1875,1049460773398061206),(1877,132504238899374),(1879,71939646596776410226475208),(1880,130854837141657),(1881,1071983720074961031),(1883,1657452763561164848),(1884,8486511180284925698087),(1886,207),(1887,139101778206877),(1888,9335169526511208620205),(1889,999920077314154653),(1890,1974497),(1891,10552357352159087607822),(1892,7158165463547197513866),(1894,927843788424183835),(1895,626471110534659216713761439898),(1897,1585320400987488281),(1898,999886538786652175),(1900,102266796138550),(1901,130857051988138),(1902,138554572750960),(1903,16913121339),(1904,4464634536726974890009),(1905,138551350526011),(1907,927828394320977935),(1909,12617969311018801094687),(1910,810742502202261534),(1911,138553499009120),(1912,1139547061408456877),(1913,9335169527061367193780),(1914,864790096045736000),(1916,824256600088977543),(1917,16913121395),(1918,7084337941660231131200),(1920,7084391984856363483200),(1921,102816283992218),(1922,7158165463545855164550),(1923,999910180568653971),(1924,71939609680763667063554182),(1925,1094505566838505638),(1927,102816753819818),(1928,1071958427885191337),(1931,1071952930192801934),(1932,139104396050608),(1933,1139541562776576173),(1934,139103388950701),(1935,8781492448434943377550),(1936,537330963897042314827213799568),(1937,1818799),(1938,596759038582136557562832109744),(1939,616567589998983723730190352534),(1940,11437274089914821189654),(1941,601708380518645410685210747014),(1942,67103315912809767085621382),(1943,15906619563),(1944,7932924197847889485967),(1946,968383331963191431),(1947,73146948904731627220058258),(1948,36890255539784608810526375036708798598),(1949,1945617168411000880),(1950,8412544060560386654376),(1951,1139547611231781052),(1954,1071959528067948713),(1956,113262248288390),(1957,36574175493945280184918033),(1958,549710667370013839713662861458),(1959,8781690634856295686279),(1960,1139543762806513837),(1964,1135009372759752872),(1965,9335137993064527020204),(1966,132506319184045),(1967,9187577558973266985127),(1969,122060555919499),(1970,1103507265045233832),(1971,837756402579759239),(1972,13577348635934797389872),(1974,1139516821147680944),(1975,74960522106096258035064984),(1976,1121528814205984944),(1980,1121522216330772632),(1982,58639839069350577686372486),(1983,139104597450940),(1984,9335174003719671251113),(1985,122056126210131),(1986,596756016009306079611686912194),(1987,71939572769261121201987723),(1988,134702725243055),(1990,1008925627905581208),(2001,101167351849095),(2003,133605160050823),(2004,74962256325246109491724454),(2006,1949855),(2007,72543851211627149206864016),(2008,8781713152855103619244),(2012,9298240007917234651306),(2016,8486502190685306863755),(2017,71939498914719833280069771),(2020,1085464278965002406),(2021,123709823729818),(2026,8892402627797902033067),(2027,15973753047),(2029,1121528812863299737),(2030,9335169527061702738093),(2033,73450729886136926427553966),(2035,124806650757288),(2036,8412557571359201657000),(2037,1026919682631073959),(2039,869297544769167533),(2045,13872496542763753201720),(2046,873801694353686703),(2049,999920077112828061),(2057,842274297670353043),(2058,1094477526137757831),(2059,68915671629080378624761991),(2061,1004381884895191055),(2064,8375664084311025746090),(2065,136903225057464),(2071,9298240007917234692266),(2072,8855148803289835233310),(2074,1040432681274720431),(2075,69823878640316744065187990),(2076,13208413754460270772262),(2078,968375087236694151),(2079,1294366),(2082,8781686130709462900941),(2083,1121521114201645228),(2084,1139513522210095258),(2085,133605092581515),(2086,7158160953350030549130),(2089,8523413698176957669511),(2090,824254950418882710),(2094,113261778665640),(2096,1035941176207073319),(2098,1121529912375025817),(2102,1139547611231748280),(2103,113643491624268673533354039),(2105,1139516821147631786),(2106,9335061429120203423888),(2108,1139544861982597307),(2109,7896044219949998620695),(2110,9150404801458388541468),(2111,1117005969499889721),(2112,9150620988537844391975),(2113,133606300901577),(2114,133605092892873),(2115,11437373169657520111647),(2116,3367548648892260790728930442054176270729756678),(2118,1441214007528095791),(2119,68915671629080378624622727),(2121,15034212448),(2125,138555110088899),(2127,1099011913835569335),(2134,123315045737123898500644930),(2135,1040432681274515591),(2136,6863017558368784269427),(2137,614090803816416128956676489358),(2141,71939609680763667063554191),(2145,6862958997828122402962),(2148,1121529912375124149),(2151,139104395993269),(2152,626470506440711321816575484080),(2155,1860019085119840278),(2156,564568668182832007651624870082),(2158,139102986346675),(2159,123709823795354),(2160,1433759),(2161,16175055023),(2162,1139547611231649980),(2163,9003105606937009897652),(2165,6288294709540321106910483858055195),(2166,1753174),(2168,1139547611231740086),(2169,87421510402190),(2170,1085497268072161446),(2172,122406174417886809864421391),(2174,139104395854000),(2177,73451025232216983602512006),(2179,1071986467243679917),(2180,130855441146029),(2185,1139544311555612853),(2186,1139544311891157173),(2187,93698687838172068329078806),(2193,1441218405574606903),(2194,120959836307539),(2197,1020159311048953521966351392824),(2198,14966767670),(2199,1117005963795832919),(2200,10552465438552359362574),(2202,1004414329884655786),(2203,105565599457344),(2204,14966849600),(2206,105565599539264),(2207,1071953479478657070),(2208,12987624833855320195159),(2209,1026919682966642856),(2214,1288061931101593614),(2216,1139535513248047272),(2217,9335137993614752719025),(2220,1072128615400135867292757213198),(2221,133605830926517),(2222,1080963428250927248),(2226,1080977169930657839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577069 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x123c26c8a9116c9 0x2b433d47139242 0x5fc47540ad8ce6 0x2d545dc474d8306) (w 0x2ac35785e5097e 0x278c5c08ee2897f 0x17944b2895b091e 0x61449f80ab0d5e)) (q (w 0xdc5b44753910e 0x2ac6ea88eb15ee 0x304465247558ea6 0x148c1098607080e) (w 0x136426983030a0e 0x1db64b2895b0fce 0x101c36f87611dc5 0x346425482130ce6))) (q (q (w 0x13ee49f84fb0606 0x135433985070c0d 0x3443b684fb0d8a 0x117401c82bf1e2e) (w 0x12fc4f184c308b6 0x1d343a985a10b2e 0x25944ad818502e6 0x12fe05586af0bca)) (q (w 0x256c25f8fc30ea9 0x12fe05586af12ca 0xe341ce8a431e09 0x15162a2893e89f7) (w 0x374a2d0ce2b1279 0x101a362cac50c22 0x3de456a8ea1074e 0x2b14362821b0432)))) (q (q (q (w 0x125c38b85bf0b96 0x445487846c58dfa 0x1c5e1098a6f0cb2 0x3f9a362c6c510a9) (w 0x1d361c58a77067a 0x248454590c90149 0x2c1460a847908ea 0x1d4e21f88550dfa)) (q (w 0x24ac4428115038d 0x1d342ca8597131e 0x16fc42a82131ac6 0xe646338b8e8eab) (w 0x43b40ae87551516 0x16142b9847d13de 0x1bf434787530aa6 0x16fc362843f10aa))) (q (q (w 0x1d562858bc68ea7 0x1d4e42a87531e7d 0x2a2c1d281a3080d 0x1db63ab8e6710aa) (w 0x29fc2f689ef131d 0x15fe2bf85530fb6 0x15fc20989ef12b9 0x16b43b683ff06de)) (q (w 0x1d4c1eb86c5087e 0x11e449080a48aff 0x305454583ff08ea 0x10fc3ab8e670dfa) (w 0x15fc58286c50ea6 0x11f456b43ff90aa 0x1b141ff906d0aff 0x248451e43ff90aa))))) (q (q (q (q (w 0x1b161ff847508f2 0x3b223a9c3ff1479 0x3344438476d953e 0x270c39d894a8f03) (w 0x1e865eb87348f23 0x1684022840b1a39 0x31947d1802f098a 0x5cc0bc837b1446)) (q (w 0x221c0b181750336 0x1ccc36f90ed0e02 0x27bc6528dfb13c6 0x174c3a9848f0d4e) (w 0x10fc36287a11dde 0x215421a843b087a 0x5e61ff8c950b5a 0x1a6c3b690c30ced))) (q (q (w 0x3d410982110652 0x1ccc3758659094a 0x111c5ab85070a56 0x10c430885c50c0a) (w 0x66e353848f18fa 0x142c58e89a50a95 0x2d8433b8c6507c6 0x10c40cd84ad094e)) (q (w 0x1a9c2478c7d0c0a 0xdec63a85ec8337 0x58c61d8a2302fe 0x36cc6328081163a) (w 0x66c2a989e10676 0x31f421886110c0a 0x16b442a848f0d4e 0xffc7778179192a)))) (q (q (q (w 0xf8e2928c348337 0x66e1ff819b1479 0x14942958c250601 0x325442a85d30a0e) (w 0x271452e8bdd0b8a 0x3d4793440b87fe 0x412c58e8a2301de 0x119463286770a16)) (q (w 0x28f4232cce50d4e 0x102c24484ad094e 0x325442a8bdd0336 0xffc39d89c514ba) (w 0x12961828e1c8817 0x32a292c6810ea5 0x5ac0b6811b098e 0x6c40d985ef0bda))) (q (q (w 0x1f543ed879514fe 0xb6404e88708197 0x46e52584171896 0x17e460790d71005) (w 0xe9c2d0823f125a 0x32c08d896f008e 0x24344c487910352 0x43b4040836f0e76)) (q (w 0x221c2888a8c8197 0xdec0b980a70142 0x149477785d30196 0x1a9c4f789e31bf6) (w 0x10f40bc8753091e 0x215439d840b0876 0x32541ff8edd0b5a 0x29c2888a228197)))))) (q (q (q (q (q (w 0x297435380a1110e 0x46c0bf8a228237 0x28f435380a1014e 0xf8a08dca5d10aa) (w 0x278c63e84d70c0a 0x123c3538e310f5a 0x253452e8c9510aa 0x5ce51e83ff0196)) (q (w 0x46e1ff8c950236 0x20462c8a13181d 0x27bc6fd89e321da 0x28f411f848f0d4e) (w 0x215402383a70b42 0x303a0bcceef06f6 0xf8e876907b142a 0x15cc42a8dfb1479))) (q (q (w 0xdec2d683e30817 0x29742e28eef0236 0xffc11f80cb129a 0x297420585c487c7) (w 0x102e1ff80cb129a 0x1e3460e80550505 0x303c40789f90f3e 0x102c876907b15f6)) (q (w 0x23943c8823f07c6 0x3bbc1bd836f1282 0x29742e28179127e 0xffc0cd811b129a) (w 0x1dc2141c0cb0b5a 0xd541f082d701c2 0x27e43e48413082e 0x25142628e3087c3)))) (q (q (q (w 0xf840d743e38bde 0x4741f1880f0f3e 0x1b4c040840b21da 0x255c472879110aa) (w 0x24fc777837b06de 0x253452e85c502f2 0x16b464a8edd0236 0x9f41cd85a10196)) (q (w 0xe841ff83a91eb2 0x1d521f0c19b0506 0x31640d990ed021a 0x251404e88588817) (w 0x292c63c83e31896 0x102c3ca87d51006 0xa0c1cd85a107c2 0x17242e28179127e))) (q (q (w 0x325476e85ad10aa 0xdec1b7894d14ba 0x32c777819b0236 0x3bc5e3409d87fe) (w 0x2c7447384ad0a16 0x25c048846515f6 0x13141d38179091e 0xf8c49f894510b2)) (q (w 0x30a463c85ef1a1e 0x16b442a87d51006 0x253452e8c951dba 0x66c08d836f12ae) (w 0x27445083ff1dde 0x122458e409d8196 0x58c62c840b21da 0xe6c83d41798362))))) (q (q (q (q (w 0x4340bc84e10b42 0x21540d881b302c6 0x66c08d837b129a 0x2743ca83ff0196) (w 0x2740408172813b 0x1a0451e409d87fe 0x3cfa04ec3ff013a 0x1d32065c68f166a)) (q (w 0x46e37e8ad7182a 0x5743a683a503dd 0x1d8c065811b1aae 0x41c30884970bb6) (w 0x171c2e585bf0dfa 0x2742c785910bbe 0x27604e8b9f10aa 0x86c10a82191eb1))) (q (q (w 0x11245b48a3c8197 0x2044018abb0a66 0x62a08dca1f0be2 0x1314259807b00ea) (w 0x1a4477781a90236 0x58c2d184fd1c96 0x1d6244809d0b4e 0x1e414783fb056d)) (q (w 0x12242628b610966 0x1a9c5ec40798d22 0x1e463d8449147a 0x1d41bd8183041a) (w 0x168c72585a709fa 0x15dc8768553013a 0x21545b585831dde 0x32c52e8d570912)))) (q (q (q (w 0x2abc13583ee80eb 0x16142bb80750ec6 0x355c24485830afa 0x28f203ac0cb14ba) (w 0x3d6442a853b1366 0x2a467b805c80f3 0x168c27e8eef147a 0x6fa03dc09d0912)) (q (w 0x27a451e411b85ca 0x1e4105807b098a 0x3d648768a5d0d52 0x1e604e84891c96) (w 0x9ec7138b611479 0x28f203dc489000e 0x1ec10580631c62 0x169c7258a5d10aa))) (q (q (w 0x28f203dc09d0912 0x5ce6a786770d4e 0x169c03c807b0952 0x27403a8f59173e) (w 0x12242c185770aa6 0x1d60658a5d1aae 0x27400181730b4d 0xe45518be080f3)) (q (w 0x13544fb805d0cb2 0x392c1038a3d0152 0x84c0658a5d013a 0x9dc339885519ca) (w 0x12a403c86a90cee 0x1e65cf8489042e 0x1a9c632840d041d 0x1e45cf8e4b147a))))))) (q (q (q (q (q (q (w 0x160c6ab848900ea 0x297404e85850afa 0x3cbc71340758196 0x161c269891919ca) (w 0x1a9c4f78db5088e 0x14c451e848f0bba 0x215452e80cb00ea 0x43b4618838480eb)) (q (w 0x297404e885500ea 0x81c37740758196 0x152c2d28e7d01de 0xe142858c63092a) (w 0x123c51e40798bb6 0x228439d88ba80f7 0x18ec11b820282e7 0x389c65f8b671aa2))) (q (q (w 0x1a943028a070c8a 0xb4c33e86a282f3 0x29c625837b08c2 0x3b7451187810152) (w 0xbfc26b80811dde 0x297449084c30e26 0xc020c5c6a70196 0xcc2e886730dbe)) (q (w 0x62c0658a2308a6 0x1d403c86a71f0e 0x58c2d1850714ba 0x1ec04e8e4b0b4e) (w 0x83c7ac418b90aa 0x13542118c6513d2 0x1e40658f870316 0x392c2d38a5d00ea)))) (q (q (q (w 0x27403d85a30a0e 0x2a1203ac6a710aa 0x181471381790886 0x32c52e885500ea) (w 0x27403d8e4b0b4e 0x1c5a03acb9f147a 0x38a4537847d0d0e 0x16a203dd0e511be)) (q (w 0x3d619480cb81ea 0xadc23d88a7132d 0x13ac0ce802f01a6 0x101c2ee85a9062e) (w 0x11c1928e0906d6 0x29dc15c8c4b01ea 0x300428f86650cce 0x95c128825d0b0e))) (q (q (w 0xf5c33e847d0e56 0x1a1c2ed876321ca 0x237c3468bd71aae 0x194c03d8a8b182a) (w 0x1bf424b809d156a 0x29a207ac85500ea 0x2e3c3328a770196 0x3d483688df0732)) (q (w 0x2ad4329807b1516 0x32e42a8075013a 0x1ff44fc841312b9 0x17742ef892d0a6a) (w 0xe941cc80cb09fa 0x355c07a906d06de 0x43941eb88df0d1a 0x154c2ed90ed092e))))) (q (q (q (q (w 0x194c03d8a8b182a 0x1d437e809d156a 0x1efc112407b90aa 0x24b40b184fd0a6a) (w 0x199475f85a70b46 0xe941cc8407171e 0x43941eb865306de 0x355c2a9821300f6)) (q (w 0x1a3460a856921da 0x215437e849711be 0x32e03a809d156a 0x11f43328bfb088d) (w 0x2f5c065906d1802 0x2ad460a8d570ad2 0x1a3403d86fd092e 0x27442a807511be))) (q (q (w 0x29bc2bf871680f7 0x1a1c03d8a8b068a 0x194c46f90e5156a 0x1d642a809d00ea) (w 0x1ee4658eeb1255 0x2764ca8f691335 0x3ada065c2771019 0x3e9c87640f585a2)) (q (w 0x25b20bcc5530ab2 0x62e4b489671bee 0x25720cdc6fd1829 0x18c20cec8a907b6) (w 0x173425a41bf8456 0x66c545420d8d0e 0x8961178238842b 0x359212ec45519f9)))) (q (q (q (w 0x1ea43c342838b7e 0xccc01e80fd089a 0x1e240a6814f0a2e 0x6cc663879901ca) (w 0x1e240a7403d8aba 0x6cc01e8799003e 0xdf42ae81111c02 0x3961a38d58807b)) (q (w 0x1b2c36684cf0ce9 0x176c79540fd8ec6 0x41545da428f8012 0x308413a825e85ff) (w 0x1b6c29a425f8d52 0x2a2a18bcabb154e 0x2b5c0cd80c3068a 0x181407b40c3a1ca))) (q (q (w 0x140c2b5854a8653 0x310c46743458bb6 0x11cc2ff43a5925e 0x176c4ad896f14da) (w 0x6546ef43e192c2 0x36d44f7844687c7 0x2043c9893e87df 0x8c02a878e87ff)) (q (w 0x6bc06a8357061a 0x1e7c3c687c914ce 0x1bcc687871f107a 0x17c426287ff12de) (w 0x4442b288e912b2 0xd5c18683fe8817 0x4443cf87c914ce 0x216c7258bc2861b)))))) (q (q (q (q (q (w 0x29442ee848f1c62 0x18f4205896912ba 0x17b439184c50b5a 0xc34407883d0be2) (w 0x24944b68565053e 0x3802186c87f1612 0x257436c8e310102 0xffe262883d169e)) (q (w 0x224205c46f0a35 0x53c0a683570046 0x1e343e48a67035e 0x17b424c83ff0f3e) (w 0x23a44ac89630be2 0x20c2011c1110aca 0xd545a786f521f2 0x1f245008a6701aa))) (q (q (w 0x203c403879f0f1a 0x4441868c4b0046 0x21fc2b288e912b2 0x8e584892512da) (w 0xc36091812d11d5 0x29b21ffc26f0105 0x2b1481b8c130c6e 0x39e41ad8fe90e82)) (q (w 0x1b41ea81a31af6 0x17c4ad89650722 0x19c01885e30276 0x19c475406d94b2) (w 0xa647908d71162a 0x3fa413783d11642 0x34520d1c31512ca 0x179c7a581f50cfa)))) (q (q (q (w 0x11ec2238a5f07c2 0x3254604827312d2 0x25b443f873912de 0x25940d18399072e) (w 0x17c4b585e312b6 0x3bf4625836b06da 0x4ec6ba8f3110b6 0xa646b841a394b2)) (q (w 0x194033806d18ee 0x68c09d805f14b2 0xc841ff83d480cb 0xc403288eb1306) (w 0x19652c89650346 0x2bb4288817f110d 0x1a94785406d92ba 0x287c0b185188347))) (q (q (w 0x2484262855313de 0x24945fa8074862b 0x279462c818b04c2 0x20243bf879f1662) (w 0x17bc4b4847b101e 0x169c28c85ad0786 0x2484262885b091e 0x258418a89db12be)) (q (w 0x25944ad85dd0e26 0x16b480181f08317 0x200c4b685ef00ea 0x6c450f87950ab2) (w 0x276c4af818b02c6 0x258462584c5062a 0x1c4c05480971242 0x2594040848f0bba))))) (q (q (q (q (w 0x68c03688c712b6 0x335a019c0310066 0x257204bc5db0a16 0x5d447540338066) (w 0x295c711417580c6 0xc56443895c83e3 0x2ada1adc03302ea 0x1d431b436d8102)) (q (w 0x112455b89250096 0x2440518c4b0316 0x3d8c2e0896112ba 0xd6c27e851111d6) (w 0x231c019808102ea 0x29b20bac61900da 0x1cec29980751cb2 0x24fc8a687990ff2))) (q (q (w 0x112455b89250096 0x2440518c4b0316 0x186403688c70102 0x16ac27e81751146) (w 0x2464ae80670b4e 0x24447585110629 0x7044b640918066 0x24fc39d807514da)) (q (w 0x45343ca88030b5a 0x61c49f895d145a 0x24403188eb0a22 0xcc04081751146) (w 0x24689c806d118e 0x2c0477a868f1dc5 0xc9c15a822b127e 0x1bbc78480b50686)))) (q (q (q (w 0x14441948887184a 0x1a943028b6d11d6 0xcc298809112ce 0xca4270409180da) (w 0x2db474388eb01e2 0xcc4b286a50c0a 0x28b2051c09112be 0x3a0c39d89ef1bb2)) (q (w 0x61c077893f180e 0x256c4b2806311d6 0x257c28585db0066 0xf820bac0a30122) (w 0x1cec4b68b091dc2 0x1bac49f80750de2 0x42140f8865b10fe 0x2d4475830d1cfa))) (q (q (w 0x19c2d684ab088e 0x2c742d28bcb110e 0x142c051817509c2 0x1b4048895f0bb6) (w 0xce019895b12ca 0x3942036c6530185 0x30fc7c0409187ce 0x1bf42b080911086)) (q (w 0x19cc51c867a8147 0x39145fc8446816b 0x127c25385a28187 0x5d6842850b09e6) (w 0x62e435808711ad 0x105c20982c30539 0x1c8c1b1883c83e3 0xad626287dc853b)))))))) (q (q (q (q (q (q (q (w 0x384a186c2d11015 0xa7218ac6a70bba 0x32da14ec3830aba 0x1a9c74d43299182) (w 0x221a1b1c20706b7 0x39a1c8c0f301de 0x84c5e643c38892 0xdb6224836c87c3)) (q (w 0x42ca1f3c84518c5 0x3ea21ffceb3046e 0x44aa206c63304b6 0x108e3fe8abb13f2) (w 0x7ca229c60b0ce9 0x11120f9cfeb1fce 0x1ab46fc44459482 0x17d4048860688c3))) (q (q (w 0x1aa427682e9167e 0x28644da446584ea 0x2362237c92f1112 0x9d43548453205e) (w 0x11f62ac8d0e88a7 0x2a1a253c5d50005 0x3af44cc44ab898a 0x12ce3508dec895b)) (q (w 0x35b225ac4430e21 0x11c13a87f102a6 0x126e24d8684899f 0x388a269c6690ebd) (w 0xbc3d244eb9cfa 0xdf41ab402f806a 0x31e2ae80c689db 0x3a12279d0d116f5)))) (q (q (q (w 0x16643af45038bb6 0x13e65b984f88a2f 0x5ba28cc39b06cd 0x19247ea416f80aa) (w 0xb943b181810fa6 0xa6e297829a8303 0x146e119823509e1 0x130a292c3ed1ff9)) (q (w 0x1aa4247845b0152 0x53c05e85f08153 0x130e1499020817b 0x1960238f0100c9) (w 0xae481a84c30799 0x2572261c6ad046a 0x1ab44ad83210dae 0xc860238275046a))) (q (q (w 0x3bc6758b6711d5 0xc843dc8e230986 0xc86356804704ea 0x367a031c0631d19) (w 0xe3456790e30a8e 0x44241818ef50d86 0xae43dc80470cee 0x1ab481a8f11046a)) (q (w 0x23ac5868067011e 0x19e0238b0d1dfa 0x3cc44380c5015d 0x18c033800f0262) (w 0x1ab411a8b0d0572 0x702031c7b9008e 0x16b42ea8961142a 0x19c44b685a90b56))))) (q (q (q (q (w 0x1ab44438f09208e 0x257c135810d206a 0x3bc0798235194e 0x9dc82688c711d6) (w 0x11c3dc806312b6 0x30942a240678102 0xafc12988ef068e 0x9dc47580f300ce)) (q (w 0x8d44b2806304d6 0x1ee402383210d5a 0x68c2a24063a06a 0x11c3dc8063006e) (w 0x9a2031c321046a 0x268c15c8f4f04b6 0x19e3568235008e 0x95c8a18b491de9))) (q (q (w 0xe4c302831900ce 0x18c11a804712ca 0x11c48983210a8a 0x19e352910280c7) (w 0x1d7a134c541035d 0x11641d84303878a 0x14c458a8c8f0162 0x18143ef8e548643)) (q (w 0x68e0d184ac88b3 0x12b2261cb8f0959 0x200c558452b9d0e 0x398c2eb4533904a) (w 0x2b54041824d0792 0x1b8c5d7408387da 0x2804390453b8b2e 0x312455987990c36)))) (q (q (q (w 0x25fc37888c9035a 0x378c2b080810372 0xdbc04183c9057e 0x4c42089870856) (w 0x10c4217838b001a 0x2b344418115002e 0x43b41f684210e82 0x58c02385251252)) (q (w 0x3c4404888428a83 0x38dc4644545879a 0x2b7c04083051c02 0x15140418541057e) (w 0x2b543a08acd1106 0x10b41f6842106de 0x149421780471252 0xc1462188c88107))) (q (q (w 0x2f941e681cf02c6 0xdbc1088267166e 0x25ca15fc0471252 0xe2c15f80830d5e) (w 0x10842928431085e 0x20e1f68ad521da 0xb6c2eb82750121 0x1fc2041c08305c2)) (q (w 0x133a048c431085a 0x104410242bf87da 0x181c04882750206 0xfb40c48e428207) (w 0xe2e2a98a1e85b7 0x24bc4d8890718fd 0x3724467438b8716 0x154c1c5884f11ae)))))) (q (q (q (q (q (w 0x16fc0f682b702c2 0x1e9404081b90056 0xb6c102802f046e 0x24415f86070206) (w 0x6641e68e5d0682 0x19f4721827502c6 0x11c8769079175e 0xb9c161808307da)) (q (w 0xba417085d7083e 0x40e17085d71f12 0x108402382751cd9 0x40e1f680830206) (w 0x20c0818267021d 0x9bc0874083808e 0x1bf47b74103808e 0xfb40238a6b0516))) (q (q (w 0x43945178f6e8373 0x8441f6804715a6 0x20c0f485bf04cf 0x2cdc75242bf8206) (w 0x11c0f382bf0e4e 0x24ec62188da857f 0x6c216dc3a50ac6 0x310c3cf82e79222)) (q (w 0x1c7c55f8a25107a 0xb6c2ac85ad141e 0xc146c842db874a 0x20c1f690ed05b6) (w 0xdbc0f181cf057e 0x17e216dc047074e 0x24bc43188cf010e 0xc1456985ad0ac6)))) (q (q (q (w 0x58c6838adf0522 0x312c15f90ed05b6 0xdbc0f181cf0106 0x310c1734291808e) (w 0xb9e6e488d685b7 0x1e7c16d9031109e 0xe940e08559101e 0x16b41828bf702c6)) (q (w 0x36942b08a6b0cfa 0xa443789079175e 0xafc08183ed21da 0x73c04180471896) (w 0x2742148c36f03c6 0x98484089e51202 0x1de43da83cd210e 0x309c3cc879b060a))) (q (q (w 0x21bc08e80870366 0xe9c148893b11b6 0xc1f690ed06de 0x20c0238c4b057e) (w 0x19e2148c1e3039e 0x2b4c3ad8e0d0dc2 0x3db4145829505b7 0x40c1f6829115b6)) (q (w 0x6646ce81ec8523 0x3db411d82ed04ce 0x6e45fb82bf0106 0x6e61f681030522) (w 0x85c1d786fd1b81 0x40c14881b90422 0x199c0514103808e 0x11c79f90f1171e))))) (q (q (q (q (w 0x1c9c08183ed15aa 0xbcc2df90748147 0x6e608185d71f02 0x7a40ae423b8e16) (w 0x84c19e8f6d145e 0x8ec83c80830372 0x3a408241b98e4e 0xe7c1a741058a5a)) (q (w 0x1cdc2fd81ec84cf 0x3e04129825705e6 0x66408282670bae 0xfb411d81b9079e) (w 0xfb461641058206 0x34243348e368333 0xfb483c80471ada 0x3db40e98a2e8373))) (q (q (w 0x6640dc8213067a 0x3ce20dcc72720f2 0x5c00788870bbe 0x39ac68483c90012) (w 0x1c2c6b681d3185a 0xfb402381050372 0x7b2082c0a30106 0x664696817b0baa)) (q (w 0x1c2456983cf0cd2 0x28c0238d6d175e 0x175c7c082f307da 0x66608181051ace) (w 0x66468483c91b85 0x4145698d671ada 0x4161f680470146 0x2b4c6b786631865)))) (q (q (q (w 0x309a0ccc047175e 0x21a20dccd771682 0x212c4378bc9066a 0x223a0c5c18b010e) (w 0x6e4840822306fa 0x23520dcc18b14e6 0x230c46b88db0a3a 0x1de454e423b90ea)) (q (w 0x28d43cc84210446 0x62c0dc81b30586 0x36120c5c0470476 0x2cc438d86bb0de2) (w 0xb4c3cc879b1402 0x24dc49a81b30c7e 0x191c488893b10ae 0x312c496823b0316))) (q (q (w 0x20c1f690ed03ae 0x445a0c5c047020a 0x314c3cc82610ef2 0x62a0dcc2230366) (w 0xcd20c5c1e91d8a 0x26544cd888520c2 0x177411dc9971256 0x1a9c11d4253808e)) (q (w 0x312c12987651896 0x20c082804721da 0x26c431f846e8477 0x94e4da8eb9135e) (w 0x92410280f9110d 0x6146168ba707e6 0x1a8409740f98bca 0x24b4133c885025f))))))) (q (q (q (q (q (q (w 0x24aa148c0470476 0xfb4148811501f2 0x11c496810d21da 0x1e0c01f881e81f3) (w 0x21c683876b04c2 0x2acc0dc816300aa 0x7c4c7812f119e 0x14dc29a80d908da)) (q (w 0x1e2c3fd814d029e 0xd5c3e287c70f6a 0x25dc497888906fa 0x26d475c89af11f2) (w 0x2ccc11d8c4b07da 0x11c876818b020a 0x8ea01fc0f90106 0x36dc2eb40d98966))) (q (q (w 0xbe425e842104b6 0x16d42f6429187da 0x2acc3e3816714fe 0x22c454864106ae) (w 0x6e40ef8a1906fa 0x266c4b888f31322 0x232c8308861132a 0x2ccc62583ed01b2)) (q (w 0x11c876818b020a 0x59e01f80f90106 0x1e2c53f80bd0559 0xd5c3e287c70f6a) (w 0x88c0dc872906fa 0x53c05c85f0817b 0xd5c3e3878b14fe 0x2f4043872906fa)))) (q (q (q (w 0xf458740b98446 0x2e446a89cb010e 0x59c05b81ed031a 0x8ec625810307da) (w 0x43b40c581051666 0xf601f80f90106 0x2de4e5837d18b5 0x2e61be812f1335)) (q (w 0x17b438f85ad0b9d 0x29fc41b812f1336 0x2e41ab87c7154e 0x2ccc11d8c4b0446) (w 0x3e4041818b020a 0xfb405b803d007e 0x62c0828b330476 0x8ec133803d807e))) (q (q (w 0x2214148884a807f 0xfc43a81b9010e 0x40c1f6803d111e 0x3e4041823b1896) (w 0xf406c892a807b 0x24ac6f9803d808e 0x23b446d403f808e 0xf3c0b18c7f10ea)) (q (w 0x1e7c3e48355060a 0x18d422485370ffa 0x12b47368d8d0cce 0x93412d86a50726) (w 0xfb4179842106de 0x29fc2f940b7808e 0xd5c55987c710ea 0x2e410f840c8173))))) (q (q (q (q (w 0x58c5d786670b5a 0x2d141a38f0f1cce 0x7a42eb81d306de 0x19a40a940b98d4a) (w 0x221450c899a817b 0x1a943338d03043e 0xf442c98dce81b3 0x332405e848501b2)) (q (w 0x2e47b680d1018a 0x18f42eb8e9707da 0x24b405b865d08ea 0xfc0f481d31666) (w 0x43b40818105007a 0x2c1c66440bd808e 0x175c05e875b0686 0x74c599892d016e))) (q (q (w 0x11c876803f03d2 0xf41f68103020a 0x2ae42248566817b 0x28c41a183cf02c6) (w 0x2b548768ad30eb6 0x199c6a140d987da 0x1a9404180471a0e 0xec103863481f3)) (q (w 0x1de436e8359043e 0x2ae43cc84491836 0x58c0c48187035e 0xfc87680d901f2) (w 0x1a9425685891666 0x40c08285d71d2e 0x3140a180bd007a 0x2e47b680cf01a2)))) (q (q (q (w 0xfc599892d016e 0x11c8768105007a 0x2f60f481d30206 0x34405e8e311195) (w 0x2dc05c8f6d018a 0x7a40e98b33125a 0x43b4082803d007e 0x108205cc103008e)) (q (w 0x175c05c82f91b6e 0x74c599892d016e 0x40c1f690ed03d2 0xfc01e8047020a) (w 0x1754664803c807f 0x388466081ec816f 0x2dc01f803d020a 0xf40418eb0807b))) (q (q (w 0x154c50f82e6807f 0x218438184470902 0x13dc773898f0dce 0x1a9c32f868d056e) (w 0x58c56a867d1896 0x233c25d85ae816f 0xb6a05cc8d511ae 0xfc0e782c3016e)) (q (w 0x14ec17e825504ae 0x45740238d6d079a 0x79c0f18f6d0106 0xf41f68103106a) (w 0x47404381ba816f 0x2f64978eb910c6 0x244404383891891 0x271c2998bc8819f)))))) (q (q (q (q (q (w 0x1e6c3ca87b5055a 0x2e405e80cf0362 0x3db41618c4b008e 0x265c29988608173) (w 0x232c0d88795131e 0x112405c86ab1dce 0x43b46b680a3016e 0x79c16180471896)) (q (w 0x457401f8163039e 0xfb40f182fd04ae 0xf441a8f6d0106 0x12ec2f540a38206) (w 0x39d42d68a65101e 0x2b4c15b8ee7131e 0x28c13086630d4e 0x312c87682fd04ae))) (q (q (w 0x79c7b682c30106 0x40c41a81cf03c6 0x28e01f8163007a 0x21c26885ad1511) (w 0x232442f85a3023a 0x10b4494898112f2 0xfc34e80a3085e 0x11c62590ed02c6)) (q (w 0x2dc40e781e303ce 0x14ca01fc03d0106 0x1f0a051c9e51416 0x35dc77386ab1792) (w 0x24ba05bc857023a 0x35e408e89370146 0x2352051c047016e 0xaac40f8ee70d56)))) (q (q (q (w 0x235c46785331416 0x11c05188c3109e 0x9841618c4b0eca 0x28e56f83051a0e) (w 0x28c4e783431efd 0x2dc401f8d0715be 0x3db40f381e3039e 0x20c081803d106a)) (q (w 0xf687683ed15aa 0xfe2f18e830385 0x437a041c6171ec9 0x1bbc25640a38b7e) (w 0x2e63698ef2816f 0x33e2ea85bf1549 0x25fa068c1d71185 0x29dc25640d99762))) (q (q (w 0x2cac2b48e3a81f3 0x4162b48dfc8207 0x12b2097cebd1335 0x3af44ae4143851e) (w 0x59e3b18a9682a7 0x62e67087071849 0x12b20c6c2df1f91 0x1a3408241bb9602)) (q (w 0xe7c10d8505007a 0x1ce44ce821b80ea 0x267211dc4ad12e6 0x12b4712873918b6) (w 0x2ea42128284849b 0x22141be824c84ab 0x75c495898f0542 0x45744cd841d039e))))) (q (q (q (q (w 0x8ec023829f1dce 0x18fc3e486d4849b 0x3324830899506ae 0x954712803d0bb6) (w 0xa84442811106fa 0x12b44cb88cb1336 0x263c023892b008e 0x74c0ef81e903c6)) (q (w 0x8ee12682f90476 0x12b2126c50b0959 0xc7425642558632 0x96e18f84ac84af) (w 0x12b2133c7010959 0x1ba4256428f8e0a 0xa5637384ac8523 0x12b2150c6eb0959))) (q (q (w 0x295c25642bf8c0a 0xb6e37284ac85a7 0xcaa173c6df0959 0x1bf425642f98da6) (w 0xc6638184ac85fb 0x144a18ec5070959 0x1444256431f8da6 0xcd628784ac8657)) (q (w 0x12b21a7c6e30959 0x1bfc25643238646 0xc9e19384ac8713 0x12b2192c3250959) (w 0x2c74256438b908e 0xe963698b98873f 0x2e1a1d7c6d30c0d 0x307c25643c98da6)))) (q (q (q (w 0x103664084ac87e7 0x12b2208c6d319a9 0x23fc256441d91fa 0x10be65484ac883f) (w 0x12b2236c9db0959 0x1b4c696446f9b36 0x121652284ac88eb 0x12b225dc6d31ae5)) (q (w 0x1b4c69744bd9bba 0x141e3698d38899f 0x12b2285ce3f0959 0x1bb4256450f9bf6) (w 0x144e74584ac8a23 0x12b228ece890959 0x3b3c25640b38166 0x14b672b84ac8a4b))) (q (q (w 0x12b2299c6d31af5 0x1b4c79b453b9bce 0x15163698ef08a83 0x12b22a3ce730959) (w 0x374c25645619f4e 0x15ae7f184ac8acf 0x12b22b9c6d31fb9 0x3cfc256457da02a)) (q (w 0x162667484ac8aff 0x12b22dad09b0959 0x368c25645cda13e 0x179674084ac8b9f) (w 0x12b22f5d04b0959 0x364c25645f395fa 0x17ee84284ac8bf3 0x12b2270c4e10959))))))))) (q (q (q (q (q (q (q (q (w 0x1b4c6b846059a4e 0x182e84184ac8c0f 0x12b230bcad70959 0x32442564633a226) (w 0x18ee87884ac8c6b 0x35b2320ce270959 0x439c25646478da6 0x196e8ad84ac8cb3)) (q (w 0x28ca33dcb6b0959 0x309425646818da6 0x1a4636989528d0b 0x3d42213c4270959) (w 0x2fcc256469b8da6 0x157e369855e8d43 0x1f420cac6d30329 0x1b4c47b46a38da6))) (q (q (w 0x3de07b84ac8d57 0x344a1c2c3850959 0x148425646c38da6 0x1b1638e84ac8a43) (w 0x12b236bca7d0959 0x125c25646db97ea 0x1b7e3698e6a892f 0x12b2370cb890959)) (q (w 0xcfc25643938726 0xf2e36983ca867f 0x12b2026c6d30099 0x41c256404b8096) (w 0x1de03b84ac820f 0x12b202fc05f0959 0x1b4c68b406980d2 0x138e36984e28dc7)))) (q (q (q (w 0x12b229fc53f0959 0xcb4256415782ae 0x43e369810e865b 0x1c32372cddb0959) (w 0x194c25646e78da6 0x85610a84ac8ca7 0x12b203cc0790959 0x1b04256420d841a)) (q (w 0x1ba64fe84ac8d83 0x12b20cdc19b0959 0x1894256417982f2 0x1b1e36384ac8c4b) (w 0x12b2375c6d31309 0x30c25646998d32 0xce01984ac8187 0x12b229ec53d0959))) (q (q (w 0x375c256406d80da 0x1bbe60384ac8ddb 0x12b21a2c3450959 0x1b4c684417582ea) (w 0xf9e1f384ac8de7 0x12b21f1c6d307c5 0x19c2564097812e 0x116622c84ac80cf)) (q (w 0x12b20ccc6d30331 0x419425646f59c0a 0x5460a884ac8dfb 0x8ea0c5c18b0959) (w 0x34a442d423b8da6 0x13e634e84f8895b 0x150a369ca4d12a1 0x1bdc49b454385d2))))) (q (q (q (q (w 0x1bfe2f18f2c8def 0x14a40cf83490215 0xcd42a580fb02b6 0x178c09983270a76) (w 0x5fc286850881f7 0x56e56081b48217 0x24f20cfc2130995 0x27bc49541b58e72)) (q (w 0x6d44948933158a 0x132e1f7892a866b 0x24f4494893315ea 0x176c25d45098e72) (w 0x24cc49485690a53 0x377c37b453b836a 0xd1c3468f6d0586 0x2b4c37883c90cfa))) (q (q (w 0x24cc39c893d175e 0xf2649d85531252 0x21ec5018ddf126d 0x154c49489331412) (w 0x24aa2f1c9251276 0x178c21d844115a2 0xebc1e48739127a 0x312c29d8d69126a)) (q (w 0x24a449983350a12 0x171c23a43359db2 0xcd426584410912 0xcd689689331252) (w 0xf260e881d71611 0x24aa0dac3350369 0x63c46143359d7a 0x123c5168ebf09fa)))) (q (q (q (w 0x24ec0f089251612 0x16842e090ed10f6 0x43620f0c5c11042 0x2a6480185010906) (w 0x11cc03c443b8b82 0x10ec49485a11db2 0x78449489330b82 0x123c49541e18bb2)) (q (w 0x1d40ee81e08877 0x170441041e19256 0x78649581e10bb2 0x1b22220c2bf08a5) (w 0x158a23ac60b0bf6 0x2b2c4fd448388aa 0x24844cd848312c2 0xa1a241c69d19b6))) (q (q (w 0x266c4c785631d32 0x11d4876848309aa 0xb7c149875b0de2 0xd4434e8cdd05de) (w 0x16fc2d68695085e 0x1a5474e8219158a 0xa4c34e84c0850f 0x6ec34a82870ebe)) (q (w 0x1a54143875f051a 0x193c6ff86d08377 0x171c24b8293199e 0x6ec32982fd0afe) (w 0x1d20ddc6950432 0xa1e0dd83af095e 0x278416f8e991671 0xa1c34f8cb31ee2)))))) (q (q (q (q (q (w 0x2b14327821106a2 0x16fc34a82191d3a 0x4492143c1bb0d36 0x2afc03a447582c6) (w 0x3b042af4287850e 0xa1c2b983f5075e 0x177c87144838376 0x5845848154895f)) (q (w 0x3d9c56190ed18b2 0x15242778081009e 0x3f425782bb1cca 0x8441a88217075a) (w 0x10141fa83d70d36 0x18a431383e301b6 0x1bc4365828d0cea 0x65422385230a5e))) (q (q (w 0x1a5451884f319ba 0xa4c10c84830d3e 0x13e0dd82870ae6 0x1d9424984a702a9) (w 0xfd41eb84ef023a 0x1bc406d84db080a 0x1a7c34a8a3109e6 0x15cc14982190906)) (q (w 0x6ec34d804f050e 0x120c34f90ed1f5a 0x36e2ed8548809f 0x13c1a8873d02f9) (w 0x13cc223852301b6 0x19d451883e30c4e 0x120c34f8cdd0d96 0x15cc1fa8293051a)))) (q (q (q (w 0x6ec34d8287032a 0x3d6a027c6950432 0x3f678c8f7f22a6 0x1a0c08480ed016d) (w 0x1dea076c52f069a 0x159a084d08d05a2 0x187450886010de2 0x11b42908449126a)) (q (w 0x346c49b84cb1266 0x2b142e185c7049a 0x200c40a89291266 0x16b42f688071402) (w 0x3c427041559276 0x6ee289852b01ee 0x16f46cc83031795 0x176c2b78bcf081a))) (q (q (w 0x866285852b049a 0xf141c28c6b0ebd 0x24cc0dd85a50a56 0x343a143c24d0bb6) (w 0x230c143893d1a16 0x169422f889f02c6 0x176c2a8810d1532 0x8644978553049a)) (q (w 0x24a449981bb08da 0x158467888e2850f 0x176c4948bcb0ad2 0x6ec2958327049a) (w 0x2f4c495428d9266 0x1e5446181af021a 0x154c2f68803030a 0x58c0c4852d0ac2))))) (q (q (q (q (w 0x6ec126840d051a 0xaee20e85ad1266 0x171c4078d05178d 0x86449782bb0bda) (w 0x14b446185610aa6 0x176c4948189030a 0x16b449981bb049a 0x15842a981548433)) (q (w 0x10342df892f0bb6 0x556126841d051a 0x55447185eb1c19 0x159c1cf828d0616) (w 0x24cc0dd852b064e 0x5540b1821882ab 0x14b422d892a82ab 0x5542d282870312))) (q (q (w 0x9342ed89330376 0x86621d838482ab 0x81c08681331d8d 0x5542cc849109c2) (w 0x24bc2f6880f0f3e 0x154c49489331782 0x20449582190b5a 0x5fc4614287812e)) (q (w 0x58c61d81b1040e 0x20404b8287073e 0x27840aa85db0676 0x24bc2f6880f0f3e) (w 0x154c49489331782 0x1a9c49582190b5a 0x347446140979256 0x238c7308183098a)))) (q (q (q (w 0x221c1c886a702c6 0x24a42878bdd125e 0x8642d6824d1266 0x25c377810d0ac2) (w 0x3aba04bc92b0bb6 0x3620aac43f0c26 0x3663b184350cba 0x263a0aac61102a9)) (q (w 0x382403142199676 0x21241a381f2850f 0x7ce17282df1072 0xe641c790470c85) (w 0x73c0a2415582aa 0xa368708c4a828b 0x5fe0bf818311cd 0xaee1f283df12dd))) (q (q (w 0x2ba2132c28104c9 0x123c65043038bbe 0xc2e4c986150c22 0xc9e00680170281) (w 0x1c8a19dc20306c5 0x27621a6c535157a 0xf9449f43639356 0x8c46342bb8576)) (q (w 0xe4618584468047 0x2b121d6c30b1411 0xc2c26c43c58616 0xf8e1858bce87bf) (w 0x2f5a1f2c30b09d1 0xc2c00844058616 0x2e185800a8023 0x15a2206c30b199d))))))) (q (q (q (q (q (q (w 0xc2c6ef441d8616 0x10fe185846e8877 0x1712223c30b13c1 0xc2c283445b8616) (w 0x11be1858d5688db 0x210a241c30b19bd 0xc2c29244918616 0x12be1858bd48927)) (q (w 0x1392265c30b1701 0xc2c7c244d58616 0x136e1858f2489b3 0x3fa2272c30b18b9) (w 0xc2c80b44e98616 0x141e1858bc689df 0x423a284c30b206d 0xc2c2f9450b8616))) (q (q (w 0x138618584e08a27 0x23ba290c30b1bc9 0xc2c79e45238616 0x109e18584268a4b) (w 0x128224ec30b0939 0xc2c5ee44a18616 0x137618584dc8a57 0x139a296c30b1945)) (q (w 0xc2c65644e78616 0x876185821c8a5f 0x110a26bc30b09ad 0xc2c00a44438616) (w 0x14ee1858ad0802b 0x138a2a4c30b1fd5 0xc2c2e844e38616 0xace18582b28abf)))) (q (q (q (w 0x85217fc30b05fd 0xc2c3e642158616 0x30e18580c28ad3 0x11922b9c30b21b1) (w 0xc2c25a44658616 0x13ce18584f2896b 0x62a1f7c30b07dd 0xc2c27c418b8616)) (q (w 0x1166185845889f3 0x42a082c30b0209 0xc2c0dd410b8616 0x16661858bc08377) (w 0x13b20f9c30b03e5 0x4745c1430b822a 0x534205814e89db 0xa8c20b440b8932))) (q (q (w 0xddc205878b0fb6 0x264447980890116 0x299c0d7895d12e2 0x17c455387950222) (w 0x176c79142a38bda 0xe3c27782388817 0xf5c891438f842e 0x396c7ea83fc8933)) (q (w 0x13e21fec69f0c92 0x105c89182c307ae 0x352c06144ef86f2 0x3af44b845bd857e) (w 0x68e11881a28b83 0x123c26589ef0a1d 0x15247d4450f849a 0x18ec3028f1b0bee))))) (q (q (q (q (w 0xafc356844104ea 0x16fc68f84d88883 0x340226cc43d0baa 0x1a2c88345c58bbe) (w 0x11662de84588ba3 0x24404681870401 0x2322dec2330092 0x1d92046c0491e92)) (q (w 0x3c6c046802f0a5e 0x1aa413a86b108a6 0x23630c83af1c36 0x2a2f1c4e70d99) (w 0x30744c6422d845a 0x1ac4a845eb910a 0x10541af805280d7 0xdbc3ea836506d6))) (q (q (w 0xb0c0d889a10f2a 0x9d43d282b90102 0x8d458b829f00c6 0x23403540538d52) (w 0x18e20d8ebd0e7a 0xe441e281770a41 0x240487a840b0302 0x3af40c68687032a)) (q (w 0x1ae3548235162e 0x5de39c8ebd1339 0xa142f686d90f81 0x2d0a0c0c37d0222) (w 0x24c0e141958d4e 0x70e0c281390127 0x386a1afc5db1da9 0x2ba41af817f0d46)))) (q (q (q (w 0xd962ed80810e7a 0x2ba42ed80a91c35 0xd7c0bf83650bb6 0x2042ed873d15d2) (w 0x5fe2ca85068153 0x123c25a8bbd075d 0x102c040873d128a 0x1a0420e80a486bf)) (q (w 0x19840cc8d870eb2 0x176c3b2817f0cde 0x1224216835f02ee 0x8ec2eb417f891e) (w 0x3b9c06981ef05e6 0xeba03fc07f0102 0x1e9474787f1046e 0x132a069c6a90122))) (q (q (w 0x1fa11bc3910a02 0x12041f1841d0a8a 0x3a9c20c84570086 0x8dc773800d14be) (w 0x2a400681950976 0x2045c280d31896 0x5dc1af817f1696 0x68450b40a98bb6)) (q (w 0x2a410388f50d4e 0x176c1af817f170a 0x15940c040a98102 0x231444985ad096e) (w 0x48c2d280a31db2 0x143407781350266 0x1cf403a877d11ce 0xf52069c1770bb6)))))) (q (q (q (q (q (w 0x3d2473e8b850cde 0x3484353897311ea 0x34e05485db01a6 0xd6409acae11a55) (w 0x5fe46b88d50446 0x265c830813521d5 0x1dfc3e4817f1a3a 0x1fc26285ef101e)) (q (w 0x169c2d685bf131e 0x984137866f1696 0xb4004810d0dc6 0xbc625892b025a) (w 0x20401b8b690272 0x1a7405480d3027a 0x5dc2ed84bb0d4a 0x1fc2238f4c826b))) (q (q (w 0x1d7c03fc5bf0b2e 0x241378663078e 0xb409c813d001a 0x20401b8b69025a) (w 0x2a4069802f1896 0x5ec0bb85db0976 0x5ec03f417f826a 0x17fc28084d480ff)) (q (w 0x6640f7847301b6 0x5ec0bf810f00fe 0x5dc2ed84bb026a 0xb409e800d0012) (w 0xbc6258ee7025a 0x34c01b8b690272 0x386c69080810152 0x2a4069803716d2)))) (q (q (q (w 0x351c303402d8102 0xd7c13c818919ea 0x5dc2ed802d092a 0x3c7c71c821c805b) (w 0xbe3548275172e 0x18ba01bc2110bf9 0x31641ac908700aa 0x17043cf87c918fe)) (q (w 0x2a63b18f4480ff 0x18e2069c76315e1 0x1d8c1cc822f122e 0x10e42c340db8c9a) (w 0xbd46778b2f091a 0xc1407c410f8ec6 0x2a9c29a835509fa 0xafc64540f99576))) (q (q (w 0xe2c60c8734826b 0x8443b180a904ea 0x60615f854682ff 0x93403c814707c5) (w 0xe4c5a6829080f3 0xd5c182821f057e 0x51e3bc8a0106aa 0x8b20ccc4490c41)) (q (w 0x19a420841a1871e 0x8de1fa83d0845b 0x62e0c5828f0d09 0xa4c2cf8e4300e9) (w 0xc3b180372212 0xbac057423b8bce 0x2c27280111f72 0x5fc13a821d1fce))))) (q (q (q (q (w 0x1d4008c2150ec6 0xc37e85dd0476 0x5fe2a985df0bce 0xc941c883890541) (w 0x8045928cdd075e 0x12242cd82350466 0x17447ae818d05be 0x1a2c518821114c6)) (q (w 0x1754849418d8ec6 0x9ac78e85f48467 0xcac14a80b70106 0x1247d480af0402) (w 0x186415f83ff01b2 0x20e2ef85dd0ec6 0x24ac06cc04712b9 0x28a46fa811d05b2))) (q (q (w 0x266c4cb85590c7e 0x43b44ca8ecd10c2 0x175415b85df0bb6 0x20a11dc60f0bba) (w 0x177411d82bf037e 0x8cc2ea80030bb6 0x8ee2ee8e1a837f 0x54482e41bf837e)) (q (w 0x24ac82a8e1b031a 0x43b40c6c10d023a 0x183c2ea80030bb6 0x334c82e42918bba) (w 0xa5676082939986 0x1134000873d09fd 0x1fcc3f782950c32 0x16b42d884330f4e)))) (q (q (q (w 0x200c29a87670382 0x2ae43cc87950ff2 0x13242668291035e 0x6fc2ea8003098a) (w 0x22a44a2860f1322 0x156443085df1d9a 0x43b411985dd1336 0x28a2000c5c10bb6)) (q (w 0x266c2ac8001031a 0x17740df860f1d9a 0xc2ef85db21da 0x603a82330baa) (w 0x6362ef85d503da 0x48c2bb85db15d5 0x2040b1802e837f 0x19020e0cc5918fe))) (q (q (w 0x265a119ccc90b3e 0x78c0c642919d7a 0xb7e14f8bec852b 0x265a1aac48f0995) (w 0xdb4490435f8bba 0x88c18543658ad2 0x55e0ab876486db 0x1dca1c5c1230a95)) (q (w 0x17043ba438f8b82 0x102e2e0867e8727 0x4222208c5c10b15 0x170485644338b82) (w 0x111e2e090f88873 0x1e3a0fec5c103f9 0x170445f444d8b82 0x9e2e08026891b)))))))) (q (q (q (q (q (q (w 0x132a134c5c104d1 0x177453a44bb8912 0x13362ed86ee8993 0x592143c047050d) (w 0x33c26c41658d52 0x13662ed8b84819f 0x15ca239c59908e5 0x1aa401b44e58bb2)) (q (w 0x13fe023888a806f 0x5d21ffc6ad07fd 0x1aa406541758bb6 0x141e5db852a8197) (w 0x1486325858d11b5 0x2f662580bd119d 0xd961b284ab18b1 0x1d0a187c30f06b1))) (q (q (w 0x8e4596820100b6 0x16e253839b1486 0x9d41758fdb1925 0x1692253c76308a6) (w 0x18940dd44ab849a 0x15f403483668a57 0xde466640698646 0xc7e7d7831e86cf)) (q (w 0x2514465914d1151 0x14d47c185ec8ae7 0x1f543ed8abb14fe 0x14dc00f82688aef) (w 0x1e743fd814f01aa 0x44464f87c70f16 0x35400e844c803f 0x221200ec055029e)))) (q (q (q (w 0x218206ac99b06fa 0x2b204cc0990156 0x1b5c101414f9fce 0x1136375820284d3) (w 0x9a4230867b04f5 0x10b42158207089a 0x348401e42698406 0x10ae75e88f484f7)) (q (w 0x113655285cb1541 0x42a230c27719b1 0xe64112410b8266 0xcf415042258bd2) (w 0x8142a34347868e 0x305c1c84205840e 0x50a2bec5db15e6 0x83c10241238246))) (q (q (w 0x1434099854a8287 0x131453f8ed2841f 0x162e22480c68a97 0x1bc44fc84990eb9) (w 0x12662f88a0f101e 0x22122c6cd6500e9 0x1a241c845958bba 0x17e22cccaf50152)) (q (w 0x1696781859f166a 0x99c2ce8b450e61 0x62424e45b18b9e 0x16542ad90ec893b) (w 0x1ce4042455b8bb6 0x156e2ad90928b83 0xc1a09ac7630269 0x156a183c2751f12))))) (q (q (q (q (w 0x914401455b8baa 0x1602122cc0f0ac6 0x22a22c0ca010ff2 0x17ac71082450326) (w 0x1746209898f0c1e 0x386c2c087d70f32 0x156c1438c610706 0x1ce404285dd0bb6)) (q (w 0x131414986b48bb3 0x97c76985ad1896 0x263c3eb8807048a 0x17744cd83830b02) (w 0x1ce404285450ab6 0x17742ec8e1b12ba 0x44c3074245808e 0x2582122c4a3048a))) (q (q (w 0x1e642e880238046 0xf458485810fae 0x1ce4042899b1c36 0x156c12290ed125a) (w 0x9162ef85dd0bb6 0x13bc4bd854b0fb5 0x7a2a5c7630d0e 0x13f42e64581860a)) (q (w 0x20f426f8bdf0de2 0xe0c19187470ffa 0xee40c9816e89bf 0x14543cf8c1d0366) (w 0x1c7c1948285107a 0x63c27e86850de2 0x9c40b7c1130706 0x63e2ad85db050e)))) (q (q (q (w 0x63437885cb16f5 0x25ec26284e7141e 0x1d8c3438e9d085e 0x22dc360905c8327) (w 0x2042e58d7f1896 0x6cc20086b30d6a 0x1d8c089835f13fe 0x64c2ee85df031e)) (q (w 0x91463084a30706 0x17742ef88cb0ab6 0x158a0c7c0472272 0x1d2c71981938e8a) (w 0x21489e82858706 0x3184023855b031e 0x137c465418f8946 0x63c89c85df0bba))) (q (q (w 0x128c6308047048a 0xca62e588ac831f 0x201a0c7c18f2125 0xef46204401828e) (w 0x1e642248c7f01ce 0x1d8c15f814716be 0x20da0a3c37d022a 0x3f226fc83d11e2)) (q (w 0x39c2027c04f05d2 0x7207ec763057e 0x3104073401d88fa 0x1b842a38449060a) (w 0xdf408a82bf01fa 0x11f60c7912c81cf 0x25144ca84df16e9 0x17742ed816f06be)))))) (q (q (q (q (w 0x156c14280850a96 0x9141108c611196 0x177c49685dd21da 0x5be23e818f0bb6) (w 0x51c07e80d70785 0x13c27940d786fa 0x18fc4ca404f9efe 0x1bc431e804f132e)) (q (w 0x251426f8b630e46 0x17743b180d712ba 0x28f4307874106fa 0x43b42ad816f18c2) (w 0x176c2ef892d0bba 0x11f40c782450dae 0x1d0406b899a809f 0x24242c040d78bba))) (q (q (w 0x214073818118be 0xecc15f86e101ae 0x70435a8c4a81fb 0x2142a5899713fe) (w 0x88407e899b050a 0x177487682450ab6 0x63c2ed85df125a 0x35a07ec47d009e)) (q (w 0x24b487682450ab6 0x11f40c785db0bbe 0x35c073899a81af 0x177487682450ab6) (w 0x35e23e804f0bb6 0xc2a073c03d12b9 0xae43cc821f0ef2 0x1d8c13a82e90382)))) (q (q (q (w 0x29fc00e8c58828f 0x2acc3e3878b0f3a 0x23cc1be906106da 0x28045ba401d932a) (w 0x7040a38799132e 0x25744ca801d1896 0x266c1be80e7010a 0x43b42ad80fd01ae)) (q (w 0x176c2ef892d0bba 0x11f402783b3031e 0x424c2ef85dd1196 0x4084318401d8baa) (w 0x176c035823504ea 0xd9c29a404f8a8a 0x1ae50087790ff2 0x742ca40d78f32))) (q (q (w 0x4122073c075003b 0x13a42848f0501de 0x1d8c0d081550a4a 0x163207ec2250bb6) (w 0x127407e41479a6a 0x7ba07ec5dd044a 0xe4423b807104b2 0x29cc38480812036)) (q (w 0x87c7af824b049e 0xe64625823905a2 0x3d244ca905d011a 0x68407e819f132e) (w 0x2940a38f8d0876 0x6a400e897312ba 0x176c25181130bba 0x1c62e085d501ce))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1004404981955240080),(1,123160269013145),(2,3210026235790281293849),(5,98967590600839),(8,41376744880999484417522994866291982450),(10,1139547611097301186),(12,74962256289212361784475745),(14,16644825240),(15,14623272666887563845214524553887449113),(17,614085966415816501892018495552),(19,1072086299564922611997169934350),(22,14429347855),(23,102816082509966),(25,105562713768000),(27,1035927981665935533),(30,139102583791803),(31,69521167673662054769836182),(32,1121499123834839191),(34,65289410679054060817121415),(35,1581239),(36,15168037003),(37,122058341539954),(38,9187428918740993122419),(39,42041865976275373460038072995331563635),(40,4169256927622641041446),(41,8523238035801189376026),(44,1121528813870252208),(45,76171514118679727445565593),(46,8191286724913870004366),(47,842273745968218226),(48,111611974123661),(49,8855473085561743728755),(50,7932942225441410826304),(51,8523359645634908962930),(52,846779546632380530),(53,1042382087327481035551121268758),(54,1139547609688113266),(56,67404698817482183367974937),(57,569519521387309359251695526038),(58,2039994),(59,56524034345510701504708722),(60,1013430876867412082),(61,103370758455351162278961234),(63,8782565635006407006921443971874822),(65,614090803558125655089707352178),(66,16913260668),(72,13087760559),(73,8191070525740255682695),(75,118209714733110),(76,96217938911248),(77,932325396946477086),(78,111230326025547615587631152),(79,69823804974949733793915053),(81,139103322128538),(82,1139547609419595968),(84,1004405533657391273),(86,1071980969685581992),(89,1121530462801936498),(90,589327770461642793920592470030),(91,124258908258418),(92,9335169523759611019379),(93,1017936123883020461),(94,4868347825001033473649064211644503),(95,8486502191235264069766),(96,65288783350142316842197135),(97,1040450824625995890),(99,12618117929805699014681),(101,72542633514826559015665803),(103,139104395993289),(104,1013416031244697630),(105,1004405533053411494),(106,1117005967486558263),(107,710614156798999121878155976726),(108,13825925184),(109,75264155671193098412023977),(111,14966964254),(113,2028471242300489109506482273075206),(114,139102986379445),(115,14966800536),(117,116560246309013),(118,1103506163989913714),(122,13577853039093062574127),(123,124255217016946),(124,8377261639227856812533385364168726),(125,7932942212246935855218),(129,5132066196407472384173294306656425),(130,76473745537560085748187317),(131,1099002568859426930),(132,4169450606597081890863),(133,127008022716563),(135,616566985609896923707020222616),(141,1121528812326477993),(143,87421443268750),(145,8486470661086244921458),(151,2031736),(154,9187519002831322685554),(159,6715326496793754263686),(161,76171477094560799264915570),(162,7896075758342000271499),(163,1139547609889202349),(167,1071967774069588136),(168,824258247879999602),(169,1572928),(171,999901933895573618),(172,5111736730572487595988783275958294),(173,16624574865262352122691598),(174,75264635291046463315312792),(175,9150548933144977547322),(178,96218878451854),(179,8523400165387843002538),(184,1139513522008613021),(185,138550948626460),(186,8265109733854554488946),(187,2064499),(188,608052477799702617),(190,9150449853955188408377),(191,616563661026814814204241649753),(197,1117019715275235442),(198,122608030023824),(200,1139532765609566362),(201,37783396411922746649845816),(202,8191322756459936202887),(204,13208765039629923311654),(205,1139547609419292786),(206,927847086824071227),(207,9335174029561080242357),(208,1121499123834781831),(209,1040440376916238450),(210,2398346976348290105366),(218,119309226369078),(220,465521975853646970280265039886),(221,1017931725769457778),(222,34154552733074675485499430),(223,136903627317395),(224,10552379879505288159263),(225,8191322745461934268551),(227,67102836166825372690341910),(240,123707273224246),(245,64986847178256226305892496),(248,96722773211589328304087096),(249,9187564043225642967215),(251,2398346971951317467174),(254,247605841542286926641138581510),(256,873790146729820294),(257,873792345753075846),(258,623996740358795194363834056818),(259,124804368777350),(260,14905419600110310195234),(261,873791246241448070),(262,76473450434690902668943474),(263,999917878961758355),(266,9335174016363585175666),(268,1008923978100834393),(269,1139547607943094453),(270,8781460923237484789902),(278,76473708666594335116320883),(281,127005002784882),(283,1139513521673158810),(284,1121499123901980838),(285,14966800499),(286,1035927981531660455),(287,138550948593688),(288,1035927981128999046),(292,932332544376094855),(294,14430134386),(297,5030631862445970836595770831593519),(298,100617462112370),(299,102816485367922),(301,99517816004722),(302,614082944617821348573764534286),(303,1441254696840339512),(306,1342132616232787978),(307,136905640812658),(308,8523233525602546958470),(310,138553901662310),(312,127004197142558),(313,1139528917520498842),(317,139104194404539),(319,71939646596776410226499790),(321,139103321940141),(323,1040454674191671360),(326,1302574),(327,139104664068210),(328,1966192),(329,9335137989767468794028),(330,1004408832259227801),(333,606662256222175263997708968090),(334,36574175475925385258328089),(336,134154512908402),(337,68628535200666095530631141684836294681),(339,626472924513693461712236642456),(340,11142342363015744405542),(344,6530440169056389742606),(345,616561242880162815798276448391),(346,7711247986747452620848),(347,1080987069696835665),(349,1135012671697158205),(351,15504007282),(357,299616552525281456820524163089),(361,7158178972145177116786),(365,124808731189362),(366,96218878451851),(367,8486326530504804843567),(371,134705409843314),(380,819754100241612915),(382,139104933027954),(383,6899906538517992513686),(384,9187577558973267247304),(385,102815008735374),(387,1121515067021893807),(389,11437526309087280939033),(390,34155991763778153507987503),(391,11437499269896189689875),(392,11289920813158069854226),(393,1445774783236685846),(394,13960339591),(395,1022573837773095336522956595222),(396,139104664330354),(398,14295916658),(399,4868335444997358468319292670738547),(400,36890458415876545160964760435493560458),(401,102816619585650),(402,100617327632498),(403,963877533245440151),(404,1139533865858891804),(405,14161174642),(406,139102516559986),(407,111611772813446),(410,1490998),(411,1121528813869990061),(412,1441247545854009400),(413,932351785292611718),(415,115461405974642),(418,968391028141899890),(419,115461137539186),(421,1017936124017238189),(422,36573843362474465589395478),(423,134704335839346),(426,9335052415876923457730),(429,15168299178),(430,1085468127255666827),(432,118761685704851),(433,9298276029016866521177),(434,34397709559712658581063800691726999566),(436,96768768483467),(438,93696215596118192817561625),(445,138550948642846),(450,120960709116018),(451,16644661368),(452,136905641074802),(453,8191327264458147045523),(455,1823976541990764550),(456,116561924391106),(457,1841990940500246534),(458,120960708993171),(462,100617461899411),(463,118211057238130),(465,7158165463548002771082),(466,1103499570611110003),(470,977399330331181209),(471,15436898419),(472,8486470650642897944723),(482,139103053611202),(484,1117016414861123641),(485,6899902026121064046707),(495,1013426478418354370),(496,1080969475833340048),(497,1013429227600052418),(498,1085491219483205826),(499,623996741539576004203577925746),(503,119310904819906),(505,1017928977057505394),(508,932332544376094859),(509,16174915754),(510,1085494515601891497),(511,9150666051479267565703),(512,106696226521751309313826838),(514,1121520016837673154),(516,8486344547653704138899),(517,309519165997517732022256468002),(518,9335174027360312295618),(520,7626493056676983223126425174900808),(524,999917328266371207),(525,126456320385126),(526,1121515618656944322),(527,124259109585010),(529,103670001262959567227592760),(530,1135020366264803421),(531,69521536631061529849512050),(532,23757471843),(533,9799024774),(535,139104060350578),(537,411077715827796721407849408258558233034758),(539,9335169526510873321641),(540,15053106169082507141192),(543,9335174016915689980018),(544,8855477589711059804274),(545,15168299147),(546,69521425955105635693109454),(547,14942074387581001416719),(550,1139532764603170974),(553,1135039062660833455),(554,1117005970171936825),(556,8892371094353300963442),(557,121509458231453),(559,120960373448863),(560,130857722830987),(561,1049465170840576134),(562,9298194947179332100238),(563,1035945575865442438),(566,76473708689112333052035187),(567,1121515617918664857),(568,76473745614115781385560217),(569,1139534415347245250),(570,120959835725851),(573,1080969473349263407),(575,8892402621749917139120),(577,7933018794883762348185),(578,9335137989767670087794),(579,71939646596776410427867342),(581,70428415494743934782554318),(582,34456525915544701768908806),(584,98968060395688),(585,76472749363838310507823218),(587,16376160370),(588,5131994359914743292633194414145591),(589,307042076661072441721976324130),(590,1139513522344231051),(591,8265082710607321956496),(592,9335020891779043483802),(593,1826902),(594,54102640426966649061761053),(595,343046002743188601820851203906712420688017),(597,999920077984972914),(598,9150449851753615007760),(599,999918428382363802),(600,8855301933373747224606),(601,1974479),(602,124258706997422),(603,123157785501792),(605,9335052415876789240002),(606,999910180501217394),(607,932350687727312960),(608,76473708761184222754242733),(609,1139547610090487922),(612,13893181582),(613,9335052415876587913410),(614,118761685434482),(615,123709421101171),(617,1139531665628430507),(618,1013426478418247825),(619,954878033860771985),(620,118211057508499),(621,72846562326919316359364784),(622,626472622171585114112280559810),(624,118207835979890),(625,9335065930523223466099),(626,8302025743848804311234),(627,1085484072456175761),(628,842273747646120104),(629,58639802121807689665298566),(630,26296534919090934823247901),(631,11807055750379109621815),(632,8486502173637977514081),(634,1080977173151883311),(635,1080987069898670224),(636,139104395690160),(637,7158160958848662446218),(639,74960558977053760920043654),(641,8486470663288824971398),(642,1139547610761617589),(643,8302030246898340216982),(645,6899911046515666370695),(647,9335052418625702477938),(648,9335070436872905252978),(649,9335174027360043810930),(651,1139540461721452699),(652,1121496924475826326),(653,8191178623677325320289),(654,124259243827314),(656,5030592236878368783466428287647774),(657,98967590625448),(659,1135043461982658740),(660,1139528916983570547),(661,1017931725500735602),(662,9150670557827942711496),(663,67404514350054094482522262),(665,134705007009907),(668,123708883836952),(669,9335070431374944567490),(670,1013428123927109746),(671,1121514514984001650),(672,56826413437437135541125235),(673,9187564043224099520687),(674,1139547057717354611),(676,98967590600871),(685,14966521945),(687,589331095745962423291638988942),(688,118761685311602),(691,134155586953330),(692,113812473856142),(693,69520134538887693547716722),(697,10552465453950287708174),(699,97024488072050393146384406),(700,1139535512979595432),(701,7084369466306188484638),(702,968390482211733654),(703,1139547610761625714),(708,1139534962686836850),(709,12618469229269472436249),(714,14966521880),(716,5132066191269021128460759536623785),(720,138550948839478),(722,71939314357201057934057586),(727,5030592226601097161536542526013470),(728,9187482970184066965618),(730,138555109695602),(732,1117025214175502509),(734,1017916332405285031),(736,16913260659),(738,14765252747),(743,1121511768487010418),(747,9334921798841533825192),(752,1892577),(753,72846562344926566835159185),(754,8338874179505261527154),(769,9335137993064728445102),(770,1139534963089514610),(771,129755929460851),(772,1139547057717338269),(774,6973639411135840378894),(775,1826846),(779,1139547609419415666),(785,13208332681418425950255),(786,1017931725836279922),(789,102265185525790),(790,927828394523099279),(792,5030631862748276263157399928823974),(793,1139534962821079154),(794,1121520564311597170),(795,9150621010532305518689),(800,127007150391410),(803,6936818044912748806259),(805,9150449851754554531870),(811,1117024664621465768),(812,9003029023752843591794),(813,124257498996850),(822,11806479223652350386231),(840,16912957555),(841,8855148803290908991518),(843,1004398935513636999),(844,842273747377660018),(848,69520134534379144305754226),(853,9150593984536695955545),(857,614090803521236687583272108088),(858,614090803521155593099473854511),(860,7464553199813961816979552584138841),(864,1139531664151781490),(865,851280397144834163),(866,1042382087290659613793833115686),(867,134152969150578),(871,4464404832802530803734),(873,8855301948774091194429),(874,130568453148416927244681254),(875,107214867447922),(877,842273747041992818),(879,1103481976277581939),(880,1017936123883069554),(881,6899902032168378056819),(882,1121520566325100658),(883,8191318250108308570227),(884,74055488164546695313047666),(886,102816619257970),(889,950359589014364275),(890,1139540460714762354),(892,131953878524016),(893,11806479219254303776797),(894,1121515066619011186),(895,7932924197847889428614),(903,76473561092630749182853276),(906,1135043461982617780),(908,124523824041332732282282032),(914,86445796998760756905500694),(927,219910647988282),(929,102816284008587),(933,4612231005115496538168),(935,138551351525440),(947,106394770402106484743479383),(948,589328980125787104889837568134),(951,11031603344631304355874),(952,2312442300355490579888528234397714),(955,15089887040847405711394),(956,3449143),(958,136351925076083),(959,3547439),(960,138550948528144),(962,56523849616816649693028366),(965,3514649),(970,3383583),(971,963883578075914329),(974,3514655),(975,3547423),(977,14794739135668052885538),(978,102816082608270),(984,123708883853336),(986,3481903),(996,3547447),(999,2629947),(1007,16175087821),(1008,102816283877515),(1009,3285347),(1012,711649014735487006),(1016,124258371461295),(1019,15101173914),(1020,3449175),(1026,1523837),(1034,3383655),(1035,3449191),(1036,1400676665629884454),(1039,11142297321521979711530),(1041,1116972981198831736),(1043,7158178974346951868550),(1045,1292558934397468686),(1046,58639839069354975732777094),(1052,1121528813870317752),(1064,1771099121151404851217),(1065,1441187618846343197),(1070,10588822942266880737311),(1091,14094557338),(1101,1135020366264541245),(1102,1035943925054292115),(1109,4169256925423617753102),(1128,1117015863091470423),(1141,864771402066083904),(1146,113259496685702),(1149,1008886590141939808),(1154,1818670),(1157,36574175471422335386845231),(1168,13960339654),(1174,963870386419859479),(1187,4169432579004432842769),(1210,8855401009271242760281),(1214,968389381022015641),(1231,8486466127797655748697),(1235,19647221500737045271928846),(1252,8301962680806012215311),(1259,1957934),(1267,2629919),(1270,9150621011627119288416),(1274,103366643605651),(1276,3547457),(1280,3449209),(1285,3383599),(1286,36574175471427282584936465),(1292,4464580488031405129753),(1294,1139547609419391129),(1296,927825094242934871),(1300,3579064711049407315990),(1301,995394484165582994),(1302,14765670607),(1310,16913121466),(1313,828762948495417479),(1315,3023151),(1317,1441214007528063023),(1318,8855301932278463569979),(1320,1585329197751664657),(1325,11437526296992653131814),(1326,16913031354),(1327,999917328803635350),(1331,1288059732078305294),(1334,995401079087431744),(1336,1080980472493310064),(1337,1771099121151404851214),(1340,1139543212849643722),(1343,3514721),(1344,2892097),(1345,176478126571600),(1351,8781523983528879317165),(1354,589327770646511118255704498314),(1357,1008893737302753326),(1363,3383607),(1365,96723363809133160428929071),(1366,2629943),(1369,2066283055127776673814),(1373,3383639),(1379,9150593984536427307062),(1380,3579064714901121007638),(1381,9150593972441799458873),(1391,1139516821147631770),(1393,34154552746581075045859342),(1398,864778549428609088),(1399,67103315912804819283296390),(1401,122060220686486),(1402,139101979762863),(1407,76169411027715291604025498),(1409,2398346971951317434382),(1414,1040432130981970062),(1418,999917878961627271),(1420,2398324453952106733582),(1426,74962293218737005958398120),(1431,1085498366644265136),(1432,3481969),(1433,1117015867252736089),(1438,1116998273120780461),(1442,102816753819802),(1443,31131869222130632009891854),(1445,1139532765072941213),(1447,13872496542762679066649),(1448,9150593954294085918775),(1449,2398346971951317467150),(1459,130857051578507),(1460,13893157006),(1463,4464404830053416173606),(1465,139104395796656),(1466,13872496541113814548536),(1467,139104396001450),(1468,103674724075314193145274424),(1469,139104597450972),(1477,2398346976349900914710),(1480,999920077649698963),(1481,139104060407989),(1483,102816082632846),(1487,16913260730),(1489,102816283967647),(1490,1080977166776803345),(1491,14899765402),(1493,11807033199947460124720),(1494,1139547061072363632),(1497,1080943079768596527),(1501,936862535503962271),(1508,8486322008206566809616),(1509,122059885224090),(1512,7084401006900703273116),(1521,837768498281513018),(1527,18438295717155610424459286),(1535,11843201539279130247199),(1537,3579082729848245289008),(1540,139103120760986),(1542,123709354033359),(1543,1585320401323089945),(1544,139104597319868),(1546,136905573990569),(1547,999917328870744214),(1553,121509793718447),(1557,2398324453952576544793),(1563,1139543210299244732),(1566,139104194674893),(1570,2066283061724846440470),(1571,3247018815222519611406),(1573,1425454),(1576,100616656593031),(1577,1734183115005848895502),(1580,1288077325875011598),(1583,4612122915974116999197),(1590,1139532765811146906),(1591,122060556353741),(1595,103366643671179),(1599,1288077325875011610),(1606,75264524606063576010268817),(1607,67102135172563114608607318),(1609,71939572589096243238879400),(1610,1974494),(1611,1121530461929537689),(1612,6973162020228349214734),(1614,34154552728566677006180377),(1618,1135039062660997324),(1621,4464580488581832212536),(1623,842269348726972551),(1628,11806425149669825175577),(1633,139104395853993),(1634,71938244446040934288015515),(1636,1892574),(1651,819754099772031030),(1653,8781474434036232544391),(1654,36573585126071831024336951),(1656,122059885076619),(1658,122060556165259),(1660,8560262142083443318919),(1661,120960373448843),(1662,64685132227683026540576782),(1665,1071983720075436198),(1667,1139516821147566234),(1671,1585335794821431325),(1672,596759038729228549667041058872),(1677,9335137990867450216649),(1680,1949911),(1681,1974487),(1682,36574175471427284195794969),(1691,106115422855322),(1695,1585335794821365789),(1700,9187500967539139477657),(1712,1139540462862344349),(1714,139102986395821),(1715,1139547609687875765),(1722,842273746773524627),(1723,1771099123350428106766),(1726,1139543211641249949),(1727,139102986281117),(1728,1121523865061089449),(1733,1139543212044017839),(1738,15973671119),(1739,990907380299948189),(1742,103366643761311),(1747,869297544769175725),(1750,139103187640493),(1751,1013415479945461784),(1752,75264524673638461812965552),(1758,9335174029561080512725),(1759,824246153117778006),(1770,116009148244110),(1780,1585333595798167632),(1781,1121523315305160857),(1784,1017936123883004058),(1795,138555109621880),(1798,995407130697097386),(1799,26296534905579585715617823),(1800,116009685147786),(1805,13825949811),(1807,4612122915974116933661),(1809,102816284008602),(1814,1441220604597764125),(1815,1117016410699268112),(1816,13960339598),(1819,115462278439071),(1820,102816485294234),(1822,139100771664029),(1827,69520872399639044158505094),(1828,8781546491630270398599),(1853,1121530462198112440),(1854,873796744135131270),(1864,8265118731706551206032),(1865,71939609680754869359984774),(1866,1135039063399309484),(1873,9298086860785455997021),(1877,132504238899374),(1886,207),(1887,139101778206877),(1889,999920077314154653),(1890,1974497),(1901,130857051988138),(1902,138554572750960),(1903,16913121339),(1907,927828394320977935),(1909,12617969311018801094687),(1910,810742502202261534),(1911,138553499009120),(1914,864790096045736000),(1916,824256600088977543),(1917,16913121395),(1921,102816283992218),(1922,7158165463545855164550),(1923,999910180568653971),(1924,71939609680763667063554182),(1928,1071958427885191337),(1933,1139541562776576173),(1934,139103388950701),(1937,1818799),(1940,11437274089914821189654),(1946,968383331963191431),(1949,1945617168411000880),(1956,113262248288390),(1958,549710667370013839713662861458),(1965,9335137993064527020204),(1966,132506319184045),(1971,837756402579759239),(1972,13577348635934797389872),(1974,1139516821147680944),(1982,58639839069350577686372486),(1983,139104597450940),(1988,134702725243055),(1990,1008925627905581208),(2008,8781713152855103619244),(2016,8486502190685306863755),(2021,123709823729818),(2027,15973753047),(2035,124806650757288),(2039,869297544769167533),(2045,13872496542763753201720),(2057,842274297670353043),(2065,136903225057464),(2072,8855148803289835233310),(2076,13208413754460270772262),(2078,968375087236694151),(2079,1294366),(2082,8781686130709462900941),(2084,1139513522210095258),(2086,7158160953350030549130),(2089,8523413698176957669511),(2090,824254950418882710),(2094,113261778665640),(2096,1035941176207073319),(2103,113643491624268673533354039),(2105,1139516821147631786),(2108,1139544861982597307),(2110,9150404801458388541468),(2111,1117005969499889721),(2112,9150620988537844391975),(2115,11437373169657520111647),(2118,1441214007528095791),(2135,1040432681274515591),(2136,6863017558368784269427),(2141,71939609680763667063554191),(2151,139104395993269),(2158,139102986346675),(2159,123709823795354),(2161,16175055023),(2166,1753174),(2169,87421510402190),(2174,139104395854000),(2180,130855441146029),(2193,1441218405574606903),(2198,14966767670),(2199,1117005963795832919),(2200,10552465438552359362574),(2202,1004414329884655786),(2203,105565599457344),(2204,14966849600),(2206,105565599539264),(2207,1071953479478657070),(2208,12987624833855320195159),(2216,1139535513248047272),(2220,1072128615400135867292757213198),(2222,1080963428250927248),(2226,1080977169930657839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577069 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c2c2c98b4502b9 0x175400e85db1ace 0x33f436e8c46811b 0x29fc15140fd8352) (w 0x312c65c87d50fb6 0x417407e8081172e 0xddc7c68015132e 0x25cc4ae892b014a)) (q (w 0x1774089855b0bb6 0x23400e81470baa 0x175407385dd131e 0x1c62e084a300e2) (w 0x81a046c31d0dc9 0x1bb413386350d8e 0x7403a81a120ba 0x14414840fd8bba))) (q (q (w 0x5048098db104c2 0x87c89c8251064e 0x312c350856b07ae 0x1a640d080690472) (w 0x3f406d839900ea 0x6a400e85db0ec6 0x1692028c0710bba 0x1d8c02880e70646)) (q (w 0xfd4153405180e2 0x1a600e85db05fa 0x16742c38b451cf5 0x99c2d885cf0a3e) (w 0x36e2ea801d0bb6 0x124429191350159 0x39e06d87631fce 0x3e43ea825f0671)))) (q (q (q (w 0x24ac00a8377132e 0x85424b8f8d12ba 0x1d406d85db05fa 0x1442ee85d50ab6) (w 0x1c400e84a30226 0xafc2438134802b 0x3e62ed87630c9a 0xb0c6258ee71631)) (q (w 0x408c5978c8d0236 0x1cd41c48587086a 0x176c3b186510e5e 0x327207ec1a9003a) (w 0xc147118c4b0446 0x22a44cb801f02f6 0x317c07e88f3132a 0xecc2ea855b06ee))) (q (q (w 0x21400e85dd01f2 0x1e2c199814c81fb 0xb143e380e10ee2 0x7c61590871566) (w 0x312c4c888f320c2 0xddc07e8c5f0152 0x90c00a80851256 0xecc07380f92272)) (q (w 0x1442ee80750226 0x156c03884a3003a 0x562ee85d5131e 0x22a4182817b1e05) (w 0x25741bb8c5f003e 0x2141d9912d11e6 0x36c10883ab00d2 0x17742ea8075002a))))) (q (q (q (q (w 0x742ad84a300a2 0x17742ea898f00e2 0x1ce40a38084802b 0x5600a860e803f) (w 0x176c00e803d00e9 0x54034c5c100a3 0x9bc1198df080e3 0x1d407c82bf01ce)) (q (w 0x1c600e85dd00e2 0x2a639c803d0109 0x94625906100fd 0x2aec53381c10a6e) (w 0x9640788030f3e 0x17c421281df056d 0x43c4958025181e 0x11c2ed90ed0ab6))) (q (q (w 0x9600e8075002a 0xc146d3836f1889 0x58c2cf83cd2212 0x34dc89683e904de) (w 0x1d43b1802501ce 0x24b4034873b003a 0x14404285db008e 0x183c00a80710bba)) (q (w 0x17542ef85dd131e 0xb0c64c40158b2a 0x42bc040810d1efa 0x2c34297816702c6) (w 0x2441438053009e 0x151400a800304ea 0x1f54565825e803b 0x7456381c10f2a)))) (q (q (q (w 0xd8c35580150006 0x233c4b085db0e72 0x1774251812f0ab2 0x7470d40258bbe) (w 0x7639c80850bba 0x24ac70d80d70381 0x13e2ee899b12ba 0x13c028c11d1255)) (q (w 0x54001801d0bba 0x177446584a3004a 0x9fc02c401d8bbe 0x176c3b1864503e6) (w 0x9419b8d48804b 0x546f581f31072 0x3f9c2a490ba804b 0x11bc6f58307043a))) (q (q (w 0x24400f808515ea 0x7403a87390bba 0x5400185db0ec6 0x7e4f3825e803b) (w 0x14d445484fd1b2d 0x2143fc88031a1e 0x308c24487990f2a 0x2b22027c1c115ea)) (q (w 0x2e4a029ca2908ea 0xe5c5f140598d1a 0xff2034c0152162 0x7c0e0407185ca) (w 0x2f8c1138068803f 0x33ac05787a480d3 0x1a413a85bd05fe 0x12400a876309f6)))))) (q (q (q (q (q (w 0xbc31686e280d3 0x1fe13a87f10b3e 0x35e0d483af128a 0x35c03480911285) (w 0x10aa034c3af0352 0x3c743484017802e 0x5400180690176 0x1a600e873d075e)) (q (w 0x362c66281d915fd 0x543b182750122 0xebc70d85b905d6 0x1a400a8003003a) (w 0x167c65784ea81af 0x2ec3f885bd05fe 0x18c02480150122 0x18e1d780150006))) (q (q (w 0x20406dc30504b9 0x1fc42cf802f1c46 0xebc00a8003128a 0x1a406b80630352) (w 0xbe39e85db003a 0x11bc02d84a700fd 0x1f7c00a80911b16 0x3400b405b875e)) (q (w 0xbc02d807480c7 0x740d480150006 0x1a603a802e80b7 0x388c6de85990921) (w 0x167c2c88d6708de 0x2ec3f884531db6 0x18c02d806904ea 0xc3b18049005e)))) (q (q (q (w 0x37c00e83af002a 0xaba00ec5d50bba 0x52017c1fb03f2 0xa5400a405b83c6) (w 0x2c2a48f0880c7 0x1a60ed80148017 0x2e2ed87630015 0x176c00e80a90475)) (q (w 0x2b2c27688ac803b 0x484215407f925e 0x5482a8c5106ba 0x11ac01480e28153) (w 0x14dc77583570be2 0x16cc0b68aa714fe 0x6943ea87db0846 0xde41ee866d19da))) (q (q (w 0xa3c083875c8053 0x3dfa06bc01d0cb6 0x178a06fc28f0806 0x16d2070c76305d6) (w 0x1d8c7f78a8f074e 0x176c01e801d002a 0xffc175905281c7 0x166c195864104d2)) (q (w 0x7415f818b0092 0x4073c0150006 0x30207cc075002a 0x149c10080b701e2) (w 0x59459e8f1d01da 0x18c41ff842d0b36 0x27c7ae86590092 0x1d8c15f80ad0016))))) (q (q (q (q (w 0x1774001801d0bb6 0x382076c0150002 0x3f9c00540e1885e 0x8ac34b806681fb) (w 0x54001801d0bb6 0x5400080ed0bba 0x1f2033c07501f2 0x163c04181a70fbe)) (q (w 0x39c32d80490b3a 0xc00e82bf0316 0x19c00a8101042e 0xa6c38a407d80ea) (w 0x3c7433a859f0b22 0x9ac04f86590696 0x176c3b182bf015a 0x3f400a8003003a))) (q (q (w 0x1d4033807d0bba 0xafc038863080cf 0x8ac2ee801d0bb6 0x19c038c0150006) (w 0xbac592406780ea 0x105203ec7630d0e 0x3241eb84810626 0x1bc3ae8391019a)) (q (w 0x16742c7868d0586 0x23c1b4827709fa 0xa84233849508c2 0x81c086832d0862) (w 0x954319828f1486 0x1d8c1c6839d02a2 0x54001801d0bb6 0x166c05b406f8bba)))) (q (q (q (w 0x1d8c7f38491029e 0x1e542b94083803a 0xa5c1b781f10faa 0x1644192875f0746) (w 0x19dc0408095040e 0x1a3c0b282dd0862 0x1bc041826b1e3a 0x489c807d0cae)) (q (w 0x54001801d0ec6 0x176c87685df0bba 0x35fc041400180ce 0x7400085cb0d82) (w 0xb8c1b4842a8003 0x14a037c0150006 0x15642d7407da25e 0x236c46a88d70d26))) (q (q (w 0x1f64ae82b700fa 0x1bc0c685cb131e 0x2a40868121065e 0xc000905518a2) (w 0x43b42ef85dd002a 0x65cf80670bb6 0x127c24281970b51 0xb946618b7309f2)) (q (w 0x20c2ee80150006 0x6342e586c11afe 0xb64256406f803a 0x266a047c4150826) (w 0x1f6c53f809f9bd2 0x2a4047895c8153 0xa4407f81a707ae 0x1f42cf832f00c2))))))) (q (q (q (q (q (q (w 0x176c876801500a2 0x6342ef800100ce 0x1262030c5dd056e 0x236c461864b0ab2) (w 0xac4019408f918e 0xb0415c83d70102 0x179433286710ebe 0x1f400482290b36)) (q (w 0x1d8c047805100c2 0x176c87680150006 0x20c2ef800100ce 0x6342e586c11afe) (w 0x177403782b7003a 0x382030c5dd131e 0x54001801d0d0e 0xcac12d82a080df))) (q (q (w 0xa3c06b80cb040e 0x54001801d042e 0xc6d6803680fb 0x90403e4037802a) (w 0x27203ec0370106 0x300c40486d31662 0xd402285530bda 0x199c64982c10586)) (q (w 0xa8437a83410cfa 0x163c1e2833f068e 0x35c14787630b5a 0x1f404a80370106) (w 0x1bc89c80150006 0x7400086d700c2 0x1ea01ac5dd00ce 0x10542a987d51576)))) (q (q (q (w 0x13f470882c3008a 0xd2464982c10722 0x199c19682a107ae 0x16407290dd0eba) (w 0x5400187631726 0x7414785df0bba 0x1c01b808301ae 0x24bc56584a4808b)) (q (w 0xa844a488cf115a 0x44e4022858f006a 0xa3c2ed90ed0bbe 0x1f404a80370106) (w 0x400e86d700de 0x18400a800300ce 0xd42e586c0806b 0x401b801d0106))) (q (q (w 0x144392403580ce 0x176c87685df0bba 0x41ba022c80f0f3e 0x236c46188d50c7e) (w 0x177c4038a01008a 0x16a2022c5db21da 0xcac334866701ee 0x10444cd4059803a)) (q (w 0x1ec26386b70a2a 0x3bc060855300a6 0x177c00a85a901d2 0x45042d6801d0656) (w 0x1e643fc8a010bba 0x2da029c0810366 0x274029866501b6 0x1440d9879b1662))))) (q (q (q (q (w 0xcac2ed90ed0bba 0x742ef9139008a 0xaf446580810cfa 0xe4423480591e22) (w 0x1c3c3af83190d1a 0x1d8c02291410b5a 0x17743a085db21da 0xda4105806f0522)) (q (w 0x18434b86d705c6 0x7489c80150006 0xd410984070bbe 0xd60338001006e) (w 0xd44a4807f119d 0x176c87685df2272 0x5403081d90002 0x266c2ac8028806b))) (q (q (w 0x17744c888f3128a 0x44f404285db21da 0x43b42ee80510b42 0xd404280010bb6) (w 0x3bbc01a85df06f6 0x1a342894001806a 0x125c014c58508de 0x7400a82fd0c2e)) (q (w 0xea41d08082806b 0xd600a8037006a 0x1b6a000c0750001 0x81c03b83f30b3a) (w 0x61c02f4037803a 0x1d0c77c80370242 0x54001801d0646 0x2ec370800a806f)))) (q (q (q (w 0xc00e82bf00e2 0x4005c5dd002a 0x110422c8024808b 0xc00e85db0122) (w 0x11401b85dd002a 0x167415040258002 0x7412b8f891c72 0x11600a800304ea)) (q (w 0x25744958455003d 0x43b42ee80150006 0x183c00080370bb6 0x740bf801480a7) (w 0x14c0128001006e 0x1ddc13e801080b3 0x13c225843908de 0x200c02c85370bda))) (q (q (w 0x1e541ba83710ff2 0x11400f80850f32 0xc00e80350382 0x25cc02985df002a) (w 0x2654479899112ba 0x1774495811d004a 0x176c000803721da 0x62ee898f0c1e)) (q (w 0x2008c85d18b1 0x16c000401f80c6 0x1a4005801e804b 0x11040c6400b8002) (w 0x2c1d381e30a86 0x54001801d00d2 0x2005c001008e 0x400a829500d2)))))) (q (q (q (q (q (w 0x3a5423f8160803f 0x118416d8cfb1456 0x388c05781490092 0x34c6628229049e) (w 0x3c440ed82e10c5a 0x11413a808308ca 0x177c2ee801d0ec6 0x176c01e800b008e)) (q (w 0x54001800101c6 0xc048801f004a 0x204a000c01f002a 0x2001c4290726) (w 0x2e79180018baa 0x25744cd84ef1255 0xb642688718802b 0x7e0058c4a803b))) (q (q (w 0x9fa012c0011991 0x30c1c885ff08f2 0xafc35285bf187a 0x43b240358002) (w 0x11627090ec806f 0x126000844d0b69 0x2512027c00121c5 0x16639e80539d7a)) (q (w 0x3da435f82890935 0x18fc1bf8381081e 0x2f44260840680b7 0x33c867869d186e) (w 0x3fec35c872280c3 0x1f5c3ec8a011662 0x18e000863f0826 0x22b2033c4370419)))) (q (q (q (w 0x1a600080a30322 0xdaa037c5bf0651 0x13c2038c0010a36 0x3ec203bc001027a) (w 0x6446be875905ce 0x22e45d6869d0b96 0x138203ec0010d62 0x6ac2bb407f80ee)) (q (w 0x40b1841516a6 0x30245b984928107 0x43b404182c30002 0x2e9c278817900fe) (w 0x312c1df83b902c6 0x180a042c001009e 0x1a1c5bd875f05ce 0x214034806f011f))) (q (q (w 0x5a40b1804f00fa 0x2212037cebd147a 0xdbc1c180710256 0x312c16a808280e3) (w 0xdfc1c080710412 0x23cc31f838f1956 0x43b44cb89951322 0x13c403f81790036)) (q (w 0x40b5816d02c6 0x312c14e85388037 0x22a44c78f230c7e 0x9348768997132a) (w 0x58c097801b00d2 0x3af41df83b902d2 0x3af40378a3d0002 0x6e0298059004a))))) (q (q (q (q (w 0x116086811d0089 0x41f444f80699716 0x16841bc806880df 0x448c495406993b2) (w 0x156403d87fd13f2 0x24ba03dc48f00e3 0x123c02886cf03c2 0x13f4876838700f6)) (q (w 0x172c0c885a70956 0xee400d806f00d2 0x58c0298169077a 0x6e00080590352) (w 0x16e3ea805b0829 0x1f5a034c4d1128d 0x692037ca4b0d8a 0x346c296407b97de))) (q (q (w 0x1e203ec0010d0e 0x23c2d1407f8b7e 0x178c1e283e5093e 0x10bc34e8b7321fa) (w 0x1052041c0010d0e 0x20a042c9a7076e 0x1e543ea80850586 0x6a40248ebd0362)) (q (w 0x21602c804f1896 0x674601817909e1 0x33c06f85ad131e 0x139c26e905d0526) (w 0x10bc16182f705e2 0x3b9c4cd86870106 0x3af40278c4b010a 0x6c02981a90092)))) (q (q (q (w 0x13e000802500b2 0xd1420c84bb0af9 0x266c35a801900ee 0x1fc0058c4b131e) (w 0x1de0008ebd049a 0x3af44cb8ae31209 0x2cc402d40858002 0xf0202dc79b0f2a)) (q (w 0xf64131908d0f9e 0x111c3de82090622 0xe0402d81af0232 0x640bc890b06fe) (w 0xa7444281e5131e 0x2c62582d11dce 0x26544c888f30c7e 0x43b4042899b132e))) (q (q (w 0x12475e835100ee 0x13c00080530352 0x28f402c801b004a 0x5d403e40499d7a) (w 0x16e25d83ac809f 0x221203bc0010a1d 0x4442668c1700b6 0xde44a2807b021a)) (q (w 0x1134126809700ee 0x1ea02dc0010352 0x24ac4a2845500a2 0x4bc02d90ed1d7a) (w 0x14602c80490036 0x5cc40789f910a5 0xe142d685c90bda 0x15c41d689b70912)))))))) (q (q (q (q (q (q (q (w 0x43b444b84cd0aa6 0x1ec086811d0222 0x27644c5893d06f2 0x6c024805112ae) (w 0x13a00dc80500b2 0x6c4ae4049849a 0x305c213401b9d7a 0x9a027c001049a)) (q (w 0x105a013c77f005e 0x2212017c37505ae 0x1d400d405188de 0x3d6c14584f880b7) (w 0x1cb203dc60316ee 0x93417e843f0916 0x463740858002 0x2461188548811f))) (q (q (w 0x266a04ac389192d 0xeec415409d9442 0x3582054c15b035a 0xb240fe40ad8b96) (w 0x392472340af859a 0x17600086af00ba 0x207a05bcebd1479 0x7fc00140af815e)) (q (w 0x2ee0b180448007 0x2062060cb471329 0x266c00183590c7e 0x22c4cb899520c2) (w 0xef403a8ebd0182 0x5b40b583bf0176 0x2b444b40bb8e7a 0xe140478665075a)))) (q (q (q (w 0x2fa056c24d08b6 0x133460b80ad1ece 0x11c02281bb049a 0x2bcc08880250352) (w 0x408e90ed021a 0x2ba022c73b0e7a 0x265c1dd89951322 0x2a41ac808b0112)) (q (w 0x1ed43cc877920c2 0x312c75e81af0f36 0x312c02380bb008a 0x11c19a80250016) (w 0x13f42d683648017 0x4871800a808b 0x454437a8fe68153 0x1ec04182f505de))) (q (q (w 0x3aac39e80b70d0e 0x2e75e800b0152 0x123203dcebd131d 0x22c1ac83570662) (w 0x12d202ac0550446 0x1540d94083875e 0x1563cf87c9035e 0x2dd2005c00b00a5)) (q (w 0x26544cd80d5013a 0x5a04eca01132e 0xfba006c00d0026 0x12543734017a08a) (w 0x2a6000800f0306 0x2b6000850d0715 0x106a057c00b0c55 0x1df41be8a0d1992))))) (q (q (q (q (w 0x254443e885900ea 0x74c0e7873d0002 0x12a45dd40af815e 0x1a9c25a8673194a) (w 0x2bc25b40bb891e 0x45418b8b4e815f 0x232a05fc88501aa 0x305a060cebd0016)) (q (w 0x19ac2d584cb036e 0x6ec1268d210dae 0x27440340c38002 0x30c8768b330be2) (w 0x74c15b81cf008e 0x1d40578ebd0182 0x2c1bd809d804a 0x381c692823e8187))) (q (q (w 0x13443c040c984da 0x73c0e98edd0192 0x1002061c09d0186 0x2e9487685f1022a) (w 0x2ec0dd856506fa 0x74c703823f0f02 0x30c13882bf039e 0x2c04e80af008e)) (q (w 0x13f41aa409d80ea 0x45454d834d0992 0x36548768b3304a6 0x26d444489790d4e) (w 0x1acc00089b113da 0x2d440e981cf008e 0x3324777800b119e 0x325404e80750002)))) (q (q (q (w 0x42a7409d8002 0x2ee0008550815f 0x12e2061c0010bfd 0x452f40c98002) (w 0x33600085a68197 0x2bba067c0010b55 0x45e540d38002 0x35e0008c0881ab)) (q (w 0x325206dc00119e9 0x425e40df8002 0x38e000851081c3 0x12ba072c0011721) (w 0x426540e78002 0x3b60008c6c81d3 0x323a077c0011e99 0x467840f78002))) (q (q (w 0x3f60008f0681f3 0x1da207fc0011f81 0x403941018002 0x41e00084f080e7) (w 0x71a00cc0010031 0x458a410f8002 0x46600084188227 0x12a08dc0010c6d)) (q (w 0x42af404b8002 0x4d600082b28243 0x1ba209ec0010dcd 0x422241418002) (w 0x52600083e6828f 0x3b0a0a6c0010641 0x40ca414f8002 0x55600081c282a3)))))) (q (q (q (q (q (w 0x24a0adc0011695 0x40ab40938002 0x576000831e82af 0x83a0b2c0010aed) (w 0x1fc00b40018002 0x4c2168a94802f 0x302009c6a70862 0x8f2060c09d03ae)) (q (w 0x9ac6254167853e 0x2c614f80b082d3 0x312a0b5c29f05f5 0xa7c44e40ab8156) (w 0x5be14f8e9282db 0xec20b9c29f22b9 0xa7c25a4175853e 0x5ee14f840882f3))) (q (q (w 0x5320bfc4bf1895 0xa7c05e414d853e 0x26604c8c4a817b 0x312a041c29f0105) (w 0x193c1c8405d80ba 0x28605080fe8303 0x276023809d0669 0x34207fc31d09c9)) (q (w 0x11c005809d0182 0x2c00d903e8017 0xebc0bc828c813b 0x87c161913e8183) (w 0x386c060809c81a3 0x5f4037893e8183 0x255431f800b06a2 0x101c3b0406f8446)))) (q (q (q (w 0x135c09083e10282 0x5a401c831d227e 0x17408083c501d2 0x13247188b691d7e) (w 0x4c0058077091e 0x257201cc0ab0d4e 0x34420b405d8016 0xed44fc87c914b6)) (q (w 0x15648378cab107a 0x2641bc8d2121da 0x1a61bc863f00d2 0x1a403bcebd1329) (w 0x3af44eb805d128a 0x265c75e898f013a 0x6f2034c12f1d7a 0x88c037881f0776))) (q (q (w 0x292c3ea8a0b05a2 0x1a475e80c1132a 0x3af402e8379132e 0x37a202ecebd1336) (w 0x1f2034c5591a22 0x34024824d09ce 0x54a024c687085e 0x43405d406f8016)) (q (w 0x304024407d8892 0x1a44c7404980ba 0x29fc75e804921da 0x1a7427783790fb6) (w 0x4bc037805d0d0e 0x176005874e8093 0x20541ab807d0c45 0x2da03ec223154e))))) (q (q (q (q (w 0x5fc4ae40498092 0x57a04cc09d0016 0x1f5c50087231fae 0x216431f82d9082e) (w 0x29c205bc94f12a2 0x13245168063063a 0x38c2060c5bf208a 0x18fc42682d9056a)) (q (w 0x2c0608a4d07b6 0x2de42c540c18e7a 0x223c4cf85bf16d2 0x2dc7eb90ed0182) (w 0x275c0e880ab03aa 0xde4024809d0396 0x157416540ab8132 0x21cc42686f10cfa))) (q (q (w 0xf5c1ed8c110ebe 0xde44cb85bf00c6 0x3f5c8768995128a 0x26405581d103aa) (w 0x12404e89d70396 0x43b450c8dae8133 0x44dc111863f00fe 0x2c4ad896712d2)) (q (w 0x5e35380168157 0xc81c40b78106 0x8402b80dd12a2 0x2dbc15683570776) (w 0x2a9c5058223103e 0xde420b87d5102a 0x8607f8a2c8007 0x4c04180b70b7e)))) (q (q (q (w 0x292c4fc86d48027 0x20e37c80578c7e 0x20c00181d51765 0x265405583790446) (w 0x12404e80990026 0x4e0e580608007 0x1240058003001a 0x186c0634003813a)) (q (w 0x1f545538abb0616 0xaec2ae91231956 0x34840e5823f21da 0xde400589d703a2) (w 0x141c027400d80ba 0xd5c876810d00f2 0x448c3ea8aa70616 0x7440e5823f0576))) (q (q (w 0x1741bc800d0446 0xc3488a5d04da 0xe04e80490016 0x282c40f80391335) (w 0x1416c87d50776 0x225443783db10a6 0x7440ea83c91172 0x381c03f81cb21da)) (q (w 0x1241a889d10efa 0x6c46d896d12aa 0xc4e589870016 0x140098e06800b) (w 0x12400188db130e 0xe03a800b0036 0x221c06680810089 0x1cd2002c48f0ad2))))))) (q (q (q (q (q (q (w 0x3623780950302 0x1a2001c0250005 0x1aa009c4ef1502 0x123c09e401b822a) (w 0x2c02d903e8073 0x47a024c28d008b 0x25a027c1cd0162 0x25f435a40038006)) (q (w 0x1bc09d824d00e6 0x12402280590006 0xc32001c0751d7a 0x156431f81cd056e) (w 0x1bc4cd86b5132a 0xc8768ebd0092 0xa440128075008a 0xe0c3d8400380f6))) (q (q (w 0x16fc0e5819d00c6 0x2c4cd89951dbe 0x11403780531d7a 0x1d475e89970006) (w 0x2c2f080028017 0x2e11785488007 0x4f2022c10711f5 0xa024c0cf02da)) (q (w 0x754058400381be 0x1661d9800280a7 0xa02dc27b0005 0xc6c001405d8c12) (w 0x18e12b800280c3 0xa034c3f10005 0x9e4001406b84de 0x1ce169800280df)))) (q (q (q (w 0xa03ac1890005 0x6140014079830e 0x20e1f5800280f7 0xa04ac3d10005) (w 0xf3c001409987a6 0x2ae1fb8002813b 0xa05bc3d50005 0xfb400140c18646)) (q (w 0x3461fa8002818f 0xa06ec3c70005 0x16439f40db81b6 0x386070800281ff) (w 0xa080cd650005 0x39400140e381c6 0x41e683800281cb 0xa090cd9d0005))) (q (q (w 0x1504001412f9eda 0x54e2a280028283 0xa0afc5050005 0x35d400141699c7a) (w 0x5e65a2800282db 0xa0bec4e90005 0x27d400140f981f2 0x3f607e800282ff)) (q (w 0xa0c0d0790005 0x142c00141838b9e 0x61e8248002830b 0xa0c4c6050005) (w 0x3d24001418ba0e6 0x63e7068002831b 0xa0bac1750005 0x20b4001417b82f6))))) (q (q (q (q (w 0x65632380028323 0xa0cbc7e10005 0xf2c001419d88be 0x69e63b8002834b) (w 0xa0d4c3950005 0x12c00141ab9c6e 0x6b62bc80028097 0xa0d7cf1b0005)) (q (w 0x17c00140418082 0x6ce371800280bf 0xa0b8c1710005 0x1e1400141b788e2) (w 0x6f62eb80028377 0xa0e0c2830005 0x2b7c00141c38c4a 0x7663768002838f))) (q (q (w 0xa01ec03d0005 0x2e8c001406580ca 0x6e60dc800283bf 0x9920a6c14d0005) (w 0x14a400141f180b2 0x3ee07d800283e7 0xa0a7c14f0005 0x68400141f9904e)) (q (w 0x7ee26c80028343 0xa0aac1550005 0x56c00141fd8606 0x7fe11b800282b7) (w 0xa0abc1570005 0x16402a4003893a 0x56c2e584d280ab 0x52410240598156)))) (q (q (q (w 0x2ae126852b0a3a 0x5a2022c0451045 0x4134879405980b2 0x16fc1168fca8293) (w 0x16ec18e90de82b7 0xbe419e84208403 0x38b449e42058d86 0x78649281e1113e)) (q (w 0x104a103c3890601 0xde4008420997fe 0x2e433480fc8417 0x348435385028173) (w 0xbe437980f10012 0x3af477d81c7007a 0x305432a80e681e3 0x39607285330e5e))) (q (q (w 0x39e09e81190855 0x263c4ae80711335 0x1ad44c74071a1da 0x1c40fd80e70046) (w 0x33c06684fd078a 0x1bc01b8ebd0cde 0x332011c01f07ae 0x8c2df80370cde)) (q (w 0x27405c82f88047 0xaa2011c0f10046 0x8c0bb4071a0c2 0x1f5422a8a4a8047) (w 0xebc1ad80711416 0x7c078835b12ba 0xd6c4cb83af0046 0x2572038c3af0046)))))) (q (q (q (q (q (w 0x8c07880b986b6 0x418445540cf875e 0x652073c01f06f2 0x39c8408b0307ae) (w 0x7c16883af06b6 0x43b422a8e0e81cf 0xd6c073802d054a 0x1c41d7802301e2)) (q (w 0x24ac00f80cf05a2 0x8e1d7802306b6 0x236c2bd822300ad 0x33c01188d51186) (w 0x8e148801f01e2 0xf14088804d10fd 0x123c04080cd18a6 0x257400f88870ad2))) (q (q (w 0x8c130806b1dea 0x24944b38223118e 0xebc05c801f01e2 0x1614442405781e2) (w 0x31640408569014a 0xe441b7810321da 0x1e743ea80ed1496 0x7dc3db8a0b07ae)) (q (w 0x35c111881f193a 0x223a038c01f05a2 0x33458c83c5009a 0x221c2b4848f0102) (w 0x1ac2918071132a 0xb4401180f104c2 0x292038c01f00ae 0x7c06b8c9d00a2)))) (q (q (q (w 0xebc038835b20c2 0x7c02b802301e2 0x3343a88c1480a3 0x24ac353848f0ce6) (w 0x8c1d7806b19ce 0x24aa038c051036a 0xebc028807106b6 0x13444388ca80a3)) (q (w 0x3b465c839110ea 0x3bb450583d70faa 0x984035881f03ee 0x15c16880d70046) (w 0x14446188d50446 0x1dbc0f84023803e 0xd6c465404d8502 0xa441d780510046))) (q (q (w 0xc241b883528047 0x37c011817680a3 0x15e08b830e8047 0x10c08680c50075) (w 0x10ac6bb817308ae 0x98403784210722 0x41c0bc827300c2 0x1a400f803d038e)) (q (w 0x5e4097403b81ae 0x282c3ea80148087 0x57c1a1881f038e 0x1a1c7bf8ebd04c2) (w 0x7c0bb806916ee 0x2bc0cc896c802b 0x25a443f83ad143a 0x2d426280c880e3))))) (q (q (q (q (w 0x41fc353848f089e 0xdbc1bc810513a2 0x9cc1c88071082e 0x47440b87d521da) (w 0x1ecc505810d0222 0x35c1568a730076 0xee00f822302ee 0x383c22a846f0149)) (q (w 0x265c4ae8c9d110a 0xb42b490ed007a 0x5dc06b803b0102 0x88c1098167075e) (w 0x19f40c0403b803e 0x71c46d83431ed2 0x3d2038c8d70436 0x21d40af81b70cfa))) (q (q (w 0x231c4558cb90c96 0x282c3ea882500e2 0x235c00f8223055a 0x2042b488ca80e3) (w 0x5401d88dd00e2 0xebc011873900ee 0x5dc03484f8802b 0x248425090ec8077)) (q (w 0x170c536800509ae 0x11ec4ae848f019a 0x1600f82c30086 0x14038c2d10521) (w 0x1ce401d8177003e 0x1600a82c30046 0x1a402184f90961 0x54161800511ba)))) (q (q (q (w 0xcd439c8023003e 0x123c0a8842a800b 0x563538b6700f2 0xb0c13082050315) (w 0x1ed483082ad055e 0xf401681b10f36 0x3af403c8163003e 0x29e406e85168047)) (q (w 0xee34e8b770d0e 0xbc02880570865 0x2644479908d05a2 0x22c4cb895d20c2) (w 0x88c27a82ac805f 0x3af400f804380ee 0xebc0bb803b0046 0x58c63f879b0f6a))) (q (q (w 0x1ed43ea802f000a 0x1e643cd87950ef2 0x3af40b1801f18fe 0x140bb803b0046) (w 0x1ed4021402f875e 0x43b401681b10f36 0x3af4011803b005e 0x140b183af003e)) (q (w 0x40c405a402382ee 0x5418a809b098a 0x1e43f486a7091e 0xec46588d700ea) (w 0x141d7803d005a 0x5600f802302ee 0x19f440f8a470d79 0xc543398261098a))))))))) (q (q (q (q (q (q (q (w 0x232c353848f06b6 0xec3f488d705a2 0x54463807900ea 0xebc00f802311aa) (w 0x9419a8177000a 0x12540378606800b 0x8e02e8168802b 0x5404a82991d29)) (q (w 0xbe06d807500de 0xa01dc0d90009 0x4d423180d31b02 0x10740208dbd015e) (w 0xb414881f30376 0xec001c01f02ea 0x1060bb8005004a 0x11c0228c5103dd))) (q (q (w 0x10e00f802302ea 0x1d400a87570129 0x5f200ac06f01b6 0x54c06c81bb0086) (w 0x10400f8015005a 0x7fa020c025000a 0x104148404380d6 0x54475404182ee)) (q (w 0x7c0ba80470006 0xe0bb81c10342 0x11b426a81eb0195 0x16fc06181470a02) (w 0xc023802308e6 0x5dc01280050082 0x4040c786068007 0x10603580d10d1e)))) (q (q (q (w 0x5fc079839901c9 0x68447a905d031a 0x6840fc82df000a 0x67c00f80150082) (w 0x1ce44ce8025000a 0x242c1b781848083 0x1ad400c85590256 0x26544c7899b131a)) (q (w 0x11c4ae8153003e 0xc0128005132e 0x29200ccefb0082 0x1402384cf080a) (w 0x1677d80190006 0x3b9c26280271e75 0x221427181e50186 0x266c4c6863f053a))) (q (q (w 0xec16889951322 0x140018025003e 0x3bec4cb80190b7e 0x2582001c0df1196) (w 0xa002c0470236 0x80c0d940039d7a 0x55420e80010033 0x6001807b21da)) (q (w 0x36fc049817b01ed 0xc03d801f0002 0x43cc79a80b08003 0x43b400f81290906) (w 0x54012800103ea 0xc03d805901ae 0x9e09c80928003 0x7c0588e7d21e5))))) (q (q (q (q (w 0x10683081f68077 0x5fc0ef83d704c2 0x11600f82d11cfa 0x1460ef860d0139) (w 0x6541eb90611605 0x19bc01b405785a2 0x14437981ab00ae 0x204028806105a2)) (q (w 0x2574168804521e6 0x9400f80190522 0x102022c003034a 0x594209404185a2) (w 0x224449b897506ee 0x2741eb80411362 0x984334815f05f2 0x6cc09e810d12ba))) (q (q (w 0x1140048093039a 0x42988003003e 0x116001807b004a 0x640b8811f03e9) (w 0x7c001803b0162 0x33e432a85228077 0x11bc0af840d21e6 0x4f40fa8669024a)) (q (w 0x6cc035805901ae 0xc0d2803b0012 0x11427b80010a62 0x2da01dc00300f6) (w 0x5402481f90cde 0x10c0d04045803e 0xec01b807b008a 0xc0008531004a)))) (q (q (q (w 0x4540b28cb88003 0x6409990f28077 0xc0d2801f0162 0x3af40008efa8087) (w 0x224437d88728003 0x1165558377112e 0x6600181a50031 0x4cc085850d007d)) (q (w 0x280405f403f8006 0x1f543eb899b1256 0x12616888d11756 0x2222007c00f009d) (w 0x1f5c4da892f0036 0xb444688bab0092 0x3c148800112ba 0x43b200dc01f0006))) (q (q (w 0x6e00c801b007e 0x1b0c075814102c1 0x14401581f5075a 0x43cc01180d704e6) (w 0x4e40138177005a 0xae0048003003e 0x282c4cd801d10c1 0x49487980810556)) (q (w 0x25741688049039a 0xb4401590ed131e 0x984000895d003e 0xc00d80090366) (w 0xc03d8ebd132e 0x61c068800a8037 0x7e40c8813102da 0x1ce44b780a909fe)))))) (q (q (q (q (q (w 0x4002800300ca 0x7e402840058036 0x7c0bb802d002a 0x2040a4400b8006) (w 0x2a40fc805103be 0x1c4001801f0016 0x16002801b003e 0x44c81e80231d21)) (q (w 0x266a005c03102ee 0x5640785f10f2e 0xaac1eb82610241 0x764fc877f211a) (w 0x2c00e8015131d 0x43cc04080930492 0x24c15b847b026e 0x4dc8798aed0492))) (q (q (w 0x4dc12489970012 0x4001801f000a 0x6001807b0036 0x168308f291109) (w 0x10a000c0df0001 0x2e023800303a6 0x400ac03d1df5 0xbe2005c0010016)) (q (w 0x71c0a0842102e6 0x9c0bb8047018e 0xc005801f0012 0x1b7c0c0401b8002) (w 0x5dc0238687038e 0x2c00480010036 0xc03d8001002a 0x5141fc40019d7a)))) (q (q (q (w 0x1bfc00c400b808e 0x5600181a901b6 0x400181d50085 0x3b1401780f68037) (w 0x16fc00d813b06c2 0xc29883e3002a 0x375200ac0010fee 0x28c77d401b80a6)) (q (w 0x400f80190036 0x6600180150152 0x2dc826805321e5 0x54054801903f2) (w 0x3af40008003003e 0x11ec02281e0802b 0x6e2b781128033 0x1534280815b02ed))) (q (q (w 0x6cc79a87f707c6 0x4e4879801b0012 0x6e00a80010006 0x28a013c15d0145) (w 0x1a1c2df8759074a 0x2400d8027804e 0xc000801503aa 0x5400480391df6)) (q (w 0x1fdc1f1401b8036 0x43cc000801f029a 0x9c77d402b8006 0x75400480070056) (w 0x5400d81370492 0xc03d80030002 0x199c2cb80988003 0xeac3ad80630306))))) (q (q (q (q (w 0x185c0cd806d035a 0xd2001c4c305fa 0x415f80e300fe 0x268308c9c800f) (w 0x24aa00ac0010095 0x257446588850012 0x37c148801f004a 0x1ec02f4009802a)) (q (w 0x77c826805e802b 0x65c00080c100f6 0x10aa00dc0c10012 0x3ec27080f90272) (w 0x24013c07b049a 0xec4cb402b8002 0x263c442892b0432 0x43b44ae801f00f6))) (q (q (w 0x9a015c0090056 0x37c015402d8002 0xbe002801e8057 0x14018c1151109) (w 0x1f54553892b003e 0x101487680030032 0x7543fb81cb004e 0x17844ae801f00f6)) (q (w 0x2400080df0056 0x2eac556802e8007 0x257423d8031000b 0x9c87681d5003e) (w 0xac00180250002 0x18f450c40198012 0xb3c26d886f1792 0x454002801f0586)))) (q (q (q (w 0x2214000807b0402 0x9400c869d03aa 0x24000802721da 0x24ac001802b12ba) (w 0x5ba001c0010036 0x14ec2288d030122 0xafc2c4841f035e 0x1a9c000804b003e)) (q (w 0x124422e81a2800b 0x62422181af00e6 0x1a9c00082bf000a 0xe75e8002800b) (w 0x230c467801311b5 0xcc2b440098d0e 0xcea009c00100f6 0x123c2b480e1014e))) (q (q (w 0x28400cc00100f6 0x60432f85668037 0x266a015c03d00b6 0xbe03e88371ff6) (w 0x108417982ed0379 0x1bc4147802f06de 0x10a40f689950056 0x8c12680ff0fc6)) (q (w 0xa440638741003e 0x1a9401e808501be 0x25c001800100b6 0x4001803d008e) (w 0xc03f803c8047 0x70a011c0230002 0x3bc09f839f0cd6 0xc02384cd0ac2))))))) (q (q (q (q (q (q (w 0x263a015c001049a 0x154407802f8bda 0x221400f80010222 0x107404785ad1196) (w 0x9344ca802b0aa6 0x25c0008037004a 0xd60008003008e 0x207430f863f1335)) (q (w 0x88c000811100aa 0x2ac3008885003e 0x11c12680f9132a 0x37c14880250046) (w 0x232c01a80010006 0xc0238001012e 0x303c7518860806b 0x86402a880f14a2))) (q (q (w 0x7c4cb8995131e 0x221400190ed0002 0x8c06f88cb1256 0xc0238035125a) (w 0x15b40154023804a 0x940008fd7084e 0x7a48b2402b8046 0x11c83089c914e6)) (q (w 0xac4968023003e 0xc06f8025008e 0x9c011cebd1196 0xd3c0ce40278002) (w 0x23405985d303be 0xae33584890cde 0x263c0188219021d 0x8c0e4807b0056)))) (q (q (q (w 0xf400080370d4e 0x9c001804721da 0x1f241b6899a8057 0x26542128c0f101e) (w 0xf401281c9003e 0xac013800321da 0xae4c788850046 0x1ec015800b0031)) (q (w 0x75c01380230006 0x24aa005c0030046 0x2c01380250036 0xe00180470046) (w 0x8540d6868f0afd 0xc00086fd0336 0xc00084c30052 0x3af407c88f48017))) (q (q (w 0xc29f824d037e 0x10f410340198002 0x8e08e88ca8037 0x2672013d0611c1d) (w 0x257416888a91c3e 0x226c20581088053 0x1cd431e88f3133a 0x9c1b7837506e2)) (q (w 0xa416885570aaa 0x263c4cb88cb12ba 0xa44cb402b803e 0x7c4c7802b0aa6) (w 0x94005801921da 0x13402040299256 0x22441786bb0e92 0x23cc4ce8a7300aa))))) (q (q (q (q (w 0x18f483089951322 0xdbc1ba83710e6a 0x7c4ae82d1004e 0x94876800b0002) (w 0x43b401180191196 0x17240a740238032 0x11bc01189968057 0x24ac00180290056)) (q (w 0x4ac78240239d7a 0x14641cd81d902ae 0xa600080030182 0x8e01480df0045) (w 0x93407c856111e9 0x29fc01740298002 0x2ec22486231036 0x2ac0a18601025a))) (q (q (w 0x122404780e90b5a 0xa42a983ad0aea 0x93409180f9132a 0x7c01180030002) (w 0x1154013402b804a 0x43b400f895d05a2 0x9401589971196 0xae75e892b0046)) (q (w 0x1c7c27c87451339 0x156416183d7107a 0x266c013820900aa 0x257422a9061132a) (w 0x43b408e8001003e 0x94011802b1a46 0x64c2904027931e 0x242ac88dd0e96)))) (q (q (q (w 0x231c32588cf11b6 0x348c876869d004e 0x3af449580230056 0x23a004c0010096) (w 0x48c01483ad0b8e 0x8e0018001049a 0x9e2db8a830df5 0x1f54553906106ad)) (q (w 0xae4cd83791496 0x79400f81dd02b1 0xf7c718402f8006 0x11ec53980811dce) (w 0x160c000801f0036 0x2400181e50bc2 0x9841fd800c8037 0x3b9c0088c5306de))) (q (q (w 0xbc111801b0966 0x1784000801f023a 0xcd4004800303ca 0x3600c90ed0016) (w 0x1e8a002c005000d 0x91c16380ff06e6 0x88c04388510022 0x25b44b3885b023a)) (q (w 0x7c4748963124a 0x5ac59240078002 0x7c34e868700ce 0x1400181e50002) (w 0x7c01589968023 0x5c010401b823a 0x5e00285bf0002 0x4400b801b1255)))))) (q (q (q (q (q (w 0x43b40808005000e 0x1d040f2807f0b7e 0x3400480030002 0xf7c18e8c0c800b) (w 0x4019895d1c62 0x3e40a140078012 0x14f42b8824d015a 0x38ba008c0030002)) (q (w 0x88c1058a73059e 0x7740f28ee702b2 0x7c001814b023a 0x448768ebd1256) (w 0x240028025000e 0x4025903f001a 0x140e68002800b 0x260168004800f))) (q (q (w 0x7c001800f11e9 0xb6c3ab8678801b 0x3e424a85c500de 0x27a007c197034e) (w 0x7f4040801d101e 0x7c007800d024a 0x11ec00280030002 0x43b44c7895d056e)) (q (w 0x1c00f800b0012 0x2572004cebd132e 0x22a2005c0050026 0x7c0138003038a) (w 0x2c002899d131e 0x265c0048007056e 0xc0e880df1d7a 0x49c00a4007800a)))) (q (q (q (w 0xc0008005000e 0x14011803c800b 0xa003cebd004a 0x22a2004c00503c6) (w 0x44c43ca88031a7e 0x2f4495800b9dce 0x644ce82b721da 0x11c00181db01be)) (q (w 0x240128007000a 0x2074311400d803e 0x2ec0b1844922b2 0xeb4300812d01aa) (w 0xa405581430446 0x93409180f9132a 0x1c0018001012e 0x3400f80091dce))) (q (q (w 0x60028047004a 0x47404181b91329 0x263c15b8ee70016 0x94002801f0012) (w 0x1c4ce88cb1256 0x14023800121da 0x203c3cf91308003 0x140ed80028017)) (q (w 0x263c0058766801f 0x7c0048ee7000e 0x3c0068d2321da 0x14023892b0002) (w 0x3af40028003039e 0x25cc001800503ce 0x1d7a 0x0))))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h39 h55 h59 h61 h80 h95 h109 h117 h123 h125 h128
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577069 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 (R u65 Z859 65) 82),Z1542,Z2488⟩,⟨⟨Z300,Z3926,Z300,Z300⟩,(R u18 Z1083 18),Z1850,Z2768⟩,⟨⟨Z497,Z4006,Z497,Z497⟩,Z1233,(R u109 Z2091 109),Z2995⟩,⟨⟨Z658,Z4096,Z658,Z658⟩,Z1412,Z2267,Z3341⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3816,(R u1 Z99 1),(R u1 Z99 1)⟩,Z934,(R (R Z1654 u95 95) u128 128),(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z341,Z3945,Z341,Z341⟩,Z1130,(R u98 Z1936 98),(R u127 Z2840 127)⟩,⟨⟨Z541,Z4032,Z541,Z541⟩,Z1273,(R u98 Z2148 98),(R Z3095 u59 59)⟩,⟨⟨(R u80 Z710 80),Z4117,(R u80 Z710 80),(R u80 Z710 80)⟩,Z1436,(R u109 Z2320 109),Z3488⟩⟩,⟨⟨⟨Z172,Z3868,Z172,Z172⟩,Z967,(R u98 Z1739 98),Z2655⟩,⟨⟨(R u80 Z384 80),Z3963,(R u80 Z384 80),(R u80 Z384 80)⟩,(R Z1181 u95 95),Z2009,Z2897⟩,⟨⟨Z560,Z4051,Z560,Z560⟩,(R u82 Z1322 82),Z2203,Z3177⟩,⟨⟨Z768,Z4150,Z768,Z768⟩,(R Z1468 u31 31),(R u109 Z2359 109),Z3572⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3906 u39 39),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1023,Z1794,(R u117 Z2729 117)⟩,⟨⟨(R u1 Z423 1),Z3983,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1213,Z2047,Z2947⟩,⟨⟨Z615,Z4070,Z615,Z615⟩,Z1381,Z2239,(R Z3228 u125 125)⟩,⟨(R u80 Z819 80),Z1513,(R u127 Z2425 127),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R Z900 u2 2) 18),Z1551,(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z314,Z3931,Z314,Z314⟩,(R u18 Z1094 18),(R u117 (R u109 Z1886 109) 117),(R u117 Z2782 117)⟩,⟨⟨(R Z510 u66 66),Z4013,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1239,Z2100,Z3003⟩,⟨⟨(R u109 Z664 109),Z4101,(R u109 Z664 109),(R u109 Z664 109)⟩,Z1420,Z2272,Z3434⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,(R u1 Z104 1),(R u1 Z104 1)⟩,Z949,(R u34 (R u1 Z1669 1) 34),Z2624⟩,⟨⟨Z345,(R Z3949 u39 39),Z345,Z345⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z1943 98),(R u127 (R u117 Z2847 117) 127)⟩,⟨⟨Z545,Z4037,Z545,Z545⟩,Z1282,(R u98 Z2158 98),Z3113⟩,⟨⟨Z724,Z4122,Z724,Z724⟩,Z1440,(R (R u109 Z2327 109) u125 125),Z3495⟩⟩,⟨⟨⟨Z185,Z3881,Z185,Z185⟩,(R u18 Z982 18),Z1746,Z2680⟩,⟨⟨Z391,Z3968,Z391,Z391⟩,Z1186,Z2026,(R Z2906 u128 128)⟩,⟨⟨Z564,Z4056,Z564,Z564⟩,(R u82 Z1331 82),(R Z2217 u123 123),(R u61 Z3186 61)⟩,⟨⟨(R u80 Z806 80),Z4155,(R u80 Z806 80),(R u80 Z806 80)⟩,Z1490,(R u109 Z2364 109),Z3579⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3912,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1052,Z1799,(R u117 Z2736 117)⟩,⟨⟨(R u65 Z437 65),Z3987,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1217,Z2054,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z621,Z4075,Z621,Z621⟩,(R Z1391 u123 123),Z2252,Z3318⟩,⟨(R u80 Z823 80),Z1528,Z2446,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3771,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z906 82),(R (R Z1628 u31 31) u64 64),(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z330,Z3936,Z330,Z330⟩,(R u82 Z1109 82),(R u109 Z1893 109),(R u117 Z2789 117)⟩,⟨⟨Z518,Z4017,Z518,Z518⟩,Z1259,(R u109 Z2109 109),Z3015⟩,⟨⟨Z680,(R Z4106 u39 39),Z680,Z680⟩,Z1425,(R u109 Z2304 109),Z3449⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3848,(R u65 Z126 65),(R u65 Z126 65)⟩,Z953,(R u98 (R u65 Z1695 65) 98),(R Z2641 u123 123)⟩,⟨⟨Z349,Z3954,Z349,Z349⟩,Z1156,(R u98 Z1950 98),Z2859⟩,⟨⟨Z550,Z4042,Z550,Z550⟩,(R u18 Z1290 18),Z2170,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z4137,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,Z1446,Z2342,Z3536⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3898,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1000 82),Z1778,Z2691⟩,⟨⟨(R u80 Z399 80),Z3973,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1191,Z2031,(R Z2911 u128 128)⟩,⟨⟨(R u80 Z592 80),Z4061,(R u80 Z592 80),(R u80 Z592 80)⟩,Z1341,(R Z2222 u123 123),Z3220⟩,⟨⟨(R u80 Z810 80),Z4163,(R u80 Z810 80),(R u80 Z810 80)⟩,(R (R Z1497 u95 95) u125 125),Z2375,Z3591⟩⟩,⟨⟨⟨Z275,Z3917,Z275,Z275⟩,(R u117 Z1059 117),(R u98 Z1826 98),(R u117 Z2745 117)⟩,⟨⟨(R u65 Z446 65),Z3992,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1224,Z2058,Z2965⟩,⟨⟨Z647,(R Z4079 u39 39),Z647,Z647⟩,Z1395,Z2256,Z3324⟩,⟨(R u80 Z827 80),Z1533,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3697⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3789,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z912 82),Z1643,Z2594⟩,⟨⟨Z334,Z3940,Z334,Z334⟩,(R u82 Z1120 82),(R u34 Z1916 34),Z2799⟩,⟨⟨Z525,Z4023,Z525,Z525⟩,Z1265,(R u34 Z2134 34),Z3091⟩,⟨⟨(R u80 Z701 80),(R Z4111 u39 39),(R u80 Z701 80),(R u80 Z701 80)⟩,Z1429,(R u109 Z2311 109),Z3463⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R u65 Z130 65),(R u65 Z130 65)⟩,Z963,(R u98 Z1732 98),(R Z2645 u123 123)⟩,⟨⟨Z360,Z3959,Z360,Z360⟩,(R Z1177 u95 95),Z2005,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z556,Z4047,Z556,Z556⟩,(R u18 Z1303 18),(R (R Z2196 u47 47) u59 59),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨(R u80 Z752 80),Z4142,(R u80 Z752 80),(R u80 Z752 80)⟩,(R u61 Z1457 61),(R Z2354 u45 45),Z3543⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3902,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1010 82),Z1789,Z2696⟩,⟨⟨(R u1 Z415 1),Z3978,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1202,Z2042,(R u61 Z2919 61)⟩,⟨⟨(R u80 Z603 80),Z4065,(R u80 Z603 80),(R u80 Z603 80)⟩,(R (R Z1367 u31 31) u59 59),Z2229,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u80 Z814 80),Z4167,(R u80 Z814 80),(R u80 Z814 80)⟩,Z1502,(R u127 Z2416 127),Z3617⟩⟩,⟨⟨⟨Z289,Z3921,Z289,Z289⟩,(R u117 Z1069 117),(R u98 Z1837 98),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨(R u65 Z452 65),Z3999,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1228,Z2062,Z2978⟩,⟨⟨(R u109 Z653 109),Z4086,(R u109 Z653 109),(R u109 Z653 109)⟩,Z1401,Z2261,Z3333⟩,⟨(R u18 (R u1 Z833 1) 18),Z1538,Z2472,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3758,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u82 (R u65 Z862 65) 82),Z1545,(R Z2513 u53 53)⟩,⟨⟨Z302,Z3927,Z302,Z302⟩,(R u18 Z1087 18),(R u109 Z1880 109),(R Z2776 u53 53)⟩,⟨⟨Z498,Z4010,Z498,Z498⟩,Z1234,Z2093,Z2997⟩,⟨⟨(R u109 Z659 109),Z4097,(R u109 Z659 109),(R u109 Z659 109)⟩,Z1413,Z2268,Z3352⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,(R u1 Z100 1),(R u1 Z100 1)⟩,Z935,Z1659,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z342,Z3946,Z342,Z342⟩,Z1135,(R u98 Z1937 98),(R u127 Z2841 127)⟩,⟨⟨Z542,Z4034,Z542,Z542⟩,Z1274,(R u98 Z2151 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u80 Z713 80),Z4118,(R u80 Z713 80),(R u80 Z713 80)⟩,Z1437,(R (R u109 Z2323 109) u125 125),Z3489⟩⟩,⟨⟨⟨Z174,Z3870,Z174,Z174⟩,Z970,(R u98 Z1740 98),Z2665⟩,⟨⟨Z386,Z3964,Z386,Z386⟩,Z1182,Z2010,Z2898⟩,⟨⟨Z561,Z4052,Z561,Z561⟩,(R u82 Z1323 82),Z2205,(R u61 Z3183 61)⟩,⟨⟨(R Z776 u95 95),Z4151,(R Z776 u95 95),(R Z776 u95 95)⟩,Z1478,(R u109 Z2361 109),Z3575⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3909,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1025,Z1795,(R u117 Z2730 117)⟩,⟨⟨(R u1 Z424 1),Z3984,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1214,Z2051,Z2948⟩,⟨⟨Z618,Z4071,Z618,Z618⟩,(R Z1388 u95 95),Z2240,(R u127 Z3260 127)⟩,⟨(R u80 Z820 80),Z1514,(R u127 Z2427 127),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z901 82),Z1552,(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨Z317,Z3932,Z317,Z317⟩,(R u82 Z1103 82),(R u109 Z1887 109),(R u117 Z2783 117)⟩,⟨⟨(R Z511 u66 66),Z4014,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1247,(R u109 Z2102 109),Z3004⟩,⟨⟨Z665,Z4102,Z665,Z665⟩,Z1421,Z2274,Z3437⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R u65 Z115 65),(R u65 Z115 65)⟩,Z950,(R u98 (R u65 Z1689 65) 98),Z2626⟩,⟨⟨Z346,Z3950,Z346,Z346⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z1944 98),(R u127 Z2849 127)⟩,⟨⟨Z546,(R Z4038 u39 39),Z546,Z546⟩,Z1285,(R u98 Z2160 98),Z3117⟩,⟨⟨Z735,Z4123,Z735,Z735⟩,Z1441,(R (R u109 Z2328 109) u125 125),Z3496⟩⟩,⟨⟨⟨Z186,Z3895,Z186,Z186⟩,(R u82 Z997 82),Z1754,Z2681⟩,⟨⟨(R u80 Z393 80),(R Z3969 u39 39),(R u80 Z393 80),(R u80 Z393 80)⟩,Z1187,Z2028,(R Z2907 u128 128)⟩,⟨⟨Z565,Z4057,Z565,Z565⟩,(R u82 Z1332 82),(R Z2219 u123 123),(R u61 Z3187 61)⟩,⟨⟨(R u80 Z807 80),Z4156,(R u80 Z807 80),(R u80 Z807 80)⟩,(R Z1494 u95 95),(R u109 Z2365 109),Z3581⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3914,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u117 Z1053 117),(R u34 Z1800 34),(R u117 Z2738 117)⟩,⟨⟨(R u65 Z440 65),Z3988,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1218,Z2055,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z630,Z4076,Z630,Z630⟩,(R (R Z1392 u95 95) u123 123),Z2253,Z3319⟩,⟨(R u80 Z824 80),Z1529,(R (R Z2457 u16 16) u47 47),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3774,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z907 82),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z331,Z3937,Z331,Z331⟩,(R u82 Z1113 82),(R u117 Z1894 117),Z2793⟩,⟨⟨Z519,Z4019,Z519,Z519⟩,Z1260,Z2114,Z3016⟩,⟨⟨Z681,(R Z4107 u39 39),Z681,Z681⟩,Z1426,(R u109 Z2306 109),Z3458⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3849,(R u65 Z127 65),(R u65 Z127 65)⟩,Z960,(R u34 (R Z1729 u2 2) 34),(R Z2642 u123 123)⟩,⟨⟨Z350,Z3955,Z350,Z350⟩,Z1158,Z1955,Z2872⟩,⟨⟨Z551,Z4043,Z551,Z551⟩,(R u18 Z1296 18),(R (R Z2191 u47 47) u59 59),(R Z3121 u123 123)⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z4138,(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,Z1447,Z2343,Z3539⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3899,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1007 82),Z1779,Z2692⟩,⟨⟨Z402,Z3974,Z402,Z402⟩,Z1192,Z2039,Z2912⟩,⟨⟨(R u80 Z596 80),Z4062,(R u80 Z596 80),(R u80 Z596 80)⟩,(R (R Z1363 u31 31) u59 59),Z2223,Z3221⟩,⟨⟨(R u80 Z811 80),Z4164,(R u80 Z811 80),(R u80 Z811 80)⟩,(R Z1498 u125 125),Z2381,Z3613⟩⟩,⟨⟨⟨Z276,Z3918,Z276,Z276⟩,Z1063,(R u98 Z1827 98),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R u65 Z447 65),(R Z3993 u39 39),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1225,Z2059,Z2966⟩,⟨⟨(R u109 Z648 109),(R Z4080 u39 39),(R u109 Z648 109),(R u109 Z648 109)⟩,Z1398,Z2257,Z3325⟩,⟨(R u80 Z828 80),Z1534,Z2466,Z3703⟩⟩⟩,⟨⟨⟨⟨Z88,Z3791,Z88,Z88⟩,(R u82 Z914 82),(R u80 Z1644 80),Z2604⟩,⟨⟨Z335,Z3941,Z335,Z335⟩,(R u82 Z1121 82),(R u34 Z1917 34),Z2805⟩,⟨⟨Z530,Z4025,Z530,Z530⟩,Z1267,(R u34 Z2135 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z704,(R Z4112 u39 39),Z704,Z704⟩,Z1430,(R u109 Z2313 109),Z3464⟩⟩,⟨⟨⟨Z139,Z3861,Z139,Z139⟩,Z964,(R u98 Z1735 98),(R Z2646 u123 123)⟩,⟨⟨Z363,Z3960,Z363,Z363⟩,Z1178,Z2006,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z557,Z4048,Z557,Z557⟩,(R u18 Z1305 18),Z2197,(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨(R u80 Z754 80),Z4146,(R u80 Z754 80),(R u80 Z754 80)⟩,(R u61 Z1465 61),(R u109 Z2356 109),Z3559⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3903,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1011 82),Z1790,Z2697⟩,⟨⟨(R u1 Z417 1),Z3979,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1210,Z2043,Z2922⟩,⟨⟨(R u80 Z604 80),Z4066,(R u80 Z604 80),(R u80 Z604 80)⟩,Z1369,Z2230,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u80 Z815 80),Z1503,(R u127 (R u109 Z2420 109) 127),Z3618⟩⟩,⟨⟨⟨Z293,Z3923,Z293,Z293⟩,Z1070,(R u98 Z1838 98),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨Z455,Z4000,Z455,Z455⟩,Z1229,Z2063,Z2990⟩,⟨⟨(R u109 Z654 109),Z4089,(R u109 Z654 109),(R u109 Z654 109)⟩,Z1403,Z2262,Z3335⟩,⟨(R u18 (R u1 Z836 1) 18),Z1539,(R u80 Z2474 80),Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3759,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R u65 Z864 65) 82),Z1546,(R u117 Z2525 117)⟩,⟨⟨Z305,(R Z3928 u39 39),Z305,Z305⟩,(R u18 Z1088 18),(R u117 Z1881 117),(R Z2778 u53 53)⟩,⟨⟨(R Z507 u66 66),Z4011,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1235,Z2094,Z2998⟩,⟨⟨(R u109 Z660 109),Z4098,(R u109 Z660 109),(R u109 Z660 109)⟩,Z1414,Z2269,Z3399⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3826,(R u1 Z101 1),(R u1 Z101 1)⟩,Z936,(R u34 (R u1 Z1663 1) 34),Z2621⟩,⟨⟨Z343,Z3947,Z343,Z343⟩,Z1141,(R u98 Z1938 98),(R u127 (R u117 Z2843 117) 127)⟩,⟨⟨Z543,Z4035,Z543,Z543⟩,Z1277,(R u98 Z2154 98),Z3111⟩,⟨⟨Z716,Z4120,Z716,Z716⟩,Z1438,(R (R u109 Z2325 109) u125 125),Z3491⟩⟩,⟨⟨⟨Z176,Z3874,Z176,Z176⟩,(R u18 Z972 18),(R u98 Z1742 98),Z2678⟩,⟨⟨(R u80 Z387 80),Z3965,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1184,Z2011,Z2901⟩,⟨⟨Z562,(R Z4053 u39 39),Z562,Z562⟩,(R u82 Z1325 82),Z2211,(R u61 Z3184 61)⟩,⟨⟨(R u80 Z804 80),Z4152,(R u80 Z804 80),(R u80 Z804 80)⟩,Z1479,(R u109 Z2362 109),Z3577⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3910,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1048 u53 53),Z1796,(R u117 Z2732 117)⟩,⟨⟨(R u1 Z426 1),Z3985,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1215,Z2052,Z2958⟩,⟨⟨Z619,Z4072,Z619,Z619⟩,(R (R Z1389 u95 95) u123 123),Z2242,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u80 Z821 80),Z1516,(R u127 Z2428 127),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z902 82),Z1606,(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z328,Z3933,Z328,Z328⟩,(R u82 Z1107 82),(R u117 Z1888 117),(R u117 Z2787 117)⟩,⟨⟨Z512,Z4015,Z512,Z512⟩,Z1248,(R u109 Z2103 109),Z3010⟩,⟨⟨Z671,(R Z4103 u39 39),Z671,Z671⟩,Z1423,Z2275,Z3439⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3831,(R u65 Z116 65),(R u65 Z116 65)⟩,Z951,(R u98 (R u65 Z1692 65) 98),Z2627⟩,⟨⟨Z347,Z3952,Z347,Z347⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z1948 98),(R u127 Z2850 127)⟩,⟨⟨Z547,Z4039,Z547,Z547⟩,Z1286,(R u98 Z2161 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4134,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,Z1442,Z2329,Z3517⟩⟩,⟨⟨⟨Z187,Z3896,Z187,Z187⟩,(R u82 Z998 82),(R Z1769 u39 39),Z2682⟩,⟨⟨Z395,Z3970,Z395,Z395⟩,Z1189,Z2029,(R Z2909 u128 128)⟩,⟨⟨(R Z588 u16 16),Z4058,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u82 Z1334 82),(R Z2220 u123 123),Z3196⟩,⟨⟨(R u80 Z808 80),Z4157,(R u80 Z808 80),(R u80 Z808 80)⟩,(R (R Z1495 u95 95) u125 125),Z2367,Z3582⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3915,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1057,(R u34 Z1803 34),(R u117 Z2739 117)⟩,⟨⟨(R u65 Z441 65),Z3990,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1222,Z2056,(R Z2963 u125 125)⟩,⟨⟨Z632,Z4077,Z632,Z632⟩,(R (R Z1393 u95 95) u123 123),Z2254,Z3321⟩,⟨(R u80 Z825 80),Z1530,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z909 82),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z332,Z3938,Z332,Z332⟩,(R u82 Z1115 82),(R u117 (R u109 Z1898 109) 117),Z2794⟩,⟨⟨Z522,Z4021,Z522,Z522⟩,Z1262,(R u34 Z2122 34),Z3017⟩,⟨⟨(R Z695 u16 16),(R Z4108 u39 39),(R Z695 u16 16),(R Z695 u16 16)⟩,Z1427,(R u109 Z2307 109),Z3460⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,Z961,(R u98 Z1730 98),Z2643⟩,⟨⟨Z352,Z3957,Z352,Z352⟩,Z1167,Z1990,Z2875⟩,⟨⟨Z554,Z4044,Z554,Z554⟩,(R u18 Z1297 18),(R (R Z2193 u47 47) u59 59),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4139,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,(R u61 Z1454 61),Z2344,Z3540⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3900,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1008 82),Z1780,Z2693⟩,⟨⟨(R u1 Z411 1),Z3975,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1197,Z2040,(R u61 Z2917 61)⟩,⟨⟨(R u80 Z597 80),Z4063,(R u80 Z597 80),(R u80 Z597 80)⟩,(R (R Z1364 u31 31) u59 59),Z2224,Z3222⟩,⟨⟨(R u80 Z812 80),Z4165,(R u80 Z812 80),(R u80 Z812 80)⟩,(R (R Z1499 u95 95) u125 125),(R u127 (R u109 Z2411 109) 127),Z3614⟩⟩,⟨⟨⟨Z283,Z3919,Z283,Z283⟩,(R u117 Z1064 117),(R u98 Z1828 98),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨(R u65 Z449 65),(R Z3994 u39 39),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1226,Z2060,Z2968⟩,⟨⟨(R u109 Z651 109),Z4082,(R u109 Z651 109),(R u109 Z651 109)⟩,Z1399,Z2258,Z3327⟩,⟨(R u80 Z829 80),Z1535,(R u80 Z2468 80),Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3792,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 (R Z916 u66 66) 82),(R u80 Z1646 80),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z336,Z3942,Z336,Z336⟩,Z1126,(R u34 Z1923 34),(R u127 (R u117 Z2834 117) 127)⟩,⟨⟨Z531,Z4027,Z531,Z531⟩,Z1268,(R u34 Z2137 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z705,(R Z4113 u39 39),Z705,Z705⟩,Z1432,(R u109 Z2315 109),Z3465⟩⟩,⟨⟨⟨Z159,Z3864,Z159,Z159⟩,Z965,(R u98 Z1736 98),Z2647⟩,⟨⟨Z372,Z3961,Z372,Z372⟩,(R Z1179 u95 95),Z2007,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z558,Z4049,Z558,Z558⟩,(R u82 Z1316 82),Z2198,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨(R u80 Z757 80),Z4147,(R u80 Z757 80),(R u80 Z757 80)⟩,(R u61 Z1466 61),(R u109 Z2357 109),Z3560⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3904,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1012 82),Z1791,Z2699⟩,⟨⟨(R u1 Z420 1),Z3980,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1211,Z2044,(R u61 Z2931 61)⟩,⟨⟨(R u80 Z609 80),(R Z4067 u39 39),(R u80 Z609 80),(R u80 Z609 80)⟩,Z1370,Z2233,(R (R Z3226 u125 125) u128 128)⟩,⟨(R u80 Z816 80),Z1504,(R u127 (R u109 Z2422 109) 127),Z3619⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3924,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1076,(R u98 Z1839 98),Z2753⟩,⟨⟨(R Z484 u2 2),Z4003,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1231,Z2064,Z2992⟩,⟨⟨Z656,Z4090,Z656,Z656⟩,Z1404,Z2265,Z3337⟩,⟨(R u18 (R u1 Z838 1) 18),Z1540,(R u80 Z2476 80),Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 (R u65 Z866 65) 82),Z1547,Z2538⟩,⟨⟨Z308,Z3929,Z308,Z308⟩,(R u18 Z1089 18),Z1882,(R u117 Z2781 117)⟩,⟨⟨(R Z509 u66 66),Z4012,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1236,(R u109 Z2096 109),Z3001⟩,⟨⟨(R u109 Z663 109),Z4100,(R u109 Z663 109),(R u109 Z663 109)⟩,Z1415,Z2271,Z3412⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3828,(R u1 Z102 1),(R u1 Z102 1)⟩,Z948,(R u34 (R u1 Z1668 1) 34),Z2623⟩,⟨⟨Z344,Z3948,Z344,Z344⟩,(R Z1150 u31 31),(R u98 Z1942 98),(R u127 (R u117 Z2846 117) 127)⟩,⟨⟨Z544,Z4036,Z544,Z544⟩,Z1280,(R u98 Z2157 98),Z3112⟩,⟨⟨Z722,Z4121,Z722,Z722⟩,Z1439,(R (R u109 Z2326 109) u125 125),Z3493⟩⟩,⟨⟨⟨Z184,Z3875,Z184,Z184⟩,(R u18 Z981 18),(R u98 (R Z1745 u66 66) 98),Z2679⟩,⟨⟨(R u80 Z388 80),Z3966,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1185,Z2025,Z2904⟩,⟨⟨Z563,Z4054,Z563,Z563⟩,(R u82 Z1329 82),Z2214,(R u61 Z3185 61)⟩,⟨⟨(R u80 Z805 80),Z4154,(R u80 Z805 80),(R u80 Z805 80)⟩,Z1481,(R u109 Z2363 109),Z3578⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3911,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1051,Z1798,(R u117 Z2733 117)⟩,⟨⟨(R u65 Z434 65),Z3986,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1216,Z2053,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z620,Z4073,Z620,Z620⟩,(R (R Z1390 u95 95) u123 123),Z2250,Z3317⟩,⟨(R u80 Z822 80),Z1527,Z2435,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3764,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z903 82),Z1617,(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z329,Z3934,Z329,Z329⟩,(R u82 Z1108 82),(R u117 (R u109 Z1892 109) 117),(R u117 Z2788 117)⟩,⟨⟨Z513,Z4016,Z513,Z513⟩,Z1251,Z2106,Z3013⟩,⟨⟨Z677,(R Z4105 u39 39),Z677,Z677⟩,Z1424,(R u109 Z2303 109),Z3445⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3832,(R u65 Z125 65),(R u65 Z125 65)⟩,Z952,(R u98 (R u65 Z1694 65) 98),Z2633⟩,⟨⟨Z348,Z3953,Z348,Z348⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z1949 98),(R u127 Z2852 127)⟩,⟨⟨Z548,Z4041,Z548,Z548⟩,Z1288,(R u98 Z2163 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z4135,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,Z1444,Z2341,Z3521⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3897,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z999 82),Z1777,Z2690⟩,⟨⟨(R u80 Z396 80),Z3972,(R u80 Z396 80),(R u80 Z396 80)⟩,Z1190,Z2030,(R Z2910 u128 128)⟩,⟨⟨(R Z590 u16 16),Z4059,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1337,(R Z2221 u123 123),(R Z3203 u64 64)⟩,⟨⟨(R u80 Z809 80),Z4162,(R u80 Z809 80),(R u80 Z809 80)⟩,(R (R Z1496 u95 95) u125 125),Z2369,Z3589⟩⟩,⟨⟨⟨Z244,Z3916,Z244,Z244⟩,(R u117 Z1058 117),(R u34 Z1812 34),(R u117 Z2742 117)⟩,⟨⟨(R u65 Z443 65),Z3991,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1223,Z2057,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z643 u45 45),Z4078,(R Z643 u45 45),(R Z643 u45 45)⟩,Z1394,Z2255,Z3323⟩,⟨(R u80 Z826 80),Z1532,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3787,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z910 82),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z333,Z3939,Z333,Z333⟩,(R u82 Z1119 82),Z1905,Z2795⟩,⟨⟨Z524,(R Z4022 u39 39),Z524,Z524⟩,Z1264,(R u34 Z2126 34),Z3071⟩,⟨⟨(R u80 Z700 80),(R Z4110 u39 39),(R u80 Z700 80),(R u80 Z700 80)⟩,Z1428,(R u109 Z2309 109),Z3462⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,(R u65 Z129 65),(R u65 Z129 65)⟩,Z962,(R u98 Z1731 98),(R Z2644 u123 123)⟩,⟨⟨Z353,Z3958,Z353,Z353⟩,(R Z1176 u95 95),Z2003,Z2878⟩,⟨⟨Z555,Z4046,Z555,Z555⟩,(R u18 Z1299 18),(R (R Z2195 u47 47) u59 59),(R Z3123 u128 128)⟩,⟨⟨(R u80 Z751 80),Z4140,(R u80 Z751 80),(R u80 Z751 80)⟩,(R u61 Z1456 61),Z2345,Z3542⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3901,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1009 82),Z1781,Z2695⟩,⟨⟨(R u1 Z414 1),Z3977,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1200,Z2041,(R u61 Z2918 61)⟩,⟨⟨(R u80 Z598 80),Z4064,(R u80 Z598 80),(R u80 Z598 80)⟩,(R (R Z1366 u31 31) u59 59),Z2228,Z3223⟩,⟨⟨(R u80 Z813 80),Z4166,(R u80 Z813 80),(R u80 Z813 80)⟩,Z1500,(R u127 Z2414 127),Z3616⟩⟩,⟨⟨⟨Z287,Z3920,Z287,Z287⟩,(R u117 Z1065 117),(R u98 Z1836 98),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u65 Z450 65),Z3996,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1227,Z2061,Z2977⟩,⟨⟨Z652,Z4085,Z652,Z652⟩,Z1400,Z2259,Z3328⟩,⟨Z830,Z1536,(R u80 Z2470 80),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3813,(R u1 Z92 1),(R u1 Z92 1)⟩,Z917,(R u80 Z1649 80),(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z340,Z3944,Z340,Z340⟩,Z1129,(R u98 Z1932 98),(R u127 Z2837 127)⟩,⟨⟨Z539,Z4030,Z539,Z539⟩,Z1271,(R u98 Z2145 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u80 Z709 80),Z4115,(R u80 Z709 80),(R u80 Z709 80)⟩,Z1433,(R u109 Z2317 109),Z3467⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3866,(R Z164 u2 2),(R Z164 u2 2)⟩,Z966,(R u98 Z1737 98),Z2652⟩,⟨⟨(R Z377 u16 16),Z3962,(R Z377 u16 16),(R Z377 u16 16)⟩,(R Z1180 u95 95),Z2008,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z559,Z4050,Z559,Z559⟩,(R u82 Z1319 82),Z2200,(R u61 (R (R Z3149 u45 45) u53 53) 61)⟩,⟨⟨(R u80 Z759 80),Z4148,(R u80 Z759 80),(R u80 Z759 80)⟩,(R u61 Z1467 61),(R u109 Z2358 109),Z3561⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3905,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1021,Z1793,(R u117 Z2727 117)⟩,⟨⟨(R u1 Z421 1),Z3982,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1212,Z2045,Z2946⟩,⟨⟨(R u80 Z610 80),Z4068,(R u80 Z610 80),(R u80 Z610 80)⟩,Z1375,Z2235,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u80 Z817 80),Z1510,(R u127 (R u109 Z2424 109) 127),Z3620⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3925,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1081 18),(R u98 Z1841 98),Z2767⟩,⟨⟨Z486,Z4004,Z486,Z486⟩,Z1232,(R Z2089 u45 45),Z2994⟩,⟨⟨(R u109 Z657 109),Z4092,(R u109 Z657 109),(R u109 Z657 109)⟩,Z1407,Z2266,Z3339⟩,⟨(R u18 (R u1 Z840 1) 18),Z1541,(R Z2482 u128 128),Z3745⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
