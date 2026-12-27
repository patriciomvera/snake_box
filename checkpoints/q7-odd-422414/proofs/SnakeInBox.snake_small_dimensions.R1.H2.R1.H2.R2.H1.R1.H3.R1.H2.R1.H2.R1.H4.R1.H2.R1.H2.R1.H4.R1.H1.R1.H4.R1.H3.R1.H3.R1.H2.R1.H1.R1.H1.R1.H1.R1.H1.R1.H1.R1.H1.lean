import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2332599 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 129206509461643) (lf 138548935098396) (lf 141838208024582)) (node (lf 1237015) (lf 12839352759550854397980) (lf 1237015) (lf 1237015)) (node (lf 15637881001) (lf 134156727894226) (lf 15637881001) (lf 15637881001)) (node (lf 4094058523) (lf 3424567) (lf 4094058523) (lf 4094058523))) (node (node (lf 92919001391241) (lf 13893189774) (lf 136354877866086) (lf 92919001391241)) (node (lf 1269787) (lf 1612345298024710182) (lf 1269787) (lf 1269787)) (node (lf 12685025453) (lf 2039929) (lf 12685025453) (lf 12685025453)) (node (lf 139100905906333) (lf 3342667) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 95118293082253) (lf 120410953375891) (lf 95118293082253) (lf 95118293082253)) (node (lf 846764701413179532) (lf 59930564976683) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1450129) (lf 25636634718) (lf 1450129) (lf 1450129)) (node (lf 118211393167559) (lf 3391851) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 6493974569610265067656) (lf 14430126278) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12081004712) (lf 16980484331) (lf 12081004712) (lf 12081004712)) (node (lf 3825623079) (lf 3244303) (lf 3825623079) (lf 3825623079)) (node (lf 15638012103) (lf 3375485) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 9799024774) (lf 1053962173263995018) (lf 136353267253326) (lf 9799024774)) (node (lf 188423) (lf 778327) (lf 188423) (lf 188423)) (node (lf 1342130966025822218) (lf 68727597867123) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 172627352502298) (lf 3522875) (lf 172627352502298) (lf 172627352502298))) (node (node (lf 5033287691) (lf 1728595) (lf 5033287691) (lf 5033287691)) (node (lf 221195) (lf 127558852591782) (lf 221195) (lf 221195)) (node (lf 11879669903) (lf 136905641238713) (lf 11879669903) (lf 11879669903)) (node (lf 1441222253529727008) (lf 3342675) (lf 1441222253529727008) (lf 1441222253529727008))) (node (node (lf 1140973575) (lf 1089988771796639890) (lf 1140973575) (lf 1140973575)) (node (lf 1812127759) (lf 1630361895557480490) (lf 1812127759) (lf 1812127759)) (node (lf 434227) (lf 3162371) (lf 434227) (lf 434227)) (node (lf 127007083520135) (lf 3285391) (lf 127007083520135) (lf 127007083520135))) (node (node (lf 792721505079361672) (lf 66526426882121) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1324114368224616454) (lf 16980484269) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 170428060712982) (lf 3522847) (lf 170428060712982) (lf 170428060712982)) (node (lf 50033081294923) (lf 3383707) (lf 50033081294923) (lf 50033081294923)))) (node (node (node (lf 4764852231) (lf 7315628109) (lf 126458467762266) (lf 4764852231)) (node (lf 118207768879239) (lf 194620672491619) (lf 118207768879239) (lf 118207768879239)) (node (lf 3288703019) (lf 136905641320629) (lf 3288703019) (lf 3288703019)) (node (lf 499765) (lf 3440961) (lf 499765) (lf 499765))) (node (node (lf 13624254603) (lf 50033618214931) (lf 13624254603) (lf 13624254603)) (node (lf 85772310036618) (lf 1621361843598065704) (lf 85772310036618) (lf 85772310036618)) (node (lf 1450033) (lf 2072701) (lf 1450033) (lf 1450033)) (node (lf 178126521466952) (lf 3244381) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 9961593089371192508422) (lf 7852433491) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1288081172219478030) (lf 129758144512170) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 12081062034) (lf 3293443) (lf 12081062034) (lf 12081062034)) (node (lf 127008023044231) (lf 3277173) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 10403111059) (lf 12765570287405265141786) (lf 10403111059) (lf 10403111059)) (node (lf 3288670247) (lf 15839592624) (lf 3288670247) (lf 3288670247)) (node (lf 466985) (lf 3260709) (lf 466985) (lf 466985)) (node (lf 12175328519691929477130) (lf 3506559) (lf 12175328519691929477130) (lf 12175328519691929477130)))) (node (node (node (lf 13355901063) (lf 43435743043599) (lf 1917034) (lf 13355901063)) (node (lf 101715094462601) (lf 16242262243) (lf 101715094462601) (lf 101715094462601)) (node (lf 7315267629) (lf 139104933028021) (lf 7315267629) (lf 7315267629)) (node (lf 8389107757) (lf 3195205) (lf 8389107757) (lf 8389107757))) (node (node (lf 11476885643) (lf 133605092925651) (lf 11476885643) (lf 11476885643)) (node (lf 103914386186381) (lf 16712016073) (lf 103914386186381) (lf 103914386186381)) (node (lf 11879686289) (lf 16980541676) (lf 11879686289) (lf 11879686289)) (node (lf 14228750536) (lf 3424615) (lf 14228750536) (lf 14228750536))) (node (node (lf 13892722831) (lf 12617996333166656897094) (lf 13892722831) (lf 13892722831)) (node (lf 270361) (lf 1941613) (lf 270361) (lf 270361)) (node (lf 12685090997) (lf 3482023) (lf 12685090997) (lf 12685090997)) (node (lf 5973286983) (lf 3424633) (lf 5973286983) (lf 5973286983))) (node (node (lf 14161436819) (lf 120410617757850) (lf 14161436819) (lf 14161436819)) (node (lf 7046832169) (lf 1666395641519816786) (lf 7046832169) (lf 7046832169)) (node (lf 8120639529) (lf 3211559) (lf 8120639529) (lf 8120639529)) (node (lf 129207314784459) (lf 1245208) (lf 129207314784459) (lf 129207314784459))))) (node (node (node (node (lf 1138823) (lf 129207314768011) (lf 119860592590926) (lf 1138823)) (node (lf 204823) (lf 6376087631) (lf 204823) (lf 204823)) (node (lf 1400875) (lf 134156727894194) (lf 1400875) (lf 1400875)) (node (lf 3422904347) (lf 3522871) (lf 3422904347) (lf 3422904347))) (node (node (lf 110511187435657) (lf 13893157006) (lf 138553901154406) (lf 110511187435657)) (node (lf 237595) (lf 128108608413863) (lf 237595) (lf 237595)) (node (lf 15906250925) (lf 13872528070710125199448) (lf 15906250925) (lf 15906250925)) (node (lf 138551150149804) (lf 3490127) (lf 138551150149804) (lf 138551150149804))) (node (node (lf 112710479126669) (lf 133605092909203) (lf 112710479126669) (lf 112710479126669)) (node (lf 2214813719) (lf 58830516477995) (lf 2214813719) (lf 2214813719)) (node (lf 11879686289) (lf 8658067577) (lf 11879686289) (lf 11879686289)) (node (lf 127007486189767) (lf 3457387) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 720655664502898824) (lf 14430126230) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1368103) (lf 15906726093) (lf 1368103) (lf 1368103)) (node (lf 3825623063) (lf 3359007) (lf 3825623063) (lf 3825623063)) (node (lf 13490512009) (lf 3391869) (lf 13490512009) (lf 13490512009)))) (node (node (node (lf 1105927) (lf 5436448843) (lf 138552290541646) (lf 1105927)) (node (lf 5838659591) (lf 778319) (lf 5838659591) (lf 5838659591)) (node (lf 15772000427) (lf 13724936103172250435636) (lf 15772000427) (lf 15772000427)) (node (lf 172627352436762) (lf 3350935) (lf 172627352436762) (lf 172627352436762))) (node (node (lf 2885902347) (lf 50033618231379) (lf 2885902347) (lf 2885902347)) (node (lf 745499) (lf 127008761233574) (lf 745499) (lf 745499)) (node (lf 1450151) (lf 16712106216) (lf 1450151) (lf 1450151)) (node (lf 1441222253529661472) (lf 3490135) (lf 1441222253529661472) (lf 1441222253529661472))) (node (node (lf 5301739535) (lf 1089990970819895442) (lf 5301739535) (lf 5301739535)) (node (lf 1288081172622163990) (lf 130307900334283) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 417811) (lf 3187075) (lf 417811) (lf 417811)) (node (lf 127008023109831) (lf 3482023) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 5570256915) (lf 1794139) (lf 5570256915) (lf 5570256915)) (node (lf 15503532199) (lf 15906480301) (lf 15503532199) (lf 15503532199)) (node (lf 170427658059798) (lf 3178789) (lf 170427658059798) (lf 170427658059798)) (node (lf 58829979639883) (lf 3408255) (lf 58829979639883) (lf 58829979639883)))) (node (node (node (lf 2617434119) (lf 15906480331) (lf 136354072559706) (lf 2617434119)) (node (lf 83573018345606) (lf 133606435250403) (lf 83573018345606) (lf 83573018345606)) (node (lf 4094009387) (lf 139104664576213) (lf 4094009387) (lf 4094009387)) (node (lf 499757) (lf 3522881) (lf 499757) (lf 499757))) (node (node (lf 10403045515) (lf 63227757748243) (lf 10403045515) (lf 10403045515)) (node (lf 119857237680274) (lf 16712016103) (lf 119857237680274) (lf 119857237680274)) (node (lf 3288702993) (lf 14020102025498824900668) (lf 3288702993) (lf 3288702993)) (node (lf 1679561) (lf 3318163) (lf 1679561) (lf 1679561))) (node (node (lf 113809185431691) (lf 6241853525) (lf 113809185431691) (lf 113809185431691)) (node (lf 1318945) (lf 1062978719843958954) (lf 1318945) (lf 1318945)) (node (lf 7852204085) (lf 3326211) (lf 7852204085) (lf 7852204085)) (node (lf 963883583378350214) (lf 3342709) (lf 963883583378350214) (lf 963883583378350214))) (node (node (lf 14161207443) (lf 14698561738) (lf 14161207443) (lf 14161207443)) (node (lf 3825541159) (lf 1933488) (lf 3825541159) (lf 3825541159)) (node (lf 466969) (lf 3309861) (lf 466969) (lf 466969)) (node (lf 120410416455883) (lf 3539327) (lf 120410416455883) (lf 120410416455883)))) (node (node (node (lf 13356032135) (lf 12322848423588720590862) (lf 1982578) (lf 13356032135)) (node (lf 720660063086346376) (lf 1892455) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 7315365933) (lf 139104664330421) (lf 7315365933) (lf 7315365933)) (node (lf 8389107741) (lf 3227973) (lf 8389107741) (lf 8389107741))) (node (node (lf 13624369291) (lf 118211795902611) (lf 13624369291) (lf 13624369291)) (node (lf 720662262378037388) (lf 16712016041) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1450157) (lf 139104597409980) (lf 1450157) (lf 1450157)) (node (lf 1630279) (lf 3457383) (lf 1630279) (lf 1630279))) (node (node (lf 13892706443) (lf 12617996333166656798742) (lf 13892706443) (lf 13892706443)) (node (lf 270353) (lf 68726792478765) (lf 270353) (lf 270353)) (node (lf 12416622741) (lf 3514795) (lf 12416622741) (lf 12416622741)) (node (lf 7047028807) (lf 3449251) (lf 7047028807) (lf 7047028807))) (node (node (lf 86321931657363) (lf 120410617757850) (lf 86321931657363) (lf 86321931657363)) (node (lf 15637749927) (lf 1666395641519816754) (lf 15637749927) (lf 15637749927)) (node (lf 136901614280857) (lf 3244331) (lf 136901614280857) (lf 136901614280857)) (node (lf 120410282221707) (lf 138548666662936) (lf 120410282221707) (lf 120410282221707))))) (node (node (node (node (lf 1204359) (lf 981897982156300426) (lf 1687630) (lf 1204359)) (node (lf 188435) (lf 778331) (lf 188435) (lf 188435)) (node (lf 7181017131) (lf 133605831098546) (lf 7181017131) (lf 7181017131)) (node (lf 1414163271698956314) (lf 3359035) (lf 1414163271698956314) (lf 1414163271698956314))) (node (node (lf 1812062219) (lf 113813011087502) (lf 136355146301546) (lf 1812062219)) (node (lf 221203) (lf 127558852821190) (lf 221203) (lf 221203)) (node (lf 15906349229) (lf 13872528070710125199416) (lf 15906349229) (lf 15906349229)) (node (lf 4094107681) (lf 3211601) (lf 4094107681) (lf 4094107681))) (node (node (lf 1171471) (lf 133605361344659) (lf 1171471) (lf 1171471)) (node (lf 2214813711) (lf 1630362445917470794) (lf 2214813711) (lf 2214813711)) (node (lf 11879653521) (lf 1056893) (lf 11879653521) (lf 11879653521)) (node (lf 113812943986823) (lf 3244397) (lf 113812943986823) (lf 113812943986823))) (node (node (lf 792721505079378060) (lf 14430027926) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 6912548903) (lf 15906726061) (lf 6912548903) (lf 6912548903)) (node (lf 170428060811302) (lf 3408159) (lf 170428060811302) (lf 170428060811302)) (node (lf 127556839325832) (lf 3416479) (lf 127556839325832) (lf 127556839325832)))) (node (node (node (lf 1543626759) (lf 6241755211) (lf 1753174) (lf 1543626759)) (node (lf 712727) (lf 1859683) (lf 712727) (lf 712727)) (node (lf 15771984011) (lf 139104933028083) (lf 15771984011) (lf 15771984011)) (node (lf 172626681348122) (lf 3375425) (lf 172626681348122) (lf 172626681348122))) (node (node (lf 5033517067) (lf 63227757764691) (lf 5033517067) (lf 5033517067)) (node (lf 120407060603027) (lf 1908841) (lf 120407060603027) (lf 120407060603027)) (node (lf 1450127) (lf 16712106168) (lf 1450127) (lf 1450127)) (node (lf 1441222253261226016) (lf 3391835) (lf 1441222253261226016) (lf 1441222253261226016))) (node (node (lf 5301723147) (lf 5973385299) (lf 5301723147) (lf 5301723147)) (node (lf 1288081172622163982) (lf 130307900137643) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 942131) (lf 3195139) (lf 942131) (lf 942131)) (node (lf 118211393151111) (lf 3391859) (lf 118211393151111) (lf 118211393151111))) (node (node (lf 5570453523) (lf 51133398278219) (lf 5570453523) (lf 5570453523)) (node (lf 15503515783) (lf 1135037413930401964) (lf 15503515783) (lf 15503515783)) (node (lf 1515577) (lf 3195173) (lf 1515577) (lf 1515577)) (node (lf 50033081278475) (lf 3441023) (lf 50033081278475) (lf 50033081278475)))) (node (node (node (lf 10134610055) (lf 129756131049612) (lf 138553095848026) (lf 10134610055)) (node (lf 117657878806662) (lf 15705358563) (lf 117657878806662) (lf 117657878806662)) (node (lf 7315234859) (lf 139104664576181) (lf 7315234859) (lf 7315234859)) (node (lf 499741) (lf 3547567) (lf 499741) (lf 499741))) (node (node (lf 11476787339) (lf 12470512453668838203410) (lf 11476787339) (lf 11476787339)) (node (lf 119857237680266) (lf 15638257865) (lf 119857237680266) (lf 119857237680266)) (node (lf 3288670225) (lf 14020102025498824769596) (lf 3288670225) (lf 3288670225)) (node (lf 1745097) (lf 3514795) (lf 1745097) (lf 1745097))) (node (node (lf 9731956871) (lf 16443416787) (lf 9731956871) (lf 9731956871)) (node (lf 270365) (lf 129758144315562) (lf 270365) (lf 270365)) (node (lf 12416622771) (lf 3350935) (lf 12416622771) (lf 12416622771)) (node (lf 1035941177416278150) (lf 3252619) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 12013756563) (lf 14698561690) (lf 12013756563) (lf 12013756563)) (node (lf 7046766631) (lf 1900720) (lf 7046766631) (lf 7046766631)) (node (lf 991289) (lf 3326245) (lf 991289) (lf 991289)) (node (lf 129206509478091) (lf 1179664) (lf 129206509478091) (lf 129206509478091)))) (node (node (node (lf 84122371432583) (lf 12322848423038629232654) (lf 2031736) (lf 84122371432583)) (node (lf 828750302635278484) (lf 1612345848116297798) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11879686315) (lf 1117027414004367540) (lf 11879686315) (lf 11879686315)) (node (lf 8389107765) (lf 3342661) (lf 8389107765) (lf 8389107765))) (node (node (lf 13624500363) (lf 133605361361107) (lf 13624500363) (lf 13624500363)) (node (lf 846764701413228692) (lf 1117020816129196200) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 11879653521) (lf 16980541628) (lf 11879653521) (lf 11879653521)) (node (lf 56630687899719) (lf 3178857) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 13892706439) (lf 12617996332616565440534) (lf 13892706439) (lf 13892706439)) (node (lf 88521223381137) (lf 1639370194860736556) (lf 88521223381137) (lf 88521223381137)) (node (lf 16443187381) (lf 3547567) (lf 16443187381) (lf 16443187381)) (node (lf 7047094345) (lf 3187075) (lf 7047094345) (lf 7047094345))) (node (node (lf 99516339658901) (lf 68725718605909) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416589993) (lf 1666395641519685682) (lf 12416589993) (lf 12416589993)) (node (lf 136901614182553) (lf 3309867) (lf 136901614182553) (lf 136901614182553)) (node (lf 129207314800843) (lf 119857237147676) (lf 129207314800843) (lf 129207314800843))))) (node (node (node (node (lf 1204363) (lf 1053955576194228362) (lf 128656685744206) (lf 1204363)) (node (lf 5838659603) (lf 6376054863) (lf 5838659603) (lf 5838659603)) (node (lf 7181000715) (lf 2007157) (lf 7181000715) (lf 7181000715)) (node (lf 172627352502314) (lf 3391803) (lf 172627352502314) (lf 172627352502314))) (node (node (lf 2885804043) (lf 1513254010118275088) (lf 138554169589866) (lf 2885804043)) (node (lf 6107127827) (lf 127558852821158) (lf 6107127827) (lf 6107127827)) (node (lf 15906218125) (lf 13872528070710125068344) (lf 15906218125) (lf 15906218125)) (node (lf 1441222253529727024) (lf 3342673) (lf 1441222253529727024) (lf 1441222253529727024))) (node (node (lf 1140973579) (lf 1089990970954121427) (lf 1140973579) (lf 1140973579)) (node (lf 2214780943) (lf 1630362445917470762) (lf 2214780943) (lf 2214780943)) (node (lf 1466419) (lf 1056889) (lf 1466419) (lf 1466419)) (node (lf 127008023060679) (lf 3342701) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 792721505079378056) (lf 66526426882133) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 6912532487) (lf 16980484301) (lf 6912532487) (lf 6912532487)) (node (lf 170428060811286) (lf 3490079) (lf 170428060811286) (lf 170428060811286)) (node (lf 1663051) (lf 3359103) (lf 1663051) (lf 1663051)))) (node (node (node (lf 2617368583) (lf 7315497035) (lf 1785946) (lf 2617368583)) (node (lf 118207768879251) (lf 63229100089443) (lf 118207768879251) (lf 118207768879251)) (node (lf 128654404575370) (lf 136905641320661) (lf 128654404575370) (lf 128654404575370)) (node (lf 1548349) (lf 3408193) (lf 1548349) (lf 1548349))) (node (node (lf 10403029131) (lf 63228026216531) (lf 10403029131) (lf 10403029131)) (node (lf 120407060603019) (lf 66527500755017) (lf 120407060603019) (lf 120407060603019)) (node (lf 96768433111182) (lf 16712007864) (lf 96768433111182) (lf 96768433111182)) (node (lf 630857) (lf 3490139) (lf 630857) (lf 630857))) (node (node (lf 5301723143) (lf 6241820755) (lf 5301723143) (lf 5301723143)) (node (lf 1288081172622131214) (lf 129758144512202) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 133602810945683) (lf 3227907) (lf 133602810945683) (lf 133602810945683)) (node (lf 127007486173319) (lf 3424627) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 10403094675) (lf 12765570287955624935450) (lf 10403094675) (lf 10403094675)) (node (lf 126455112851590) (lf 1933544) (lf 126455112851590) (lf 126455112851590)) (node (lf 466997) (lf 3227941) (lf 466997) (lf 466997)) (node (lf 12175256455500821782538) (lf 3473791) (lf 12175256455500821782538) (lf 12175256455500821782538)))) (node (node (node (lf 13355835527) (lf 1695823) (lf 1884262) (lf 13355835527)) (node (lf 84122774184073) (lf 16242229475) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094042157) (lf 139104933028053) (lf 4094042157) (lf 4094042157)) (node (lf 1024061) (lf 3178821) (lf 1024061) (lf 1024061))) (node (node (lf 13624270987) (lf 120410953392339) (lf 13624270987) (lf 13624270987)) (node (lf 119857170497674) (lf 15638257833) (lf 119857170497674) (lf 119857170497674)) (node (lf 1369121227708629008) (lf 14020102025498287898684) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1745101) (lf 3228003) (lf 1745101) (lf 1745101))) (node (node (lf 113809185431687) (lf 14295916693) (lf 113809185431687) (lf 113809185431687)) (node (lf 2214797329) (lf 129207784521898) (lf 2214797329) (lf 2214797329)) (node (lf 16443154611) (lf 3449251) (lf 16443154611) (lf 16443154611)) (node (lf 1035945575462789254) (lf 3375481) (lf 1035945575462789254) (lf 1035945575462789254))) (node (node (lf 14161240211) (lf 14698496154) (lf 14161240211) (lf 14161240211)) (node (lf 3825606697) (lf 1990771) (lf 3825606697) (lf 3825606697)) (node (lf 8120639541) (lf 3162407) (lf 8120639541) (lf 8120639541)) (node (lf 113813212455051) (lf 138548129792016) (lf 113813212455051) (lf 113813212455051)))) (node (node (node (lf 110511187370119) (lf 13893189830) (lf 2064508) (lf 110511187370119)) (node (lf 828750302635278472) (lf 1612345848116297766) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 15906218155) (lf 1135041812513849524) (lf 15906218155) (lf 15906218155)) (node (lf 139100905971869) (lf 3244363) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 86321394720907) (lf 133605361377491) (lf 86321394720907) (lf 86321394720907)) (node (lf 846764701413228684) (lf 1925227) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1450153) (lf 16980476092) (lf 1450153) (lf 1450153)) (node (lf 56630687948871) (lf 3342697) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 97316510998665) (lf 118211661586583) (lf 97316510998665) (lf 97316510998665)) (node (lf 160532187676712) (lf 1639378441399271468) (lf 160532187676712) (lf 160532187676712)) (node (lf 16443220149) (lf 3383707) (lf 16443220149) (lf 16443220149)) (node (lf 7047159881) (lf 3219847) (lf 7047159881) (lf 7047159881))) (node (node (lf 117108525703317) (lf 68725718605901) (lf 117108525703317) (lf 117108525703317)) (node (lf 15637815465) (lf 1666395090623021106) (lf 15637815465) (lf 15637815465)) (node (lf 4094058539) (lf 3211569) (lf 4094058539) (lf 4094058539)) (node (lf 120410416439435) (lf 1277980) (lf 120410416439435) (lf 120410416439435))))))
set_option maxRecDepth 65536 in
private def p2332599 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd8e1c683e906c5 0x32a214c3e90719 0xd741c9442b8156 0xe441ed83d88727) (w 0xd7c1f383408723 0xe161f4838486bf 0xa841acc3590775 0xf660fe82728777)) (q (w 0xda21f4c0150445 0xfc41a0442d86ba 0xd041ae83f287e3 0x2ac066436986d2) (w 0x10c6142840e885f 0x592219c0db07e9 0x65c0d3443582ea 0x5560aa8150886f))) (q (q (w 0xbba1c2c3850719 0xf541cd443985c2 0xa0614081b10762 0xe021cdc3b50745) (w 0xf941c7435786ae 0xf941c3438187c6 0x107a1b2c365070f 0xfb41a043a3868a)) (q (w 0x2d400380b28763 0x2d61c883268167 0xd9a193c3e507c5 0x5d420e435b86b6) (w 0x37c1aa837486cf 0xdd6186832c86ab 0x10721d6c3e50759 0xadc15443ed868e)))) (q (q (q (w 0x7fc139443b81d6 0x6ac21483e6887b 0xa2420643e78682 0x10fe14784188853) (w 0x33a11dc23b04c5 0xad40f2444186d2 0xf3e1ed83ce8887 0x6e21c0c3810351)) (q (w 0xf741a44445846e 0x37c000836b088f 0xf361f283cc8893 0x2225c1750849) (w 0x88a1a4c34b0692 0xd741c4434b8032 0xe401d82d686bb 0xe2617082d08073))) (q (q (w 0xce2226c28b0809 0xf2c1e1444f85c2 0xcfc0af83388787 0x11460a681888797) (w 0x61a1e0c3e50781 0x4c417a445386ba 0x115e0fe827a88ab 0xee222cc23f04f5)) (q (w 0x70410f43b987b6 0x116e038826287b7 0xbbc17980ff0579 0xcbc0ae831e857b) (w 0x111c1cb431f8656 0x11221cbc1b10002 0xcfa223c1490296 0x8fc1314449831e))))) (q (q (q (q (w 0x117e0fc827688bb 0xcb2230c23d04e9 0xe5a231c32b0202 0x81a0f6c1e903da) (w 0x119613a82730076 0x2d61a380b50351 0x60e164818305fd 0xe5a233c2b305e9)) (q (w 0xd02115c2310456 0xda421543ef87de 0x11ae1f5834088d3 0xd041f183e507d5) (w 0xe761ce81b087c7 0xcaa1b4c3690195 0xeaa1f2c29d055a 0xd741f943ab876a))) (q (q (w 0x6361a0818d07d7 0xfcc1c1c3950705 0x98a1cac34102ce 0x87a00cc2610032) (w 0x982236c221002e 0x75a00cc01903aa 0x32a0ebc21f08da 0x6c0e9446f811a)) (q (w 0xaaa0e9c2a5054e 0xacc19542ab839e 0x11ce186833888e3 0xa7415080f50561) (w 0xebe1da83ae81eb 0xa721dac3eb0681 0x2340b342ad855a 0xed61da818887d7)))) (q (q (q (w 0xb44167803d0409 0x11d61898338840b 0xbba23bc1cb04c1 0x12c06644798566) (w 0x8ee047823a88f7 0x2215c2850855 0xd4c000435186a2 0xd361a6800086a7)) (q (w 0x37a000c34f0001 0xdb406f434f86d6 0xdb61b780de86d7 0x37a1b7c37101bd) (w 0xe640d840df86e6 0xd061f983408363 0xd321b8c3dd06ed 0xf7c1b5434d87be))) (q (q (w 0x6c61ef81b086d7 0x21b9c3d5076d 0xf541b6400187aa 0xdbe1e4836e86db) (w 0xd4a1a8c3b306a1 0xd1421b43538716 0xa26144846e86ef 0xaf21c5c1950351)) (q (w 0xd7c1c6439985ce 0xede0fd82768767 0x75a1e4c0a30311 0xdc10441d783e6) (w 0xb12104c223043e 0xecc0d6421f851a 0xf561a983a88767 0xf76050822904e9)))))) (q (q (q (q (q (w 0x9da1efc2e10409 0xc1c19643f38142 0x11be0af833e886f 0xce419f815f0639) (w 0x87e16c821e863b 0x99413080730495 0x11f61e282dc8673 0x71c23fc2b50549)) (q (w 0x8160d982048903 0xc02241c1e105dd 0xc0a242c3130472 0x80c13b4487862a) (w 0x7e41674489815e 0x83416241f985c6 0x2bc22c420d8422 0x11661c681ac859f))) (q (q (w 0x7b21f3c19707cd 0xb9c18e41ed8116 0x1dc10382768917 0x81e2328249000e) (w 0x92615c81b5063d 0xdee1b6837b0211 0xacc2388255063d 0x123615c81b8863f)) (q (w 0x9d2247c1970351 0x124e1208491815a 0x3a224ac1970355 0xf3c17c437986f2) (w 0xe0419a42f98762 0x125e10982728703 0x4de09b836b06fd 0xdae0e683e904c9)))) (q (q (q (w 0xce21bfc0530449 0x8821f4c1b50382 0xc2419a4035806a 0x126e10082208933) (w 0x98a24ec30f0601 0x3f417a42438486 0xbcc090833a893f 0x10aa251c2e90943)) (q (w 0x3c41bc44a5811a 0x129e17082f286f3 0x12420e7c1cf0449 0x6dc2454491848a) (w 0x115615b84548917 0x2d2254c1c50445 0xbdc12440b58612 0x12ae1ae818a8493))) (q (q (w 0x6760bb819d0351 0x892096c12d05e5 0x1dc13944ad80b6 0x67c19e44af84ee) (w 0x3ae07582a68963 0x1be05f806f0181 0xbca077c0fb01dd 0x90422d40fb8242)) (q (w 0x6e411b827288b7 0x12ce1308428846f 0x90422dc45b04e9 0x98c038827a896b) (w 0x12cc0e684310012 0x113421e8429089a 0x116c00440718862 0x734218807103fe))))) (q (q (q (q (w 0x1c622684290966 0x884004803304ed 0x1c4120844d06d6 0x2213dc4290862) (w 0x113413d81ff06d6 0x10a421880710482 0xc040ab815080e3 0xb6c1994151860a)) (q (w 0x79c16c82d482af 0x10a61e682fc84f7 0x992218c14d02c9 0x78413241cb8396) (w 0xa9e15982a6889b 0xb5a22dc2b905dd 0xb42109c2d10426 0x55419642d185ca))) (q (q (w 0x1e6181830100f2 0x5560cb84530681 0xb42172c2e105e1 0x2bc13b410b8216) (w 0xc06011809a85a3 0x114e170846f089d 0x2c207dc2e901f5 0x2c613982750076)) (q (w 0xcba237c2bb093d 0xcf224fc2bb093e 0xcea259c31902b2 0x12cc19644b785c2) (w 0x7ac13744b38632 0xce400281d48973 0xec05b40058496 0xa3c1dd83ee8977)))) (q (q (q (w 0x9840f080188777 0x98615d82f483c3 0x125218dc31b0371 0xd0c24c4495868a) (w 0xa2e145847a8933 0x672142c285085d 0x6cc0eb419d8686 0xe061a2838083af)) (q (w 0x5521f3c34507cd 0xd840284155868a 0xa3c14f40518002 0x10be0fe827686c3) (w 0x3be00d82a301dd 0x73a151c1d504c9 0xf8c24c41cf80ba 0xaec19743438686))) (q (q (w 0x11ee173833e87c7 0x28c1fe44bd8372 0x35c1fa43fd8156 0x12fe046816881af) (w 0x13060b980d90351 0x3ce079815301bd 0x54e1d1831907d9 0x86a1d9c1750765)) (q (w 0x48c032421b837e 0x3b41554127824e 0x4e00980e881db 0x12ba074c0450445) (w 0x7f423642ab83fa 0x12be054834888db 0xd021b6c36d08f9 0xacc197447d8956))))))) (q (q (q (q (q (q (w 0x115e05684568957 0xe4c1a0c0710681 0xd22262c1ab0987 0x68407044c78112) (w 0xadc17244c9833e 0x132e174833e85cb 0xc2a266c30d08c5 0xdc41a7425184a2)) (q (w 0x5f60be83e28617 0xe1c1b8c07108d5 0xc3419e43e38312 0xa840ed82b0861b) (w 0x29425741db853e 0x131a14fc34f014b 0xb9c0dc42a1810a 0xbec12882fe8563))) (q (q (w 0xc4e189833c84a3 0xbcc17a82eb0919 0x5740ac833a85d7 0x83e10782de8677) (w 0x6b216fc2b505e9 0x5bc1a7446b826a 0x10602080be895f 0x102263c0430175)) (q (w 0x1bc25d40418342 0x67c05e406f842a 0x1f404e44cf80fa 0x134601f8062813b) (w 0xed2037c06f017d 0xc4419643b5829a 0x5d420444d382f6 0x87e10f82f089ab)))) (q (q (q (w 0x382116c22d072d 0x3fe07f811d823a 0x105202fc05f0429 0x2ac20a42f1850a) (w 0x86e143821a872f 0xeca141c2830971 0x50c1754287868e 0x6860d084ca8287)) (q (w 0x4a616a81290441 0x126a0cdc19b0791 0x8c03142d580a6 0x92c0da82a28767) (w 0xd601e80348547 0x11aa01ec2a304c5 0x1dc18242a382f2 0x8cc116407580ea))) (q (q (w 0xc1611c8262845b 0x26a1e4c1fb04e5 0xf24232425784ae 0xbd409582a88793) (w 0x54132412b856a 0x35c1fc4017802e 0xaa6188847081af 0xffa15ac07107cd)) (q (w 0x50416f431181aa 0x5de0bb834e85bf 0xcfa1b9c3730789 0x38c09743c585c2) (w 0x32e03880ca81c7 0x962067c071019d 0x1c4066425980e2 0x34603880d0819b))))) (q (q (q (q (w 0x96a137c07104dd 0x1c412e425b80e2 0x9c6038827084bb 0x110210ec0710439) (w 0x1c41ca43e780e2 0xd7e038835e872b 0xfc21d8c0710761 0x1c41f743f180e2)) (q (w 0x636038818c87df 0x5521b4c07106d1 0x1c41dd415580e2 0xbe603882f88777) (w 0xa1a1a1c0710685 0x1c423e428780e2 0xed603883b48883 0xfc2038c07108d1))) (q (q (w 0xeac12d4469875e 0x11f601f80ba88d7 0x119a24dc0a30199 0xd0225cc4790246) (w 0x135e06884cb885a 0x382268c05309a1 0xcb415d81530276 0x54c07044d9865e)) (q (w 0x116c15c82e90656 0xcec07041538746 0x3f40a981b905ce 0x12841f684d90746) (w 0x6e417382ef0652 0x13641d180fd02a6 0xae4158415387da 0xfb40a982f505e6)))) (q (q (q (w 0x128c07041538746 0xc5c196846302b2 0xac61d1815307da 0xc5c158833d0745) (w 0x54e1d1815307da 0x45608d81150315 0x74a002c005048d 0xae417a411b8566)) (q (w 0x74e1af84588317 0xba4237831901c1 0x91e177832f0656 0x91c15d82e901c1) (w 0x91c15d80e08563 0x12cc15882f30276 0xac626181a8848f 0xae60a9838b07fd))) (q (q (w 0x9720dec1bd0539 0x10a41b842bb8756 0x34410c825c862f 0x74033421984e2) (w 0x10c034405580aa 0xcae1e183ee8653 0x9c20b0c16103b5 0x11ac1f841db83d6)) (q (w 0x4d40bb433b837e 0x4ce0d581a90266 0xdc206ac0d50715 0xcac164413582a6) (w 0xb26108836c82ef 0x43a0c6c14d0319 0x4bc01a811f059a 0x9741268234806b)))))) (q (q (q (q (q (w 0x64406f411f84b6 0x88c077803481bf 0x16417a82f30442 0xa7c06640358282) (w 0x2240b781710326 0xf9c0e984c5085a 0xd3a077c1530682 0x32415081890322)) (q (w 0xe5405284ae825f 0xd74223812f06d2 0xb5a097c1530682 0xb22086c201021a) (w 0x71c09541198232 0x134027812e8257 0x6b4077819302e2 0x54c1af838d0356))) (q (q (w 0x4261be810881df 0xc020d6c08300e1 0x3641fc425b81ba 0xb2621f841681b3) (w 0xcb4125c2550495 0xa162658284859b 0x12a202cc0590445 0xd14247405780ae)) (q (w 0xcae21e83c88603 0x6aa151c3470545 0x6640ab41ab82a6 0xbcc07f82ee82af) (w 0x30207fc21305c6 0xbe05b80b3005e 0x76a059c0ab0805 0x6b41fc41998156)))) (q (q (q (w 0xcc05b41ad881e 0x34c05f83108067 0x3fe07f83de816f 0x76e186812508e5) (w 0x12c2109c1750601 0xbc05e42ef862a 0x2f60df8258805f 0xdea101c203059d)) (q (w 0x6240c3802b0222 0xa06108828084b3 0x26a141c4690505 0x8520adc09f02b6) (w 0x4fc17242cf806e 0x62e0c581b885cb 0xdd4266815901c1 0xa4c03a4159861a))) (q (q (w 0x8761cd821c80eb 0x10aa0acc1db02b1 0xd2a0edc30106c6 0x7c0f2430d802a) (w 0x4a4179401f838a 0x1012094c1f505c6 0x2920e2c4190506 0x12606780cb0092)) (q (w 0x20c1b4818102cd 0x126a052c3410706 0x862065c19b06ca 0x892067c231010e) (w 0x1760fe81cd00ba 0xda415881810729 0xea408f419b82a6 0x6ce0d98398823f))))) (q (q (q (q (w 0x8a413b81e70305 0xf7418b418384ea 0x106a0e6c14d031a 0xaa407041e58486) (w 0xc2417c41f58972 0x33a10cc153045e 0x5bc12c40a7814e 0x106a067c0f7029a)) (q (w 0x53c20d4231847e 0x8fe181841a829f 0xa62121c2930835 0x54c0d3428385ee) (w 0xa4e0a98322834f 0x106a14cc1530649 0x8f420d42398472 0x916122841a847b))) (q (q (w 0xcca154c153066d 0x54c19a430382a6 0xc3e187841a862b 0xf9a0d4c1530351) (w 0xbdc14b431782a6 0xc8e230841a852f 0x106a192c1530729 0x11d420d433388e6)) (q (w 0xc7617b831c866b 0x106a19bc2f70671 0x54c1af4339890a 0xd060a98340868b) (w 0xfc21a3c1530761 0x54c1f7434b82a6 0xd8e0a9836886bf 0xfa2103c2f7040d)))) (q (q (q (w 0xbdc245436585ee 0xdb6248841a86d3 0xeea03cc0790835 0x54c17c437182a6) (w 0xdd6243841a85f3 0xf8a0a8c1510835 0x54c260437b82a6 0xe2e22e841a86fb)) (q (w 0x11021cac1530989 0x54c1da439982a6 0x1c60a980708747 0xc7a01ec2f70079) (w 0x54c0e9431f85ee 0x1617b800483a7 0x63206ac15301a9 0x54c099418d82a6))) (q (q (w 0xcee0a9833a8267 0x135a0bbc15302ed 0xbdc16643a982a6 0x92e17b824a859b) (w 0x106a0abc15302ad 0xbbc20d42f7893a 0xac60a982b085df 0x106a142c1530509)) (q (w 0x54c0d642038406 0xc4e189841a835b 0x71203ac0750835 0x56420d41c582a6) (w 0xc16182841a82b3 0x732052c1530149 0x7d420d415382a6 0x7d6269841a839b)))))))) (q (q (q (q (q (q (q (w 0x64c0c281110355 0x5c40b78163069e 0xac20c2c35d0726 0x4e407041ab82e6) (w 0xb9c18d413d827a 0xc9218dc33f067a 0x13c06843b1829a 0x12641408302876b)) (q (w 0x4840d142818612 0x68e0c783c48243 0x3ee17480fb067d 0x942174c48308fd) (w 0xd541e883bf02c2 0x5860b7817106de 0xcfe0b084490561 0x6a215cc3670571))) (q (q (w 0xa660ba82990722 0x4e0b3801302c9 0xb8419a82e90371 0xf920b2c24303f2) (w 0xb841994167851a 0x6f60ee81bc85d3 0x12ac238815d01c1 0x6a20aec13f0276)) (q (w 0xe4c0d341a982ea 0xdcc16e41a78682 0x92408d41dd8522 0x10cc02980088237) (w 0xc401d80ba8493 0xa4615d834a8077 0x25215dc0dd08f9 0x2204ac073061a)))) (q (q (q (w 0x254048807300b6 0x894100800885bb 0x97c039809105ba 0xdac04a4201812a) (w 0x80603982010126 0x5603980150011 0x12b404a825f044a 0x88a16ec09504be)) (q (w 0xb740ff825f002a 0x8041044015812a 0x25412f8337036e 0xec1884015802a) (w 0x3a418b41b781a6 0x25412f808101d3 0xc41d981b88403 0x10cc029837f03ee))) (q (q (w 0x25412f80150472 0x34c03980030126 0x24406b40038402 0x1cc04080e90012) (w 0x16404a800304be 0x8d2001c09504be 0xa44126806b07aa 0x9402781bf0676)) (q (w 0x72a00ac31706c6 0x1252012c4770006 0xc60cb8301019e 0xd7a029c1a30351) (w 0xc3c196405986b2 0x1ce11e82f680d7 0xabc14e81d90525 0x25622980fe8127))))) (q (q (q (q (w 0x5ac07980e706a1 0x792067c08d07d6 0x7fc11040d7811e 0xc7c139405b80b6) (w 0x16c155800881cf 0x16602c836081d3 0xae0c3802b0311 0x3ce1bd816306c5)) (q (w 0x54207fc46d01d1 0x2b413c416b8486 0x6c41d28226815b 0x6fc10e834a8313) (w 0x6c601380508347 0x72e22883850351 0x4da0cfc19f0635 0x10d40c8819301e2))) (q (q (w 0x10ca0ecc1a9050e 0x740ad41398272 0x90422b41e58122 0x10cc00e80d883ef) (w 0x3f409c80e083ff 0x5c03381e5013e 0x10cc06c81ff0122 0x904056401781a6)) (q (w 0x2b41688008815b 0xc42056c311002e 0x4f403041398926 0x1f403f81b90046) (w 0xfc0db803703f6 0x5c06981390012 0x2b4219831101b2 0x2fc03e8120806f)))) (q (q (q (w 0xec2056c03f0576 0x10ca05fc3a3034a 0x81415e4139806a 0xc240cb8302834b) (w 0xb6414b81a4836f 0xd141f0841f036e 0x69601b841d0272 0x1064147814d05f5)) (q (w 0x10741848135079a 0x69620b841f034a 0xaf20f2c3550739 0xb6418e81fb836a) (w 0x106414781eb058a 0x103c14b836907be 0x101420b81350782 0x69609c8037034a))) (q (q (w 0xcc07080410159 0x1a4031815b01fa 0x9940ea81e3013e 0x2401f803701a6) (w 0x5c09c80d901ae 0x56e21981a50622 0x4f604b813d00d1 0x8520ffc03f00fa)) (q (w 0x7ac20c81b905c6 0x103c114823904e2 0x8c00c834b075e 0xec050803300c6) (w 0xfc0ad81ff0176 0x34c21984050012 0x35c01b8311002e 0x6609c80d9034a)))))) (q (q (q (q (q (w 0x5b416681e1065d 0x5c01e80810762 0x98c12d80048077 0xec047807b0476) (w 0x1606c84330622 0x98c0dc8077098d 0xee047807b0476 0x99412581bb07c9)) (q (w 0x1324090403d84c6 0x25c196802f02be 0xd1c1dc803d0132 0x19420c8021051e) (w 0x92401f82d509a2 0x141b2803b0012 0x105c2198311002e 0xdc00c80d301b2))) (q (q (w 0x1fc02f81b8800b 0x38406084bb0246 0x840118121015a 0x92401f84d100ca) (w 0xc4406c80d30012 0xcc032403d8866 0xfc01782bb0242 0x17e06981fe805f)) (q (w 0x1a403180330159 0x17c13281d503c6 0x2401e803f005e 0x140ac81f501ae) (w 0x10cc1888037002e 0x1600c80d301b2 0x23c069825b0075 0x66188843300f6)))) (q (q (q (w 0x2ec019814100c9 0x2401f803701a6 0x10cc18880170032 0xfc069813c805f) (w 0x10cc00b80190012 0xee188802f00fa 0x8403480fd013d 0x4941678064807b)) (q (w 0xf426480e10242 0xec13281c70372 0x2401f800501a6 0x1f421980170032) (w 0x16188802f00fe 0x3840dc812300dd 0x18c03280210046 0x1fc00280b70066))) (q (q (w 0x2401f802f00fa 0x5c06983110866 0x1606c8019006e 0xdc200bc3510211) (w 0x7ba007c00f0022 0xa341564011835e 0xbe0cb81aa8033 0x103a019c2430129)) (q (w 0x5ec04e40378156 0xd141c680308077 0x1052018c135070e 0xdc144403d894a) (w 0xfe206834b06b6 0xff4206808d06c5 0x18e0a082f280bf 0xae2009c30b0025))))) (q (q (q (q (w 0xc44034c3410726 0x6841e580e080df 0x76203bc2e105ca 0xdc145841d029a) (w 0xe0c1c9834b06b6 0x84c20f407d8682 0x4540ee407f883a 0x1dc20f81b70432)) (q (w 0x664138841903d2 0x103c20e822f0156 0xa6c03e8005081a 0xc9c1d6838700de) (w 0xc4c25e4077826a 0xfd40d482df031e 0xd6c01b828b083a 0x1dc1a083930696))) (q (q (w 0xd041c9807e80fb 0x3aa03ec07d012f 0x7ac15b8145043e 0xbbc0d0841901c2) (w 0xf0421982170066 0xde40b44033826a 0xd9c1a68197034e 0x2341d483b5009a)) (q (w 0x29c1a083830156 0xeac1ad8135075a 0xa6c002840d0696 0x1bc03e8033083e) (w 0x6a2019c40f00ee 0x1be1a081970726 0x102203bc1970395 0x9401f407d80a6)))) (q (q (q (w 0xe4c019807d007f 0x41c097407d8682 0x10c4044819301e2 0xa140e58287031a) (w 0x102420384d500e2 0x2661a083830166 0x1f6019807d007e 0xfc20482130815)) (q (w 0xcc03e83410726 0xa8c0c980de807f 0x1f61a483510266 0x2760d082ef01c1) (w 0xc4c25e812b0819 0xac40cd818f011a 0x2b6019803f09aa 0x2ce15b813f05e9))) (q (q (w 0x384004814f06e9 0xb94085810d01da 0xb9c09640b78486 0x17a05dc2090446) (w 0x38202fc0ad004a 0x2cc02f819f0342 0x2b405b80bb0386 0x1354158403f807e)) (q (w 0xfc019840b032e 0x2340ed405f804a 0xfc20f841d02ea 0xfe207805f081a) (w 0x10cc01980350809 0x114c0704033807e 0xb8417982e50276 0x1261508048807f))))))) (q (q (q (q (q (q (w 0x94c0ef83270501 0xe0414c805f871e 0x53410980cb016a 0xd9c02581970612) (w 0x107420283f5083e 0x2b6019826b007e 0x17a05bc141094d 0x2d414c83810146)) (q (w 0x65c18480770426 0x2dc20e841f06ce 0x17e019826b015a 0x17c0198165012d) (w 0x7f40e780e880bf 0xc7202fc03300be 0x1d40b5407785c2 0xec203ac323047a))) (q (q (w 0x25e2068367011a 0x2d602f80ad800a 0x1d40dc81c90885 0x2400e824303f2) (w 0x364019848906da 0x2d402f84330622 0xda42228464803b 0xcc03f82830902)) (q (w 0x17e00e8345071a 0x63c1ca845501c1 0x6d412a819f067a 0xda40d08465040e) (w 0xe34034805f00fe 0x2b400e8033068a 0x1a6082818680bf 0x9602f8025012d)))) (q (q (q (w 0x28c0ca80f301a9 0x103202fc345071a 0x1d6040808d0716 0x2203fc43b0139) (w 0x25e118836d0656 0x107c04b81d100fd 0x2341ff8197081a 0xd9c0cd805f0562)) (q (w 0xce012801d0066 0x68417780b301c1 0xa3411f407f8622 0x55c16d8307058e) (w 0xddc0788137020a 0xe3406d807f083e 0x4d41e0834507c2 0x2341928149028e))) (q (q (w 0x10341a38357097e 0xcc20c8367000a 0x103a012c025003a 0xc1c0a94033838a) (w 0xe2404a8103089e 0x100a03fc025052e 0xa2c0ec40978132 0x53404b8037083a)) (q (w 0xd2c1ad8345071a 0x108204bc34706ae 0xac40d4844b051e 0xbf4183833d031e) (w 0xe34232822905fe 0x5341a383cf068a 0x9403f809706d2 0xb840fd807680ff))))) (q (q (q (q (w 0xf6c11b4077804a 0x4bc1518050812f 0x2140828107071a 0x1c40c68345001e) (w 0x106420e8417050a 0x85c012840f006e 0x3d2007c07700fe 0xef41cf81bb0022)) (q (w 0xa41a48001044a 0x3340458087008a 0x25c20683f306c6 0xd6c135821703ce) (w 0x61a383b90696 0xb1408282d9067d 0xf3c1e0800102ee 0xa3c1a381350772))) (q (q (w 0xcc40128421084a 0x2840c1400186d2 0x43c09880e28023 0xd9c07d82870862) (w 0xf0400880cd008a 0x4d41ad8357079e 0xb2420c834b068e 0x1dc007805b0002)) (q (w 0x10ba000c02500fe 0x3240d1400f8142 0x9dc11481e70522 0x460df80a104ea) (w 0xc5418181790231 0x65c18082b5033a 0xf8420e841f0612 0xafc0008345071a)))) (q (q (q (w 0x41416d82c68053 0x83412781e480a3 0x674049815701ee 0xee41e082b10686) (w 0xbe41c683d707c2 0xd1c09a8197056a 0x105c20f8309068a 0xa41648419083a)) (q (w 0x5da000c0250002 0x9440bf82c7041e 0x64c1aa83c707a6 0xa61a383cf0322) (w 0xa407c80f100b1 0x16614782b103a6 0x6041a1824f0501 0x10d203bc0ab0146))) (q (q (w 0x604044829f01ca 0x6a40cd81170322 0xd141c6828702ea 0x104c208834706ae) (w 0x66a03fc0250156 0x10341b38089811a 0x1fc05082750462 0x113417a407f8002)) (q (w 0x4c40c7847b0372 0xd141c682870352 0xe3402982950672 0x14e1b18081068a) (w 0xd6c02982890819 0x14e01280010696 0x25e0e083050371 0x1072023c04700f9)))))) (q (q (q (q (q (w 0x6e2029c07f00a6 0x19403380430046 0xfec1fb830501ba 0x4c42068401008e) (w 0xf402f80850106 0xe341ad8081050e 0xd2c1b18045001a 0x14c20a8285068a)) (q (w 0x8e03f8001083a 0x6604a80190871 0x11e03f807506c5 0xac2011c0010046) (w 0x65c20980ab01e6 0x8e011806f0046 0xe2c048808f0011 0x4023802280a7))) (q (q (w 0x20404b82648003 0x1c10180b08047 0x3c14440078462 0x11e0568000801f) (w 0x106402281eb0345 0xd1c1dc801900ce 0x5140108405037e 0x34c0d082ef01c2)) (q (w 0x103c1888005081a 0xaa200cc43301b2 0x8aa033c26f04f6 0x13c026833b04d2) (w 0x103413881a3018e 0x9a40f6404f800a 0x13c13680bd0522 0xeac053827f04fa)))) (q (q (q (w 0x6fc1a583af06b6 0xca027c005081a 0xe64081804f00ce 0x103c00c841f032e) (w 0xd2c1d7834507c2 0x105c20e8139080a 0x401b8025008e 0x6e400f80088033)) (q (w 0x27c12b807b0202 0x8402d80030136 0x9dc070840503e6 0x9d426780410022) (w 0x364002840d01a6 0xe05084330622 0x9a4133820b0311 0x103419d821b0346))) (q (q (w 0x461a5839b000a 0xbe417d809300ed 0xf5c18480ff0592 0xf3c1dc834507c2) (w 0x107c0088405068e 0x105c06180c50006 0x15c0dc400381b6 0x10cc122823d0012)) (q (w 0xc13a801f80b6 0x4420280a103ae 0x105c20e80c3018a 0xf12001c00501b6) (w 0x18423282750172 0x34412e80450452 0xeac1ad8005081a 0x51404680d30652))))) (q (q (q (q (w 0x11c17780e10042 0xc4406c834b0342 0x6fc00c80030866 0x10340128417080a) (w 0x542008c001000a 0x6cc07f8295003e 0x44056831106da 0x940008019083e)) (q (w 0x134134822c8023 0x34419d83b504ba 0xb4c20c401f837e 0x31c0d181e70582) (w 0xc0c10882d9003e 0x103414b83090686 0xd6c1a283e1000a 0x40c20b834b0756))) (q (q (w 0x1b41a9811e803f 0x3441da825d009a 0x6f2010c3ab06b6 0xe9c0f882270586) (w 0x82c01683530742 0x22c043821b0346 0x6fc00f8021018e 0xe6c06d8005081a)) (q (w 0x105c1a383b90696 0x7e0cb839906f6 0x2340a581b101a1 0x11c1b680090016) (w 0xe6400f840500b6 0xc008819706f6 0x36c206841d0622 0xd2c1ad801904d6)))) (q (q (q (w 0x60128001000a 0x732001c14108cd 0x3ec20f400b893e 0x5f401d830101c2) (w 0xfd415080dd030a 0x204025804d07fe 0x1c4142805f071a 0xdc0d683450682)) (q (w 0x460008405081e 0xeda00cc31f04e9 0xc4213401f815e 0x9618f83d88043) (w 0x2140138113002d 0x3600683a3031a 0xd8a002c0050819 0xc41788397001a))) (q (q (w 0x1032006c341085a 0x174004400f801e 0x1004007805b03ee 0x3e1a0842d00be) (w 0x3a00bc16700f1 0xafc0068031048e 0x1032013c001048e 0xe5c01e83630046)) (q (w 0x91c1a0842d001e 0x62a007c0010252 0xc04098816d00d6 0xd141c6800f056a) (w 0x3e01380010252 0x8e035848d065d 0x12da007c139001d 0x4fc08e818f0632))))))))) (q (q (q (q (q (w 0xe2408184a7030e 0x9c018841e804f 0xa5c15f834106ba 0x68a013c001029a) (w 0x40c16b81e7018a 0x107c0cb81550746 0x10140a68141094e 0x9c00284170866)) (q (w 0x32013c297001e 0x117c011400d857e 0xc041b1816d0142 0xe34007840b00ea) (w 0x8e00082e9068a 0xdf2003c00700a5 0xe341fd8173014a 0x58c00a402d868a))) (q (q (w 0x5bc0038259081a 0x65c18083f902e2 0x105c20f80ef005e 0xafc13582e90046) (w 0xd741a2838d004e 0x3c00880010682 0xc3c0a180e0800f 0xee400b81f502fa)) (q (w 0x36420281bf068e 0x1c00284170866 0x1e0078001004e 0x64c0c880f10025) (w 0xe0c15881d30862 0x1a007c14d0682 0xfc0034011803a 0x12d401c80088027)))) (q (q (q (w 0xa9408d801b0032 0x4415982a7004a 0x39a00ac0070026 0x4c00884790596) (w 0x3200ac015000e 0xc21980150026 0x119a001c011000e 0xc005400d82ba)) (q (w 0x2fa001c0070022 0xe0c04680cf0152 0x1e0a680050682 0x1062005c4370605) (w 0x4d41e0800f00b2 0xa40348160801f 0xee41a0835d051e 0xf3c0a681350782))) (q (q (w 0x2008c171068e 0xc040074013848e 0x108a007c345071a 0x12409b40118022) (w 0x5540158111069e 0x5c40088197056a 0x10b4010800f02de 0x534190834106ba)) (q (w 0x3e00080030026 0xbec17f8233000d 0x107c20b828f00a2 0xf3c0078419000a) (w 0x4c09a83c1068e 0xbaa003c14d0006 0x3e0fa80e10276 0x10340408261060a))))) (q (q (q (w 0x74c044819b0262 0x127c0074011800e 0x440b6800700d6 0x3e0008013005a) (w 0xf8417982d90015 0xad4098816d068a 0xd141c68301032e 0x22005c001001e)) (q (w 0xbb424b801f048a 0x1cc031814300aa 0x50406c831101a6 0x10c17640098866) (w 0xbcc022812700ca 0x2420781eb0346 0x105c01a8141080a 0x34c14a83110866))) (w 0x4c0038419000a 0xe000800b0006 0x1800d0001 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2332599 : (runProg 5 (evenMask 217) (s2332599,get4 s2332599 0) p2332599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  intro h23 h48 h55 h56 h59 h61 h95 h97 h104 h108 h110 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R (R (R (R (R Z2482 u104 104) u108 108) u110 110) u111 111) u128 128)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u87 := (R (R (R Z4025 u23 23) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u120 := (R (R (R Z4137 u48 48) u56 56) u112 112)
  have u96 := (R u127 (R u95 (R u87 Z1588 87) 95) 127)
  have u93 := (R u127 (R u95 (R u87 Z1594 87) 95) 127)
  have u91 := (R u127 (R u95 (R u87 Z1597 87) 95) 127)
  have u79 := (R u127 (R u95 (R u87 Z1599 87) 95) 127)
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u27 := (R (R (R Z4041 u48 48) u91 91) u112 112)
  have u29 := (R (R (R Z4056 u48 48) u93 93) u112 112)
  have u32 := (R (R (R Z4070 u48 48) u96 96) u112 112)
  have good : Claims4 f s2332599 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1894,Z3960,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z512,(R Z2351 u48 48),Z512,Z512⟩,⟨(R u82 Z1011 82),(R (R Z2959 u123 123) u125 125),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u29 Z1453 29),Z3575,(R u29 Z1453 29),(R u29 Z1453 29)⟩⟩,⟨⟨Z184,(R (R (R Z2008 u104 104) u111 111) u119 119),Z4156,Z184⟩,⟨Z618,(R (R Z2620 u55 55) u59 59),Z618,Z618⟩,⟨(R u82 Z1113 82),Z3071,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1546,Z3670,Z1546,Z1546⟩⟩,⟨⟨Z287,Z2103,Z287,Z287⟩,⟨(R Z723 u110 110),Z2710,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u120 (R u87 Z1218 87) 120),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u120 (R u87 Z1218 87) 120),(R u120 (R u87 Z1218 87) 120)⟩,⟨Z1777,Z3803,Z1777,Z1777⟩⟩,⟨⟨Z400,(R (R (R Z2217 u108 108) u111 111) u123 123),Z400,Z400⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u120 Z2781 120),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u27 Z1343 27),Z3385,(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R u98 Z1828 98),Z3873,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1903 u97 97),Z4112,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u27 (R u15 Z529 15) 27),(R u63 (R u15 Z2401 15) 63),(R u27 (R u15 Z529 15) 27),(R u27 (R u15 Z529 15) 27)⟩,⟨(R (R Z1046 u17 17) u23 23),Z2966,(R (R Z1046 u17 17) u23 23),(R (R Z1046 u17 17) u23 23)⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),Z3596,(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R (R u29 Z1470 29) u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z207 1),Z2064,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 (R u15 Z632 15) 29),(R (R Z2645 u119 119) u123 123),(R u29 (R u15 Z632 15) 29),(R u29 (R u15 Z632 15) 29)⟩,⟨(R u87 Z1158 87),Z3112,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z3706,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩⟩,⟨⟨(R u15 Z305 15),(R Z2114 u97 97),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u15 Z735 15),(R (R Z2726 u55 55) u61 61),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u29 (R u27 Z1236 27) 29),Z3317,(R u29 (R u27 Z1236 27) 29),(R u29 (R u27 Z1236 27) 29)⟩,⟨Z1782,Z3823,Z1782,Z1782⟩⟩,⟨⟨(R Z405 u104 104),Z2231,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R (R Z940 u17 17) u23 23),(R u120 Z2794 120),(R (R Z940 u17 17) u23 23),(R (R Z940 u17 17) u23 23)⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),Z3467,(R (R (R u27 Z1366 27) u31 31) u59 59),(R (R (R u27 Z1366 27) u31 31) u59 59)⟩,⟨Z1854,Z3881,Z1854,Z1854⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u34 Z1922 34),Z4127,(R u1 Z101 1)⟩,⟨Z547,(R (R (R Z2511 u17 17) u33 33) u50 50),Z547,Z547⟩,⟨(R u18 Z1077 18),Z2995,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u32 (R u29 Z1501 29) 32),Z3616,(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩⟩,⟨⟨(R u65 Z227 65),Z2077,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z665 u79 79) u93 93),(R (R Z2673 u50 50) u56 56),(R (R Z665 u79 79) u93 93),(R (R Z665 u79 79) u93 93)⟩,⟨Z1182,Z3177,Z1182,Z1182⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3745,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R Z323 u23 23),(R u34 Z2125 34),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R u15 Z750 15) u31 31),(R (R Z2748 u119 119) u125 125),(R (R u15 Z750 15) u31 31),(R (R u15 Z750 15) u31 31)⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),Z3325,(R (R (R Z1282 u81 81) u91 91) u93 93),(R (R (R Z1282 u81 81) u91 91) u93 93)⟩,⟨Z1792,Z3847,Z1792,Z1792⟩⟩,⟨⟨(R u65 Z443 65),(R Z2302 u61 61),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u18 Z971 18),(R (R u120 (R Z2907 u119 119) 120) u128 128),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u32 (R u27 Z1399 27) 32),Z3493,(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨(R Z1877 u33 33),Z3885,(R Z1877 u33 33),(R Z1877 u33 33)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1971,(R (R Z4136 u48 48) u112 112),(R u65 Z129 65)⟩,⟨Z599,(R (R (R Z2539 u81 81) u97 97) u114 114),Z599,Z599⟩,⟨(R u18 Z1089 18),Z3004,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R u29 Z1509 29),Z3633,(R u29 Z1509 29),(R u29 Z1509 29)⟩⟩,⟨⟨(R u65 Z237 65),Z2093,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z705,(R u120 Z2690 120),Z705,Z705⟩,⟨(R u87 Z1211 87),(R (R (R Z3224 u110 110) u125 125) u128 128),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3787,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u87 Z336 87),(R Z2191 u59 59),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u32 (R u15 Z783 15) 32),Z2753,(R u32 (R u15 Z783 15) 32),(R u32 (R u15 Z783 15) 32)⟩,⟨(R u82 Z1325 82),Z3335,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u34 Z1801 34),Z3860,(R u34 Z1801 34),(R u34 Z1801 34)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z2327 u110 110) u125 125),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u18 Z983 18),(R (R Z2933 u59 59) u61 61),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u32 Z1412 32),Z3500,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z1886,(R (R Z3931 u48 48) u112 112),Z1886,Z1886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1898,Z4104,(R u65 Z24 65)⟩,⟨(R u27 (R u15 Z518 15) 27),(R u63 Z2396 63),(R u27 (R u15 Z518 15) 27),(R u27 (R u15 Z518 15) 27)⟩,⟨Z1023,(R (R Z2960 u123 123) u125 125),Z1023,Z1023⟩,⟨(R u29 Z1464 29),Z3579,(R u29 Z1464 29),(R u29 Z1464 29)⟩⟩,⟨⟨Z185,(R (R (R Z2009 u104 104) u111 111) u119 119),Z4157,Z185⟩,⟨(R u29 (R u15 Z621 15) 29),Z2630,(R u29 (R u15 Z621 15) 29),(R u29 (R u15 Z621 15) 29)⟩,⟨(R u82 Z1115 82),(R Z3092 u59 59),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1548 u93 93) u96 96),Z3686,(R (R Z1548 u93 93) u96 96),(R (R Z1548 u93 93) u96 96)⟩⟩,⟨⟨Z288,Z2106,Z288,Z288⟩,⟨(R u15 Z725 15),Z2719,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u120 Z1224 120),(R u63 Z3265 63),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1778,Z3806,Z1778,Z1778⟩⟩,⟨⟨(R Z401 u104 104),(R (R (R Z2219 u108 108) u111 111) u123 123),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z917,(R u120 Z2782 120),Z917,Z917⟩,⟨(R u27 Z1344 27),Z3460,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨(R u98 Z1829 98),Z3874,(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩⟩,⟨⟨⟨Z88,(R u34 Z1906 34),Z4113,Z88⟩,⟨(R u15 Z530 15),(R u63 (R u15 Z2402 15) 63),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u87 Z1053 87),(R Z2991 u50 50),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),Z3613,(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R (R u29 Z1471 29) u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z211 1),Z2065,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u29 (R u15 Z634 15) 29),(R (R Z2646 u119 119) u123 123),(R u29 (R u15 Z634 15) 29),(R u29 (R u15 Z634 15) 29)⟩,⟨(R u95 (R u87 Z1160 87) 95),(R (R (R Z3118 u108 108) u123 123) u128 128),(R u95 (R u87 Z1160 87) 95),(R u95 (R u87 Z1160 87) 95)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z3722,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩⟩,⟨⟨(R u15 Z309 15),(R Z2115 u97 97),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R u15 Z747 15) u31 31),Z2732,(R (R u15 Z747 15) u31 31),(R (R u15 Z747 15) u31 31)⟩,⟨(R u29 (R u27 Z1247 27) 29),Z3318,(R u29 (R u27 Z1247 27) 29),(R u29 (R u27 Z1247 27) 29)⟩,⟨Z1789,Z3830,Z1789,Z1789⟩⟩,⟨⟨(R u1 Z424 1),Z2276,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u87 Z950 87),(R u120 Z2795 120),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),Z3488,(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R (R u27 Z1367 27) u31 31) u59 59)⟩,⟨Z1866,Z3882,Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u98 Z1937 98),Z4131,(R u1 Z102 1)⟩,⟨(R (R Z559 u79 79) u91 91),Z2525,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,⟨(R u18 Z1081 18),Z2997,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u32 (R u29 Z1502 29) 32),Z3619,(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩⟩,⟨⟨(R u65 Z231 65),Z2080,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z667 u79 79) u93 93),(R u120 Z2678 120),(R (R Z667 u79 79) u93 93),(R (R Z667 u79 79) u93 93)⟩,⟨(R u32 Z1196 32),(R Z3199 u61 61),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u98 Z1735 98),Z3756,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z330,(R u34 Z2128 34),Z330,Z330⟩,⟨Z777,(R Z2749 u119 119),Z777,Z777⟩,⟨(R u18 Z1303 18),Z3327,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R Z1794 u97 97),Z3849,(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z2323 u110 110) u111 111) u125 125),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u18 Z972 18),(R (R u120 (R (R Z2909 u104 104) u119 119) 120) u128 128),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u32 (R u27 Z1400 27) 32),Z3495,(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨Z1880,Z3886,Z1880,Z1880⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1983 u55 55),(R (R Z4138 u48 48) u112 112),(R u65 Z130 65)⟩,⟨(R Z613 u108 108),Z2594,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u18 Z1094 18),Z3010,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u29 Z1510 29),Z3635,(R u29 Z1510 29),(R u29 Z1510 29)⟩⟩,⟨⟨(R u65 Z238 65),Z2094,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z719 u110 110),(R u120 Z2691 120),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u120 (R u87 Z1212 87) 120),(R (R Z3225 u125 125) u128 128),(R u120 (R u87 Z1212 87) 120),(R u120 (R u87 Z1212 87) 120)⟩,⟨Z1746,Z3789,Z1746,Z1746⟩⟩,⟨⟨(R u87 Z342 87),(R Z2195 u59 59),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u32 (R u15 Z785 15) 32),Z2762,(R u32 (R u15 Z785 15) 32),(R u32 (R u15 Z785 15) 32)⟩,⟨(R u82 Z1328 82),Z3337,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u34 Z1802 34),Z3861,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩,⟨⟨Z486,(R (R Z2328 u111 111) u125 125),Z486,Z486⟩,⟨(R u82 Z1000 82),(R (R Z2934 u59 59) u61 61),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1436,Z3521,Z1436,Z1436⟩,⟨Z1887,Z3939,Z1887,Z1887⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1900 u97 97),(R (R Z4105 u48 48) u112 112),(R u65 Z25 65)⟩,⟨(R u27 (R u15 Z524 15) 27),(R u63 (R u15 Z2398 15) 63),(R u27 (R u15 Z524 15) 27),(R u27 (R u15 Z524 15) 27)⟩,⟨(R u29 Z1032 29),(R (R Z2964 u123 123) u125 125),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R (R u29 Z1468 29) u31 31),Z3589,(R (R u29 Z1468 29) u31 31),(R (R u29 Z1468 29) u31 31)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z2010 u111 111) u119 119),Z4160,(R u1 Z205 1)⟩,⟨(R u29 (R u15 Z630 15) 29),(R (R Z2641 u119 119) u123 123),(R u29 (R u15 Z630 15) 29),(R u29 (R u15 Z630 15) 29)⟩,⟨(R u82 Z1120 82),(R Z3093 u59 59),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u32 Z1618 32),Z3690,(R u32 Z1618 32),(R u32 Z1618 32)⟩⟩,⟨⟨Z300,Z2109,Z300,Z300⟩,⟨(R u15 Z726 15),(R (R Z2721 u55 55) u61 61),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u120 Z1227 120),(R u63 (R u32 Z3268 32) 63),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨Z1779,Z3813,Z1779,Z1779⟩⟩,⟨⟨(R Z403 u104 104),(R (R (R Z2221 u108 108) u111 111) u123 123),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u27 Z926 27),(R u120 Z2783 120),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),Z3462,(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R (R u27 Z1363 27) u31 31) u59 59)⟩,⟨(R (R Z1850 u104 104) u108 108),Z3875,(R (R Z1850 u104 104) u108 108),(R (R Z1850 u104 104) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u34 Z1910 34),(R (R Z4115 u48 48) u112 112),(R u1 Z99 1)⟩,⟨(R u27 (R u15 Z531 15) 27),Z2488,(R u27 (R u15 Z531 15) 27),(R u27 (R u15 Z531 15) 27)⟩,⟨(R u87 Z1065 87),Z2992,(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),Z3614,(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R (R u29 Z1473 29) u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z213 1),Z2067,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z651,Z2647,Z651,Z651⟩,⟨(R u95 (R u87 Z1163 87) 95),(R (R (R Z3120 u108 108) u123 123) u128 128),(R u95 (R u87 Z1163 87) 95),(R u95 (R u87 Z1163 87) 95)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z3735,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩⟩,⟨⟨(R u15 Z315 15),(R u34 Z2119 34),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R u15 Z748 15) u31 31),Z2736,(R (R u15 Z748 15) u31 31),(R (R u15 Z748 15) u31 31)⟩,⟨(R u29 (R u27 Z1248 27) 29),Z3319,(R u29 (R u27 Z1248 27) 29),(R u29 (R u27 Z1248 27) 29)⟩,⟨Z1790,Z3835,Z1790,Z1790⟩⟩,⟨⟨(R u1 Z426 1),Z2281,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u87 Z962 87),(R Z2804 u114 114),(R u87 Z962 87),(R u87 Z962 87)⟩,⟨Z1394,Z3489,Z1394,Z1394⟩,⟨Z1867,Z3883,Z1867,Z1867⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1955 u104 104) u110 110),Z4132,(R u65 Z125 65)⟩,⟨(R (R Z564 u79 79) u91 91),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,⟨(R u18 Z1083 18),Z2998,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u32 (R u29 Z1503 29) 32),Z3620,(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩⟩,⟨⟨(R u65 Z232 65),(R Z2089 u33 33),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z668 u79 79) u93 93),(R u120 Z2679 120),(R (R Z668 u79 79) u93 93),(R (R Z668 u79 79) u93 93)⟩,⟨(R u32 Z1199 32),(R Z3200 u61 61),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u98 Z1736 98),Z3763,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u87 Z332 87),(R u98 Z2151 98),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u32 (R u15 Z780 15) 32),(R (R Z2750 u119 119) u125 125),(R u32 (R u15 Z780 15) 32),(R u32 (R u15 Z780 15) 32)⟩,⟨(R u82 Z1316 82),Z3328,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R Z1795 u97 97),Z3854,(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z2325 u110 110) u111 111) u125 125),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u18 Z974 18),(R (R u120 (R (R Z2910 u104 104) u119 119) 120) u128 128),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u32 (R u27 Z1401 27) 32),Z3496,(R u32 (R u27 Z1401 27) 32),(R u32 (R u27 Z1401 27) 32)⟩,⟨Z1881,(R (R Z3909 u48 48) u112 112),Z1881,Z1881⟩⟩⟩,⟨⟨⟨Z172,(R Z1984 u55 55),(R (R Z4139 u48 48) u112 112),Z172⟩,⟨(R Z614 u108 108),(R (R Z2615 u55 55) u59 59),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u82 Z1103 82),(R Z3015 u114 114),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u32 Z1513 32),Z3641,(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩,⟨⟨(R u65 Z239 65),Z2096,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z720 u110 110),(R Z2697 u114 114),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u87 Z1214 87),(R (R (R Z3226 u110 110) u125 125) u128 128),(R u87 Z1214 87),(R u87 Z1214 87)⟩,⟨Z1754,Z3793,Z1754,Z1754⟩⟩,⟨⟨(R u87 Z345 87),(R Z2196 u59 59),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z814,(R (R Z2776 u50 50) u56 56),Z814,Z814⟩,⟨(R u82 Z1329 82),Z3339,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u34 Z1811 34),Z3866,(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩,⟨⟨Z497,Z2335,Z497,Z497⟩,⟨(R u82 Z1007 82),(R (R Z2935 u59 59) u61 61),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1440,Z3524,Z1440,Z1440⟩,⟨Z1892,Z3951,Z1892,Z1892⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1901 u97 97),Z4109,(R u65 Z28 65)⟩,⟨(R u15 Z525 15),(R u63 Z2399 63),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u29 Z1043 29),Z2965,(R u29 Z1043 29),(R u29 Z1043 29)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),Z3591,(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R u29 Z1469 29) u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z2037 u48 48) u56 56),Z4161,(R u1 Z206 1)⟩,⟨(R u15 Z631 15),(R (R Z2642 u119 119) u123 123),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u82 Z1121 82),(R Z3094 u59 59),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z3696,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩⟩,⟨⟨(R u15 Z302 15),(R Z2111 u97 97),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u15 Z729 15),(R (R Z2722 u55 55) u61 61),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1235,(R u63 (R u32 Z3271 32) 63),Z1235,Z1235⟩,⟨Z1780,Z3817,Z1780,Z1780⟩⟩,⟨⟨(R Z404 u104 104),Z2226,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u27 Z937 27),(R u120 Z2793 120),(R u27 Z937 27),(R u27 Z937 27)⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),Z3465,(R (R (R u27 Z1364 27) u31 31) u59 59),(R (R (R u27 Z1364 27) u31 31) u59 59)⟩,⟨Z1852,Z3880,Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u34 Z1911 34),(R (R Z4124 u48 48) u112 112),(R u1 Z100 1)⟩,⟨Z542,Z2499,Z542,Z542⟩,⟨(R (R Z1074 u81 81) u93 93),Z2994,(R (R Z1074 u81 81) u93 93),(R (R Z1074 u81 81) u93 93)⟩,⟨Z1500,Z3615,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z225 65),Z2076,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z653,Z2655,Z653,Z653⟩,⟨(R (R u87 Z1178 87) u119 119),(R (R (R Z3122 u108 108) u123 123) u128 128),(R (R u87 Z1178 87) u119 119),(R (R u87 Z1178 87) u119 119)⟩,⟨(R u34 Z1719 34),Z3739,(R u34 Z1719 34),(R u34 Z1719 34)⟩⟩,⟨⟨(R u15 Z318 15),(R u34 Z2122 34),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R u15 Z749 15) u31 31),(R (R Z2747 u119 119) u125 125),(R (R u15 Z749 15) u31 31),(R (R u15 Z749 15) u31 31)⟩,⟨Z1271,Z3321,Z1271,Z1271⟩,⟨Z1791,Z3837,Z1791,Z1791⟩⟩,⟨⟨(R u65 Z437 65),(R Z2300 u61 61),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z967 u81 81) u91 91),(R (R u120 (R (R Z2906 u104 104) u119 119) 120) u128 128),(R (R Z967 u81 81) u91 91),(R (R Z967 u81 81) u91 91)⟩,⟨(R u32 (R u27 Z1395 27) 32),Z3491,(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨(R Z1874 u33 33),Z3884,(R Z1874 u33 33),(R Z1874 u33 33)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1958,(R (R Z4135 u48 48) u112 112),(R u65 Z127 65)⟩,⟨Z593,(R (R (R Z2538 u81 81) u97 97) u114 114),Z593,Z593⟩,⟨(R u18 Z1087 18),Z3003,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u32 (R u29 Z1504 29) 32),Z3632,(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩⟩,⟨⟨(R u65 Z233 65),Z2091,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z670 u79 79) u93 93),(R u120 Z2680 120),(R (R Z670 u79 79) u93 93),(R (R Z670 u79 79) u93 93)⟩,⟨(R (R Z1205 u23 23) u56 56),(R Z3201 u61 61),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R u98 Z1739 98),Z3769,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z333,(R u98 Z2152 98),Z333,Z333⟩,⟨(R u15 Z782 15),(R (R Z2752 u119 119) u125 125),(R u15 Z782 15),(R u15 Z782 15)⟩,⟨(R u82 Z1323 82),Z3333,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R Z1796 u97 97),Z3858,(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z2326 u110 110) u111 111) u125 125),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u18 Z981 18),Z2912,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R u32 Z1407 32),Z3498,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z1882,Z3917,Z1882,Z1882⟩⟩⟩,⟨⟨⟨Z176,(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z4140 u48 48) u112 112),Z176⟩,⟨(R Z616 u108 108),(R (R Z2616 u55 55) u59 59),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u82 Z1109 82),(R Z3016 u114 114),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1545,Z3665,Z1545,Z1545⟩⟩,⟨⟨Z275,Z2102,Z275,Z275⟩,⟨(R Z721 u110 110),Z2700,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u120 (R u87 Z1215 87) 120),(R (R (R Z3227 u110 110) u125 125) u128 128),(R u120 (R u87 Z1215 87) 120),(R u120 (R u87 Z1215 87) 120)⟩,⟨Z1763,Z3800,Z1763,Z1763⟩⟩,⟨⟨Z391,Z2211,Z391,Z391⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2779 u50 50) u56 56),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1332 82),Z3341,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u34 Z1813 34),Z3868,(R u34 Z1813 34),(R u34 Z1813 34)⟩⟩,⟨⟨Z498,Z2337,Z498,Z498⟩,⟨(R u82 Z1009 82),(R (R Z2938 u59 59) u61 61),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u29 Z1452 29),Z3546,(R u29 Z1452 29),(R u29 Z1452 29)⟩,⟨Z1893,(R (R Z3952 u48 48) u112 112),Z1893,Z1893⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2332599 ok2332599)
