import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 3457387) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 6509830173) (lf 56630151012359) (lf 128108608643271)) (node (node (lf 9961593089371192508422) (lf 10201096216) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 11879653513) (lf 15906513101) (lf 132506789224625)) (node (node (lf 47830836387863) (lf 15704809578) (lf 47830836387863) (lf 47830836387863)) (lf 3691405331) (lf 119861130453138) (lf 3195139)) (node (node (lf 120407194837147) (lf 15369683030) (lf 120407194837147) (lf 120407194837147)) (lf 1414163272302936090) (lf 53332555817045) (lf 3473729))) (node (node (node (lf 10134610055) (lf 3309941) (lf 10134610055) (lf 10134610055)) (lf 1008894837821505680) (lf 1035945575462789254) (lf 132506789404841)) (node (node (lf 26939175854089) (lf 100066027552796) (lf 26939175854089) (lf 26939175854089)) (lf 8633913991695816810658) (lf 114363102478534) (lf 8121131061)) (node (node (lf 118208171548823) (lf 15436464230) (lf 118208171548823) (lf 118208171548823)) (lf 16443154611) (lf 52232775720983) (lf 3162391)) (node (node (lf 33537319477275) (lf 126458870415456) (lf 33537319477275) (lf 33537319477275)) (lf 4094009373) (lf 105180088500219139439820828) (lf 3440975))) (node (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (lf 1482921) (lf 58829174317131) (lf 130307900334283)) (node (node (lf 1204243) (lf 100066161770526) (lf 1204243) (lf 1204243)) (lf 15906250925) (lf 114912858284177) (lf 13872528070709319761976)) (node (node (lf 84626873552489231146975240) (lf 136351656640566) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12416639143) (lf 53332287348821) (lf 3195173)) (node (node (lf 18144022421519) (lf 136354877866086) (lf 18144022421519) (lf 18144022421519)) (lf 1532079) (lf 53332555735073) (lf 3211609))) (node (node (node (lf 7453250302387237781643) (lf 119856431841296) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8486285992611741450374) (lf 129206509461643) (lf 139104396091627)) (node (node (lf 7748434236364146507923) (lf 12215148598) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030849709) (lf 50033618231379) (lf 16980541676)) (node (node (lf 50029859676187) (lf 1876035) (lf 50029859676187) (lf 50029859676187)) (lf 94300641405253634983526424) (lf 1794139) (lf 3408183)) (node (lf 1318945) (lf 811075) (lf 128658163130530) (lf 3162467)))) (node (node (node (node (lf 1204363) (lf 3309933) (lf 1204363) (lf 1204363)) (lf 6509830161) (lf 98531217821732469624815622) (lf 127558852821190)) (node (node (lf 96216999387271) (lf 123155503644696) (lf 96216999387271) (lf 96216999387271)) (lf 15637749897) (lf 44535523139655) (lf 132506722107568)) (node (node (lf 47830836371475) (lf 16644333688) (lf 47830836371475) (lf 47830836371475)) (lf 6863008549520194945170) (lf 7852433491) (lf 3326211)) (node (node (lf 120407060603019) (lf 136353804124246) (lf 120407060603019) (lf 120407060603019)) (lf 12550758555) (lf 68725718605909) (lf 3178821))) (node (node (node (lf 13355901063) (lf 3408249) (lf 13355901063) (lf 13355901063)) (lf 417827) (lf 7047028807) (lf 136905372803241)) (node (node (lf 79724190736521) (lf 119857237147676) (lf 79724190736521) (lf 79724190736521)) (lf 4094009387) (lf 1712209) (lf 139104933028021)) (node (node (lf 118208171532435) (lf 16912859260) (lf 118208171532435) (lf 118208171532435)) (lf 12685058197) (lf 12617996333166656897094) (lf 3490073)) (node (node (lf 86322065875085) (lf 138553498501216) (lf 86322065875085) (lf 86322065875085)) (lf 103916399665309) (lf 6510338135) (lf 3211601))) (node (node (node (lf 2885902347) (lf 3506559) (lf 2885902347) (lf 2885902347)) (lf 1876149) (lf 58829174300683) (lf 129758144512202)) (node (node (lf 5570224147) (lf 119857371365406) (lf 5570224147) (lf 5570224147)) (lf 97318524510375) (lf 132506252353741) (lf 16712106168)) (node (node (lf 101715631349911) (lf 117660227125306) (lf 101715631349911) (lf 101715631349911)) (lf 12282290327) (lf 66526963769431) (lf 3326245)) (node (node (lf 10551681742394114621454) (lf 138554169589866) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 1433759) (lf 106390194929471084095471648) (lf 3473755))) (node (node (node (lf 95118293082253) (lf 126453501706256) (lf 95118293082253) (lf 95118293082253)) (lf 3288670247) (lf 1053955576194228362) (lf 139104127639725)) (node (node (lf 117108525670547) (lf 13825761358) (lf 117108525670547) (lf 117108525670547)) (lf 132503030833297) (lf 6107619411) (lf 139104597409980)) (node (node (lf 32437673615379) (lf 119860592590926) (lf 32437673615379) (lf 32437673615379)) (lf 136901614297241) (lf 50033349713947) (lf 3211577)) (node (lf 53328528793629) (lf 1679561) (lf 893029) (lf 3424615)))) (node (node (node (node (lf 1105927) (lf 3359091) (lf 1105927) (lf 1105927)) (lf 88521357598865) (lf 127008023060679) (lf 127008761233574)) (node (node (lf 113810124955787) (lf 128653061865496) (lf 113810124955787) (lf 113810124955787)) (lf 10994520700901422022666) (lf 12322848423588720623686) (lf 6644457523)) (node (node (lf 47832447049751) (lf 12483674170) (lf 47832447049751) (lf 47832447049751)) (lf 3825639475) (lf 16443416787) (lf 3482023)) (node (node (lf 120409073901723) (lf 15369715802) (lf 120409073901723) (lf 120409073901723)) (lf 4094124077) (lf 68725718605853) (lf 3293509))) (node (node (node (lf 84122371432583) (lf 3539321) (lf 84122371432583) (lf 84122371432583)) (lf 1466531) (lf 14027399367) (lf 9150634525732254580904)) (node (node (lf 114908697043081) (lf 126454307012636) (lf 114908697043081) (lf 114908697043081)) (lf 3288702989) (lf 53331750395921) (lf 1117027413064843444)) (node (node (lf 118209782145159) (lf 117659958689846) (lf 118209782145159) (lf 118209782145159)) (lf 1499191) (lf 12617996332616565440534) (lf 3522845)) (node (node (lf 720662262378037388) (lf 1966181) (lf 720662262378037388) (lf 720662262378037388)) (lf 139100906021021) (lf 6376087631) (lf 3293523))) (node (node (node (lf 10403029131) (lf 86871082516496) (lf 10403029131) (lf 10403029131)) (lf 56628540137479) (lf 99740291233316286277107722) (lf 1062978719843958954)) (node (node (lf 10403094675) (lf 126454441230366) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 123709085524113) (lf 2072701)) (node (node (lf 828750302635278484) (lf 15369453626) (lf 828750302635278484) (lf 828750302635278484)) (lf 3825655849) (lf 66526963769429) (lf 3244331)) (node (lf 10551960965571011592206) (lf 1441184869865881632) (lf 1843360) (lf 3342685))) (node (node (node (lf 1171471) (lf 138548129792016) (lf 1171471) (lf 1171471)) (lf 7046832169) (lf 6241755211) (lf 139104127393965)) (node (node (lf 117110136348821) (lf 14631067738) (lf 117110136348821) (lf 117110136348821)) (lf 1080961228892078224) (lf 102157552558725185994768402) (lf 8658067577)) (node (node (lf 50031738740763) (lf 126457662455886) (lf 50031738740763) (lf 50031738740763)) (lf 1116994424628740264) (lf 12765570287405265141786) (lf 3473723)) (node (lf 2214846481) (lf 1876181) (lf 1941733) (lf 3178857)))) (node (node (node (node (lf 2617434119) (lf 3506547) (lf 2617434119) (lf 2617434119)) (lf 123705863938201) (lf 127007486173319) (lf 13282128667113555558440)) (node (node (lf 113811198828687) (lf 86871887822876) (lf 113811198828687) (lf 113811198828687)) (lf 129204227498123) (lf 12322848423038629232654) (lf 203416228479026)) (node (node (lf 87421443301523) (lf 14631157850) (lf 87421443301523) (lf 87421443301523)) (lf 3825639445) (lf 1761367) (lf 3178765)) (node (node (lf 8043618172539944263826) (lf 136354072559706) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 68723570860077) (lf 53332555702301) (lf 3342663))) (node (node (node (lf 110512261177481) (lf 3391869) (lf 110512261177481) (lf 110512261177481)) (lf 1384611) (lf 15638012041) (lf 1630362445917470794)) (node (node (lf 7674566190327676371080) (lf 138548935098396) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879686315) (lf 132505178595533) (lf 66528305946681)) (node (node (lf 7896026205551422750854) (lf 15369420854) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1396146674501828646) (lf 14430126230) (lf 3473695)) (node (node (lf 846764701413179532) (lf 16912449637) (lf 846764701413179532) (lf 846764701413179532)) (lf 1135011022429913260) (lf 6375989279) (lf 3424599))) (node (node (node (lf 13624270987) (lf 100065222246416) (lf 13624270987) (lf 13624270987)) (lf 127005875314855) (lf 129207314784459) (lf 68726792478765)) (node (node (lf 14161207443) (lf 138549069316126) (lf 14161207443) (lf 14161207443)) (lf 3288702993) (lf 8265082710607389065360) (lf 14020102025498824900700)) (node (node (lf 1269787) (lf 136351925076026) (lf 1269787) (lf 1269787)) (lf 3825639449) (lf 53332287234073) (lf 3277107)) (node (lf 10671579287) (lf 1441222253261226016) (lf 1859683) (lf 3440993))) (node (node (node (lf 43431850270727) (lf 10939990040) (lf 43431850270727) (lf 43431850270727)) (lf 12416524455) (lf 7315628109) (lf 9298240007367613317292)) (node (node (lf 17044108140563) (lf 1876131) (lf 17044108140563) (lf 17044108140563)) (lf 3959857203) (lf 120410953375891) (lf 1056889)) (node (node (lf 85232590831888008332066826) (lf 138552290541646) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 32439015923739) (lf 14698561690) (lf 3350935)) (node (lf 2214830105) (lf 56630151028807) (lf 57731273482279) (lf 3309929))))) (node (node (node (node (node (lf 1138823) (lf 3506539) (lf 1138823) (lf 1138823)) (lf 2214797329) (lf 56630687883271) (lf 128108608643239)) (node (node (lf 87420906365067) (lf 113259898847256) (lf 87420906365067) (lf 87420906365067)) (lf 15637815465) (lf 14027432077) (lf 132506990739664)) (node (node (lf 30238247673863) (lf 1966115) (lf 30238247673863) (lf 30238247673863)) (lf 3959840787) (lf 1744981) (lf 3227907)) (node (node (lf 102814874558611) (lf 126458199326806) (lf 102814874558611) (lf 102814874558611)) (lf 1414162721943142426) (lf 53332555817037) (lf 3506497))) (node (node (node (lf 11208351879) (lf 3342709) (lf 11208351879) (lf 11208351879)) (lf 1008894837821472912) (lf 1646665) (lf 136904835915977)) (node (node (lf 82209907429036952849072140) (lf 102265050841116) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8633913990596238000266) (lf 114363102478478) (lf 8389566549)) (node (node (lf 100615582834823) (lf 15704899690) (lf 100615582834823) (lf 100615582834823)) (lf 12685090997) (lf 48934106488855) (lf 3211543)) (node (node (lf 85837127663781805736280084) (lf 128657893703776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8389107757) (lf 105181121517887267174711324) (lf 3457359))) (node (node (node (lf 1812062219) (lf 3408255) (lf 1812062219) (lf 1812062219)) (lf 1876137) (lf 58829979623499) (lf 130307900334251)) (node (node (lf 5570207763) (lf 102265185058846) (lf 5570207763) (lf 5570207763)) (lf 12684992653) (lf 132506252353743) (lf 136905641238713)) (node (node (lf 84628054252200188107210760) (lf 138550679928886) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12416639127) (lf 66526426882133) (lf 3227941)) (node (node (lf 52229017165847) (lf 138553901154406) (lf 52229017165847) (lf 52229017165847)) (lf 1532063) (lf 53332287299617) (lf 3359067))) (node (node (node (lf 9887797121271134789642) (lf 123154966773776) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 8486322021408760414342) (lf 129207314768011) (lf 132507057873101)) (node (node (lf 10182981059645284720658) (lf 12482723875) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 97318524493969) (lf 5839167571) (lf 139104597409980)) (node (node (lf 32437539397651) (lf 1966147) (lf 32437539397651) (lf 32437539397651)) (lf 136901614297269) (lf 51133398278219) (lf 3424567)) (node (lf 18144022470681) (lf 630857) (lf 1876069) (lf 3228003)))) (node (node (node (node (lf 1335435) (lf 3342701) (lf 1335435) (lf 1335435)) (lf 88521357631641) (lf 118211393167559) (lf 127558852821158)) (node (node (lf 113809185431687) (lf 10201374744) (lf 113809185431687) (lf 113809185431687)) (lf 1400875) (lf 44535523139599) (lf 7852548179)) (node (node (lf 47832446984211) (lf 16912449571) (lf 47832446984211) (lf 47832446984211)) (lf 819754100241744018) (lf 6241853525) (lf 3350935)) (node (node (lf 120409073885339) (lf 138552827412566) (lf 120409073885339) (lf 120409073885339)) (lf 846779546229620890) (lf 51133398294557) (lf 3195205))) (node (node (node (lf 13356032135) (lf 3424633) (lf 13356032135) (lf 13356032135)) (lf 811043) (lf 5973352521) (lf 132506789159081)) (node (node (lf 114908697059469) (lf 123155772080156) (lf 114908697059469) (lf 114908697059469)) (lf 3020251149) (lf 53331750412365) (lf 136905641074869)) (node (node (lf 118209782145171) (lf 102266795671606) (lf 118209782145171) (lf 118209782145171)) (lf 16443220149) (lf 103366625961301253300994070) (lf 3244315)) (node (node (lf 103914386186389) (lf 15436914790) (lf 103914386186389) (lf 103914386186389)) (lf 139100906021045) (lf 6510338127) (lf 3260753))) (node (node (node (lf 5033385995) (lf 3539327) (lf 5033385995) (lf 5033385995)) (lf 1026919682631073954) (lf 58829979607051) (lf 129758144512170)) (node (node (lf 3422773267) (lf 123155906297886) (lf 3422773267) (lf 3422773267)) (lf 11879702699) (lf 123709085556881) (lf 136905574121656)) (node (node (lf 101715094462601) (lf 119859250413626) (lf 101715094462601) (lf 101715094462601)) (lf 828762948696850582) (lf 53332287348761) (lf 3162407)) (node (node (lf 10551960966121102983190) (lf 16644964472) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 102266796621982) (lf 106390194929471083827036192) (lf 3490139))) (node (node (node (lf 112710479126669) (lf 128652524994576) (lf 112710479126669) (lf 112710479126669)) (lf 3825541159) (lf 1053962173263995018) (lf 139104396091597)) (node (node (lf 99516339658901) (lf 14362001443) (lf 99516339658901) (lf 99516339658901)) (lf 132503030800529) (lf 50033618214931) (lf 139104597409980)) (node (node (lf 50029859659795) (lf 123159127523406) (lf 50029859659795) (lf 50029859659795)) (lf 136901614280857) (lf 12765570287955625001034) (lf 3359035)) (node (lf 18144022437905) (lf 1745097) (lf 958565) (lf 3457383)))) (node (node (node (node (lf 1543626759) (lf 3391859) (lf 1543626759) (lf 1543626759)) (lf 123705863954585) (lf 118210990497927) (lf 1908841)) (node (node (lf 113811198697611) (lf 16107372568) (lf 113811198697611) (lf 113811198697611)) (lf 10994736873683535806474) (lf 100948774286038799349235726) (lf 203417436569682)) (node (node (lf 47832446984199) (lf 1425475) (lf 47832446984199) (lf 47832446984199)) (lf 4094074931) (lf 14295916693) (lf 3514795)) (node (node (lf 120409073868947) (lf 126458467762266) (lf 120409073868947) (lf 120409073868947)) (lf 4094124061) (lf 68725987057749) (lf 3342661))) (node (node (node (lf 110510650499207) (lf 3187075) (lf 110510650499207) (lf 110510650499207)) (lf 1859747) (lf 15638012103) (lf 9150666052578913616040)) (node (node (lf 114909770817677) (lf 128653330300956) (lf 114909770817677) (lf 114909770817677)) (lf 7315267629) (lf 53331750363153) (lf 1135041811574325428)) (node (node (lf 6715326495144419672198) (lf 119858981978166) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339772796967) (lf 118211661586583) (lf 3359007)) (node (node (lf 846764701413228692) (lf 1966309) (lf 846764701413228692) (lf 846764701413228692)) (lf 139100905971869) (lf 6376087583) (lf 3342675))) (node (node (node (lf 13624254603) (lf 9663963152) (lf 13624254603) (lf 13624254603)) (lf 10846928731713944436742) (lf 120410416455883) (lf 129207784521898)) (node (node (lf 14161191059) (lf 128653464518686) (lf 14161191059) (lf 14161191059)) (lf 11745452175) (lf 132505178546321) (lf 68727329366109)) (node (node (lf 828746454143238280) (lf 126456320278586) (lf 828746454143238280) (lf 828746454143238280)) (lf 3825655833) (lf 53332287332377) (lf 3309867)) (node (lf 88521357615255) (lf 1441222253529727024) (lf 15101198496) (lf 3318163))) (node (node (node (lf 17043571204107) (lf 85772107743256) (lf 17043571204107) (lf 17043571204107)) (lf 7046897705) (lf 7315497035) (lf 9298240007368016167116)) (node (node (lf 954862087250813074) (lf 15033172003) (lf 954862087250813074) (lf 954862087250813074)) (lf 1466419) (lf 120410953392339) (lf 8658067553)) (node (node (lf 50031738707987) (lf 128656685744206) (lf 50031738707987) (lf 50031738707987)) (lf 1531963) (lf 120410684874907) (lf 3506491)) (node (lf 53328528793617) (lf 125358554317000) (lf 2007269) (lf 3211625)))) (node (node (node (node (lf 4764917767) (lf 3539315) (lf 4764917767) (lf 4764917767)) (lf 123705863938193) (lf 127008023044231) (lf 13282196222757233557544)) (node (node (lf 6420178585566483398790) (lf 10469269532) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 129204361715851) (lf 114912858300615) (lf 2007157)) (node (node (lf 118207768879251) (lf 15033811040) (lf 118207768879251) (lf 118207768879251)) (lf 7852204085) (lf 52232775721043) (lf 3244303)) (node (node (lf 8043618172539944263818) (lf 138553095848026) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 68723570860061) (lf 68725987057693) (lf 3162443))) (node (node (node (lf 110512261243017) (lf 3416479) (lf 110512261243017) (lf 110512261243017)) (lf 1417379) (lf 1044949476249747592) (lf 1630362445917470762)) (node (node (lf 7674638256168252850316) (lf 10603487262) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12684992683) (lf 114912858316945) (lf 13872528070710125199448)) (node (node (lf 1253401) (lf 126456051843126) (lf 1253401) (lf 1253401)) (lf 1396146674501828630) (lf 118211594469526) (lf 3490079)) (node (node (lf 1302559) (lf 16913309820) (lf 1302559) (lf 1302559)) (lf 1135011022429913244) (lf 1843297) (lf 3490135))) (node (node (node (lf 11476885643) (lf 102264245534736) (lf 11476885643) (lf 11476885643)) (lf 127005338427527) (lf 120410282221707) (lf 59930564993069)) (node (node (lf 12013756563) (lf 1425443) (lf 12013756563) (lf 12013756563)) (lf 3288670225) (lf 8855378520966094717072) (lf 14020102025498824900668)) (node (node (lf 17044376608787) (lf 138550948364346) (lf 17044376608787) (lf 17044376608787)) (lf 8120639541) (lf 66526963769369) (lf 3309875)) (node (lf 10671579279) (lf 581699) (lf 7181492323) (lf 3490145))) (node (node (node (lf 43432789811215) (lf 11678187544) (lf 43432789811215) (lf 43432789811215)) (lf 11342766217) (lf 14027432139) (lf 132507057856721)) (node (node (lf 30238247673875) (lf 15435874339) (lf 30238247673875) (lf 30238247673875)) (lf 3557187603) (lf 119861130461395) (lf 1056865)) (node (node (lf 85232590957988797898440714) (lf 119861129461846) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 11584825526706189451290) (lf 14698496154) (lf 3375425)) (node (lf 53328528777241) (lf 56630687899719) (lf 1612345848116297798) (lf 3342697))))) (node (node (node (node (node (lf 1204359) (lf 3178861) (lf 1204359) (lf 1204359)) (lf 53328528744465) (lf 98530627489893313900199942) (lf 128108608413863)) (node (node (lf 113809185431691) (lf 117657945423896) (lf 113809185431691) (lf 113809185431691)) (lf 12416524425) (lf 1062963875027697804) (lf 132506990739632)) (node (node (lf 47832447000599) (lf 1966243) (lf 47832447000599) (lf 47832447000599)) (lf 92484965266054652776169490) (lf 5973385299) (lf 3260675)) (node (node (lf 120407060603027) (lf 128657222615126) (lf 120407060603027) (lf 120407060603027)) (lf 12685107355) (lf 68725987057755) (lf 3522881))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (lf 319523) (lf 5436416071) (lf 136904835915945)) (node (node (lf 82209907429036952849072136) (lf 113260167282716) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1417261) (lf 114363102445710) (lf 112434676557187076642734132)) (node (node (lf 118207768879239) (lf 1966254) (lf 118207768879239) (lf 118207768879239)) (lf 12416622741) (lf 52232641470487) (lf 3277079)) (node (node (lf 85837127663781805736280076) (lf 16107962464) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 8389107741) (lf 105181121531399715324264476) (lf 3490127))) (node (node (node (lf 2885804043) (lf 3441023) (lf 2885804043) (lf 2885804043)) (lf 1482925) (lf 58829979639883) (lf 130307900137643)) (node (node (lf 1812127763) (lf 113260301500446) (lf 1812127763) (lf 1812127763)) (lf 15906349229) (lf 123709085573265) (lf 16712106216)) (node (node (lf 84122774184073) (lf 12482797626) (lf 84122774184073) (lf 84122774184073)) (lf 101717107859607) (lf 48934106603545) (lf 3260709)) (node (node (lf 17044242358287) (lf 16108044394) (lf 17044242358287) (lf 17044242358287)) (lf 1499311) (lf 106390194929471084095537232) (lf 3391835))) (node (node (node (lf 86321394720907) (lf 9664503824) (lf 86321394720907) (lf 86321394720907)) (lf 8486322024707295297670) (lf 1053962173398221003) (lf 132507057873069)) (node (node (lf 86321931657363) (lf 12483584058) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849705) (lf 6107603027) (lf 16980541628)) (node (node (lf 32437539397643) (lf 16912449603) (lf 32437539397643) (lf 32437539397643)) (lf 101717107875993) (lf 51133398278171) (lf 3506487)) (node (lf 18144022470673) (lf 696393) (lf 827491) (lf 3309923)))) (node (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (lf 88521357631633) (lf 127007486189767) (lf 1044962122311188646)) (node (node (lf 113810124972175) (lf 15369175064) (lf 113810124972175) (lf 113810124972175)) (lf 58827831877675) (lf 44535523106831) (lf 7852548147)) (node (node (lf 30238650327047) (lf 16912769148) (lf 30238650327047) (lf 30238650327047)) (lf 837768498751226002) (lf 5973385237) (lf 3416479)) (node (node (lf 120407194820755) (lf 123159932829786) (lf 120407194820755) (lf 120407194820755)) (lf 1548349) (lf 68725718605901) (lf 3227973))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1368227) (lf 7047094345) (lf 136904835670185)) (node (node (lf 97316511015049) (lf 10469810204) (lf 97316511015049) (lf 97316511015049)) (lf 7315234859) (lf 53331750412361) (lf 139104664330421)) (node (node (lf 118208171532423) (lf 12214362166) (lf 118208171532423) (lf 118208171532423)) (lf 16443154581) (lf 12617996333166656897046) (lf 3277083)) (node (node (lf 103914654638229) (lf 15704342629) (lf 103914654638229) (lf 103914654638229)) (lf 103916399599773) (lf 6510338079) (lf 3162451))) (node (node (node (lf 5033517067) (lf 83572547584016) (lf 5033517067) (lf 5033517067)) (lf 1368103) (lf 99739700883462732043010058) (lf 1062978719843958954)) (node (node (lf 5570256915) (lf 10604027934) (lf 5570256915) (lf 5570256915)) (lf 97318524510351) (lf 132505178579089) (lf 16712007864)) (node (node (lf 6789122479188201341064) (lf 123157785346106) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1515577) (lf 66526426882121) (lf 3309863)) (node (node (lf 10551960966121102983182) (lf 16913399932) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 4094107697) (lf 1843408) (lf 3178845))) (node (node (node (lf 112711552966797) (lf 16107307024) (lf 112711552966797) (lf 112711552966797)) (lf 7046766631) (lf 1679437) (lf 139104396091565)) (node (node (lf 117108525703317) (lf 14362632278) (lf 117108525703317) (lf 117108525703317)) (lf 797232803100295312) (lf 5839151123) (lf 1056863)) (node (node (lf 32437673615371) (lf 13825253454) (lf 32437673615371) (lf 32437673615371)) (lf 136901614182553) (lf 12765570287955625000986) (lf 3391803)) (node (lf 2214846489) (lf 1876169) (lf 1876195) (lf 3506535)))) (node (node (node (node (lf 2617368583) (lf 3424627) (lf 2617368583) (lf 2617368583)) (lf 123705863954577) (lf 127008023109831) (lf 66527500755017)) (node (node (lf 113810124955783) (lf 136349643374616) (lf 113810124955783) (lf 113810124955783)) (lf 129204361732267) (lf 12322848423588720623630) (lf 203417436569650)) (node (node (lf 84023517438318590189256710) (lf 13825851470) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7852171315) (lf 16443416725) (lf 3547567)) (node (node (lf 120409073868939) (lf 128657491050586) (lf 120409073868939) (lf 120409073868939)) (lf 8389107771) (lf 53332555767837) (lf 3162439))) (node (node (node (lf 92919001391241) (lf 3219847) (lf 92919001391241) (lf 92919001391241)) (lf 368681) (lf 15638077641) (lf 1925227)) (node (node (lf 114910844690577) (lf 16107405340) (lf 114910844690577) (lf 114910844690577)) (lf 7315365933) (lf 12396576851988690042896) (lf 2039929)) (node (node (lf 7896026205551489900690) (lf 123157516910646) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 31339772796951) (lf 14430126278) (lf 3408159)) (node (node (lf 846764701413228684) (lf 16643981413) (lf 846764701413228684) (lf 846764701413228684)) (lf 139100905906333) (lf 6376054863) (lf 3359063))) (node (node (node (lf 10403045515) (lf 10939924496) (lf 10403045515) (lf 10403045515)) (lf 10847144904496058220550) (lf 129206509478091) (lf 1941613)) (node (node (lf 10403111059) (lf 16107421726) (lf 10403111059) (lf 10403111059)) (lf 792729753094504590) (lf 132506252353681) (lf 68727329366077)) (node (node (lf 828750302635278472) (lf 128655343566906) (lf 828750302635278472) (lf 828750302635278472)) (lf 8120639543) (lf 66526426865689) (lf 3211569)) (node (lf 10805829787) (lf 1441222253529727008) (lf 15101198496) (lf 3375457))) (node (node (node (lf 43431850270731) (lf 86871619387416) (lf 43431850270731) (lf 43431850270731)) (lf 7046766601) (lf 6241787981) (lf 8855504637150434525356)) (node (node (lf 954862087519248530) (lf 15033720928) (lf 954862087519248530) (lf 954862087519248530)) (lf 32439284441139) (lf 118211795902611) (lf 1056893)) (node (node (lf 50031738707979) (lf 16107814990) (lf 50031738707979) (lf 50031738707979)) (lf 33539064487979) (lf 14698561738) (lf 3522875)) (node (lf 6509830175) (lf 1630279) (lf 1892455) (lf 3228009)))) (node (node (node (node (lf 4765048839) (lf 3178869) (lf 4765048839) (lf 4765048839)) (lf 123705863905425) (lf 963883583378350214) (lf 136905372803303)) (node (node (lf 7600770206283894702214) (lf 10940022812) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 129205167022219) (lf 114912858300559) (lf 8389599349)) (node (node (lf 87421443301511) (lf 1425509) (lf 87421443301511) (lf 87421443301511)) (lf 7852171285) (lf 48934106587207) (lf 3457297)) (node (node (lf 8043618172539877081226) (lf 15033213024) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 4094074909) (lf 68725718556701) (lf 3244363))) (node (node (node (lf 900812294115631238) (lf 3539325) (lf 900812294115631238) (lf 900812294115631238)) (lf 1482915) (lf 1663051) (lf 1630362445917274154)) (node (node (lf 7674638256168252850312) (lf 10940039198) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906218155) (lf 123709085573321) (lf 13872528070710125199416)) (node (node (lf 48929945346057) (lf 128655075131446) (lf 48929945346057) (lf 48929945346057)) (lf 1396146674501730326) (lf 14430027926) (lf 3522847)) (node (node (lf 18144022454295) (lf 128658296356966) (lf 18144022454295) (lf 18144022454295)) (lf 1135011022429847708) (lf 53332555800657) (lf 3539287))) (node (node (node (lf 13624369291) (lf 113259361976336) (lf 13624369291) (lf 13624369291)) (lf 127005875298439) (lf 129207314800843) (lf 13429720636300764741676)) (node (node (lf 14161240211) (lf 1425571) (lf 14161240211) (lf 14161240211)) (lf 1369121227708629008) (lf 8855446076609772716176) (lf 14020102025498824769596)) (node (node (lf 17044376608779) (lf 14362001475) (lf 17044376608779) (lf 17044376608779)) (lf 8120639529) (lf 66526426767385) (lf 3326259)) (node (lf 10671546511) (lf 614467) (lf 106993846205060452603936802) (lf 3514795))) (node (node (node (lf 43432789794827) (lf 100065759117336) (lf 43432789794827) (lf 43432789794827)) (lf 15637749927) (lf 15906480331) (lf 132507057856689)) (node (node (lf 17044108140551) (lf 15436374118) (lf 17044108140551) (lf 17044108140551)) (lf 32439284424723) (lf 117661972979858) (lf 3162371)) (node (node (lf 87421711769747) (lf 123159664394326) (lf 87421711769747) (lf 87421711769747)) (lf 1414163272303001642) (lf 120410617757850) (lf 3408193)) (node (lf 2214830097) (lf 56630687948871) (lf 1612345848116297766) (lf 3391851))))) (node (node (node (node (node (lf 1335431) (lf 3244397) (lf 1335431) (lf 1335431)) (lf 6509830169) (lf 98531217785703672605851654) (lf 127008828350631)) (node (node (lf 87420906365063) (lf 119856968712216) (lf 87420906365063) (lf 87420906365063)) (lf 15637881001) (lf 1695823) (lf 132506990543024)) (node (node (lf 30238650327059) (lf 16643981347) (lf 30238650327059) (lf 30238650327059)) (lf 102816485367955) (lf 6241820755) (lf 3293443)) (node (node (lf 102814874558603) (lf 16107880534) (lf 102814874558603) (lf 102814874558603)) (lf 103916399583387) (lf 53332555816989) (lf 3547567))) (node (node (node (lf 11208417415) (lf 3375481) (lf 11208417415) (lf 11208417415)) (lf 352291) (lf 5973286983) (lf 136905372803273)) (node (node (lf 82209907429036952849055752) (lf 117658213859356) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3288703019) (lf 113813011087502) (lf 139104933028053)) (node (node (lf 118209782161559) (lf 16644423800) (lf 118209782161559) (lf 118209782161559)) (lf 16443187381) (lf 47834326425623) (lf 3375385)) (node (node (lf 103914654638235) (lf 136354475212896) (lf 103914654638235) (lf 103914654638235)) (lf 95509714816837451367415836) (lf 6510338139) (lf 3539279))) (node (node (node (lf 5033287691) (lf 3473791) (lf 5033287691) (lf 5033287691)) (lf 1876141) (lf 50033081278475) (lf 129207851638955)) (node (node (lf 3422740499) (lf 117658348077086) (lf 3422740499) (lf 3422740499)) (lf 8707709976289488486540) (lf 132505178595473) (lf 136905574121656)) (node (node (lf 101715094462613) (lf 113262180548666) (lf 101715094462613) (lf 101715094462613)) (lf 12282388647) (lf 53332287348809) (lf 3309861)) (node (node (lf 52228882915351) (lf 136355146301546) (lf 52228882915351) (lf 52228882915351)) (lf 1499295) (lf 106390194929471084095537184) (lf 3440987))) (node (node (node (lf 95118293049483) (lf 15369109520) (lf 95118293049483) (lf 95118293049483)) (lf 1384489) (lf 981897982156300426) (lf 139104127639757)) (node (node (lf 117108257235091) (lf 13825064995) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849681) (lf 5704933395) (lf 16980476092)) (node (node (lf 50031738724379) (lf 117661569302606) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297257) (lf 51133398212635) (lf 3522871)) (node (lf 2214846493) (lf 11953940565911115726914) (lf 860261) (lf 3342691)))) (node (node (node (node (lf 89070240874630) (lf 3482023) (lf 89070240874630) (lf 89070240874630)) (lf 123705863954589) (lf 113812943986823) (lf 127558852591782)) (node (node (lf 113811198713999) (lf 126454038577176) (lf 113811198713999) (lf 113811198713999)) (lf 58827831861259) (lf 43435743043599) (lf 7852417075)) (node (node (lf 47830836371463) (lf 12215238710) (lf 47830836371463) (lf 47830836371463)) (lf 1482805) (lf 7852499029) (lf 3449251)) (node (node (lf 120407194820747) (lf 14630559834) (lf 120407194820747) (lf 120407194820747)) (lf 4094124085) (lf 51133398229021) (lf 3260741))) (node (node (node (lf 40133852274697) (lf 3506553) (lf 40133852274697) (lf 40133852274697)) (lf 1400995) (lf 7047159881) (lf 8855486620552901755048)) (node (node (lf 114908697059465) (lf 15369207836) (lf 114908697059465) (lf 114908697059465)) (lf 4094042157) (lf 53331750412305) (lf 1135043461982748852)) (node (node (lf 118209782210711) (lf 113261912113206) (lf 118209782210711) (lf 118209782210711)) (lf 9002857885867424759956) (lf 12617996333166656798742) (lf 3293467)) (node (node (lf 6936696433977169445004) (lf 15705350250) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100906021037) (lf 6376087639) (lf 3277139))) (node (node (node (lf 9597722763) (lf 85771570872336) (lf 9597722763) (lf 9597722763)) (lf 56628540153895) (lf 99740291179273090748661770) (lf 129758144315562)) (node (node (lf 5570453523) (lf 15369224222) (lf 5570453523) (lf 5570453523)) (lf 11879702695) (lf 132506252353737) (lf 136905574121656)) (node (node (lf 720660063086346376) (lf 12483076154) (lf 720660063086346376) (lf 720660063086346376)) (lf 3825655861) (lf 66526426882073) (lf 3162411)) (node (node (lf 10551960966121102950414) (lf 138555109113976) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 4094107681) (lf 15101198496) (lf 3244381))) (node (node (node (lf 918828891648401546) (lf 136349106503696) (lf 918828891648401546) (lf 918828891648401546)) (lf 3825606697) (lf 5436448843) (lf 132507057627309)) (node (node (lf 117110136316053) (lf 14630469667) (lf 117110136316053) (lf 117110136316053)) (lf 1080961229026328744) (lf 6107586579) (lf 25636634718)) (node (node (lf 50029859659787) (lf 15369617486) (lf 50029859659787) (lf 50029859659787)) (lf 833265998702641304) (lf 12765570287955624935450) (lf 3440955)) (node (lf 53328528793625) (lf 1745101) (lf 1908965) (lf 3539303)))) (node (node (node (node (lf 4764852231) (lf 3473779) (lf 4764852231) (lf 4764852231)) (lf 88521223381137) (lf 118211393151111) (lf 66527500754985)) (node (node (lf 113811198697607) (lf 138548666662936) (lf 113811198697607) (lf 113811198697607)) (lf 102815948431499) (lf 12322848423588720590862) (lf 203417436438578)) (node (node (lf 84023517546404981246148614) (lf 14362722390) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 4094107701) (lf 134154714497172) (lf 3383707)) (node (node (lf 6862900449933387776138) (lf 16107913306) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 33539064504349) (lf 68725987057741) (lf 3211591))) (node (node (node (lf 110511187435657) (lf 3375485) (lf 110511187435657) (lf 110511187435657)) (lf 10773348927599370633250) (lf 14027399305) (lf 59930565173323)) (node (node (lf 6493974569610265067656) (lf 136349911810076) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315234829) (lf 123709085573325) (lf 66528306077785)) (node (node (lf 7896026205551489900678) (lf 12214640694) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11437233557518980268054) (lf 118211594469526) (lf 3440927)) (node (node (lf 846763051944411276) (lf 16644874360) (lf 846763051944411276) (lf 846763051944411276)) (lf 851282596235411612) (lf 6376054815) (lf 3408215))) (node (node (node (lf 11476787339) (lf 11678122000) (lf 11476787339) (lf 11476787339)) (lf 127005338443943) (lf 113813212455051) (lf 68726792478797)) (node (node (lf 12013723795) (lf 136350046027806) (lf 12013723795) (lf 12013723795)) (lf 1450033) (lf 8855446076609906966728) (lf 68727329235005)) (node (node (lf 828750302635262088) (lf 16107651130) (lf 828750302635262088) (lf 828750302635262088)) (lf 66524279136281) (lf 66526963769417) (lf 3162419)) (node (lf 10805829783) (lf 1441222253529661472) (lf 15101198496) (lf 3408225))) (node (node (node (lf 17043571204103) (lf 10200834072) (lf 17043571204103) (lf 17043571204103)) (lf 11879653543) (lf 7315529805) (lf 9298226494919463764140)) (node (node (lf 1237015) (lf 1876003) (lf 1237015) (lf 1237015)) (lf 3691421747) (lf 120410819158163) (lf 8658034785)) (node (node (lf 85231410240267290920763402) (lf 136353267253326) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 33539064487963) (lf 120410617757850) (lf 3277117)) (node (lf 18143888220177) (lf 47834058006599) (lf 57731273482311) (lf 3260777)))) (node (node (node (node (lf 13355786375) (lf 3277173) (lf 13355786375) (lf 13355786375)) (lf 725166411895472272) (lf 1035941177416278150) (lf 132506789404873)) (node (node (lf 1187857) (lf 11678220316) (lf 1187857) (lf 1187857)) (lf 6862972516324592599178) (lf 113813078204559) (lf 8121131093)) (node (node (lf 100615985504407) (lf 1876142) (lf 100615985504407) (lf 100615985504407)) (lf 12416622771) (lf 48934106587159) (lf 3277077)) (node (node (lf 1286173) (lf 15369764960) (lf 1286173) (lf 1286173)) (lf 8389107765) (lf 68725718491165) (lf 3408207))) (node (node (node (lf 1138699) (lf 3359103) (lf 1138699) (lf 1138699)) (lf 1417385) (lf 50033081294923) (lf 1630361895557480490)) (node (node (lf 7674638256168252833928) (lf 11678236702) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685025453) (lf 132505178595529) (lf 13872528070710125068344)) (node (node (lf 48932092846101) (lf 16107618358) (lf 48932092846101) (lf 48932092846101)) (lf 1396146124410372118) (lf 118211594469526) (lf 3178789)) (node (node (lf 18144022454287) (lf 16108011622) (lf 18144022454287) (lf 18144022454287)) (lf 1532087) (lf 53332555800609) (lf 3178841))) (node (node (node (lf 13624500363) (lf 117657408552976) (lf 13624500363) (lf 13624500363)) (lf 6715398561535624495238) (lf 120410416439435) (lf 13429788191944442740780)) (node (node (lf 14161436819) (lf 12214255651) (lf 14161436819) (lf 14161436819)) (lf 97318524526737) (lf 1728595) (lf 14020102025498287898684)) (node (node (lf 32437673631771) (lf 14630469699) (lf 32437673631771) (lf 32437673631771)) (lf 8120639513) (lf 103972048106303450790821912) (lf 3359031)) (node (lf 720663361889681550) (lf 680003) (lf 126459139874978) (lf 3539297))) (node (node (node (lf 43432789794823) (lf 102264782405656) (lf 43432789794823) (lf 43432789794823)) (lf 12416589993) (lf 13758980237) (lf 132507057660081)) (node (node (lf 30238650343447) (lf 15704342563) (lf 30238650343447) (lf 30238650343447)) (lf 3959873587) (lf 119860996235410) (lf 3187075)) (node (node (lf 87421711769739) (lf 14362124374) (lf 87421711769739) (lf 87421711769739)) (lf 1414163272303001626) (lf 120410617757850) (lf 3440961)) (node (lf 53328528777233) (lf 47834057990151) (lf 1612345298024710182) (lf 3441003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27461ed83e10bf5 0x274e112822b0bf9 0x275625384310945 0x1dec399c8410e65) (w 0x1dea4ecc1cb13af 0x156c44949db9082 0x72a4eec9cb134a 0x169c0fa89df82e2)) (q (w 0x27864cc88d712b2 0x128a4f1c0570135 0x1e124f2c08f0976 0x1c4c3c147858e2a) (w 0x20aa4f3c73b07b2 0x27ae3bf89e9905a 0x1f624f6c1711299 0x20ae41589ef905a))) (q (q (w 0x16b42e549f18b96 0x1ccc3ea49f383ea 0x1bba4fbc1cf13eb 0x209a4fcc717107e) (w 0x21043ea49fb9082 0x27fe420883e93fb 0x280e3778a018faa 0x21043b54a058b96)) (q (w 0x1c4638887ea8ed7 0x27fc41347eb8bfe 0x27ee4fd875e93ff 0x18ca503c45d0ae9) (w 0x842524a0984fa 0x12ec26083f29417 0x130638a873c8977 0x212a506c8490ddd)))) (q (q (q (w 0x1cf639e86ef0e2a 0x22d2507c3f5094d 0xe4c4544a118726 0x49429e4a1387aa) (w 0x285e0b881cc942b 0x16b44644a1983ea 0x16cc4654a1b8b4e 0x218a50dca1b131a)) (q (w 0x1d5a50ec1f503e2 0xd5419c47579066 0x10cc3028630943f 0x288e218853c9443) (w 0x10c420f84b907e5 0x7bc07f81ce944b 0xc2618f8308944f 0xdf418fc76b0ef5))) (q (q (w 0x1bcc0fa839507aa 0x28ae33086829453 0xf9c3e788250f19 0x198432445a18b42) (w 0x28be476800e945b 0x1f6a518c717106d 0x28ce3c187db8fba 0x232a51ac80f0f45)) (q (w 0x1bec4444a378df6 0x1e963ee87a49473 0x1722387c70f0ec5 0x20ec3be476393ea) (w 0x16bc4644a3b9072 0x6140c4800e947b 0x290642087c2947f 0x1c4c3b94a438faa))))) (q (q (q (q (w 0x1db641d876c948b 0x29143e54a478e6a 0x292637d894c948b 0x2632525c6f51351) (w 0x28fc4a54a4d8df6 0x23c40074a3f91ca 0x62c0c1818711e3 0x24340074a3f947e)) (q (w 0x294647a800e949f 0x1d12472c8e5001d 0x38c11b871f101a 0xf9c385879281c7) (w 0x1054250471f8e92 0x211642286ee94a7 0xf5a52ac4530af5 0x16d44bd4a579466))) (q (q (w 0x16d44be4a598b62 0x26448d4a5b8b56 0x26448b4a5d92d6 0x297652e85a912ce) (w 0x6660cd80090331 0x259a0cdc4b707e5 0x231a52fc8c50b6e 0x297e52f85b90b6a)) (q (w 0x298649885af1265 0x23e61f988f9001d 0xcf2531c8410ebd 0x27ac35f4a6593f6) (w 0x29a6531877a94cf 0x17cc3704a6b867a 0x20b43dc4a6d8be2 0x14bc538c73714df)))) (q (q (q (w 0x1ed642087b494e7 0x1c3c39b4a75904e 0x2386470800e94ef 0x29e649883551311) (w 0x250253dc2ff067d 0x29f649a89310a92 0x20e253fc7b50fa9 0x1c4c39d4a819076)) (q (w 0x24d41aa89a68e27 0x1da441a87409507 0x23b41254769846e 0x1e241f348ed9302) (w 0x26ec486824a950b 0x8dc3858748921b 0x1c3440986968e17 0x2a1e22f857a8e93))) (q (q (w 0x232a544c0d90af1 0x2522545c5b70b52 0x14e2546c94d0b52 0x1db43b04a8f89f2) (w 0xdfa548c33f06fe 0x16a42e44a9385fe 0x2a5e41d87c4952b 0x1be446b47b78f6e)) (q (w 0xfcc26485cc9533 0x1b2436686a70c4e 0x2a7620584a49537 0x273254fc6f91311) (w 0x1ce2550c9790986 0x2a9624b8aa3946a 0x2a9e4c3861d1305 0x269a554c66b0d0d)))))) (q (q (q (q (q (w 0x26a555c6fb0df2 0x2ab625284a100b2 0x22fa557c82d0f41 0x231a558c9150b72) (w 0x16cc4bd4a3d947a 0x15d251eca3d0b6e 0xe4c45c4ab388be 0x276c41f4ab5872a)) (q (w 0xe944edc6ef07ae 0x227c1d28928956f 0x279e4f381ce9573 0xd864da876906c1) (w 0x3a3b4c8dd001d 0x16b446348e991d2 0x2342545ca8b12fa 0x234a55dc9a10b5a))) (q (q (w 0x176c4d14abd8bb6 0x2b0655e85ad157f 0x2b0e46785ad133d 0x23d647a85ad1179) (w 0x2b1645581611319 0x982563c4f50a71 0x9f43444261845a 0x10d43184ac984ee)) (q (w 0x2122565c6870d0a 0x1cee39d88498fba 0x1b1a566c73d039d 0x1782567c5ef0be6) (w 0x249a568c05d0c9e 0x2632569c9170a92 0x2b5645589a90b22 0x2b5e15d82c50c9d)))) (q (q (q (w 0x2b662f884810cf1 0x2b6e1f583ef09b9 0x1dbc56ec82d1029 0x2b8623d846a95bf) (w 0xdc2420c8411021 0x1b721b8c23f048a 0x9fc1764ae38d3a 0x2b9e51d83d495cb)) (q (w 0x28ec36e4ae98dba 0x2bb627983f295d7 0x2bbe409883b0ec1 0x10ea518ca311021) (w 0x209c3604af1850e 0x4b4094800e95e7 0x19de2f8867695eb 0xdfa414ca811051))) (q (q (w 0x1bf257bc3d5063e 0x439f8af99066 0x1a7446b4afb846e 0x2bfe41d881295fb) (w 0x1d8435f85210675 0x204c38b870d104e 0x1afa290c6ed1022 0x149428d833b13f6)) (q (w 0x146e37685210d2e 0x2362290c355138d 0x1bf4000452595fa 0x10c421046fd8dfe) (w 0x1c3601484a48dff 0x2942408c69d0d2d 0x1bfc2514813831a 0xbfc19d46ff894e))))) (q (q (q (q (w 0x1dec38b875f13f7 0x2252580c3d515fb 0x243a581c35306aa 0x16ac4974b0586aa) (w 0x12fc1f94b07926a 0x2c2e17f83829613 0x221238ac7150ee9 0x17b42ef477586a6)) (q (w 0x1dac41b45df8466 0x1743294b0d86fe 0x2c3436e4b0f80b6 0x2c4622e84a6961b) (w 0x1a14343843509b1 0x2c5634e851a9627 0x192a58bc35507b1 0x16b44624b198cc2))) (q (q (w 0x16e44654b1b8b56 0x117458dcb1b12d6 0x1a6c3704b1d9436 0x1bb41c98af6963f) (w 0x1a6c1c686e495ef 0x2c8e33086e09643 0x2222592c2ff15ed 0x2302593c8750b5a)) (q (w 0x1a62594c9350b5a 0x1adc3494b2b85fe 0x23d647a800e965b 0xf54597ca690675) (w 0x1a4c32a8b1e9663 0x246c2d688be9667 0x2cde34d86e4966b 0x200259cc1930af1)))) (q (q (q (w 0xcac3704801901e 0x19543704b3b8dce 0x1ff641d87fc967b 0x129259fc51109f9) (w 0x19fc33a4b41897e 0x205441687fe9687 0xdf240ac6930c72 0x187c3414b458e2a)) (q (w 0x2d2632a8682968f 0x1eb25a5c2d70d11 0x2d363c487ad9066 0x25e23cdc8330f35) (w 0x130c2e64b4f8d3a 0x25404c876896a3 0x2d5622e857e96a7 0x14f25abc6a70dc9))) (q (q (w 0x20b43f44b598816 0x2d6e20a84a6905b 0x1af25aec0550945 0xac29f4a6594ca) (w 0x102c2504b5f804e 0x2d8e06a853896c3 0x18c25b2c24505e1 0x18c634186870506)) (q (w 0x14fa5b3c2bf076d 0x10c41f94b69882e 0x2dae2e6853d08f6 0x1b1436683270d65) (w 0x2dbe24d853496db 0x1742599cb330c71 0x1a6c3624b7183ae 0x1b325bac61316e7))))))) (q (q (q (q (q (q (w 0x18ba5bbc34d0c26 0x2de636286c9050e 0x3a0cdc4bd0335 0x20dc36f487990f2) (w 0x2be43c447178e2e 0x2bea3c4c3e70002 0x3a17ac2f505fa 0x37427f42398472)) (q (w 0x2be626783f285fb 0x2dee36285f316d9 0x29644b485af12cd 0x1c7e38f823694b3) (w 0x245a5bec38d0dcd 0x252a5bfc9150b6a 0x221a5c0c9490b5e 0x21ea5c1c8850b5e))) (q (q (w 0x265a5c2c90f06a6 0xfca5c3c9870b5e 0x246a01cc2430072 0x171a5c4c9150b56) (w 0x11642bd4a5794ae 0x1b1414386c89717 0xcec53483d8850f 0x16dc08081ca971b)) (q (w 0x181e30385de971f 0x7325c8c83b0e69 0xe540f8837f148e 0x1bbc4ff86be9727) (w 0x171a5cac69d13ff 0x2a5c4214b979406 0x2e6e377856b1733 0x2e762d386f30b0a)))) (q (q (q (w 0x2e7e21f84470f11 0x2e8621a84310c1d 0x11a25d1c2c50dc1 0x2e962bc857500ba) (w 0x2e9e19d8a77039d 0x2ea637a83a507a9 0x299e37c8a6707a9 0x17342e8821b09b5)) (q (w 0x1a625d5c3ef07d6 0x1f0a5d6c63f06f2 0x145a3e1c56b0e2e 0x18743444baf8a66) (w 0x14bc53f85ca9763 0x1f165c887c49767 0x2e460b8856f13be 0x138627584e10f11))) (q (q (w 0xb5c5dac6130d11 0x2ede1af83d90d82 0x15ba57cc4c915f1 0x1afa5dcc44502c2) (w 0x172a5ddc5c7079e 0x1ec25781cd13ea 0x2ef60af81ca93eb 0x2efe1f984f308cd)) (q (w 0x15ba5e0c4150a7d 0x1745ae4bc38b0a 0x1a745dd86dc96bb 0x1cec0e64bbb8a92) (w 0xa1401e473b8dde 0x2f1e3338648978b 0x7841ea4bc988aa 0x2f3653b833a9797))))) (q (q (q (q (w 0x27bc2e34bcf8396 0x29cc0e547b98f72 0x29ce25685ca93df 0x1eea5e8c1ef10f5) (w 0x14bc424c6ef1092 0x2f5642186ee97a7 0x24a45ebc3b1113d 0x5425ecc5850b0e)) (q (w 0x2f7643d8bdb81ee 0x210a5efc585172d 0x20e637788391076 0x1e4c1f3483b8db2) (w 0x210e0a8887a8f27 0x1d7a5f0c12710f5 0x7bc19d85c713fa 0x28ec36f475f81fe))) (q (q (w 0x2f8e25485c89477 0x24425f2c67b0d89 0x27f42e24be7872a 0x1f743dd49fd907e) (w 0x20fc1ca87168f77 0x22fc1e186ef1222 0x20fe0888bd28e2f 0xe0c5e9c7151095)) (q (w 0x1e145d44be98dde 0x1d9e3c3876697d7 0x2fb6377833b1096 0x2fbe29a80290a71) (w 0x12825f8c4a90941 0x129a5f9c4a3004a 0x2da420b8bf58042 0x22fc1e18be697ef)))) (q (q (q (w 0x2fe61cd837e97cf 0x2fee5f7841f0a69 0x2ff642b808d117d 0x2ffe2508bf30841) (w 0x22fa600c36910f5 0x4440e54c0383e6 0x301e24085cc980b 0x189430582790d99)) (q (w 0x3006600890e9813 0x10723c6c78d07cd 0x302e304860b0056 0x1842606c4190c21) (w 0x1b12504c6091412 0x2e141ea4c0f8c3a 0x2f465e888be9823 0x23740078af50236))) (q (q (w 0x2bd6104885691bb 0x15d2609c3c31221 0x5c42b74c1588b2 0x1e463c883e6982f) (w 0x1aea60cc5b30ddd 0x9b430d482b9056 0x2ff260dc5fb0bfe 0x21ea5fec1f50412)) (q (w 0x30762ad85390236 0x24424fec9fd0ddd 0x307e0b8816117ae 0x1f2a5a6cb4d07cd) (w 0xf0c45f47cb8fba 0x2f4c3774c219222 0x308e30985fa97a7 0x3082612c1110675)))))) (q (q (q (q (q (w 0x119a613c16102ce 0x30a6325864900be 0x2f825e9cbd306fd 0x1fa25f0cb0506be) (w 0x1b8449447e9955e 0x1722615c585155f 0x28062c28c191402 0x2e663778b990ad9)) (q (w 0x306616b86130d09 0x14d2616c3fd0921 0x18743414c2f882a 0x30ce03d81cc9863) (w 0x14f43d183f5092d 0x2b3442380f7101e 0x30d603d87a38dde 0x2a9603d8aa50399))) (q (q (w 0x125c61bc07b10ad 0xc3261cc4a909aa 0x8b412f430d8462 0x996116826484bf) (w 0x1aca358c5f30d61 0x8cc2f046b38be6 0xc2e118830a8bc3 0xa8214fc22f053d)) (q (w 0x8bc15142a1845e 0x98e11682628547 0x1aba510c5ef1441 0x17c433a46af8be6) (w 0x18be2f7862e8ceb 0x19e2319c5ef0c65 0x17c433946798be2 0xc2611883088ce7)))) (q (q (q (w 0xa4a048c09116a5 0x179c30c4293844e 0x27ce37d89f28c33 0x1142204c3db0811) (w 0xf74227445187ba 0x11361ee844c889f 0x1a9230dc5e70c35 0x8a418246a58bd6)) (q (w 0x94e1128252860b 0x197232fc5e90cbd 0xf7c278465d8bd2 0xa46113829089e3) (w 0x101a12ac22504a9 0xf6c202440787b6 0x177611585dc880b 0x2a2a513c5ad144d))) (q (q (w 0x46c5634a5d94ba 0x2d0e2f88b4296a7 0x2f0a4efc5b313bd 0x16b450c4bc38b4e) (w 0xd8648383609433 0x2eca568c23315a1 0xf745cf4bb38b52 0x295e37d8a56973f)) (q (w 0x2f7a4fac5b913e9 0xf7c2704bdf8b4e 0x2a962dc8aa489c3 0x2ada54dcacf1535) (w 0x16b45004ab78dea 0x1d7e2d6875e9403 0x2383c7070001 0x1c0400047098e12))))) (q (q (q (q (w 0x1c0e38180008e03 0x8da000c7050001 0x1d0411b47058e7e 0x1d063a182368e7f) (w 0x8da3a1c745046d 0x1e2c1f342378e8e 0xf9e3c783e68e8b 0x1bba3a3c84b0ddd)) (q (w 0x203c38e46ef908e 0x1ca63ee87288e3b 0x1f82398c7870e61 0x20cc3ca47879066) (w 0x1c8641987208f17 0x1d3a3a5c8330e95 0x20d4380474f9066 0x1cfe41a873e8e03))) (q (q (w 0x1f8a3a2c8350e89 0x20943fa478f904a 0x1c0e41287028f2b 0x1e323a0c8250e81) (w 0x20343d5478d904a 0x1f7640687f68f57 0x1d0a000c80d0001 0x20341f34743901a)) (q (w 0x1cbe3e9872e87cf 0x1c1a3d8c7d30f61 0x1f4c3c847078fa6 0x1d763bc875c8f23) (w 0x3a384c7790e11 0x8f4007422d845a 0x8ce119800e847b 0x3a117c22f001d)))) (q (q (q (w 0x8ec00742318462 0x1de645e800e8477 0x3a3e9c8fd001d 0x227400747e1920a) (w 0x1fd6484800e8fc7 0x3a3fbc901001d 0x1c125400f90aa 0x2e005824a800f)) (q (w 0x1772006c00d0495 0x1782125c5e507c2 0x9f451045dd8bda 0x203652d8a5c8bc3) (w 0x15d2407c4811685 0x16dc602482589e6 0x20d62d98b909067 0x27d2423c05b15a1))) (q (q (w 0x1bcc5ef484b83e6 0x20fe2db883e90ab 0x1e4244ec6f31401 0x150e294854d0a86) (w 0x126245ec3f50941 0x28d42b88531038a 0x21143778a9714de 0x111461648fd97aa)) (q (w 0x24163b6837e9203 0xf52484c16717f1 0x185c38f49f58726 0x27e43bd4a018c2a) (w 0x296e1e388be9443 0x297635f8a750a59 0xcea482c9050e69 0x2a8c0e64a758ece)))))))) (q (q (q (q (q (q (q (w 0x73445f4ad18932 0x2e4602c846a9687 0x19da5efc4a50942 0x2fe634186890582) (w 0x1b94602c2c50ce9 0x43c0848708985b 0xe8c3854c3b839e 0x135461b8494987b)) (q (w 0x28ec1eb4c378952 0x30fe10d85d29477 0x1b02620ca2107b1 0xb5c30983d913d6) (w 0x1eca621c6870d06 0x1c3b44c458e12 0x2e3a623c00b001a 0xb5c51d4c4982c2))) (q (q (w 0x187434186890caa 0x312e26f85789477 0x11ec2ba4c4d82b2 0x283438981ca989f) (w 0x314e2778b9e98a3 0x31562d8856d0ade 0x1b7262bc3f50921 0x195436c4c599072)) (q (w 0x31763c283d498b7 0x1fb252ec10514b9 0x28841ea47ed8f96 0x1b7c32a86869443) (w 0x2f5455b8a8105ae 0x317e51a8498956f 0x16400184210949 0x15b2630cbff08d6)))) (q (q (q (w 0x2a5c36e89090d1e 0x27e45ea88370eda 0x1b72631c1670736 0xefc4884c658d1e) (w 0x1f941fa854298cf 0x1a4c2ec824b1412 0x2f545068aff0f76 0xf1c48745438bea)) (q (w 0x6ca635c8bf18d3 0x584372889f0a2a 0x14a2636c159183e 0x43c2478b9f0a9a) (w 0x1c4c62881cd0212 0x2a5c2b88a0d0f76 0x1444372454d97aa 0x2f3e17f8bce98df))) (q (q (w 0x19e2638c1cb117d 0x31ce3248653057a 0xd345f0835f1085 0x31d607b853c9087) (w 0x31aa63bc1050a59 0x31e62968101020a 0x2e7a52ec35714b9 0x1a6c3494c7b87ee)) (q (w 0x31fe3c887f898fb 0x319a640c7090ff5 0x2974533890f072a 0x2882641c35f0d3a) (w 0x24a4642c6e5071a 0x30a2644cc83190f 0x5842a64c8b8cc2 0x84c10c88bf113e))))) (q (q (q (q (w 0x24742a7887b0a9b 0x1532646c1e111b6 0x15360f088db123a 0x209c1ea8b210d7d) (w 0x31e43de87b50f0a 0x21ec1af8c831252 0x7842748c8d0a9a 0x1cea2a6cb51122a)) (q (w 0x22fc44f807b02c2 0x1cee0f082130432 0x31e632e87911011 0x10fc63f4c83856a) (w 0x28d435e84930c32 0xb6c39b873913d2 0x22fc03d89e7039e 0xfd407b85f516e2))) (q (q (w 0x247429a853917f6 0x247c1f985031226 0x215c2548b51122a 0x87a249c5cd09aa) (w 0x145c3728b71035a 0x78429c84930d36 0x215c39d887b06be 0x153448b85cd09aa)) (q (w 0xfcc5a889150a06 0x1ec0e741ad923e 0x1c9c5b88733117e 0x245429c80f70286) (w 0x173426a885716a2 0x2d4439d89148287 0x124e2e684d510ae 0x1c9e39f87f30c31)))) (q (q (q (w 0x2ae45d4859115d5 0x30d445f820f113e 0xd7c0f086d10d3a 0x6b42888c848e77) (w 0x12a40f0873b1252 0x215c249887b06be 0x153448b85cd09aa 0x245448f83f30a06)) (q (w 0x3fc48741ad96a2 0x13040e7873b877e 0xe54418807b1222 0x1a7453386bf17ce) (w 0x50c2888c8706be 0xd7c0d6802f0aba 0x135442b849310f6 0x24542a689170b9a))) (q (q (w 0x247c1f9850316a2 0xd7c644402f83c2 0x249401785d08287 0x1643b4402f924e) (w 0x124e22e857a835b 0x1da22a6c1910af5 0x20c629c8bef01aa 0x13cc2ba857900ba)) (q (w 0x243c091814e93cf 0x24443b482ff0062 0x1da2091c18b0312 0x2bae2b98b5d17e6) (w 0x73439c8a35186d 0x24540ea88bf00f6 0x215c2e881e116a2 0x10f40ac85cd09aa)))))) (q (q (q (q (q (w 0x30ca61ac5750af2 0x84c45f873d8e7a 0x153c0a14c7f83c2 0x56463f814390f6) (w 0x30da63fc4df03c2 0x243a61bca0d0f4a 0x22fa642c911077e 0x24541098c87986e)) (q (w 0x31fc2bd843d0286 0xfcc61a84df0a22 0x7845a88915123e 0x173426a88570ba2) (w 0x50c4f389168287 0x249c48f83f3124a 0x3142017c02f1232 0x24920a1c10103c6))) (q (q (w 0x16c448a8c3596a2 0x279c5bf4c7f9232 0xfcc0178c7f186a 0x6343b4402f923e) (w 0xe545334c7f831e 0x5ac0e84c8986be 0xffc1fb8523173e 0x30dc26087a51872)) (q (w 0x236c48e8747141a 0x30e626a885700f6 0x14a400d810918f5 0x30dc61c8acd14de) (w 0x1ec46d891d108a 0x244261cc4d510ae 0x16446318c510e76 0x227c45f887b02c2)))) (q (q (q (w 0x136c5d58215043a 0xfcc2e685d103c2 0x13a461c473b923e 0x17440f08503122e) (w 0x173448c873b122a 0x1ec3d1891f07e6 0x24542e881e1117e 0x1cec26a88570952)) (q (w 0x242239dc5cd1232 0xf5417f877b0ed6 0x227c488890f170a 0x84c1e183c717ce) (w 0x1e8e0f081bb041e 0x1cee48c85d10e76 0x1b943348323188d 0x1a9c14386c90dc2))) (q (q (w 0x1cec4944c39923e 0x247c1f9802f1872 0x24943d18c868e77 0x173448a84450ba2) (w 0x1b945f28c048f47 0x1e8c49486a70dc2 0x247c1f9802f0b9a 0x1cee48c873b1246)) (q (w 0x1e8e3848799080d 0x1b8239dcc350e75 0x30b63538c05985a 0x2e12631c1590af1) (w 0x1dec1ea815f18ce 0x22fc43d83a50286 0x85410e889f13f2 0x17440f084db1756))))) (q (q (q (q (w 0x50e48f83f30b9a 0x10f4633c1590af5 0x135442b8c371866 0x304261bc7470982) (w 0x22fc5f38213078e 0x7844fc877b186e 0x30e40a1c9290286 0x279c48b85cd0ba2)) (q (w 0x247c1f9873b005e 0x1b940a14c11922a 0x1dec1a683d5071a 0x2e9428889f90d92) (w 0x17440f089151822 0xbc4f389170b9a 0xbe48f83f30e76 0x1b820a1c8331801))) (q (q (w 0x30d4017473b8d4e 0x137c21e8574805f 0x1e9429884911803 0x30464228a0d14de) (w 0xa7a61bc45d18e5 0x18746054387870e 0x31ee26f853898e7 0xd34643c69b0d91)) (q (w 0x323e1a28538991b 0x2dfc2d889e71231 0x30d448f83f3122a 0x16442b6402f805e) (w 0x1a745574b7f82c2 0xcac3734aaf8d36 0x324619586b0986b 0x1a0a3e3cadd0f8d)))) (q (q (q (w 0x32443734c938c26 0xab432f4c918dc2 0x325e31f8c958c72 0x295a623c91f188d) (w 0x2f643734a578402 0x124062870897b3 0x3266222863d0ae2 0xfdc1ff85830f26)) (q (w 0x1ff4294852d0ad6 0x21145ea8a6f152e 0xfcc4918503088a 0x247c32a866b0cc2) (w 0x326e46d8913123a 0xd341af8bdd0a59 0x145442289ff14de 0x326c6158c91155e))) (q (q (w 0x246c48a892709d2 0x2e6e2228b9a97bb 0x14a42b584890b89 0x28345378a970fb6) (w 0x2f7464dc84517aa 0x246c48b84e9124a 0x5c2044bdd922a 0x145442189fe8813)) (q (w 0x32766158c91155e 0x287c309824d0c15 0x2c1448882ff0d82 0x22fc1e383c3121e) (w 0x328603f8788993f 0x124424c84ad008a 0x1aec309860907ea 0x31b42b884ef0d16))))))) (q (q (q (q (q (q (w 0xfcc2ed8921193e 0x195433586390c7a 0x236c489891d123e 0x328e31a85dd088a) (w 0x248a64ecc9d124d 0x1e9464e86611946 0x1d9c4f48a970ffa 0x1d1c4228bd5141a)) (q (w 0x24942c08583124e 0x32765ee89151236 0x1aec651c2730c31 0x1a2c653c9ff194b) (w 0x32a642289e90bb6 0x1e343f98807192e 0x11145cd84e50e8a 0x14f2655cbd50ffa))) (q (q (w 0x327c360860117c2 0x1a0c31881f50c26 0x12ac65589230cc2 0x1f6c2e284a9095a) (w 0x28345cb876713d2 0x247448f8747108a 0x249c49289291226 0x244417f890e97c3)) (q (w 0x32745f04cad878e 0x24a448a891b17ba 0x2f862ed863897bb 0x19543308923088a) (w 0x326e2748c9a993b 0xf525eecbdd1231 0x1b9c28a838d1086 0x30ae4938c2b1922)))) (q (q (q (w 0x125424885db0811 0x198449184450c72 0x1e946158655124a 0x2f5450687850ffa) (w 0x16f43a287970e8e 0x244c48e85830b7e 0x15442a4855715a6 0x48429c4caf924e)) (q (w 0x56403881de9963 0x137c1fa856d092e 0x22fc0908cb10a7a 0x31b445f4cb383ea) (w 0x2e6c2b784df1962 0x19841f98923088a 0x1b8a636c91f0cd6 0xf641c68843065a))) (q (q (w 0xbac1748c4707ae 0x12bc343885705ae 0x32ca421c5c90952 0x249463688430b86) (w 0x1e142ad887b122a 0x1e945ea8a970e8e 0x1b9a636ca0d0fb6 0x176434c4cb3983e)) (q (w 0x24546578c6c996b 0x31b64938ad31232 0x172465881bf117d 0x1f6c26f856f092a) (w 0x28345cd8a970f4a 0x2f72657c44517aa 0x2f76494891b18da 0x1b8a636c70b1015))))) (q (q (q (q (w 0x80434d889f0766 0xba43098c470d76 0x215c343868305d6 0x27a42e284a9095e) (w 0x28344228b970fb6 0xba46234cb79252 0x15c265dc2eb1973 0x1e5c2044cbd975a)) (q (w 0x16f43a284950922 0x81c43d4cbf8aae 0x12b42558caa9983 0x81c1ea4cab8b8a) (w 0x331654086d89987 0x1954663c69d1075 0x332e26f85349993 0x36427f4ccd87ea))) (q (q (w 0x1044667c53d0a6a 0xfac61485df19a3 0x24a45ee866107d2 0x2f9a669cad30b76) (w 0x1a7466ac6dd03ea 0x249c5ea8a8119a6 0x210e330884299a7 0x1b6436e82b50cb9)) (q (w 0x210c494869d19af 0x1724255878d100e 0x121c489891d19a6 0x2a043a38785124a) (w 0x15442ab8ad317aa 0x3152421c923124e 0x58462881cd0026 0x85c108889f117e)))) (q (q (q (w 0x7842e484af10ae 0x197262ac8db123a 0x187c3044cd3900e 0x1fc3844cd98822) (w 0x22fc1fa816f0932 0x236c4898cb10a6a 0x1f2c222856f0f4a 0x2e6c27784df141a)) (q (w 0x210c65784ab0f26 0x15442ad887b18aa 0x244c48e8ad30aae 0x1f6c3e587130ac2) (w 0x32da421c927141a 0x2d2262ac9290cc2 0x1a7435d86d90c26 0x2a0442289e918aa))) (q (q (w 0x1f6c2e284a917aa 0x196411b4b49941a 0x1b6436e831704e6 0x1a745ca87910d76) (w 0x248c5cd8cab09ca 0x171425684ab1692 0x1f6c4f48a811086 0x2474506884517aa)) (q (w 0x249449388db1226 0x2d261f58cd09087 0xf6262ac5d90d29 0xefc58286bd1832) (w 0x2ae260cc3951222 0x49c12f4ab98416 0x32fa657c0271957 0x198464e8923088a)))))) (q (q (q (q (q (w 0x16042c18913123a 0x32de2a485851252 0x215c45f807b1431 0x2f6410b820b1222) (w 0x227c2c289291856 0x21ec2df8ad30b0e 0x1ff465b89270ab6 0x2f5438987a50f0a)) (q (w 0x210c4938a0d0e8e 0x2edc43d4a19924a 0x12a42578857042e 0x30ae5ee81e10b96) (w 0x32742ee892119b2 0x15842dd84870cc2 0x249c50687db1252 0x32de1f58c90993b))) (q (q (w 0x16ec0f08bdd97ba 0x85c5ee4cd19252 0x33442e584af10ae 0x2f7649485bb090e) (w 0x81c2e584a9176d 0x158464e8bdd10f6 0x2f764938a0d0fb6 0x19543308c991245)) (q (w 0x30aa64cc8db1226 0xfdc3c98c99196e 0x13a4296852907fe 0x27a43fe8bdd122e) (w 0x1eec3e587db0f0a 0x28343a3884517aa 0x16ec2438913123a 0x16042c189270ac2)))) (q (q (q (w 0x16144948587113e 0x210e50c89251086 0x1a1250cc4110c11 0x14f25eec687086a) (w 0x10242484c2b8242 0x106c50a4409892a 0x14bc00984989933 0x7d452d4c9d87fe)) (q (w 0x198431e892294b7 0x49c29e4cb78caa 0x336e208860e99a3 0x198466ec66b1749) (w 0x8da670c48719bf 0x185418b87910746 0x2e5435d86db04e6 0x338449485970d3a))) (q (q (w 0x236c489891d0caa 0x2f5454089e91232 0x29bc294850709be 0x124218bc3fd108a) (w 0x1362670c47508e2 0xfbc34186851976 0x1aec3098c9107d6 0x1b9c370869b0656)) (q (w 0x1e43844cbb924e 0x125c2488857008e 0x244c34184a909a6 0x12a4318407991b6) (w 0x1c22671c5f5123e 0x125c24880470026 0x339403c8ce299cb 0x2b4c29785290192))))) (q (q (q (q (w 0x244c46d891707fa 0x1aec30986150f26 0x338465d89290d3a 0x1e942948507062e) (w 0x21145068a6f13d2 0x121c489891d07fa 0x245c42185bb124e 0xd7411b407995a6)) (q (w 0xf5c1ec830f0742 0x247416b82eb188e 0x1a3431d431791b6 0xd7416e82a706fa) (w 0xe341d5891107ae 0x1b04623869b0dca 0x1a2430986210d76 0x1d543e785a3062e))) (q (q (w 0x24743a2878d0f22 0xc5e36888571226 0x14a430f83f50c11 0xe86281850707e6) (w 0x19ac49185dd062e 0x248448f866d0cc2 0x29bc3a387150f0a 0x2f543fe884513d2)) (q (w 0x2e5218bc4a90caa 0x1d143f9869d194a 0x170418b89290b26 0x247425684ab095e) (w 0x245c42189271226 0x21144f4807915a6 0x42c0848c6a862f 0x14bc2768ce48d1b)))) (q (q (q (w 0x1f443c683f70a52 0x17741d085a30f9e 0x236c489891d123e 0x1e944228a6f1242) (w 0x80433586610da2 0xe8650687db0b96 0x1f462768c811951 0x70445f818103bd)) (q (w 0x1f4429680f70383 0x32dc31c8071008a 0xf8c2388495193a 0x248c100889f0742) (w 0x246446d89130cc2 0x2f543fe884514de 0x172c0f086550f4a 0x1b6a1d0ca0d0fb6))) (q (q (w 0x24a434e8b95079e 0x249c18b85cb0742 0x1e456989171086 0x28343ed8bd51502) (w 0x27a465343178caa 0x1c40e043a1908a 0x15ea0e0c0f703c2 0x1fcc1d047d18302)) (q (w 0x70424b43a18e8a 0x12b41fb85cb0a5e 0x165c34e889f0742 0x247465d89290b36) (w 0x16ec49384871226 0x2b4c48b88431232 0x21144f48a6f00f2 0xc5c50687db0f4a))))))))) (q (q (q (q (q (q (q (q (w 0x164c65d892880f3 0x21144f4831700f2 0x1e656985bb090e 0x15e218bc2bf0d09) (w 0x328c35f4c6b8302 0x1d143f98c818d76 0xae41e1829e9947 0x118c34985d90c96)) (q (w 0x6042bc857b09be 0x12a42e581f5117e 0x3242652c6830d0a 0xecc6234ca78cc2) (w 0x32de0c287689953 0x338e3c687cf0b45 0x182203cc0791249 0x13c2672c6930bb2))) (q (q (w 0x339e34a8693019e 0x15d42bc84631061 0x198c22c864899d3 0x106c5af860e99d7) (w 0x15e423181850ed2 0x279c6484b5f8aea 0x198c5764ced8cc2 0x2bb648f8ca516be)) (q (w 0x15ec27c81890ed1 0x182420d8b5f8aea 0x124421e8aed0bba 0x108c25686130852) (w 0x247434e83a10d76 0x21144f48add1226 0x17d450687db0f4a 0x210c48c8079124e)))) (q (q (q (w 0x166c44f85930b2e 0x1b6c15983d68743 0x17041ad82370746 0x1142576c8db123a) (w 0x114624b8491008e 0x2bb467385f70bb6 0x1e44542879d0f5a 0x1aec30b86150f1a)) (q (w 0x244c48e8b950d3a 0x27a456e87470f0a 0x1e945ea8a81108a 0x24842c98597141a) (w 0x1e428c89270742 0xb21d0c9251086 0x4b404384130066 0x73412688bf18fe))) (q (q (w 0x122424588570bfe 0x56410085cb095e 0x10f4220857b19c6 0x176c34986390d3e) (w 0xfcc2118cd91242 0x17745d284df09e6 0x1954330866b1246 0x244c48e891f1976)) (q (w 0x1e42dd8927090e 0x2b7441687470982 0x2f543fe884513d2 0xe844948a0d0fb6) (w 0xb649288431232 0x2374096812517a1 0x10f464c8b5e8067 0x244c48e8921197e))))) (q (q (q (q (w 0x156c43d85510a32 0x17de27c87688743 0x23762318ce9142a 0x14f446e812516bd) (w 0x176c491845107ea 0x1e343ce85bd0742 0x155c2a88913123a 0x165c48c855b10f6)) (q (w 0x1e94673859b113e 0x1eb44228a0d15ba 0x24742cb869d150a 0x15442ab85191226) (w 0x19ac66c83f28743 0x247c6768c910bba 0x3dc0908c7088a3 0x279c228892495db))) (q (q (w 0xb41d089291242 0x210c48c8079124e 0x118c1c3857897a3 0x192432585110576) (w 0x19845918c910dce 0x17d42ef8929124a 0x17ec1fa853c870f 0x1a4c0ac86b715da)) (q (w 0x2e9421e84df0af6 0x324432a866b0c72 0x248c2ed892713ce 0x11e4238863898e3) (w 0x13046388918994b 0x211456e882d0e8e 0xe1c4928bd50ffa 0x121c1d0892917a2)))) (q (q (q (w 0x16fc421891900f2 0x249c016855b10f6 0x1e63ca8806805b 0x1b9414783b11221) (w 0x328c3c9869b0e12 0xe1e46d8913123a 0x1a7c1f9861f19c9 0x18f434683870a06)) (q (w 0xff41ff84891242 0x137c294852d07ea 0x248c1008ba5113e 0x32ec32a86610cd6) (w 0x12b42558bbb1252 0x1ff454087db0b8a 0x2e5c5378add13d2 0x247c4228bd5141a))) (q (q (w 0x24642dd8927090e 0xb449289171086 0x1d603a8708870f 0x1b721d0c201113d) (w 0x2f5454089ff079e 0x1142244cb970d3a 0x337465d445193ce 0x176c34984df0d1b)) (q (w 0x1aec3098a2b1246 0x27a456e85bb124e 0x1e562288921108a 0x227c2bd81ab0245) (w 0x18e41008699087a 0x1b9432a84df09f2 0x7842dd8cbb0d1a 0x176c491820710f6)))))) (q (q (q (q (q (w 0x1e5434d8b231246 0x27a456e84511242 0x24a45ea87fd108a 0x12a425788570912) (w 0x28345cb87db0b8a 0xb44938487124a 0x48e4218919070e 0x2c321c3cc5d0fbd)) (q (w 0x227c488839b05fe 0x15fc0ac8189032a 0x1da40938463121e 0x21ec60e853917de) (w 0x339a244c69d0ab6 0x1eb41258cd71462 0x1e4454287e51012 0x134c0f988568d1b))) (q (q (w 0x48421d85c9117e 0x97c40c803b0fb6 0x14f43078693024e 0x104430f85d9142a) (w 0x11b425583f319b2 0x122426f84f30d1a 0x244c48e891f0c6a 0x24642a885490aae)) (q (w 0x17d434e855b10f6 0x1e1434e8c188077 0x170c42289e90e8e 0x1eb467386370812) (w 0x195c3a28a850f2e 0x1e9436c86dd0caa 0x2f545068add1502 0x17d401d8923108a)))) (q (q (q (w 0x15242ab8913123a 0x237201dc69d0aa2 0x13e45df87690826 0x156c43d891f0912) (w 0x121c324846308b2 0x102634e86d90caa 0x195c244cb4d19cd 0x1b6420489230bb6)) (q (w 0x21145ea8add1502 0x1a7401d89210bbe 0x155c48c8913123a 0x2b4c01685510a92) (w 0xb649381231086 0x1a5467380cf1889 0xfc35b82510d26 0x1da448785fb0bfe))) (q (q (w 0x14d45f7812707ea 0x236c4898c1d0a72 0x156c43d85510a92 0x110432d86388077) (w 0x1c2437e87930e0a 0x1da4180824f007e 0x14f40938125121e 0x17ec2fe83f50802)) (q (w 0x1a4c34c86b70d42 0x247401d84df09f2 0x15442ab88db1226 0x176c2ad887b1232) (w 0x2b743fe84511242 0x248c4228bd5105a 0x249c0918ad319da 0xb449488431232))))) (q (q (q (q (w 0x7d445f402d924a 0x77a204c1210247 0x215c08e8181010e 0x804104887b113e) (w 0x114645f81e1040e 0x170e30884330c15 0x17ea1c2c3850dcd 0xe4c52b46379926)) (q (w 0x1a3603e87888cb7 0x72a3cac41b0a79 0x1dec1ec47638ec6 0x49408d87688f2f) (w 0x15ec06e84fc9033 0xfbc22c8c151087 0x295e57c85cc91bb 0xf1c45f81e707ad))) (q (q (w 0x2eee1ca89da961b 0x14a25e8c10f173d 0x1ae436e4c1587fa 0x15ac0b58bd08d73) (w 0x1a4a5e8c56d0a62 0x13240174c198bb2 0x2494622c5cd099e 0xb6016891b18bb)) (q (w 0x31c61f58431199d 0x324e1f4861f17f1 0x1a5a65dc0f718f5 0x33762bc8cbf89be) (w 0x3242676c43d0af5 0x19ac6484cef980e 0x374234857a99e3 0x33ce5d284fd0012)))) (q (q (q (w 0x2c864ff8b2107a9 0x227a67accbb0ad9 0x1a0c2cd86410fa2 0x1f4630e8a3b1816) (w 0x1a2c0778bdb0a61 0x1b6c1f985fb188e 0x199433186130c52 0xd3434386890caa)) (q (w 0x1e141eb83d505ae 0x1d1c537882d1502 0x24841fe884517aa 0x121c48f83950fa2) (w 0x3be45f802d0a32 0x11641f98511181d 0x2a52345c5790af6 0x227c3b9859b0fb6))) (q (q (w 0x1a2c0ac818106fe 0x247c1e3890f05fe 0x77c0c0889e9477 0x125c2e480710b36) (w 0x304451a87db01ee 0x2a561fe86ef141a 0x2a544908be71475 0xb445f80ef0952)) (q (w 0x22fc5f387d081df 0x227c26f8c6a8fa3 0x2e5c537859b0a52 0xe1a51dc3fd108a) (w 0x2f9c1e385cb170a 0x28ec49087d10952 0x121c077887b0a96 0x3be0168519117e))))))) (q (q (q (q (q (q (w 0xe1e1f5891f16d9 0x24a4077802d0c4e 0x2ada077c8bf1826 0x2ae4105889f0b36) (w 0x248451d854b10f6 0x24a445f84870fa2 0x1a123e8c02d0a32 0x116432084d9016a)) (q (w 0x187460581d50af6 0x82c2cd889e952b 0x152c3ed887b0b92 0x2a544908a3b141a) (w 0xb424387d10952 0x146449488bf1236 0x189c1c3802c8fa3 0x246c01680ef0fa2))) (q (q (w 0x70424c40ef924a 0x15ec26f843d0a62 0x80463f889f0af2 0x29bc51a88bf08a2) (w 0x7061fe88450dde 0x31fc34583eb16d9 0x704490861d08a2 0x249445f802d123e)) (q (w 0xf52077c91b01de 0x7063648be7069a 0xbfc325828b06f9 0x1c5c488890f0caa) (w 0x22fc5f383c3078e 0x177c1c3cbd50eda 0x1d043a882928d17 0x9bc1a782a70e2f)))) (q (q (q (w 0xdfc1ea83d70092 0x1d1c3b6878506fa 0x244448782ff17aa 0x24745f383c3078e) (w 0x24a431a88bf11b6 0x1f4609687948ea3 0x2db251dc12d0a79 0x11642318bbf0866)) (q (w 0x33a42bd89e70a7a 0x114443d8c7f0242 0x1d4445f891f040e 0x17223a8c02d090e) (w 0x1d4448b4a039406 0x1b32077c91b01de 0xafc623875184fe 0x187437386850d52))) (q (q (w 0x2dca54ac6611646 0x137c1f986970c46 0x227a55bc5791716 0x5640c0837f0726) (w 0x2b743b68c39156e 0x243c17f884517aa 0x247c1e183c71222 0xf5a55bc02d117e)) (q (w 0x11641f98bdd05ae 0x1b9c32486a7071a 0x2ae648f86611646 0x243c17f839306fd) (w 0x2dce1e183c71222 0x1d1c3c28ab91249 0xb448c8ab70bbe 0xb454a8924956f))))) (q (q (q (q (w 0x8045eb829e97b7 0x192432584630576 0x24945ebc6610dce 0x246455b8bdb0bbe) (w 0x3be48c891b01de 0x2b2423d86770d09 0x97c2bd823f04ee 0x182c1e3802b18fe)) (q (w 0x249455bc61d0c12 0x1a62609c02d1823 0x243c17f837f189a 0x2f9c1e183c71222) (w 0x1b4c31c4c6b917e 0x15ec26f843d0d26 0x166c44f81810af2 0x2b743b68c6a99d3))) (q (q (w 0x24842ed884517aa 0x248c45f89191826 0x304e07785dd1252 0x32b2635c02b04bd) (w 0x10f45994cad8786 0x2cce2bc857b09be 0x31ae3058c6b0c11 0x31ac67bc61d1249)) (q (w 0x1c7a67cc3c71812 0x33e40164cfb885e 0x6045b9889e99f3 0x1db43fe8b3302b2) (w 0x176c4228bd515ba 0x248c2ee8cf91242 0xdb43634cf99232 0x33e46094cfd8c52)))) (q (q (q (w 0x702077c0ef117e 0x1b7434d87470f0a 0x7065ea8a8117ce 0x14f25f3cc0918d5) (w 0xd343644c138822 0x1da267cc69b07aa 0x33fe5f785390252 0x1874607851116d9)) (q (w 0x1b341a08c6a9a03 0x1362681c60b1812 0x1a14341827f1972 0x1aac2ba86411973) (w 0x1b3468083eb07de 0x18746818c0f16da 0x24940168487123e 0x13b408485309a0b))) (q (q (w 0x164c3518cd69a0f 0x1c1c37e8809150a 0x12ac03e807f1a0e 0xff42488499095a) (w 0x10f42318831122e 0x244c48e85750af2 0xd2a66bc63511b6 0x18a4190800504c2)) (q (w 0x1b3428886b3167e 0x21ec48783690d92 0x14c42a580f70222 0x248448b83fd0a52) (w 0x198c324426189be 0x342e31383f29a13 0x335c13089e716da 0x33ac4908929123e)))))) (q (q (q (q (q (w 0x12ac34642618bbe 0x124424c84e3095a 0xff464e8d070a52 0x341413089248d1b) (w 0x1bbc5378a81146a 0x246c016884517aa 0xa7a130c91901de 0x14743494c9d80b6)) (q (w 0x3416311860899af 0x20ca50cc6231431 0x3282686c4df18c6 0x1a3424c854100fa) (w 0x12ac25683fd1a0e 0x32761c48c9c8d1b 0x32861f5862716d9 0x33e61ca8cf90db9))) (q (q (w 0x1b9a421c8430ae9 0x2ae2687c66915ae 0x31f43624ab997ae 0x343c64e865297af) (w 0x2ae44924c7d8af6 0xb448c87470f0a 0x98448d8bdb0bbe 0x31ac2798c8e84c3)) (q (w 0x2db460586cd0c16 0x2ae630e8ca11812 0xf522fbc5f70a69 0x6142bc4c8f872a) (w 0x1da4688c4f9193b 0x24925afcb5f08b6 0xb4243891f1572 0x2d7e5af889e9573)))) (q (q (q (w 0x2ae2689c39507ad 0x14445d24ab98bba 0x2db436283ef1a2b 0x1f437e4d17923e) (w 0x34665668c510196 0xcc0f4800316bd 0x11b43518a851a32 0xfcc07b86930d32)) (q (w 0x14d44f3853d09be 0xff420083f9122e 0x345c30985fb07ea 0x244c48e891f1942) (w 0x24a4016848711b6 0x211456e882d0bb6 0x248c48d8ab91242 0x9840778919124a))) (q (q (w 0x2d7e30e8d029573 0x1eec3d2868d0921 0x2e3c0a1468d87fa 0x1a3421e857d02b2) (w 0x1b1434d869309be 0xff42fd86130d9a 0x1c4c46d8913123a 0x1a4c5ba85fa8287)) (q (w 0x14e429e84df07ea 0x2ccc0ac8c5101ee 0x28340168143122e 0x1ff44228add105a) (w 0x24840fa85db17aa 0x2ae4492802d16be 0x3bc13089230bba 0x20c2077c91b1232))))) (q (q (q (q (w 0x50e2ba857908b6 0x98635483630d8d 0x1b9a346c459178d 0x2dd63348ab9875e) (w 0x2e3e35483ab0dc9 0x345e1f5843516d9 0xa42077cc5d01dd 0x3176382874f8e9e)) (q (w 0x1a4a68cc5df0ca1 0x1a6268dc84515ba 0x18d42fa824b195a 0x10fc3c887e50d16) (w 0x24744228b9d15ba 0x15042a384e91226 0x22fc07785851936 0xffc0b58b9e8d17))) (q (q (w 0x1eec3e58bd10ada 0x24745068b9d0d16 0x15042a384e911b6 0x3bc49485851936) (w 0x137c658468b9236 0x1764103869910f6 0x22fc1c38cad0382 0x16141c3c84515ba)) (q (w 0x24a448d802d01de 0x32e25e8c68b122e 0x1a6c35583ef18b6 0x18746078b6d0d9a) (w 0x2d244928929123e 0x245c4fc8837090e 0x246c49485850d16 0x316e01680ef0ac2)))) (q (q (q (w 0x227400884ad173d 0x1a8c27a81f50ed2 0x198c14e86d907e6 0x192432989110caa) (w 0x15b421e817102d6 0x32845fd84df173a 0x121c46d891d123e 0x20dc01689290b0a)) (q (w 0x3bc50687cb13f2 0x2f4462d89250bbe 0x1a2e48d868b122e 0x311a5e8ccf50395) (w 0xed43734c5b9812 0xa1c6544c9b8cd2 0x2f6c3454ca98dca 0x33d61b386cc97b7))) (q (q (w 0x198431487510d09 0x347601a81548ea3 0xae468fc6a9188d 0x192c23d86871646) (w 0x19843a886491852 0x348e1f48c289a43 0x2f6c2ef8d211249 0x158401684870d16)) (q (w 0xba345cc4501de 0x24925edc3eb07de 0x177c324468b8d16 0x348623d85cc988b) (w 0x2de431782410d65 0x194621e86509a4b 0x1e22693caf91455 0x10041fc80490cae)))))))) (q (q (q (q (q (q (q (w 0x176c2fd863f0c72 0x2f0c492861d1242 0x13bc3e5882d0ffa 0x28344228bd509ca) (w 0x236c489891d1736 0x16144918445005a 0x2492694c61301de 0x1aac36c86551972)) (q (w 0x1b341f583ef0d36 0x27e441b8b6d0d8a 0x16140168487123e 0x246c4948d2901de) (w 0xed46234cb98d16 0x33dc0164d298766 0xa3c27787089a57 0x2f643c98911197a))) (q (q (w 0x244c48e85830b02 0x18e432a863f11b6 0x34b46658b9a9a5b 0xff420083f9122e) (w 0x24842ed85fb07ea 0x20b456e87fd1a56 0x28344228bd50f96 0x3bc3458923088a)) (q (w 0x332e3098cb91236 0x316e492866d18b5 0x1a0c30484a918ad 0x1aa462bcc5b124a) (w 0x330c43d4c5b8d8a 0xdd417f890f06d2 0x1b3434d834d0d2a 0x19545ec89110d8a)))) (q (q (q (w 0x24842ed86390c7e 0x1e9456e87fd18b6 0x28344228bd50ef6 0x248c22285dd13f2) (w 0x32e448d80ef0d16 0x315a62dcccb005a 0x11142ee8a0d0f4a 0x1aa4077868b1246)) (q (w 0x32e40168ccb0d8a 0x307c613817698af 0xa443a9838b0e5e 0x1a5417983791222) (w 0xab402486c50d36 0x18e431f81590516 0x2b743fe84ef0ade 0x21145ea8b9b0f96))) (q (q (w 0x315c49085db141a 0xb465c8ccb18b6 0x3bc3458923088a 0x247c67b8b6c82ef) (w 0x309e0bb8bdb005a 0xfd41fe8ccf122d 0x18e432a863718af 0x249441687fd15f2)) (q (w 0x24842ed884517aa 0x11142b0891f184e 0x2f6c077868b1246 0x34ac681463782ee) (w 0x309e016868b0bba 0xab460d80790cbd 0x18e431f842d08ee 0x20b43fe84910bf6))))) (q (q (q (q (w 0x28344228bd50f4a 0x309c49085db18ae 0x5dc5ed86370da2 0x24743458923088a) (w 0x3bc2b0802d0d6a 0x1e62728c52805b 0x161c44f8d290dc9 0x161c64d889e81df)) (q (w 0x18de69486ea82ef 0x171a345caff17a9 0x13a460a4c27840e 0x314e10385ca982b) (w 0xe8260ac8491829 0x3fc0e543a19a52 0x316e23e857498af 0xda443d854b18a5))) (q (q (w 0x311c1b58cc098a7 0x330633686e29973 0x22f21d0ccb90742 0x15c14f48bd887a) (w 0x30dc1f788429987 0x2ffc250861d0c02 0x76c5a14ccb88ba 0x14a426f857f02b2)) (q (w 0x1f7c3ea84c10f6a 0xfd45fe80710b8e 0xb448a84a10946 0x34be20a86089a57) (w 0x14a42b584a91179 0x1f543dd87cb0b8a 0xb448a89f9141a 0x2445a14d3189d2)))) (q (q (q (w 0x114c4214d3380e2 0x56463f8b429a6b 0x1c429484df0afe 0x12842518bf307ea) (w 0x2440948ac69687 0x1c41f98a17117e 0x247c25084a30816 0x137c67f88be958f)) (q (w 0x11845e1856b02e2 0x13045208ac7087a 0x24542e387df0faa 0xaf414f4ac7805a) (w 0x33fe5fe84a29787 0x11845ce803318f5 0x17ea69bccff087a 0x34e61fa89210bb6))) (q (q (w 0x14d269dc4a114a6 0x34e626f8c2f1a72 0x34f669d843d173a 0x21ec14e8b530ed1) (w 0x177c1f98a270ca6 0x2fcc529840b00e2 0xa7648f84a10946 0x93c12883a315f5)) (q (w 0x1d7c19e83d505ee 0x3dc40c887b170a 0x137c61785391242 0xa7421e84610ad6) (w 0x22fc5e8816f02d6 0x29041df83c3121e 0x24443c284c10ece 0x171c56387df0faa)))))) (q (q (q (q (q (w 0x245446d8913123a 0x198c492475f805a 0x294c14e85df0c92 0x2e143488bec853b) (w 0xfd407b88190bf6 0x30bc29a85391242 0x10f42308b9d09be 0x24441df890f053a)) (q (w 0x34dc0e08bd102e2 0xb448a8d3d1246 0x28343e587130c26 0x1b220e0c845105a) (w 0x1cfc3aa429d8d56 0x282c29e42dd85ba 0x7044944691882e 0x1d5634189248383))) (q (q (w 0x27e441b86d90caa 0x24a40e086c50d36 0x282e3538b788383 0x1924333866107e6) (w 0x1284529840b0bbe 0x2e1661c83f2958f 0x15ac26f85350816 0x247c563843d08aa)) (q (w 0x10f469c856a958f 0xabc67d4d379a76 0x7d41ea83d9172e 0xd0c45f890f05ee) (w 0x13942368539195a 0x1a541f9826d09be 0xfd420585ff0d26 0xd344908ccf0bb6)))) (q (q (q (w 0x1b34697869b0d4e 0x177469b86130d8a 0x247448f8ac71246 0xb448a88db1226) (w 0x27e43bd81c10ac2 0x2b744168a0d0f96 0xfac50541c1908a 0x282e04284a689cb)) (q (w 0x2b6c5ce8819087a 0x187426f8ccf0a7a 0x158448d8c2f082a 0x33ee28883f2958f) (w 0x1f542e481f5070d 0x246c0e084a913f2 0x1efc2af43879252 0x333c20285030f16))) (q (q (w 0x17ec00e83f5084e 0x24842ed87bf8bfa 0x1ad448a8613158e 0x2b1e43d85190ac2) (w 0x3356362869b19a9 0x20b41c38ac71245 0x24a466a85c5108a 0x12a43ea85c9040e)) (q (w 0xb44fc88370382 0x30e466743879236 0x126c5e34ac7882a 0x2f1e6388ccf07e6) (w 0x139436482870741 0x2b1c2ef8bc70d4e 0x32bc30843a1923e 0x105469786250a7a))))) (q (q (q (q (w 0x1efe28c87be978f 0x1a540fa8cad117d 0x1efc30986c50d36 0x17745e389210bb6) (w 0x21ec35a83a11246 0x17241c38915040e 0x1f544168add0b8a 0x70425489f9108a)) (q (w 0x70648d802d0ac2 0xe1e04580850ed1 0x1934010809113c5 0x13d42b5843d094e) (w 0xe8629a853d09be 0x19361d0849b0c91 0x24542e487d51482 0x33123dfc4a9005a))) (q (q (w 0x17243df87d70caa 0x1e6c22747bf8952 0x1a442b444f950a 0x32e407681af0412) (w 0x6843648287113e 0x1b7c1f9869b071a 0x247c4948d170db2 0x31120d0c1e102b2)) (q (w 0x6844928a950cc2 0x11cc23785c919fe 0x247431a844f08da 0x12c21e89151226) (w 0x1bf40898c688343 0x14c461d80c5117e 0x128c67f83f500e2 0x245446d89130942)))) (q (q (q (w 0x314c5f340c5805a 0x17ea236ccf70d9a 0x1b1437e86130806 0x1a4c34c869b0196) (w 0xc54352479b8bb6 0xfca3ebc6930d32 0x11b449049e38d4e 0x1e4c06284a90f36)) (q (w 0x248c2ee8443150a 0x236c489891d0342 0x1f542a08547005a 0x1eec38989f9106e) (w 0x21ec4228add105a 0x12c21e8d310a96 0x28343e5856b0ada 0x7d461040c589d2))) (q (q (w 0x314c0d0c90f05fe 0x1a4c34c869b0d92 0x1e6e2a58c2688db 0x207c3f2824b0fad) (w 0x245a54ac3e70f22 0x31648d81c1018a 0x22fc0f989f70b91 0x1c41c381dd10ae)) (q (w 0x117425084a70952 0x70607b802d122a 0x81c2298be31a75 0xfcc30987d5105a) (w 0x34bc4fc884510f6 0x248c2ee8bc71432 0x13e4279853d0382 0x247c48b8c2f082a))))))) (q (q (q (q (q (w 0x210a4fbc02d122a 0x14445034bc79872 0x332c3628b6d17c7 0x247c250840d178e) (w 0x152c63b4c2188ba 0xe1c30084a6984f 0x13dc56d8c370d8a 0x210c68083ef0a22)) (q (w 0xd0412f4c3b940e 0x30845e38c3a988b 0xb448a891f08ba 0x31448c89f70a32) (w 0xda45f34bc79236 0x21ec5f3ccf70d9a 0x308261dc54b1843 0x308661d8b97040e))) (q (q (w 0x210c2ba84f7070d 0x30b41f94c3b8946 0x31c61f78d3498d3 0x340c311861d18d2) (w 0x17746104c778bba 0x246448d89f7178e 0xe242bf49f7818a 0x15c3b4829f09f2)) (q (w 0xfca1c4c6910946 0x120448f8d1713ce 0x194c15e838918fa 0x24921c4c45d0c92) (w 0x247c5b683ef17f2 0x117c1fa85f6978f 0x1a442ed8d3b0bf6 0x102c0a183f28bef)))) (q (q (q (w 0x1a9c34984df0a6a 0x184c3628bc70d36 0x248c2ed891f0bee 0xfc18087088287) (w 0xcc3cc8699121e 0x14f420284df024e 0xfd4213801d0a6a 0x236c48985fb0bfa)) (q (w 0x102463d4405922e 0x184c362869b0d26 0x1714103887b080a 0x50a204c9170b92) (w 0x20b456e84090952 0x176c4fc88450faa 0x245448b83891246 0x210a0a1c919005a))) (q (q (w 0xe2622e8bff07d6 0xfcc204cbe317c9 0x31f42408d1715b2 0x192432982bd0712) (w 0xe262ef891f08ba 0xf5c5cb86d519ad 0x195434382d717fa 0x129421e89250c72)) (q (w 0x184c2fd83f50942 0xb448a8929178e 0x20b44fc877b0bb6 0x2f543fe884515ba) (w 0x1cec1f94bc79246 0x308431389249843 0x10f422986390caa 0x184c2fd83f50942))))) (w 0x176c0168915123e 0x2f543fe8845105a 0x18f7 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(22,95666102321231),(23,1013422079767593088),(25,7932883661052659376161),(28,954875282531164297),(29,503677390357038353105453594455932167471193),(58,1012658830855501803807421095942),(60,247615513981987629636415406086),(72,113810124980367),(98,75263897196052398220214363),(113,2028448950009426134912252296470546),(119,76473560885451966210875483),(145,95668115611681),(161,41376805624217754919652990659746021462),(187,76473228844061388218015835),(204,981886983952629915),(205,1026944424327389391),(208,819750796203024417),(214,914326391666892934),(224,39050514714161952884110308254054858844),(278,91819019944070),(279,94018043199622),(280,98416089710726),(281,124804368777350),(283,14905419600110310195234),(284,92918531571846),(285,95117554827398),(286,99515601338502),(293,194620672491619),(297,1324087979945549830),(298,1324114368224616454),(303,819750800968704134),(304,1139547610493149365),(305,1035927981128999046),(306,1035927981531652230),(323,16712106153),(328,1342104577746755594),(329,1342130966025822218),(334,136903493353653),(335,837765199746654346),(336,1053944579064430763),(337,1053944578930204810),(366,30225064172449968842620944),(378,16616688732438838669006218255830958086),(382,119860996235419),(386,11289668611578937106450),(388,837771247731761298),(389,100067639189650),(390,102266662445202),(395,1085497268139172013),(399,2629947),(432,614054529363309102598229131288),(440,136351858475181),(450,139104060137627),(451,932340790176391311),(452,75264303276673634796167342),(464,31607604715117182177493955062289028903553420984411),(499,14794739153262386675778),(514,4126125174991408439577728001323367086462451745),(515,12027736546106405347334),(516,616566986089566315569118585039),(550,12175256455500821782538),(551,2150183031385254387290908018622474),(552,8080457604843490779166),(566,4126117020676540787559478565401617669038932001),(580,61479147812184012576028156833982644290),(585,129207314800794),(605,1026937277300465809),(608,3547423),(624,2028466291749516060052333485178886),(626,9335174029561080611029),(632,12470404365078758055954),(653,36574286115857430265389106),(656,1117021357562339383),(658,1135043456143368222),(673,1520415186963129415006776131471311327088130908078551433282),(678,120410080764063),(720,2028478672963555933725056765018140),(737,127008761258150),(750,1917155),(751,1884387),(752,136355079839911),(763,7261644920831942590495290649542759),(771,15235342503),(780,1621353597059530792),(781,1621361843598065704),(791,1080992019110232232),(792,74962293209726508034818248),(793,1117024664621220008),(795,9335151509360161915037),(806,31607604715117182177493955667083980104194780266587),(808,1062978719843696715),(813,29319919527920163071852573),(814,1639370194860736556),(815,1639378441399271468),(825,1135039063399416012),(826,1080994218401956012),(827,1135037413930401964),(828,1135039063399170220),(837,24898437214),(838,1139539913509396685),(840,118211460325511),(850,13724936103172250435636),(855,138555110105268),(856,136355885252788),(857,138554908508340),(860,940873120095347681622732800057),(887,28455207006),(894,14351864145614343323654),(895,8486466158039661658246),(896,14499438098204019736582),(897,14647012050793696149510),(898,14315123789751604543522),(899,14942159955973048975366),(900,15089733908562725388294),(901,15089887040847405711394),(902,936862532081139847),(903,3449143),(904,3481959),(905,3514655),(906,3547451),(907,262473513392650549699564290058),(910,3481873),(911,2028448957264014187371642338213922),(912,3186967),(915,259998239548003133278107533346),(916,3514649),(919,3318043),(920,3547421),(921,3383583),(925,139104932954325),(926,38689094571355955815202833),(927,14499591230488700059682),(928,14647165183078376472610),(929,14794739135668052885538),(930,14499591248083033849922),(931,28992077918),(932,229255959691314),(933,3186983),(935,1751932143837470730),(936,1139547611097555113),(938,129757943038126),(939,3186995),(942,3350835),(943,21468202911555306774673874494480102826932580319264),(945,2596388618048186500197491214073878),(947,3547447),(948,95667310641286),(949,3383611),(950,3416379),(954,963853888912826423),(956,711649014735487006),(962,3547457),(963,3187043),(964,2028448957264014187361744988487686),(965,3187015),(966,14647165200672710262850),(967,3252579),(968,14942313105852063088706),(969,15052993570294320398402),(970,127008022642823),(971,1855553418979311648),(973,106390194929471084095528985),(977,2068998919981883390543564107759622),(978,3514703),(981,3285329),(982,3187027),(984,3318099),(986,3383639),(987,2842967),(988,103670111835338168452448288),(989,3514711),(991,1440714941332697925797941240824053127489847827653064351776),(993,2596457946921700691196017059119164),(994,2842911),(995,3039579),(997,3514715),(1000,127008022716551),(1001,1035908187906162790),(1003,112443752373287389384835154),(1005,3514721),(1006,3285353),(1008,131951194357894),(1009,702641815480746012),(1012,2941263),(1013,1914086473058533414),(1014,2941275),(1018,1116972981198831736),(1019,1053922586415644778),(1022,3416427),(1024,3481963),(1030,123159664779359),(1031,1067481768574460076),(1032,1666400589724663858),(1033,67707926288481080732336224),(1034,4280131072690821414986),(1036,968369587665166474),(1042,120410953392330),(1044,3121529),(1045,13023977843319485825112),(1046,3449191),(1048,968389380283785354),(1049,10551929453568162258970),(1050,27808651491856696322809878),(1052,25569525854),(1053,4722929496601989464156),(1055,4722762847470307696671),(1056,3383667),(1057,120410886275274),(1058,28186771550),(1059,1062974871619985547),(1060,23019389022),(1061,38689205292378633242099729),(1066,563003285842886688),(1084,684627416971264024),(1102,4612122917624390877215),(1118,114363101438023),(1134,129207314858189),(1136,819735405792378934),(1138,837749804301860922),(1140,927821796849270862),(1142,963869287847886934),(1144,981864992377716826),(1146,8264852994036614611039),(1148,7822338331537795268742),(1150,2596381189501071964797173506818079),(1152,826976288808761382545797021775),(1154,1292566082363998234),(1156,11585118278274758623261),(1158,1135006073687965820),(1256,196819561537603),(1257,196819561537571),(1258,113813011112078),(1259,2629919),(1260,11843233051280771596310),(1261,576512433376854048),(1262,1117024664016846937),(1263,10551947470165694996502),(1264,708176663915671796788658708502),(1265,9335174032309725266120),(1266,932357836364963985),(1267,120410953392302),(1268,3449209),(1269,3088705),(1270,8264979067335235330075),(1271,232759326963731751916523438102),(1272,113945981302062516168949792),(1273,1585320401054597151),(1274,11806492700365767835677),(1275,75264155675674702571618396),(1276,27717009502),(1277,1396148323836420118),(1278,4722803383716721393744),(1279,4722911482202540408888),(1280,20106703344301110340738612848971055138),(1281,4722803383716721328160),(1282,4722803383716452892704),(1283,129207314825423),(1284,74962256293719262832951494),(1285,932356186828841099),(1286,28723642462),(1287,113813010628679),(1288,131951864815675),(1289,792347517355773034457127649312),(1290,118210788794503),(1291,86441664500191847218667534),(1292,1121523315976626377),(1293,123159933337695),(1294,123154966257695),(1295,1396182408629731366),(1296,576512433376919584),(1297,118211527385238),(1298,72846267160992591470190726),(1299,10551974489564368805902),(1300,37782510797050629058805791),(1301,1139543212648366288),(1302,1139543212648317130),(1303,963850593868234838),(1304,3121523),(1305,2892097),(1306,3481935),(1307,123155906568222),(1308,123155503915032),(1309,118210788843655),(1310,119861130018911),(1311,707150362641645626),(1312,3383643),(1313,2892123),(1314,2842939),(1315,2580767),(1316,123157785616442),(1317,138553498542176),(1318,123159933100122),(1319,1134987379708313724),(1320,1008886590141939808),(1321,1040449725382910154),(1322,120410416455834),(1323,132506453811412),(1324,119861130412127),(1325,100616991678497),(1326,2596448045819238029366478682644505),(1327,117661569892447),(1328,981902378725531702),(1329,3383607),(1330,316949224343213723158590046230),(1331,4464634531777025081376),(1332,2629943),(1333,1445686270402805782),(1334,2072805),(1335,3449175),(1336,2810143),(1337,871548476862227118711013711904),(1338,1950089428668399638),(1339,2547999),(1340,1117010367546572857),(1341,1396148323769171990),(1342,9150593984536427307062),(1343,2892119),(1344,3416445),(1345,1117015865104793657),(1346,14315123807345938333762),(1347,120410416038027),(1348,120406859243667),(1349,123159664902239),(1350,1008923976758190138),(1351,120410952876179),(1352,18136064257745605194104854),(1353,1414163272303042586),(1354,503638508511075218679651506835639709007938),(1355,3416411),(1356,136350046101534),(1357,1139547611097473208),(1358,968388282987126926),(1359,136353804197974),(1360,1135030815182258254),(1361,2744607),(1362,24181431293125797785845777),(1363,1121524414682021974),(1364,1139543210836205744),(1365,16644833409),(1366,62871780463815627174445190),(1367,129754050011253),(1368,113261375897695),(1369,120410617798795),(1370,138548934582331),(1371,5111783787106199814675284368933023),(1372,139104060137645),(1373,1035951070201561183),(1374,1053929181136314398),(1375,1053965465020031072),(1376,8634085119680932765791),(1377,125909115060319),(1378,8265123215508995563547),(1379,626472924181683595783691690158),(1380,132505111175335),(1381,74962293209726508034556072),(1382,4722789838828884639758),(1383,16711983288),(1384,232756606401022273084432007182),(1385,1117010367009792089),(1386,9298167939323382202461),(1387,129206173802669),(1388,1135039063399211180),(1389,1080987070167130256),(1390,3449203),(1391,3039547),(1392,1053962173599539338),(1393,14020102025499160313916),(1394,833263249520951440),(1395,1715941830799327264),(1396,38690238436154699315347488),(1397,66196474086762586370695314),(1398,708166688654197874973787553818),(1399,3039543),(1400,7674750867052342616200),(1401,15200693644016407478328),(1402,95667176087585),(1403,28714165183877209697525786),(1404,1085492869623087313),(1405,2028404384168011861222355525255174),(1406,1445687919737495574),(1407,3416435),(1408,38687840102700146768478230),(1409,136349642858551),(1410,100067236061241),(1411,1008919578443243574),(1412,8892357580805304344780),(1413,1414162722278686746),(1414,96720817861198019605954589),(1415,129207784136843),(1416,1058466322848465038),(1417,72846488503903778604712080),(1418,37783396402912796535611442),(1419,11806492734450561318944),(1420,1139543212648317098),(1421,123159128031327),(1422,1058469071358771295),(1423,16980476021),(1424,792358094423645471338249256992),(1425,139104597450987),(1426,28714165183879958476595226),(1427,1008893188150911000),(1428,1008906382693097526),(1429,1666385743700254775),(1430,13651135607830917881938),(1431,1445686270402904086),(1432,38687840089188797795008534),(1433,111838994896593676959309922),(1434,123156980547679),(1435,16980082805),(1436,120410617634963),(1437,16980476085),(1438,16980541549),(1439,134704537428114),(1440,1085481323140268174),(1441,465553802291055877585775748448726568067104),(1442,1950091627960090666),(1443,1085497268072218825),(1444,127008224501961),(1445,132506722107441),(1446,12507342888122402275394),(1447,1135020363916157006),(1448,16175079631),(1449,118211795427475),(1450,1058466323049865370),(1451,139104932765884),(1452,118211393167510),(1453,1040449725315760270),(1454,114363102093451),(1455,1121528813870399662),(1456,968388282987135177),(1457,118211594117267),(1458,1080963428250878096),(1459,851282596235452572),(1460,968389382498336903),(1461,8412728725739442626710),(1462,1135044010866147540),(1463,968389382633021643),(1464,15100797079),(1465,1414225951176499226),(1466,139103993028781),(1467,16710967353),(1468,9187577558973267345608),(1469,138555177107668),(1470,16980475965),(1471,104576695506072249255059485),(1472,981902378993967162),(1473,981902376712265752),(1474,76473745627645273106350254),(1475,131956026818655),(1476,123159128162399),(1477,129207314784410),(1478,38687692510729859577937942),(1479,139104932552885),(1480,1053962173263995023),(1481,309513421755047010233657466894),(1482,4722929499349828960312),(1483,4722803383716721393696),(1484,4722789871818260496410),(1485,38689574254288856049926223),(1486,563003285842837578),(1487,2028466290842674116885172300431366),(1488,127007620407462),(1489,139104597024941),(1490,1053962723422486732),(1491,232749654376493142173167042574),(1492,1441220603993653277),(1493,1080987619922919581),(1494,916185040805901156987932467227),(1495,9002979499001490104468),(1496,1121528813870252208),(1497,316941969755201819257287737366),(1498,132505111232617),(1499,7626978365443625776623451535310873),(1500,856686849419560108616812060701),(1501,4722929484504072847392),(1502,86441664356061815668711446),(1503,564565645462391544464620978314),(1504,1040449725517127830),(1505,1067455377946534026),(1506,900821639964467334),(1507,343046002824273659581455316327321406505047),(1508,1139539913509298381),(1509,1441240400035020856),(1510,1292563883072307222),(1511,232750561107773859290604060694),(1512,7018421889549180410756362425065498),(1513,4722789854223926706202),(1514,27918336094),(1515,1666468766894800978),(1516,76473265796096880548749403),(1517,123709353738368),(1518,132506990485680),(1519,8634058125577939419334),(1520,1630362445917511754),(1521,1103511116020621519),(1522,1121530463809020113),(1523,1121523315976290457),(1524,4722789853673566847002),(1525,1950127361886519325),(1526,4722789852024635015190),(1527,14430126215),(1528,113813011087441),(1529,114363102478471),(1530,932356186828890247),(1531,968389382498762887),(1532,9298244509318241714380),(1533,1035946125889749192),(1534,932340789974671393),(1535,8486466158589753508040),(1536,14697521227),(1537,783713203090890769),(1538,1139544862251368652),(1539,15906644173),(1540,136904701657257),(1541,8560329705974331457736),(1542,1040455772629418119),(1543,136905574195431),(1544,623997044066219351484789014687),(1545,127008023060630),(1546,38689426680335716416413775),(1547,104575551798932479471476767),(1548,203424885801042),(1549,891425031574011810672575840326),(1550,64987511220504433540210777),(1551,9334903777290224918555),(1552,9335174027361922941128),(1553,1612416766616289350),(1554,11437373169657520209951),(1555,103366736668787293322403865),(1556,8707921672962785788108),(1557,118210788843673),(1558,9335174029561348923596),(1559,127008023134415),(1560,1121528814205984976),(1561,86441664446133808216096785),(1562,139104664518837),(1563,76171182131347190535807180),(1564,1139547610694721710),(1565,66196584767227030507208849),(1566,123617277192007761833295906),(1567,123709018054801),(1568,576512433108418592),(1569,596758433233332617564521955360),(1570,833261599850815622),(1571,98967724851368),(1572,86441553801698162977775641),(1573,14698102867),(1574,14697521179),(1575,120410617815245),(1576,4722789838828884672534),(1577,58491082592620736985584596251174428752),(1578,203424885801010),(1579,86441664338047417159204889),(1580,4722929496601049923644),(1581,130306826453197),(1582,247605539200120032794440384522),(1583,15680155844453767626766),(1584,579425459663930110651060027592),(1585,14698561563),(1586,114852675792873177769017395),(1587,14698496027),(1588,76473745650166571388731592),(1589,8560329705972183711912),(1590,13466573562360965169186),(1591,139102516830396),(1592,120410886234317),(1593,75264524642109967228846280),(1594,14430027799),(1595,5132066194594120606794540799090862),(1596,269902968788159846498022473772),(1597,42041886263635528416758801571504775262),(1598,9335110971468977619118),(1599,986383986577334406),(1600,931039717589282765552942252104),(1601,269902968788159846498022473789),(1602,11677417526),(1603,16711614581),(1604,37783396497488938667343897),(1605,76473450479738995181469900),(1606,16711065657),(1607,11806492736649853075488),(1608,139104865845460),(1609,9298244509318174605513),(1610,901329760961706433388141428779),(1611,110025605586145804856950858),(1612,127008022667399),(1613,139103992914077),(1614,120410617389203),(1615,7626953603621189809937467524710430),(1616,1135044011470127305),(1617,511805949951482802665146345362475541135426),(1618,1630361895557636173),(1619,1139547061341741268),(1620,9335174031756345311389),(1621,64986183027920525952475270),(1622,11678244915),(1624,118211594150041),(1625,9335115446472711331867),(1626,203424885522482),(1627,8080457616942011859078),(1629,14429085719),(1630,61484137894015730593637613848876367931),(1631,203423812059186),(1632,1139544862318100653),(1633,837765199746654351),(1635,4722929499350768533596),(1636,8744333220418228568156),(1638,14429085767),(1639,119861197570246),(1640,118210789040281),(1641,1783485382936592428),(1644,1085494518957662409),(1645,1044962121573015718),(1646,1666452268986040370),(1647,9335137999114055860430),(1648,12322848430735546228806),(1649,2515266406971510306941989988876316),(1650,13651635576665499664466),(1651,111838108835818465202454612),(1652,61484137579599212373271966441355878493),(1653,1085496717980950733),(1654,14698102859),(1655,1139547060267811021),(1656,1139547061341552845),(1657,8634062632476437233868),(1658,136904768413865),(1660,940931153109513257442622267424),(1661,1103507267192979656),(1662,1121530463808463001),(1665,1121523866068074670),(1666,1121523315976511686),(1667,12617996332615759814675),(1668,1085496717980836042),(1669,9187564044325960188108),(1670,86446276168209071780134943),(1671,139103993151661),(1672,120410952933523),(1673,11806492736649853009952),(1674,9039958558841304105164),(1675,1135044010597556425),(1676,1062978720112394410),(1677,576524530555273298),(1678,6789163015433339715729),(1679,9335174032306101125288),(1680,15101173963),(1681,8707921672962785788105),(1682,623997044287589289768185921736),(1683,76473450479742294387597524),(1684,1139514621251879069),(1685,36391835625990000435440150448509222999),(1686,276899940508884174517031575104895641277952276566704134),(1687,1044962122311327951),(1688,430841822876631743046754173015),(1689,708164270802527116120000036890),(1691,487341842902834687700838500777718023159899)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x944127804315f5 0x7d4628833d159a 0xa9417b88bf0222 0x311c48784ed195a) (w 0xda41b686930d2a 0x1b3434d86a9069a 0x1e6c43d8c7b0d8a 0x236c489891d178e)) (q (w 0x1c3c4fc87d50bb6 0xe24491884515ba 0x24842ef81430a32 0x1e6e01689151232) (w 0x1a6c62981a10d29 0x17ec30986c50d9a 0x17242e2846d0a3a 0x20b456e879b0952))) (q (q (w 0x176c4fc88450faa 0x50c28c83891246 0x24644fb89210bbe 0x246c0168915018a) (w 0x1a440d684a4818b 0x101a0a1c41514a6 0x68629685290036 0x10540a180d90a79)) (q (w 0x2b4c6984143985e 0x199c64841ad922e 0xcc29e438987e6 0x1e6e25489fc88db) (w 0x1f2c56e8c190741 0x245450688451992 0x2c8c494869d005a 0x333c26f84c70a22)))) (q (q (q (w 0x245420a8c2f0286 0x333a1d0c919005a 0x128a487c3eb0816 0x118432989f780ae) (w 0x3074019875e93fb 0x27f43b484f50a72 0x198c33083f31252 0x249c48f86910c62)) (q (w 0x1d7e2ef802d122a 0x19323dfc69d0f7d 0x29043df89290cc2 0xfcc10485c90faa) (w 0x12a426384b910ae 0xe842ef890f0ebe 0xb448a8927123e 0x246449281ad1232))) (q (q (w 0x7020d6c0c51236 0x1054617853d09f2 0x245a0e0c02d122a 0x2b4c3cd83a19a56) (w 0x1936016891508ba 0x24a20e0c1c11235 0x192432a8661198e 0x31449381c10bbe)) (q (w 0xb448a81ad08ba 0x246c0d6864d124a 0xe1c56d41ad818a 0x10546178ccf09ea) (w 0x14f440c887a8383 0x1154684464d8ab6 0x1efe06e8aea8ebf 0x206622e8a070af6))))) (q (q (q (q (w 0x3742948d33141d 0x281c2bd84df02b2 0x50c48a49fd88ba 0x32cc5e84a0f805a) (w 0x1a744948c9f0412 0x245469786130d76 0x1d9c52089e9005a 0x1f7c3ea87d90982)) (q (w 0x2464493891b0b8a 0x131c42b867b0952 0x10d406284151412 0x6b42ee8d2f141e) (w 0x283e48f802d122a 0x14f443d80031955 0x30ba575c55b0c9a 0x282425c83f309e6))) (q (q (w 0x2bac5078143086a 0x1054697861104fa 0x314493891b123e 0xb448a81ad0bba) (w 0x2f1e6988918941f 0x12921d0c9170742 0x39c0704bd197fa 0x73443d815901cf)) (q (w 0x13044f488bf176e 0xd241a383c70f0a 0x97c3ef87d909ee 0x8c2e383f30ed2) (w 0x2f4413e861f00e2 0x247c3088609094a 0x2bea1a3c02d122a 0x9bc17c82b10082)))) (q (q (q (w 0x196c1bf81a507aa 0x72c0e6810f0726 0x1e1426087310e2a 0x22fc0f485c70fbe) (w 0x64c0c6889f1222 0x13dc2bc8159030a 0x10343b483f30182 0x117c49283470832)) (q (w 0x247448f83a108a6 0xb448a88db1226 0x1062ee8917178e 0x184c33d8aaf0d75) (w 0x2b4c3cd8040868f 0x314493891b141e 0x137c29f4041835a 0x1642b580330693))) (q (q (w 0xce25084a5087a 0x22fc251808d15e9 0x195431c81f5087a 0xcc1d0c40b0c62) (w 0x2e5c4928033923e 0x1f2c2ed802d122a 0x24845ea87fd141a 0x15a457685388cb7)) (q (w 0x1954349863909be 0xcc69b86310d6e 0x156c487887b124a 0x245448f89190cb6) (w 0x1f2c38985db005a 0x211456e882d141a 0x249c4908bd50ffa 0x128422f846c8067)))))) (q (q (q (q (q (w 0x2e5c49283a108db 0x176c0168915123e 0xe864908bd50ffa 0x137c34986b70bed) (w 0xcc2b083a10076 0x20b42ed802d122a 0x249c490884515ba 0x215c6588c028067)) (q (w 0x249434984c709be 0x156c43d84050d6e 0xcc25485c50b92 0x176c01689150a32) (w 0x2b7441689f90faa 0xce4938921108a 0xee2e284a917a1 0x18ec237804d0f11))) (q (q (w 0x185434186550c72 0x138c27680190c26 0x17fc294852f0bf6 0x12a4492803b07ea) (w 0x245c5698b970b8a 0x236c489891d0066 0x1f542ed802d122a 0x20b450687bb13f2)) (q (w 0x24845ea87fd108a 0x6b40208923124e 0x17f2019c0c51236 0x73201dc617049e) (w 0xcea020c8bf02b2 0x4440e740c58d1e 0x14a41fa8ce4835b 0x101621e84a28743)))) (q (q (q (w 0x128a2b4c3c30245 0x12e458445c588c2 0x12fc3138bf88bef 0x12fc5b0465b87e6) (w 0x283e06586fc8f37 0x129257ac27f0d11 0x2c2620a8a531722 0xc125b0c11113bd)) (q (w 0x12e432d4b918eb2 0x300e30e8d2e978f 0x114c2fd861317f1 0x2fe625284a307ea) (w 0x306635d84a913e1 0x34bc308862115d5 0x10642534aeb882a 0x13043da89fc983b))) (q (q (w 0x246c2e587df0faa 0xb448a88190952 0x194c332829e93fb 0x2b4c60785df0c92) (w 0x13cc5f1891713fa 0x15ec1f9818b0312 0x281c22e84b9097e 0x166c44f891f1032)) (q (w 0x246c01985851232 0x3062629c02d122a 0x184c49381430d3a 0x196a60ccd2f1806) (w 0x15ec2bc845309e6 0x2fe403881cd02b2 0x339c2168b4c8cb7 0x196c493869d0d76))))) (q (q (q (q (w 0x2bfc41685cb0952 0x21143ea88270e26 0x176c4fc8a0d17aa 0x247448f8c191242) (w 0x24642cb85931226 0x24a448d80330b0a 0xb448a89171246 0x300c5758926969b)) (q (w 0x196c4f38bc695d7 0x155c244465b923e 0x20b432d89270d3a 0x2f54422871315fe) (w 0x2bac49085db141a 0x244c48e8917169a 0x161448c85970b26 0xb448a891b0066))) (q (q (w 0x2d7a32dc9231252 0x10b46514b4d8bba 0x209c2e58bc78d76 0x32dc2bc4bf98faa) (w 0xe8420c84df1566 0xe8635d86130c12 0x1da40ac84f70af1 0x1c401183f3039a)) (q (w 0x182425286110c3e 0x137c64e4c19923e 0xfd420c85290ed2 0x2d0c22f84531832) (w 0x20bc3ed85cb0952 0x24642cd889f0742 0x1ccc01689150b0a 0x1a745fc88410f6a)))) (q (q (q (w 0xcc2c985970bea 0x249c48e89131236 0x314c2ee865b169a 0x2a121d0c9251252) (w 0x1142fd86fd085a 0x31440e6810f0a4e 0x33c26f857902b2 0x18e436986950d26)) (q (w 0x12a45a1843d0c7e 0x1ff457f882d0b96 0x21143ea87130f76 0x176c4fc8a0d17aa) (w 0x244c48e83a11242 0x24642cb859311b6 0x245448d80330b0a 0x177432d8923005a))) (q (q (w 0xe86492892918a6 0x2b346288043141d 0x147429184030d32 0x211457f882d1836) (w 0x2d7c49085db17aa 0x151c54287910ff2 0x14641d0854915a6 0x314c49185dd0cb6)) (q (w 0x236c489891d124a 0x246c01985970b26 0xa3c31f43a19252 0x24425f8a9c8807) (w 0x249427984f907e6 0x15ec2298579123e 0x227c1d088bf0302 0x246401689150b36))))))) (q (q (q (q (q (q (w 0x246c01989290b0a 0x210465686968a47 0x2adc493869d17f2 0x1774489891d0bea) (w 0x11742bc84df124a 0x245448c81810af6 0x227c1d088bf005a 0x16142c985970b36)) (q (w 0x196e48d89290066 0x2f543fe8aff19d1 0x15ec22e89230bb6 0x24642cd889f0302) (w 0x245448d80330b0a 0x304456946d3805a 0x148c36989210cb6 0x6042bd845d0bba))) (q (q (w 0x166c44f83a1117e 0xcc49485851232 0xe8601689151236 0x129a12ec25d1819) (w 0x50c20a84610382 0x72c60f86e88a47 0x282407b85110c82 0x243c29e8bef199e)) (q (w 0x1304563891f094e 0xe8448c84150fbe 0x2fda32dc02d122a 0xe1c24e8adb09fe) (w 0x50c29187690cb6 0x1da2291c02d122a 0x24425384610fa2 0x245420a8523117e)))) (q (q (q (w 0x289c6424523805a 0x364617465b942e 0x148c374c4150a7a 0x148e0168915122e) (w 0x148c2e584a90285 0x246c0168915122e 0x2c2423e86e68a47 0x34a42e584a914a6)) (q (w 0x18244fc827d0faa 0x227c29185dd0c22 0xe8448d89190b0e 0xb448a84150066) (w 0x9dc3074523922e 0x34a43108685105f 0x30ba507c6610dce 0xfcc3758a278a22))) (q (q (w 0x34a40a184b90cf6 0x18443048cd904fa 0x247c2918a0f0bba 0x24642c3889f0742) (w 0x245420a891b0066 0x2f02291c917005a 0x6ca54ec0dd01aa 0x21ec60f80e5042e)) (q (w 0x23445f865b039a 0x118414f465b80e2 0x5dc5ec86490c96 0x743844ab78cc2) (w 0x17f42fd880b09de 0x184c32f8cbd051e 0x2f6434182ad1222 0x10f433586390c7e))))) (q (q (q (q (w 0x236c48984a117be 0x176c48c85830da2 0x5f40704ac79246 0x1a6c179809b175e) (w 0x1a6400484f501d2 0x27c2518d330d26 0x12d421e85670ac6 0x19ac3d4863907e6)) (q (w 0x10b434187450caa 0x102c20b85fb0c26 0x172c2548ac707ea 0x1f2c3fe8aff105a) (w 0x2f5442287d50e26 0x248c2ed89f9141a 0x24842ef8925156e 0x244c48e891f0a46))) (q (q (w 0x227c48b85810b06 0xe8448d89190b0e 0x38601689150066 0x129c49384610c99) (w 0x333c50781c11872 0x3a648d84150286 0x177c0e0cab71249 0x161c44f80e905e7)) (q (w 0x2454019891b1232 0xd1436440e9805a 0x282413e802704be 0x2bac667853d0a22) (w 0x30bc5a486110c12 0x18da1a2c91f082a 0x148e353828717ca 0x159c0e780771a59)))) (q (q (q (w 0x3dc0908aed117e 0x155c2ad887b0a7a 0x215c1f98523124e 0x2b1c26384b9097e) (w 0x24642c3889f123e 0x325a291c9230bb6 0x306c35b86930ac6 0x10bc3c887f91012)) (q (w 0x249429183f50bf6 0x1f2c3fe8aff105a 0x28345ea88450e26 0x17741a289210bb6) (w 0x245c07080e91246 0xb448a8913123a 0x16042c183a10da2 0x38648d80331232))) (q (q (w 0x10ec623827b0c1d 0x32a41f986a90c46 0x227c48f81771872 0x209c35d40e98b0e) (w 0x68407787b50d36 0x18243c5861304fa 0x108c3208a850c22 0x247448f83891922)) (q (w 0x13a42c085831226 0x150a13dc9270bea 0xfac5048641155e 0x244c48e891f04f6) (w 0x13a448d80330b06 0xb431a891901c2 0x3a413dc9270742 0xb448a84a108aa)))))) (q (q (q (q (q (w 0x246c01983a11232 0xd1641585ca81d3 0x5dc5ec8cc30c9d 0x148c3338b848a47) (w 0x148e48d891f094e 0x108c291847b1709 0x247448f86b5152a 0x160c1d086d11226)) (q (w 0x18d448d80330b02 0x148e2fa802d122a 0xe1c04680410cb5 0x1e2c0d0404180e2) (w 0x9ec2534387950a 0x247c1c48adb0082 0xe8448a8587113e 0x17d43da83870846))) (q (q (w 0xb401985830b02 0x2104291891d1226 0x13a43ef84c10faa 0x12a42e5891901c2) (w 0xf5a020c91b01d2 0x212429440e9871a 0x13a4020827b87ea 0x1a5a020c91901c2)) (q (w 0xb5c07445238d36 0x188440d86850f0a 0x1b9c34d8d290d26 0x2adc3308b230bb2) (w 0xcc2c3889f0082 0x246407084e91236 0xbcc1d0802d122a 0xcc1d0802d122a)))) (q (q (q (w 0x97a020c9191236 0x9dc1608c4704c2 0x172c25486890d06 0x10642948a6f0fb2) (w 0x1874304860b07ea 0x150e1f78cf085e7 0x3bc07486211695 0x1e145fc869b0dca)) (q (w 0xfd429487bd0f6a 0x244c48e854317be 0x17d449282f3124e 0x177401985830b02) (w 0x38448c84e90082 0xb448a891b0742 0x96433d863681d3 0x1a6c58286110c12))) (q (q (w 0xfd421486c10d76 0x1ed44f48529070e 0x12a42e587d50fb2 0x249c2fa8913123a) (w 0x2494074891505e6 0x16042c183a1005a 0x246c0198587113e 0x177448c80e109d2)) (q (w 0x112c38440e98082 0xfec06387931a5a 0x14b429486990036 0x1eec3e587fd15fe) (w 0x24842ed8a0d17aa 0x2474020892301d2 0x160c1d088db1226 0x13a448d80330b02))))) (q (q (q (q (w 0x1b3200dc91901c2 0x3a6312804186da 0x3be0bb8d1f01dd 0x3a407785dd17cd) (w 0x2452077c91b0066 0x246c1d0802d0382 0x2bfc3eb41778066 0x5dc49185db17aa)) (q (w 0x208407789210bbe 0x151c2a5879110f6 0x13a400d854915a6 0x160c2c080e10a32) (w 0x246c489891d1232 0x6e1d086d10066 0x1543b480210f29 0x117427c857b094e))) (q (q (w 0xb448a8415140e 0x1da402a84a681c3 0xfcc013845314aa 0x10d44f386e90a7a) (w 0x177469786110286 0x6c48f841501c2 0x2b4a070c02d122a 0x11744fe88431872)) (q (w 0x6c01689151236 0x3be07089170742 0x31120a1c40d1a09 0x1b1c20c849b1592) (w 0x187435386090c16 0x5de0a18c6907e6 0x1db45fc868f06fd 0x1cd439983930b32)))) (q (q (q (w 0x6140e68911113e 0x97c3b488bf077e 0x2474038802303b6 0x138c2fa891b1226) (w 0x56455980e1122e 0x114c0bb89270af2 0x247c01984df0aea 0x184413e801b0742)) (q (w 0x177401689150c12 0x27c41a341c181de 0x18240e084a50952 0x114c0bb89271236) (w 0x3bc2ee84df0aea 0x6c1d08925123e 0x2bea0e0c02d122a 0x9bc18882a7051e))) (q (q (w 0xf5c1ea837f0702 0x1c540e5810f0726 0x24743ef87850982 0x299a12cc8db1226) (w 0xd2c1bf834d0d1e 0x24443b583cb0726 0xd341a583ca85e7 0x178417988270d82)) (q (w 0x5dc49381590c26 0x247c07785dd08a6 0x3540c98c7f0aea 0x1da40c2889f01b6) (w 0x15e455981c10832 0xe84016891509be 0x1a3c5e340db8036 0x1dfc3b589e906fe)))))))) (q (q (q (q (q (q (q (w 0xb5c1c98b0d0ef6 0x247406d868918d6 0x249c27185f51226 0x247c2ee845302ee) (w 0x9642e58599124a 0x61444f81931222 0x31fc45f8ab30ed2 0x15d40e0849b0832)) (q (w 0xcc26f857902b2 0x3bc49184ed0742 0x245400d80e1122e 0x182a06dc91b005a) (w 0x126c06d86211592 0x3bc2ee89250382 0xb448a84df0aea 0x63445f40db8036))) (q (q (w 0x1c40ac8d33039a 0x19d41628b368383 0xfac4138c910d76 0x18243098a0913f2) (w 0x109423a838684b3 0x1f5428185290b96 0x1cdc39983f314de 0x22fc12c8c190c3e)) (q (w 0x8c493825f078e 0x1844304817704fa 0x246c489891d123e 0x245c2fa83a10066) (w 0x36c07785dd01c2 0x1284229845f094a 0x9ec00d802d122a 0x8e06d80e1122e)))) (q (q (q (w 0x246c01184a91409 0x8c63b8ad28047 0x246c48f80e101de 0xb448a801b0742) (w 0x17ec30987548047 0x12a4252865507ea 0x20b42e581c10c72 0x21143ea87130ffa)) (q (w 0x176c4fc8a0d17aa 0x15e4503843d1246 0xb448a891b0aea 0x36e01189210036) (w 0x1efa070c45d18f9 0x2bfc2e58b330952 0x27e45ea87d50ffa 0x246c07089230bb6))) (q (q (w 0xb448a801b0742 0x36c01189210bbe 0xb4070891481b7 0x8c2ef83a10036) (w 0x2dcc1b483ca81c3 0x338c43d83850d9a 0x151c2a586550c26 0x245c56986390bf6)) (q (w 0x1294418843d07ea 0x24743df8b5d0946 0x142c2b086d11226 0x3be0ac85db194a) (w 0xfca0bbcab31061 0x10c437082598902 0x15cc34984a70d36 0x247c4f3817709be))))) (q (q (q (q (w 0x22fc28f8c5082ef 0x338c4108b730fae 0x245c2a485470f22 0x244c48e80ef02ee) (w 0x142c2b086d11236 0x2114416876d01b6 0x2ccc0e08159194a 0x2bfc1d085db0ffa)) (q (w 0x2834389803317aa 0x8c49080e11246 0x6e01689150036 0x11b2011c40f0949) (w 0x13dc64e40db882a 0x117c229876907e6 0x82420c88571876 0x324c48f80db17a2))) (q (q (w 0x166c44f8819124a 0x24a42c289190036 0xb448a891b0066 0x2484369812281b7) (w 0x246c00d892901b6 0x36c263892481b7 0xb448a820910ae 0x14b206dc91b0036)) (q (w 0xa0469440e189d2 0x6d4077c0bb0172 0x14a2091cb5d00ca 0x3bc373417789d2) (w 0x2d4c1f9847d08fe 0x245c20584170ed2 0x12941fa812302ee 0x784424891f0946)))) (q (q (q (w 0x131c103887b0b7e 0x24642c3889f124a 0xb448a803301b6 0x24545fe891b0036) (w 0x215c48d801b005a 0xce48d801b0412 0x15ec08c845f0ed1 0x7d40c081df08a2)) (q (w 0x15a452d81e10796 0xb448a820710f6 0x2ff448d801b0066 0xb448a891b0036) (w 0x246c00d8201113e 0xce34e8a668037 0x2f6c06dc19b0b99 0x247c01689150036))) (q (q (w 0xb635486c88037 0x24a2077c6fb1235 0x2e9a091c01b0dea 0x173407741c181fe) (w 0xa0637c892684f7 0x1b8213dc27b0035 0x247c57c86a70cf6 0xd1e3d2880285e7)) (q (w 0x2be435382f30d89 0x249413d8281123e 0x6e00d80ef0246 0x3082077c7150701) (w 0x132426786a717ca 0x11fc037412395f2 0xa060b3856c84f7 0xbce01380d90459)))))) (q (q (q (q (q (w 0x250a1c2c4170a79 0x38a1c3c8a10b36 0x4fc28683190186 0x68c2b6826f0562) (w 0x29041ea83d7034a 0x1f7c3ea87850e62 0x5f447040c38726 0x14fc24f857e81c7)) (q (w 0xd7c4a0413f89f2 0x105c2b984a682fb 0x5fc07141a396d2 0x69622e893281c7) (w 0x1c22158c69d1281 0xf5218cc16902da 0xf521d0c35b073e 0x2aa21fdc38f06b2))) (q (q (w 0x11544f2440d899a 0x3400588e088a3 0x1b9a236c0071272 0x24c253447f8762) (w 0x1436240864e893f 0x14fe2bd80dd0ae9 0x182a2b4c3b30dc9 0xe5401945e184ae)) (q (w 0x193604c84a48c6f 0x196e2b887b70a51 0x174a236c93908d9 0x1bec50646d3898a) (w 0xafc16086e68e63 0x1ea613e82628eab 0x1ed6045808511c1 0x1ba3dbc2bf0d0d)))) (q (q (q (w 0x1ef60d881b30586 0x1efe0b085b30399 0x23523ecc0f714e9 0x13cc51183f30972) (w 0x15447a8bf70042 0x2a745298415094e 0x286c58d8a8b1586 0x22c25248098b5a)) (q (w 0x4c447a408b882e 0x2a2a40cca8b0256 0x3542bf482b8a6a 0x105c50d88f50a72) (w 0x2acc5458b1b1056 0x15e22bfca1b1636 0x117c47a883196c6 0x20ac20b8a1b0afe))) (q (q (w 0x1a522bfcb1b1516 0x34945b6482b85fe 0x115c5ae857a9093 0x102c47a8a2507e6) (w 0x13e42fa8ac3082e 0x2a2c50d857f09e6 0x1a4447a44579636 0x286c54584a108be)) (q (w 0x2b0c22b85f71636 0x15fc27984f91636 0x115e46a8a8b1436 0xcf242bc7410f39) (w 0x1a6c1a6869315de 0xb5244fc6c50d9a 0xedc11f82bf04c6 0x14d4179853c91b7))))) (q (q (q (q (w 0x10542ee86111223 0x2c74545845711a2 0x247658d8a1b08be 0x286c46588090af5) (w 0x115e22b88d1123a 0x202611f82e11595 0x247647a80550af5 0x247e29e84a70042)) (q (w 0xfcc58d84b91349 0x286c545857f09e6 0x248622b85ad1586 0x2484348891d0945) (w 0x286c2bf84f91636 0x102c48f491d9516 0x15fc27c8b1b123a 0x2cd248eca1b1516))) (q (q (w 0x1b344d3491f8782 0x1d9c19d834d06ae 0x253417f86991036 0x285459384df123e) (w 0x2ca407b84f911ea 0x2b0421a853d1032 0x102c4888ba11576 0x2b0c279845307e6)) (q (w 0x115c2d68b1b08be 0x2c745458a1b0afe 0x117c47a8691123a 0x15fc27c8b1b123a) (w 0x136222bca8b1436 0xd4c598457f88f6 0x23d61c988198dda 0x8c248ec3531719)))) (q (q (q (w 0x2b8425240d781ae 0x247e32c86da8463 0x2472490ca6b07a9 0x2c0c490491d8dda) (w 0xf2422b49218dda 0x184413e825e9247 0x105429e425f8c12 0x24a64918918924b)) (q (w 0xf5a4f2c2ff0671 0x246a4f3c39303fa 0x24a649189290b4e 0x2062409c18f1025) (w 0x248c48d49f185fe 0x27f621a86cc9237 0x1922507c0590af5 0x115a50ac6531786))) (q (q (w 0x9429e41db83b6 0x246c2d585a912ce 0x13e450788e89437 0x76c2d489671252) (w 0x14e450d891b0b56 0x246c2d485ab12ce 0x21e20edc45703ba 0x184250dc8850252)) (q (w 0x24422b4a25882a 0x7760ee84568123 0x2032048c09103b5 0x24a4048818d027e) (w 0x2460ee845703b6 0x32c40a884f301e9 0x4fe1a6835310f2 0x8f409f82011649))))))) (q (q (q (q (q (q (w 0x4fe47088e50fc6 0x5520edcb25160d 0xd4c441853d003e 0x229410081db069a) (w 0x4fc0d18b07128e 0xf0c1e3891b0b56 0x77c0c7818102b2 0x7e22b80911252)) (q (w 0x1b2428a832d01e9 0xd3453c877502a2 0x24c449481df0302 0x115c1e3891b0b52) (w 0x2a344538201164a 0x5640c0801f1262 0x115c0ef83c70786 0x24448d85a91252))) (q (q (w 0x16a44918916803f 0x63c2bd413f9236 0x4b43b481a388be 0x115c00f813f122a) (w 0x246c2d589291246 0x63454481de803f 0x24a422b8091003e 0x24620a825e803f)) (q (w 0x76e00f81d508ad 0x1a5a0eec5db0d25 0xbfc34b425f95be 0x115c0eb801e8ed3) (w 0x17bc69789aa803f 0x1b344e044578bda 0x2bea3bac34d06ae 0x23e2406c3e10bca)))) (q (q (q (w 0x295429c84f316b2 0xe1429c84f9150e 0x7e0ed8929003e 0x2e220edc4330a79) (w 0xdba00fc01f1246 0x246e36482870646 0x4fa491caff0d31 0x12a4202401f803e)) (q (w 0x101617f8b14827f 0x2d02414c8290db5 0x31bc2bc440f881e 0x290630e860a9253) (w 0x2e1a52dc4a91769 0x175452c801f0986 0x174400f4a59803e 0x23d617f88f494d7))) (q (q (w 0xf0c5308b81020a 0x83c45481e1078e 0x28f41098b830b5e 0x265252cca59003e) (w 0x10cc2104a618bb6 0x29d62ed86948843 0x194a543c6270d05 0x14b223ec64b08fa)) (q (w 0x57c4524a8b8222 0x22d2546c947118a 0x2a564ab88d502be 0x2e9a54ec6650c95) (w 0x2d143a34aa98222 0x1c1c3a94aaf872a 0x1c47242918522 0x2ade00689510016))))) (q (q (q (q (w 0x233c003800b0ef1 0x1af255dc8cf001a 0x120433b48299052 0x107233bc6850d12) (w 0x19b4404441d8b86 0xa54334864a9583 0x1abe37386ae9587 0x2b1e2c285871171)) (q (w 0x14f420f83eb09fd 0x2b7e57c868895a7 0x228a06fc0df0619 0x1a12186c94d0b0e) (w 0x11142484ae18cc2 0xfd462f87c895d7 0x166c4cd47c98ad6 0x382563cac71152))) (q (q (w 0x176c49d47b98f72 0x111c21f84e095db 0x13865638ad4888f 0x2b1e29c8bef0265) (w 0x2b5626584d107e5 0x2c1617282e11575 0x15ea583c2951539 0x2c362318b098312)) (q (w 0x53a58ac3ef09b1 0x289c2fb4b1b806e 0x198461a8b22944f 0x2c9e30e8684963b) (w 0x2f72594c66d0dcd 0x2cc63368b29057e 0x119c00281970af1 0x180c16a8059013a)))) (q (q (q (w 0xebc15d8a9d15ae 0x1b9c15f8685076a 0x1a9c40485110992 0x19b445f86e115f2) (w 0x1e9424a4a9d919e 0x2b5e2d88445141a 0xfd42748911118d 0x12442b882d500c2)) (q (w 0x2b5c3d287cb00e2 0x16c40b38445141a 0x2e94464819908ca 0x1a9c54c8a9d11a6) (w 0x2be426486e10a22 0x226416182bb0952 0x23141d788c3076a 0x19b437382bf117e))) (q (q (w 0x55c43a4061919e 0xc460803d06a6 0x14fc07a8197078a 0xd3411f82450af6) (w 0xf542e485871192 0x1d1c50687850fb6 0x8842bf86fb07de 0x18400f88cb09b2)) (q (w 0xebc1c684a9117e 0xed444c885103fa 0x1863368b310dce 0x289c46385490689) (w 0x1b8446b8acb0d36 0x233c25c84a91842 0x184c26188cb003e 0x30c5cb44658d0a)))))) (q (q (q (q (q (w 0x30e2c381670b92 0x130c46586fb08c9 0x8fc42881fd00c2 0x1b9c1da8899057e) (w 0x30a030c66d1662 0x1bec10088cd1176 0x15e402e81968187 0x21d45a984658aea)) (q (w 0xd142a4855b118e 0x1a6c46b86850c26 0x232461086e10a22 0xfcc10086fb0186) (w 0x1354266801f1196 0xafc461889900c2 0x2cc437383af076a 0x18633688cf0952))) (q (q (w 0x30e35483ab0dc5 0x1b121d5cadd0d31 0x18a457a48bf8d52 0x2a761d8821e944f) (w 0x2b2e36786e506da 0x231a345c68b0d29 0x152c68d84df0a6a 0xfcc5028abd0862)) (q (w 0x182c33584a911a2 0x1bec10386850d12 0x21d452b801f1196 0x9e41b6827f0bba) (w 0xa1c366869b0d4e 0x2e3c55d86290ea2 0x2af43454af5919e 0x182c46088d105fe)))) (q (q (q (w 0x1b342ee827906ce 0x230c34d86290ea2 0x16ec00f86fb15ea 0x1a9c1434367850e) (w 0x232c4678a570b77 0xc8c372436786ce 0x1b8a57ac6a90d17 0x2bd43644b318cc2)) (q (w 0xd9c55d8b358d52 0x2d0635486e086cf 0xfca5a1c4450add 0x1fa42fd4b4589a6) (w 0x333c002841e8fd3 0x16144644b4b89fe 0x2d66312860a969b 0x1a1a52ec54f14b9))) (q (q (w 0x23c2514b6380c2 0x9141de4b69898a 0x1bec52543bb8776 0x1bec1a98c40877b) (w 0x1fac3774a4b840e 0x153c43f47eb8bb6 0x10d43194b6d92b2 0x15242a7888896e7)) (q (w 0x22542a589a69703 0x156c43a4b819702 0x37e19080de9707 0xc861f583ef09b5) (w 0x2fea5c2ca310db5 0x13fa5c3c5350866 0x66c2514b898a22 0x2ebe0f18c56971b))))) (q (q (q (q (w 0x2ed62f985ef0d89 0x287442882091195 0x2f0e33386e6943b 0x14325e3c28b0c9d) (w 0x3ac0ab450d88f6 0x1ab635683f297a3 0x53c19181d9035d 0x23820ecc0eb17a2)) (q (w 0x296208cc119023a 0xb044074a598a32 0x9ee029827a901f 0x344a08cc11f0231) (w 0x16cc60b411f8dea 0x2f6625f8a8697a3 0x2a2a571c6f115c5 0x16bc0704a8b8b6e))) (q (q (w 0x2b061238ac081c3 0x2ee2423c5ed108d 0x16c44804bb98b62 0x2dfe2d98b7e9203) (w 0x285a5edc5b91865 0xfb46504a178b66 0x2fde2db8d0697cf 0xe825fcc1e31891)) (q (w 0x16dc0d643a18de2 0x1cc62d68730835b 0x1392406c22b1019 0xf7422744e587e2) (w 0x2ff62d88c14889f 0x23d2148c2270521 0x82c0ec48f583f2 0x82e3788b9483b3)))) (q (q (q (w 0x196a574c6f515d1 0x179c500465b8b5e 0xd1637b83449403 0x310a47ec5b911f9) (w 0x1be45db4b958df2 0x4d40028136976f 0x4de2d48c26826b 0x20220bbc5af02ed)) (q (w 0x16c45cd45a9848e 0x2e6e37a8bba9013 0x202557c6f5155d 0x2ada040c7030e36) (w 0x140cb471b92a2 0xe945744ab78006 0x17f2608c95b1777 0x18143d44c158bb6))) (q (q (w 0xaf415147a98056 0x1a1260bc64500be 0x1bfa60cc5ef0be2 0x10f432d4c1f80be) (w 0x18ca32dc4a307ea 0xa7a2e1c60b0b86 0xa7e325864900be 0x18ce04b80930ef1)) (q (w 0x309e325847d0cf1 0x1c005800d0fe9 0x10743084c33936e 0x30d634e898a883b) (w 0x2d8a61cc4450c7d 0x144429c4b638cda 0x310e06a81329877 0x3302622c4e90d25))))))))) (q (q (q (q (q (q (q (q (w 0x26ea357c66d0d5e 0x8ca624c9b70d3a 0x17b4003800b001a 0x314e006822c8bdb) (w 0x273262bc5110d65 0xaa462e4c5f8d3a 0x1dde3a1877698df 0x1c2260ec0971839)) (q (w 0x15ea0adc15d02b6 0x2af434a415d8316 0x31de57f86948317 0x31ee61382c10c95) (w 0x2b8a518ca3115c5 0x231241cc6f11072 0x11745ff4c7d87fa 0xbfc5c2869497ff))) (q (q (w 0x17525c2c6f5072a 0xf2443d4c7f83c2 0x14640968a1a990b 0x2c0068878825b) (w 0x286e4468007111a 0xe0a5d1cba30dc9 0x15d40ac84df04be 0x1c3fb425f8af6)) (q (w 0x324e4d7800d0016 0x325e0068007045d 0x34005800711d1 0x57c4544c9d92de) (w 0x32860e68a17193f 0x327a651c61d18d5 0x3fc4424c9f82e2 0x1bdc5014ca98222)))) (q (q (q (w 0x340038a509957 0x1bdc5024cad8016 0x59c0b88898995f 0x16c42d988c49963) (w 0x32de0b088a29967 0x32a443e81011261 0x7ac0f788629973 0x32b64cf8cac83d7)) (q (w 0x2c00680070fa5 0x131c3444cbd9356 0x2b462dc8ad09983 0x2eba661c1110679) (w 0x7b41ea4cc582be 0x1241494cc786a6 0x8da664c37d06fe 0xc6e2f5826b0636))) (q (q (w 0x332e08d8125045d 0x33561de86a91555 0x2aba66bc5d91889 0x13a43b44ce585fe) (w 0x33a6372898a8ed3 0x2f4a678c2130ba1 0x33de4638a5f02be 0x12541fe84451379)) (q (w 0x9fc17749bd892e 0x340637c89ca99ff 0x125a620c3551881 0x32e45e74d0587fa) (w 0x1bd436f4bcf9262 0x34262c987909a0f 0x1e4a61ec39f1879 0x194a689c5970b26))))) (q (q (q (q (w 0x155c5394d1f88c6 0x34262cb8d0894e7 0x952606c25b1819 0x279400c8cc9046a) (w 0x1dac53189fb05fe 0x34a600c82549a4b 0x14fa695c8010c75 0x117c1794d2d88ba)) (q (w 0x34ce22e8bf29a63 0x128a244c8410911 0x1bf269ac08508be 0x18743634d3782da) (w 0x2d6612b8b588d8f 0x33923a0c74119a5 0x334e14589310b5a 0x2f8c22e82d31719))) (q (q (w 0x2e364c08a5f147a 0x1742672c6130c15 0x1bd453c8bcb9796 0x34ee1b586c89a73) (w 0xa1c69c4d3d9a72 0xbfc1be876b0ef6 0x23b269cc931072a 0x331c4428d391a7a)) (q (w 0xbfc1be876b0ef6 0x34e649883950dea 0xbfc69c8b8d155d 0x231c4988cd312fa) (w 0x2e364c282950516 0x2a9c59382bd0ced 0x1a1a33bc5f5130e 0x3bc3a34cd389aa)))) (q (q (q (w 0x16b40fa8a2081df 0xf540e187469a73 0xe5437a8a7913f6 0x300451e41c39262) (w 0x176c557863f0d32 0x1dbc56e87711002 0x1dc6145839506fa 0x2a9c33b82c90c15)) (q (w 0x18d436887711306 0x1c54387877b0386 0xbfc1be876f0ed6 0xa2c5c686350bba) (w 0x231c4a483951262 0xb2627886988387 0x349233bc76713c9 0x124383874d0ea6))) (q (q (w 0xdf41bf8019020e 0x298c3b5833913f6 0x1164327476f85fe 0x19dc41e47718cc6) (w 0x20a436d8b850bf2 0x1b444c48a79186a 0x19de49883950dea 0x71e4fd81c706fd)) (q (w 0x1bd4531876b13f2 0x18ba414c2ff072a 0x1b141438d1717ca 0x1b6c0f0869b0bae) (w 0x20a43bd883707aa 0x1b444c08d3912fa 0x260632a83950dea 0x27e452f845d1479)))))) (q (q (q (q (q (w 0x1b2434d86db106e 0x195433b8981069a 0x260c2ef864b0ca6 0x231c1ca86f51262) (w 0x2f4c0de8bec8cef 0x7c442f86d314be 0x25f43bd83d503c2 0x23ac4ae8d390ede)) (q (w 0xbfc46383950dea 0x2a9c366476f9262 0x1dbc4c0c34d14f2 0x19de4c286770bea) (w 0x1742369c6d310bd 0x2f2c4be476f83c2 0x1bd44148d390ef6 0x1ebc2784829872a))) (q (q (w 0x1a5434c87430d46 0x2bfc146816902e2 0x1bd45ea8aaf17a6 0x2d444c34aa7872a) (w 0x2a9c00f8a5f170b 0x176c4148351069e 0x231c475897f1306 0xf52414c93105fe)) (q (w 0x2f4c5f6877b037a 0x1dac0e34aa793f2 0x1b4a0e3c2ff14c6 0x1dec1ea81e103e2) (w 0x25f45538a5f038e 0x231c1ca86f51a72 0x17d44c0893105fe 0x25240e186771052)))) (q (q (q (w 0x7d42e8897c8387 0x5c45e941c783c2 0x19de463897b147a 0x1bf20e1c3c90385) (w 0xa2c16a46d3821a 0x1c44c0c24d1053 0x1dac0e7833706fa 0xcde3bd873314c6)) (q (w 0x16b40b885850ec5 0xed44764a3d8de6 0x18845704b8d8766 0x30d603888289797) (w 0x1c12692c5090d49 0x11437e4d3d8e96 0x285c5f48107021a 0x261a69fc17113be))) (q (q (w 0x1b9c16088ed05ca 0x31044c48ce90d52 0x262c00f897d0df6 0x33a61c682d71262) (w 0x33a46a0c2190ba1 0x350e6a0801e99d3 0x351637d8d4112f9 0x350c16b8ce913b6)) (q (w 0xd343648a7899d3 0x29e649882ff154e 0x29e437c82871311 0x337253cc6e5171a) (w 0x2f545e98aff02b2 0x29e434d8d450cee 0x252449882ff118e 0x19de0e1898b1a86))))) (q (q (q (q (w 0xd4416a824d0671 0x2fa438280710516 0x1c4c0b88d3f142e 0x29e63a38767141a) (w 0x2034126835113c9 0xa2c038804505aa 0x2fa40e68107021a 0x25ec2bc815918a2)) (q (w 0x1a5434b84df14f2 0x1d1c57f87130ece 0x25fc4ae8bd5141a 0x1a6c6a282ff11d6) (w 0xe341c8838f0dca 0x25246a18ce90cee 0x231c0e1898b1262 0x33dc5c2801e8cef))) (q (q (w 0x57c1bf876d17aa 0xe4c49882ff118e 0x257626a85d691d7 0x259c5ed885f043a) (w 0x1bec4be898716a2 0xdfc3b9871311d6 0x19dc453839302be 0x252449882ff118e)) (q (w 0x24c417f89488cef 0xb5c59783d091d7 0x22141a988c71972 0xcdc6634a799262) (w 0x24c465c881906a6 0xc740a04337910a 0xb6c0508077101a 0x86c34b869910be)))) (q (q (q (w 0xa9c2bc85d109be 0x5640b4816d12f6 0x72c4ef837d07a2 0x1c4c3b68aff0ef6) (w 0x1d943b08a630e52 0x1bec19d8ba712fa 0x20641a98a79066e 0x221449888c71972)) (q (w 0x57c4828cc48143 0x32e440c80a1114e 0x2864988885118e 0x15e40a0c69b197d) (w 0x5c457f897b0dca 0x27ec5e7876102b2 0x32e44c582d7123a 0x24c44428353118e))) (q (q (w 0x2f3a18ec0a1071a 0x96c16a433798c6 0x176c038828b1306 0x26140e48383145e) (w 0x117c22e8159030a 0x25ec52f85790aea 0x137c19b88c713be 0x1b9434d86950d2e)) (q (w 0x1db457f89df12f6 0x27ec3b287610e26 0xe341c988a7063a 0x221465c83530142) (w 0x262c49889490cee 0x71c47588c70386 0x2c8a050c3c9118e 0xbfc5e941c38d36))))))) (q (q (q (q (q (q (w 0x17fc214861a8393 0x28448b431d8bfa 0xcde0b48d368143 0x41c36943d18e0a) (w 0x186e33583f28853 0x1a6233bc6a70bed 0x92c369c6951a4a 0x1c1438587871046)) (q (w 0x92c35086948e53 0x1a1a40cc7e5046e 0x83c2e8485f8cc2 0x241626a8c3e91d7) (w 0x1a2248eccb9118d 0x1bec69c4a2f8986 0x194c02d857a94f3 0x1d143e0855e954f))) (q (q (w 0xae4160864e8abf 0x1a243378d0a8e8b 0x13345a2466f8d0e 0x245a337c66f0f83) (w 0x1b8a597c0a1078a 0x1a625a2c3270646 0x33ac6104b858bb6 0x2d1e2698b46971b)) (q (w 0x197a5e7cc6d0cbd 0x1334610447388e6 0x318e1a686cc987f 0x176c5ea87fd0c7d) (w 0x32fe10e85d498db 0x295a662c4d50b99 0x297a66ec6e10d4e 0x8742e84ce9878e)))) (q (q (q (w 0x342e1aa88a099ef 0x34964e785851331 0x183a69bc07b0359 0x1cac0bd4d3987ea) (w 0x18a449f417b8e06 0xb6c1ec472b88da 0x20ca6a1c3511a7f 0xe9a5e6c111179a)) (q (w 0x1dde18983a78eee 0x1c126a2c5850db9 0x1fc0bd4d47869e 0x18b43664d4980fa) (w 0xafc593462d87e6 0x13a45bf4d4b858a 0x10e621c803c9a9b 0x2b326a7c6250c1d))) (q (q (w 0x161462c4d5180f6 0x18a4175868898b3 0x5f443e4d53898e 0x41443a417d9606) (w 0x325a581c5191972 0x1aa469d4c978016 0x1f2c28f856c9a77 0x35561fa81768a3f)) (q (w 0x2e5c506851f18a1 0x21bc1aa88588a3f 0x3566231864e9aaf 0x346068851501e9) (w 0x273207acb4d11b1 0x265a5a6c8b5074a 0x20126adc8b502c2 0x16543c94d5d8dfa))))) (q (q (q (q (w 0x1bec4be45958b32 0x147e0b8851e8b33 0x1aea4bec17118a1 0x28826afc5eb0bce) (w 0x288646b88c106aa 0x24ca6b0c61d0d99 0x1e224bdc97b0222 0x1c4c3df4d6382d6)) (q (w 0x1b7423b8c829acb 0xdac2f646d98db2 0x2a5c237856e9907 0x359e2c18bd51406) (w 0x344a6b4c0690369 0x5c44954d6b987a 0x35be03581b09adb 0x6ca6b4c3b51ad1))) (q (q (w 0x34726b8c0eb0766 0x1c8c08b436586ca 0x1c8e0758150822f 0xf761ed83dd15a1) (w 0x15b268ec0650171 0x213a03cc56f00f2 0x1b026b9c2010412 0x35d637d83550a92)) (q (w 0x1c1a2ffc3fd0bfd 0x342c45b4d77808a 0x24bc1aa89769a17 0x11b41aa8c329af3) (w 0x35f607681569af7 0x2c003800d0fc5 0xed41d9871a9aff 0xdac1b6890c9b03)))) (q (q (q (w 0x1c00687e09b07 0x13a434c4d858016 0x258c38f4d8785fe 0xb1a38fc9031362) (w 0xb0c0d84d8980d2 0x20f436e4d8b8772 0x5cc0ba8706907b 0x36361b685ec82eb)) (q (w 0x15f2316c4e50c59 0x138c3c4457d89be 0x2ee62c38bb89b1f 0x36460b7844b0ae1) (w 0xa0c15cc2b9192d 0x25545dc88a29b27 0x256c50b88d89773 0x216c0af884e9b2b))) (q (q (w 0x366610388929b2f 0x366e0fa820710e9 0x34005800711e1 0x36164d98d849b3b) (w 0x21d26cec9911b39 0x2132102c1f3040a 0x7be102885103de 0xa7a102c45d1429)) (q (w 0x29c44ef429f8cc2 0x36544cd4d9f81c2 0x256c0b8899a9b2b 0x19e03381b69b43) (w 0x294a505c4611415 0x2dcc6178b491a62 0x105422b8d2f1412 0x314a22bc5c30bea)))))) (q (q (q (q (q (w 0x2bca2e1c00b000e 0x19c468a4a0993f2 0x19c637286e70d62 0x1ac2186c30d1295) (w 0x5844a546b19876 0x277c4544af39146 0x8bc3294c3b977a 0x34564578d7e98a7)) (q (w 0x152e43f854b1291 0x18ca068c32d01a1 0x48409640998132 0xc6e112831a825b) (w 0x3602196c3311605 0x16d468246338762 0x2bae2d88aea9607 0x29ca682c5b31b21))) (q (q (w 0xfb468b45ab8b56 0x1abe12286ae87db 0x31ba539c22718b9 0x17a463c4c5d844e) (w 0x2aa62db8aa898df 0x17423a0c5e90e81 0x17a45e74c79842e 0x16b62d68762979f)) (q (w 0xbd22d7c5af1379 0x91c33742f58452 0x1d8e3798c588cdf 0x1cf23dcc5a70f71) (w 0x1bdc2d5473d8b72 0x26f63798d448b57 0x31025a1c5b11685 0xba43374c418df2)))) (q (q (q (w 0x169e2d387628cdf 0x1e23b1c3b51651 0x12bc58140798b62 0x2c561f58b1498b3) (w 0xdf268bc2bd192d 0x31f44684d31855a 0x351651a8b0298fb 0x35fe45881671325)) (q (w 0x25264a485491299 0x31d25c8c0011721 0xb342514d8187ea 0x9f422b42cd9a32) (w 0x9f66978a25124a 0xe6c22bc15f06fd 0x261c2a489a49a33 0x25244ac4d2f9396))) (q (q (w 0x32c464f88c89293 0x368e1178c269b23 0x224a095c12b151d 0x81c43f4da586be) (w 0x36a61e388d49b4f 0x102e2058a5507e5 0x347a2e2c0850b89 0xf1400d4a558536)) (q (w 0x36ae10b81ae9a3f 0x36b610081f51131 0x23426d7c1f51189 0x7d43bc4db183ea) (w 0x8dc0098d769b67 0x8a411586989aef 0x27de02f89f69b6b 0x14e25c2c4e91709))))) (q (q (q (q (w 0xd7469f4ad395a6 0x2c6415d86ae9a7f 0x10f45f8429f853e 0x2cec35886e097e3) (w 0x27e43bd8b209b6f 0x18ac01c843a9643 0x10ee1ae82dc8073 0xeda315c3c5053d)) (q (w 0x81c4264db98646 0x8043f14dbb8412 0x363e2768d8e8fc7 0x235269ac4c71a69) (w 0x2cba6dec01f16a2 0x33a41e38dbd0b6e 0x301c3734ce9877e 0x7c52b83f31092))) (q (q (w 0x16de2db88d49093 0x32cc46485b912d1 0x36f60d386e49967 0x33a667481310709) (w 0x233e46785b912dd 0x2ac667483c51561 0x33a646a85b912e9 0x228a558c3c71561)) (q (w 0x116c2bd4c119822 0x1de42dc88e89b7f 0x265c2d988d48b73 0x37062e6801e8b67) (w 0x15ea2dbc5b7130d 0x2ac43f04dc3832a 0x15d26e2c5b70256 0x66c2798b6f96de)))) (q (q (q (w 0x16ca6e3c01f0b9a 0xb143384dc59b8a 0x13cc6488675048a 0xed40334671974a) (w 0x87c079800b0312 0x19e004826119ea 0x66a079ccef0ce1 0x7c5ae86719366)) (q (w 0x16dc559857b09e6 0x15d233acdc508be 0x13cc5fd4b5d88b6 0x19d633a8ce899df) (w 0x16ca6e2c513029d 0x16d44bb46758cea 0x17c434149899312 0x63c6df4dc98bde))) (q (q (w 0x370e22d8dc29b97 0x28926e6ccef15f1 0x105437489110466 0x2e92374c4a500b2) (w 0x16c448c4b5d96ba 0x118c2ba45b1922a 0x4ac2dc8919974a 0x233c65983f309e6)) (q (w 0x130c26784c914be 0x2ac66e08ab1003e 0x19d26e7c4f30335 0x2c0233ac3c71562) (w 0x2b9c36d4ab18dda 0x313c5d24ae78dda 0x3ce079801e9603 0x15e448c80d50b71)))))))) (q (q (q (q (q (q (w 0x2be42798bef0a72 0x233c52f801f0992 0x301c5e3825e8b73 0x288a12fc01f08f6) (w 0x20441f9881b0fb2 0x97e34e82ff04be 0x16e66e085b919d1 0x3702079caf901e5)) (q (w 0x19c23ecc5b916de 0x370426187d909e6 0x16da3ecc5b9003e 0x7c6e087d90986) (w 0x130c2d945b78b72 0x16dc659801f1b82 0xcb6196891c8b67 0x15ec2dbc1d50b65))) (q (q (w 0x317c5a68a668b73 0x7c2d9820f03c2 0x233e33a893e8fb3 0x299a2d8c3c90b61) (w 0x312445783a503f2 0x92c673491d9376 0x14e40e9857894bf 0x16d44bc4a678b66)) (q (w 0x84c0be8ba896df 0x16cc33a801f03c2 0x313e1e485b2978f 0x16ca659c23b1b45) (w 0x19d40508ce98786 0x75c29e4da394b2 0x16ca6e8c5b30822 0x317c36e45b18b62)))) (q (q (q (w 0x32ca6e9c9cd169a 0x2dbc4c54cb38466 0x229c2da88a496df 0x37562028946914f) (w 0x19d449885b5125d 0x220c2da88849263 0x16cc20b8a3a910b 0x375e1fa8cce9477)) (q (w 0x16d408288f5128d 0x376649886750142 0x376e45388850786 0x7a6eec7d10b65) (w 0xb226efc5b319e2 0x1c243bd87b31082 0x5941ea895f11de 0xe4c07d810302ce))) (q (q (w 0x1bb417f88f5164a 0xdbc36642c994b2 0x303c604861d0d56 0x246c5f286ea91eb) (w 0x370433a8af90d4e 0x176c164495f803e 0x27144df88b512ae 0x16c42618675127e)) (q (w 0x16cc10781e11b82 0x59c59242c9803e 0x21fc443887d10e6 0x9f42818ce90592) (w 0x5f42d884c30bba 0x83c0f086751bbe 0x19c400f8dc10b66 0x7c2d88dc10986))))) (q (q (q (q (w 0xb266d1801f0ba2 0x19d42ee83c90121 0x19c62d88a3b0b66 0x14442d98b710a71) (w 0x130c25e867116f2 0xb2400f8bb50336 0xb266d18dc10b62 0x19c657c84f31601)) (q (w 0x28ee00f82c91b82 0x29407d810300e9 0x9b416d82751242 0x1e443c987f90c32) (w 0x15742aa86bd0b3e 0x1c743ec8c5f1ba6 0x1dfc3c08a8113d2 0x2d344498bc70efa))) (q (q (w 0x240c4b189b1116a 0x28ec4ba893f1396 0x83c0f084a90dda 0x19d42d9821302fa) (w 0x1d600f8dc10bea 0x85403a867110d9 0x7c2d982c91b82 0x7c2678dcc80eb)) (q (w 0x167c24440a59b82 0x15742aa8bbb0ef6 0x1f6462f8bc70bb6 0x26c445a8893137e) (w 0x1d405289cb12c6 0x78428c82c90ac2 0x16cc109817d041e 0x271203ac675003e)))) (q (q (q (w 0xb246e080750ce2 0xf246354075803e 0x1ebc67385db1356 0x1dec2ae83e71082) (w 0x2f1c48e859d0b3e 0x3124457888d1776 0x17bc4b089b7135e 0x177403a82430bc6)) (q (w 0x784107821302fa 0x15842d98675003e 0x1d653585190592 0x2be453584f314cd) (w 0x7c03a89bb139a 0x14d203ac2c91b82 0x13cc07940a58862 0x7c03a8a6d1602))) (q (q (w 0xb2203ac2c91b82 0x130c4d980751b8e 0x1d66e0801f00ea 0x348426d88f507e5) (w 0x2fec29c81d30aee 0x2ed46e38dc10cea 0x16cc2e882151bbe 0x16e42e840f3803e)) (q (w 0x13cc5da83f308f6 0x17746e083ed01e6 0x3ce00f80750592 0x9b600f8b710b65) (w 0xdbc6ee862f0d99 0xcac1db823f0476 0x372c0c886e70dc2 0x2dac634857b0902)))))) (q (q (q (q (q (w 0xc8427c826d1446 0x854079895f1602 0x371c6ef85d1041e 0x19d400f8075176a) (w 0x1d61648dc10b66 0x376a079c9b307e5 0x7c2e8820f0426 0x24fa136c0750b66)) (q (w 0x370400f84c306aa 0xf0c4ab42758cea 0x16cc5508275080a 0x272c03a8987090e) (w 0x9b42618675127e 0x255a202c01f1b82 0x146c2bc82ff0322 0x301413a869b0a22))) (q (q (w 0x272c49f80f3080a 0xb242d98675130e 0x12f426184b700ea 0x6466e0801f04da) (w 0x255c5a6810513e1 0x78433a893f1126 0x28400f85b3041e 0x9b6261867500ea)) (q (w 0xe5455881e114d5 0x2dbc4a3810506a6 0x2842da8931110a 0x7a13ac67500ea) (w 0x29ac13a8dc104da 0x229a136c5b30786 0xb2610782759bb2 0x1d4442801f0b66)))) (q (q (q (w 0x31a203ac01f0ba2 0x370425b84c3097a 0x64600f819114da 0x9b40c88ce900e9) (w 0x1d41098a6a80eb 0x375203ac5b3003e 0x2844c485b506ae 0x64633a893116de)) (q (w 0x37442db8b8b07e5 0x97a136c4f300ea 0x370453384f309be 0x2be446789cb00ea) (w 0x6442d88a6709e6 0x19d40be801f1b82 0xadc09e80a684bf 0x17e4637833d05b2))) (q (q (w 0x1e1c3d68ce70496 0x1c7423c8a850d7a 0x1574531884113d2 0x1e046088ae70aaa) (w 0x1a74019877b0efe 0x216c45183a51752 0x2564495894f128a 0x370425486ed04be)) (q (w 0x16c42b080750c6a 0x19d40be81910a32 0x16cc10a820f03c2 0x2be462f40a7803e) (w 0x210426f84f30d2e 0xf540ac877b0af2 0x256c1c982ff164a 0x29c4e789431172))))) (q (q (q (q (w 0x7c37681e1041e 0x6442d88dc10b66 0x7c2e8867502fa 0x1e4c0b28708814f) (w 0x11e407d810315ee 0x2ac445785550aba 0x83c6448ae915ce 0x178c2d9801f03c2)) (q (w 0xbfc1ca896111ee 0x25442e886751272 0x29c4db89bb1892 0x29e33a801f02fa) (w 0x21040ac8c4b1021 0xf54439877b15ee 0xe542e881e1041e 0x16cc00f86ed02fa))) (q (q (w 0x19d443e82ff112a 0x16c4053889710fe 0xeec2798848814f 0xfb41078a6704da) (w 0x7c6e085b30ba2 0x3ec16485d081f7 0x3ec442801f0b66 0xf0c2d880a7176a)) (q (w 0xa6456c40a78b66 0x177c50a86530c92 0x75c29e84150936 0x130c03a85b3189e) (w 0x284053801f1b82 0x3ee535867514b2 0x32cc04a84191621 0x30dc2ef81a30a7e)))) (q (q (q (w 0x1d42d980fb08ba 0x7c05384c3096e 0x16cc6788ce91b82 0x12043244075803e) (w 0x15ec2798b6a812b 0x29ac0ea81d714ce 0x7c03a8a6d0b66 0x7c47585b280eb)) (q (w 0x1d413a8884814f 0x16c405385b30786 0x1d600f85b319e2 0x16cc37683c9005d) (w 0x7c03a84bd096e 0x8429e401f9b82 0x79c427402f804a 0x5c42b6407583e2))) (q (q (w 0x1ec43840a7803e 0x277c3e280a681f7 0x22240f588ca8207 0x36bc4b5413d83de) (w 0x68e0fa89a28323 0x7ae4b5820910b9 0x234a0f7c1f51191 0x79c45441a38346)) (w 0x7b4439425f9192 0x331c07f89d884db 0x80c4314275803e 0x14ccdbb1112))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(13,1425502),(15,95),(17,936862535436583047),(22,139104932528309),(23,14429577351),(25,4612231002364838346784),(28,596751179678757247349001887889),(29,13208413748962376736809),(32,136904768299161),(48,9335137983717805637662),(51,2821383227403813891547887805335717634467037323),(58,85771570913311),(60,7017961338679986557122570189225990),(64,193138594659002634868287946758),(69,968388282986668167),(72,69823804979453883109982342),(74,1058470171273437386),(76,932341339932188702),(80,117660227911766),(82,118211594559689),(83,12765561280206010277919),(97,1139547610761617589),(98,11437508292489815449622),(104,134700644655253),(107,98416425255046),(109,125359426797775),(111,134704335896755),(112,1540281106246066198),(113,6715331001493094449206),(115,64383048328715367900954771),(116,136904701190297),(119,4722789854223926640666),(121,131955624083656),(122,9298140884736309698590),(125,9297807599670978142223),(129,27808651527885493341773846),(139,118477903405421912725274630),(140,716156463526002742),(143,1441220604195110944),(145,9335174030110702182609),(149,120410953146515),(150,968361341193633816),(154,963870386419859607),(155,12618009843415447429145),(158,1008893188151312417),(159,113808983597131),(160,203426094538802),(161,1121523315976560841),(173,123615100178952994481725446),(174,120410080764061),(186,122407096840672632358789126),(187,1540281106246066246),(189,1825580289944514897476308764278790),(190,136351656902713),(197,111834272102212214442049566),(200,1008919576832491553),(204,981886983952629915),(205,1026944424327389391),(208,6937391252185562137352696987500616),(209,1053965468711075873),(210,8670902071378999722038),(214,10551929453568162258958),(224,232749654376493142173167067150),(225,139104396075125),(227,117653515804703),(228,4722789854223926747162),(236,6678437513345541177480),(237,128107534688406),(238,1666395640982986834),(245,1008919575892967457),(247,981871586695659553),(258,71032730817082911062605962),(261,563016480183746616),(278,91819019944070),(279,94018043199622),(280,70730204160228680669446282),(281,124804368777350),(283,14905419600110310195234),(284,92918531571846),(285,95117554827398),(286,99515601338502),(293,194620672491619),(297,1324087979945549830),(298,1324114368224616454),(300,1067478470241165512),(302,1040455772629557383),(303,981871590655082529),(304,1139547610493149365),(305,1035927981128999046),(306,1035927981531652230),(310,702645106968354844),(314,38687840084672552508801049),(317,111611974123661),(318,9150666051479267893455),(320,104575551798932480008347677),(323,16712106153),(328,19949416044135956002979846),(329,1342130966025822218),(332,123155504037921),(334,136903493353653),(335,76473708761182573218447534),(336,1053944579064430763),(337,1053944578930204810),(344,1116992771535577142),(348,1026919682966642856),(358,584378731421040985658298343599),(366,30225064172449968842620944),(377,116009685147786),(378,2028404386284037923462673126735878),(382,119860996235419),(386,11289668611578937106450),(388,837771247731761298),(389,100067639189650),(390,8265123232005697019962),(395,1085497268139172013),(396,123615100291544634567647238),(397,1819518574713471015),(398,108816532174561988472799270),(399,2629947),(400,1080981022584717456),(406,7896026205551489114135),(411,117570471193471488694116358),(418,299616552193190518950048956448),(419,2974031),(420,118210788769875),(432,614054529363309102598229131288),(434,6752269527285920612497),(435,9335174030106943537182),(440,136351858475181),(450,118211392749703),(451,9297978754050212732982),(452,9335169523212539822280),(464,1441220608355901472),(467,2515266397298923014271456770277404),(469,231453774987314),(477,138551150198940),(478,16913268865),(488,16616688732437931716369072554770653190),(494,2914887322415409610766),(499,14794739153262386675778),(502,138555176919241),(509,11806492700365566509081),(513,13355924648406880313355),(515,12027736546106405347334),(516,616566986089566315569118585039),(517,68916852360328629752225946),(518,1139543210634641553),(519,1085481323139809415),(526,8523413693231168536710),(528,1049465171377447046),(532,117570471175457090184601610),(540,1049431081818857606),(541,299611714755715430779455815696),(547,2028466291749516073564784185065478),(550,12175256455500821782538),(551,262473514573395310948597170186),(552,1058459725644292241),(555,11584825526706189361181),(562,8080619762471717273746),(566,819754099772031030),(569,1639378441399263276),(574,129207784546474),(575,139104060137629),(585,129207314800794),(591,932356186829086859),(605,1026937277300465809),(608,3547423),(624,1135030266030686301),(626,1139547611030405333),(632,12470404365078758055954),(646,129206643695786),(655,2596388618048186549767325564010527),(656,1117021357562339383),(657,203426093482034),(658,1135043456143368222),(671,14698496147),(673,139104865886413),(677,7896044216647773003834),(678,120410080764063),(687,2434136767347830231678982132613144),(692,139104596959389),(702,120410080493651),(703,8265082710607321956496),(714,123314123386407213708361757),(716,123159664664662),(720,2028478672963555933725056765018140),(723,563013731606028348),(724,9150670557827942441133),(725,12987052816778052313120),(726,316941969902744220258676195350),(727,827014676888993628745944915982),(733,139104932765865),(737,1026919682631073959),(738,1058460275534078091),(750,1917155),(751,1884387),(752,1044962122311000233),(758,124806650757288),(763,1085492868750647503),(767,13208332681419566997542),(771,15235342503),(781,9335137999114659856584),(789,76473708761182573218447543),(790,626472924366146538417979588777),(791,1080992019110232232),(792,74962293209726508034818248),(793,1139514620849135674),(795,4612231002364771237920),(806,936862535235526815),(808,1062978719843696715),(813,4219253764885110406635521900691482),(814,1639370194860736556),(815,1639378441399271468),(823,1121528812594897041),(825,1135039063399416012),(827,76473745672688417816322255),(828,1135039063399170220),(837,139104596992181),(838,1139539913509396685),(840,118211460325511),(850,13724936103172250435636),(854,9335156008563756302517),(855,1139547061341356205),(856,1117027412192166038),(857,138554908508340),(860,940873120095347681622732800057),(867,1121530463808970936),(873,112443752373287389384572978),(876,517250467903347457704092858406200857395266),(884,69823399119559065517736070),(887,28455207006),(894,14351864145614343323654),(895,8486466158039661658246),(896,14499438098204019736582),(897,14647012050793696149510),(898,14315123789751604543522),(899,14942159955973048975366),(900,15089733908562725388294),(901,15089887040847405711394),(902,936862532081139847),(903,3449143),(904,3481959),(905,3514655),(906,3547451),(907,262473513392650549699564290058),(909,837768498281513018),(910,3481873),(911,72538648572195291275821096),(912,3186967),(913,6789217058629136621718),(915,259998239548003133278107533346),(916,503638508511075218679651362702857299361826),(917,9187527987488173162550),(919,3318043),(920,28723388447),(921,3383583),(925,139104932954325),(926,4722722284834474115089),(927,14499591230488700059682),(928,32947139636544433371283490),(929,14794739135668052885538),(930,129206173704365),(931,28992077918),(932,229255959691314),(933,3186983),(935,1751932143837470730),(936,1139547611097555113),(938,16979992749),(939,3186995),(942,3350835),(943,1085496717980852429),(945,139104395567261),(947,3547447),(948,13651113082135461191735),(949,3383611),(950,3416379),(951,1843233),(952,1085496717511073962),(954,8560325134194445836313),(955,2515266397298923009767857142906908),(956,711649014735487006),(962,3547457),(964,2028448957264014187361744988487686),(965,3187015),(966,14647165200672710262850),(967,3252579),(968,14942313105852063088706),(969,15052993570294320398402),(970,127008022642823),(971,1855553418979311648),(973,1085485721589465289),(977,2068998919981883390543564107759622),(978,3514703),(980,128106460790951),(981,3285329),(984,3318099),(986,7637771781922016583734),(987,1085497266528559277),(988,316941969902793790644660994070),(989,3514711),(990,61661120465599488792330378),(991,10551947455322220896270),(992,1085492868750647441),(993,2596457946921700691196017059119164),(994,2842911),(995,3039579),(996,492728548786953075409384194062),(997,3514715),(1000,127008022716551),(1001,1035908187906162790),(1003,112443752373287389384835154),(1005,3514721),(1006,3285353),(1008,131951194357894),(1009,5756041752418271895585),(1012,1508763056686776390),(1013,4722848424660931493926),(1014,2941275),(1018,1116972981198831736),(1019,1053922586415644778),(1022,3416427),(1024,3481963),(1028,4722848418613416312911),(1030,29922832695026112912244742),(1031,130307833077937),(1032,1666400589724663858),(1033,8265127720761850642528),(1034,4280131072690821414986),(1036,67133518578305132504567109716080394274),(1042,120410953392330),(1044,792729752825872427),(1045,1666395640378646583),(1046,3449191),(1047,1044962120431968425),(1048,120410953367699),(1049,10551929453568162258970),(1050,27808651491856696322809878),(1052,563016480183779388),(1053,4722929496601989464156),(1054,15938563409164618137660),(1055,4722762847470307696671),(1056,3383667),(1057,120410886275274),(1058,28186771550),(1059,129757607059595),(1061,38689205292378633242099729),(1066,563003285842886688),(1067,12212194965348715659298),(1071,1139543212648169648),(1084,684627416971264024),(1102,4612122917624390877215),(1103,75264192001658714507755542),(1118,114363101438023),(1119,139104932921525),(1133,38219138714800128892264596842663231622),(1134,129207314858189),(1136,819735405792378934),(1138,837749804301860922),(1140,927821796849270862),(1141,15100797085),(1142,963869287847886934),(1144,981864992377716826),(1146,75264524642109967161540760),(1148,7822338331537795268742),(1150,316940156329556390618482655263),(1152,100949254004974105169363023),(1154,132506251927697),(1156,11585118278274758623261),(1158,1135006073687965820),(1159,119861197529289),(1160,118210788909194),(1164,986403780941152395),(1165,1121530460318908568),(1167,114852675792886373519163437),(1169,229254751731762),(1170,127008023109782),(1172,1139531116543705242),(1188,9150593984536695742522),(1198,132506251952273),(1213,8043744286519219970071),(1214,38689094625413994817773590),(1216,792729751214448679),(1246,14020088509750865256508),(1256,196819561537603),(1257,196819561537571),(1258,113813011112078),(1259,2629919),(1261,576512433376854048),(1262,1117024664016846937),(1263,10551947470165694996502),(1264,708176663915671796788658708502),(1265,9335174032309725266120),(1266,1396148323836420134),(1267,11806492700365230940177),(1268,3449209),(1269,3088705),(1270,8264979067335235330075),(1271,232759326963731751916523438102),(1273,1585320401054597151),(1274,11806492700365767835677),(1275,114363102224523),(1276,27717009502),(1277,1396148323836420118),(1278,136903225057464),(1279,4722911482202540408888),(1280,2454431560583041301546289728946210),(1281,4722803383716721328160),(1282,4722803383716452892704),(1283,129207314825423),(1284,4722911475605470642232),(1285,1058459725174284427),(1286,28723642462),(1287,120406859178123),(1288,131951864815675),(1289,792347517355773034457127649312),(1291,10551947470165694996494),(1292,1121523315976626377),(1293,810742502202212376),(1294,123155906691105),(1295,1396182408629731366),(1296,614073271440088721703009779742),(1297,118211527385238),(1298,1040455773166624934),(1299,1121528812326559913),(1300,37782510797050629058805791),(1301,1139543212648366288),(1302,1139543212648317130),(1303,1085495068646301872),(1304,1670904189352116284),(1305,2892097),(1306,3481935),(1307,123155906568222),(1308,123155503915032),(1310,309514329630138465305336471574),(1311,707150362641645626),(1312,1121528813870399654),(1313,2892123),(1314,2842939),(1315,2580767),(1316,123157785616442),(1317,436900844592824345),(1318,123159933100122),(1319,1134987379708313724),(1320,1008886590141939808),(1321,1040449725382910154),(1322,1058470171944280203),(1323,132506453811412),(1325,132502963167313),(1326,316949224343168704206558650393),(1327,7505368117057443985594019069214804),(1328,1053962166485147738),(1329,3383607),(1330,316949224343213723158590046230),(1332,2629943),(1334,2072805),(1335,3449175),(1336,2810143),(1337,30225285546889652440727562),(1338,1666395640982986802),(1339,2547999),(1340,53330340937759),(1341,1396148323769171990),(1342,9150593984536427307062),(1343,2892119),(1344,3416445),(1345,1117015865104793657),(1346,14315123807345938333762),(1347,1121528814205796553),(1348,120406859243667),(1349,12617969311018801094687),(1350,7600896314770914394139),(1351,120410952876179),(1352,18136064257745605194104854),(1353,1414163272303042586),(1354,1080966175754780699),(1355,3416411),(1356,136350046101534),(1357,1139547611097473208),(1358,76471531802146809119441040),(1359,136353804197974),(1361,2744607),(1362,24181431293125797785845777),(1363,1058470171944501387),(1364,26296202859679909463449614),(1365,16644833409),(1366,62871780463815627174445190),(1367,563001634427650090),(1369,120410617798795),(1370,138548934582331),(1371,837756402579759239),(1372,139104060137645),(1373,810742502202261534),(1374,1053929181136314398),(1375,1053965465020031072),(1376,9335169526511208620205),(1377,1139539913509036205),(1378,8265123215508995563547),(1379,7933045807683017572498),(1380,132505111175335),(1381,5132066197616471864644185084903568),(1382,4722789838828884639758),(1383,16711983288),(1384,23879015370781403396653070),(1385,69521278376644494559953030),(1386,1026944424327389329),(1387,4722848418062922276878),(1389,1080987070167130256),(1390,3449203),(1391,8892375604000980631728),(1392,1139543212648366256),(1393,1711436585998450748),(1394,833263249520951440),(1396,4612208486565724749856),(1397,12322906976431257542726),(1398,1035927977034801206),(1399,3039543),(1400,7674750867052342616200),(1401,8043618171433854951451),(1402,139104932536501),(1404,1085492869623087313),(1405,2028404384168011861222355525255174),(1406,1445687919737495574),(1407,3416435),(1409,12322888959833724805134),(1410,8892141388779454971934),(1411,1085496717980590253),(1412,120410080518283),(1413,1414162722278686746),(1414,129207314391179),(1415,129207784136843),(1416,1058466322848465038),(1417,72846488503903778604712080),(1418,1008923428546789520),(1419,11806492734450561318944),(1420,1139543212648317098),(1421,7416311777694326096017),(1422,139104396075189),(1423,16980476021),(1424,76469281002095402809753632),(1425,139104597450987),(1427,1121528814205984944),(1428,139104395690157),(1429,1666385743700254775),(1430,13651135607830917881938),(1431,14362820694),(1432,1139544862318485692),(1433,111838994896593676959309922),(1434,16980582581),(1435,16980082805),(1436,120410617634963),(1437,16980476085),(1438,16980541549),(1439,134704537428114),(1440,139104932954293),(1441,12765628834750780792858),(1442,139104060121269),(1443,1085497268072161425),(1444,127008224501961),(1445,69521278376647797188968648),(1447,1135020363916157006),(1448,16175079631),(1449,118211795427475),(1450,1058466323049865370),(1451,139104932765884),(1452,1121523315976298665),(1453,1040449725315760270),(1454,1053962723422486667),(1455,1121528813870399662),(1456,86441553801713007995387935),(1457,9335137965575863779358),(1458,1080963428250878096),(1459,851282596235452572),(1460,1013423729169260689),(1461,8412728725739442626710),(1462,9150422813659485626426),(1464,15100797079),(1465,1117024664621293736),(1466,139103993028781),(1467,16710967353),(1468,9187577558973267345608),(1469,138555177107668),(1470,16980475965),(1471,12765709898993713274909),(1472,1117015863091470423),(1473,5829855740962542395422),(1474,13651072556336153288754),(1475,1049465171444646094),(1476,134704805863570),(1477,129207314784410),(1478,5132066196709925290091024949665992),(1479,139104932552885),(1480,1338782651207984607975840436797446),(1481,309513421755047010233657466894),(1482,72846488431799447536992288),(1483,4722803383716721393696),(1484,4722789871818260496410),(1485,563001634427633696),(1486,563003285842837578),(1487,2028466290842674116885172300431366),(1488,127007620407462),(1489,16980541613),(1490,1053962723422486732),(1491,232749654376493142173167042574),(1493,1080987619922919581),(1494,916185040805901156987932467227),(1495,86441664338046867269173273),(1496,1121528813870252208),(1497,316941969755201819257287737366),(1498,2040037),(1499,931027632500442595834974175257),(1500,7018293135022669957784852675117087),(1502,86441664356061815668711446),(1503,564565645462391544464620978314),(1504,1040449725517127830),(1505,139103993176252),(1506,900821639964467334),(1508,1139539913509298381),(1509,9335137998015349260457),(1510,26296202859679909463449626),(1511,37480722140563735033741346),(1512,12765561280205473407007),(1513,4722789854223926706202),(1514,27918336094),(1515,1666468766894800978),(1516,1121528814205788361),(1517,10551893412126692425745),(1518,132506990485680),(1519,8634058125577939419334),(1520,1630362445917511754),(1521,1103511116020621519),(1522,1121530463809020113),(1523,138555177181385),(1524,4722789853673566847002),(1525,1950127361886519325),(1526,4722789852024635015190),(1527,14430126215),(1528,113812741693515),(1529,114363102478471),(1530,932356186828890247),(1531,1540278906014392339),(1532,10551947485558790660121),(1533,1035946125889749192),(1534,4722830403664949731407),(1535,71032878391039350506381512),(1536,14697521227),(1537,9187564043226314367183),(1538,1139544862251368652),(1539,15906644173),(1540,136904701657257),(1541,8560329705974331457736),(1542,1040455772629491847),(1543,136905574195431),(1545,127008023060630),(1546,1612347497450889254),(1547,130305752514731),(1548,16175112368),(1549,891425031574011810672575840326),(1550,1040445326933483655),(1551,69521130766643865874161798),(1552,9335174027361922941128),(1553,1612416766616289350),(1554,11437373169657520209951),(1555,9298240006267967209642),(1556,8707921672962785788108),(1557,118210788843673),(1558,9335174029561348923596),(1559,127008023134415),(1560,1121528814205984976),(1561,1116991675178483832),(1562,792729752825061391),(1563,76171182131347190535807180),(1564,13355924648408021327914),(1565,708167594684214036332414230550),(1566,15089999657227509891106),(1567,626472924403067048163498590353),(1568,544987235649716256),(1569,6715326496793754263686),(1570,1666395640378908759),(1571,98967724851368),(1573,14698102867),(1574,14697521179),(1576,4722789838828884672534),(1577,8670987639219748421766),(1578,203424885801010),(1579,138554908500148),(1580,100949106403997718168084494),(1581,130306826453197),(1582,30225396254380090508771338),(1584,579425459663930110651060027592),(1585,16712007737),(1586,114852675792873177769017395),(1587,14698496027),(1588,76473745650166571388731592),(1590,4722848424660931526698),(1591,32947139672586426409041964),(1592,120410886234317),(1593,75264524642109967228846280),(1594,14430027799),(1595,229255959822386),(1596,123705595469969),(1597,9298240006267967250602),(1598,8486430102296889712670),(1599,15101198369),(1600,931039717589282765552942252104),(1601,9187500967539139477657),(1602,10671554584),(1603,16711614581),(1605,76473450479738995181469900),(1606,16711065657),(1607,11806492736649853075488),(1608,139104865845460),(1609,1053941280395296874),(1610,901329760961706433388141428779),(1611,1026919682631098536),(1612,127008022667399),(1613,139103992914077),(1614,927840490828922958),(1615,981870484633411611),(1616,708167594684214036332414230542),(1617,75264524642109965081100456),(1618,1630361895557636173),(1619,1139547061341741268),(1620,963853886832238615),(1621,4464548966684787605536),(1622,1008905284121591904),(1623,4464548966684519170080),(1624,711654509138894875),(1625,9298240006262598221958),(1626,203424885522482),(1627,6862891406993494630427),(1628,963870386016215063),(1629,14429085719),(1630,1035926881885814886),(1631,123709018022033),(1632,1085495067438088337),(1633,11437373169657520111647),(1634,16175079569),(1635,11806492700915456532505),(1636,94911671576630870917136428),(1637,968367938397724810),(1638,14429085767),(1639,119861197570246),(1640,118210789040281),(1641,1085497267669303441),(1642,134705208270977),(1643,1666456664482209879),(1644,1085494518957662409),(1645,1044962121573015718),(1646,9335174030111239078113),(1647,9335137999114055860430),(1648,12322848430735546228806),(1649,2515266406971510306941989988876316),(1650,127008760971369),(1651,111838108835818465202454612),(1653,1085496717980950733),(1654,14698102859),(1655,8486488680436583743688),(1656,15100797081),(1657,8634062632476437233868),(1658,136904768413865),(1659,15100747921),(1660,940931153109513257442622267424),(1661,1103507267192979656),(1662,1121530463808463001),(1663,1080965627274182828),(1664,16644964481),(1665,1121523866068074670),(1666,12765628834200420605963),(1667,1711436585126035516),(1668,122408351372412926619615298),(1669,1116992773615460380),(1670,86446276168209071780134943),(1671,139103993151661),(1672,120410952933523),(1673,123315045737123898500644930),(1674,810742502202245148),(1675,1067478468093370536),(1676,11585118260681968443421),(1677,576524530555273298),(1678,62870046285209169762017416),(1679,1499230),(1680,15101173963),(1681,8707921672962785788105),(1682,9298276025712023183453),(1683,76473450479742294387597524),(1684,1324114368224616471),(1685,1914089222441812010),(1686,129207314800787),(1687,1117024664017354841),(1688,11585046203638290464813),(1689,1058466322915647623),(1690,1085487920612253835),(1691,86441406191729420733243409),(1692,127558852329543),(1693,139104932503705),(1694,10884029392041627942946),(1695,11806492734449621663761),(1696,15100780697),(1697,11806492698165737947153),(1698,15680196381248863199246),(1699,117269494108169190139822114),(1700,14955417426364607916704153666395979791),(1701,1121528813870096557),(1702,12765709898994048819229),(1703,1121523314097201318),(1704,38689094571355955815170065),(1705,1121528812259319953),(1706,1540340480075300951),(1707,1116992772810154000),(1708,1062978719373934731),(1709,1080983767805583387),(1710,13466420430076284846086),(1711,1693423836756484184),(1712,136905372786872),(1713,136128068440738034159215693611858126782470),(1714,15827716260403152658446),(1715,38689205319406831163146266),(1716,9334831712004035788945),(1717,2535548817784198423396314847182882),(1718,6863008500583537827867),(1719,7563885732483294199953),(1720,9334867740801054752921),(1721,85771571437601),(1722,13872496536165609562167),(1723,16616688715104353277841031299877453839),(1724,1117005969499996217),(1725,9150404814659709632569),(1726,7859141725703172726920),(1727,8486484144393913065499),(1728,14428987415),(1729,9298280511173198815356),(1730,131953476337832),(1731,13651032017342168522807),(1732,71333560125763489681875089),(1733,623978908407807981102010941588),(1734,9187500967539676381337),(1735,2028456387020017684960776139390982),(1736,981871590654828571),(1737,1049464069583937707),(1738,708177872841491411418101317646),(1739,6862891436128740794384),(1740,131951596675105),(1741,86871619936289),(1742,981883686357368922),(1743,27506309415035391927640086),(1744,9298140900131283918875),(1746,131951596871737),(1747,837753100084658209),(1748,16107626526),(1749,56825306493165181198278796),(1750,86871888371745),(1752,1035914782559707169),(1753,5829828728713110102049),(1754,24830951459),(1755,1139547061006033046),(1756,851282596570955932),(1758,1139544856949137563),(1759,120410281820299),(1761,120410282090635),(1762,7859263322892843270280),(1764,16175112400),(1765,120410281861259),(1767,68917073739273562312286415),(1771,119861197570119)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ae215bc7c51685 0x2f545cb8a791502 0x7bc4c642c9803e 0x10163148cf483df) (w 0x9b220ccbb516f1 0x1be44bb426d83ce 0x146e37c89988913 0x36b445581e71195)) (q (w 0x39408d814e8b3b 0x16ce3308bdc8b63 0xdfa2dac35b0e09 0x1be44e745b79962) (w 0x7e444c45b98dea 0x266a136c26d10ea 0xadc0e645e38dea 0xbac38d42b7803e))) (q (q (w 0x137c3e445ef85d2 0x186600f85390a7a 0x184212bc2571a9d 0x2732338c41b04b6) (w 0x7f442846758dea 0x1e3c40346b99132 0x269c0fa88d68ddb 0x24d40fa88c08f0f)) (q (w 0x1eb600f8b988f1f 0x1a0a3e4c6610dcd 0x1d435c47d98c52 0x1ae65a7897680eb) (w 0x1c4424c24d05a9 0xf640e7833d05ae 0x7c3c284c10ece 0x72e00f81ca90bb)))) (q (q (q (w 0x14a20e7c01f039d 0x7c2e54529803e 0x171e00f85c68b97 0x7420e6c01f0399) (w 0x7c2b741d1803e 0x15b600f856c8adf 0x17222b5c01f0ad5 0x7c29745c9803e)) (q (w 0x14c600f85308a5f 0x15c2296c01f0a59 0x7c2954571803e 0x125600f84948a57) (w 0x124224bc01f092d 0x7c24c4491803e 0x221600f8acc8933 0x1f0a453c01f174d))) (q (q (w 0x7c5cb47c3803e 0x233e00f8b92915f 0x2ef2105c01f0415 0x7c5f648f7803e) (w 0x248600f89f8923b 0x1d1a498c01f13fd 0x7c4224747803e 0x257e00f8bd4908b)) (q (w 0x1bba4b0c01f1419 0x7c52e46ef803e 0x26ae00f8be89313 0x33824d7c01f18a1) (w 0x7c00d49b7803e 0x68600f81a08037 0x28124ecc01f1735 0x7c55749f1803e))))) (q (q (q (q (w 0xa0600f828093f3 0x346a3f5c01f0fd5 0x7c1a249ff803e 0x281600f8a4a868b) (w 0x2eba501c01f1405 0x7c41d4a0d803e 0x285600f8ca09077 0x2f4a41cc01f1071)) (q (w 0x7c6204a3b803e 0x296600f8cae9497 0x276a52ec01f1955 0x7c63649db803e) (w 0x288600f8a2094cf 0x359a28fc01f0a3d 0x7c0774a6b803e 0x2a8600f8d5081df))) (q (q (w 0x7220e0c01f0381 0x7c61d41c9803e 0x282600f8a08955f 0x27ba558c01f1a3d) (w 0x7c4be49ef803e 0x7e00f8b2092fb 0x14ba566cd6512c1 0xcb44604ad98f76)) (q (w 0x1bd44c5432d9972 0x2b9e37a89429317 0x270a57bc6f5112d 0x1bd44dd4b018dea) (w 0xff43f484989643 0x2c9637a89788fd3 0x2bda5a1c6f511b1 0x4440808ae706d2)))) (q (q (q (w 0x2d3e37a89c8969b 0x21c2538ca710a61 0x5645524b6f8dea 0x2e5e52282809727) (w 0x2e6639a8a970ad9 0x2e6e0e589df196d 0x6a5d3c07b039d 0x13045d34ba985aa)) (q (w 0x2eee6c08496975f 0x303c6b0832718ad 0x2f1e03281b0977b 0x154e2a985590f25) (w 0x323a2acc32706dd 0x136a5e9ca1713ae 0x7325eac6e7180e 0x279e0af89e713ae))) (q (q (w 0x1b34364862719f5 0xd2c1df80de97bb 0x160c2e440df8d92 0x11ec26b434b8956) (w 0x2fb6551849697d3 0x1c22608c15f0399 0x1f542e54c3b81f2 0x3343c44c418e66)) (q (w 0x13e45e04c498a0e 0x1ede33687b69783 0x2ec2627c6a7181d 0x2c9a160cc310582) (w 0x13043a34c518cca 0x31ae0428d1c98bf 0x6c2636ca8112bd 0x330a644c06502fe)))))) (q (q (q (q (q (w 0x129a650c7370e1e 0x1f1c2b842318462 0x13a43d647c78d32 0x30fe2698c3e9957) (w 0x1242657c2ff1799 0x13a42b84cb78952 0x33a61b388d699c3 0x23b267dc2e50035)) (q (w 0x15c2476cb2f171e 0x343c4e247c58f8a 0x346e2b8843d088a 0x19d268ecd5d0cbd) (w 0x2d0a68fc3bd16a2 0x4140888af70426 0x17341de4af7877a 0x1e9c26081cc9a9f))) (q (q (w 0x35761e0801a9aa3 0x5640ea81cb1685 0x137c27485e30af2 0xef42e881e10a62) (w 0x1e8453787a70982 0x2bdc5588ae683ab 0xef42e8898b03aa 0x12a468f8b25092e)) (q (w 0x328457341d59a9e 0x2d341268341174e 0x18746b0860f069a 0x17440f0898b0b72) (w 0x2dbc03d81d507ea 0xef433a8d4f09aa 0xff45808d1f164a 0x2c944c5807b03aa)))) (q (q (q (w 0x353c26a8b6f1a3e 0x6a0eac3bd0cea 0x262e5a183418792 0x100414841d583aa) (w 0x2eb402482ad0196 0x18e434c85fb13a2 0x2bfc41685711872 0x1e7c3d08a970ffa)) (q (w 0x262a573c4450bb6 0x1114573849500f6 0x2c9426a8b6f0952 0x13cc2f184df1602) (w 0x2fec28886c50c26 0x19d457c84c317ce 0x16e40ea83bd1642 0x178c6148b4e8bc7))) (q (q (w 0x2fec279851117ca 0x16e40ea8be70bbe 0x19d457c84c30992 0x2e9a2f1c3bd1642) (w 0x2d0a4c5c07b17da 0x3dc1fa898b03ae 0x178c5de85390a6a 0x12a42dc81d503c2)) (q (w 0x130c59284d516de 0xef42e883bd0cea 0x16e61e3821e83ab 0x7542e645e386d2) (w 0x1bec65641d5877a 0xef43aa81d4877b 0x1b34364862919aa 0x2aaa33ac1d51536))))) (q (q (q (q (w 0x33541de4ae796a2 0x189c57bc66d0d8a 0xef2580c1d517b2 0x2c041f9866b168a) (w 0x2ed40ea8b5104fe 0x1b8a590cae70cea 0x1a0c3618b210f6e 0x9fc58083f30cd6)) (q (w 0x2ed42fb81d516a2 0x186a33acae70cea 0x19d434486870c4e 0x7545738bb50bee) (w 0x19d637d89a48c37 0x34045da8b2181b6 0x246c372461b8c36 0x1b240a48343164b))) (q (q (w 0x139435385d1124a 0xd0e0ea8d010cea 0xc8c1de866d0dc1 0x1a9c364828716a2) (w 0x75430d834315ce 0x2d0c37281d49687 0x186c1a18ae70d4e 0x91c1de434383aa)) (q (w 0x256230dc2490486 0x2f844e04b438df2 0x2b9c6804b45938e 0xa1c15d8c9695cf) (w 0x31a25a6c6c90646 0x307a5a7c0f307e2 0xa8415180030126 0x2dbe37d89a08543)))) (q (q (q (w 0x325a5ecc5cd0ce9 0x186a5f6c36d06d6 0x268a60fcdc90986 0x1cec0ea4ca18df6) (w 0x307c25f84b907e6 0xfcc3538be515ce 0x2b9c60f84bf0972 0x189c63044bf83aa)) (q (w 0x1a1c5d886890cd6 0xc8c1de473b90be 0x1b8a60fc1d50f6e 0x318639d867d0d86) (w 0x1a0a68fccd50d89 0xd0c60f8c6115ee 0x2b9c25f8a2703aa 0x1bec49a4af796a2))) (q (q (w 0x19f633e86cc98c3 0x1b9c59d87b70779 0x18a42e68d4f83aa 0x1cec57b867d0d06) (w 0x2b9c1a181d5097e 0x1b2233ecbd9097f 0x174457386a70bc6 0x12f425b80f303aa)) (q (w 0x178e25f86750cfa 0x2b9c35382131649 0x12dc07981d50ba2 0x12fc33a867d097a) (w 0x2bde3348d848e77 0x301437082871a76 0x2f6617f8956964b 0x87c0ea86a71649))))))) (q (q (q (q (q (q (w 0x174457385e30e76 0x19f425e84b701e6 0x2d5a2f1c4bf0cea 0x19d410c86a71236) (w 0x326c634473b83aa 0x1b2439d83631b0a 0x2b9c35385e3050e 0x3cc1f881d50ba2)) (q (w 0x19d433e84bd096e 0xc8c6c243f1897e 0x12fe0ea8d0f0dca 0xc8c1de8b511b09) (w 0x1b9414386c91746 0x1b322f1c1d50d4e 0xfcc3138b01144e 0x2d442fb884308a6))) (q (q (w 0x178c59085e3176a 0xdac36745e3976a 0x178c1f8467d99aa 0x271a1a1c34315ce) (w 0x1be461943f18df2 0x2aac5138c1e8bc7 0x1cd43fe8be08e77 0x2b9e37c88949237)) (q (w 0x1b22580c6f9116d 0xef466a86e50e76 0x19d46a98d4f0cda 0x7541a185cd1556) (w 0x131c26286748e77 0x25aa1a1c73b0686 0x1f1a39dc3430df6 0x34723e3c4ef0606)))) (q (q (q (w 0x1f1a590c28f051a 0x1bec43147c782e6 0xad41568380964b 0x90c12385e2856b) (w 0x1be44a045e38492 0x307e37c89c097c3 0x25d268ec3c5127d 0x86c2e84d538686)) (q (w 0x14b422384949acb 0xffc1fb8a6f146a 0x73c4c587370e72 0x13a42984d6780f6) (w 0x1f3c2d2856c9b03 0x10fc5cf878d02d6 0x169654b8a35092a 0x255c37282ff0a45))) (q (q (w 0x19d42e8815d034e 0x5760ea857509be 0x3612291c2150ba1 0x26fc22380e91a36) (w 0x261c1fe83ff07ee 0x2a5c51a8495199e 0x2a9439a873907ea 0x22d46ad807b0f7e)) (q (w 0x34ec46a886d0642 0x7541098cf70432 0x26c44818d010686 0x17440f085cd0952) (w 0x1692223c9970cea 0x1cd439c851d0a8a 0x1ec0cf8ba71ace 0x1b4446a821f0202))))) (q (q (q (q (w 0x258c48186fb03aa 0x7842e684a91362 0x224c4cb86750ba2 0x21b41fb83ff088e) (w 0x12fc4e2451d8682 0x2a5c2b8843d088a 0x2fe436482870e6a 0x22d46ad86a709d2)) (q (w 0x8546b28ad511aa 0x26cc68081d50a3a 0x265c33a85d10b9a 0x2fe225fc4471126) (w 0x22d4274810114e2 0x174410a8d6511aa 0x4044c542158cea 0x15161a088d48a3b))) (q (q (w 0x12fc10a886d0a3a 0x17440f085cd0952 0x111c44989970cea 0x5c41d88956842b) (w 0x235410f8aa5036e 0x13fc06980dd0682 0x288c29c84db0906 0x17440f084a903aa)) (q (w 0x8544c38447132e 0x17341a1832110da 0x2dc446a40d38cea 0x21b406980f71316) (w 0x17440f085cd0952 0xebc6c240d38cea 0x34040ea8b8f0dca 0x31a41918af6888f)))) (q (q (q (w 0x34040ea86e50dc2 0x2b5435386c9050e 0x34040ea84d10996 0x12fe33a85cd1366) (w 0x12fc1908dd701a5 0x17341a18215130e 0x1b0c03340d38cea 0x4c46c287e11746)) (q (w 0x34040ea812f06c6 0x5242e689b315aa 0x36a2033c6750ba2 0xfd42bd8159154a) (w 0x4ac033853d16d6 0x21b42e881e10952 0x19d42e689b315aa 0x2e4c2bd406781a6))) (q (q (w 0x235429e8b6b07ea 0x19c1b782130292 0x21b42e881e10952 0x2bd42e689b315aa) (w 0x754680867501a6 0x2a54657893e80cf 0x3404109836911aa 0x255c1a681e10cea)) (q (w 0x4ac2dc836e8257 0x11ec6798c9b16ea 0x361403389871086 0x1744680834315ea) (w 0x26cc56a81d501a6 0x1f82033c6750b9a 0x24fa095cdcb0fa2 0x54c3b681271526)))))) (q (q (q (q (q (w 0x2adc5ed803d0e6a 0x255c09588d5043e 0xed41d7815901a2 0x15ec29f8843071a) (w 0x3614603847b0dce 0x27f435484db0c5e 0xd0c03386c90d9a 0x34c2e881e11a02)) (q (w 0x26cc56a886d03aa 0x8e2033c6750b9a 0x3446e18153024a 0x15ec29f8843076e) (w 0x136c603847b0dce 0xdb436689fd0512 0x17442e683430432 0xa1c11f82410cea))) (q (q (w 0x2f52068cd0103aa 0x15340e983b71446 0x17442e683430af6 0x2daa095c1d50cea) (w 0x174410f812b16e2 0x2b54068823f0482 0x4ae33a85cd1366 0x125407b8baf0f4d)) (q (w 0x74e03d843d16d6 0x2bfc098815d127d 0x8e41fa87350a7a 0x5640c48aa517b6) (w 0x23540e9857b0a7e 0x784254812b041e 0x2b5443680d30ba2 0x19c33a85cd1366)))) (q (q (q (w 0xff44c585448257 0x24fc3078105137e 0x10d44fe8cf504f2 0x210c23d80f30862) (w 0x344449812b130e 0x340456a886d00ce 0x7842e684a91366 0x19e06986750ba2)) (q (w 0x1b2414384471b71 0x2eac35386e51746 0x34041a181d500ce 0x2e1c36240678cea) (w 0x2f9437040d1981e 0x1734079c6a701a7 0x4c65da812b94ae 0x2dbc34d85db1029))) (q (q (w 0xfac27e8cd90d8a 0x2aac2ee8ca10caa 0x19ac2348009087a 0x5761a181d50cc2) (w 0x74e0ea83170dcd 0x1a9c10acb4b09f5 0x5d21b1c6e1062f 0x274c4e885710802)) (q (w 0x20b43e588210bf6 0x20543ff88030d4a 0x2e3c52485db0c72 0xef45b78503061e) (w 0x189c314861d07e6 0x19c0ea86d10c26 0x111455586b50c36 0x1f646a744479942))))) (q (q (q (q (w 0x7543248c8b08f6 0x295a234caab0686 0x17cc57c44bf8be2 0x1fb42b844cb9862) (w 0x111428d44d18bf6 0x18343fe8ba5168a 0x1cd428886550cf6 0x2e9c37286e707ea)) (q (w 0x87c43783b11316 0x173452b84a909aa 0x7841a08a990686 0x2aac2a185e30ba2) (w 0x17741f881d500ce 0x27ec5a1833d049a 0x2f8457380ff02fa 0x2a721d8c3411532))) (q (q (w 0x19842e686e709aa 0x17444fd8b430762 0x2b9c07f81d51556 0x2f840be83411532) (w 0x21ba1d8c6f900ce 0x17440f08ba7198a 0x2b9c07f80671556 0x1be41a08a9917c2)) (q (w 0xec61d887650e26 0x13ee59185110a69 0x1254222851d87e2 0x2a9439c83f5146a) (w 0x78428d81610f7e 0x2a6403d81d50ba2 0x12a42f18a570682 0x153655580670b9a)))) (q (q (q (w 0x56424a8aa317b5 0x13cc2ba8579087a 0x173452b84a90a9a 0x1ec10c88b703c2) (w 0x174410e86f910de 0x2a6455580670bc6 0xfd428e421d8682 0x28d424a8497088a)) (q (w 0x78454c8a170e72 0xefc5a184a914ae 0x17342f185d10682 0x19c555821d0762) (w 0x1be443743b183aa 0x337c0d386e6892f 0xec428d84f30af2 0x135410f849700f6))) (q (q (w 0xd0c10e85cd14ae 0x178c2e883411532 0x8760ea80671556 0x10f40ac8d510929) (w 0x307a1d8c5750af2 0x2a941fe851d9816 0x87454f834302b2 0x2c8c2ee84d5092e)) (q (w 0xec428886e10cf6 0x2a640f084a9099e 0x178c2e88af90682 0x153603381d51556) (w 0x2bfc59985db0a39 0x10f424a879f0ffa 0xfc433d854d0af6 0x144459186e10bba)))))))) (q (q (q (q (q (q (q (w 0xd0454c83430762 0x133c254821d03c2 0x19c57c81d50ba2 0x2c0228ecaab0bc6) (w 0x1efc0808ae70432 0x4060f08aab039e 0x2c8c645869b19ad 0x28d424a844507e2)) (q (w 0x40439a873915fe 0x12a4264851d0a36 0x17441a08a990686 0x2a7c0ea80671556) (w 0x40655585cd043a 0x40403d8cc5092d 0xd040338aab1532 0x1ad40308ce88203))) (q (q (w 0x15c40e2853080c3 0x1e7c3d08a9714de 0x87622283fd1202 0x13a410e8c7310d1) (w 0x1354030807b10c2 0x17742e684a9099e 0xd041a181d50c6a 0xfc603381010a32)) (q (w 0x219c43589e31645 0x133c26a806100f6 0x7541f885cd0992 0xfc603381010682) (w 0x5c427485db09a1 0xef42228b8f1492 0x18a43368ca107fa 0x1a1c42f8b6f0c26)))) (q (q (q (w 0x19c0ea8bb10d12 0x125e1a08a370202 0x2dbc65084e90439 0x1f043538c4f1646) (w 0x2c9417384970952 0x28dc526807b0036 0x19c0ea83f10c36 0x1f0210ec1010682)) (q (w 0x186c0ea80f381e6 0x111a1f8c0670202 0x1954336866b09be 0x1a24343885f170e) (w 0x19c1a181d51762 0x2c9417383f10202 0x29342cc807b0036 0x8741a08067146e))) (q (q (w 0x1ec4338122843b 0x8742e684d500c2 0x4041a0806703aa 0x14443458bdc80c3) (w 0x19b466f83f3077a 0x1a2434386270c52 0xb9c206861b0686 0x28dc00d807b164a)) (q (w 0xd0408080610262 0x186c07981d500ce 0x4c451b807b164a 0x75403383410202) (w 0x3ce313868880c3 0x33cc1de87550b65 0xfa41f5862704c2 0x40420281d50686))))) (q (q (q (q (w 0x19b40e9412380ce 0x10140ea8261077a 0x303a098c0670202 0x2dbc29f8575167e) (w 0x28d424a8b03087a 0x2ac463081ad0e72 0x18408080670952 0x74e28c8341146e)) (q (w 0x30c4515866b19e5 0x126210ecc4f0c3a 0x29bc51a85311802 0x6b408887370e72) (w 0x111e3308b8c87e3 0x15ec26081590399 0x1fa42fd843d0fde 0x177c2238ca10bb6))) (q (q (w 0x318409181310c26 0x8745b783fd07e2 0x19c1a1851903a6 0x75453680610202) (w 0x1262091c341146e 0x14f42bd83f5087a 0x73c0e680f702b2 0x206c40b84c1146a)) (q (w 0x2e8c14383bc8263 0x28b465041d383aa 0xf045af8b6f0bb6 0x1a5c2ec82ff1492) (w 0x40403381d50d26 0x1b2419181d2843b 0x32820e9c1d50dca 0xef45b787510bb6)))) (q (q (q (w 0x7541e083af16be 0xfc62ec810100ce 0x229c24bccbb0d2d 0x137c59c8ac689a3) (w 0xfc41de869306da 0x134417f8a49075e 0x4c45588c61069a 0x1a6c0308341146e)) (q (w 0x48c2cc81d30d52 0x32821f8c10103aa 0x177c22384df03ba 0x35843138b8716de) (w 0x29b403383430d9a 0x1841a08a370262 0x48c2cc81d30d36 0x8720eec10103aa))) (q (q (w 0x337c1f984df02ba 0x1b0c1f886e70cd6 0x74c34d86a703ba 0x16645588c610262) (w 0x40403383430246 0x28dc0ea8a6d00c2 0x7b451c41238682 0x18a40204131946e)) (q (w 0xef466a85688083 0x16743b181310082 0x4041a080670246 0x754536812b03aa) (w 0x16ba091c10100ce 0x1a9c39c8b23146a 0x173452b81ad0952 0x2dbc4c989831276)))))) (q (q (q (q (q (w 0x1014121812300c2 0x7541a0823f06ce 0x2282095c10100ce 0x31840b085d10432) (w 0x6b40e6897b065a 0x10140918061039e 0x7541a0823f06ce 0x32820aec10100ce)) (q (w 0x17345158a4d088a 0x28d458184990952 0x7541fe815d0e72 0x19c314812300c2) (w 0x1354565415d8202 0x295c2e685d10d4e 0xd040ea8599165e 0x40403386290486))) (q (q (w 0x30243a885dc83a7 0x74c0ae812a83bb 0x754033810103ba 0x73c55184988257) (w 0x318465080ff088a 0x295c51c83f5149a 0x1b34353836d199e 0x1840958751050e)) (q (w 0xd9c20282430246 0x19c3148341047e 0x4c2095c1d50202 0x4041a080670082) (w 0x4ac0f085d10256 0x5763b183bc8257 0x4c43b18d3b0779 0x19c0ea876f0b3a)))) (q (q (q (w 0x4c609581010682 0x111450b86551235 0xecc6508a490dd6 0xef466a8b1d171e) (w 0x75430e876316de 0x4ac030810100ce 0x29341a08a370262 0x347c0ae41d38246)) (q (w 0x40403381d503a6 0x274c590415d8256 0x1f1c31c863f194a 0x176c3fe882d0802) (w 0x1cdc1ee82b715a2 0x111450a81710e6a 0x2c745c78ca11492 0x4c403081d50da2))) (q (q (w 0x48c5268341146e 0x18745b7861302ba 0x2fea0e9c10100ce 0x176c3f4859906c6) (w 0x177c2348ca1088a 0x2dbc0e983bd0cda 0x75430986270c3a 0x18408080670686)) (q (w 0x74e0918a4d0256 0x166210ec6fb1589 0xfd42b884e9199e 0x1cd454b8a4d15a2) (w 0x48c0ae821d039a 0xd0451b813100c2 0x11146878ca082bb 0x1b14353815d087a))))) (q (q (q (q (w 0x48c526810103aa 0xbfc0e0415d83a6 0x28e46308a49069a 0x19f41308b8f0d9e) (w 0x74c0ae83bd19aa 0x4ac030810103aa 0x5761a08a370262 0x91c0e9c66d19b9)) (q (w 0x19c080815d03aa 0x19ec45f8c92843b 0x29b466e42b78cc2 0x173215bc5cd056e) (w 0x4040ae86a717ca 0x57425f81d500ce 0x2bfc5eb436380ce 0x1fa424c86130f3e))) (q (q (w 0x13a422285db07fa 0x5c43e28a16877b 0x32f4061895287bb 0x303c62784ca87e3) (w 0x13a406888ec880b 0xfc435483dd09be 0xadc2228405197a 0x8741a083670686)) (q (w 0xd8c030812b0262 0x754033810102ba 0x2cbc6668ad087e3 0x11141b9817107ba) (w 0xd9c15b83f1077a 0x4ac098821d0682 0x404030806702ba 0x12a424a437383aa)))) (q (q (q (w 0x1ce451a85cd088f 0x2fea234c445039a 0x10142e688ed099e 0xadc1b183f1077a) (w 0x5741a1812b043a 0x754080806100ce 0x345406188a2877b 0x1bac26783168187)) (q (w 0x30c31985cd077a 0x10141b9846902c2 0x8741b382b706c6 0x1841a0834303aa) (w 0x574098812b0246 0x2a6a030c0670202 0x40435486e50646 0x30e0ea806702ba))) (q (q (w 0x264406181d31b39 0x48c095815d00c2 0x1860ea80670202 0x1cec0ea896f19b9) (w 0x1846a983430912 0x173452b86a717ca 0x1cec1a1896f0912 0x1860ea80611aa6)) (q (w 0x32743368d4b0dcd 0x19e60786a903ba 0x1c335814311f1 0x30c42f6800d0016) (w 0x1aa403385f70582 0x303c62781dd0be6 0x30e490879680cf 0x311c173800f0412))))))) (q (q (q (q (q (q (w 0x2c0038b51195a 0xd3451386a9001a 0x1b3436282d70cda 0x372403086890d06) (w 0x17ec45e86388203 0x21144af882d0ffa 0x19846498cbd0bb6 0x184c03086550cda)) (q (w 0x32b2091c1010c52 0x7c41b3412b8ba2 0xccc1fa83d90c9a 0x2b742fe85fb0d2a) (w 0x2484422877b105a 0x1b2434d83c50e56 0x311c2ed861300c2 0x17b458c80070fee))) (q (q (w 0x18a4005800d192e 0x82409541319b92 0x4c41a680c303c2 0x32f462382e7001e) (w 0x184006800b000e 0xb5c08086291b92 0x1b9a080c1230d0e 0x40609181010f6e)) (q (w 0x402091c4e90ad9 0x13dc28b4101966a 0x402095c329047a 0x24843bd410180ce) (w 0x50e030813187aa 0x1844a689f51155 0x2abc5cd894a82bb 0x34c2f9867683a7)))) (q (q (q (w 0x11ec61440d38202 0xaec37341018c92 0x24520eac66d1632 0x259a0eec0d3078a) (w 0xfd407b85270a76 0x184c1a685fb123a 0x211441686c50d92 0x337c370421d89be)) (q (w 0x1a6434d821c847b 0x2b744b882ff0d2a 0x19c0ee892f108a 0x24520eec06101a6) (w 0x34c0ee89470782 0x19c06989710bb6 0x774591897283bb 0x7ac4ed421d81a6))) (q (q (w 0x2b8469387c105ae 0xaec64e86290fb2 0x1aa435386e7071a 0x1844b78b19043a) (w 0x34c0ee89730cc2 0x9d2033c0670bbe 0x10c430441dd83da 0x13a40d041eb9816)) (q (w 0x8763dd85308343 0x358a13ac74912bd 0x16342c485711a0a 0x20241ff83f7152e) (w 0xade22288fd12be 0xc5e2f585e513fd 0xca6113822b0c7d 0x23f418b83db056d))))) (q (q (q (q (w 0x257c3fe832909d2 0x123c29842b7888a 0x231a18bc57103a2 0x131c34343438786) (w 0x22401880bc86c7 0x71c1a18b2e8113 0x71e0308960817b 0xdce0e583438e26)) (q (w 0x1a22044c0890035 0x133405f43bd8c42 0x3940d843db80d6 0x2861e080a087e3) (w 0x1b321fbc6010d89 0x1bba1ffc6c50ab2 0x131465f44059002 0x1b94353819a8913))) (q (q (w 0x1a6c53a44bf8b9a 0x133613887268997 0x2582267c3330639 0x1f242ee44d18f4a) (w 0x14761aa81308a37 0x18743668327181d 0x28605089168a4f 0x13a4298c4450ae1)) (q (w 0x1536499892f127a 0x284a2accc6d0dbd 0x11c3c4456d80c2 0xa045e880c90a0a) (w 0x73400987cb14d6 0x57c4d789610e26 0xa0650188af0856 0x114009828d15f5)))) (q (q (q (w 0x1c4c4d781cd0702 0x16264af876d12c2 0x16662a085470f25 0x16963bd8827176d) (w 0x16be379859b1405 0x25822dcc06113b5 0x186e1fe85e395b2 0x20ea2acc3950ab1)) (q (w 0xb6c2da46218d3a 0x16d61eb83d505b2 0x257a317c1e713e9 0x101431f464d80c2) (w 0x19d61aa8958880b 0x15b233bc0610185 0x255a12fc94b04be 0x20e22b6c99702e2))) (q (q (w 0x11e43a0467d871a 0x1a9617f89aa8d17 0x323a361ca471a31 0xa8a367c9fb14d2) (w 0xb544fb82bd0c8a 0x1b9c15d864a857b 0x20d45f885ac8c8b 0xe3c11b46df82e2)) (q (w 0x12943d482bc8de7 0x23c66083630946 0xaf626383c505ce 0xd441c883d10399) (w 0x276c260810d069e 0x1843a388850186 0xdfc1c787048187 0x351a393c1c50852)))))) (q (q (q (q (q (w 0x1c9c4d7891d066e 0x1843a3871505ea 0x118414d865285eb 0x1cee159868a8e4f) (w 0xd4403e807f05e9 0xf5c1ec80c30722 0x30e03089210ef6 0x9bc19c837507a9)) (q (w 0x2c8a3a4c06104d2 0x2a9a3a8c5f717c6 0x354544478988ba 0x1e7e07f897c8f2f) (w 0x135a3d0c2171635 0x11744ea47a79756 0x174e10c85d28f7f 0x7061a981ed0381))) (q (q (w 0x232a3e3c183035d 0x1f3e6cd888903da 0x14b23e8cabf1341 0x1f664228a6f1896) (w 0x26523f4c3fd1b01 0x29d445947ed94ea 0x1ffe63b864c8fdf 0x232a401cb890d91)) (q (w 0x61c5e3481581ea 0x205e0f0859d143a 0x287240dc43517d1 0x1ffa41dc1e1016e) (w 0x23623ffc8d1157a 0x210e4ad88b91822 0x1292430cc5f142d 0x23da45ec4a708f6)))) (q (q (q (w 0x5640d846c38d86 0x29c34789bc918f 0x1db454b8a8106fe 0x161450b81710e6a) (w 0x1ccc3bd83d4814f 0x15242e3468f80c2 0x23e6279857891db 0x345a314c6290d11)) (q (w 0x1bd464749018be2 0x245e1068c88922b 0x246248dcab316b9 0x1be469f49199566) (w 0x18c66e4863092c7 0x1c5a4b3c6f517a5 0x79c4f34717844e 0x13362f384cc92df))) (q (q (w 0xe2367c6f50d9d 0xcac095403987d6 0x260e1ef8c488257 0x1e9a4c5c3df1b1d) (w 0x89c59047a787d6 0xb2637d82c89323 0xf5a00fc6f9003d 0x1ccc3bd83d780c2)) (q (w 0x2ed45a646f9839e 0x188637886208df7 0xe22acc6f50ab1 0xfbc3d3403989a6) (w 0x5ec02181ac89a7 0x26ae1aa88c08f4f 0x289420a80031221 0x96425149bd8122))))) (q (q (q (q (w 0xe6448f425993aa 0x163c2c587908733 0x3ee07d88d88b17 0x166c2bd8a3f1145) (w 0x154507491f8ac2 0x278e6d3894c93a3 0x4043438d930d05 0x24ca341c47d0cc6)) (q (w 0x6e24f3c88701fe 0x6660ce819900a2 0x2562509cd8b0365 0x251a511c87f06be) (w 0x2316462896902e2 0x2532298c1710a61 0x263449a88890f3e 0x2bcc0e6479f9196))) (q (q (w 0x1540ce4a15942a 0x14004809c944f 0x7cc2578a02800b 0x28de4d588d6813b) (w 0x272a33ac6751255 0xa0251cc93f06aa 0x32c407742818b0e 0x1a0e3418c8a9493)) (q (w 0x1252526c3551229 0x7321a3c639068e 0x8840aa4a699882 0x228c1d2895a94e3) (w 0x289c0db4a75956a 0x6640d94a99809e 0x2a761fe85288333 0x194a227c46f089d)))) (q (q (q (w 0x27da480c6491202 0x29141c149f78986 0x2a7e27482ff0ae2 0x35cc45581fd10c5) (w 0x18a617286289547 0x2a960188211029d 0x171c2e584ad1a25 0x2a9e15387168b8f)) (q (w 0x2aae1bf837d0092 0x2abe16f82e31575 0x232a2d0c4790b41 0x3943e345c18b82) (w 0x2b5426a84d28f8f 0x2a043264ab38baa 0x14e430280de956b 0x37e09383690a7a))) (q (q (w 0x2352302c3a51071 0x2c5c4e34abf8792 0xc940a74ac5927a 0x32c4451432582aa) (w 0x2b1e64f894b02c2 0x2292565cb990395 0x2f6c42c4ad18726 0x25840888713125e)) (q (w 0x153c2d24ad9935e 0x16960f888588a9f 0x2f2a573cd6d1265 0x79c45a4af385ca) (w 0x2e144df4af591aa 0x2bde4c38997138a 0x1ba634886e914a5 0x17244f985470b29))))))))) (q (q (q (q (q (q (q (q (w 0x11bc23b863894a7 0x9cc13585fc88df 0x11de334864484e7 0x191659384811761) (w 0x2bee43982011111 0x2bec10381f91155 0x25542ed895283f3 0x2bb6576893c95f7)) (q (w 0x232a580c54913e1 0x1ce2581c935179a 0x2e9c257807b1a8a 0x2c5e03087468e73) (w 0xcf258dc7a50931 0x25c00d4b2182fa 0xa261448438964b 0x10e643681f111a9))) (q (q (w 0x21322d2c5a51181 0x2cce0f681f11a82 0x1da259cc461093d 0x4740ef47698d3a) (w 0x31144bf411d810e 0x25fe2f585e5131e 0x23444648b8511a5 0x23540fa89a49687)) (q (w 0x2d2e24380d2968b 0x6d2386c0210e19 0x2e8c1db406d80da 0x3545aa4b4d8dca) (w 0x1dbc2ce4b5d81b2 0x131463f859c96bf 0x2d925b7c0750b3a 0x24b42c442418482)))) (q (q (q (w 0x89c0638335126e 0x28ec4d782db0622 0xe544ec813101de 0x20c0ef46f58dea) (w 0x17b45204b6582fe 0x2945fd4b718b86 0x8361068b64814b 0x14d2521ca430ad5)) (q (w 0x30e447f43f787ee 0x235a5b2c2270456 0xcda5bac9270792 0x1de0e781cb00ee) (w 0x2e36113822b0c75 0x8121e8c3fb07a1 0xebc59442058f12 0x26bc06485709653))) (q (q (w 0x25864b087cb02d6 0x3fc4d783770675 0x30425c7c7470ece 0xcba523cd19148e) (w 0x42418b432f86d6 0x18740f5431789d6 0x17c11844eb8582 0x30ec2a94b93894e)) (q (w 0x147661e851c9733 0x22ba5d5c42d0999 0x8dc68487910aa2 0x258c16c84b30962) (w 0x12c6490877b0742 0x117420b8097094d 0x259e03d89668967 0x7aa417c283105d))))) (q (q (q (q (w 0x2ebe30e8bb1145e 0x26bc09883771239 0x352c1dc49af80c2 0x15ec21e8bac976b) (w 0x1a625dbc57909be 0x1bf43c682fb09ce 0x197c5e78805100e 0x139e3d381ca85f7)) (q (w 0x21ea32fc4c30201 0x1d0436d478d8782 0x163441b835b0bb6 0x4c416c82db13fe) (w 0x1a74490883913b6 0x13cc42684df110e 0x295c0f084d5014a 0xe542e88b510b9a))) (q (q (w 0x2254378878d10fe 0x223c44b888d10ee 0x2f6c2b384948263 0x21cc107887500f6) (w 0x22422b3c1e10b22 0x15ac404843d0c92 0x130451a8a970ace 0x2f943a386ef12be)) (q (w 0x177c42684df110e 0x29403084f30a22 0x174452b84a909aa 0x4c444b888d0b9a) (w 0x7845f540a59106 0x2965a880a48263 0x105626184150dd1 0x18122b3c3c502f9)))) (q (q (q (w 0x15ae44a88970b22 0xf0443f856712cd 0x21cc10788750036 0x105444181e10ad6) (w 0x173426a884d014a 0x13445754567912e 0x159e2b385d089a3 0x164409883a51079)) (q (w 0x259c6ae887e8263 0x4c4439820f10ea 0x213405284151106 0x78444b85cd09aa) (w 0xd3434d80610ba2 0x2942b38d61181e 0x24643cb8878814b 0x4c6279853917de))) (q (q (w 0x223457c80a5110e 0x295a052c5cd0992 0x11fc43f4567911a 0x5840b8865510e6) (w 0x176c2228469068e 0x7844438c8b1122 0x12a41f785df0ba2 0x213443a807b111e)) (q (w 0x2d4444185cd09aa 0xec21a3c0a50ace 0x21d403d834709e6 0x220c25485d103c2) (w 0x173426a884d16a2 0xfac67743478ace 0x2fea1d8c56716a2 0x11a62b38b5107d6)))))) (q (q (q (q (q (w 0x258c31c82ad05f5 0xfe4200858f008a 0x2b5c3c28add1002 0x211437784d11012) (w 0x11142ed84050e8e 0x162c41087d685f7 0x202417d8add07f2 0x11a426f884509a2)) (q (w 0x221c64588910bb6 0x23ac43980610762 0x12a426a884d068e 0x140c5a885cd1106) (w 0x223c2ef856707de 0x1b44445888110ee 0xbee05285d103c2 0x4bc1268b2110f9))) (q (q (w 0x1d9c29e861101ee 0x13442ee874707ea 0x1ac2097c0610c6a 0x224458e8b2303ae) (w 0x2bcc50d412f825e 0x6c4488b1d1936 0x21d410f807b15ae 0x174452b8c4f025e)) (q (w 0x1054441888d014a 0x29604f806105f6 0x173452b84c90261 0x294443412f911a) (w 0x173426a884d0952 0x3012052c893025e 0x2eec5d3412f8a22 0x159413a413180f6)))) (q (q (q (w 0x1a7417f88390392 0xbee1738cc083af 0xd1e2c085831509 0xec64448c851b35) (w 0x9d21fcc5d91b0d 0x100617f86a5189a 0x105642c807b125d 0x11a6437807b12ed)) (q (w 0x29223fc6f70b95 0x130c251456581fe 0x15ae2ed8c388acf 0xe5e1cb82f906fd) (w 0x32a22c5cacf0c59 0x57c45b45658aca 0x2bd44ed458d96ea 0x163e03089571422))) (q (q (w 0x28ec3d6883718c9 0x2aba302c0611242 0xdac14e462d83ea 0x1536419854c853b) (w 0x2132358c2b30e81 0x21d2378c85103da 0x80e378820303e2 0x184274869d13fd)) (q (w 0xc5e0b583168de3 0x9bc17f834f1555 0x1d1e5c188d68def 0xf4a1ecc06107b1) (w 0x1842e543d380c2 0x1afe03086be8b97 0x1aea360c0610d81 0x18435e46bb80c2))))) (q (q (q (q (w 0x1b6e03086da8d7b 0x1b722e4c0610b91 0x1841ea46dd80c2 0x1e36030888487ab) (w 0x1f0a3d3c0611765 0x18445747c380c2 0x2006030884a8faf 0x20fa403c0611239)) (q (w 0x18447e480980c2 0x20f603089209043 0x320241fc0611261 0x184422484b80c2) (w 0x1bbe03086ee908b 0x2ff2426c0611311 0x1841fd485180c2 0x21e603089f087f7))) (q (q (w 0x27fa3f5c0610fd5 0x184501487b80c2 0x16b603085ac9103 0x331a442c0611475) (w 0x18439e488980c2 0x222e0308a668e7b 0x147a446c0611441 0x1846af451f80c2)) (q (w 0x1b6603086d8915f 0x3ba47ec06114d5 0x1846a140ef80c2 0x1ee603087b8923b) (w 0x722490c0611541 0x18450441c980c2 0x257e030897c9263 0x21720eec06103b9)))) (q (q (q (w 0x1843d6485d80c2 0xd2e030834a8f5b 0x18ba4b3c0611955 0x1844b7462f80c2) (w 0x1a9603086a492df 0x27d22c4c0610b11 0x18436f497d80c2 0x16d603085b48dbf)) (q (w 0xada30dc0610c35 0x18456642b780c2 0x276e0308a649313 0xa02202c0610809) (w 0x184476428180c2 0x1f6603087d891db 0x9d22f1c0610bc5 0x1841cc427580c2))) (q (q (w 0x27c60308a688733 0x21824fac06115b1 0x1842e3486180c2 0x27fe0308a528b8f) (w 0x29223cfc0610f3d 0x1845624a0380c2 0x276030809c9413 0x2e3a1e8c06107a1)) (q (w 0x1844b04a1b80c2 0x1476030851c92c3 0x2c02258c0610961 0x1842684a2180c2) (w 0x28ee0308cf889a3 0x10020ebc06103ad 0xa9c1eb406180c2 0xcd4382839106f6))))))) (q (q (q (q (q (q (w 0x1c543c28351069e 0xf5e508895686f7 0x1dea06fc0df0d99 0xd4c0a14401907a) (w 0xb8c16f800a9493 0x24265cb890885c7 0x1b9c372866b0d59 0x176c69546ad8492)) (q (w 0x15244cc4a538dde 0xe5436d4a65931a 0x29a626f853094cf 0x29ae4aa87eb12a5) (w 0xd4c550c2ff100d 0x2abe1c685b89557 0x1b6a562ccf710b1 0x168634e8ae30b42))) (q (q (w 0x384566ca6f1089 0x2b5e0238ce081c3 0x8040fe8ac51269 0x2e40328118958b) (w 0x33dc3c74ad983be 0x38c1f888e095d7 0x2ae0558083010e 0x1eec49d8d390a5d)) (q (w 0x28453e81c70c36 0x48414182770d9a 0x77c1778cff01ee 0x2ac67b83c91ad2) (w 0x3b425d892f0f82 0x33fc0aa42839272 0x5fc08c83c90eaa 0x24e407687c10506)))) (q (q (q (w 0x11b413f814c8507 0x245c1d983b50232 0x2ac05b82830372 0x38c0d48aa48507) (w 0xa0c032811903be 0x46455240ab8156 0x2b6403280e30352 0x53a055c0ab0172)) (q (w 0x21c08c88e101ca 0x11b2055c0ab0106 0xd40718d691ae2 0x78457580ab0062) (w 0x2ac56288a08157 0x230429189348157 0x21f445081e303f6 0x359449a41e38156))) (q (q (w 0x78c055887d040e 0x24d20f1c5a50157 0x21640f1820911d6 0x33c449a41e38156) (w 0x7940ff887d1182 0x21640f188a103ee 0x135449f40ab8156 0x21640f1c1e10baa)) (q (w 0x2284100893503fa 0x53408c878e83cb 0x1e3a0fbc1e1029b 0x173c0fb81a915b2) (w 0x7940f080b900ca 0x238408e878e83ef 0x1940f081a901ca 0x1940f0814d03ca))))) (q (q (q (q (w 0x35f456a414d83ca 0x7940f08939029a 0x7ee0f08156829b 0x7f615f83c30771) (w 0x7fe0f281e10369 0x7fc0bf811902a9 0x7ec075878f03fa 0x7dc0a680b718f2)) (q (w 0x5360f280ab03c2 0x21e041808711c1 0x78449c8ab30f1d 0x7ec07287b5010e) (w 0x23820a6c14d03ca 0x53c07281a9023a 0x79403281e10232 0x3b456a85ce823b))) (q (q (w 0x47463c878e8353 0xafc1dc411d83ca 0xf0c0ec8dab03ef 0x464041817f016e) (w 0x2ac0f081e30f1e 0x5340a3811d03ca 0x5362e8878e828f 0x24e405c87c1127d)) (q (w 0x51c0a780ed023a 0x53208ec1e503c2 0x53c072811d010e 0x4760f281e1028e) (w 0xfcc470845b0909 0x24cc07680e5058a 0x24e42c281b1036a 0x794055894303c2)))) (q (q (q (w 0x2ac33e8942828f 0x3b403683f28157 0x7940f08939035e 0x250449a81470156) (w 0x11b407581b080db 0x1b60f281e100da 0x79403680e30f1d 0x2bc01a8031006e)) (q (w 0x24fa036c11d0152 0x1b22055c2c50d0e 0x2ac236836b0656 0x21c07180e51b56) (w 0xc40f2806d0f1e 0x2a405680af006a 0x1b60f28c79023a 0x175a043cc7903c9))) (q (q (w 0x245c08c40a98162 0x1e3c07181df028a 0x47401881e503c2 0x24d2036c08700da) (w 0x21640f282091a82 0x6a40a7406d80da 0x1dbc1038934810f 0x3ca036c06d10fa)) (q (w 0x1c43c640ab85ce 0x250c1ca8142815b 0x4c2057c92b00da 0x1c4c3d285cd0952) (w 0x10543c681c7065a 0x23040368b51125e 0x3594475821910b2 0x19da058c5d1127e)))))) (q (q (q (q (q (w 0x2a0436d40e3869a 0x161444040f38efa 0xb5c07186cc8233 0x50c1998694823b) (w 0x254c4aa8afb182a 0x51e4228add105a 0x1a5c0a6c1590af9 0x51a0bfc2ff0392)) (q (w 0x19bc23d817f1546 0x2b7434d87630f6e 0x189c6108613108a 0xaec2ef8b1914ae) (w 0x19b4373838d1a96 0x2e8c12386a71652 0x19b437382bf0d0a 0x8042e8894c828f))) (q (q (w 0x228c33a814303c2 0x6f41e48b6282ff 0x72415f814313f6 0x1d9c0a386af071a) (w 0x57c5ba41a9962e 0x6c0d483551a16 0xed41c683310392 0xcc40bf81470d5e)) (q (w 0x1abc1da83af071a 0xd042ce4147828e 0x19b437383b50ede 0x2c9c1708ca282ff) (w 0xa240a941a9847e 0x330c4f288c282a7 0x1fec26786d2837b 0xd443a1870b103e)))) (q (q (q (w 0x2df40a141d9869e 0x253c47181e383b2 0x5fc33682a50da2 0x35744228add105a) (w 0x7945948afa83cb 0x7962ef81d50d6a 0x19d40fdc38d0285 0x7f633686af1572)) (q (w 0x7f40f28ab912a5 0x7960bf866d0662 0x35fc45883930391 0x2c6453081d883fb) (w 0x59c113828b131e 0x25f4549837d06aa 0x5fc15286d10726 0x1c543c282ff0bbe))) (q (q (w 0x211456e882d162e 0x51c3b181e503fa 0x7fe2ed88b282cf 0x1b8c34d81d50fdd) (w 0x7fc0ec41d58cda 0xaec0a18b1906aa 0x226c45681d5071a 0x20b456e81fd02ce)) (q (w 0x177c0f282ff108a 0x1d8c0bf82a50da2 0x31540d44167828e 0x19b437186af0d36) (w 0x576541815c83ab 0x2a4c2c683550285 0xbfc0ea838d1a96 0x59c3b1817f0662))))) (q (q (q (q (w 0x211456e8b170e2a 0x6a46a5851a83ab 0x2c7c35e41a98cda 0x19d41ea877f13d2) (w 0x796342861312b2 0x7f635e89eb07a9 0xe3415f81d503c9 0x59c0d486af1572)) (q (w 0x59e0bf866d0662 0xce20bfc35503f9 0x23020d4c33b1a52 0x756495893310c2) (w 0x79652881f3001d 0x129a0f9c767162d 0x25e04b82d5182e 0x212a0fec7090aa5))) (q (q (w 0x143c43d41ff8ff2 0xac40ff428389c6 0x250449689371a12 0xa2634e884c83ff) (w 0x361a158c36b0e35 0x211215dc9e515de 0x28c43b442bf95ba 0x303c1938b70858b)) (q (w 0xbbe17282e11ac2 0xf521d7cd25134d 0x1bb432e43b986aa 0x2f9c639447b8496) (w 0x259c36b8274890b 0x133e17f84e90392 0x26ea271c6170d79 0x17cc1c683950dd6)))) (q (q (q (w 0x2b3c6bd450f8be2 0x91c1218249069a 0x254428781428a37 0x143e6ae83310a36) (w 0x6c28783c51271 0x8244ec450f8ede 0x306416b82e710ce 0x90c486850f133e)) (q (w 0x35744a88249048e 0x90e4d98a6d0036 0x214123cdb314a1 0x26400d4249943a) (w 0x146e26188d48a1f 0x1d2291ca430b91 0x1f122a9c1e10362 0x17722bec9df02e2))) (q (q (w 0x163601086111622 0x1f3c1368d650405 0x15402785528b4b 0x14c02e81b0809f) (w 0x26342be894c80a7 0x154e10c805280ab 0x2f1a10ec21d038d 0xf0454a45d7842e)) (q (w 0x78410c81cb0036 0x17440e387130986 0x4e409a80f70e1a 0x1c322f8cab101b2) (w 0x36409c85f10a36 0x29d40a1451b9562 0xd340a48a130be3 0x1bec3648309065e)))))))) (q (q (q (q (q (q (q (w 0x1b1434082d50782 0x9c09a8a1d0036 0x121c03381390042 0x144c59f84a70ae6) (w 0x1c3427e83eb09ba 0xa401088bd0a36 0x4d655880d90272 0xfac09a84c70831)) (q (w 0x4e438684fd167e 0x25a09acab101b2 0x1b84407801b0782 0xcbe16b85b88613) (w 0x16a415085f385aa 0x25e40780968543 0xe3413d81b714e9 0xf0404b82a10b52))) (q (q (w 0x8401484a7004e 0x2b6c184801b0e1a 0x9c27e8b3f0a26 0x129c2b9870d1622) (w 0x36409c80210052 0x146c50e81351562 0x1eec697852c812f 0x4d404b84c7038e)) (q (w 0x146c05084df01ee 0x2ac406c81390e1a 0x4e401480270b1a 0x148a04bcab101b2) (w 0x1c3425384a9087a 0x1402014c0210052 0x16b204bc0d9012e 0x1b3a02ac055158e)))) (q (q (q (w 0x236443a88c306a6 0x1ef427080551182 0x3dc1e0819d0446 0x4cc001813d09be) (w 0x3645c48b23087a 0x232407a802880ab 0x15400d40f59196 0x1a4425384a915b6)) (q (w 0x36455881330042 0x14cc667851307de 0x161436f4055812e 0x2ce45288a4f11ca) (w 0x129a09acd5d0036 0x4d44788461015a 0x12842548118826b 0x232446c877908c2))) (q (q (w 0x26209ac1351196 0x129455680710f1a 0x287409a8b2315b6 0x2e2407b8055024a) (w 0x25c2998ccf01b2 0x4d659187e080ab 0x195421e838d0f85 0x239432586530716)) (q (w 0x1614565810302b2 0x29444788135149e 0x332c3bc823301ae 0x2e2426f80f7024a) (w 0x7f206bc09701b2 0x225c4b2890b1372 0x10c43c889d0b06 0xa43c6837312c2))))) (q (q (q (q (w 0x12a44d280f70022 0x131c26f80f5132e 0x129c21e80550116 0x2ac406b81330042) (w 0xa604b853301b2 0x139451286410dc1 0x26944ee887881eb 0x131c253802901ea)) (q (w 0x4cc04580210952 0x3645c48ab101ae 0x15404b8533199e 0x494123402985e6) (w 0x1f3c06c80970052 0x14cc02a8a0b0052 0x27445884029812e 0x8bc119865280ab))) (q (q (w 0x2c4422e802100aa 0x25c29980d90052 0x29446d981ce8053 0x3dc03880210ef2) (w 0x1c4c253805581b2 0x22e04b8533038e 0x14cc045849f0035 0x32c5c8408b812e)) (q (w 0x1a645d68043062a 0x443c6837310f6 0x2384036893d15da 0x211456e88df125a) (w 0x251206bc64d0ffa 0x18e415682910782 0xc0417f89c50c7e 0x1ff44228add0d32)))) (q (q (q (w 0xd344d740f58c9a 0x271c1e086cd12aa 0x27ea081c8910ab6 0x223c1e08afb0eea) (w 0x1f442e581030bb6 0x1e341b9804301ea 0x3dc0088125027a 0x2c5c3b3883d0faa)) (q (w 0xb5207ac5dd144a 0x8bc11c823b05e2 0x12a421a80d701ea 0x1c4c02a801b094a) (w 0x36426f80f7038e 0x114c1f9843d0a66 0x117c1798a2509e6 0x2ac401485dd0116))) (q (q (w 0x2b206bc243012e 0x17dc38684a503ca 0x14cc06c80f701ae 0x25c045845f09e6) (w 0x15425240ad8486 0x2b425d81c70e26 0x22c22f84f30a66 0x235202ac243012e)) (q (w 0x1543bc8021081e 0x22c229845f07e6 0x90c04b80d909e6 0x18e459e88d880ab) (w 0x22e32687fd173a 0x22c21e850f094d 0x234c26f8b89157a 0x14cc06c88d11192)))))) (q (q (q (q (q (w 0x232c02a8029012e 0x28dc36788d88117 0xf0446186e1143a 0x235460184c70cf6) (w 0x289430480270122 0x22c3748b890bba 0x2ac406c80f71182 0x15401480970a66)) (q (w 0x26641aa86ce8117 0x1a744ed40ad8afa 0x2b605689590cea 0x35e4cd857d12b5) (w 0x3d6499857d1255 0x1b8450e80d7015a 0x19ec24f83c1087a 0x18240488c030c26))) (q (q (w 0x26ba056c4c70bba 0x15f44cc80d786aa 0x19d442e8b168207 0x287407ac0f50206) (w 0x127c5c98cfd087a 0x99413183c10126 0x244412684c7015a 0x2b666783ef17be)) (q (w 0x992081cac706e5 0x24601383c10122 0x175c048859d0205 0x2b6c04284a700ba) (w 0x9c0998bdf015a 0x2ac426f80f71222 0x177406c8b890116 0x333c28983ef0052)))) (q (q (q (w 0x9e02a80970a66 0x14e0f080530b39 0x3d436286810831 0xb545ef843d00a6) (w 0x6c049849f1726 0x243c04584df01ee 0x144c1f780d91712 0x289402a8533199e)) (q (w 0xa42ee8097004e 0xbfc1d5405d9562 0x1f4c47285db108a 0x11ac5fa88e10fee) (w 0xfbc06c84df00ba 0x289402a8533199e 0xa42ee8097004e 0x1e32013cd5d1562))) (q (q (w 0x23c04c800f03e2 0x36407b80710042 0x1566e784a48053 0x25c29980290462) (w 0x152014c243004e 0x11ac25340558486 0x17602a84a5096e 0x8409984890135)) (q (w 0x2ac406c802900ba 0xa601380970a66 0x194a02ec5cd004d 0x8bc119805d093a) (w 0x8601480d90042 0x129426180d90fc1 0x25c2998021004e 0x1dbc55786e480bb))))) (q (q (q (q (w 0x177c16a82d718f6 0x5f40fd81b6810b 0x1bc2e881e1043e 0x13145bc8085052a) (w 0x144428984bd0986 0x2dca042c2430336 0x904417836f0d92 0x183c512864705aa)) (q (w 0x2c441e0819d010a 0x130c26288bd094e 0x90c252819b0a22 0x8402e81250036) (w 0x2ac406c82f30052 0x8601380970a66 0x13c03a8553094d 0x23541e080f48053))) (q (q (w 0xa42e881490d92 0x66c26185130a22 0x129421e805f098a 0x6c049849f00aa) (w 0x9c01080030266 0x3dc55880970a66 0x8612180d909be 0x9e2e58a7f0a55)) (q (w 0x14d4010c3410041 0x13e12183f28053 0x2daa02ac2430335 0x90c5df405d8486) (w 0x36121800c80bf 0x1a005c2430015 0x90c61040078486 0x22e1218388810b)))) (q (q (q (w 0x17da048c24314ad 0x90c56f40978486 0x26e1218c968133 0x30fa056c2430815) (w 0x90c5f640f58486 0x4ce12187c08207 0x12fa09ac24317b9 0x90c15c413d8486)) (q (w 0x67612184ba8337 0x170a0f2c2430ea1 0x90c12c41fb8486 0x8c6121868283fb) (w 0x36a11cc24316e1 0x90c17140db8486 0x21e121808684b3 0x23da121c24305dd))) (q (q (w 0x79c088862f13ae 0x30bc010892483cf 0x245437b811e84cb 0xe343e44291872a) (w 0x5fa15cc3b90543 0x1f24309838d0386 0x2caa171c6610d0a 0x251415f83df07c2)) (q (w 0xbc638886ee85df 0xbbe17783c11225 0x1932184c3eb0121 0xe4c22b436f9246) (w 0x116402f85788713 0xbbc1e2892c80bf 0x5bc0e642ef9226 0x4cc34343ab80fa))))))) (q (q (q (q (w 0xf8634781ca87bf 0x17ec34c83f50691 0x7344eb83d88693 0x1afc35084cc87e7) (w 0x254699440b8d82 0x172204acc3708ba 0x13cc027440f8956 0x15ec29f819688af)) (q (w 0x11ae412804e88c3 0x14e2073c4f501cd 0x3594438448988ae 0x272c5268956893b) (w 0x235225dc9cd127e 0x5c3d144bd8786 0x8742a3804302d6 0x13a4070878d06e6))) (q (q (w 0x158466740e185de 0x9a41e944bf87d6 0x196432b86d50e3e 0x32c0ad817a87a7) (w 0x7445428793066e 0x18e4026848f0882 0x26c435183d314a6 0xc5400e85db1206)) (q (w 0x30144e6401d85de 0x21ec34c8975003a 0x14f426f80f70042 0x30542fd84bf0a6a) (w 0x108c3098433069a 0x106436286c907d2 0x1ff44df89c50bb6 0x2114416864d15fe)))) (w 0x235458b84c10f0a 0x17ec21386ba803b 0xed46c440218c2a 0x9b)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(2,927828394523099279),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(13,174),(14,75264635363111205252817054),(15,1139477232084254752),(16,113652235457531251960594505),(17,936862535436583047),(19,240186967199498103152342990870),(20,118211393142935),(22,139104932528309),(23,14429577351),(25,4612231002364838346784),(28,8892249488366194991249),(29,13208413748962376736809),(32,136905372278937),(38,76473265746556739791331473),(39,14228750536),(41,8265055662617587179553),(42,123709286916303),(46,1013428127887089814),(47,581898015085780434982102319242),(48,986352094028423210),(51,139104932995150),(54,12214255649),(58,86871888756769),(59,7890565457472423925014783756255249),(60,7017961338679986557122570189225990),(64,193138594659002634868287946758),(66,1139547610761756872),(67,68007981018575742337949832),(68,7674638256168789745799),(69,1139547060938899656),(72,16175079636),(74,76171182131347190535807111),(75,132505379938511),(76,1085495068646342832),(77,98967590625448),(78,436899746691670033),(80,14362787926),(82,123709487775768),(83,309514329630048393312789061646),(84,1013397886820524169),(85,9187564030580252598417),(86,8080642294766793973914),(87,1135009372893020214),(88,123707273224246),(94,14362001441),(97,2028436574840827119644608366379039),(98,11437508292489815449622),(104,9187577559522016379086),(105,1139547611097325646),(107,4464377808454443851798),(109,15101231311),(111,9187518998431128805529),(112,2069045967446364228017054028128278),(113,12415533088),(115,64987621918987124745617555),(116,136904701190297),(119,32989308600346),(121,1445724207648178236),(122,9335174030111238922385),(125,9297870661063897899023),(128,8707921672962785812686),(129,1121498023584948377),(139,118477903405421912725274630),(140,563003285842821152),(142,136904768364576),(143,1441220604195110944),(145,1558296054712688666),(149,8080633274921410183302),(150,968361341193633816),(151,9335133493864758403276),(152,827030392371196752716760342545),(153,132505379938449),(154,1121528812528042168),(155,12618009843415447429145),(158,1139547610023583932),(159,113808983597131),(160,203426094538802),(161,4026990624),(163,1139543211574140983),(166,120410079911963),(169,70426718083504490834690182),(174,792356586808438597562869219360),(179,139104395567159),(186,122407096840672632358789126),(187,1540281106246066246),(190,136351656902713),(191,4464634540573118095392),(197,111834272102212214442049566),(200,1008919576832491553),(204,539798683504857145659517730962),(205,98967926169768),(206,116562259992721),(208,846849518089044367295929499720),(209,1053965468711075873),(210,8670902071378999722038),(212,93702598165047054264844328),(214,10551929453568162258958),(222,93698613920545754631823398),(224,247725469376651278),(225,139104396075125),(227,428),(228,32989308706842),(229,1288047087694594070),(230,1288047087694594062),(231,1288047087694561294),(233,86446239720617418101612566),(234,65893320177534707198853134),(235,4612231004014105813047),(236,503677388511116228506872133475945861709858),(237,128107534688406),(238,270246216292581401),(241,33801217541072637030183854289085883025361824137248),(242,9335137998014544224463),(243,3209999211993493659677),(245,8560329705974331482318),(247,1008926173902356513),(249,311),(251,1135011022429913265),(252,123155772538913),(253,98967590600871),(254,1067469673812541582),(255,62478746290120708636058139310286241846),(257,86871620321313),(258,8670987648569691291822),(261,68727597629496),(262,716158662482206859),(266,8486484175187554713800),(270,47834259308566),(278,91819019944070),(279,94018043199622),(280,76473450479738995181469876),(281,124804368777350),(283,14905419600110310195234),(284,9187564043223227007144),(285,95117554827398),(286,9335151512111961227470),(288,131953543487632),(289,1121528813869998255),(291,8264852994036614610977),(292,67707483562114764608946209),(293,194620672491619),(297,1324087979945549830),(298,1324114368224616454),(299,1121523314097250473),(300,810745251450986635),(302,1040455772629557383),(303,96722109187342873920225336),(304,1139547610493149365),(305,1035927981128999046),(306,15503909071),(310,86871888822305),(313,1612345298024603689),(314,7785300018),(317,111611974123661),(318,9150666051479267893455),(320,2028481148238286038349670804348957),(321,53882311598165),(323,16712106153),(324,4612231001816558919705),(328,792376530431646579293084377120),(329,1342130966025822218),(332,123155504037921),(334,136903493329049),(335,76473708761182573218447534),(336,139104396075069),(337,1053944578930204810),(344,75262495293066586417733690),(346,1414190210337841178),(347,4612167953621134729247),(348,96723400707168341942788128),(349,29622040279825436851494950),(350,1085481322133446801),(351,371),(352,1121528813870252205),(354,309521583221999196218746953783),(356,37783396411922744837668895),(358,584378731421040985658298343599),(366,30225064172449968842620944),(369,76473450479711500879978528),(375,67),(376,359),(377,116009685147786),(378,1115127104275570395223909618900013957127421958),(381,1085495067438080145),(382,119860996235419),(386,11289668611578937106450),(388,16175079625),(389,100067639189650),(390,8265123232005697019962),(395,856757880895007686586643243027),(396,123615100291544634567647238),(397,1819518574713471015),(398,108816532174561988472799270),(399,2629947),(400,1080981022584717456),(402,815239503753166984),(404,199018785882147),(406,963870386419859479),(407,11878760480),(411,117570471193471488694116358),(416,159),(417,287),(418,36574286156395326617550880),(419,117269494288334069109948482),(420,916183835864812461557218558002),(421,12986944727088460570656),(432,614054529363309102598229131288),(433,1085497266461343889),(434,6752269527285920612497),(435,9335174030106943537182),(439,6577340466),(440,136351858475181),(441,17594266632214),(445,71952335094390630085134960507564015639),(450,118211392749703),(451,9297978754050212732982),(452,1414162721943052317),(459,1414162722144362522),(460,14020088509751536082989),(464,1441220608355901472),(467,2515266397298923014271456770277404),(469,10551947481160811274251),(471,9298276029017134923869),(472,123155503128600),(476,1441218405239021600),(477,138551150198940),(478,1085494517749383337),(488,3568255355678995814374085643310471410817900550),(490,175925887434784),(491,131953878859837),(492,175925618933792),(493,72845344589573134576918664),(494,27506087995559712257204238),(495,1085497266796888209),(496,2213861508018545573910),(499,14794739153262386675778),(502,138555176919241),(504,5903665253401217884300),(505,2066251526631850197006),(507,9187577554025263587538),(508,13651612981694099316791),(509,1441184319908610073),(511,1121523862779265176),(512,321),(513,13355924648406880313355),(514,58830449360938),(515,12027736546106405347334),(516,616566986089566315569118585039),(517,7626485623293390492850671692644386),(518,1139543210634641553),(519,12986944727638216384544),(522,7600878292668978028559),(524,1121530463741853896),(526,8523413693231168536710),(528,1049465171377447046),(532,117570471175457090184601610),(540,131951999713313),(541,299611714755715430779455815696),(547,1504317179809054734),(550,12175256455500821782538),(551,262473514573408822846990909450),(552,1058459725644292241),(555,986406530055766216),(560,8080583733674698309770),(562,8080619762471717273746),(564,9150512881256066441231),(565,986406529585987784),(566,819754099772031030),(567,1630361895557537869),(569,1639378441399263276),(571,139103993348269),(573,4021867645710920941612),(574,129207784546474),(575,12987052816778656350240),(578,76171514199764864320848078),(580,986406529585971350),(584,1504246261309063238),(585,129207314800794),(586,1504246261309063182),(587,1666450067412107287),(588,1504245711217672206),(590,1135030811692597264),(591,932356186829086859),(600,20771641853318679663114797128268120081),(601,8670956121173276352647),(605,96723363845208145057464352),(606,16107659294),(608,3547423),(613,1666466559482978354),(614,31738066224962816346259490),(615,4612095893826194300954),(616,481935193277063238),(617,1080981022584717469),(625,13872496542763081728041),(626,1139547611030405333),(627,26125345419253054536899987026500122338348176130054),(629,75264524642109967228846253),(632,12470404365078758055954),(637,9335137998014275821766),(646,129206643695786),(654,1012672735531866478068896120864),(655,29319845736439718850330655),(656,1117021357562339383),(658,1135043456143368222),(659,136905372786869),(660,1540279456911474758),(662,1540279456911474710),(663,1540279456911376406),(664,104576031409769848825667615),(671,14698496147),(673,139104865886413),(674,1966110),(677,7896044216647773003834),(678,57494912166266088324436131545224568858),(679,124528251687765581783891993),(684,68726725247035),(687,2434136767347830231678982132613144),(690,1013393482733314071),(691,1085491219147604110),(692,139104596959389),(693,13355924651156800397354),(694,1080983769818849307),(695,1558296054712582170),(696,1558295504352788506),(703,8265082710607321956496),(708,1193225992035504769351963476334033625973735442),(709,76473745650164370754699433),(711,1080966175754780720),(714,123314123386407213708361757),(716,123314123386405015691821122),(718,123155906789409),(720,517249969361679782842093185660525251887132),(722,10604445729),(723,563013731606028348),(725,12987052816778052313120),(727,563003285104230429),(728,7932820613957418115208),(729,1139543212648112304),(730,960738189015586722443776229393),(731,94906506713487256108621874),(732,4026925088),(733,139104932765865),(736,8264852964895730442270),(738,1058460275534078091),(739,8276094665860160089353458796740640),(740,1585320401323032608),(745,123709018054809),(747,5792971277609987088523),(750,1917155),(751,1884387),(752,1044962122311000233),(753,48384350666774),(758,124806650757288),(759,8892168412026620747834),(760,1135009371148189728),(761,6457126129003991105568),(767,13208332681419566997542),(770,4612100399624912068634),(771,15235342503),(780,64985297241889629805297678),(781,463919145969901590),(784,68727597793372),(788,1121528812326477993),(789,76473708761182573218447543),(790,54408192818277211983061025),(791,1441184320109928477),(792,9150670557827942711496),(793,1139514620849135674),(795,4612231002364771237920),(802,1121528813870227632),(806,416),(808,1062978719843696715),(813,4219253764885110406635521900691482),(815,72846488553454371031695569),(823,1121528812594897041),(824,1040455773166362759),(825,1135039063399416012),(826,1116994974383554617),(827,3758489632),(828,1135039063399170220),(837,32947139713105627036581922),(838,1139539913509396685),(840,118211460325511),(850,32439284351002),(854,1139543210299195573),(855,1139547061341356205),(856,32947139636544433706827810),(857,138554908508340),(860,1135043459364593742),(861,1693419988130267224),(862,1693419988130267192),(863,1693419988130136120),(865,37781108803955435071840278),(867,1121530463808970936),(871,4611951761595419590678),(873,112443752373287389384572978),(876,63140865388218089759925032312006836290),(877,1711436585663037500),(878,1711436585662906428),(887,424),(888,563016480452206679),(889,122105197404644304371384354),(890,450647957179610338971116322833),(891,777458384895057663468750954545),(892,2213825479221526577166),(894,14351864145614343323654),(895,8486466158039661658246),(896,14499438098204019736582),(897,14647012050793696149510),(898,14315123789751604543522),(899,14942159955973048975366),(900,15089733908562725388294),(901,15089887040847405711394),(903,3449143),(904,3481959),(905,3514655),(906,3547451),(907,32040223802813787805122570),(909,837768498281513018),(910,3481873),(911,72538648572195291275821096),(912,3186967),(913,6789217058629136621718),(915,1058470171138973835),(916,503638508511075218679651362702857299361826),(917,9187527987488173162550),(919,3318043),(920,28723388447),(921,3383583),(924,255044967754003262176997064721),(925,32947139713105627372126242),(926,355801964828901393),(927,14499591230488700059682),(928,32947139636544433371283490),(929,14794739135668052885538),(930,129206173704365),(931,9150296712870456139806),(932,792375319070627035314632597536),(933,3186983),(935,1751932143837470730),(939,3186995),(942,3350835),(943,1085496717980852429),(945,139104395567261),(947,3547447),(949,3383611),(950,3416379),(951,1843233),(952,1085496717511073962),(955,2515266397298923009767857142906908),(956,711649014735487006),(962,3547457),(963,1117015863494377505),(964,1058470171944542347),(965,3187015),(966,17594266599438),(968,14942313105852063088706),(969,15052993570294320398402),(970,127008022642823),(971,14698078355),(973,1085485721589465289),(975,554663030920027897868583698464),(976,7416298266895443984529),(978,3514703),(979,29319698144468883111936022),(980,128106460790951),(981,3285329),(982,50583642456090),(984,3318099),(988,29319845736440270485192726),(989,3514711),(991,1058466322848489614),(993,37782916774058281973399612),(995,56826413324833400894414988),(996,139104396075196),(997,3514715),(999,123155906756641),(1000,1053968771675086944),(1003,53332488683552),(1004,986372986695770134),(1005,3514721),(1006,3285353),(1008,131951194357894),(1009,5756041752418271895585),(1012,12618036867212570648598),(1013,58830784872486),(1014,111834272372428192084607026),(1018,1116972981198831736),(1022,3416427),(1023,8634112141279569002526),(1024,3579064710499651502097),(1025,1121516168144158866),(1027,30790016974870),(1028,396364600662482975),(1030,29922832695026112912244742),(1032,1666400589724663858),(1033,8265127720761850642528),(1034,9298167939323516395550),(1035,8264983605023549251617),(1036,67133518578305132504567109716080394274),(1037,8855486617253091852491),(1040,27506272499040244306853919),(1044,792729752825872427),(1045,1666395640378646583),(1046,3449191),(1048,120410953367699),(1049,10551929453568162258970),(1050,27808651491856696322809878),(1052,68727597662268),(1053,67706339863979995392180257),(1054,413),(1055,66528238829624),(1056,3383667),(1057,708177871660773688811612012558),(1058,420),(1059,129757607059595),(1060,792729753094307879),(1061,113652309244507546731610184),(1064,463920795304517711),(1066,563003285842886688),(1067,12212194965348715659298),(1070,1072108970797892674968132771862),(1071,1139543212648169648),(1072,409860003831472142),(1084,53332220182560),(1085,7785431122),(1088,53332488618016),(1090,32989308665882),(1092,1441184869798633497),(1093,58830784905258),(1094,9150404802557564420126),(1103,75264192001658714507755542),(1107,16926990841650492131688462),(1111,206716307021912),(1119,139104932921525),(1122,8043708259925788049435),(1123,720662261975318555),(1127,37781108803954884980383758),(1133,38219138714800128892264596842663231622),(1134,129207314858189),(1136,819735405792378934),(1138,837749804301860922),(1140,927821796849270862),(1141,15100797085),(1142,12987052816778924843040),(1146,75264524642109967161540760),(1147,10551803340134145040406),(1148,120410953392282),(1150,436899196801646618),(1152,1058470170803470504),(1154,132506251927697),(1156,37782326473739374294351901),(1159,119861197529289),(1162,1441220604195176480),(1164,120410617774219),(1165,128657559011467),(1166,1441182120080048145),(1167,542278794823679445675146977338),(1168,355801964828868625),(1170,127008023109782),(1172,1139531116543705242),(1176,66527433523256),(1188,9150593984536695742522),(1198,132506251952273),(1199,409860003831472150),(1200,409868250168680467),(1201,1441218403963764753),(1207,2176931990524217401358),(1213,8043744286519219970071),(1214,1441184320109936669),(1215,203424282624101),(1216,792729751214448679),(1217,2028471242300489109506482273075206),(1220,409845160357371918),(1221,247614305056154502556540813318),(1224,2515288694122941222529935329083398),(1237,819742001720664094),(1239,2176968032515577339926),(1243,1504253408134668358),(1246,8523413693780991590574),(1257,196819561537571),(1258,113813011112078),(1260,68723436552224),(1264,708176663915671796788658708502),(1265,1008908581313396769),(1266,1396148323836420134),(1267,8043600154838469697559),(1268,3449209),(1270,8264979067335235330075),(1271,26599578080260235488083990),(1272,29319698112917294823981070),(1273,1585320401054597151),(1274,62266394973562410019053594),(1275,1085491219147350155),(1276,68723436568618),(1277,1396148323836420118),(1278,136903225057464),(1279,67797767440828522424378892325744795677),(1280,2454431560583041301546289728946210),(1281,5829873738865894187050),(1282,53330005327897),(1283,129207314825423),(1284,96723216208173269390852128),(1286,10551785325185745502233),(1287,120406859178123),(1288,131951864815675),(1289,76169189635252962353954964),(1290,86446239720617418101612558),(1291,10551947470165694996494),(1292,1121523315976626377),(1293,18438295717155610491609113),(1294,123155906691105),(1295,1396182408629731366),(1296,544988887064903712),(1297,1116994972370288697),(1298,1040455773166624934),(1299,8043618172539877081231),(1300,37782510797050629058805791),(1301,1139543212648366288),(1302,1139543212648317130),(1303,1085495068646301872),(1305,2892097),(1306,3481935),(1307,1116992773749678110),(1308,136355549462585),(1309,114859759901061978576609312),(1310,309514329630138465305336471574),(1311,707150362641645626),(1312,1121528813870399654),(1314,2842939),(1315,37781108803955435071840270),(1316,32989040082969),(1317,66524144861216),(1318,11806479223651947700256),(1319,1134987379708313724),(1320,1008886590141939808),(1321,59380809392170),(1322,1058470171944280203),(1324,544988887132012576),(1325,132502963167313),(1326,544988887400448032),(1327,7505368117057443985594019069214804),(1329,3383607),(1330,9150593986729276547159),(1331,1711436585663037499),(1332,104579868404599722252656671),(1333,8634112156669644849190),(1335,3449175),(1336,554652754017426409053639278728),(1337,30225285546889652440727562),(1338,138550948626493),(1339,2547999),(1340,53330340937759),(1341,1396148323769171990),(1342,9150593984536427307062),(1344,3416445),(1345,1117015865104793657),(1346,14315123807345938333762),(1347,1121528814205796553),(1348,120406859243667),(1349,12617969311018801094687),(1350,7600896314770914394139),(1351,120410952876179),(1352,18136064257745605194104854),(1353,1414163272303042586),(1354,1080966175754780699),(1355,3416411),(1356,4422030815271715945757926849896587),(1357,1139547611097473208),(1358,12618036865563303231567),(1359,27506272463000450896314394),(1360,32439351566358),(1361,123155772473377),(1363,32040223802816536584192010),(1364,26296202859679909463449614),(1365,32439284211734),(1368,183),(1370,381),(1371,837756402579759239),(1373,810742502202261534),(1374,1053929181136314398),(1375,16107560990),(1376,9335169526511208620205),(1377,1139539913509036205),(1379,8043618172539943247899),(1380,132505111175335),(1382,343),(1384,927827290380279867),(1385,69521278376644494559953030),(1387,12765556774403601195019),(1390,3449203),(1392,1139543212648366256),(1393,1711436585998450748),(1394,833263249520951440),(1395,8043618185727237677083),(1396,4612208486565724749856),(1398,1053968768856514614),(1399,3039543),(1400,7674750867052342616200),(1401,9335137998015349252265),(1402,131951999811617),(1403,111834493805477350518472754),(1405,1053968769124950074),(1406,1445687919737495574),(1407,3416435),(1409,4543710409148386094868209466605594),(1410,8892141388779454971934),(1411,1085496717980590253),(1412,120410080518283),(1413,1414162722278686746),(1414,129207314391179),(1415,129207784136843),(1417,72846488503903778604712080),(1418,1008923428546789520),(1419,432),(1420,1139543212648317098),(1421,1932087675817869326),(1422,139104396075189),(1425,139104597450987),(1426,13892706439),(1427,1121528814205984944),(1430,13651135607830917881938),(1431,14362820694),(1432,1139544862318485692),(1433,1013396237485088799),(1434,16980582581),(1435,16980082805),(1437,16980476085),(1439,134704537428114),(1440,139104932954293),(1441,916146359718113004724490223646),(1442,131956429013025),(1443,1085497268072161425),(1444,127008224501961),(1445,139104932995279),(1446,1139544858627047580),(1447,9335174029561348849864),(1448,16175079631),(1449,118211795427475),(1450,1058466323049865370),(1451,139104932765884),(1452,1121523315976298665),(1453,1040449725315760270),(1454,1058466322848080019),(1455,10604478497),(1456,86441553801713007995387935),(1458,1630431714076123171),(1459,851282596235452572),(1460,1013423729169260689),(1462,9150422813659485626426),(1463,113810057953313),(1466,16643981342),(1467,16710967353),(1469,138555177107668),(1471,12765709898993713274909),(1472,1117015863091470423),(1474,13651072556336153288754),(1475,1049465171444646094),(1476,134704805863570),(1477,129207314784410),(1478,199018853261347),(1482,72846488431799447536992288),(1484,136129065463146919049809389030130734678022),(1485,86445058993852977741291542),(1486,563003285842837578),(1487,2028466290842674116885172300431366),(1488,127007620407462),(1489,16980541613),(1490,1053962723422486732),(1491,10551893412126692392977),(1492,96768433111182),(1493,31738066265495212992593954),(1494,916185040805901156987932467227),(1495,75264524642109967967109296),(1496,1121528813870252208),(1498,76171514199764861837590708),(1499,916185044938224044823510736923),(1500,7018293135022669957784852675117087),(1502,1135044011470151891),(1504,8523382168583599734931),(1505,139103993176252),(1506,900821639964467334),(1508,1139539913509298381),(1509,9335137998015349260457),(1510,26296202859679909463449626),(1511,37480722140563735033741346),(1512,12765561280205473407007),(1516,131953878032435),(1517,10551893412126692425745),(1521,1103511116020621519),(1523,138555177181385),(1527,14430126215),(1529,114363102478471),(1531,1540278906014392339),(1533,1035946125889749192),(1535,71032878391039350506381512),(1538,1139544862251368652),(1540,136904701657257),(1542,1040455772629491847),(1543,136905574195431),(1544,10551803340134145040398),(1545,127008023060630),(1546,1612347497450889254),(1549,891425031574011810672575840326),(1550,1040445326933483655),(1553,1612416766616289350),(1554,11437373169657520209951),(1555,9298240006267967209642),(1557,118210788843673),(1558,9335174029561348923596),(1560,1121528814205984976),(1561,1116991675178483832),(1562,792729752825061391),(1564,13355924648408021327914),(1566,15089999657227509891106),(1569,6715326496793754263686),(1574,14697521179),(1575,1139547611097522389),(1576,9187564045425672847533),(1577,8670987639219748421766),(1579,138554908500148),(1580,100949106403997718168084494),(1581,130306826453197),(1582,30225396254380090508771338),(1585,16712007737),(1587,14698496027),(1589,62871780292669494613074056),(1591,32947139672586426409041964),(1592,120410886234317),(1594,14430027799),(1596,123705595469969),(1598,8486430102296889712670),(1599,15101198369),(1601,9187500967539139477657),(1603,16711614581),(1605,76473450479738995181469900),(1606,16711065657),(1608,139104865845460),(1610,901329760961706433388141428779),(1612,127008022667399),(1613,139103992914077),(1614,927840490828922958),(1617,75264524642109965081100456),(1618,1630361895557636173),(1619,1139547061341741268),(1620,963853886832238615),(1622,1008905284121591904),(1625,9298240006262598221958),(1626,203424885522482),(1627,1504317179809054790),(1628,963870386016215063),(1629,14429085719),(1632,1085495067438088337),(1636,94911671576630870917136428),(1639,119861197570246),(1640,118210789040281),(1641,1085497267669303441),(1644,1085494518957662409),(1645,1044962121573015718),(1649,2515266406971510306941989988876316),(1650,127008760971369),(1651,111838108835818465202454612),(1652,9335137963375833579550),(1653,1085496717980950733),(1654,14698102859),(1655,8486488680436583743688),(1656,15100797081),(1657,8634062632476437233868),(1659,15100747921),(1661,16174686377),(1665,1121523866068074670),(1666,12765628834200420605963),(1667,1711436585126035516),(1668,122408351372412926619615298),(1669,1116992773615460380),(1670,86446276168209071780134943),(1671,139103993151661),(1672,120410952933523),(1673,123315045737123898500644930),(1678,16107561014),(1680,15101173963),(1681,8707921672962785788105),(1682,9298276025712023183453),(1686,129207314800787),(1688,11585046203638290464813),(1689,1058466322915647623),(1690,1085487920612253835),(1691,86441406191729420733243409),(1693,139104932503705),(1694,10884029392041627942946),(1696,15100780697),(1700,14955417426364607916704153666395979791),(1702,12765709898994048819229),(1706,1540340480075300951),(1707,1116992772810154000),(1708,1062978719373934731),(1710,187),(1712,136905372786872),(1714,15100780689),(1717,2535548817784198423396314847182882),(1719,7563885732483294199953),(1722,13872496536165609562167),(1723,16616688715104353277841031299877453839),(1724,1117005969499996217),(1725,9150404814659709632569),(1729,9298280511173198815356),(1730,131953476337832),(1731,13651032017342168522807),(1734,9187500967539676381337),(1736,981871590654828571),(1738,708177872841491411418101317646),(1739,6862891436128740794384),(1740,131951596675105),(1743,27506309415035391927640086),(1744,9298140900131283918875),(1746,131951596871737),(1752,1035914782559707169),(1754,24830951459),(1755,1139547061006033046),(1756,851282596570955932),(1758,1139544856949137563),(1759,120410281820299),(1762,7859263322892843270280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89411585ff11f5 0x5ee2a4847e82b7 0xd1a0e8cb1516f5 0x1c4c25683ab0852) (w 0xbbc0e388790fae 0xd1c21384d0862b 0x8c21e9c2ef0b7a 0x29dc0e54231963a)) (q (w 0x76c66d43e98676 0x37e1b480de884f 0x8642d8828502a1 0xf5c0a1428581ca) (w 0x23541eb81dc86d3 0x20cc29c898683bb 0x2bd41c487730e26 0x235406e80d502b2))) (q (q (w 0xbfc0c288b5031a 0x63649f819312ae 0xa9c1378d771821 0xda42c7871305f2) (w 0x71c1b9888501de 0x255c46a89b11206 0xbbc57a83d7116a 0x6c1e2818c8327)) (q (w 0x178c2468878831b 0x10ce0c6857886d3 0xcfc18d82510e0d 0x11061778111184a) (w 0x26fa0c9ca950325 0x176c12684350c1a 0xfd434c833f094a 0x211410e8aff0e1e)))) (q (q (q (w 0x261c26f81110c9a 0x27141e488d509f2 0x34740c684930bba 0x10d627b8453009e) (w 0x114e17f83c112ad 0x1c421a83c5127e 0x15ea247c18d0af6 0x3474229818d086a)) (q (w 0x123c21c878c886b 0x24fc0888435011e 0x261c1e488d5078a 0xf26219801b09f2) (w 0xd4c07f81ed0d9d 0x114e2ed89c4886b 0x15ea043c0a9010d 0x6c4161808704f6))) (q (q (w 0x21e07282190366 0x23dc39a876d0711 0x2a646a88b515ea 0x6340548a89010d) (w 0x702043cd5d12ae 0x174410d886d00f6 0x2a649f82ff12ea 0x224c0548a9503b9)) (q (w 0x24fc17f8111010e 0x35744ab83c91562 0x2202043c98711aa 0x95425583fd136e) (w 0x1c1c384874d0b32 0x1e340b6807f06d2 0xbbc0e387a506e6 0xcfc13581f50153))))) (q (q (q (q (w 0x30442288070e1e 0x26944ba89b11206 0x255c17f83c9010e 0x23544c381111aba) (w 0x306558893e810f 0x13e42194087810e 0x25f2043c341010e 0x2340ef418d95fa)) (q (w 0x10dc2ea408d8422 0x6c62d88285007a 0x255c2b682ff07d1 0x70667b85648367) (w 0x30e20eec11107c1 0x772108c445192a 0x14e20eec93f1472 0xbbc381427b8236))) (q (q (w 0x61778000850b 0x1c22161c2ef0e0d 0xbbc67143e185de 0xf9e17783e68867) (w 0x2a1221bc2ef0f21 0xbbc3c9448f85de 0x138617786fc897f 0xc6227bc2ef0e01)) (q (w 0xbbc500431985de 0x14061778c6e89fb 0x344a287c2ef1a11 0xbbc214451b85de) (w 0xcde17783368853 0x1b62291c2ef0b29 0xbbc6a4452b85de 0x5d617781748a67)))) (q (q (q (w 0x16222a9c2ef1321 0xbbc17a457385de 0x30e17780c285eb 0x16622afc2ef0abd) (w 0xbbc140457d85de 0x20617780808503 0x27fa2c4c2ef0b8d 0xbbc1e8458d85de)) (q (w 0x1de177807687a3 0x139a258c2ef0961 0xbbc6b544e785de 0xd1e17783468b1f) (w 0x16822cac2ef1731 0x7d425e42ef85de 0xf0415e44bd934a 0x16660dd8ac6857b))) (q (q (w 0x2a620f4c1e90501 0x2ccc03a42818012 0x3ba2d4ca1d0b43 0x236c37345ad82be) (w 0x15d427981fd1676 0x2ac402d81890782 0x24c001845f16b6 0x1b449b85728b7b)) (q (w 0xbe418188c1127a 0x99c44281c90452 0xc126826314d6 0x177c3c485f307ea) (w 0x16f453a8159093e 0x2ac402d8b6f0782 0x63c049845f16b6 0x98e22f857b0312)))))) (q (q (q (q (q (w 0x32e4133cb8113dd 0xcbc16343c194e2 0x7745ac829d0016 0xeec339821f11aa) (w 0x177460285d114ea 0x15425b8575167e 0x128c004856716d2 0x98c37f8ab10142)) (q (w 0x56422f80030126 0x2dbc028819500b6 0x17ca028c189031e 0x246c59f86c50f52) (w 0x62453a805b0012 0x98c558849f032a 0x63c5b7845f0126 0x2ef42ba40558312))) (q (q (w 0x2d2c6388b4e853b 0x117c04989d500aa 0xcb4133405584c6 0xdc401e83c084cf) (w 0x1b9c46a83b7047e 0x27540fe819d1676 0xf605081390946 0xf601e83ef025d)) (q (w 0x9c097c9ef1195 0xc8c0a8832d1702 0x144428986e5169a 0xf469a80970442) (w 0x127c1fa857509be 0x117c04984a30952 0x2409c819502b2 0x6240c78b6f0006)))) (q (q (q (w 0x98c050805500a2 0x166c57440279562 0x236444c85251196 0x2f140a8403d946e) (w 0xf413385131b8a 0x25c48d82210142 0x127c1fa89d51a6a 0x56422f80930946)) (q (w 0x2dbc00180090272 0x98c02a8051031e 0x6240138a751562 0x1e9c097403d832a) (w 0x223453a81dc80a3 0x1540138a75007a 0x56455882630142 0x6240c78b6f032a))) (q (q (w 0xcb45c08050804f 0x9045b480b502a2 0x1b945a685130646 0x1d1436286790aea) (w 0x7f416a8be30cfe 0x193c30086070902 0xfd45b780270f12 0x28425184a9093e)) (q (w 0x56422f80930dfe 0x4e40ca818900b6 0x2ac40018009031e 0xe22f857b04c6) (w 0x24f44aa8a4d138d 0xc00d40099392 0xc6968c528007 0x9e29f80030466))))) (q (q (q (q (w 0x242c4dc85731391 0x151c2a08432807b 0x28d444089f3136e 0x14641e87d50dde) (w 0x305202ac4e1091d 0x11d44c1405b85e2 0x31435f4093884a 0xda43c640b586aa)) (q (w 0xe8c1ae8704818b 0x1dec1d085b90cee 0x2fdc299412f907a 0x100a0cac7e907fa) (w 0x10a455f419d8892 0x26c44ab838f0e0a 0x1241bf41dd9206 0x31e444941fd86fa))) (q (q (w 0x10e40fa81ed134a 0x1f82110c8d515ea 0x5440aa80e50062 0xcd41b94241842e) (w 0x2b740ec4263910a 0x19dc2ed83910e22 0x27642dc86ef108a 0x240c4d889c51496)) (q (w 0xd4c07f81b284cf 0x3dc4928b2e858f 0x255c17f81b3179a 0x11438b42d58ada) (w 0x221435288610722 0xbc61a7835105fe 0x1d9c147874905e9 0x2c5c35288610ef6)))) (q (q (q (w 0x26fc133832d907a 0xcbe4e289031362 0x9944ba832d0185 0x271448189b1065e) (w 0xcb41c88142865b 0x2cbc0d9810d132e 0x255c17f856d179a 0x15b40e48956865b)) (q (w 0x1cc120886c86d3 0x72c07b8429007e 0x9061a18903039a 0x26c41a683510e0a) (w 0xb1c449856d1206 0xda41eb8391071e 0x15b4120434392ae 0xf5c4d889030e0a))) (q (q (w 0x361464d832c8483 0x9041b5836d065b 0x255c1ca89cd07ae 0x90416388928483) (w 0xdfe27087048483 0xeee699845d004d 0x23621e0c1f51185 0xb9c570440383ea)) (q (w 0x10435582388873 0x16143dc445f981e 0xe045228122893f 0x151c2a08b9e8247) (w 0x214427483171042 0x1f2c3dd871307fa 0x2c6c0e34317838e 0xa6c6ac438187fa))))))) (q (q (q (q (q (q (w 0x12de5ec893e8537 0xfa22b3c5f90d29 0x3fe17f835701fe 0xc7e549831f0771) (w 0xeac2d58429068d 0x242c4dc87130fb6 0x133435e43578b0a 0x12fc22583e0899b)) (q (w 0x23f42b7801309de 0x5844c483730f5a 0x1ab20b0c1c70f96 0x11c444044ef8766) (w 0x71c3d284ab092a 0x170e17583bc8b7b 0x1e60e6807f00f1 0x45a2e3c2e70035))) (q (q (w 0x1544247411789ee 0x1c4c1d58429062a 0x9a416e44f7838e 0x292c50f838f0722) (w 0xb7c50e45cb8772 0x494018832485bf 0x13e40c28b54864b 0x17de0f989e48be7)) (q (w 0x13a2ffc1710c09 0x1c9408a46078822 0x104c578460d8002 0x1ac034804f000e) (w 0xc401780b88c4f 0x175450e402f83c2 0xd040f0802f0cbb 0x19ce2ea87ce805f)))) (q (q (q (w 0xbe1a081e1005e 0x19ce1a081e10ce5 0x5540a780ed0c4d 0x173c50e8031064a) (w 0x7840178673024a 0x17542ce402f8682 0xbe1a081e1005e 0x2532192cdb11341)) (q (w 0x174450e43c18782 0x9b22e7c34103c2 0x173c01887cf1aca 0x4cc110426d8682) (w 0x9b4092814f01da 0x2874017859d0f9e 0xbe1a0876f03c2 0x49627c81850aed))) (q (q (w 0xbc0928b09048d 0x34442ce41858b3a 0x100e20189a884db 0x2dc12cc2590035) (w 0x3ac076804f006e 0x194029805908b6 0xbc0f0826d048e 0x61450e859d0f9e)) (q (w 0x6d407581f680a7 0x14a02cc0650bae 0x33dc03a40538ede 0x4a60948a8e816f) (w 0x6160908a0f03bd 0x33b424c83f51855 0x23a403881c70f4a 0xec4096808d03be))))) (q (q (q (q (w 0x29441048207001e 0x1dbc0f08129005e 0x7840c2400f80a6 0x83407b8aaa811b) (w 0xf1c03683b10532 0x1dbc007808d13c6 0x1f8c528400f80a6 0x2a8c09081df0106)) (q (w 0x4a4017800f03f2 0x3e029876f03c2 0x63c0c087e31025 0x14c094876f001e) (w 0x36440e4400f805e 0x7241e78aa080a7 0x120c1f884fe8107 0xecc005408d87de))) (q (q (w 0xe540eb4121876a 0x1b400781ef0782 0x117a094c3410806 0x120402784d70cca) (w 0x4cc07685d6825b 0x15c0a2883a830b 0x135c28685d700b2 0x7840808847030a)) (q (w 0x28742ce80650f9e 0x1e1c096811b048e 0x107c0078ab10252 0x1dbc3e78431005e) (w 0xbf404640578682 0x2ef426b83ef011b 0x4a43c380570a72 0x107c2ce87cf03c2)))) (q (q (q (w 0x3c5588431005e 0x68a02bc3410ede 0x7bc254805709a2 0xd043b78191001e) (w 0x17b4080405787ea 0x34ec0968c9b01d2 0xf2c21c84d28253 0x4a408086011922)) (q (w 0x12a41fa84d10346 0xbc20f81ef0322 0x1f3c2ce8a1d0862 0x40600783410ede) (w 0x404240866109ad 0xfd455884d10346 0x3c0f781910952 0x1dbc21880570682))) (q (q (w 0x3dc463808280af 0x2a82080c1e10a7a 0x3c667412981ee 0x3b4080412d80ae) (w 0xbc1238065025a 0x1b41e08a1d0b3a 0x1dbc3e7805719a2 0x23402741018682)) (q (w 0x16c429b803709ea 0x78402b81010236 0x28742ce87cf001e 0x2d1201bc3410ede) (w 0xdc1a08a1d098e 0x1d66a0807480af 0xdc02b84c50406 0x78432e40378682)))))) (q (q (q (q (q (w 0x40601b8c7e80af 0x6a047c08f0035 0xaf4110412d857a 0x15e1a0803700ae) (w 0x15c1a08ab10795 0x616691863080af 0x8820c7c69d14cd 0x19542ef8037030a)) (q (w 0x20f441b8403031e 0xf04007878700ae 0x1b20c2c1010682 0xbfc0ebc01b078a) (w 0x2bfc0d185db0d2a 0x6143c3869d0c9a 0x4041e083250806 0x1c2c25f41858682))) (q (q (w 0x4041a08b4483bf 0x32441f586308413 0x176c22286390caa 0x177c2a18c8b0346) (w 0xc9432687fd03de 0x4040c282090322 0x15c01b8341001e 0x51412c80be80af)) (q (w 0x1b320c2c06501d6 0x2a841a68803170e 0x2b4c07b812700da 0x1e8410a4209805e) (w 0x46c0728b530a72 0x1f3c50e859d0412 0x13c06e8d6e8413 0x46c0728b530a72)))) (q (q (q (w 0xfd461186c481bb 0x83629c853d1712 0x664195812103ed 0x8340a581450d92) (w 0xd42ed8845105a 0x171463580bb0346 0x374123824900ca 0x16740178209121e)) (q (w 0xf043e78325143a 0xdc02b81e10baa 0x2ea02bc00f0682 0x6642eb81f7144e) (w 0x289c02c40bb80ca 0x16603280bf0172 0x46c0f087a101b9 0x6c450e40b981ca))) (q (q (w 0xd0401781e10172 0x2e61a08b5f0236 0x13fa06ec62d0035 0x3dc0dc853901da) (w 0x7840e48083071a 0x1640a285388297 0x6d4076812109fe 0x1b40a581590bae)) (q (w 0x3c0f080e901be 0x91c03283c1006e 0x28742ce802f0172 0x15e1a080570202) (w 0x5cc11280190c19 0x52c50f89fb02e2 0x146403682ff06aa 0x19401f83c10276))))) (q (q (q (q (w 0x167401780b9048e 0x7bc58b8767143a 0x1661a08101001e 0x66419181210175) (w 0x14e427f80ed02a2 0x3c0f0812706ca 0x91c50e859d006e 0xbc1a080b90202)) (q (w 0x15c02c8786801f 0x3e00781010682 0xd405f827f02a9 0xd0400785a4806f) (w 0x3ac1d481ae801f 0xefc185838a80af 0x1f1c1238187052e 0x7841228069075a))) (q (q (w 0x16743e7800f005e 0xbac1ed4059943a 0x2e655a86da80d3 0x1f3c01a80690979) (w 0x167450e80590016 0xda034c00f03c2 0x3b40278431030a 0x1640058069102e)) (q (w 0x16740c38057143a 0xde0f0800f0f9e 0xdc01c84bd001d 0x1a440b80ed009e) (w 0x61c02b800b143a 0x78400787cf0b3a 0xd40a7403780b2 0x46c0728057001a)))) (q (q (q (w 0x78401b82470306 0x16743e7800f005e 0x39a01bc059143a 0xd4027800d060e) (w 0x60c08d80e50f42 0x19403582470b62 0x167450e8059006e 0x3c01781e10f9e)) (q (w 0x7c451b400d8ede 0xf0c006402f9aae 0x1614302400d801e 0xd040d1400f872a) (w 0xde08889fa806b 0xe61b98cbb0f59 0x1f544af834b09ed 0x1fc18c4057907a))) (q (q (w 0x21e452d893080b3 0x1a7437289c880cb 0x17e412540698d36 0x160c1d38ce713ca) (w 0x1ec421b87e70a46 0xcea035c2370e16 0x163c03582f7092e 0x23fc03486bd04e2)) (q (w 0x2bfc41e8827135a 0x155c58b87670c9a 0xe342a489850aa2 0x1a244e2406b855e) (w 0x12a416b86bd0c26 0xe34035888100d2 0x1dec1988a090286 0x1a635a883d104e)))))))) (q (q (q (q (q (q (q (w 0x1ae00a80170fd5 0x101205dc3e30899 0x6a05fc0490096 0x12a45ca40df84ae) (w 0x29bc05a852c81cb 0x138205ac9e90e1e 0x2fc0e640e7851e 0x25b44738092817f)) (q (w 0x5c06287d710f2 0x14b41b9878d0086 0x14bc00bc1c70f76 0x71c30d87bb12d6) (w 0x25c406289a08087 0x127c4ad40438086 0x1e2c1a340939296 0x1eec0bb84250342))) (q (q (w 0x3ae0e387d710f2 0x10e0218c7d0bc5 0x6a049c0931299 0x341427040ed8c52) (w 0x73402583808203 0x12b454e898b00fa 0x13045378a35136e 0x1bbc3eb8879021e)) (q (w 0xff430d8b17108a 0x954161874c8097 0xbfc274894a8237 0x49e4f6898c8243) (w 0x27ec09dc3cd0ded 0x52e1b58722828b 0x138411b83910b69 0x258c0e7810f0586)))) (q (q (q (w 0x5b43ef87850982 0x12bc400847f02d2 0x237c49b841510b2 0x2c7455d414f925e) (w 0x5ce30e82fa82ab 0x1f820bbc11114f5 0x34dc4344183810e 0x105462c41859276)) (q (w 0x2194054418790b2 0x4440bb8739049e 0x20b40ad8185030e 0x5a438987a50ece) (w 0x27d40e38b17108a 0x4440a280c2830b 0x25ac4a68935030f 0x19343b688f3133a))) (q (q (w 0x1920cccb170ece 0x4446cf41a185ae 0x42408783e08363 0x3ac07088fd0afa) (w 0x237c025892e81d7 0x6d608889370222 0xd1c084810f0201 0x271c48384e90a3e)) (q (w 0x252453289e111ae 0x40659785470a92 0x2bda021c1b50085 0x6d63268aff096e) (w 0xa420dcc4e10fe1 0x19343b6883d0ef6 0x250c5b0895a83ef 0xadc49942099336))))) (q (q (q (q (w 0x3534450420d927a 0x2182123c0b11266 0x24ac57380eb15ae 0x36d40e387cb126a) (w 0x3ae274864d15fe 0x44441980e1024d 0x2bfc4bf8db501d6 0x13a40e3864d0e26)) (q (w 0x1c20e40e18142 0x26641aa81e6800f 0x2502075c9331152 0x2cbc4958a7d029e) (w 0x152400b8808829f 0x53c08881ad08d2 0x5e59781c70e26 0x21ba0f3c3951119))) (q (q (w 0x9264ac88d7119e 0xe844a084690359 0x1e140e38713002e 0x230a00bcb2f162e) (w 0x6a200bc01703ce 0x79c46c42559a7a 0x95e45789b483cf 0x24ac45081e91265)) (q (w 0x15ba0f4c93711be 0x22da12cc8810916 0xbfc44d88ad0b96 0x1e1412c830d0b0e) (w 0xc7a136cb170ece 0x252c4cc88a90726 0xf140ae81e904da 0x1c4c3c281cd17b6)))) (q (q (q (w 0x71c58b801b152e 0x16640dd859d0c9a 0x154403f805483d3 0xb5c27b80650f1a) (w 0x19d44ac86770b56 0x2b9c1a5894f11c6 0x1f6c093817102d6 0x1560e387130756)) (q (w 0x2bcc3b18b3b0bd9 0x13da136c6610462 0x253c4ac892b0b56 0x9fe0e387db0696) (w 0x271c18a842907a5 0x1c4c1d589b51282 0x29a429c4291838e 0x8444d64297927a))) (q (q (w 0x13dc14cc8050bca 0xa442d582970852 0x1f6c1a5825904fe 0x71c38981cd0756) (w 0xade5b2837301ee 0x24d415ec2ff0b95 0xadc4ce894d134e 0x9b42a68b65165e)) (q (w 0x121c368805517b6 0x1c4c32687fd152e 0x2c5c3b38785038e 0x133202ac1e9078a) (w 0x19dc2d582b78746 0x25641dc869d0742 0x2b9c6d088e30cea 0x71c3ed812702e2)))))) (q (q (q (q (q (w 0x20f44138b170f0a 0x16141ab894285ef 0x7341b98259075e 0x26a217dc1c70e26) (w 0x269c17ec935149a 0x15417b82fb129a 0x1e143268a970bea 0x4c202ac3c5162e)) (q (w 0x2a842e5897b095e 0x2664499835505fe 0x23bc4c7898d1296 0x1e9438983c500aa) (w 0x2c5c3b38785038e 0x1bc415a847a80ab 0x10fc1368403031e 0x5c429885710346))) (q (q (w 0x7bc1e0878709d2 0x17d402a800d017a 0x2a5c3b681e9090e 0x6c0dd864d1502) (w 0x7a613f894c80ab 0x123c222896109c1 0x1c4c1d58937127a 0x10a414c426d838e)) (q (w 0x16042d5826d00ae 0x1f6c1a582590522 0x1fc1b983ab16ca 0x9b60e38713039a) (w 0xae413fc3c51255 0x24846b2885a8523 0x216a14ccd410aca 0x2e6c5ed856519ee)))) (q (q (q (w 0xf1449582990b32 0x15400d81c70e26 0x25040e084688533 0x10541738cd28383) (w 0x22b215ac2b90cc2 0x15941c485cb1a82 0x1534597829705fe 0x5c424382b516ca)) (q (w 0x6c07b83c500f6 0x1d9c00d83c50382 0x1db454b87fd0e26 0x19340e38b170ef6) (w 0x121c41e895f10c2 0x2a4a0e0c29900aa 0xad64a089cf072a 0xbe41378937154d))) (q (q (w 0x16e40298a030286 0x19343b68a750b6e 0x2c46a0856485ef 0x8341af811685f7) (w 0x8a418186351286 0x16dc17b80530286 0x1f44af82fb14ea 0x19343b6886100fe)) (q (w 0x6c1e282b50376 0x5c40e0864d0eda 0x16a2029c0550532 0x14c0f0811792ba) (w 0x279a029c0550376 0xd54403825f1a82 0x252c0dd893305fe 0x26645588b170f0a))))) (q (q (q (q (w 0xc7a029c05500a6 0x1ccc5d34055872a 0x4e20e0c77b10b6 0x55c0a8803101b2) (w 0x25dc15c892e8063 0x9945a880e081b3 0x1e1402985f501b2 0xbd206ccab1162e)) (q (w 0x4341c88269051e 0xc7c52586a513ca 0x24bc6bc895f10c2 0x251c462897712e6) (w 0x1d9c0dd896d11ce 0x9940704139962e 0x36409c8b510bea 0x25e206cc0531562))) (q (q (w 0x251c4bb892f149a 0x19d4105895a82a3 0x35045b6415792b2 0x2dfc5458b611146) (w 0x3842748209048e 0x1e140a88265165e 0x2c5c54b87130f76 0x364558864d038e)) (q (w 0x128206cc0530bea 0x10f42548a6f1aaa 0x285c1ee89f10e6e 0x2c0a106c4e902e2) (w 0x29f42a482ff06aa 0x91e32d84a48453 0x16d44b183910de5 0x1cc3c284e10586)))) (q (q (q (w 0x131c0bd88590fbe 0x83403882470952 0x24dc46f8109021e 0x8a40d88d9f126a) (w 0x6c627481710376 0x102a106c2e50779 0x29946ba817b085a 0x26641aa88ef131a)) (q (w 0x35042a788868453 0xf641c882290986 0x1f6c3bd88270772 0x3ac612876514c6) (w 0x25a42fa8265165e 0xbfc4cc835500a6 0x3644a58ab11266 0xf04093808280a7))) (q (q (w 0x4440dd81e10ba2 0x3405e8ab100da 0x1c12029c05303ea 0x155c18a40d98852) (w 0x28e40d9805780ae 0x272c49f89031362 0x2ac44ab897500a6 0x265c02989a500a6)) (q (w 0xc8404640eb80a6 0x33dc5a4853909b6 0x3dc59785d30432 0x6cc5e688931422) (w 0x28e425b82c7063e 0x2ac44ab8171127e 0x14c4e5805301d6 0x2522046c053132e))))))) (q (q (q (q (q (q (w 0x28e416a40eb84ca 0x2ac40468053127e 0x14c0dd8220811b 0x15c4af4053811a) (w 0x2361e2892680af 0x8a625585970b91 0x13c59185110af1 0x20e2123c5430b66)) (q (w 0x256c4518a750b36 0x20e434586da84bf 0x1ccc540877b0742 0x2c7438d42998e6a) (w 0x163a16acaf3028e 0x29e404e855705b6 0x238c4a781571496 0x256c33a892b12b2))) (q (q (w 0x6a172c94d128e 0x24ac42d82e505aa 0x35ea16acab100a6 0x2bcc1708677163a) (w 0x198458982d71562 0x2ac40dd83cb0a86 0x1c64155806285cb 0x10a41be80a30452)) (q (w 0x5b43b5871d0fb6 0x1be43bd87810f06 0x25bc1ca811f0492 0x11a44e782ff095e) (w 0x6ec483894110de 0x2764525894280c7 0x25da031c0630147 0x1da031c0630146)))) (q (q (q (w 0x1c1438982ab8852 0xb6409d834f0ee6 0xb0c3a942f785b6 0x28a408682fb8526) (w 0x5b40b482f70d9e 0x273c17f82d90492 0x241c4a0886f08d2 0x4c2124c1bb136a)) (q (w 0x2c5c0e384c10f4a 0x206457781a885ef 0x13e452743078e9a 0xb0c01f87950a72) (w 0x3dc083810d060e 0xb6c55488a7165e 0x21c417f835505b2 0x17d44a1890b1372))) (q (q (w 0x6ec17b8016807f 0x2c344704017895e 0xc2e3ca853909f2 0x53c53e835b0065) (w 0x304407b88a10616 0xb6416d8299174e 0x18d402988df10b2 0x1a7416a83951562)) (q (w 0xa9c2878306829f 0x179c138842f044e 0x5fc514803315d2 0x1a740a782ff06aa) (w 0x14c2fa803f072a 0xb5417280630492 0x1b3a01fc6351562 0x3ec1aa8055038a))))) (q (q (q (q (w 0x9240dd803f082a 0x2ac416a82e500c6 0x7dc4bc403f8c6a 0xfc4b6892f00c7) (w 0xb9416a8ab10c6a 0x10bc54082ee807f 0x5fc07dc77d0a16 0x2934523803315d2)) (q (w 0x1ec1ca869d05fe 0x218c4d489351506 0xfc4ce89a712d6 0x14c2b082d505ca) (w 0x2f2c38d403f9562 0x53e0a38b1d0bde 0xada124ca4b12b1 0x50c4138557073e))) (q (q (w 0x19d4471883d02ae 0xade4ac895b0d3a 0x24ac4a6814f0492 0xfc55880530bea) (w 0xb565798c328493 0xb964a081470036 0x14d449a8a7d0689 0x12a43098ac30c02)) (q (w 0x2bcc42f8ae108da 0xb9418f801b05ce 0x14441c6857902b2 0x2c8c58e86e70d36) (w 0x150c3308b47009e 0x26d431a81f685cb 0x297a177c941139e 0xf9c2a487e50f5e)))) (q (q (q (w 0x16ac2c981ff0a1e 0x27a43ed8ae30452 0x1dfc3c188411502 0x1a7449b877b0efa) (w 0xb7415980b88617 0xe8408f891504de 0x250c1ca869d0616 0x15842fa893711be)) (q (w 0x17c2bd40b98c6a 0x30d4585405f961a 0x109c02f815907e6 0x93407b8b2f1172) (w 0x287c4fd8c250712 0xf643bd8a630ed6 0x17da02fc35505fe 0xe441c782dd04d2))) (q (q (w 0x26e44858355013e 0xa9c16183068617 0x27ec1be801904d2 0x1dec531876b143e) (w 0x5b40b4830b0772 0xd5417f86350bea 0xbea183c9b91216 0x1db40e68b0b00fa)) (q (w 0x27943b287610e26 0x41c08682dd04d2 0xc7c1f48391071e 0x242c4dc805f060e) (w 0x6c173809f0c6a 0x146a02fc35505fe 0x4342ab85e707c2 0x2ba40b68169044e)))))) (q (q (q (q (q (w 0x28a4367803302fe 0x17c1ca869d00aa 0xbbc05c82ff06aa 0xfc04f824905ca) (w 0x260a02fc0531562 0x43440885570b2e 0x21040198ae902da 0xbfc1ca80550d9e)) (q (w 0x35e435c89790ef6 0x25b44738151125e 0x92417282ef00be 0x17e0298ab1007e) (w 0x5fc574815f01f5 0x1a7402a8a4d0066 0x26a449a8a83072a 0xb9402f899d134e))) (q (q (w 0x1584558803f0492 0xfe4ab803380a6 0xc643f3824b06dd 0x2c3426f87e10022) (w 0x6ec0ac8a950af2 0x15604389030c6a 0x2cbc5868c990fc1 0x3fc5e68a111126)) (q (w 0x24fc51c8055063e 0x272c0298087096e 0xfc0198ab10bea 0xc64114857c8067) (w 0x20f41b9807f0faa 0x124a01fc78d018a 0x7941dd405582b2 0x2e608886ce80bf)))) (q (q (q (w 0x6a05ac1110169 0x117401380c5983a 0xce029803301f7 0x1e5c6218d41032d) (w 0x15e45f785391232 0x5fe04883ef09e6 0x51e0a38b1d05a9 0x1b0c44a8d41116d)) (q (w 0x6c0a389cf086a 0x25644a0811105fe 0x1cdc6864147965e 0x2db443f80b50512) (w 0x65e4ad85f11a82 0x65c15c814f0381 0x251c49586750222 0x2ac40bf8147165e))) (q (q (w 0x53e02980330376 0x1a141b880d502a5 0x87c1db8465156e 0x13542bc81a716ce) (w 0x1b9c2e685110a2a 0x19846538b23163a 0x2e445c40d58ba2 0xa6205cc8a11a16)) (q (w 0x7344b782d905b6 0x1a7426a841510b2 0xc7c46f89430b9a 0x2e653a80b902be) (w 0x2c40be8ca9135d 0x53c06a80b91a82 0x18d40bf8b2f028e 0x2ac40dd80530066))))) (q (q (q (q (w 0x118c1798ba08173 0x15ec2bc805d0116 0x255a02ec5cd11f2 0x33dc427408b8172) (w 0x3fc1c980a50e7a 0x29206ac93f063e 0x3fe058821901fe 0x3544978ad1063d)) (q (w 0x1742e8815901fe 0x57c18f893e80bb 0x32ca06ac8b514ea 0x14f420d853909f2) (w 0x2c341aa8aa101ee 0x14c01980d50162 0x14c019808b00ba 0xce55880b91396))) (q (q (w 0x35a02ec3010a65 0x2cbc4ab893f0222 0x2ac405c89cb0066 0x11845f18dbc8067) (w 0x11742e880db0af6 0x3ec019408b8006 0x444550403380a6 0x2ac403680b99506)) (q (w 0x7d400683c1017a 0x35e01980d58376 0x3fe0f081bb022d 0x35c01981bb0b41) (w 0x3fc0f68892822f 0x45c67b803301ae 0x2a8442d403381ae 0x250a017c06d005e)))) (q (q (q (w 0x57c54982b51072 0x2c5c0a187151a16 0x45e4a4815681af 0x250445b82ff0711) (w 0x115c5d2414792b2 0xee41c3414f8a86 0x1dec53a825f01ae 0x2c5c38a8147107a)) (q (w 0x177466c814e81af 0x342c2468c10829f 0x7c2948d790cea 0x53c5978a210a92) (w 0x35c2a18ba509be 0x1dec029815d028e 0x71c3dd8713107a 0xcc5588b170e2a))) (q (q (w 0xb7404f801681af 0x27e4137834f051a 0x273c17f80c3122a 0x241c4ac8941134e) (w 0x1dec0048151136a 0x5e5588033107a 0x253449582b71495 0x54e25782f6813f)) (q (w 0x250c48589b90579 0x24dc46f843a82ff 0x293448a83a10732 0x54c0cbc17f0d3a) (w 0x1c3c41e88370ef6 0x27c17e80a3108a 0x53c0a88009002e 0x20f43bd80530bea))))))))) (q (q (q (q (q (q (q (q (w 0xc204fc0331562 0xb5c1de84d9042e 0x16e41a6817d1af6 0x13bc372838d0286) (w 0x33cc1f585130a22 0xc62a18763174a 0x1dec51084af032d 0x2114387883d106e)) (q (w 0x5c08b82fd0146 0x2cbc01881510012 0x20f43bd80d7013e 0xcc02981bb1562) (w 0xe3c13482548013 0x292c1dc89e50722 0x26c449f8a39096e 0x1c3c41e877b1206))) (q (q (w 0x2ac44e58957108a 0x2606a85f50012 0x16ac25f85510b11 0x1f421440178452) (w 0x10cc2478c1111ee 0x3dc5e087f48063 0x9344de833f181a 0x27e4a08003144a)) (q (w 0xe4406bc28d06f9 0x5b400a835105ea 0x5dc41981ad184a 0x1c3c38a809f165e) (w 0x211458b82ff0e26 0x271c5588941038e 0x14c4da890712b2 0x2eaa04fc0330bba)))) (q (q (q (w 0x20fc49882af0d42 0x19d443c8a4b0772 0x238c4a680eb1256 0x108c42540eb8bea) (w 0x35ec34d87f309de 0x1abc372873f1142 0x95c1c683910726 0x45e1ad835d11be)) (q (w 0x13c3568c0d0255 0x1a24336861f1af6 0x45c2dc82d70d0e 0xc2ee85f5041a) (w 0x7c2a1883d104e 0x2d451084a90036 0x21141328b2f0a92 0x7fc21686ba822f))) (q (q (w 0x2d408b89430d3a 0x17d451088ed0a92 0x20f441387d5108a 0x24d208bc265165e) (w 0x99459781170172 0x2c5c3c28ab101d6 0x240198053013e 0xc12e8182813f)) (q (w 0x1774004809f00a6 0x2d449f40b98066 0xda05ac8450a92 0x272c05a89351506) (w 0x211438780b912ae 0x177404f827d165e 0x2606a80090066 0x57c1c982630c5d))))) (q (q (q (q (w 0x73a01bc83d0ef6 0x5643ec409f821a 0x1641b940b586e6 0x41c1f040598f1a) (w 0x342a05cc059021a 0x50c4fa867502be 0x1b942e6838d09aa 0x2e946798b2f0a22)) (q (w 0xcc0298543029e 0x1052075c0091562 0x342c6088cf7006e 0x50c389867502fa) (w 0x45e5588009038e 0x251a075c0eb14ea 0x1e341b988e300ba 0x15940cf8aa1100e))) (q (q (w 0x2c46a0805d82fa 0x24029856101d6 0xf5c08b40eb9562 0x86402e40eb81d6) (w 0x15842e880eb0162 0x14e558800900a6 0x237c18880c70ae5 0xdc1c488f7126e)) (q (w 0x16e4685826f02be 0x71c3898a750286 0x14a02ecb170e2a 0x255c075c00916a2) (w 0x5f46a08d0a822f 0x24fc0888037135e 0x3ac13e8b2f022e 0xcc55880530bba)))) (q (q (q (w 0x33dc43f40538012 0x1b451c802f1542 0x4440dd81f103da 0x2ac4036800d017a) (w 0x26004805301fe 0x252c4a38bb91299 0x14e558892a805f 0x24d44978ae704d9)) (q (w 0x1ff40298ab11266 0x8c40e3864d0f96 0x1b636880090bbe 0x16b2075c5df0c55) (w 0x56407741178726 0x1b9c288838d0af2 0xa2c13f8ca71646 0x177c330829f1632))) (q (q (w 0x15ca095c06d0012 0x29e4529835d06f2 0x1b94370838d0caa 0x1a4c18182f90d36) (w 0x2bb45d284df0d32 0x24dc4a088df127a 0x14c558893b126a 0x150c095884515ba)) (q (w 0xae2029c00900da 0x14c4ac806d8802 0x2c8c34d80608257 0x2c64118828b0256) (w 0x18602980090bbe 0x89c45488ad00ad 0x2a4c352803715a2 0x1664017815d028e)))))) (q (q (q (q (q (w 0x1f2c41e877b0662 0xbe58b8715038e 0xec40382a70eed 0x7a452583b90ad6) (w 0x255433a895315f6 0x253c471894712b2 0x20f43bd83311296 0x19343fe8845105a)) (q (w 0xbe017819f0012 0x71c3e5817104d9 0x2742de803080af 0x172c2d5869f00f6) (w 0x263c4cc89930fda 0x1dec198805711de 0x71c389883d0faa 0xbfc4228add0e1e))) (q (q (w 0x15e09c89688063 0x26744d38bdb0b95 0x15c018812711e6 0x1dec198802f05fe) (w 0x1c3c0e38713107a 0x2432687fd108a 0x10dc291840e805f 0xc61ce82370e16)) (q (w 0xe9c35083130d29 0xabc2a8803100af 0xee42d5801f0076 0x19d44a98afb1496) (w 0x238c4a38959129a 0x1dec19886d1129e 0x2b74416883d0faa 0x176c4e04031908a)))) (q (q (q (w 0xe340a183b90a42 0x1a6434b869b0dca 0x20f43bd8ba509be 0xc417f884515ba) (w 0x14c030802f0a86 0xb8a017c6d10012 0x3ac49580318596 0x177c14f8b1912b2)) (q (w 0x126c27d40538012 0x11744878631009e 0x177c3af8661145a 0x1840d88b2e80c3) (w 0x28b422e89411266 0x18c2030c0eb0bbe 0x329c29d83eb0936 0x72c2b880f709be))) (q (q (w 0x2cbc3b987130f96 0xa2c0b88a9f0706 0x28b4330843d1632 0x266204ec2ff0bbe) (w 0x14c030809d0062 0xa7c58c8a2d08ba 0xc601780090bbe 0x253c18681611145)) (q (w 0x14e4a5894d11c6 0x155c029819f00ad 0xb5c15780650aa2 0x19d4525803b0772) (w 0x253c3688ab11256 0x254c4aa894d11c6 0x256458b878515f6 0xc44228add105a))))) (q (q (q (q (w 0x1e6c23540538012 0x195431c843d00af 0x7c1c689490dce 0x2ac449586750772) (w 0x1e143fe80530a86 0x255457d8b170c9a 0xc4017800912b2 0x18e44b0855280a7)) (q (w 0x257c4308013080a 0x10bc28c855e80c3 0x140c2fd81010b2a 0x12a404b83f510f2) (w 0x10f422584a3094e 0x1f2c41687fd00c2 0x23f403880130e26 0x71c2ed88450c9a))) (q (q (w 0x271c0b8886112be 0x26d448389991382 0x18204ec0090376 0x3ae31c8bd108f2) (w 0x1854129874b091d 0x140c3f585fb12c6 0x131c04b83f510c6 0x10f422184a3094e)) (q (w 0x4c41687fd01d6 0x19343e5878500e2 0x2c5c430895f108a 0x26744d389a1038e) (w 0x3ae3e8898d1346 0x29642fd85631659 0x129c25483f514ba 0x1ff4030843d0946)))) (q (q (q (w 0x193447e882d15ba 0x2bb40ea8071108a 0x24ec4998ae7127a 0x6ec075809d1562) (w 0xc401786d10012 0x20a400d406180a6 0x2184352807101d7 0x1adc1a4410182e2)) (q (w 0x4044c987ed0bb6 0x194597824d00d2 0xb5c07b8111143e 0x26bc387882d15ba) (w 0xd5417f88451496 0xbc3688009013a 0x27602980610062 0x1dec17a89630101))) (q (q (w 0x1ac083828d051e 0x21844af86a5107a 0x23cc4ce89a71342 0x2744c681271346) (w 0xbc243800900c2 0x306a030c0530062 0x1fc43ce83f50176 0x11c2708285094e)) (q (w 0x734087810900e2 0x15c5978c6706e6 0x26d42b08487087a 0x20b40e38713120e) (w 0x78c4a04081908a 0x18e4046828d0caa 0x2b743fe8081080a 0x176c422864d105a))))))) (q (q (q (q (q (q (w 0x26d448389c1138e 0x2062a186d10012 0x2eb2046cab11279 0x2ac4576853709be) (w 0x129403881cf01ee 0x56447c8097015a 0x211456e81c70e26 0x18e432a8db6812f)) (q (w 0xdcc07b8ab115da 0x222c2034097812e 0x168c146852907ca 0x1f34382879909be) (w 0x57c19b83190af2 0x18f204ec56102b2 0xe445e7870501ce 0x43c084809d0ae6))) (q (q (w 0x7c05a835b06ba 0x1524476847504ae 0xca404b8b2f1442 0x209c3ea84870da2) (w 0x2340e387bb107a 0x14fc55888e0811b 0x2cbc51084a917e6 0x150c046843d00ae)) (q (w 0xa3c406408d8006 0x15c21e86390c7a 0x1a40838b2f0caa 0x309400c82690dce) (w 0xe3c1c8801f135e 0xee41aa8a1f071a 0x1ff404682ff1496 0x2114326877b0e1e)))) (q (q (q (w 0x2042a18009107a 0xbc018805300c2 0x15e0ac8bb6803f 0xa8c16b88490035) (w 0x2a0c0b38a4b13ca 0x7340388ab1126a 0x1c3c56e87fd00ae 0x71c422864d0e26)) (q (w 0x20400f87d11346 0xc402980610006 0x255c00fc009005e 0xc600f80c0805f) (w 0x15b40e68c350d49 0x292c50f82d7049a 0xc417f801b1396 0x1c3c0e38713003e))) (q (q (w 0x732018c02f108a 0xf144a0405380fa 0x2f6c0b681dc80af 0x27942e58391049e) (w 0x12dc00d83b9135e 0x26fc558893f1472 0x1dec4ba89031362 0x1c3c0e38713107a)) (q (w 0x7c4e58009108a 0xf14102402f805e 0xe1459740618bbe 0x1f844d78c2501ee) (w 0xf2451c84b7127e 0x255c00188450e1e 0xc400f802f1562 0x19d4271851c803f))))) (q (q (q (q (w 0x1a7400b8ab11256 0x25644ad8953128e 0x209c3ea894f11c6 0xbe004801f107a) (w 0x2502018c6b10db5 0x1a64da89cf03ee 0xb74382833717b5 0xe3c1c8825104d2)) (q (w 0x242c17f83b9143e 0x2064e189431372 0x1b6c46f835d0d61 0x8a41ca89150742) (w 0x28c040869d149a 0xbc558815100d2 0x20f441b87d50ef6 0x211438781c70e26))) (q (q (w 0xbe0048635003e 0x1b7436d835d0e75 0xe5448a89d90742 0x23cc4d389a90d3a) (w 0x20dc0178069929a 0x18d400f883d0ef6 0x266469285fe805f 0x7dc02b4081939e)) (q (w 0x273c1ca8081040a 0x15e31a89b512b2 0x21542a885570a55 0x20f441b85850232) (w 0x188430b858e8103 0x19542ab83b90d7a 0x19240ab892b0cea 0x2044a5845d00c2)))) (q (q (q (w 0x238c4ad89530d3a 0x1dec31a85df129e 0x362040c83d104e 0xe3c1c880450e92) (w 0x28c4a183b91616 0x242c6ca895f1562 0x6ec4cd8da11372 0x71c389883d0ef6)) (q (w 0x2c5c38a88450e1e 0xacc4778740811b 0x1b6c2d3835d0b2e 0x276448a83a10592) (w 0x1dec046869d072a 0x1c12046c83d106e 0xe3c0868097866e 0x514585896305b2))) (q (q (w 0x242c4a1817f0772 0x1954145818f1372 0x18432486530146 0x15c040808d08ba) (w 0x20dc3bd86350bbe 0x1c54422870f107a 0x20dc0348009162e 0x18d400f883d0ef6)) (q (w 0x12cc472402f805e 0x12d202bc0030be6 0x188444086570962 0x1eac2878017025e) (w 0x1d643ad875d0eae 0x13f42378880802f 0x1af41d1858f0aa2 0xd541dc803b02ae)))))) (q (q (q (q (q (w 0x33c00b83050662 0x1ff41d080210d2a 0x1f6c413882d15ba 0x20f4422864d0f0a) (w 0x2c5c34e81c710f6 0x25544ad895315f6 0x5e4a788e312b2 0x1c2c08087b309e1)) (q (w 0xe4412681070a12 0x309434c8695071e 0x279401d82d7100e 0x28c17f83550772) (w 0x20b456e8ab11286 0x176c42287850ece 0x26e448589c9162e 0xbc00b89c3139e))) (q (q (w 0x18ea030c009003e 0xb72034c28d0cb2 0xd3c0b687050556 0x6c1e28941056a) (w 0x1c543fe826f00d2 0x19344ec81430e26 0x271c0e385db162e 0xe544da89071382)) (q (w 0x7c017801700c2 0xd7401840818012 0x50c41b859706b6 0xe5441e89d90592) (w 0x840ef403191fe 0x2bb449d893711be 0xd541ad835d0732 0x20dc41685970b26)))) (q (q (q (w 0xb240a18031104e 0x1a741ca883d108a 0x5c03080811562 0x5e004801f005e) (w 0x9bc652850703bd 0x20e41d080210732 0x20dc41687fd0286 0x276443d877b104e)) (q (w 0x20f4422864d072a 0x269c4d089a90d3a 0x268c4a688f3133a 0x7c01780170fa2) (w 0x111c4bb40178012 0x35945a885cd08d2 0x71c08b87a5116e 0x2c64324828b087a))) (q (q (w 0x101200fc5df0cc2 0x1b4c1ba863b08e6 0xe44385880b1046 0xbe4228add071e) (w 0xc614682b30c75 0x9c4030c26900b5 0x176c0a18677005e 0x51c6a0817c8103)) (q (w 0x1c543fe80811562 0x7c4e38b170c9a 0x270448389b5002e 0x7e4e789590012) (w 0x101400980470585 0xddc1ba8373039a 0x8dc41186d30606 0x1c4c1c783910e16))))) (q (q (q (q (w 0x11e4228add038e 0xa4200fc01f1395 0x223a046c83d0ef6 0x197a04ec8b11a82) (w 0xb5c0ac885f048e 0xa2c33085b901de 0x2343e4838d1632 0x5c00485df053e)) (q (w 0xb0c03981cc811b 0x1dc07e80f907a2 0x1de11b870505ba 0x19dc03b82db0939) (w 0xe446a0889706be 0x26e44ad8a75071e 0x1c4c41e877b1216 0x11455340a3838e))) (q (q (w 0x350445c8843022e 0xd6c1af835d112e 0x1c4c05181430b72 0x26e44ad81bb038e) (w 0x2d62b289fa815b 0x7c31a808d0159 0x24a4048408d802e 0x1ec5ed8a1502b2)) (q (w 0x2d444a340ad9a82 0x1c4c67b885b015a 0x27dc15140bb838e 0xb74490885d151a) (w 0x24ac01d8565141a 0x6ec451839d078a 0x20b40e38713162e 0x21fc471894f108a)))) (q (q (q (w 0x3065118677055e 0x15941d38313100d 0x67c1e2892b0076 0x21144168ac10182) (w 0x2bec4a988e3129e 0x2ec5118677055e 0x19d205dc01b071a 0x7c05d81431562)) (q (w 0x2ee004808d002e 0x2292060c3c510f9 0x33dc42780ad16a2 0x1c4c06080ad9a82) (w 0xd541af801b038e 0x3061c9838d002e 0x21cc03b861700c1 0x22cc458889b115a))) (q (q (w 0x3661e280b080c3 0x20f43bd80b500c2 0x211438781c70e26 0x71c38980ad0cee) (w 0xe3c1c880c10036 0x7c00b838d0726 0x18605d8009011a 0x8da056c3c51a15)) (q (w 0xc0c16183c5126e 0x89c15380450026 0x45c47b8c110712 0x1c540e38713015a) (w 0xee42dc801b162e 0xd741ad883d0ef6 0x36400b40ad8286 0x1841dc80ad0036)))))))) (q (q (q (q (w 0x7c41e877b0176 0xe24181803c80c3 0x225c6a088b902be 0x50c1ad835f06ba) (w 0x256c58b87150146 0x7c00b808d00c2 0xf5a030c957007b 0x28e6d2808d9a82)) (q (w 0x114009830305f5 0x30441c48227054e 0x71c389811711ee 0x1da056cb170e2a) (w 0x224c6b2886d05b6 0x1dec1eb89031362 0xe3c0e38713107a 0x23405186770722))) (q (q (w 0xe241818192811b 0x2c5c38a81bb116a 0x50c1af88931a82 0x7c00b8061011a) (w 0xb6403b401f807a 0x22541fd890510de 0x9bc05688b71a82 0x241c4ac89d9122a)) (q (w 0x1c4c41e877b136a 0x11c424a403d838e 0x251c32a807b0c42 0x28bc342885b0952) (w 0x184c27e8d650d12 0x29d41d182d70aaa 0x50c33b820b0d7a 0x5c3688a2310fe)))) (q (q (q (w 0x1a740e387a5104e 0x7c41e877b0742 0x186004895311c6 0x1b6c1ae859f0d61) (w 0x228c0a185b91072 0x238c0308d4114ea 0xe8434e88370da2 0x1dec00b8635007a)) (q (w 0x274a030c01f107a 0x27434287410c26 0xd7c32a82b308f2 0x1b6c16b826f015a) (w 0xe544ec89151072 0xf434e83a100c2 0x21143bd8837105a 0x5c00f8009107a))) (q (q (w 0x3cc1ea403d8c6a 0x1da046c65500c3 0xd8203bc26f06b2 0x22dc198815f072e) (w 0x1dc44a8d4100ba 0x1dec38a87fd0062 0x19340a1826f0e26 0x71c41e85db162e)) (w 0x25644e3839513b2 0x244da89071382 0xf400f86d1002e 0xef))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1805962143481282566),(1,14698537099),(2,927828394523099279),(3,571996610354788217590283305126),(4,136354945515551),(5,98967590600843),(6,1761313),(7,563003285842649114),(11,1117015865372704799),(13,174),(14,75264635363111205252817054),(15,1116994970491027487),(16,113652235457531251960594505),(17,936862535436583047),(19,1058466322848497798),(20,118211393142935),(22,139104932528309),(23,60150082125196247939985997287515291682),(24,13355924648405873598509),(25,1117021915707818015),(26,128657893703713),(27,265742616732360733),(28,7932514332890752081946),(29,13208413748962376736809),(30,9150670557275232665631),(31,20771215915286340353956066274958368790),(32,136905372278937),(33,313097000129772400313660272142696424144927),(35,168799994583187696835446522879174825476127),(37,2089335806503677274189877647507487),(38,76473265746556739791331473),(39,14228750536),(40,168796671310349376384616913939609449390108),(41,10551893412126692425739),(42,129207314800667),(43,581898015085784929234203156538),(44,123615579906890551083130902),(45,58830852251686),(46,5111781294601472424994513891885087),(47,1139543212648259791),(48,4612208495361817772064),(49,623984043390701958425731325984),(50,72844274430684240670031904),(51,139104932995150),(52,13356005718149585920045),(53,58830784421895),(54,9335137998007966294048),(58,1013396787845791777),(59,9150670530332768600095),(60,470998317747896913014139626227605644238874),(64,60150082125196248050675467829314338848),(65,265742616799428630),(66,1139547610761756872),(67,16107921555),(68,7674638256168789745799),(69,76473229073770265364086942),(70,8744319704667450179616),(71,13892722831),(72,16175079636),(73,5111721883151140551355171963404310),(74,76171182131347190535807111),(75,2028387053007461865898507810070534),(76,1085495068646342832),(77,98967590625448),(78,1035951616198672408),(79,10551785325735635435527),(80,14362787926),(82,123709487775768),(83,309514329630048393312789061646),(84,1115169303941853391809273635642691675551350802),(85,9187564030580252598417),(87,1135009372893020214),(88,123707273224246),(91,1013396788047192097),(92,1012658830597341971164761939978),(94,14362001441),(95,86442144147048117584379915),(97,247611886318976968973818789919),(98,127007486197895),(104,9187577559522016379086),(105,1139547611097325646),(106,1117015865372712991),(107,11585037196439035723821),(109,15101231311),(110,6641625090540633333793),(111,136904701427881),(112,37222805977165799085288116127361400863),(113,12415533088),(114,72846488039968137544138784),(116,136904701190297),(117,96768164479019),(118,136905372598441),(122,9335174030111238922385),(125,129208120205519),(127,132506250911775),(129,1121498023584948377),(139,32438411845661),(140,563003285842821152),(141,30829084315358019092299782),(142,136904768364576),(143,1441220604195110944),(144,8043618133502381711411),(145,27808651550404043046469658),(146,986406529451401363),(147,8265123232001669980187),(148,83017087778871),(150,16174932113),(152,827030392371196752716760342545),(153,132505379938449),(154,1121528812528042168),(155,12618009843415447429145),(157,94904587999884418795102257),(158,1139547610023583932),(159,113808983597131),(160,203426094538802),(161,4026990624),(162,777520040333399082426136141846),(165,9187293788211378331798),(166,120410079911963),(169,7932536844291819167761),(170,76473450479709305011683358),(173,1612415116274950179),(179,139104395567159),(185,9187564043225038971025),(186,14942272559708702466054),(187,11437373171306787553311),(189,12987052816778589241376),(194,38219483505848382798536539732298694687),(195,427446162587718407892059098375722723704863),(197,111834272102212214442049566),(198,2176968032515577323542),(200,1008919576832491553),(201,1080966175754780690),(202,465523393523054796384341419085523652362255),(204,4543769838735925455994872526012447),(205,98967926169768),(206,13355924648407215857675),(208,72842245180744791612596256),(209,1053965468711075873),(210,8670902071378999722038),(212,93702598165047054264844328),(214,10551929453568162258958),(217,594277112176592556479404564502),(218,72544183289052021977989302),(220,1625818158386462726),(222,93698613920545754631823398),(225,139104396075125),(227,428),(228,32989308706842),(230,1288047087694594062),(231,1288047087694561294),(232,76171514159228618242900112),(233,86446239720617418101612566),(235,442401),(236,503677388511116228506872133475945861709858),(237,128107534688406),(238,4868238871463770421848793187278858),(243,76171477040524195503800350),(245,8560329705974331482318),(247,1008926173902356513),(249,311),(251,4612163454967430438944),(252,123155772538913),(253,98967590600871),(254,1414163272303001611),(257,86871620321313),(260,5801393134317497750423480742182943),(261,68727597629496),(264,901329760961706433389148102732),(266,8486484175187554713800),(270,47834259308566),(272,16107421729),(276,12987070831176561827872),(278,91819019944070),(279,94018043199622),(280,9335137998015014060238),(281,124804368777350),(283,14905419600110310195234),(284,9187564043223227007144),(285,95117554827398),(286,9335151512111961227470),(288,2776769484514542246416970295562509913109561375),(289,1121528813869998255),(291,76473708761182572748603546),(298,51509653890049997393332488773183012898),(300,856683827031219585549185794063),(304,1139547610493149365),(306,15503909071),(307,72544182717007447456088096),(313,1612345298024603689),(314,7785300018),(317,118211594100883),(320,539798683504848137909903155339),(321,53882311598165),(323,16712106153),(329,1342130966025822218),(331,57493857433914094545907935961623740447),(333,1062978719373975691),(334,9298280541963484356810),(336,139104396075069),(341,7890565455356656166736593024065546),(344,75262495293066586417733690),(348,96723400707168341942788128),(349,29622040279825436851494950),(351,371),(352,1121528813870252205),(353,1823976541990764550),(354,309521583221999196218746953783),(355,72543592794993657255288857),(358,584378731421040985658298343599),(366,30225064172449968842620944),(367,8264938578374802260001),(369,76473450479711500879978528),(376,2150183033500173509762317390438426),(378,136122750940485778154724214206602305159174),(381,32038157726939636452900870),(386,11289668611578937106450),(388,16175079625),(394,16617317566374689056132723329823137815),(395,2089335806503787954654319904808966),(396,15089702383366206349318),(397,1819518574713471015),(398,108816532174561988472799270),(399,4464382314254637989914),(402,1035951070201561121),(406,344405636585889134199661226578531880009759),(407,326709956828157165474841375548776367996934),(411,14351832620417824284678),(416,159),(417,72543592794994758310428703),(421,12986944727088460570656),(433,1085497266461343889),(435,9335174030106943537182),(436,8855419042357959909407),(441,17594266632214),(445,71952335094390630085134960507564015639),(447,247603725516224686323537100806),(448,463918595677175822),(450,118211392749703),(464,1441220608355901472),(469,10551947481160811274251),(476,1441218405239021600),(480,1008908581716049953),(484,131956093870227),(489,960673812940915499691307376719),(490,175925887434784),(491,131953878859837),(495,1085497266796888209),(496,1841990940500246534),(502,138555176919241),(507,9187577554025263587538),(508,13651612981694099316791),(511,1121523862779265176),(513,1135030262003892257),(514,58830449360938),(516,616566986089566315569118585039),(518,1139543210634641553),(524,1121530463741853896),(526,8523413693231168536710),(528,1049465171377447046),(531,1040449724912812182),(532,14351814606019314769930),(544,421969577030705656456758333513648002187274),(550,12175256455500821782538),(551,262473514573408822846990909450),(552,1058459725644292241),(553,131957099651171),(559,9187564043225441599641),(560,8080583733674698309770),(571,139103993348269),(574,129207784546474),(578,76171514199764864320848078),(580,986406529585971350),(584,1504246261309063238),(585,129207314800794),(601,8670956121173276352647),(603,131953879072819),(605,96723363845208145057464352),(607,1837523629186318408),(608,3547423),(613,1666466559482978354),(615,4612095893826194300954),(626,1139547611030405333),(627,3189129079498501617188107814150684140422447110),(629,75264524642109967228846253),(638,299613227610234533879222730786),(640,4021867635813772754988),(658,1135043456143368222),(659,136905372786869),(665,1825612476385536330874805383479311),(671,14698496147),(674,1966110),(677,7896044216647773003834),(678,57494912166266088324436131545224568858),(684,68726725247035),(691,13651113089833116254247),(692,139104596959389),(694,1080983769818849307),(697,145657469609199642671983077534381105168402),(702,15052993577442018517068),(703,8265082710607321956496),(709,76473745650164370754699433),(710,8276094658304262991257186722897949),(716,981886983817388059),(718,123155906789409),(727,563003285104230429),(729,1139543212648112304),(732,4026925088),(733,139104932765865),(734,436892599731879950),(736,8264852964895730442270),(737,1085494517749325969),(739,16174686353),(750,1917155),(751,1884387),(752,1044962122311000233),(758,124806650757288),(760,1135009371148189728),(761,8670956121173276205203),(771,1040449725651321031),(780,64985297241889629805297678),(784,68727597793372),(788,1121528812326477993),(793,1139514620849135674),(795,4612231002364771237920),(802,1121528813870227632),(806,416),(808,1062978719843696715),(823,1121528812594897041),(824,1040455773166362759),(827,3758489632),(828,1135039063399170220),(838,1139539913509396685),(840,118211460325511),(850,32439284351002),(857,138554908508340),(862,1693419988130267192),(867,1121530463808970936),(873,112443752373287389384572978),(877,1711436585663037500),(878,1711436585662906428),(890,450647957179610338971116322833),(898,14315123789751604543522),(901,15089887040847405711394),(903,3449143),(905,3514655),(906,3547451),(907,32040223802813787805122570),(909,837768498281513018),(911,72538648572195291275821096),(912,3186967),(915,1058470171138973835),(916,503638508511075218679651362702857299361826),(917,9187527987488173162550),(919,3318043),(920,28723388447),(928,32947139636544433371283490),(929,14794739135668052885538),(930,129206173704365),(931,9150296712870456139806),(932,792375319070627035314632597536),(935,1751932143837470730),(943,1085496717980852429),(947,3547447),(949,3383611),(951,1843233),(952,1085496717511073962),(956,711649014735487006),(966,17594266599438),(971,14698078355),(975,554663030920027897868583698464),(978,3514703),(989,3514711),(991,1058466322848489614),(993,37782916774058281973399612),(996,139104396075196),(997,3514715),(999,123155906756641),(1006,3285353),(1008,131951194357894),(1012,12618036867212570648598),(1013,58830784872486),(1014,111834272372428192084607026),(1022,3416427),(1023,8634112141279569002526),(1027,30790016974870),(1034,9298167939323516395550),(1037,8855486617253091852491),(1045,1666395640378646583),(1046,3449191),(1048,120410953367699),(1049,10551929453568162258970),(1050,27808651491856696322809878),(1052,68727597662268),(1054,413),(1055,66528238829624),(1056,3383667),(1058,420),(1066,563003285842886688),(1067,12212194965348715659298),(1071,1139543212648169648),(1072,409860003831472142),(1085,7785431122),(1090,32989308665882),(1092,1441184869798633497),(1103,75264192001658714507755542),(1119,139104932921525),(1134,129207314858189),(1136,819735405792378934),(1138,837749804301860922),(1141,15100797085),(1146,75264524642109967161540760),(1148,120410953392282),(1152,1058470170803470504),(1156,37782326473739374294351901),(1159,119861197529289),(1162,1441220604195176480),(1164,120410617774219),(1166,1441182120080048145),(1167,542278794823679445675146977338),(1198,132506251952273),(1199,409860003831472150),(1214,1441184320109936669),(1216,792729751214448679),(1221,247614305056154502556540813318),(1237,819742001720664094),(1239,2176968032515577339926),(1260,68723436552224),(1266,1396148323836420134),(1268,3449209),(1276,68723436568618),(1277,1396148323836420118),(1278,136903225057464),(1282,53330005327897),(1283,129207314825423),(1289,76169189635252962353954964),(1292,1121523315976626377),(1293,18438295717155610491609113),(1294,123155906691105),(1295,1396182408629731366),(1297,1116994972370288697),(1301,1139543212648366288),(1302,1139543212648317130),(1305,2892097),(1307,1116992773749678110),(1309,114859759901061978576609312),(1310,309514329630138465305336471574),(1311,707150362641645626),(1312,1121528813870399654),(1316,32989040082969),(1317,66524144861216),(1318,11806479223651947700256),(1319,1134987379708313724),(1321,59380809392170),(1322,1058470171944280203),(1329,3383607),(1337,30225285546889652440727562),(1338,138550948626493),(1340,53330340937759),(1347,1121528814205796553),(1350,7600896314770914394139),(1352,18136064257745605194104854),(1353,1414163272303042586),(1357,1139547611097473208),(1368,183),(1373,810742502202261534),(1374,1053929181136314398),(1380,132505111175335),(1382,343),(1390,3449203),(1392,1139543212648366256),(1394,833263249520951440),(1395,8043618185727237677083),(1396,4612208486565724749856),(1398,1053968768856514614),(1401,9335137998015349252265),(1405,1053968769124950074),(1410,8892141388779454971934),(1411,1085496717980590253),(1413,1414162722278686746),(1415,129207784136843),(1417,72846488503903778604712080),(1418,1008923428546789520),(1419,432),(1420,1139543212648317098),(1426,13892706439),(1427,1121528814205984944),(1431,14362820694),(1432,1139544862318485692),(1434,16980582581),(1435,16980082805),(1437,16980476085),(1440,139104932954293),(1441,916146359718113004724490223646),(1444,127008224501961),(1445,139104932995279),(1447,9335174029561348849864),(1448,16175079631),(1449,118211795427475),(1451,139104932765884),(1454,1058466322848080019),(1458,1630431714076123171),(1466,16643981342),(1467,16710967353),(1469,138555177107668),(1474,13651072556336153288754),(1475,1049465171444646094),(1477,129207314784410),(1478,199018853261347),(1486,563003285842837578),(1487,2028466290842674116885172300431366),(1488,127007620407462),(1489,16980541613),(1491,10551893412126692392977),(1492,96768433111182),(1495,75264524642109967967109296),(1496,1121528813870252208),(1498,76171514199764861837590708),(1502,1135044011470151891),(1505,139103993176252),(1508,1139539913509298381),(1517,10551893412126692425745),(1523,138555177181385),(1527,14430126215),(1531,1540278906014392339),(1533,1035946125889749192),(1535,71032878391039350506381512),(1538,1139544862251368652),(1540,136904701657257),(1543,136905574195431),(1545,127008023060630),(1554,11437373169657520209951),(1555,9298240006267967209642),(1558,9335174029561348923596),(1560,1121528814205984976),(1566,15089999657227509891106),(1574,14697521179),(1575,1139547611097522389),(1576,9187564045425672847533),(1579,138554908500148),(1581,130306826453197),(1582,30225396254380090508771338),(1585,16712007737),(1592,120410886234317),(1594,14430027799),(1601,9187500967539139477657),(1603,16711614581),(1606,16711065657),(1612,127008022667399),(1613,139103992914077),(1614,927840490828922958),(1617,75264524642109965081100456),(1618,1630361895557636173),(1622,1008905284121591904),(1625,9298240006262598221958),(1626,203424885522482),(1627,1504317179809054790),(1632,1085495067438088337),(1636,94911671576630870917136428),(1644,1085494518957662409),(1650,127008760971369),(1652,9335137963375833579550),(1653,1085496717980950733),(1655,8486488680436583743688),(1656,15100797081),(1659,15100747921),(1661,16174686377),(1665,1121523866068074670),(1667,1711436585126035516),(1671,139103993151661),(1680,15101173963),(1686,129207314800787),(1688,11585046203638290464813),(1693,139104932503705),(1696,15100780697),(1710,187),(1712,136905372786872),(1722,13872496536165609562167),(1729,9298280511173198815356),(1730,131953476337832),(1731,13651032017342168522807),(1734,9187500967539676381337),(1736,981871590654828571),(1738,708177872841491411418101317646),(1739,6862891436128740794384),(1740,131951596675105),(1744,9298140900131283918875),(1756,851282596570955932),(1759,120410281820299)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d6436d86590e85 0xd746a0830514ea 0x253c3688a2306aa 0x329431040a391c6) (w 0xe8c28284fd0cae 0x28c0a1820b0d7a 0x1ff41d08695019e 0x1dec413883715ba)) (q (w 0x20f4422864d10f6 0x238c4a9895515f6 0xa0c25f40a38d3a 0x176c3858b2f0042) (w 0x224443b888f014a 0x2114416883d104e 0x2d647f8740815b 0x2d46a08ab100b9))) (q (q (w 0x17a423c82b3015a 0x9bc1ad835f0db6 0x27640a18839106e 0xe5434e86d1107a) (w 0x5c01e80770146 0x1d0200bc01f0012 0x50c1ad826f1206 0x1b6c159883908f2)) (q (w 0x1a741ca883d106e 0x1c7a01ec9d91396 0x176c43d80210a0e 0x11e4159803d137e) (w 0x20b4137835b0db6 0x50c41c8827106e 0x1a7441e884513b2 0x5c4e58957072a)))) (q (q (q (w 0x15ca00bc01f0012 0xdcc44280c705f2 0x8616b80ea803f 0xe201ec111135d) (w 0x17a436d40398b0a 0x32c299405d8bd6 0xd8a03bc8070f1a 0x15441940a385ce)) (q (w 0x28f409f883480ab 0x35400b40ad8b0a 0x6ec07f8220816b 0x16e200bc017016a) (w 0x2d657082d70542 0x2ec205dc61d03a1 0x2d405d80c1823a 0x4ca063c0170c3a))) (q (q (w 0x32e51586c50d4e 0x6da060c61d0181 0x2ed40ac8a130166 0xc9c28a837303a6) (w 0x14e46b08c0f01ee 0x4cc0e38713177a 0xe544cd40b3802e 0x50c34984e91296)) (q (w 0x3584607834d0d36 0x7ac2ec884515ba 0x32c06080b3165e 0x30600b861d018e) (w 0x6a063cc4f009d 0x9dc5a081fb05c2 0x286406386450cd6 0x2b92067c0171482))))) (q (q (q (q (w 0x13ac5d88d610486 0xbb206ac61d03d6 0xb045d88ac9059e 0x290406a80cf0176) (w 0x2ee00b80c10bba 0x8e417382611945 0x18741608bb10b86 0x33c6278132819f)) (q (w 0x2ec41738d02819f 0x3042ee80bb0c3a 0x33c24280b3002e 0x5c06085dd0176) (w 0x2ee353804e8167 0x3a41eb83cd0659 0x224c0e480c31a76 0x240c4d8893f058e))) (q (q (w 0x5c2b6897512ae 0x722060c0b31562 0x27344ab893f072a 0x4644ad40d98ada) (w 0x2ac406c40e79296 0x27a059c0b30182 0x1d3c402409f80fe 0xeac31c8211055a)) (q (w 0x1c4c20287fd0696 0x71c222864d0faa 0x251c57d8955107a 0x9cc017801e8183) (w 0x176c41687fd0102 0x239c4b988450c9a 0x5c35a897112da 0x2fec26f8b9c803f)))) (q (q (q (w 0x1fa43c68b2f0916 0x3ae0e387bb0232 0x107c2818011173d 0x2fec29e8619042a) (w 0x2cbc087831681df 0x3ac07b81c501de 0x12b403c8be702d6 0x71c08c87130f96)) (q (w 0x254c4ad89470b0a 0x1e64a5894f11c6 0x2c2c19c82d71301 0x6c17f82f10186) (w 0x250c4bc89b91216 0x21840b880710072 0x2c5c38a88450e1e 0x24cc0fb899a81d7))) (q (q (w 0x3ac59740ef931e 0x3bc0b8800f0412 0x177c31a823100f2 0x902007c1c70e26) (w 0x1a941c783910e92 0x24fc1a183690186 0x20f43bd89031362 0x3c00b88450e1e)) (q (w 0x3c4ba801702e2 0x3c4ab8997002e 0x3e55880b3002e 0x252c06086d100f1) (w 0xf4c18a4079802e 0x1d4c36982930bca 0xb0c1c783911046 0x2a4c08380b90852)))))) (q (q (q (q (q (w 0x2d9412c82ff0d4a 0xe400f82970756 0x153407b8013165e 0x1ad40b8895f10c2) (w 0x2b740e387cb0e26 0x1ff458b8715108a 0x7e03c80170c9a 0x110205cc4df01a1)) (q (w 0x1a6c05c8b2f09da 0x67401887ed0d32 0x265406182ff0bb6 0x23bc4c789691266) (w 0x1c3c03c801f1326 0x19343fe884515ba 0xe44197401f802e 0x71c3e582971526))) (q (q (w 0x3dc0b88b170e2a 0x25d4430895f0026 0x1c4c0b8854d165e 0x255c4cb81c70f96) (w 0x3c55880b3003e 0x32b40b389a8801f 0xdec020814b122a 0x218c21489a5042e)) (q (w 0x3dc03d807d1156 0x257c43080370ef6 0x24d43cf883d162e 0x26744b5898d024e) (w 0x2ac4007894d11e6 0x15e2007c0170376 0x315c29c401f977a 0x33c06a4041981e)))) (q (q (q (w 0x1e630e80b50bba 0x245403dc34d1ac1 0x3060c48dbe8173 0x26c4025c57d0095) (w 0x1e340e6810f0632 0x3460e387130b7a 0x12c0cf84ab00a1 0x2fdc0dd89b10326)) (q (w 0x1460e387bb07fa 0xe54114805d0095 0x1fc03e83e100a2 0x1f541fe8bf701a2) (w 0x71c3dd883d106e 0x32c2ee80ce8097 0x1dc1b940518c3a 0x12a41a680f70b5e))) (q (q (w 0x2ec46b085270082 0x216c028895b0b8e 0x24ac4a388e302a6 0x20cc0ac801e80a3) (w 0x1c4c0288b2f00f2 0x5c2b0892b038e 0xb3c32280c680a3 0x2d42ee8a4119b2)) (q (w 0x2c9a03bc61d0796 0xe541a6869b011a 0x250c6b08c0f0486 0x1041a6812880ff) (w 0xf2c03f8d610a4e 0x14400b81bb00ee 0x25e431a818680ef 0x17744a189b91216))))) (q (q (q (q (w 0x1c3c38a84850172 0x211458b80790ef6 0x14403b8b2f107a 0x3d442f4051802e) (w 0x4d45c340778cc2 0x2ac02740798d9a 0x50c1c68b570266 0xb9c2068079069a)) (q (w 0x54c42d801b00f3 0x1a34589408d928e 0xc40ec40ab8cc2 0x21ac05ac5db0102) (w 0x214c06182d70156 0x54c42c886910ca 0x211456e882d0bbe 0x1ad403c80670da2))) (q (q (w 0x163203cc08d0036 0x6541f0898b0956 0x151c5fb821d00fa 0x4440d68833013e) (w 0x251c495804307fa 0x6ec4a788e312a6 0x1eec389883d0faa 0x2ddc2fd407d838e)) (q (w 0x24f457683fd0102 0x56c35a893b126e 0x1b4a046c845105a 0xd3c41180a90bca) (w 0x309402c816904d6 0xbfc088883302ee 0x2b7438781c70e26 0x1dc0468059908a)))) (q (q (q (w 0x1ad40ad818505ce 0x6c3688845105a 0x1e4597807d00ce 0x2ac4028864d0ffa) (w 0x16e203cc017001e 0x93c62e8a73054e 0x294c31c805b0892 0x1c6c32a8613061e)) (q (w 0x18a41ef866f0d12 0x6c099894f05ce 0x33ac42d895515f6 0x251c495804f02a6) (w 0x16e67785df12a6 0x19bc395830f05b9 0x2dec4ec806904e6 0x24f4057885915da))) (q (q (w 0x24ec49b88df1286 0xb72046c845105a 0x1a413780a9869e 0x21ac4ec89150bb6) (w 0x21c4434886510a6 0x2722055c83d0ef6 0x76205cc9ad03ee 0x294c2ed8081051a)) (q (w 0x2b7441689c31372 0x2a2063cb8d108a 0x27e402e826f054e 0x31c1ca89d9122a) (w 0xf7c32a80b9171a 0x23417f80ab05ce 0x1dec35a804f19d6 0x6c2ef883d106e))))))) (q (q (q (q (q (q (w 0x2f9c677805b02a6 0x24546468694811b 0x24bc4bc85db05fe 0x33ac046897312e2) (w 0x2f9c677805b009e 0x211456e883d0ef6 0x17401f405b8bbe 0x20dc0888059072a)) (q (w 0x14c1f04059907a 0x15f45fb810f0632 0x10c1fe8229007e 0x16449d89371286) (w 0x20f43ea81bb02b6 0x20b40e387bb0e26 0x934010403f908a 0x5dc4ec89f900e2))) (q (q (w 0x24bc4bc82ff035a 0x16c597807d007e 0x1c4c38787fd00f2 0x1440e388450c9a) (w 0x2ac400780170d6a 0x93426f889e8043 0x304c307853501ee 0x36e201fc6230822)) (q (w 0x19a436482870c66 0x13c04286a716ae 0x844ab40438d1a 0x1b240d58db880a3) (w 0x23e427985170cd2 0x13c04286a716ae 0x16e3468a1900a7 0x1a6434d84df07ed)))) (q (q (q (w 0x30a02ec5d90d2a 0x3043f040799362 0x28645a78087116a 0xbfc02e80370ce2) (w 0x16c00d884515ba 0x2b7449f82ff00ba 0x845588051108a 0x25d202ec017001e)) (q (w 0x2360bb822500b2 0x2114387893f12ae 0x5c35a805d165e 0x31d202ec0211562) (w 0x30c3f081450826 0x211438789b1010e 0x17f2054cb170e2a 0x8ac47d89e516ee))) (q (q (w 0x2114416870f044a 0x1a3405480528157 0x2a631a801714aa 0x26fc00e84cb1389) (w 0x2d605a8266803b 0x2a44df89b1138a 0x20b436886b50036 0x19343fe884515ba)) (q (w 0x220a054c0170bbe 0xd341b681431436 0x1a3459a8c9d0b16 0x30601b88a51936) (w 0x137c6028c5b0dc1 0x31e34a86990d36 0x25c406089730bb6 0x14417f80ab0152))))) (q (q (q (q (w 0x211456e8021127e 0x1742ef8ab1001e 0x237c02540a9802e 0x1f4046893b125e) (w 0x211438780a9165e 0x158400b86b500ba 0x12e0108ab1001e 0x2fbc3cb89190465)) (q (w 0x13a02ec4f30a72 0x17602e8b7b0c46 0x1f65588021127d 0xd3c153816906fd) (w 0x27e40e481fd06a2 0x273403c8395122a 0x20f43bd89031362 0x1c4c04f8b170e2a))) (q (q (w 0x14403cc2ff038e 0x25d4010804b00fa 0x89402c40518042 0x2114387895702ee) (w 0x24fc03c895680fb 0x89408d407992ea 0x13cc303408d84d6 0xcfa054c5390a7a)) (q (w 0xbfc4fd8169011a 0x2ae5de8a06811b 0x273427485911211 0xbea060c997116a) (w 0x41c11380450552 0x4e00981c90d4a 0x1fa44a34045839a 0x2b34067c9531296)))) (q (q (q (w 0x2a345d38d9681a3 0x71c38981bb06e6 0x3ae2748b9c81ab 0x2c3a077c4f904f5) (w 0x15d42bd84df196a 0x3be077877908c6 0x62a079c4f91061 0x99420c88d10d36)) (q (w 0x3d64228add121e 0x1b72077cc9901dd 0x20dc2cd839b190e 0x159c35e40f9907a) (w 0x3f617f869d13ca 0x234455e85251055 0x195432840ff9186 0x41e14a801a8203))) (q (q (w 0x6a084c25b0035 0xb4c00d410f85a2 0x46e165801a8233 0x6a08ec4510035) (w 0x2c1c00d4129960a 0x4be166801a8257 0x6a099ca550035 0x1c9c00d41398ce2)) (q (w 0x5162f0801a827f 0x6a0a3c4b30035 0x5cc00d414b8486 0x5460ee801a829f) (w 0x6a0a9c29b0035 0x2bcc00d415785be 0x1fe03f801a82bb 0x6a051c0a30035)))))) (q (q (q (q (q (w 0x3405e401b80ae 0x2f62a4820a80af 0x2ee31180bb0d91 0x2a42003c5ed000d) (w 0x5c46a4161849a 0xe440ba823682d3 0xe0c1878251049e 0x1dac09489e506fa)) (q (w 0xae43bd82e314c6 0x17c05188c9143a 0xbfc33088cd1176 0x91c2e38a1c8147) (w 0x1a943bd81590572 0xa2c0518231107a 0x235c46185df0c96 0xcc400b8a3711a2))) (q (q (w 0x15a051c1690cc2 0x232440a8ae9058a 0x82a094c8d9072a 0xe5441c81430b7e) (w 0x28dc05188c311b2 0x5c46588d70662 0x3940bd40a38682 0x70c41f40e58a92)) (q (w 0x27a407e416b8a92 0x1dec3bf8a631082 0x1b446a40fd949a 0x1b407e88d880db) (w 0x5c51b88d11186 0xd04051876f0662 0x1b400b8b7480db 0x1b240a08b8680db)))) (q (q (q (w 0x46432940a38d9a 0x13c487845d0f7e 0x3f62ef8bc909ca 0xbfc0a0cc2511a9) (w 0x5ce58b876712ae 0x20cc0ac84930ad9 0x23540bac3310142 0x1b458b84c101fa)) (q (w 0x235402589a482f7 0x12c0cc417b82f6 0xd04110817a82fb 0x17ac2f2869482f7) (w 0x5ce1a0817282ff 0x22c461811103a5 0xd4c43f8cf10432 0x174458b84c102e6))) (q (q (w 0xcc403680fd0142 0xe3409e408b82f6 0x5fc0b9813b0b72 0x2b7458b871505fe) (w 0x3f4050808b108a 0x5ec03686350662 0x10640ed86c48117 0x14e426f82750d36)) (q (w 0x28c1a689fb01ee 0x2c5c3b3895705fe 0x22c036884515ba 0x344626821c81fb) (w 0x2c5c26081111066 0x3464a9894707fa 0x34409ec3411185 0xcc407e80a10116))))) (q (q (q (q (w 0xf601e88d48117 0x20cc00a8225012d 0x21d204bc1ad02ee 0xe4c04b88991a82) (w 0xd3c09d85b90722 0x1d9c260803d06a6 0xbfc0bf8b170e2a 0xf41a8884515ba)) (q (w 0x3f4050808b0682 0x1dbc0bd86350662 0xcdc022403d82f6 0xabc1c7810d0e0a) (w 0x130453c8677135e 0x211456e817f162e 0x7dc4e6404585fe 0x22e4228add02fe))) (q (q (w 0x255c17f803d0c6a 0x117404a8026807b 0x25606c88d4804f 0x2e742ac828b0201) (w 0x5c4465881513f2 0x15c0f784e9099e 0xdca04bc2ff0806 0x23646ca8da10026)) (q (w 0x130456e817f03ee 0x4e17f8b17108a 0x18d44ab82ff0115 0x29d452480a48117) (w 0x2962e8820f0426 0xf61a082210079 0x293a068c0550141 0x34400185f3028e)))) (q (q (q (w 0xcc446c80371172 0x341a068cb170982 0x6c0a38a75123e 0x192432a80550142) (w 0xcc402f845d12b6 0x130441e8837007a 0xc8c0d7401b962e 0x2d4c111806f0d92)) (q (w 0x239409686ab01e2 0x4ac09f804f0e36 0x5642cc86910ebe 0x252c4ad890f0072) (w 0x2d2c07384a901da 0x25342ef88c30036 0x113a01cc03d00da 0x20cc2a08b9d02de))) (q (q (w 0x10ac01c80a109d2 0x2d2c4ad80e710aa 0x2534461801b1296 0xf431a8331129e) (w 0x1b458b84c1090e 0x19c068401b8bbe 0x18d400981f7090e 0xbfc0bf803d1696)) (q (w 0x6c036884515ba 0x161451d401b8682 0xe641e88370ef6 0x12e422a812f0d0d) (w 0x10245ff405f8cc6 0x11743248be7009e 0x14e2037c5df1696 0x13cc329822f16ba)))))))) (q (q (q (q (q (q (q (w 0x346001845d028e 0x3b6280876b1a61 0x192c21e86550f85 0x3f614580f18ca6) (w 0x21fc2a581050125 0x24e4a683310142 0x4b4080c3411439 0x43604b83c0820b)) (q (w 0x25344ad80eb1295 0xf4082801a81d7 0x230a00dc03d16a2 0x2cc2010c94d0042) (w 0x33ec0cd838d0d52 0x21414585b306fa 0x41667586611632 0x4be5f38cef009d))) (q (q (w 0x236448580591351 0x4bc05081f712f2 0x1c5456e817f020a 0x18d41988b17108a) (w 0xbfc2ef8ceb0d6a 0xf400d806d0042 0x12440df85c080b3 0x195421e85590702)) (q (w 0x724145864b0ca6 0x100c3d2839513f2 0xbfc2e38077038e 0xf0450e819107fa) (w 0x1b402c8057064a 0x1662ef801b007a 0x8c431a80130041 0x6c01e85df00b2)))) (q (q (q (w 0xf402c8231021a 0x2a1a02cc5df0036 0x28b4042843d196e 0x18a03bcceb0cc2) (w 0xbfc4228add02fe 0x1661a0805880c7 0x2222086cd830145 0x236444b83531436)) (q (w 0x1cb2097c83d0ef6 0x42c08981790002 0x1c54403888503fa 0x4141184001962e) (w 0x8c41848042820b 0x42e1078a748087 0xd3409883d51186 0x132426a813510b6))) (q (q (w 0x17345fd85d10952 0x251c2ef804317ce 0x1de03b82308087 0xe9467b8a4910fd) (w 0x2fdc5d384e710b6 0x2c5c2608111013e 0x158447181c70f76 0x44e53a8a48813f)) (q (w 0x230c109820f10fe 0x27e4ad85d1013e 0x27c06781110279 0x10c05083fd00ee) (w 0xf41988953128e 0x1dec2ef80590036 0x1e9458b84c1107a 0x10e03681c70f76))))) (q (q (q (q (w 0x4bc1ea810b0ba1 0x1dec051810d069a 0xbfc4228add107a 0x1c543b3818680ef) (w 0x2b7417f817f162e 0x44c44b409f908a 0x23642e88213041e 0x242c03b80a1013e)) (q (w 0x5fc08281f700c6 0x1c5456e804305fe 0x1b431a8b17108a 0x177c09580590036) (w 0x16200dc331007a 0x151200dc01b0ede 0x95201ec01b0066 0xe441c78269044a))) (q (q (w 0x1d9c0a1867713ca 0x211456e817f162e 0x1494094404385fe 0x28cc072405991ae) (w 0x1f241d98aba80db 0x3ba03bc16702ba 0x18dc3bd87471082 0x1dc46c8059149a)) (q (w 0xbfc19888d71356 0x1b415c40599196 0x152431b88d90cc2 0x109c3b8848880db) (w 0x287c1be824d0516 0x3dc6c88a630ed6 0x25f40c6831f0ef6 0x28402c88990726)))) (q (q (q (w 0xcc446b89ab00da 0x236202cc8cb05fe 0x15c2a4816b0416 0x235c4d588cb00b2) (w 0x5740aa40598662 0x11e4076406d82ce 0x2ba43bd850b0aba 0x29341ca863700c2)) (q (w 0x21d403688d90a4a 0xbfc46b86351a82 0x6a411a8cc880c3 0x64161874d0ea6) (w 0x58c531876b143e 0x63418f877b02ca 0x18444c839312fa 0x22ec46b85f50c6a))) (q (q (w 0x2574101406185fe 0x350405b406d83c2 0x230c02c806100da 0xcc19888d71356) (w 0xce1a0803d0036 0x1cc40be871300a9 0x28401ec6350662 0xcc00d805b00b3)) (q (w 0x10c46140618662 0x6c2fa806100ef 0x6c132804a80c3 0x28408881b2813f) (w 0x18403b8331013e 0x21d2030c01b0bea 0x28401e8abb1a76 0x6c23b8c0900b6)))))) (q (q (q (q (q (w 0x5d201ec3310066 0x6c39880b30e26 0x2aea04fc09f00ef 0xd4c01e809f005a) (w 0x302423b8061069a 0x14a016c0330036 0xf600d8033007e 0x8cc2f6841b01bd)) (q (w 0x2cec23081251a1e 0xf4333845902a6 0xfe2ec80330036 0x14e31186690109) (w 0xb401f833100b1 0x1862fa804280b3 0x3a436680530bd9 0xd341a988751a76))) (q (q (w 0x237402c88c300c2 0xb4019801b007e 0x6c13280b2805b 0x13c3538ba280a7) (w 0x16ec02740599692 0x27e05d86cc810b 0x2354016805300ed 0x22fc11c402d934a)) (q (w 0xb430e816702ba 0xf2016c01b0066 0x6c019805b0bb2 0x14e59a85ec807b) (w 0xb203bcb490109 0x34ec6c2402d8682 0xcc60484771b32 0x3632042c02d0036)))) (q (q (q (w 0x3446e809f1936 0x41c026409f9a76 0x37407485ed0cd2 0x28743e7859d1a76) (w 0xb400d80330682 0x34ec2b481f8809b 0x13404240a38d52 0x1a54090887a809b)) (q (w 0x32b2042c84515ba 0xcc0518c0908ee 0x28e026802d0036 0xd043e7809f0b39) (w 0x28c016801b0066 0x263415f83f8813f 0x1344a680a3013e 0x402026c02d00ae))) (q (q (w 0xb4026861d0196 0x1a016c01b0066 0x2cd40fd890108ba 0x1e02d84771812) (w 0x1844233849b0b99 0x2cd400581fb1202 0x302404d400b9812 0x2c333847d1676)) (q (w 0x13a003c477000e 0x173413c86a71742 0x2e31286cd050e 0x2f0c01f8181076d) (w 0x17b400588dd1716 0x6c0168b35000e 0x7cc0de400b8066 0x2e84678834d049a))))) (q (q (q (q (w 0x17341ff86cd0142 0x1164027803d0c46 0x8fc5d18d0f0d4e 0x6c019802d0016) (w 0x1a6c042400b8662 0x1dc14380a1007b 0xcc401680070bb2 0xfe00d80330016)) (q (w 0x1894366834d0285 0x14c01f8bc3071a 0x6c019802d000e 0x176404280a0809b) (w 0x199c370869b0016 0xcc0038053007e 0xfe01683310036 0xfe01f800d0099))) (q (q (w 0x2842ec803d1745 0x1c005803f00b2 0xcc400d8033005a 0x1c6908d0e800f) (w 0x251a003c02d007e 0x1ad4461894d00fa 0xd44394400b8066 0x7dc1c880431216)) (q (w 0x2c17f817f06fa 0x1ad400d85f50c6a 0x2b7458b8715000e 0x32ca016c033108a) (w 0xb40508139010e 0x4cc00380270662 0x22420e402d8036 0x7840068a1d0f9e)))) (q (q (q (w 0x182c187881b005a 0x3024087811b0136 0x19e414586490682 0x1c0198027184e) (w 0x2c3c11640278036 0x1214015801f01e6 0x187452080ab0c12 0x6c0038033004e)) (q (w 0x2c3c09c822e803f 0x11f446e857b0a7e 0x7e00d801f08b2 0xbfc352814d0d31) (w 0x230a013c84515ba 0x152015c94d00a2 0x9c1a088c30782 0x130422e864f0516))) (q (q (w 0xf04005402d962e 0x236403e89a88017 0x1ad431a806303ee 0x2c17f817f000e) (w 0xf6019884515ba 0x17641458647004d 0x3a464186c8804f 0xbfc3e786950d36)) (q (w 0xb41a0800b007a 0x17405086790bb2 0xcc400d8007003e 0x2e019884515ba) (w 0xa72016c3c10055 0x1aac607403d8c82 0x1364175804f0bda 0x2ac6188b2707da))))))) (q (q (q (q (q (q (w 0xcc003801f0016 0xcc005803d0036 0x2e00f801b000e 0x7c327802712ad) (w 0x1a62013c00b08b2 0x137c4228add096e 0x1764198802718b6 0x116414e800b003e)) (q (w 0x1c00d80330016 0x4e31a80128017 0x9e1a0801f800e 0x7ba01ec341012d) (w 0x9c01e83f90682 0x9e4228add000e 0x1284253808f09b9 0x1a6c36586230c02))) (q (q (w 0x21fc2ec8103010a 0x10f409b86490c9e 0x25344a580eb09d2 0x2c0e387bb004e) (w 0x99405080070cf2 0x9e19880330036 0x255a01ec3410781 0x4e1a080070026)) (q (w 0xd04016403f8016 0x25c1fc81ee809b 0x2b741a0805380ae 0x134003800b108a) (w 0xfa013c027007e 0x9e013811d0202 0x1c4228add00a5 0x4e009804d0682)))) (q (q (q (w 0x252013c00b004e 0xac201fc0070662 0x1c0498d6101d2 0xcc01382650016) (w 0x2c00f404d8036 0x4041a0804d0017 0xcc013801b029e 0x52c5d8402d805a)) (q (w 0xb2026c0e70952 0x2dea005c00b0682 0x2a016c61d08be 0xb43e7400b8682) (w 0x9c003800b0682 0x8e2005c0330036 0x9e6b080e906d6 0x230a016c0fb0035))) (q (q (w 0x252c1a0826501c2 0x121c00d85f50662 0xb400f4053805a 0x22a00fc34100a6) (w 0x38c363402d800e 0xb5c1748b150d66 0x7c01682c118a2 0x914003801b0066)) (q (w 0x34b411d401f8016 0x2c22e8003018a 0xd4438b40538036 0x22140008049069e) (w 0x22ec466839513f2 0x15c31a83410806 0xbfc0fa82010ac2 0xa940038957134a))))) (q (q (q (q (w 0x1d12024c01f0016 0x31441f682e90afe 0x14c02480558582 0x2c003801b0066) (w 0x180c63182ba8093 0x2ea412680f10bb2 0x2054274808f072a 0x7bc50e840302ae)) (q (w 0xd040fa810700ae 0x49c0b08ba880a7 0x55c465808f0222 0xf40838057143a) (w 0x14c4d483950682 0xcc00d803d05fe 0x12400f800b000e 0x7c0248012803f))) (q (q (w 0xcc005801f00aa 0xfa005c0070036 0x302009c01b01f6 0x255c17f801311d6) (w 0x3ec13280a1000e 0x2d44198801b0016 0x1447240138016 0x15d45d480250502)) (q (w 0x37c10f86430c82 0x8e40138c0904f2 0x35840a58c51164e 0x141a68060800b) (w 0x14542e684d5176a 0x303c6b0832716f6 0x2c0038bbd0ba2 0xcc009802d0c3a)))) (q (q (q (w 0x83c2f840058036 0x35842e8834d000a 0x2c003801b005a 0x16005876f0066) (w 0x1e1c284170051 0x1c005c3c90fc1 0xd340a040078006 0x4e58b876713fa)) (q (w 0x1b3200dcb250045 0x1c41a684a50842 0xcc405081ad184a 0x13c009801b11aa) (w 0x1d9c2608c71185a 0x2840b48005162e 0x255c17f8331000e 0xe001800a8027))) (q (q (w 0xbd42ed80690da5 0x5b4046834f103a 0x6b44198c25066e 0x2c5c3b384c10222) (w 0xbfc0bf864d0ffa 0x27e43a4884515ba 0x26fc4e688d504ce 0x20f43bd80b91206)) (q (w 0x2e17f8b170ece 0x4c00580110005 0xcc400380a112ae 0xe0b486b5000a) (w 0x1e46a833100f1 0xc46a80511349 0x2041e681c88017 0x26fc4e282670ada)))))) (q (q (q (q (q (w 0x5fc32687fd1206 0x144228add05fe 0x282008c6d10d6a 0xcc40088b4301ea) (w 0x255c17f800b02d2 0x46002884515ba 0x44005833101b1 0x3c46a401191aa)) (q (w 0x20a005c00b0022 0x5dc112844102da 0x15c58b87670222 0x1a446a800f85fe) (w 0x13b434a864d0ffa 0x211456e85db0d32 0x100a008c05705fe 0x361c0f78011018e))) (q (q (w 0xc9401e85db05fe 0x2b7400580570346 0x26fa005c005108a 0x1ff44168903016a) (w 0x2b7417f817f0c9a 0xd040054011908a 0x5c27280da8017 0xd04005800511a6)) (q (w 0x6e22989be8027 0x144228add018e 0x27200fc95705fe 0x10c4688353006e) (w 0x9600b85248047 0x1a001c3410005 0xe1a08003003e 0x1a6c050890f0831)))) (q (q (q (w 0x42003c695170a 0xd0400981690d6a 0x4e4ab80050da2 0x1a540128007132d) (w 0x211456e80230bb6 0x2c00182ff0172 0x255c00280130662 0xee45ba40078682)) (q (w 0x27ea009c83d0ef6 0xd541dc819d02a2 0x4400d80310076 0x26fc4e2826712ea) (w 0x1d9c41e877b0da2 0x1ff4422882d162e 0x1c4ab80050c9a 0x12ec052801c800f))) (q (q (w 0x255c17f8007036a 0x20f43bd83310006 0x2c002884515ba 0x1e00b80fe8007) (w 0xe00183410441 0x2e0b680150119 0x5dc08881ad1066 0x241a08a368023)) (q (w 0x262fa80430662 0x46050801111a9 0xcfc3c6800b06e5 0x235458b876705fe) (w 0x9d426f853901ee 0xd3417f86c90d36 0x255c00480110086 0x130400185f50662))))) (q (q (q (q (w 0x8841a08b170ece 0x5c09e40038682 0x1c842a481148017 0xe4416b870500ca) (w 0x6400b80131496 0x201c58b8767143e 0x8f2008c00305fe 0x2d0c2e386131982)) (q (w 0x4402b8a1d1aea 0x93c34c84df0192 0x234434d86a10bb6 0x22ec46988cb0ffe) (w 0xcc451b8807119a 0x211456e883d104e 0xc58b8767143e 0xbfc00b88d7000a))) (q (q (w 0x33946ba40118016 0x232c2ee800900ae 0x287c126883d104e 0x235c0028b170ece) (w 0x68200ac2ff002e 0x441038a050ab6 0x232c0058003002a 0x5c46b8331146e)) (q (w 0x2cdc3ff40118682 0x140098009071a 0x1dbc00582ff002e 0x2d2c004c3410022) (w 0x2e1a0802b0006 0x5e2008cb4b00a1 0x1144d14013819a 0x10c112824f0102)))) (q (q (q (w 0x1ff458b876713ca 0x2b7417f817f0c9a 0x30c0694015908a 0x23fc4d1813b0096) (w 0xbfc0bf8b170e2a 0x33a400a884515ba 0x2435a800b02ce 0x6600280030da2)) (q (w 0x11c00dc0d703b1 0x20b458b87150bb6 0x211456e82ff02fe 0x444d0401d86a2) (w 0x2435a816719d2 0x1f7418e40118006 0x743698225103e 0xd4400c80110bb6))) (q (q (w 0x146748015069e 0x20b435a81670da2 0x24001884515ba 0x6a008c00b05fe) (w 0x2c5c38a85db005e 0x5fc32687fd105a 0xd444228add05fe 0x461a080108033)) (q (w 0x1aa44f2834d0d8d 0x30243058239049a 0x4430e81670bba 0x2c58b8767000a) (w 0x303a005c0090006 0x17740a282390d52 0x2430e8167000a 0x2d5c04840118006))))))))) (q (q (q (q (q (q (w 0x240058143071a 0x2a6c001401b8006 0x2400d834d0016 0xd9a00dc03d0017) (w 0xc0b38c250682 0x15c0048b170ece 0x7600d82ff0016 0xd0411380190649)) (q (w 0xbfc00e83cf06fa 0x1b4458b87150036 0x1401a80090d6a 0x2c0f085d10016) (w 0xd0407f40098022 0x244228add002e 0x1cc05f400b800a 0x201a008cb170982))) (q (q (w 0x94416184290602 0x8dc38287fb063a 0xf541cf83a3187a 0x2114416883d0ef6) (w 0x7664386948037 0x6e200fc84515ba 0xccc0e7831d00d6 0xd3400f8301066a)) (q (w 0x216c48e80110036 0x1dec4618021025a 0x20b458b84c1107a 0xc00586b5108a) (w 0x2bec4aa894f11c6 0x244ad8953000a 0x5446c40218682 0x5641e877b122a)))) (q (q (q (w 0x6648580191385 0xe407c80130d31 0xaac46588d1157a 0x8dc38282dd0e5e) (w 0x7240fe8227054e 0x641ca89d913f2 0x541a6834f06a2 0x2c5c38a84c10172)) (q (w 0x2b7417f817f0d6a 0x242c0404013908a 0x20f43bd89150086 0xbfc0bf864d0ffa) (w 0x4a00ac84515ba 0x1400480210682 0x4e01e800b8016 0x72418d872f02f1))) (q (q (w 0xe5400780010fd6 0x13b40ad819d07fa 0x1a434a86990322 0x176c5c2819f025a) (w 0x100c192859d143a 0xd402b80030682 0x211456e882d0016 0x14004864d0ffa)) (q (w 0x6a000c01305fe 0x86c42d891d0022 0x1dec1ea8a750ba2 0x25544a788e3107a) (w 0x1ad4004895b000a 0x2d44000400b802e 0xcd400f400f8006 0x35040078cf701aa))))) (q (q (q (q (w 0x2c1a6835310fe 0x2bec00088c3002e 0x2e1a08953000a 0x1e0028009000d) (w 0xb741558c870ffd 0x7f411382a70e0a 0x641ca89f913b2 0x541a6834f06a2)) (q (w 0x1c5426080070d6a 0xbfc0bf80b9162e 0x244228add0016 0x43b78341000a) (w 0xcc400b81e68003 0xd0400b88c30012 0x2e05e8056800f 0x232c4ae807500d9))) (q (q (w 0x28dc46b88d90016 0x2400180170662 0x1e1a0800703c2 0x2a42bb849b03d5) (w 0x2ef451f8bb10c8a 0xcf453a82d701ee 0x187430481430cee 0x9340048b170ece)) (q (w 0xc00285dd1482 0x1ec2b080070002 0x424004894d009a 0xc00285dd1482) (w 0x10a005c001000e 0xc2fa800b00f6 0x2872005c0070002 0x341a08485029e)))) (q (q (q (w 0x2400285dd0016 0x2e00180070002 0x149c47a81490081 0x18745d78d610132) (w 0xcc42ee85d10296 0x24000800b000e 0x2302000c003000a 0x24fa001c0011562)) (q (w 0xd0446040058002 0x165588004800f 0x1ba004c00103ad 0x13d4470400b80be) (w 0x2b407b83850a72 0x48a006c0d11266 0x2b9c274858501fa 0x34597800b1266))) (q (q (w 0x4fc4958943072a 0x19c5f3804f0bbe 0x5c02f8001090e 0x694329400b800a) (w 0x2c0388119014e 0x19c4a183950bbe 0x144608017090e 0x2e00089351256)) (q (w 0xd040058b510009 0x36033807e8017 0x44958005090e 0x5c003400b8016) (w 0x2e000800b001f 0x195c22682f910ad 0x1a4529863f06fa 0x4c1bc801c8027)))))) (q (q (q (w 0x1bd41a6826f02e2 0x2b743fe811f072a 0x1dec4a180af0e2a 0x2c5c422864d0022) (w 0x24ac576883d00ce 0x24ec49e893711be 0x4b442c80170002 0x2c0008005090e)) (q (w 0x3a003c001000e 0x24ac0028487001a 0x75c55880070002 0x14449a40058002) (w 0x1e00280011562 0x9bc1888bdb05b9 0x16e444284c1054e 0xe4c58b81170286))) (q (w 0x24dc49788a102be 0x14000892b11be 0x2ac400380010162 0x35741a080090006) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  intro h23 h32 h55 h56 h57 h59 h61 h95 h96 h97 h108 h110
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3806,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u32 Z793 32),Z1765,Z2623⟩,⟨⟨(R Z323 u23 23),Z3926,(R Z323 u23 23),(R Z323 u23 23)⟩,(R u82 Z1008 82),(R u98 Z1943 98),Z2904⟩,⟨⟨Z519,Z4008,Z519,Z519⟩,(R u57 Z1251 57),(R (R Z2116 u97 97) u121 121),Z3319⟩,⟨⟨Z648,Z4117,Z648,Z648⟩,(R (R Z1471 u31 31) u61 61),Z2330,Z3617⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3848,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z827 u96 96),(R Z1796 u97 97),Z2680⟩,⟨⟨Z359,Z3944,Z359,Z359⟩,Z1071,(R (R Z2005 u111 111) u119 119),(R u57 Z2969 57)⟩,⟨⟨Z545,(R Z4028 u23 23),Z545,Z545⟩,(R u82 Z1323 82),Z2177,Z3422⟩,⟨⟨Z674,Z4135,Z674,Z674⟩,(R u32 Z1514 32),Z2351,Z3683⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3881,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z907 82),Z1855,Z2732⟩,⟨⟨Z406,Z3964,Z406,Z406⟩,(R u82 Z1115 82),Z2044,(R Z3096 u59 59)⟩,⟨⟨Z586,Z4048,Z586,Z586⟩,(R u95 Z1372 95),Z2224,Z3489⟩,⟨⟨Z729,Z4156,Z729,Z729⟩,(R u127 (R u95 Z1594 95) 127),Z2450,Z3726⟩⟩,⟨⟨⟨Z244,Z3908,Z244,Z244⟩,Z966,Z1894,Z2781⟩,⟨⟨Z455,Z3984,Z455,Z455⟩,Z1212,Z2065,(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨⟨Z622,Z4088,Z622,Z622⟩,Z1418,Z2276,Z3574⟩,⟨Z777,(R u34 (R u1 Z1669 1) 34),(R (R Z2539 u97 97) u121 121),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3816,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u32 Z797 32),Z1770,(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z332,Z3931,Z332,Z332⟩,(R u82 Z1012 82),Z1959,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z525,Z4014,Z525,Z525⟩,Z1282,(R u34 Z2125 34),Z3327⟩,⟨⟨Z653,Z4122,Z653,Z653⟩,(R u95 Z1487 95),Z2335,Z3632⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3859,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 (R u1 Z838 1) 18),(R u34 Z1802 34),Z2691⟩,⟨⟨Z380,Z3951,Z380,Z380⟩,(R u18 Z1081 18),Z2011,Z3004⟩,⟨⟨Z551,(R Z4033 u23 23),Z551,Z551⟩,(R u82 Z1331 82),(R Z2191 u59 59),Z3437⟩,⟨⟨Z702,Z4140,Z702,Z702⟩,Z1532,(R u63 Z2388 63),Z3690⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3885,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z914 82),Z1868,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u1 Z421 1),Z3971,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1156,Z2051,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z597,Z4054,Z597,Z597⟩,(R u95 Z1384 95),Z2229,Z3496⟩,⟨⟨(R Z745 u31 31),Z4161,(R Z745 u31 31),(R Z745 u31 31)⟩,(R u127 (R u95 Z1599 95) 127),Z2459,Z3738⟩⟩,⟨⟨⟨Z287,Z3912,Z287,Z287⟩,(R u18 Z971 18),(R Z1901 u97 97),Z2788⟩,⟨⟨Z492,Z3994,Z492,Z492⟩,Z1224,(R u57 Z2076 57),(R (R Z3228 u110 110) u125 125)⟩,⟨⟨Z630,Z4104,Z630,Z630⟩,Z1430,Z2294,Z3582⟩,⟨Z781,(R u98 Z1735 98),(R u34 (R u18 Z2560 18) 34),Z3787⟩⟩⟩,⟨⟨⟨⟨Z88,Z3833,Z88,Z88⟩,Z808,Z1780,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z341,Z3935,Z341,Z341⟩,(R Z1044 u23 23),(R Z1979 u55 55),(R u57 Z2932 57)⟩,⟨⟨Z531,(R Z4018 u23 23),Z531,Z531⟩,(R u18 Z1290 18),(R u98 Z2151 98),Z3335⟩,⟨⟨Z660,Z4126,Z660,Z660⟩,(R u32 Z1502 32),Z2339,Z3639⟩⟩,⟨⟨⟨Z172,Z3864,Z172,Z172⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1826 98),Z2697⟩,⟨⟨Z392,Z3955,Z392,Z392⟩,(R u18 Z1088 18),Z2026,(R Z3015 u121 121)⟩,⟨⟨Z558,Z4039,Z558,Z558⟩,Z1341,(R Z2196 u59 59),Z3458⟩,⟨⟨(R Z719 u110 110),(R Z4145 u56 56),(R Z719 u110 110),(R Z719 u110 110)⟩,Z1536,(R u63 Z2396 63),Z3704⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3897,(R u65 Z225 65),(R u65 Z225 65)⟩,Z937,Z1877,(R Z2751 u125 125)⟩,⟨⟨(R u65 Z437 65),Z3975,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u95 Z1166 95),Z2055,Z3177⟩,⟨⟨(R Z614 u108 108),Z4058,(R Z614 u108 108),(R Z614 u108 108)⟩,(R u32 Z1399 32),Z2235,Z3521⟩,⟨(R Z750 u31 31),(R u32 (R Z1627 u31 31) 32),(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3749⟩⟩,⟨⟨⟨Z300,Z3917,Z300,Z300⟩,(R u18 Z983 18),(R u34 Z1910 34),Z2799⟩,⟨⟨Z504,Z3998,Z504,Z504⟩,(R Z1234 u96 96),Z2086,(R u63 Z3265 63)⟩,⟨⟨Z634,Z4108,Z634,Z634⟩,(R Z1442 u96 96),(R Z2302 u61 61),Z3594⟩,⟨(R u32 Z785 32),(R u98 Z1742 98),(R u98 (R u82 Z2586 82) 98),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3840,(R u1 Z102 1),(R u1 Z102 1)⟩,Z816,Z1791,(R Z2670 u56 56)⟩,⟨⟨Z346,Z3940,Z346,Z346⟩,Z1059,(R Z1984 u55 55),(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z539,(R Z4024 u23 23),Z539,Z539⟩,(R u18 Z1302 18),Z2170,Z3372⟩,⟨⟨Z667,Z4131,Z667,Z667⟩,Z1509,Z2344,Z3651⟩⟩,⟨⟨⟨Z186,Z3874,Z186,Z186⟩,(R u82 Z901 82),(R u98 Z1841 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z401,Z3960,Z401,Z401⟩,(R u82 Z1103 82),Z2040,Z3087⟩,⟨⟨Z564,Z4043,Z564,Z564⟩,(R (R Z1363 u31 31) u59 59),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3464⟩,⟨⟨(R Z723 u110 110),Z4151,(R Z723 u110 110),(R Z723 u110 110)⟩,(R Z1548 u96 96),(R u63 Z2402 63),Z3719⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3901,(R u65 Z233 65),(R u65 Z233 65)⟩,Z952,Z1886,Z2762⟩,⟨⟨(R u65 Z447 65),Z3980,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1196 32),Z2059,(R Z3198 u61 61)⟩,⟨⟨Z618,Z4063,Z618,Z618⟩,(R u32 Z1406 32),Z2241,Z3559⟩,⟨(R u95 Z762 95),(R u32 (R Z1631 u31 31) 32),Z2488,Z3760⟩⟩,⟨⟨⟨Z307,Z3921,Z307,Z307⟩,(R u82 Z998 82),(R u34 Z1922 34),Z2805⟩,⟨⟨Z513,Z4004,Z513,Z513⟩,(R u57 Z1242 57),Z2103,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z640,Z4113,Z640,Z640⟩,Z1464,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3613⟩,⟨(R u32 Z789 32),Z1752,Z2598,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3808,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u32 Z794 32),Z1766,Z2624⟩,⟨⟨Z328,Z3928,Z328,Z328⟩,(R u82 Z1009 82),(R u98 Z1944 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z520,(R Z4009 u56 56),Z520,Z520⟩,(R u57 Z1254 57),Z2117,Z3321⟩,⟨⟨Z650,Z4118,Z650,Z650⟩,(R (R Z1473 u31 31) u61 61),Z2331,Z3618⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3849,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z828 u96 96),Z1799,Z2681⟩,⟨⟨Z377,Z3945,Z377,Z377⟩,Z1074,(R (R Z2008 u111 111) u119 119),(R u57 Z2971 57)⟩,⟨⟨Z546,(R Z4029 u23 23),Z546,Z546⟩,(R u82 Z1325 82),Z2179,Z3424⟩,⟨⟨Z694,Z4136,Z694,Z694⟩,(R u32 Z1515 32),Z2354,Z3684⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3882,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z909 82),Z1860,Z2733⟩,⟨⟨(R u1 Z415 1),Z3965,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1119 82),Z2045,Z3112⟩,⟨⟨Z590,Z4049,Z590,Z590⟩,(R u95 Z1373 95),Z2226,Z3491⟩,⟨⟨Z731,Z4157,Z731,Z731⟩,(R u127 (R u95 Z1595 95) 127),Z2453,Z3733⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3909,(R Z272 u2 2),(R Z272 u2 2)⟩,Z967,Z1898,Z2782⟩,⟨⟨(R Z483 u2 2),Z3985,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1214,(R u57 Z2067 57),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z624,(R Z4095 u56 56),Z624,Z624⟩,Z1424,Z2281,Z3575⟩,⟨Z778,(R u34 Z1719 34),Z2541,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3817,(R u65 Z29 65),(R u65 Z29 65)⟩,Z804,Z1777,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z333,Z3932,Z333,Z333⟩,Z1023,Z1962,(R u57 Z2920 57)⟩,⟨⟨Z528,Z4015,Z528,Z528⟩,(R Z1285 u121 121),(R u34 Z2128 34),Z3328⟩,⟨⟨Z654,Z4123,Z654,Z654⟩,(R Z1498 u125 125),Z2336,Z3633⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 (R u1 Z840 1) 18),(R u34 Z1810 34),Z2692⟩,⟨⟨Z383,Z3952,Z383,Z383⟩,(R u18 Z1082 18),Z2013,Z3007⟩,⟨⟨Z554,Z4034,Z554,Z554⟩,(R u82 Z1332 82),Z2192,Z3445⟩,⟨⟨Z703,Z4142,Z703,Z703⟩,Z1533,(R u63 Z2390 63),Z3692⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3886,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 (R Z916 u66 66) 82),Z1872,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u1 Z423 1),Z3972,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u95 Z1157 95),Z2052,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z599,Z4055,Z599,Z599⟩,(R Z1391 u123 123),Z2230,Z3498⟩,⟨⟨(R Z747 u31 31),(R Z4163 u56 56),(R Z747 u31 31),(R Z747 u31 31)⟩,(R (R u95 Z1600 95) u96 96),Z2460,Z3739⟩⟩,⟨⟨⟨Z288,Z3913,Z288,Z288⟩,(R u18 Z972 18),(R Z1903 u97 97),Z2793⟩,⟨⟨Z497,Z3995,Z497,Z497⟩,Z1227,Z2077,(R (R Z3229 u110 110) u128 128)⟩,⟨⟨Z631,Z4105,Z631,Z631⟩,Z1436,(R Z2297 u61 61),Z3589⟩,⟨Z782,(R u98 Z1736 98),(R u34 (R u18 Z2561 18) 34),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3835,(R u1 Z99 1),(R u1 Z99 1)⟩,Z810,Z1781,Z2647⟩,⟨⟨Z342,(R Z3936 u56 56),Z342,Z342⟩,(R Z1046 u23 23),Z1980,(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨Z532,(R Z4020 u23 23),Z532,Z532⟩,(R u18 Z1293 18),(R u98 Z2152 98),Z3337⟩,⟨⟨Z663,Z4127,Z663,Z663⟩,(R u32 Z1503 32),Z2341,Z3641⟩⟩,⟨⟨⟨Z174,Z3866,Z174,Z174⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1828 98),Z2699⟩,⟨⟨Z394,Z3956,Z394,Z394⟩,(R u18 Z1089 18),Z2029,(R Z3016 u121 121)⟩,⟨⟨Z559,Z4040,Z559,Z559⟩,Z1343,Z2211,Z3460⟩,⟨⟨(R Z720 u110 110),(R Z4146 u56 56),(R Z720 u110 110),(R Z720 u110 110)⟩,Z1545,(R u63 Z2398 63),Z3706⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3898,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z938 u23 23),Z1880,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u65 Z441 65),Z3976,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u95 Z1169 95),Z2056,Z3194⟩,⟨⟨(R Z615 u108 108),Z4059,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u32 Z1400 32),Z2236,Z3524⟩,⟨Z751,(R u32 (R Z1628 u31 31) 32),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3756⟩⟩,⟨⟨⟨Z302,Z3918,Z302,Z302⟩,(R u18 Z985 18),(R u34 Z1911 34),Z2800⟩,⟨⟨(R Z509 u66 66),Z3999,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1235,Z2091,(R u63 Z3267 63)⟩,⟨⟨Z637,Z4109,Z637,Z637⟩,Z1447,Z2320,Z3595⟩,⟨Z786,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R u82 Z2587 82) 98),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3841,(R u1 Z103 1),(R u1 Z103 1)⟩,Z818,Z1792,(R Z2673 u56 56)⟩,⟨⟨Z347,Z3941,Z347,Z347⟩,Z1065,Z1985,Z2965⟩,⟨⟨Z542,(R Z4025 u23 23),Z542,Z542⟩,(R u18 Z1303 18),Z2171,Z3385⟩,⟨⟨Z668,Z4132,Z668,Z668⟩,Z1510,Z2345,Z3661⟩⟩,⟨⟨⟨Z187,Z3875,Z187,Z187⟩,(R u82 Z902 82),(R Z1850 u108 108),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z403,Z3961,Z403,Z403⟩,(R u82 Z1107 82),Z2041,(R Z3092 u59 59)⟩,⟨⟨Z565,Z4044,Z565,Z565⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2220 u108 108) u123 123),Z3465⟩,⟨⟨Z724,Z4152,Z724,Z724⟩,(R Z1549 u96 96),Z2435,Z3722⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3902,(R u65 Z237 65),(R u65 Z237 65)⟩,Z962,Z1887,Z2763⟩,⟨⟨(R u65 Z449 65),(R Z3981 u23 23),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1199 32),Z2060,(R Z3199 u61 61)⟩,⟨⟨Z619,Z4064,Z619,Z619⟩,(R u32 Z1407 32),Z2242,Z3560⟩,⟨(R u95 Z764 95),(R u34 (R u1 Z1663 1) 34),(R u57 Z2499 57),Z3762⟩⟩,⟨⟨⟨Z309,(R Z3922 u23 23),Z309,Z309⟩,(R u82 Z999 82),(R u98 Z1932 98),Z2897⟩,⟨⟨Z515,Z4005,Z515,Z515⟩,(R u57 Z1245 57),(R (R Z2111 u97 97) u121 121),(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z643,Z4114,Z643,Z643⟩,(R Z1468 u31 31),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3614⟩,⟨Z790,Z1754,(R (R Z2615 u55 55) u59 59),Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R u65 Z25 65),(R u65 Z25 65)⟩,Z795,Z1768,Z2630⟩,⟨⟨Z330,Z3929,Z330,Z330⟩,(R u82 Z1010 82),(R Z1955 u110 110),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z522,(R Z4010 u56 56),Z522,Z522⟩,Z1256,(R u34 Z2119 34),Z3323⟩,⟨⟨Z651,Z4119,Z651,Z651⟩,(R u95 Z1476 95),Z2332,Z3619⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 (R u1 Z833 1) 18),(R u34 Z1800 34),Z2682⟩,⟨⟨Z378,Z3949,Z378,Z378⟩,Z1076,(R (R Z2009 u111 111) u119 119),Z2991⟩,⟨⟨Z547,(R (R Z4030 u23 23) u56 56),Z547,Z547⟩,(R u82 Z1328 82),Z2183,Z3427⟩,⟨⟨Z695,(R Z4137 u56 56),Z695,Z695⟩,(R u32 Z1516 32),Z2355,Z3686⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3883,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z910 82),Z1866,Z2736⟩,⟨⟨(R u1 Z417 1),Z3969,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1120 82),Z2046,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z593,Z4051,Z593,Z593⟩,Z1375,Z2227,Z3493⟩,⟨⟨Z735,(R Z4158 u56 56),Z735,Z735⟩,(R u127 (R u95 Z1597 95) 127),Z2456,Z3735⟩⟩,⟨⟨⟨Z275,Z3910,Z275,Z275⟩,Z969,(R Z1899 u97 97),Z2783⟩,⟨⟨Z486,Z3986,Z486,Z486⟩,Z1215,(R u57 Z2070 57),(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨⟨Z626,Z4101,Z626,Z626⟩,Z1428,Z2283,Z3578⟩,⟨Z779,(R u34 Z1720 34),(R u34 (R u18 Z2551 18) 34),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,Z805,Z1778,(R Z2643 u119 119)⟩,⟨⟨Z335,Z3933,Z335,Z335⟩,Z1032,Z1965,(R u57 Z2921 57)⟩,⟨⟨Z529,Z4016,Z529,Z529⟩,(R Z1286 u121 121),(R u34 Z2132 34),Z3331⟩,⟨⟨Z657,Z4124,Z657,Z657⟩,Z1500,Z2337,Z3635⟩⟩,⟨⟨⟨Z139,Z3861,Z139,Z139⟩,(R u82 (R u65 Z859 65) 82),(R u34 Z1811 34),Z2693⟩,⟨⟨Z385,Z3953,Z385,Z385⟩,(R u18 Z1083 18),Z2016,Z3010⟩,⟨⟨Z556,Z4036,Z556,Z556⟩,(R u82 Z1334 82),(R Z2193 u59 59),Z3446⟩,⟨⟨Z709,Z4143,Z709,Z709⟩,Z1534,(R u63 Z2392 63),Z3697⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3895,(R u1 Z213 1),(R u1 Z213 1)⟩,Z917,Z1874,(R Z2749 u119 119)⟩,⟨⟨(R u1 Z424 1),Z3973,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1158,Z2053,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z612,Z4056,Z612,Z612⟩,Z1394,Z2231,Z3505⟩,⟨⟨(R Z748 u31 31),(R Z4164 u56 56),(R Z748 u31 31),(R Z748 u31 31)⟩,(R u32 Z1617 32),(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3742⟩⟩,⟨⟨⟨Z293,(R Z3914 u56 56),Z293,Z293⟩,(R u18 Z974 18),Z1905,Z2794⟩,⟨⟨Z498,Z3996,Z498,Z498⟩,(R Z1229 u96 96),(R u57 Z2080 57),(R u63 Z3235 63)⟩,⟨⟨Z632,Z4106,Z632,Z632⟩,Z1440,(R Z2299 u61 61),Z3591⟩,⟨(R u32 Z783 32),(R u98 Z1737 98),(R u98 (R u82 Z2577 82) 98),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3837,(R u1 Z100 1),(R u1 Z100 1)⟩,Z812,Z1789,Z2655⟩,⟨⟨Z344,Z3938,Z344,Z344⟩,Z1053,(R Z1982 u55 55),(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨Z534,(R Z4022 u23 23),Z534,Z534⟩,(R u18 Z1297 18),(R u98 Z2163 98),Z3339⟩,⟨⟨Z664,Z4128,Z664,Z664⟩,(R u32 Z1504 32),Z2342,Z3642⟩⟩,⟨⟨⟨Z184,Z3868,Z184,Z184⟩,(R u18 Z890 18),(R u98 Z1837 98),Z2700⟩,⟨⟨Z399,(R Z3957 u56 56),Z399,Z399⟩,(R u18 Z1094 18),(R Z2034 u56 56),Z3071⟩,⟨⟨Z561,Z4041,Z561,Z561⟩,Z1344,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3462⟩,⟨⟨(R Z721 u110 110),Z4149,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1546,(R u63 Z2399 63),Z3716⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3899,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z940 u23 23),Z1881,Z2753⟩,⟨⟨(R u65 Z443 65),(R Z3977 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1178 u119 119),Z2057,Z3195⟩,⟨⟨(R Z616 u108 108),Z4060,(R Z616 u108 108),(R Z616 u108 108)⟩,(R u32 Z1401 32),Z2239,Z3546⟩,⟨(R u95 Z753 95),(R u32 (R Z1629 u31 31) 32),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3758⟩⟩,⟨⟨⟨Z304,Z3919,Z304,Z304⟩,(R u18 Z986 18),(R u34 Z1916 34),Z2802⟩,⟨⟨(R Z510 u66 66),Z4000,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1236,Z2094,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z638,(R Z4110 u56 56),Z638,Z638⟩,Z1452,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3596⟩,⟨(R u32 Z787 32),Z1746,Z2594,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3842,(R u1 Z104 1),(R u1 Z104 1)⟩,Z821,(R Z1794 u97 97),Z2678⟩,⟨⟨Z348,Z3942,Z348,Z348⟩,Z1069,Z1988,(R u57 Z2966 57)⟩,⟨⟨Z543,(R Z4026 u23 23),Z543,Z543⟩,(R u18 Z1308 18),Z2172,Z3395⟩,⟨⟨Z670,Z4133,Z670,Z670⟩,(R u32 Z1512 32),Z2348,Z3665⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3879,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z903 82),Z1852,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z404,Z3962,Z404,Z404⟩,(R u82 Z1109 82),Z2042,(R Z3093 u59 59)⟩,⟨⟨Z574,Z4045,Z574,Z574⟩,(R (R Z1366 u31 31) u59 59),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3467⟩,⟨⟨Z725,Z4153,Z725,Z725⟩,(R Z1550 u96 96),Z2446,Z3724⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3906,(R u65 Z238 65),(R u65 Z238 65)⟩,Z963,Z1892,(R Z2776 u56 56)⟩,⟨⟨(R u65 Z450 65),(R Z3982 u23 23),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1205 u23 23) u56 56),Z2063,(R Z3200 u61 61)⟩,⟨⟨Z620,Z4081,Z620,Z620⟩,(R u32 Z1412 32),Z2243,Z3561⟩,⟨(R u95 Z767 95),(R u34 (R u1 Z1666 1) 34),Z2511,Z3763⟩⟩,⟨⟨⟨Z315,Z3923,Z315,Z315⟩,(R u82 Z1000 82),(R u98 Z1937 98),Z2898⟩,⟨⟨Z517,Z4006,Z517,Z517⟩,Z1247,(R (R Z2114 u97 97) u121 121),Z3317⟩,⟨⟨Z645,Z4115,Z645,Z645⟩,(R (R Z1469 u31 31) u61 61),(R (R Z2327 u110 110) u125 125),Z3615⟩,⟨(R u32 Z791 32),Z1763,(R (R Z2616 u55 55) u59 59),Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z796 32),Z1769,Z2636⟩,⟨⟨Z331,Z3930,Z331,Z331⟩,(R u82 Z1011 82),Z1958,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z524,Z4013,Z524,Z524⟩,Z1267,(R u34 Z2122 34),Z3325⟩,⟨⟨Z652,(R Z4120 u56 56),Z652,Z652⟩,Z1481,Z2333,Z3620⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3858,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 (R u1 Z836 1) 18),(R u34 Z1801 34),Z2690⟩,⟨⟨Z379,Z3950,Z379,Z379⟩,(R u18 Z1077 18),(R (R Z2010 u111 111) u119 119),Z3003⟩,⟨⟨Z548,(R Z4032 u23 23),Z548,Z548⟩,(R u82 Z1329 82),Z2185,Z3432⟩,⟨⟨Z700,Z4139,Z700,Z700⟩,Z1525,(R u63 Z2385 63),Z3688⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3884,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z912 82),Z1867,Z2745⟩,⟨⟨(R u1 Z420 1),Z3970,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1126,Z2047,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z594,Z4053,Z594,Z594⟩,(R u95 Z1378 95),Z2228,Z3495⟩,⟨⟨Z737,Z4160,Z737,Z737⟩,(R u127 (R u95 Z1598 95) 127),Z2458,Z3737⟩⟩,⟨⟨⟨Z281,Z3911,Z281,Z281⟩,Z970,(R Z1900 u97 97),Z2787⟩,⟨⟨Z489,Z3993,Z489,Z489⟩,Z1218,(R u57 Z2074 57),(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨⟨Z628,Z4103,Z628,Z628⟩,Z1429,Z2285,Z3579⟩,⟨(R u32 Z780 32),(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2557 18) 34),Z3774⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3830,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z807,Z1779,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z336,Z3934,Z336,Z336⟩,Z1043,Z1971,(R u57 Z2922 57)⟩,⟨⟨Z530,(R Z4017 u23 23),Z530,Z530⟩,Z1288,(R u34 Z2134 34),Z3333⟩,⟨⟨Z659,Z4125,Z659,Z659⟩,(R u32 Z1501 32),Z2338,Z3637⟩⟩,⟨⟨⟨Z159,Z3863,Z159,Z159⟩,(R u82 (R u65 Z862 65) 82),(R u34 Z1813 34),Z2696⟩,⟨⟨Z386,Z3954,Z386,Z386⟩,(R u18 Z1087 18),Z2020,(R Z3013 u121 121)⟩,⟨⟨Z557,Z4038,Z557,Z557⟩,Z1337,(R Z2195 u59 59),Z3447⟩,⟨⟨Z718,Z4144,Z718,Z718⟩,Z1535,(R u63 Z2394 63),Z3703⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3896,(R u65 Z221 65),(R u65 Z221 65)⟩,Z926,Z1875,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u1 Z426 1),Z3974,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u95 Z1160 95),Z2054,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R Z613 u108 108),Z4057,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u32 Z1395 32),Z2233,Z3517⟩,⟨⟨(R Z749 u31 31),Z4167,(R Z749 u31 31),(R Z749 u31 31)⟩,(R u32 Z1618 32),(R (R (R Z2483 u108 108) u110 110) u111 111),Z3745⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3916,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z981 18),(R u34 Z1906 34),Z2795⟩,⟨⟨Z501,Z3997,Z501,Z501⟩,(R Z1230 u96 96),(R u57 Z2083 57),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z633,Z4107,Z633,Z633⟩,(R Z1441 u96 96),(R Z2300 u61 61),Z3593⟩,⟨Z784,(R u98 Z1739 98),(R u98 (R u82 Z2583 82) 98),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3839,(R u1 Z101 1),(R u1 Z101 1)⟩,Z814,Z1790,Z2656⟩,⟨⟨Z345,Z3939,Z345,Z345⟩,Z1057,(R Z1983 u55 55),(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨Z536,(R Z4023 u23 23),Z536,Z536⟩,(R u18 Z1299 18),(R (R Z2166 u108 108) u110 110),Z3341⟩,⟨⟨Z665,(R Z4129 u56 56),Z665,Z665⟩,Z1506,Z2343,Z3644⟩⟩,⟨⟨⟨Z185,Z3873,Z185,Z185⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1838 98),Z2706⟩,⟨⟨Z400,Z3959,Z400,Z400⟩,(R u18 Z1095 18),Z2039,Z3085⟩,⟨⟨Z563,Z4042,Z563,Z563⟩,(R Z1362 u31 31),(R (R Z2218 u108 108) u111 111),Z3463⟩,⟨⟨(R Z722 u110 110),Z4150,(R Z722 u110 110),(R Z722 u110 110)⟩,(R Z1547 u96 96),(R u63 Z2401 63),Z3718⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3900 u23 23),(R u65 Z232 65),(R u65 Z232 65)⟩,Z950,Z1882,Z2761⟩,⟨⟨(R u65 Z446 65),Z3979,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1182,Z2058,Z3196⟩,⟨⟨(R Z617 u108 108),(R Z4061 u56 56),(R Z617 u108 108),(R Z617 u108 108)⟩,Z1404,Z2240,Z3553⟩,⟨(R u95 Z756 95),(R u32 (R Z1630 u31 31) 32),(R (R (R Z2487 u108 108) u110 110) u128 128),Z3759⟩⟩,⟨⟨⟨Z305,Z3920,Z305,Z305⟩,(R u82 Z997 82),(R u34 Z1917 34),Z2804⟩,⟨⟨Z512,Z4002,Z512,Z512⟩,(R u57 Z1239 57),Z2097,(R u63 Z3270 63)⟩,⟨⟨Z639,Z4112,Z639,Z639⟩,Z1453,(R (R Z2324 u110 110) u111 111),Z3602⟩,⟨Z788,Z1751,Z2597,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3847,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z824 u96 96),(R Z1795 u97 97),Z2679⟩,⟨⟨Z353,(R Z3943 u23 23),Z353,Z353⟩,Z1070,Z1997,(R u57 Z2968 57)⟩,⟨⟨Z544,(R Z4027 u23 23),Z544,Z544⟩,(R u82 Z1316 82),Z2174,Z3417⟩,⟨⟨Z671,Z4134,Z671,Z671⟩,(R u32 Z1513 32),Z2349,Z3682⟩⟩,⟨⟨⟨Z194,Z3880,Z194,Z194⟩,(R u82 Z906 82),Z1854,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z405,(R Z3963 u23 23),Z405,Z405⟩,(R u82 Z1113 82),Z2043,(R Z3094 u59 59)⟩,⟨⟨Z581,(R Z4046 u56 56),Z581,Z581⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2222 u111 111) u123 123),Z3488⟩,⟨⟨Z726,(R Z4154 u56 56),Z726,Z726⟩,(R u127 (R u95 Z1592 95) 127),Z2448,Z3725⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3907,(R u65 Z239 65),(R u65 Z239 65)⟩,Z964,Z1893,(R Z2779 u56 56)⟩,⟨⟨(R u65 Z452 65),Z3983,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1211,Z2064,(R Z3201 u61 61)⟩,⟨⟨Z621,Z4083,Z621,Z621⟩,(R u32 Z1413 32),Z2247,Z3572⟩,⟨(R Z772 u111 111),(R u34 (R u1 Z1668 1) 34),(R (R Z2538 u97 97) u121 121),Z3764⟩⟩,⟨⟨⟨Z318,Z3924,Z318,Z318⟩,(R u82 Z1007 82),(R u98 Z1938 98),Z2901⟩,⟨⟨Z518,Z4007,Z518,Z518⟩,(R u57 Z1248 57),(R (R Z2115 u97 97) u121 121),Z3318⟩,⟨⟨Z646,Z4116,Z646,Z646⟩,(R (R Z1470 u31 31) u61 61),(R (R Z2328 u111 111) u125 125),Z3616⟩,⟨Z792,Z1764,(R (R Z2620 u55 55) u59 59),Z3805⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
