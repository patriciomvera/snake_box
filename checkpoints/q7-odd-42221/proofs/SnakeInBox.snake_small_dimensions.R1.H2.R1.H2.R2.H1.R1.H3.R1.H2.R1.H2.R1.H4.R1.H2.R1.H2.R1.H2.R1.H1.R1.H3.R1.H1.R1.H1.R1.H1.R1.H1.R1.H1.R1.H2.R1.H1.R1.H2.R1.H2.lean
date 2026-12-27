import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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
private def s2481618 : Store4 := (node (node (node (node (node (lf 57349) (lf 1387141674136125476) (lf 6913040483) (lf 3490135)) (node (lf 5436219409) (lf 55531042021381) (lf 16980484301) (lf 704519)) (node (lf 4228128799) (lf 663631) (lf 140754468700348) (lf 116561118134336)) (node (lf 55528894275589) (lf 68725987057749) (lf 3522845) (lf 55528894275589))) (node (node (lf 11074084997) (lf 4362575925) (lf 1062977070777794724) (lf 3539297)) (node (lf 29139004497941) (lf 56630687899719) (lf 140203773452463) (lf 123155503644696)) (node (lf 35736342732825) (lf 15101206729) (lf 17249067261) (lf 13422420040)) (node (lf 1333122667527872520) (lf 121510733455517) (lf 3457325) (lf 1333122667527872520))) (node (node (lf 79791760533807327459983364) (lf 106115557138589) (lf 57731139051561) (lf 3482023)) (node (lf 99516339626117) (lf 8560262142083443769540) (lf 1007735) (lf 126454307012636)) (node (lf 123708011454623) (lf 14832803989) (lf 3285391) (lf 15302516836)) (node (lf 11068316686594471133196) (lf 1826911) (lf 3522881) (lf 11068316686594471133196))) (node (node (lf 253959) (lf 141300197728433) (lf 16040943787) (lf 3473789)) (node (lf 972865490711117960) (lf 6241787981) (lf 25233899624) (lf 105565196386356)) (node (lf 1400995) (lf 6376104027) (lf 3162383) (lf 16912449622)) (node (lf 1450033) (lf 53332690051105) (lf 3293515) (lf 1450033)))) (node (node (node (lf 1335429) (lf 1387141674136010772) (lf 1876069) (lf 3195229)) (node (lf 11879587985) (lf 117111747322053) (lf 69826438324327) (lf 16912449543)) (node (lf 6375858207) (lf 1712335) (lf 69827243663455) (lf 126456722931776)) (node (lf 125355399856260) (lf 68725987057693) (lf 3359011) (lf 125355399856260))) (node (node (lf 11074183301) (lf 8389140541) (lf 13208400238713586335814) (lf 3506533)) (node (lf 46732801155093) (lf 15436726471) (lf 16040730801) (lf 139648178307096)) (node (lf 35736342700049) (lf 8265082710607389065360) (lf 17249067201) (lf 123158724870216)) (node (lf 1342130966160039970) (lf 123709890928797) (lf 3424565) (lf 1342130966160039970))) (node (node (lf 110511187435657) (lf 1135012671898681500) (lf 128108608659657) (lf 3408249)) (node (lf 954848893111279748) (lf 8560262142083443753096) (lf 1007667) (lf 12885426216)) (node (lf 106113677893777) (lf 188024407965783) (lf 3449251) (lf 16913129596)) (node (lf 11068532865973654683660) (lf 53332690001951) (lf 3227973) (lf 11068532865973654683660))) (node (node (lf 1433745) (lf 140750441906336) (lf 7315742821) (lf 3383707)) (node (lf 119857371906203) (lf 5167947789) (lf 8389615707) (lf 13893009460)) (node (lf 55528088969251) (lf 14832853147) (lf 3293455) (lf 138553498501216)) (node (lf 4362477609) (lf 1585320401457250336) (lf 3211601) (lf 4362477609)))) (node (node (node (lf 1409359877) (lf 12148048020) (lf 13134550210374361710628) (lf 3211615)) (node (lf 1220629) (lf 117111478853765) (lf 13503584176538181550126) (lf 98966247473176)) (node (lf 14966579355) (lf 1712209) (lf 14093884496544902398014) (lf 1695811)) (node (lf 1892527) (lf 68725718491165) (lf 3457321) (lf 1892527))) (node (node (lf 1122313) (lf 68723570810909) (lf 1908841) (lf 3309929)) (node (lf 46732801122309) (lf 44535120437257) (lf 17248886961) (lf 10469531676)) (node (lf 87045020344130017658339344) (lf 51132995510293) (lf 141304224555201) (lf 139651399532616)) (node (lf 128654538793122) (lf 139103053717709) (lf 3211583) (lf 128654538793122))) (node (node (lf 9887797112474236461060) (lf 1581121) (lf 1925227) (lf 3506553)) (node (lf 1253401) (lf 1695949) (lf 974951) (lf 1695784)) (node (lf 123705863905425) (lf 123709622493337) (lf 3383707) (lf 123159530176596)) (node (lf 4228243499) (lf 105784551419033653416149022) (lf 3342663) (lf 4228243499))) (node (node (lf 1187857) (lf 581699) (lf 7315693645) (lf 10469212167)) (node (lf 85837127663781805736230924) (lf 14027432133) (lf 1711436586065690716) (lf 125356405981236)) (node (lf 2751766533) (lf 1810525) (lf 3227925) (lf 139653278580836)) (node (lf 12953460911) (lf 123710025212065) (lf 3391829) (lf 12953460911)))) (node (node (node (lf 4630618117) (lf 12617859226) (lf 129757943210180) (lf 3408225)) (node (lf 29139004465171) (lf 954875284611965060) (lf 16040911023) (lf 10201194520)) (node (lf 35736342749213) (lf 12396644407632502292496) (lf 17181958382) (lf 15301640259)) (node (lf 57727649128457) (lf 123709890978005) (lf 3309867) (lf 57727649128457))) (node (node (lf 40133852274697) (lf 16980123837) (lf 7047274569) (lf 3244399)) (node (lf 117108525703317) (lf 12101532526851584983048) (lf 1071986469257216176) (lf 116558702215196)) (node (lf 106113677910173) (lf 186922681532436) (lf 3187075) (lf 1695830)) (node (lf 7315267621) (lf 9298167940976811344028) (lf 3350935) (lf 7315267621))) (node (node (lf 112159850864772) (lf 1441187619047702560) (lf 7449960491) (lf 3375485)) (node (lf 153933775577096) (lf 1925327) (lf 7986798679) (lf 15301640232)) (node (lf 1335331) (lf 123159866671256) (lf 3178765) (lf 139652204838996)) (node (lf 16040468655) (lf 140202833862815) (lf 3162443) (lf 16040468655))) (node (node (lf 3288473609) (lf 55531042054213) (lf 16980484331) (lf 548871)) (node (lf 8117414157133615939732) (lf 13758931085) (lf 1711436585126035516) (lf 12885450816)) (node (lf 55528088969221) (lf 68725718605909) (lf 3490073) (lf 55528088969221)) (node (lf 3557187603) (lf 9445746397716005191840) (lf 3539285) (lf 3557187603))))) (node (node (node (node (lf 286725) (lf 1387141674136125460) (lf 7181475939) (lf 3539287)) (node (lf 10805715085) (lf 97926090784102505085681668) (lf 139104127590605) (lf 15033171975)) (node (lf 6375612447) (lf 647239) (lf 1153060608667254972) (lf 12885606464)) (node (lf 125906229436579) (lf 53332555767837) (lf 3178785) (lf 125906229436579))) (node (node (lf 13221568645) (lf 35738221977629) (lf 1892455) (lf 3391845)) (node (lf 46731190542357) (lf 98531217785703672605851654) (lf 9372022478413690945710) (lf 125354526933016)) (node (lf 53328528777241) (lf 123709085524113) (lf 141304359002337) (lf 13893173320)) (node (lf 10920940892388331913224) (lf 139103053766813) (lf 3522861) (lf 10920940892388331913224))) (node (node (lf 79791760605864921497911300) (lf 139101174472885) (lf 7047028777) (lf 3359091)) (node (lf 117108525670533) (lf 7969930299079227113608) (lf 974947) (lf 138548935098396)) (node (lf 88521223381137) (lf 14295802005) (lf 3326211) (lf 15435874383)) (node (lf 11068532865974057386020) (lf 53332690034775) (lf 3547567) (lf 11068532865974057386020))) (node (node (lf 385031) (lf 141300197630113) (lf 130857723322538) (lf 3506557)) (node (lf 1270064574955216914) (lf 7315529805) (lf 3080296) (lf 12080144436)) (node (lf 1351717) (lf 12765696389844770185242) (lf 3211535) (lf 17046683734)) (node (lf 3288719401) (lf 1585320401457348688) (lf 3342667) (lf 3288719401)))) (node (node (node (lf 1327236) (lf 103366241058964) (lf 59930162274341) (lf 3244381)) (node (lf 14027202705) (lf 125907840344261) (lf 69826438291503) (lf 17046683655)) (node (lf 1319071) (lf 1695943) (lf 69826438225983) (lf 138551351017536)) (node (lf 1433763) (lf 68725718556749) (lf 3424547) (lf 1433763))) (node (node (lf 13221798021) (lf 68723839311901) (lf 13208400242012188368966) (lf 3539301)) (node (lf 29139004465157) (lf 1646665) (lf 17248919785) (lf 10469310492)) (node (lf 53328528744465) (lf 1794261) (lf 141304358772929) (lf 125357748158536)) (node (lf 11745452195) (lf 139103322218701) (lf 3473717) (lf 11745452195))) (node (node (lf 83572548509828) (lf 69823350956079) (lf 15638257865) (lf 3424633)) (node (lf 954862087519248516) (lf 630851) (lf 811059) (lf 548904)) (node (lf 123705863938193) (lf 188024407908422) (lf 3482023) (lf 17046683727)) (node (lf 11068532865974057336844) (lf 69825498701855) (lf 3342661) (lf 11068532865974057336844))) (node (node (lf 1695889) (lf 1153027620096835744) (lf 8389501035) (lf 3441023)) (node (lf 1286173) (lf 7315628109) (lf 8523833451) (lf 116560312827956)) (node (lf 3557072931) (lf 1827035) (lf 3326223) (lf 139653010145376)) (node (lf 3288670225) (lf 1585320401323032608) (lf 3244369) (lf 3288670225)))) (node (node (node (lf 2483101701) (lf 103366241058964) (lf 13134568224772871192612) (lf 3318163)) (node (lf 15944596496403) (lf 125907571875973) (lf 16040943847) (lf 105563317338136)) (node (lf 1826975) (lf 53331750395977) (lf 14093884496544365527102) (lf 14227767363)) (node (lf 15436464290) (lf 105180088500219139439820828) (lf 3522857) (lf 15436464290))) (node (node (lf 22541666164741) (lf 8389107741) (lf 7047274597) (lf 3359083)) (node (lf 83418980732527781374738436) (lf 57729259970569) (lf 15638077617) (lf 109961632350236)) (node (lf 87046200935750735069642768) (lf 186923151433796) (lf 17248821441) (lf 14227767375)) (node (lf 7315267627) (lf 121510330736797) (lf 3244351) (lf 7315267627))) (node (node (lf 86321394720901) (lf 35738356260897) (lf 7449976939) (lf 3539321)) (node (lf 18143619751945) (lf 1794253) (lf 974935) (lf 14227767336)) (node (lf 123708011454617) (lf 119311307448473) (lf 3178761) (lf 125358553464916)) (node (lf 7449600047) (lf 105785658228184424664121374) (lf 3408201) (lf 7449600047))) (node (node (lf 1140957193) (lf 811075) (lf 8389501005) (lf 327687)) (node (lf 121508719730837) (lf 14832771277) (lf 1711436586065690684) (lf 126455917625396)) (node (lf 6778331173) (lf 53332555817045) (lf 3375385) (lf 138553901154406)) (node (lf 12953460881) (lf 123709622460577) (lf 3424597) (lf 12953460881)))) (node (node (node (lf 2483200005) (lf 12617859226) (lf 129757943210148) (lf 3440993)) (node (lf 46731190509587) (lf 1026932878649892996) (lf 17114718383) (lf 13892780056)) (node (lf 35736342749209) (lf 123709085556937) (lf 17181958366) (lf 15435874371)) (node (lf 1333091880732491784) (lf 139103322218715) (lf 3326251) (lf 1333091880732491784))) (node (node (lf 40134926016521) (lf 12685058205) (lf 7047274537) (lf 3285391)) (node (lf 99516071190661) (lf 12101532530700077023240) (lf 1153052362329948336) (lf 10469687324)) (node (lf 123705863954589) (lf 1531274456545656852) (lf 3195139) (lf 15033172047)) (node (lf 7315365937) (lf 9298167940976811278492) (lf 3408193) (lf 7315365937))) (node (node (lf 139271) (lf 1441187619047604256) (lf 109412288176133265261609002) (lf 3391869)) (node (lf 1261025489527668744) (lf 1925339) (lf 25233899624) (lf 15435874344)) (node (lf 10699552943005631807523) (lf 119311240331416) (lf 3195149) (lf 15033172054)) (node (lf 1433771) (lf 1008928926708908190) (lf 3195211) (lf 1433771))) (node (node (lf 5435957257) (lf 46734143692805) (lf 139104127639781) (lf 13422362631)) (node (lf 8117414157133615939724) (lf 15906611405) (lf 141304224522429) (lf 109964048269376)) (node (lf 3557072901) (lf 51133398294557) (lf 3522841) (lf 3557072901)) (node (lf 1482805) (lf 9445746397716005126304) (lf 3359063) (lf 1482805))))) (node (node (node (node (lf 548899) (lf 1387137825643986964) (lf 6778806307) (lf 3490139)) (node (lf 11879456909) (lf 97926681079912863791333380) (lf 1135037413930598604) (lf 15301640199)) (node (lf 4228112411) (lf 778319) (lf 139104060407996) (lf 123158187999296)) (node (lf 125906229436549) (lf 68725987057741) (lf 3211553) (lf 125906229436549))) (node (node (lf 11074117765) (lf 68723839311925) (lf 108203214782563847118798918) (lf 3424613)) (node (lf 29138736029701) (lf 98531217821735768159698950) (lf 17248936173) (lf 126454038577176)) (node (lf 35736342732817) (lf 14027399313) (lf 141304359002305) (lf 116561655005256)) (node (lf 1400875) (lf 123709890928845) (lf 3375413) (lf 1400875))) (node (node (lf 84122371432581) (lf 139101174472861) (lf 13282128667113555558440) (lf 3252619)) (node (lf 117110136348821) (lf 8560226109437932765320) (lf 974899) (lf 139648446742556)) (node (lf 106113677893785) (lf 990910679573102740) (lf 3350935) (lf 15436734566)) (node (lf 11068532859376584917004) (lf 69825498701915) (lf 3178821) (lf 11068532859376584917004))) (node (node (lf 9961593105864873607174) (lf 106115489988768) (lf 1941613) (lf 3539325)) (node (lf 10671595675) (lf 6241755205) (lf 8523849851) (lf 109963242962996)) (node (lf 2751766563) (lf 14967087323) (lf 3244303) (lf 125359358771296)) (node (lf 4362477615) (lf 12986944728738600452128) (lf 3457357) (lf 4362477615)))) (node (node (node (lf 1089541) (lf 12617949348) (lf 13134568226422340206660) (lf 3277149)) (node (lf 7674638256168252833928) (lf 112713432342661) (lf 13503516619794991923246) (lf 85772107743256)) (node (lf 14966595743) (lf 1827023) (lf 14093884496544902529118) (lf 139650862661696)) (node (lf 15503581347) (lf 51132995575837) (lf 3408169) (lf 15503581347))) (node (node (lf 73735) (lf 4094074909) (lf 16040911047) (lf 3359079)) (node (lf 46731190509573) (lf 44535120453701) (lf 17248919761) (lf 98966515908636)) (node (lf 53330676293657) (lf 1786068) (lf 17249050849) (lf 126457259802696)) (node (lf 15772016811) (lf 123709890863261) (lf 3506485) (lf 15772016811))) (node (node (lf 1155085) (lf 69823350956063) (lf 15638241481) (lf 3449251)) (node (lf 1302681) (lf 876635) (lf 1666398940256026674) (lf 13422362664)) (node (lf 123708011454621) (lf 1540295950055694406) (lf 3514795) (lf 17047347326)) (node (lf 4228259887) (lf 69825364451415) (lf 3211591) (lf 4228259887))) (node (node (lf 1695919) (lf 140750441808032) (lf 68726792429645) (lf 3539327)) (node (lf 51129505521685) (lf 7315496973) (lf 8523833435) (lf 12080300084)) (node (lf 55528894275619) (lf 14967070875) (lf 3391763) (lf 126459138850916)) (node (lf 4362477585) (lf 123710025212121) (lf 3342673) (lf 4362477585)))) (node (node (node (lf 4630585349) (lf 1540266) (lf 13134568226422339960868) (lf 3342687)) (node (lf 29138736029715) (lf 125908377247941) (lf 17114718443) (lf 10201096216)) (node (lf 1318945) (lf 53331750363153) (lf 14093884494345342271550) (lf 704579)) (node (lf 26940786647049) (lf 105181121531399715726917660) (lf 3195179) (lf 26940786647049))) (node (node (lf 40134925950981) (lf 12953559221) (lf 57731273498697) (lf 3195245)) (node (lf 86321931657349) (lf 12101532530700077023300) (lf 1153052362330144976) (lf 10469629980)) (node (lf 87046201075363972919820304) (lf 1531274456545656852) (lf 1157564759124213952) (lf 14228774996)) (node (lf 4094042149) (lf 139103053717661) (lf 3277119) (lf 4094042149))) (node (node (lf 112710479126669) (lf 35738356162593) (lf 7315742819) (lf 3187075)) (node (lf 153933775577108) (lf 1925325) (lf 8523800679) (lf 704552)) (node (lf 123708011454609) (lf 123709622395033) (lf 3211529) (lf 126458065109076)) (node (lf 11879702699) (lf 140202833862875) (lf 3457353) (lf 11879702699))) (node (node (lf 2214731789) (lf 1613893) (lf 13429788191944845590604) (lf 12080021511)) (node (lf 6936696433977169445004) (lf 14832738501) (lf 1711436586065559612) (lf 138550545711156)) (node (lf 29139809902597) (lf 68725987057755) (lf 3408153) (lf 139653412798566)) (node (lf 105564995960976) (lf 9445746397716005191888) (lf 3473749) (lf 105564995960976)))) (node (node (node (lf 4630683653) (lf 1392794) (lf 127558718357668) (lf 3490145)) (node (lf 46732801122323) (lf 1026937276964839556) (lf 140203773485287) (lf 116558433779736)) (node (lf 53330676293663) (lf 14027432137) (lf 140754603065566) (lf 16912449603)) (node (lf 1333122667527872548) (lf 123709890977949) (lf 3391789) (lf 1333122667527872548))) (node (node (lf 40134926082057) (lf 16980091061) (lf 7047258185) (lf 3309935)) (node (lf 117108257235077) (lf 12101532530700077006856) (lf 1153052362061512880) (lf 123155772080156)) (node (lf 106113677910169) (lf 14832836821) (lf 3227907) (lf 15034081376)) (node (lf 7315267597) (lf 9298154428528259072156) (lf 3440961) (lf 7315267597))) (node (node (lf 253969) (lf 1441187618913386528) (lf 16040960235) (lf 3416479)) (node (lf 10805780629) (lf 128657491869900) (lf 25233899624) (lf 16912449576)) (node (lf 1351843) (lf 123159866572952) (lf 3244301) (lf 15301640278)) (node (lf 16040452267) (lf 1144036915530023070) (lf 3244363) (lf 16040452267))) (node (node (lf 3288604689) (lf 55530236715013) (lf 16980484325) (lf 1695751)) (node (lf 8117414155484147122316) (lf 8707854109071898083468) (lf 140754468831452) (lf 12885549120)) (node (lf 6778429477) (lf 68725718605853) (lf 3277083) (lf 6778429477)) (node (lf 33538661834773) (lf 9445746397715736690848) (lf 3408215) (lf 33538661834773))))) (node (node (node (node (lf 9518817198302440767492) (lf 11363464594523139899412) (lf 7181492323) (lf 3178845)) (node (lf 11879456905) (lf 97926681115943859833552900) (lf 1957999) (lf 15435874311)) (node (lf 6375596059) (lf 909391) (lf 2089087) (lf 125357211287616)) (node (lf 98967120789636) (lf 53332555702301) (lf 3326241) (lf 98967120789636))) (node (node (lf 13221601413) (lf 4362575901) (lf 13208400242012188368994) (lf 3457381)) (node (lf 46730922074117) (lf 13826064583) (lf 17248936169) (lf 138548666662936)) (node (lf 53330676293661) (lf 15101206673) (lf 17249067233) (lf 13422477384)) (node (lf 7181000739) (lf 139103322218709) (lf 3391797) (lf 7181000739))) (node (node (lf 110511187370117) (lf 139100905971869) (lf 15638257893) (lf 3375481)) (node (lf 117110136283269) (lf 8560262142083443769480) (lf 1007715) (lf 12080021544)) (node (lf 123705863938201) (lf 1540295950055694406) (lf 3416479) (lf 16912449615)) (node (lf 11068532865974057385996) (lf 69825498701911) (lf 3195205) (lf 11068532865974057385996))) (node (node (lf 1302673) (lf 140750441906352) (lf 68726792478821) (lf 3359103)) (node (lf 14698127515) (lf 7315497029) (lf 8389615723) (lf 12080242740)) (node (lf 29139809902627) (lf 1810651) (lf 3260687) (lf 126458870415456)) (node (lf 35737416622121) (lf 1585320401457348640) (lf 3178833) (lf 35737416622121)))) (node (node (node (lf 872488965) (lf 12617949332) (lf 13134568226422340206628) (lf 3342685)) (node (lf 1234013787435204627) (lf 125908377215173) (lf 13503584176538449985582) (lf 10200875032)) (node (lf 1302683) (lf 1958095) (lf 14093884496544902529086) (lf 13422362691)) (node (lf 1892515) (lf 68725718556701) (lf 3424553) (lf 1892515))) (node (node (lf 581639) (lf 8389107765) (lf 130857454854342) (lf 3506535)) (node (lf 46732801187861) (lf 40136939708425) (lf 17248886993) (lf 105563585773596)) (node (lf 53330676293649) (lf 1744981) (lf 17249050817) (lf 138551887888456)) (node (lf 15771984035) (lf 139103322218653) (lf 3522869) (lf 15771984035))) (node (node (lf 5167620109) (lf 1432213954964602910) (lf 128108541542600) (lf 3473785)) (node (lf 1294488) (lf 12175328519692063703106) (lf 1040503) (lf 647208)) (node (lf 106113677861009) (lf 123709622493385) (lf 3547567) (lf 14227783764)) (node (lf 7449485359) (lf 69825364418591) (lf 3227975) (lf 7449485359))) (node (node (lf 113261375897744) (lf 565315) (lf 8389501029) (lf 10200743943)) (node (lf 85837127663781805736280076) (lf 100344827939109294114897932) (lf 2072701) (lf 123157382692916)) (node (lf 3557105701) (lf 1794203) (lf 3178773) (lf 138553766936676)) (node (lf 35737416572945) (lf 123710025212113) (lf 3375445) (lf 35737416572945)))) (node (node (node (lf 1409392645) (lf 1540250) (lf 130307766132901) (lf 3375457)) (node (lf 46730922074131) (lf 125908377182341) (lf 17114718439) (lf 109961363914776)) (node (lf 18144022470681) (lf 12396576851988690042896) (lf 140754603065566) (lf 15033172035)) (node (lf 57727112224777) (lf 105181121517887267174711324) (lf 3244331) (lf 57727112224777))) (node (node (lf 22541666230281) (lf 12953559197) (lf 57731273498665) (lf 3211631)) (node (lf 99516339658901) (lf 12101424440460528091144) (lf 1153052362330144944) (lf 13892812828)) (node (lf 88521357631641) (lf 186923151433748) (lf 3162371) (lf 704591)) (node (lf 3288637453) (lf 139103053652125) (lf 3309887) (lf 3288637453))) (node (node (lf 112710479093893) (lf 1441187619047702576) (lf 7315742763) (lf 3219847)) (node (lf 153933305774088) (lf 1794255) (lf 8523800663) (lf 15033172008)) (node (lf 8265006124671624773776) (lf 123159866671304) (lf 3227913) (lf 138552693194836)) (node (lf 1450159) (lf 123710025195679) (lf 3490121) (lf 1450159))) (node (node (lf 2214731785) (lf 55530505183301) (lf 15906726117) (lf 12885426183)) (node (lf 8117288054694580748428) (lf 15906480325) (lf 14020088513050138345532) (lf 139650057355316)) (node (lf 55528894308389) (lf 53332555816989) (lf 3424537) (lf 139654889193596)) (node (lf 3557187619) (lf 8302034753247350751392) (lf 3490133) (lf 3557187619)))) (node (node (node (lf 4630814725) (lf 1548349) (lf 129757741613220) (lf 3514795)) (node (lf 15944596496389) (lf 1630279) (lf 140203773485231) (lf 10201251864)) (node (lf 18143888220177) (lf 15101206733) (lf 17114710238) (lf 17046683715)) (node (lf 1333122667058069512) (lf 139103053766869) (lf 3440941) (lf 1333122667058069512))) (node (node (lf 79790579942186610048679940) (lf 16980091037) (lf 7047258153) (lf 3342703)) (node (lf 117110136316053) (lf 114912455614661) (lf 1153051262549885104) (lf 125354795368476)) (node (lf 123705863954585) (lf 14564368581) (lf 3252619) (lf 15301640271)) (node (lf 7315365925) (lf 9298167940976408625308) (lf 3506497) (lf 7315365925))) (node (node (lf 385041) (lf 106115557105825) (lf 15906726059) (lf 3441021)) (node (lf 14563877013) (lf 5436448837) (lf 3080310) (lf 17046683688)) (node (lf 11476967587) (lf 1794139) (lf 3326221) (lf 15435874390)) (node (lf 1958063) (lf 1843297) (lf 3260747) (lf 1958063))) (node (node (lf 5436088337) (lf 55531042086981) (lf 15906676941) (lf 14227767303)) (node (lf 8117414157133615890572) (lf 1695823) (lf 140754468831420) (lf 13893107776)) (node (lf 6778298373) (lf 53332555767885) (lf 3391773) (lf 6778298373)) (node (lf 29140480991253) (lf 9445746396616225063072) (lf 3424599) (lf 29140480991253))))))
set_option maxRecDepth 65536 in
private def p2481618 : Prog := (q (q (q (q (q (q (q (q (q (q (q (w 0x1de61bb83c307cd 0x169a3bdc15f0015 0x1dfe324877d8cba 0x196c3c0c65d0c91) (w 0x13cc3c2c4dd0f07 0x1e262a485a88f0f 0x13fa3c5c2db0779 0xe9c27e478d8486)) (q (w 0x14f432285dc8f1f 0x9fc3c8c007059e 0x1e5632e85f08f27 0x1e5e396843b0d99) (w 0x189a3ccc54f0b81 0x1e762d5879b8c82 0x14fc29e479f881e 0x195c2b1453d800e))) (q (q (w 0x14fe00380650a76 0x192c3d0c64d0b79 0x13843d2c2590f47 0x18b6334862c8f4f) (w 0x16ec3d4c65d0cb5 0x4b412c84f50f57 0x15362a685f68f5b 0xce23d7c7890cbd)) (q (w 0x153c32947b184ea 0x1ed60be82008f67 0xf9a3dbc16f0401 0x15142b547b98712) (w 0x15ae2e8854580ca 0x84a2e8c23b0425 0x190c26647bb818a 0x190e0a8806e899b)))) (q (q (q (w 0x16b23dec38f09e9 0x19742ba47bf8a9a 0x153c2d747c18b4e 0x1f1623284fe8f87) (w 0x1f1e335864d0bfd 0x2a3e4c3b50a09 0xf9a3e5c183030a 0x17ec1a447cd878e)) (q (w 0x18b432345518aa2 0x192a3e8c4270f9f 0xa400547d38c9a 0x15242ff83488fab) (w 0x43c10b45ff8cd6 0x344335c0cf047a 0x199e33486668faf 0x2fc3ecc23d041d))) (q (q (w 0x1f763e5820c8fb7 0x2fc3efc7cb0421 0xe0c09383e68fc3 0x1f96121820e8fc7) (w 0x8f410647e7817e 0x107a3f5c7cb0fd3 0x197430c47ed8686 0x18723f7c3e70cb6)) (q (w 0x1eac12e461d8c3e 0x1fce1da85008fe3 0xb3c2b186570bb5 0x5743ea47f580ca) (w 0x8343fbc20f0fab 0x1fee08880e88ff3 0x1bc23fec7cb0425 0x54c3b247ff889a))))) (q (q (q (q (w 0x148c38248018e0e 0x189632686249007 0x1922402c43309b9 0x195c2ca48078f2a) (w 0x20263be85ba8b2b 0x167e2d4864d0b3d 0x13722cec65d0b39 0x186a2e0c5c10f66)) (q (w 0x8323d9c3eb0a92 0x1974311480b8486 0x203e147841c901b 0x1682311c7810c45) (w 0x153c2c045a18c82 0x204630f86628b03 0x17d631386410be9 0x204e20084330821))) (q (q (w 0x198240ac7c30409 0x170412e48178c82 0x206623784f28b83 0x1e8c12e481b89ca) (w 0x207632484da8f47 0x137440fc54b0c9d 0x125c28c48218c4e 0xbdc17a84fc9047)) (q (w 0x974404820885ef 0x15fe32e857e904b 0x1372413c4d30da9 0x89435348298efe) (w 0x20b63df83389057 0x204a417c52504d1 0xd541ff48319042 0xebc0a388338642)))) (q (q (q (w 0x72c22b81a8906b 0x8fc28044578382 0x20e61e38510906f 0x137a41dc47d0e0d) (w 0x17c419c483d8f46 0x16ec420c547107f 0x176c167484384ba 0x211e1478418908b)) (q (w 0x13d2424c0e5042d 0x1224286484b8992 0x17ce32685f2909b 0x51c382484f8cbe) (w 0x14b43a84851828a 0x215622184e290a7 0x1e76208879d0401 0x215e26284c90a21))) (q (q (w 0x144e28a84c10a25 0xad228ac0a90671 0x197a42cc2b900f6 0x1394279485b8c9a) (w 0x85c1b6851e90bb 0x2186200840e90bf 0xb3a431c4d30d75 0x171229cc5390bb2)) (q (w 0x176614285d90caa 0x22604481d900dd 0xb72432c4cf09b9 0x7c403748678902) (w 0x8e4280486983e6 0x21b621d86aa90d7 0x1ba437c4770831 0x124c2174871819a)))))) (q (q (q (q (q (w 0x21d626784de90e7 0x13f243bc4790969 0x125428c487988fa 0x21f626984de90f7) (w 0x1124407487f8d76 0x220e12185009103 0x2cc29b86550add 0x1e0c279456f800e)) (q (w 0x159c31d85b4910b 0x832443c065049e 0xda40744889846a 0x223611782009117) (w 0x8222fdc6690bf5 0x1dfc100488f8152 0x103c26384f29123 0x22563bf82029127))) (q (q (w 0x103a321c13f0c85 0x189c44bc4f7098e 0x16ac2a4854b0cbe 0x1e842bb45498b52) (w 0x2266149841c8f43 0x19442bcc61f0af1 0x138c44ec0d51137 0x228644d80d6913f)) (q (w 0x177a451c03d09c6 0x18342a0c2cf0a82 0x22960b881a28bbf 0x137a453c89509c5) (w 0x10e42704895912a 0x22ae26887749153 0x48c456c03d01b5 0x22c613c8334915f)))) (q (q (q (w 0x22c2459c2790671 0x22de05788b58706 0x103245cc12d01a9 0x48412c48bb8802) (w 0x17762ee82ce917b 0x130c20885f50671 0x20fc2a3864909c2 0x20fe05188ae8a8f)) (q (w 0x106a457c7a310a9 0x7a40d148bf888e 0x163e326858e9183 0x1384461c807066d) (w 0x2182463c4d3118b 0x138a464c4db0c46 0x232e09387a38f46 0x1942f386550ac1))) (q (q (w 0x152c2c848cd862e 0x164640f85908a97 0x138240fc0c5041d 0x2fc10748919122) (w 0x23460f488ae919f 0x192469c7c101b5 0x153c2bd45638ac6 0x15ee3bf84e28a9f)) (q (w 0x19342bb48d5840a 0x189e40b86268aef 0x10a240bc12307d5 0x213c19b48d78542) (w 0xcda46cc4f7109f 0x9e445d48db8be2 0x23761c083369177 0x13dc46fc627081d))))) (q (q (q (q (w 0x36a470c4c90996 0x1ecc32548e38152 0x23963d284de8f67 0x196c3c0c78109bd) (w 0x239e18a82ba8cb7 0x23a61d4834f0689 0x23ae10f84650a09 0x1f0606d87c10405)) (q (w 0x23b606c87a104b9 0xb3a3e0c0a90f81 0x89438645e38bc6 0x23c61c484f491df) (w 0xcda479c35d0689 0x19742f888f5815e 0x1d6247bc4df0c92 0x1efc19b48f9815e))) (q (q (w 0x13f247ec20311f7 0x125c21748ff8902 0x240e40383329203 0xcca2abc6450aad) (w 0x19142e449058be2 0x195429b80068b93 0x241e26984da8a6f 0xd1a484c4e50a21)) (q (w 0x11840d8490b8786 0x131432d884a921b 0x16a442d84f4921f 0x225410184c110b7) (w 0x1e042f84911921e 0x80c26285f1866e 0xdc447d822f06e2 0x196c27a47818152)))) (q (q (q (w 0x245627284cf1227 0x1d6a42dc85b0405 0xb4c1dc491789a6 0x113420c43b9877e) (w 0x246611b8268877f 0x197c26f84c109e9 0x16a432e864d0c92 0x8bc48787b70b4e)) (q (w 0x16a63c184f88b4f 0x2412487c64909c5 0x204427c49058cba 0x8dc10b45f78bee) (w 0x246e2d386c89023 0x51448cc5291231 0x1a3c277832f0772 0xdc42d387811236))) (q (q (w 0x1e2e16a878a8773 0xff418683d900dd 0x247632d84f89237 0xff248fc5fb0c8d) (w 0x2bc34649218646 0xb7421d83ad118e 0x146424b84950d4a 0x1a6c1b883650d3e)) (q (w 0x1a3c295851b0a56 0x1e061dc87810d26 0x32c10e80090361 0x384079878b1116) (w 0xf640ec891b010e 0x146c28c83ef07da 0x14ac0a9826904da 0x32e19784ef03f6))))))) (q (q (q (q (q (q (w 0x1abc079c0af118d 0xb7438483ad0876 0x1bfc1b88495092e 0x146c28c83650e06) (w 0xee43c080cb0d92 0x1b6a065c3b90a4e 0xee63cb84430872 0xfbe0be816f0db1)) (q (w 0xbce17a82f30581 0x1b523c0c4cf1155 0x192426f478b8b4e 0x13943db86de8f2f) (w 0x197c2d7884b09ea 0x192c329864d0b86 0x1d8a2d7c22f06e2 0x222e267864b89a6))) (q (q (w 0x32c44585af09bd 0x16be48184de8197 0x9aa1dec0eb0779 0x125c25e48ab822a) (w 0xda410b491b8896 0x159e31d85669247 0x13d22ecc5d9059d 0x1e0c27a463b89ca)) (q (w 0xc3418483fc924b 0x8c4057885a924f 0x158432a858290b7 0x4c603281311253) (w 0x24ae1f182ad068d 0x21a2494c92900c9 0x1fd2424c2371092 0x85a496c3cf079a)))) (q (q (q (w 0x10f4270492f81d2 0x131447d82049263 0x236c32e864909be 0x5dc35149338152) (w 0x197446d49358d1e 0x24de3c184f091b7 0x13d249cc4e510ca 0x2bc488493b909e)) (q (w 0x24fe1b2851a927b 0xfda4a0c6670c8d 0x18da4a1c3550642 0xb3c24685db0cae) (w 0x251613a83328bb7 0x1382266c6690999 0xe3c49e49478886 0xf5428d493d8462))) (q (q (w 0x252e32d84f09293 0x103a4a6c4e5099e 0x1e6c20a494f8996 0xe044a549518c9e) (w 0x254e1e0851e9297 0x1a4aac487084d 0x5d429e453b8a76 0x216a4abc1f903ee)) (q (w 0x159c032485b871e 0x256620084268acf 0x24324adc32300dd 0xc3c25141dd83ba) (w 0xf6e18683da8947 0xca21eec30d07b9 0xc3c04443298612 0xc6618083188113))))) (q (q (q (q (w 0xa92151c02f0545 0xb401f42a5805e 0x1060168040807f 0xa0a021c02d0085) (w 0x9bc143428384de 0xf4e18283d2850f 0x12321e8c30507a1 0x9bc142448d860e)) (q (w 0xc5e1808316850b 0x1242247c307091d 0x10cc4304491860e 0x2436268880490c3) (w 0x1a2edc3070bb5 0x159403240078a86 0x15862b080648a87 0x23a032c56900c9))) (q (q (w 0x162c0ad408f8ada 0x56e2c4815a8acb 0xbba167c5e1059d 0x18141b142ef8bca) (w 0x116e319845a86c7 0x116a0adc66902b5 0x19042ea445b8cd2 0xbbe32082ee8ad3)) (q (w 0x18022b6c61f0bad 0x187c1b145898c3e 0x23e32e808e86c7 0x168a2b2c64d0ac9) (w 0x170c2c9458b8b86 0x158632a85608b27 0x171a2adc6570ab5 0x195c30445a38cae)))) (q (q (q (w 0x171e32b86348b87 0x211229dc6570a75 0x19142e745d58cae 0x15c632285708b9f) (w 0xb3a032c61300c9 0x16e42af42cf8c26 0x161e2dc85868abf 0x1a2cdc5b90b35)) (q (w 0x9c415140078b72 0xa9613882a48547 0xa92151c3030545 0xc2c15342a58606) (w 0xaa618582a8854f 0x1afa2dcc4431145 0x13322ebc6ab02ee 0xf142f18007080a))) (q (q (w 0x7dc0fc853c8bc3 0x180607388108bcb 0xf4403e85450c29 0x95c27a810306c2) (w 0x1e643d4890904b2 0x191c32986490cce 0x1b2c29f43d189ca 0x10fc36b46058d9e)) (q (w 0x1e8406d46098eca 0xc0c2b582a48c27 0x18561e0851a8ad7 0x80a30fc04d0395) (w 0x30400546338152 0xf141e587f48c6b 0x191602680fe8c83 0x150c326c5cf0545)))))) (q (q (q (q (q (w 0x195e26b88388cab 0x197618a83130c81 0x19a628687c7068d 0x14123e3c0b10f21) (w 0xe0c19b4811843e 0x17ec2b948398146 0x4b409086bc908b 0x257604880d69147)) (q (w 0xb724afc173081d 0x1e5445849618dd2 0x20342e948b18aea 0x20fa2e9c2b90822) (w 0x20fe05183831162 0x22c618b85390bcd 0x258e2008437081d 0x2596125824d0a85))) (q (q (w 0x10ba4b3c16f1049 0x1424b4c29f090e 0x6628a801905d2 0x14524b5c02d01ad) (w 0x1bfc16e496d8a9a 0x10444b6862892df 0x25c6243851892db 0x1062404c8090401)) (q (w 0xefa4b9c28b0892 0xdcc19b49758516 0x25e636882dc92ef 0x14324bdc2730999) (w 0x4d24bec307060a 0x40c28841359252 0xd8419b497f8202 0x14bc290870c9303)))) (q (q (q (w 0x261613783389307 0xce419b82e50729 0x181e4c085610c0e 0x18362a0860d0729) (w 0x260619b82e50671 0xfa24c3c03d0341 0xa124c4c301060a 0xb7c19a498b8b92)) (q (w 0x14b43b5498d85c2 0x200c386498f8a42 0x1494298876a9007 0x264610f82128a4b) (w 0x264e12182470d5d 0xf9a4cac02d01b1 0xf40cf499786e6 0xcdc4c0860c9333))) (q (q (w 0x266e09382588c1b 0x36a4cec1630339 0x25924cfc0370252 0x7dc0fc81750a7a) (w 0x5a60b4840e9343 0x1e8a4d1c5e50bb9 0x78413549a5825a 0x26a623e86be934f)) (q (w 0x1bc24d5c4d30691 0x1d0443349ad88fa 0xdc08f80da90cf 0x26c6240896e935f) (w 0x219a4d9c1eb0345 0x1cd416e486788fa 0x26de0968258936b 0x68a4dcc74905b9))))) (q (q (q (q (w 0x1424ddc03302f2 0x70c4dec1c105da 0x27062268298937f 0x22924e1c1290a85) (w 0x17ec1a548a58066 0x1c6434287f4938b 0x26143fa49c78e7e 0x10140b449c992d6)) (q (w 0x272e137833282d3 0xc06180830507c5 0x1af24e6c1830015 0x177c1c949cf8c6a) (w 0x1d9429387708bbf 0x7bc094825c93a3 0x1a2c38f87f493a7 0x275e229885c93ab))) (q (q (w 0x27663ca82810671 0x276e0f3824b04ad 0x1fd408d824d04b1 0x1ac43fa49dd93b6) (w 0x101429e49df8ce2 0x125428b49e18bba 0x2796201840c93c7 0xa124f3c1cf0bb5)) (q (w 0xe2435c45cb8b96 0x1e4e0b4879293d3 0x27724f5c40312bd 0x121c28649dd93a6) (w 0x27be1c0891293db 0x12d24f8c05901fd 0xde42f149f3857e 0x27d62a2847308d6)))) (q (q (q (w 0x13d24fbc38f1229 0xe043d647f18fe2 0x27e61e383488f5b 0x90410749fb89ae) (w 0x27fe237895e93fb 0x199c1a389690a19 0x8024b4c4d70bf6 0x14323d7c4f30f5e)) (q (w 0x13ca500c4d7078e 0x27fc237879b0cc2 0x280e13a84188cc3 0x1462502c5770c35) (w 0x149c43d449f893e 0x27ae23489ea940f 0x36a438c19110e1 0x256a04fc033013e))) (q (q (w 0x256e1fc83ff07b2 0x28261d2831f07fd 0xcdc2fc854f01a9 0x25b60bb896c9417) (w 0x25b4265882d0409 0xf406b482d82ee 0x2836150834a92db 0x9d41614a0f89b2)) (q (w 0x284e01480c89423 0x8120d8c1610361 0x76c0d84a158302 0x77e0ef85188363) (w 0x9623e0c12d0f81 0x8dc0744a17823a 0xaf250cc21d042a 0x11f427f4a1b807a)))))))) (q (q (q (q (q (q (q (w 0x287e09180d4943b 0x28861a4884501a9 0xf72505c1211415 0x2a44164a23821a) (w 0x10342fa8332905b 0xd1c3ca85fc8beb 0x16241a345fd866e 0x96a2c4c4250c5e)) (q (w 0xf1c1f1462f825a 0x289e1cf8500944b 0x258a514c02b0531 0x764251496382ee) (w 0x1092251c4bf096a 0x7444434a2b8c5a 0x28be276850c945b 0x2842518c0b7041d))) (q (q (w 0x1fd2508c4110062 0x83a519c4eb09da 0x15640284a35848e 0x28a420c4a378ac2) (w 0x28e60b781a29453 0x95a51dc1630425 0xf244434a3d8452 0x742b74a3f878e)) (q (w 0x290e31384f89483 0x131c49bc93709b5 0x236c30c4a458986 0x292609187b8948f) (w 0x13d2525c7c30401 0x255c10147ef8fde 0x9343fa49578412 0x2441044a4d8496)))) (q (q (q (w 0xa3c440834502c6 0x20b613c882c949f 0x1772528c5e50999 0x23ec3194a5388ce) (w 0x2a442780a91096 0x295626384f0909f 0x80a4a7c94f0401 0x150c29d85e5012a)) (q (w 0x2942f24a578ac6 0x296e104820114b3 0x484469c8d30411 0x131c2064a5d8142) (w 0x7bc097825c94bf 0x298e09787f494c3 0x1772532c11504c9 0x13cc1758a6786ea))) (q (q (w 0x13a427a4a6989ea 0x29b605c834494d7 0x29be04b80a70a75 0x4b4538c38107cd) (w 0x29d610f820c94e7 0xf4a53bc5fb0699 0xa841a64a798c22 0x29f63ca88dc94f7)) (q (w 0x13ca53fc12d04b9 0x295a540c4e708d6 0x1f3c2154a8382d6 0x134421d84dc950b) (w 0x1ec03b83e8950f 0x297e52f84f280f7 0x1462480c4471201 0x4e40374a898a52))))) (q (q (q (q (w 0x2a2e14f83468273 0x141209cc1490271 0x1052546c3b70902 0x111c20c4a8f82ee) (w 0x2a4e0b6853c9523 0x2a5610084cb0821 0x14ec54bc0990405 0x2a660b681810bca)) (q (w 0x132c21f81771121 0x14844114a9b8986 0x2a7e2f28a96953b 0xf9c04081090a85) (w 0x221a550c1cd07d6 0x131426f4aa380f2 0x16f43be87d30406 0xe0c47b4aa58b76))) (q (q (w 0x188e311840e954f 0x2172554c84b0401 0x17141414aab8f06 0x164427045c58a6e) (w 0xf0c4954591833a 0x2ab626484f29257 0x2abe0be846f111a 0x13cc1be839114a5)) (q (w 0x13240fb884b0a7a 0x82410080990156 0xdf45354a538462 0x2ac646f881a94d7) (w 0x2442559c4971511 0x2ad61c482310142 0xf9a4f0c40313c1 0x138255bc377078a)))) (q (q (q (w 0x131426586238c46 0x139c23384f29573 0x7e404a82049577 0x14a41334abd82ee) (w 0x2b060c1820c957f 0x29f626f8a7d0c91 0xf1c2c484c70cd1 0x2a2c4c2a109ae)) (q (w 0x2b1620c8ac38056 0x13da35bc6b705b9 0x1df43d482010992 0x2b1e27288f089ef) (w 0x2b2611882230e15 0x1a72565c3890fdd 0x20b2566c0af0142 0xe3c19b44418882))) (q (q (w 0x8e011829c905b 0x33a567c38109e9 0x4b4456410f821e 0xc3c186851695a3) (w 0x291e52383e695a7 0x81a56ac3c10691 0x8a440d48fb91f6 0x2b6611e821695af)) (q (w 0xcda56dc38f1275 0x17de051838f0bee 0x291a56ec23b041d 0x143a523c1270706) (w 0x2b7e26a824b0916 0x872570c4650831 0x13942864ae3821e 0x2b9e1e3834695cb)))))) (q (q (q (q (q (w 0x2ba613b827d0f21 0x235a575cabb14d1 0xfaa46bc4350802 0x85a18ac315025e) (w 0x2bbe11c8aed821e 0x13fa501ca030579 0x8e41344af188f6 0x2bd615089c495e7)) (q (w 0x2bde1c08225109d 0xb7257cc00d0015 0x6042084afb8e9a 0xd429f427d84fa) (w 0x119427c453f8076 0x2bfe11e850095fb 0x211a3d0c7a101a9 0x442b74b0188fa))) (q (q (w 0x9ee13d80069607 0xf72582c5930339 0xe3c5054b0786ca 0x2c261218a1c9417) (w 0x200a0b0c1610325 0x11f454845258a4a 0x15ae017856a9007 0x77a4bac47f12e9)) (q (w 0x10d445d4a918a52 0x2c2e29788829177 0x277a302c6730c09 0x1d2c4ea49df8d6a) (w 0x29761118a5c93ab 0x19022e2c26f0b89 0x135c3344641860a 0x249e493895a8cd3)))) (q (q (q (w 0x28fa496c3051259 0x135c573495b860a 0x1976182865c89af 0x2a8251fc26f15d1) (w 0xc143034aa19312 0x178618285e08c0f 0x1964574c5fb13f5 0x2c361c084e509ea)) (q (w 0x282a2d7c4d30b5d 0x25ec2f04a0b8146 0x2c3e07380fc8bc3 0x4ca588c15d0015) (w 0x20844af49299252 0x11dc4dc4b138802 0x59c29e4b1588fe 0x2dc56e4b1782ea))) (q (q (w 0x2c660c7800a95bb 0x29645754b1b8176 0x1df43d482090402 0xdd43fa4a59844a) (w 0x2aec42e84f508da 0x7a453f4aeb89ca 0x2c7e1128a5a963b 0x852590c47909fd)) (q (w 0x39c10b445f88be 0x2c9623b841a9647 0x107c20d82f51381 0x2c9e0d682149383) (w 0x2ca6095803701b1 0x2cae28881d30a19 0x3ea596c4790a05 0x20543294b2f81ce))))) (q (q (q (q (w 0x24de1c08936902b 0x23ca598c7831035 0xebc28043bf877e 0x2cce4a0865691e7) (w 0x81259ac097066d 0x2ac2f24b379572 0x8040f789651673 0x88c12e82590412)) (q (w 0x1ea442582029677 0x20c02c4b3d8efa 0x239a041c0f901fa 0x130427940fd8076) (w 0x13fc17d850091cf 0x2d0612980d4967f 0x209605081211049 0x195a5a1c37109ed))) (q (q (w 0x58c2074b4589ca 0x2d265558864968f 0x12a5a5cb050ca5 0x10fc3a9404b810e) (w 0x32c38040878da6 0x1e6c32f8892969b 0x1bca3cdc5ab0f12 0x17925a7c76d02ee)) (q (w 0x1a8a5a8c2090162 0x1b1a5a9c7530152 0x206a5aac6f1087e 0x2d5e1148a3d0f56) (w 0x14c40a683af07f5 0xedc1d182dc96b3 0x22164428a8696b7 0x51439e83890d6d)))) (q (q (q (w 0xb5c16c82d102a6 0xc3c185842e96bb 0x2d86063800a96bf 0x1ba435b87bb0e69) (w 0x87c11782330702 0xb64168885d09e2 0x1c8a3ddc4e505ae 0x10ec3684b639152)) (q (w 0x11344078735126e 0x1eec32f87d316c6 0x1eee26a84e50e7a 0xdc435b814d07f5) (w 0xb4442e84f10466 0xb5c16c8309061a 0x2a1c3c18b6389ca 0x1b44569874d0f76))) (q (q (w 0x7a40b781c28f77 0x2d9e2908ad296cb 0x1ea442e851d0e99 0x2da6186830f0c92) (w 0x23225b5c1211079 0x7b43fa4b6d8866 0x1d34480874496df 0x2dc618584cf09a2)) (q (w 0x13945b9c51f0e99 0x21725bac30d061e 0x1f743744b77844a 0x10ec3c3821f045e) (w 0x10bc3a24b7989ca 0xc2c1878b7916f7 0x1f4c26f4b7996e2 0x2dfe2948ad296fb))))))) (q (q (q (q (q (q (w 0x22125bccb790e9a 0xc2c480874516ea 0x22145bd4b818452 0x8a45c0874d09ca) (w 0x11f43a48b790dfe 0x1b44232830b061e 0x2de62938ad28617 0x232621f84d11191)) (q (w 0x2d7c3a28b7b8e82 0xc2c3a0846502e6 0xb44242430b8da2 0x25442704b5f85b2) (w 0x5cc4644b8184f2 0x19041a387389193 0x67c0f181eb055e 0x27ac20a8277033a))) (q (q (w 0x19242fd8593101a 0x1cf427086470ca6 0x1c8c26787110cfa 0x153c06c4b8382e6) (w 0x1a6c329803d170b 0xfec1a8811509c2 0x1cd45c183a707ea 0x1d1422587231702)) (q (w 0x2b4c3a684cf1192 0xc241868b5f02e6 0x12ac21886d108ca 0x1d325afc7410616) (w 0x1ce25c1c4cf16ce 0x2da426e4b8789a6 0x1d125b4cb870452 0x1d245b486ff0f76)))) (q (q (q (w 0x2d7c23e8447082e 0x119418584310956 0x105e0a282688617 0xb4410f82330d6e) (w 0x1e323ddc2d705b2 0x27f25afc30b0a5e 0x29941f34b69816e 0x2d741324a65878e)) (q (w 0x8dc35b4a6594ca 0x87c48a83891713 0x1d343a4873914ca 0xb4425885290a5e) (w 0x187439e82d705b2 0x299621884e30ca2 0x2d741c48b8904d1 0xb6416887bb122a))) (q (q (w 0x2b4c3a6873d05ae 0x2e260b7859096bb 0x7845c38b5f0dd2 0xc24185830f0976) (w 0x2d7c5ae874896bf 0x2452532c43114ca 0xdc45af87490f76 0x54c56983fb0e9a)) (q (w 0xc241868a650a66 0x97c1fd47bb8862 0x24541b8820d14cb 0x58c0b781bf0dd2) (w 0x1134391803d0346 0xc345b1846f0e82 0x2b4c3a681e10612 0x19243d486530b26))))) (q (q (q (q (w 0x10c42998b8709c2 0xc34532850295a7 0x284c1074a658612 0x2d7e1218b5d841a) (w 0x1cd405188c70e71 0x1adc5328371074e 0xb44569874916b2 0x10c416b82d9061a)) (q (w 0x14cc25d87bb0d36 0x1eee184830b061e 0x2a041ba83851345 0xbfc11785a70f6e) (w 0x140a4d1c7110cfa 0x29961048371043e 0x27f2569cb8709c1 0x2ba43234b59818a))) (q (q (w 0x2dfc3a68ad315d3 0x10c43dd873d0e72 0xe2448a47bb8dfe 0x1b425bfc23116c7) (w 0x1ea456b47bb8f76 0x2e3626e8b8b8c92 0x1ac0fa4b8f899e 0x2e4e1288b9180da)) (q (w 0xc3c28385350976 0x13bc128830b0612 0x240a5cac3df0f76 0x2e661c08b9784f2) (w 0x17425cdc12f0a89 0x2e545b945d1818a 0xfea5b9c30d061e 0x784258825d022a)))) (q (q (q (w 0x17425cac309061a 0x2dac0d186b702c6 0xd3c34d8723007a 0x97408a83f706a2) (w 0xb64184830d05a2 0x194c2c9879905ae 0xdc439e81e909ba 0x2dd432487a909ea)) (q (w 0x1a6a5cec43109ba 0x1adc54089dd15ba 0x2e7439a838f06f2 0x13d41758b790e9a) (w 0x194c32487990f52 0xb6416884dd0f0e 0x1c4433e82ff05ae 0x1b445ba873d0862))) (q (q (w 0x2dcc3dd8229170e 0x68c126853e93bb 0x7a40fb81f9147a 0x1c8c4ed816f0f6e) (w 0x1d343a0844d0da2 0x164c3d48b79155e 0x194c32487990f86 0x19f417f8b8709ba)) (q (w 0x14fe11284310e22 0x268c5b9c0350345 0x1b44391816f03d2 0x1ea45578741089a) (w 0x194c32487c30b26 0x2b4c39e82250862 0x10c44ee86e90a7e 0x7a40ce453f8f76)))))) (q (q (q (q (q (w 0xd225bcc16f13bb 0x136c32385fb1706 0x1ce41e38b830862 0x1d245b3874d0e7a) (w 0x266e111899a96cf 0x2d9a5cec52109fd 0x8fc2814b678a7e 0x2e525d0c3af173f)) (q (w 0x14b425d8503043e 0x2e56184830b061e 0x13fc11e88f70dd1 0x2e8435b8b9506e2) (w 0x194c3cc878f0e6a 0xb5c16c82d109ba 0xc2c2968b830862 0x1eec29f874916ce))) (q (q (w 0x14bc5c884b88a7f 0xc3c184830b096a 0x11bc5bd47bb8a7e 0x2b043a286d10e82) (w 0x2ec0b1800b031e 0x8223a2c20f041a 0x1d241178b6782de 0x2dc421f874096f7)) (q (w 0x19243a0c4df15a6 0x2443688b7b0efa 0x98c00689f095a7 0x1ac16881f51346) (w 0x14d2035c6d100da 0x1ac35b406d8a3e 0x1ea427a83710712 0x137c32986490f86)))) (q (q (q (w 0x1cf416b82d905a2 0x2b4c117874916ea 0x1ba2035cb870e92 0x1ae3a4806b0e8a) (w 0xc3c035826100d9 0x14fc25a84b9061a 0x1eec18783090616 0xdc408a83f680d7)) (q (w 0xc241868915107a 0x1ac2998b9080db 0xc2c29f84b50972 0x1232035c30f0612) (w 0x1c8c28683470542 0xd3c16683610e72 0x18fc1ef87350726 0x1fd42a283790c1e))) (q (q (w 0x2174540824b08e6 0x199c3cc87a9147a 0x484094811b0bf6 0x20f432386530c92) (w 0x8a426f806d122a 0x149c37f874d09ca 0x19f417f8533170e 0x12d425c81e10e22)) (q (w 0xc3c184830b0a7e 0x1ac34d87bb0e92 0x1b6119891480d7 0x27ec39c42618712) (w 0x1d343a086470bf6 0x2e4c37f85290da2 0x12d425c806b0e7a 0xc3c184830b0a7e))))) (q (q (q (q (w 0x98e2c7819c80d7 0x2c42168c2471461 0x62216bc20d0182 0xf1c52342d982ba) (w 0xc2601482d885ff 0x1772185c20d041e 0x6c410a430d962e 0x12e659c8208861f)) (q (w 0x2bb229fc0eb01d1 0x5dc59b458f81a2 0x1a6e0a282648cfb 0xb62368c39109f1) (w 0x834374c0290f96 0x1c461b889148dff 0x13fa391c381109d 0xec435b47358472))) (q (q (w 0x26e239cc3b5073e 0x1d5c36183b30742 0x1d061da867e8e7b 0x1d161f382e107d1) (w 0x9723a4c28f0689 0x292a3a6c4c51012 0x11043ae47bb82ee 0x802220c7270e9e)) (q (w 0x8fc3f94809843e 0x27c605488b89347 0x292e20982750689 0x1aba477c8ef0eed) (w 0x2b4e56486c3044a 0x2ce6110822f0e15 0x1c225b8c22f0eed 0x8025bac773044a)))) (q (q (q (w 0xcac57d479f8f3e 0x1be035806e96f7 0x21a2321c06b0c85 0x1ac424486980d6) (w 0xb7603582dc9093 0x4e2438c06b10e1 0x1ac5ad413980d6 0x2d6e26088f080d7)) (q (w 0x25e2541c17b1505 0x2844564b838656 0x25ba5c3c72d0d82 0x13643a74b918762) (w 0x2e5610f8aec9727 0x1d4a5b8c4ef16e1 0xebc35c4ba382fa 0xe8c16e4ba58ea2))) (q (q (w 0x2e560688b94974f 0x13140bb843f11a9 0x2ea6147880291ab 0xed410088eb081d) (w 0x192435d87c3101a 0x235427180a10ca6 0x2ea43ae8177087e 0x131426884d30ebe)) (q (w 0x240246ac8270986 0x148443c48eb854e 0x26c623c89b09757 0x2e1a5d6ca9d1115) (w 0x194c43c854f076a 0x1d9c09688550a42 0x222c268872d0e12 0x20225c3cbad11aa))))))))) (q (q (q (q (q (q (q (q (w 0x1b0432987f30f86 0xf452e88550a42 0x13443968709169e 0x7ec2628bad170e) (w 0x1fce41388d51116 0x211c0b184650f5d 0x130426284491102 0xa4406183448f5f)) (q (w 0x235611287609013 0x58c46a81e90e99 0x134c268875f1102 0x13443af812d11d6) (w 0x134c445870309a6 0x1d3626987f30eb6 0x1d8246ac2910689 0x296448748eb89a6))) (q (q (w 0x1c543ae8177087e 0x130447586810e6e 0x2e1432948eb89a6 0x1fcc475875a94b3) (w 0x134c381874d09a6 0x15e44f8474d904e 0x131411086330b5a 0x2a940cc825c8fe7)) (q (w 0x4b405487c1114e 0x134c26282210e9e 0x1fcc36941998e9a 0x1c0a0ccc74d0332) (w 0x1d6c0cc874d89a6 0x87c280419989a6 0x125c22584b48f83 0x246c010804a8fe7)))) (q (q (q (w 0xb2416082a91102 0xd3c1478321089a 0x24043af40218e9e 0x2a743af404b854e) (w 0x134c3b084d309a2 0x1e6c10048eb9116 0x11940bb843f0f37 0x1d7c01087f30eba)) (q (w 0x134c1908527098a 0x194a010c22509a2 0x21543ae87bb8f76 0x134426287270096) (w 0x1eec271491b89a6 0x894010891a8f77 0x66444580d111d6 0xf5424082dc8043))) (q (q (w 0xc8443b85170fe6 0x1d843af844b092e 0x23ae29384d309a2 0x110248dc88b0332) (w 0x222c48d84418096 0x8419784d309a2 0x1d7c19087f29237 0x239c23284410a4e)) (q (w 0x89431987890cbe 0x1314010832f1236 0x134c26881991116 0x134c36a84d30e06) (w 0x66623288be8043 0x1d7a220c32b0d6d 0xa5416e491b9752 0x2e1618b83e294bb))))) (q (q (q (q (w 0x1caa5c3c8d50015 0x21aa5d6c443087e 0x2acc3af4baf86e2 0x8444584d309a2) (w 0xec41cf8afa8043 0x2ece1d185009763 0x1cf25dac23f042d 0xad239ec32f0e72)) (q (w 0xec416e4bb785ca 0x2eee29085009773 0x2ef626884d30ebd 0x2efe38082250ead) (w 0x1c325e0c109110d 0x20ac3494bc38442 0x279e22989e69057 0x1ba5e2c3db0a3d))) (q (q (w 0x3340374bc78092 0x85c073832c9793 0x130c262879c9797 0x2f360bb82790f3b) (w 0x1fca5e7c0b50015 0x11f440182a7057e 0x22c25b42bf9202 0x29b25e8c4b50117)) (q (w 0x13045674a6d876a 0x2f4e0a1806e959f 0x2f560a7813d00dd 0xaea46fc8df09e5) (w 0x8434f4bd78076 0x1ebc3b04bd989a6 0x1d3c110804b1752 0x1c0c44584d309a2)))) (q (q (q (w 0x148415f4ba989a6 0x169a5eec88b17b7 0x2f743b08bdf8702 0x25125eec4d30eb6) (w 0x2f745d4494586e2 0x15ee2bd82009753 0x194c3e182210401 0x1d7421f817709c6)) (q (w 0x2ea65d484d3098a 0x1c0a5eec37107cd 0xafa5d4c4d31752 0x2ea415fc88b0a46) (w 0x10fc0bb879e97c3 0x1e3c2328be10eba 0x148c26984c3098a 0x2f865d482211116))) (q (q (w 0x1e7413c88eb0e4d 0xafc3ae843f02ee 0x222c2698be10e9e 0xafe5d4822109de) (w 0x222c26887af0095 0x1eea3cec22509a6 0x13143ce875d087e 0x249a3cec22509a6)) (q (w 0x1c9a3d7c1910a4e 0x13d41b887af10aa 0x1e243be865f0c92 0x89444584d30402) (w 0x51c0b784c1098a 0x1e743a7885b0d76 0x1d8426984c1098a 0x2ea45ec82bf09a6)))))) (q (q (q (q (q (w 0x2f3215fc4d30e06 0x12c3ae479d8886 0x1d3c39382210f3a 0x1a7c5d4835106aa) (w 0x134c26880210e06 0x138a010c2bf1116 0x2acc445404b924a 0x291a010c8270042)) (q (w 0x216401f42bf815e 0x845de403f8572 0x1e7611182088043 0x8223d7c47d117d) (w 0x139449d47bb8f7e 0x7a44b347bf815e 0xd601a85e490b3 0xcb242dc4e51595))) (q (q (w 0x176c28648eb8746 0x2c3436949259656 0xf1c15f49278daa 0xafe36a86d30d56) (w 0x2a42dc12710b5 0x8ac3f749678176 0x12942174a478712 0x2f3619783569753)) (q (w 0x22fa5ecc21f041d 0x200c23e82990056 0x2f8e27289ee97c3 0x1b725f2c2791209) (w 0x16425f3c6c7044a 0x8a437a4be983c2 0x1d0451b4beb8442 0x134176801701fe)))) (q (q (q (w 0x8540d28b650382 0x474097809112fa 0x20f410484c9022a 0x276c0f4816f0f6e) (w 0x1e64323866701d6 0x137c329858b0f86 0x12045c140178442 0x1b4c1da850508f2)) (q (w 0xcac4b04741802e 0x14145c1c4790902 0x2f343a086eb076a 0x2fb654d840e8e83) (w 0x194c2c98b790dbd 0x2fbe398844309be 0x8fc3a086f70dbe 0x19400080b28e83))) (q (q (w 0x115c2cb85990ae2 0x4bc4be80ff009a 0x7dc0fc8115023a 0x1edc12e82090992) (w 0x2e419e81e902de 0x3445f589db06ae 0x1e64323866701d6 0x137c329858b0f86)) (q (w 0x15c60f48b888167 0x2492059c0b317dd 0xe141e3859788a6 0x2ddc36a8a0106ea) (w 0x2f9c2ccc4e5122a 0x2cc36f86cb0dba 0x191c32486670f52 0x1d045e6842309be))))) (q (q (q (q (w 0xdd41c285968167 0x28045f5891510ba 0x1bb433387a9078e 0x137c27286470c92) (w 0x2cc37186f70dea 0x1d82059c7410846 0x191c2fd859793f2 0x111c4b44b8989be)) (q (w 0xf844e389250e2a 0x2abc5408375070a 0x4740978b89122a 0x7a43db825d0992) (w 0x199c10f842313b6 0x194c3e187990c8e 0x271e26f86490f52 0x271c36585990db9))) (q (q (w 0x191c333821f0846 0x166626f86490f52 0xdd41c280350bb9 0x7a40b787b70346) (w 0x1ddc22185a71502 0x1c7c3a586df0e62 0x164c3d485990d16 0x137c32986490f86)) (q (w 0x2cac3fa4035843e 0x199c235811d025e 0x23441ba838507c2 0x139448a86470f0e) (w 0x1b9437a844309be 0x1b8c37386f70d8e 0x2cc10f80350cea 0x49c46840358e82)))) (q (q (q (w 0x1b4c39286b90167 0x1d060f485908b33 0x140428284ab1751 0x8842cc82a7067a) (w 0xbd45f0433d979a 0x12ae0f488ca85eb 0x1ab42218599844e 0xd419e86c70dca)) (q (w 0x110c5b9856e867b 0x49c35986b10ce2 0x97410481f703f2 0x271e0f4816f0f6e) (w 0xfba25cc4b90401 0x259425c81630f5e 0x49c41e825903da 0x1b3c36586730d56))) (q (q (w 0x164c3e18799138e 0x1b123d7c4df0ca6 0x1ebc36f87310166 0xd410f80d1179a) (w 0x2cc35647af867a 0x87c3d786c70dca 0x176a059c035067a 0xcf61ba838508a6)) (q (w 0x24545bb86bb1402 0x1ebe35886c309ca 0x271e09388d10e5d 0x108c4ed87af16fe) (w 0x1b745b186aa8f5f 0x1e6432386670f5e 0x137c32487a90ca6 0xc540f388868f5f))))))) (q (q (q (q (q (q (w 0xe2446582590212 0x1ddc22181270f72 0x1d2c36f87310d8a 0x1e6430e87af0d16) (w 0x2b4c26f86530ca2 0x2d8e11589148f5f 0x1bdc37a86ad0712 0xd601a80b30f5e)) (q (w 0x2ce017834b0d01 0x1eda3d7c9fb0da9 0x1cdc2a1816f16a2 0x1956181865496a3) (w 0x2b9c5a8c71516a1 0x4740978b738caa 0x2ea64ed80b30556 0x9640f7824d16e5))) (q (q (w 0xaac2118ba9107a 0x191c2fd80b30f86 0x137c329879913b6 0x285e1268a1696e7) (w 0x191c2fd8b730f5d 0x8fc00b4b7389be 0x2dce1a98b730da6 0x14dc2a980410335)) (q (w 0x8240fb81f90162 0x2ea60f4816f0f6e 0x1a2c15580d1025e 0x20f25e6c7590e3e) (w 0x1b7c5e68be183d2 0xd41a9822116e6 0x137c32985930f86 0x2f364fd876096e7)))) (q (q (q (w 0x2f325f8c8ef044a 0x137c32385fb17c6 0x2ddc19e8ae497e7 0x1d5c1e389db122a) (w 0x2fcc3a787130da6 0x194c3cc86470cce 0xcf626f86490f52 0x274173830d0401)) (q (w 0x212c27c84e709d2 0xe044f789111206 0x1d2c36f87770eb2 0x2fc419e868b0e3e) (w 0xd41a9842316e6 0x194c3e186470bf6 0xcf626f86490f52 0x1b145b9c9fb0d75))) (q (q (w 0x2a9c5b94bf18446 0x2dce26f86470bf6 0x1d141f481ef1199 0x1ae41e38127107a) (w 0x2dcc3a787330cfe 0x1e6450b82bf13b6 0x137c328861d0ca6 0x1b145538758919b)) (q (w 0x17ec19e8bf1119a 0xd4c15584df0c8e 0x17ec4d54035806a 0x137c466c647067b) (w 0x1bb45f8c3c716e7 0xd601a86f717e7 0x18e25fac2210ddd 0x804246809d162e))))) (q (q (q (q (w 0x144c42b84eb112a 0x199c126810312fe 0x1e644ed87c30c8e 0x70242bc4df0ca6) (w 0x8fc10a81a502de 0x7dc0fc87c697ef 0x5bc3db8a810412 0x24541c583790f8f)) (q (w 0x7bc03a8bf70ed2 0x108c06888571252 0x1f0c34187170e76 0x276c32487a90b16) (w 0x3ac26f86530f32 0x93432a834a90af 0x215c41e825903de 0x108c1ab875b0556))) (q (q (w 0xcbc32385fb0d06 0x194c3cc86d713b6 0x2d9a1abc6ef09be 0x2fd41ab86bd015e) (w 0x137c32987c30dae 0x187a1abc76b0dde 0x3fc0f4816f08ca 0x187e11f83b50a0a)) (q (w 0x5dc13a841f0ec9 0x1fc0d182bd02c6 0x119449481ef0076 0x1da42728b7712fe) (w 0x1a0c39d81150c3e 0x164c2c586470cce 0x19442b686490f52 0x1e644ed87290886)))) (q (q (q (w 0x3ac3b584df0ca6 0x1ca436b80d111a2 0x26444a403b8172 0x2c5c25c461f83f2) (w 0x464092854290af 0x2fde0f7896497eb 0x2fe65fa883d04b2 0x2fee35e861f10ae)) (q (w 0xd4c11089db0076 0x1e643e183570ea2 0x1a0c36b84df0ca6 0x1bbc3b5873b0e2e) (w 0x27ec3814035806a 0x123201dc6470bf6 0x183c31f8397059a 0xd5e1c188f4859b))) (q (q (w 0x1c0a2a8c5510c8d 0x191c2fd860f93f2 0x1c14386863f89be 0x1d8201ac03517fb) (w 0x2b7401a4bff878e 0x8f44b3820e9803 0x30160f482569807 0x1f62603c1e904b9)) (q (w 0x2f8c4f44c0981be 0x1b0a605c597122a 0x2a044ef49c7938e 0x24541c4838506ea) (w 0x1c46058353138e 0x285c4ed819100de 0x23c24e3c20f043e 0x1b7435584e50456)))))) (q (q (q (q (q (w 0x302406680df138e 0x19242fd87990f52 0x300401a86470ca6 0x271e0938a4691e3) (w 0x301a478c8f110e9 0x37c523c20f043e 0x194c3cc86c5024e 0x23c436f876310fa)) (q (w 0x1512478cc01006a 0x301c2f18119024a 0x302e1158a6b1502 0x13d44ed8c0d85d6) (w 0x1da4272822b09e6 0x19243cc87a90fb2 0x1a0c38b873b0ca6 0x21d43b5803501be))) (q (q (w 0x23c43b586d70d7a 0x183c38648f19802 0x191c2fd88f10e0a 0x300621f84da8c1f) (w 0x300438380df0fbd 0xd447886c90c1e 0x37e1108c04806b 0x183e23e844d0835)) (q (w 0x2c4176897d146d 0x8240e0812f0992 0x7a460387b716ca 0x2582478c22102de) (w 0x37c3764c0f8902 0x304e0f6825c9823 0x5e11f80170dd5 0x1e642fd89fb1821)))) (q (q (q (w 0x305626f86470ca6 0x25845b2c22116c9 0x2ed410a80e7034a 0x14142328a8d08f2) (w 0x194c2c583b5047e 0x1aec553874e982f 0xbc1a64c198dda 0x96442b8bf69837)) (q (w 0x49c111861f1196 0x1a0439b87150d76 0x194c3e187990dda 0xa843594c1d89c6) (w 0x1b0453d86b2983f 0x308e21d8b789843 0x24a2612c3b715f5 0x9340d1807780ee))) (q (q (w 0x37c0b78c0713b6 0x2fe2613c22103d2 0x88c30f885713b6 0x6944784bf98d7a) (w 0x3054126824b042a 0x199c075823f002e 0x162c3e187990c8e 0x305c05988750ca6)) (q (w 0x5e43a86470bf6 0x10ec1e388cd09c5 0xd400b86f30dda 0xf1c4668874802f) (w 0x5e00b86d5119b 0x23c632985931845 0x1b7c3ba8c1589be 0xd400b86f7182f))))) (q (q (q (q (w 0x308e5f88c18802f 0xd4c1dc8bf11839 0x308e01a80171846 0x1b3432382a114ed) (w 0xafc1e3835310ea 0x308c36d86c70daa 0xd3215fc017006a 0x215c15085430792)) (q (w 0xd4c2fd87c30e62 0x191c32981ef03ce 0x187c26f88cb0eb2 0x1b1421d8223154e) (w 0x1d2c36f87750ec6 0xafc37b868b0e3e 0x309a00bc035002e 0x1a0c39d80d101d6))) (q (q (w 0xafe36b87670876 0x21d432985930f32 0x194c3cc87c317f2 0x1c5c34186d710ea) (w 0x5c377876b0e76 0x11f42824017806a 0x3d609b80f4869b 0x1c041a98a7b0df5)) (q (w 0x5e00b8bfc97f3 0x301a5fec22517c5 0x165a531ca8114c6 0x137c32385fb17fa) (w 0x2244173830c9847 0x13a42d784f9013a 0x2cf421d84c909ce 0x1dd43b189ef0702)))) (q (q (q (w 0x1c7c3a588ef0eee 0x191c2fd80b31846 0xc3626f86490f52 0x191c2fd89f90e9d) (w 0xf1c53d4c2989be 0xdd41c28a629857 0x1c52617c63b185b 0x2e22618c27115ce)) (q (w 0x30c432487a9185e 0x285c4ed86470bf6 0x2fac26f86530f32 0x30be15084d69713) (w 0x1c8203dc07b0345 0xc1c3a187370b12 0x30a41a983b91712 0x162601a8017061a))) (q (q (w 0x162434083c71835 0x162626f86470bf6 0x1cc2390c1d30855 0x1d8c3ac8353141a) (w 0xd418685890eea 0x5c26f86470bf6 0x1b5461586cc861b 0x1b745f186d306a6)) (q (w 0xc3436f86db17ce 0xd426f86470bf6 0x94c1f3430d802e 0x2ba437645899212) (w 0xc3618686f710ea 0x164c3cc82bf0ed5 0x2b7c5fd84df0ca6 0x194c33387990f86)))))))) (q (q (q (q (q (q (q (w 0x89427284df0c8e 0x1c5c34186d70ed2 0x1bbc3b587670e76 0xafe00b8035061a) (w 0xf8c4bf807f0261 0x2fe2186cb2b07ce 0x1c0c1e3830d0702 0x1c2433b86fd01a2)) (q (w 0x199c30e870b09ca 0x137c32386510bf6 0x1c34382870b16fe 0xd400b82bf0dc2) (w 0x5860ed8160802f 0xe042c441db842a 0x11e45d342bf961a 0xe3c3df430d967e))) (q (q (w 0x1efe11386ba8b13 0x1d82574cc09002d 0x2f8c3b04b898452 0x2ba64668ae91712) (w 0x83c05f82270d71 0x10ec2554b89843e 0x1f6c35c4bf98eaa 0x2fc5fc4bfb85a2)) (q (w 0x245450b8c2c97f3 0x2fc56f820f043e 0x1c543af874f09ca 0x1ea43b086810e6e) (w 0x194c32486670f32 0x2ba460488750c8e 0x1ae2615c035002e 0x87c3ab822b1462)))) (q (q (q (w 0x1e8a616c21f119e 0xdd43fa81ef025e 0x2b9448a8489070a 0x1d543ab87330876) (w 0xdd407e87f49867 0x24541508489070a 0x1b0435a86b315ca 0x301a61ac3c70d86)) (q (w 0x8ec61a8c37824e 0xd4c05f83b9041e 0x30b44ed8a171866 0x1e642b68c311836) (w 0x194c32885fb0cce 0x30ac1e388750c8e 0x5c01a8ae91812 0x30ce56e86aa9857))) (q (q (w 0x1aaa61ac1271595 0x8f411d86dd10b6 0x1b5410783c7043e 0x5c57486d3017e) (w 0x2b7435e485b9856 0x1af2574c7690456 0x1ea431d838f1462 0x18ec1c786bd0476)) (q (w 0x1da432487a915d2 0x1d9c21d84e31812 0x30ae1c88c0a95d3 0x83c35e821f0c76) (w 0x2ba43a880bf15ba 0x30243b484e515be 0x192433387990f52 0x10ec27186470ca6))))) (q (q (q (q (w 0x1cec01a8767002e 0x216c36b86830e2e 0x2ba63e5876490b7 0x1b2421d803b09b5) (w 0xd442d87050e12 0xcdc0488a468077 0xb4436281270706 0x291e11d81da90b7)) (q (w 0x9740e681ef12b5 0x49c11587b90f4e 0x216c3bb8a470d8a 0x1e6434580170ec6) (w 0x187432487950ca6 0x1c343b584e30ca2 0xec3ba86df0876 0x12ac3624a47806a))) (q (q (w 0x256a604c21f05a2 0x232c3dc825903ce 0x1ddc56e86c5024e 0x87c15080fd1812) (w 0x2fc10787630e62 0x1874523875906a6 0x194c32887990ada 0x1a2c00b843b09c6)) (q (w 0x1dd436f870d0ed6 0x109a00bc0350076 0x137a01ac4c70a12 0x4dc5e9403b923e) (w 0x4de1158b0c81fb 0x1fd2284c2a10571 0x92c0408a33109a 0x213661787608f73)))) (q (q (q (w 0x199c3f182bf0d85 0xafe328861d0c8e 0x1e1248fc61d0ca1 0x794494495b8866) (w 0x291e12c825700fa 0x2f4e37682230d75 0x301a3c2c78509e9 0x5bc0cd4c098442)) (q (w 0x265a61dc1e91873 0xc441f54997878a 0x30fe08a8c08987b 0x203a620c1ef0a85) (w 0x2a7c42b4c43889a 0x1a2459d896502ea 0x7bc56387470e3a 0x2a7e093825904ba))) (q (q (w 0x7dc0fc802d1605 0x5bc3db81a30412 0x1c4c1108b0383d2 0x2cee06880eb0172) (w 0x974622c08107d1 0x285c24487f5025e 0x1e6430e8adf15ca 0x19441c283750cce)) (q (w 0x21f448a86470ca6 0x1ee2572c4e5078e 0x9641f487450ef2 0x199c3cc861d142e) (w 0x20f432386530ca2 0x1de609383c710fa 0x49c3dcc227180d 0x31264a084e2988f)))))) (q (q (q (q (q (w 0x211a625c2e70b89 0x7a451c4c4d889a 0x10ec61f80e10062 0x21d432985930f32) (w 0x21d432385fb0f5e 0x1c4c3bc47af802e 0x2a9c60c87330cfe 0x28e611180eb03f6)) (q (w 0x2a1c60cc3c70aa1 0x1f6436386ed189f 0x308c61447af8f5e 0x1d845ec8be29847) (w 0x137c32385fb13f2 0x30b45724c2997e6 0x19fc389874f0eae 0x30a4628c6eb0e66))) (q (q (w 0x2d9a614c7af1846 0x1f0c0488c538442 0x1b5262ac8750ca6 0x191c2fd8c5513f2) (w 0x27e43764c5590ea 0x191c2fd8c5518af 0x30da62acc2910ea 0x1e644fc86bb0f7e)) (q (w 0x1efe32386530bf6 0x3166168843b09ba 0x316436a82ff0d55 0x30a40488c5505a2) (w 0x28e459d86b898ab 0x2fe251cc6d30876 0x1bac1688bfb1712 0x194c3e185931472)))) (q (q (q (w 0x3154369843b09c6 0x2f8a51cc4231852 0x2cee3b086bb0456 0x137459d83c7057d) (w 0x4dc3554b3b8876 0x2dc59d86d50dba 0x30a46118c5117e6 0x119454741379472)) (q (w 0xd3428282750eba 0x28e611f8a6d076a 0x1de635582230ef1 0x1d8437682251605) (w 0x1f0c21d832f01a2 0x30c407586530b26 0x27e454386470bf6 0x27e654386470bf6))) (q (q (w 0x29b636186b515c9 0x1f0c3cc8ad3153e 0x2a1c32487a90ca6 0x1ab41158ae4953f) (w 0x306c54f86f50dce 0x10ec6188c1d078e 0x27e454386470bf6 0x1d8456386ba93f3)) (q (w 0x306c61b8a6c953f 0x1ea46188a9f078e 0x194c32485fb0f32 0x29b621d84e30c8e) (w 0x199459dc799180d 0x2b7410f8a6c9713 0x2b924fcc9f9041e 0x19cc36586cf17ce))))) (q (q (q (q (w 0x30d43554a6d8dba 0x29b41078add043e 0x1b5436e83c709ca 0x1ebe09b87af13f2) (w 0x27e6147844d0581 0x29b6200843713fd 0x1aec5e9812710b1 0x138a572c6d50dda)) (q (w 0x313c57245518aa2 0x24409b80bf0172 0x1de43634bd38f5e 0x2f4c36786cb0ce6) (w 0x2fc05c809115ca 0x2a1a09bc1370f5e 0x4dc31f47798f06 0x9645fb825c826f))) (q (q (w 0x2a5a3c1c9db17ea 0x1e0c3d7c85703f2 0x164c61388578446 0x2a1c32987990f86) (w 0x1a0c38b873b01a2 0x303431d4a978876 0x2b7435e8bd90f0e 0x199c3cc87a915be)) (q (w 0x137432386530c92 0x1bbc3ec876909ca 0x1a0c38b873b152e 0x2c4a572c6d70876) (w 0xd34282876508ca 0xdc41c78769047a 0x1af43a8875b118e 0x2a5c37780b7017e)))) (q (q (q (w 0x2b9404886d70876 0x2d4209bc1370e0a 0x3024126824b025e 0x1d7254bcc110442) (w 0x28e41da843f069a 0x39407a4a39847e 0xdd41758a6281eb 0x2ddc31d8a1713b6)) (q (w 0x1a0438a8761044a 0x1ea432987990e6e 0x2a5c3a74a638c92 0x5c53186811472) (w 0x203432987c30f32 0x306435d86ed0c92 0x1c4c42b4a3989be 0x1f0c3cc87330cfe))) (q (q (w 0x194c3cc87b894c7 0x1bb2572c127152f 0x2b9426f4b1390fa 0x1aea51cca3915cb) (w 0x2a7a5a8cc1915ba 0x2f4e07587610456 0xf1c15f8c2d180d 0x2d44075812717a6)) (q (w 0x194c32487990f52 0x2e2454f42bf8fb2 0x87c43f812710fa 0x1f6415f820f15ba) (w 0x4bc41e42bf9472 0x2fc436a4a9f83de 0x8ec35542bf857e 0x2e2632984dc96a3))))))) (q (q (q (q (q (q (w 0x2c625e7c18f179d 0x21f43af4bd3817a 0x2dc3df887497e3 0x1aaa3dfc2bf1472) (w 0x1b6c15f8aa7179e 0x28e63df86c7026e 0xafc51c8bd30da5 0x28e63df81370db6)) (q (w 0x1aac36982ff0da9 0x1efc51c80b7017e 0x215a15fc2bf0122 0xcb23dfc7990f86) (w 0x57c10d8a3986de 0x86e601823d041a 0x2e4215fc2bf0c7d 0x23ac1a6463f873e))) (q (q (w 0x1a0c39d8c270c12 0x1af411f87050dae 0x1e643e1859310ae 0x1c5c39d80d10ca6) (w 0x1bbc38286d70d06 0x1822475c2bf10ea 0xed411f8c27069a 0x1f0c2c988570d7a)) (q (w 0x1cec06886530f32 0x1c1436b86830e2e 0x182458087289723 0x2e4426e84310886) (w 0xafc37786d711d6 0x1f0c3d487c691d7 0x194c32483790716 0x1cec5c8c875122a)))) (q (q (q (w 0x2f3e11286830e2e 0x110c3048a4f0e51 0x215c31d8371184e 0x1e643e185930f52) (w 0x1cec06886530c92 0x89436b86830e2e 0x2fce19582dc97a7 0x2fe6423897508ee)) (q (w 0x10c422186090e52 0x2f3c3a88bd309ba 0x5c37788eb0ed2 0x1c1436b81370ece) (w 0x8ac4fb4137857e 0x1da456e86bd11d7 0x1af25e7c7510436 0x2b744ed863b1856))) (q (q (w 0x194c32487990f52 0x87c34187170e76 0x18225e9c0bf041e 0x1da45e984dd0f96) (w 0x2f3c05f82110fb6 0xafc36b8705026e 0xafe22f82dc826f 0x86a5e7c32b12dd)) (q (w 0x131c3cf421b8fb6 0x29dc323479f8992 0x29de21c82a109b6 0xae42b4c5690c9d) (w 0x2fee57a864697a7 0x305c3864c0389be 0x110c5bc4c0d826e 0x88454f8ba896f3))))) (q (q (q (q (w 0x1a2c0688bef0556 0x194c2c987c30e3e 0x1c343b586df09be 0xb0c3984ba9826e) (w 0x7a40d04bef8622 0xa7c1568bee9823 0x38408a834b07d6 0x110c60842ad84ea)) (q (w 0x2fbe26f86530b26 0x11bc23984e90bb1 0x8a427c84f51502 0x1ea43a5871f17de) (w 0x23741c085af003a 0x194c3cc885b0eee 0xc426f86490f2a 0x23742d78091055a))) (q (q (w 0x1d8c42d87770702 0x1e5430e8ba90dee 0x192432885fb0f32 0x1b7c26f86470ca6) (w 0x4dc3b5870d002e 0x17660be8208855b 0xab609b82ad0eb1 0x216e0fb81f91481)) (q (w 0x2c0a46ec8f1150d 0xcbc38f80d11786 0x15ba478c0eb0e1a 0x9f4520c1f703f2) (w 0x110c4784b038412 0x194c2c987c30e62 0x23c609b82ad09be 0xed423284f90eed)))) (q (q (q (w 0x1124527884706e2 0x7e400e8c4a9753 0x824208840f03ee 0x10fc0bb8a9b1122) (w 0x23c41558ba90ee2 0x1f0c40687a91786 0x5c26f86530c92 0x4dc156832f0d16)) (q (w 0x49c1118be0802f 0x5c36248918ed6 0x1b7c3868c0d1122 0x5e09b86f7026e) (w 0x2dea255c21f0955 0x1dc4423897508ee 0x10c4221843f0e62 0x1dac56e86c50956))) (q (q (w 0x1b7c00b80bf041e 0x5e15681370e1a 0x104209bc2791025 0x1f462242ad8502) (w 0x224623c89788957 0x28f2478c2eb0829 0x8fc1a64b7b83d2 0xa6a5e1c70b1753)) (q (w 0x89c4684027804e 0x2e6e08e8b9a8537 0x2fbe0f4822704ad 0x2ee2606c22311c9) (w 0x5e41564bb9873e 0xdc41c08bc282f3 0x2f0e23c89b4855b 0x140459f84ff0746)))))) (q (q (q (q (q (w 0x305e04e83369823 0x297260cc3a31361 0x8ac12c4c1d873e 0x13944bd4c23824e) (w 0x8843db4c278e3a 0x30ae23c82dc9853 0x30b62f2816b0401 0x30d6093822704b1)) (q (w 0x30de18383050a25 0xfaa50ac0b11429 0x6dc0774c458102 0x12e42b3857d01c6) (w 0x38e1f58aa10102 0x158c2a18a990971 0x15f62408c2a8acf 0x1f0c12e87af1881))) (q (q (w 0x1f2c4404a998f32 0x313e0c2820a9883 0x3146560800b0176 0x3156329854f13e1) (w 0x278455e809d0d39 0x2cdc20a840f003a 0x19ba62cc43f02ee 0x23c24f8c67f13e2)) (q (w 0x145434a48f185ca 0xa1262dc26f0e26 0x17941004c5d8b46 0x2a7c4ed8543162e) (w 0x194c3cc8a170f86 0x317e058868f09be 0x8844618c170152 0x27c4328861d0602)))) (q (q (q (w 0x1e5462d86530a9e 0x305e00b84df0c92 0x2a840408a8314b5 0x26dc41e83eb0496) (w 0x1f0c60b869d025a 0xc043cc8221142e 0x153c4f886510c3a 0x19243ca8c5b0ca6)) (q (w 0x317a541c01709be 0x1f0c100820903f2 0x5c26f86990ca6 0x5c11f834d126a) (w 0x315426f493586e2 0x305c49a868c982f 0x36249ac017154e 0x4b452d896500f2))) (q (q (w 0x8fc1a68ba294b7 0x1e40098a569747 0x225406d81f70027 0x296c5d186b90142) (w 0x4b44db883d0496 0xdc449a869d0e66 0x316c1108a171506 0x1f0c2a7879513e2)) (q (w 0x137c32986490f32 0x5f43b24935802e 0x27c61b8823f069a 0x20f406d807912c9) (w 0x17944f888a304b2 0x8244618515003e 0x153c3ca8221112a 0x194c32487990f86))))) (q (q (q (q (w 0x1a0c3a880a909be 0x24d4350873b0e2e 0x153c45c4935802e 0x1da44f8c4df0ca6) (w 0x5c41582250152 0x2ff4353482b926a 0x2a042ee4a83982e 0x82428a801f0bca)) (q (w 0x19243e187950f52 0x137c1bc838b0ca6 0x2a428ac895109e 0x1cec38b86830ed2) (w 0x5c4158a830d42 0x6e452d482b926a 0x153c3d489b716ee 0x194c32487990f86))) (q (q (w 0x1d5c0968875107a 0x19fc3898733177e 0x24d4415869d0ea2 0x39c5da4733802e) (w 0x16f42bb88b89057 0x296e2fd80b2926b 0x962541c27f0669 0x24d609680a9126a)) (q (w 0x2cba5d1c8790bad 0xdc446d4b2f8746 0x21e417a880297fb 0x304611f8c1085eb) (w 0x29a2019c03301b5 0x2a045b74c179502 0x315614085e496df 0x1dea62fc16f0d91)))) (q (q (q (w 0x120c282477b8056 0x14f423485dc98c3 0x10fc26581f702f2 0x1c1c1028abd18b2) (w 0xdcc15687c3101a 0x24cc329864906fe 0x19dc37c86fd09be 0x1c1438086930152)) (q (w 0x17c2156c0170e66 0x1aba2f8c0a90706 0x1c0434985f1055a 0x1b2439980170e0a) (w 0xab63998c5f0e66 0x151432085ed1709 0x2cfc1b482be8be3 0x8f456c84ff0a02))) (q (q (w 0xda61e3869e857f 0x190611e86ff0fb1 0x1bfe00b82ad0d22 0x1bb2399c15d0419) (w 0x117c1874ad9878e 0x2e1600b8aec861f 0x1ab405182ff0dd9 0xab43778b85047e)) (q (w 0x7a435542ff8dfe 0x2e1605180d48dff 0xadc15e84390549 0x31660078a36856f) (w 0xbfa62fc0eb0191 0xbfe17f823d0ff2 0x484631c54f1709 0xedc6304c658ca6)))))))))) (q (q (q (q (q (q (q (q (q (w 0x284e509820c98c3 0x12ea5aec23d16b9 0x8a43d64c3d987a 0x110c0d14c6789ca) (w 0x2c3434f4c69807a 0x1bd456c8a7298d7 0x185c2fd8c5698db 0x315e00b869118da)) (q (w 0x31b611d82d7041d 0x5c353822918d5 0x29c0194c6b85fe 0xcbc6338c6a8067) (w 0x22e2633c50704a2 0x1ea431d8bd90122 0xe0431086190a9e 0x11ac0d381c88c43))) (q (q (w 0x10c189865d18b2 0x36405180a714de 0x25942b185571172 0x29fc4ca89cb03d2) (w 0x1e642a7858b0be6 0x8a427a86650cbe 0x2624126824b09ca 0x29cc1c0812d07d6)) (q (w 0x13d43d589d2834f 0xf1c0d386d50452 0xbfc62b862114e6 0x319c1c084e5055a) (w 0x31ac2838251065e 0x69e2838251065e 0x83c310cac10c69 0x4b45ff83e68cbb)))) (q (q (q (w 0x28c1c188b9140a 0x5c3538c6d0d86 0xab417f8c57034e 0x69e2838251065e) (w 0x834048821f1275 0x58c1c084e50422 0x65406c47ab834e 0x1e642a78a7f032b)) (q (w 0x4b41c0863b0cca 0x69c36384ef17d6 0xcbc15687ab0d22 0x1eae1288507002e) (w 0x16f407881b704b9 0x22e42ba85770afe 0x1a9c45186c30706 0x24410f823d0476))) (q (q (w 0x5c0b18211041a 0x1eac0d3850704a2 0x1eae31a86c28aff 0x2ca44b281650a79) (w 0x19d40d389f1012e 0x153c01986e70dc6 0x1a4426f8653025a 0xcbc156857f002e)) (q (w 0x96a4f8c50704a2 0x4b40d389f1032a 0x137c329854f0f32 0xcbc156857f0d22) (w 0x1b1c1288507002e 0x141c128832f055a 0xe3c3f841958afe 0x8ec35e88a303d2))))) (q (q (q (q (w 0x1da427287f9043e 0x1bbc00b86a105fe 0x94419782ad032a 0x60c20d41a78a0e) (w 0xbfe094856284b7 0x6560ca81a70dad 0x69e200843712bd 0x206c237862710c1)) (q (w 0x189e11e86dc8aff 0x1fc64b3815f0429 0x24be0d882db125d 0xa842858a8509b5) (w 0x13d2285ca770872 0x1f2c53a49f186f2 0x1ef611587bc940b 0xcca539c23d09fd))) (q (q (w 0x2a161c68a7584fe 0x2c6e3e58b1b0421 0x13f2490c3551241 0xbdc14e4b298756) (w 0x2ffe1268928853b 0x223a62bc23b0fb9 0x1f0c4e986331342 0x319e00f85e49343)) (q (w 0x4a44e980370c25 0x26863cc89a08c27 0x19a24e1c11b1385 0xc1e1818307060a) (w 0x1cda022c0450119 0xebc41b408d860e 0xe6c11386b6860f 0x13fc2808b3f08f6)))) (q (q (q (w 0x31b61cd86b698d7 0x2cfc23c839b05b9 0x31be11e84ff0a02 0x31ae10f830718d5) (w 0x1da17fc11b05fd 0x31c60d08077805a 0x227a639c7cb0835 0x5cc2c84c758146)) (q (w 0x31e632984de98ef 0x13ae27584ed0c19 0x95c1e781cf16dd 0x199c3cc89090a1e) (w 0x139426f86470ca6 0x183631d83790716 0x183412b81cf07a1 0x194c3cc819507be))) (q (q (w 0x199c28786490f52 0x2e121e8c4e50c8e 0x484606460d8242 0x83c3f8820c970b) (w 0x3036092825c8fe3 0xd2c0d082af0081 0x17ec05680ed0b5e 0x137432985930c8e)) (q (w 0x5ec30242af8aae 0x824126824b02de 0x1f0c10181f903ee 0x80a63dc223015e) (w 0x31fe04e8c7d83f2 0x2c52013c2f9004d 0x845534b1588fa 0x2d6e1158b5a9903)))))) (q (q (q (q (q (w 0x195246bc4d911ad 0x136453d4655805e 0x2cbe11f8b2e9907 0x2db2490c1511241) (w 0x130401a4b6d89a2 0x2f8e2678be2806b 0x2252608c9a31821 0x136457a48958042)) (q (w 0x20961118824990b 0x278242cc22110b1 0x8c42c4427384e6 0x187e010861e93c3) (w 0x31ba039c07318b1 0x8447b4c598a5a 0x2dae2698b6a91ef 0x13aa5c2c0211709))) (q (q (w 0x88c54c44eb89ca 0x2dbe1148b6e9533 0x38a180c3010be1 0x14bc58440e3839a) (w 0x1ce01680728be3 0x2e02557c22f155d 0xe3c47a4b09887a 0x2dbe0f28b6e990f)) (q (w 0x1aaa3e3c22f0f8d 0x9fc2d74c8985a2 0x32365e382c29917 0x2a632cc6509bd) (w 0x18140128c8f82b2 0x324608a811b01fe 0x1a8a44ec89d09bd 0x203411d8a6d0cba)))) (q (q (q (w 0x19243d487bd0d1a 0x1a9c3478a8709ca 0x32564a1872e9927 0x1b0a64bc02f0851) (w 0x326e2728c9995ba 0x10941e082a11929 0x1fd420384890a1a 0x260419b837106f6)) (q (w 0x4540928761055e 0x7a45f787b9049a 0x1e64316843b032a 0x199c4be87950ca6) (w 0x1ef4344871d0c8e 0x133c54386490f52 0x25f43de86890f06 0x19243d486470cce))) (q (q (w 0x2a1c329879913b6 0xabc19b4c95899e 0x4945198761071a 0x7a45f787b9049a) (w 0x309c64b87470f06 0x325426484c709ca 0x1e54323862d0876 0x194c3cc89db0c92)) (q (w 0x31c2613c4cf150e 0x7a45bd8c07049a 0x6541ef8add0d86 0x68a638c4cf13b6) (w 0x25f46384c9580ee 0x1e642c986470cce 0x309c64d84cf0ca6 0x3262613ca870876))))) (q (q (q (q (w 0x1eac1074c718452 0x326610f8ac10452 0x309e613822718e1 0x1b62638c8eb0db9) (w 0x31c46194c9b95ae 0x1caa613cc93184e 0x2e32619c4390866 0x1a8a5c6c4cf087e)) (q (w 0x23ac3468b8d18ae 0x66a638c6a70d1e 0x276c1268c9380ee 0x8a40f48b7b180e) (w 0x31e464ec5930f32 0x8ec1058163193f 0x2e3439f86bf016e 0x23ac267819507be))) (q (q (w 0x66442e4b8d98e2 0x192464e87a902c6 0x1ad4360887f0ca6 0x23ac5c68c9915ba) (w 0x31c4267819507be 0x2e360b989dc8333 0x137464cc6530b26 0x842650c43f193b)) (q (w 0x1dba651c0bb030a 0x1dcc2678b1b1942 0x326a0cccc710332 0x19765a886ab0cba) (w 0x28d258dc23b103d 0x7a45ab4a35818a 0x31c631688d696af 0x972652c16b0f21)))) (q (q (q (w 0x1e642c987bf192a 0x2b0a64ac24b049a 0x111c45f8419031e 0x32a605e8344994f) (w 0x32a2606c1ef1819 0x14b443c4ca9852e 0x2f605e88d49957 0x2ac246acca90015)) (q (w 0xd841a34ab188de 0x1aac5a8881e995b 0x8340638b10903f 0x2544ab40c7841e) (w 0xab24abcb1f162e 0x8944ab4b118042 0x2c5e23f841892af 0xc62657c32b1629))) (q (q (w 0x301a2b0c5610bce 0x5f45584cb18452 0x32d611d87fc9967 0x32de239846b0bc5) (w 0x177a65cc097000d 0x217431d8a8105d6 0x32f61ba8cb69977 0x18ec175836113cd)) (q (w 0x43c5da49e790ba 0x11e41cf8960821f 0x32fe59f84ff0a02 0x1bca660c4811369) (w 0x14b41834cc382de 0x2f761e08bdc998b 0x331e4fc8c410551 0x1e8605187a104b1))))))) (q (q (q (q (q (q (w 0xc5a664c23d0a09 0x104a665c3e90e8a 0x28ac32344138996 0x333647586a69457) (w 0x1e1a667c23b0d75 0x3346272846f087a 0x19243d48ad70db9 0x133c613819909be)) (q (w 0x309c0cc86dc99a7 0x10f43664cd58eae 0xa8c1a54cd7887e 0x2a6c581820099b3) (w 0x133c32d881a9607 0x3376237878699b7 0x13942678cd3010e 0x334e66a822919aa))) (q (q (w 0x10fc64acc951711 0x1bd40be86dd03d2 0x336c3a3871d0d12 0x80266fc4cf07be) (w 0x337a42dc20910b6 0x334e6698beb19a6 0x32520cccc270331 0x1a145c84c27899e)) (q (w 0x89436c873f0e32 0x1d4c36c81990de2 0x1a725c8ccd30ede 0x141c1288017032a) (w 0x2e465c88c95899e 0x9e426e88410c91 0x1efc3474841887a 0x334e34c86950cde)))) (q (q (q (w 0x1a44662868d18f2 0x133c5c88c9518b2 0x3386057884099bf 0x1b1c671c4cf1939) (w 0x5dc3664ce599ae 0x339405788410412 0x335c26e86530f86 0x303a420c227099e)) (q (w 0x8fc5d08b23165a 0x3396356852d075e 0x9e42328ba10d65 0x5f41008a951572) (w 0x194c3e18c950a5a 0x335c26e8649101a 0x21046728221099e 0x2d546714841992a))) (q (q (w 0x1e5a671c21b0d8e 0xfbc10487978efa 0x133c67180af0446 0x309c2f28bf699c7) (w 0x11945d086ab0ce2 0x13241378ab912fa 0x8241008a950162 0x192433387c3101a)) (q (w 0xf7c26e86470ca6 0x14b441a4bf7899e 0x10fc1108bf6906b 0x14b41f788350d56) (w 0x86c4208ce319ca 0x210664a8b9119be 0x2c8c5d08b2d10cd 0x2fde29683af047e))))) (q (q (q (q (w 0x1afc36c87bf18f1 0x1c6439f86f117ee 0x86c26788410d0a 0x210664a8b9119be) (w 0x13743698a630ca5 0x86c37584cf010e 0x298e4208b910d3a 0x214c5968cc11741)) (q (w 0x2e9435c823f1646 0xf7c5c8884114c6 0x133c1e84841992a 0x894531c4df07a3) (w 0x66464d86dc965b 0x13725c8c4cf0cb6 0x2fac1e84bf796aa 0x1b9c33a86e317ee))) (q (q (w 0x133c4208b910dea 0x1b741128cda87a3 0x137c329879901be 0x2e46267884107a2) (w 0x1cfc3b78b2d07a1 0x21045c886850e32 0x6e409b43d1899e 0x13244bf473f9176)) (q (w 0x5f452382590402 0x1e643e18cd30442 0x137c32386530cce 0x1a643518c590d22) (w 0x210464a83df0cde 0x16ba45dc3d1099e 0x2cb613c88b301da 0x194c5c8c79917dd)))) (q (q (q (w 0x140423c8c6c97ef 0x87c613c4ff167e 0x31b629682d1180a 0x5cc20a84651741) (w 0x1ab441a86e504f2 0x1e6421f8bf718da 0x14b4324880d0ca6 0x1584056898c98db)) (q (w 0x15ac2ab82b5007e 0x10f439f81e517ea 0x19cc08c812504f2 0x20343ca83df165a) (w 0x322c519456b986e 0x144433986cb0daa 0x7941b883fd0782 0x1b3441983550642))) (q (q (w 0x45409281190ad6 0x133c113825704b2 0x199c324852d186e 0x15b432987990c8e) (w 0x1b1a2b5cc6d0ca2 0x15ae636856b1912 0x181239fc0af0f39 0x2c426481f712fe)) (q (w 0x5f40f282090402 0x95c12c807d18fe 0x15ac06f8221099e 0x194c33387990f86) (w 0x210464a84df0c8e 0x15ae45d83d1099e 0x1afc16880df0de1 0x137c32987991722)))))) (q (q (q (q (q (w 0x22ec2b586d9099e 0x1bd21e8c84107a2 0x2fdc26e456b8446 0x1d4c42084cf087e) (w 0x18161e886d307a2 0x1d4c4208b570ead 0xb44375479d87a2 0x1ae434e884101be)) (q (w 0x137432987990c0a 0xf443a984cf087e 0x18161e886d30f3a 0x84c04887b1083d) (w 0x1623cec1a302c6 0x22fc4b980ff030a 0x96c34b86a50c6a 0x1e7421884430876))) (q (q (w 0x24a4232837100e2 0x217431d811500ee 0x164c3ca87a9180e 0x137c32986490f32) (w 0x181464a83df0476 0x1a9c34c866f099e 0x92c1268ccd0d1a 0x5bc64f405983d2)) (q (w 0x32541ef80590d22 0x33343538699099e 0x17940b5888c80b3 0x5ec22b46358a7a) (w 0x166c03a86350006 0x97465b87f50bba 0x2dbc63f885d1502 0x1e643e1858b0f52)))) (q (q (q (w 0x194c32483790716 0x1d626784df122a 0x2c42cdc17b0411 0x1a3a420c6350f3b) (w 0x133c3538a6300b2 0x16634c86950cde 0x32ac346837111ed 0x14b415f8691060e)) (q (w 0x16602c8605192a 0x1a9a15fc39b1955 0x14b427f48bb8452 0x16410f88bb08fa) (w 0x175202cc605192a 0x24a42c286798cf2 0x7b40f2897f0266 0x1ea412b82591502))) (q (q (w 0xde41c586670f32 0x245432386530c92 0x139426784df11d6 0x7a46498c088b0b) (w 0x25ec365898503fe 0x92c1268c9507be 0x1e5432985930f32 0x191c333897d0c92)) (q (w 0x3022494c4cf09be 0x16c33985870266 0xf7c4948075196e 0x23ac125824d192a) (w 0x194c3cc891506f2 0x1394323866712fa 0x137c32487a910ba 0x10ec0d0405b899e))))) (q (q (q (q (w 0x1dc4a183c1124a 0x1ab40f48c07028e 0x9341ef86c70dc6 0x194c2c987990496) (w 0x137c323866712fa 0x66432e4587899e 0xde41b888eb0b0e 0x2a0427289150716)) (q (w 0x133c26f86490f52 0x16e02c8c9500b6 0x1614323866712f9 0x161e27284cf09be) (w 0x16e64a83df00b6 0x1ea403a865d0d8d 0x1614324824d0496 0x1b3c33986cb09be))) (q (q (w 0x1c3a03ac4cf07be 0x68c05987c70886 0x17ec3e185930f52 0x19241bc838b00ee) (w 0x245441e86470ca6 0x1394267808d09be 0x5bc125824d03d2 0x1b9422181a08b0b)) (q (w 0x194c03b85930332 0x133c04684df107a 0x92c12681e909ca 0xf7c02d80750b0a) (w 0x32541ef8587192a 0x30e437a405b91d6 0x95c1268cd500ee 0x194c3cc859313b6)))) (q (q (q (w 0x32541ef84df107a 0x1b740f48747099e 0x335437a407580b6 0x137c03a86530f7e) (w 0x1a2438e8747099e 0x1aaa02dc05b0dba 0x16c64a852d060e 0x30144ed8bfe80eb)) (q (w 0x7d43cc8c0700e2 0x19c443f81d90ca6 0x113425a84bf0d6a 0x11f42968321106a) (w 0x181464a83df04a2 0x1c603a805b00b2 0x14b4302847d1741 0x3392046c05b192a))) (q (q (w 0x1dc10d81a302de 0x164c4ed8257049a 0x110c46886530f32 0x23435a86b310fe) (w 0x16464a83df03d2 0x1c6038807500b6 0xdc411e88f70d8d 0x14b423e8cab09fe)) (q (w 0x1c402d8605192a 0x19c1ee892080eb 0x12fc25a81d903ea 0x14b415f8321089a) (w 0x181402c805b08fa 0x1de1288507192a 0x231a046ca290835 0xa6c3c186ed055e)))))))) (q (q (q (q (q (q (q (w 0x1b94373867503d2 0x194c3cc8c0d11ee 0xdc41dc823d09ba 0x133c65582f509fe) (w 0x11f403b807500e2 0x3254302805b0a5a 0x1c611486dc80b7 0x133c0ca852d18d5)) (q (w 0x96c3d587fc80eb 0x2c8c58a4077889a 0x261a03bc6c300ee 0x7a403b872f0886) (w 0x137c32985930452 0x18342678075043e 0x133c26f86530a9e 0x1d45f5807500e2))) (q (q (w 0x666115856a80eb 0x2d020eccb2312c1 0xabe26f86530a9e 0x5cc267843f0e81) (w 0x15ae21f8c76857f 0x1dbc15fc2bf0db9 0x1d603a82290b0b 0x1d42678cc50329)) (q (w 0x161c2968c268b0f 0x87c267819500ea 0x137c329854f0c1a 0x31640ca4075899e) (w 0x1d459d4587899e 0x133c26f86530242 0x197463d86c68cbb 0x96412e80db00f2)))) (q (q (q (w 0x153c3cc81210146 0x1d426784df0ca6 0x5bc447465d8b0e 0x19c44d086ac8e83) (w 0x197418386b50d62 0x194c03a85870a5a 0x3014267819509be 0x133c26f86530f32)) (q (w 0x32ac1f7478380ea 0x1aac36383af111e 0x6542c3865d0f06 0x133c26f86530f86) (w 0x270c609458780ea 0x133c632465d92ca 0x1f1e13984108f07 0x16e406b80150509))) (q (q (w 0x153c4b589c30b92 0x27d442e47fd8496 0x1b7436786cb122a 0x9744ca8c0703da) (w 0x1ea4329854f0f32 0x1d426784df0c92 0x20d6125824d0b0e 0x71c0b284590351)) (q (w 0x15ac23a41a98396 0x35a0d4c1a908a6 0x14344c081a900e6 0x191c33384eb0c0e) (w 0x1e54329858b0a9e 0x171c26784df0c92 0x1dc3b740738b2a 0x684634843f0e5e))))) (q (q (q (q (w 0x1cc0698a6f02ca 0x1c7436e82ff0476 0x6541ef86890d86 0x1d426f86530b26) (w 0x9343c184cf0b0e 0x20d412a81290496 0x58c0cd8c9080e7 0x25c05380d30426)) (q (w 0x277c4e4823b0122 0x2a041b883790716 0x164c2a78073122a 0x19243d487950ca6) (w 0x1e0c03a84cf09be 0x954094824b049a 0x13943a34073906a 0x161c039807792fa))) (q (q (w 0x133c26f86470cce 0x6a6633888e80e7 0x270c12e807911c5 0x7dc00f81a914ae) (w 0x2a444786330672 0x1e6434486f50e3a 0x1e54329854f0f86 0x161c03b80750c92)) (q (w 0x133c26f86470cce 0x6a43fe86c6838f 0x2aec22a8339099a 0x26144b589c91386) (w 0x1e54329854f0f86 0x191c333858700ee 0x19243d4885d09ca 0xe2c1bc84cf09be)))) (q (q (q (w 0x92c0e38075122a 0x32da0e5c129049a 0x2a433a86e30a8a 0x1dc41a81290396) (w 0x217432386670b0e 0x133c26f86490f52 0x71c03a891506f2 0x1ce126824b00e6)) (q (w 0x8ec0f48c910425 0x277c0488097014e 0xe2c0e784531392 0x2174287837106f2) (w 0x1e542a784e5122a 0x161c03b86490f52 0x95c03e86470cce 0x1cc12c811b0242))) (q (q (w 0x133c26f86530f32 0x7a436e41cb80ea 0x95c2c381cb04ab 0x137c329879900e6) (w 0x2dba0e5c075099e 0x272405486750dc6 0xde41c581cf08a6 0x139448a885d0a1e)) (q (w 0x19243d487950a9e 0x191c333858700ee 0x96408d825700fa 0x137c329879900e6) (w 0x1de0e58075099e 0x72c03b81e5038d 0x1cc12b82590236 0x137c03a86530f32)))))) (q (q (q (q (q (w 0x13a44f84073899e 0x153c4ca888680eb 0x139c173854080ef 0x13d427c89051396) (w 0x1f63d480750f2a 0x1d4425815b0f21 0x13a41bc8362838f 0x33e06880ce8397)) (q (w 0xd8e1c780a311b5 0x93c44386790b61 0x69451d81c888a7 0x115602881c9842a) (w 0x146222cc5390ab2 0x77436f86d70a4e 0x1c542ee853d02b2 0x11d65408ccf042a))) (q (q (w 0x11d2266c4d316e5 0xe0403a8097014e 0x9ec22244758716 0xce423781b902b6) (w 0x130c26888e7011e 0x1e5432884df098a 0x227c2b985750af2 0x694318847501aa)) (q (w 0x1c5410a82cf0bc6 0xe2c5408075199e 0x1840828109099a 0x2a0403a838b08a6) (w 0x2cd400881c6811f 0x1e5413780d901aa 0x192448180610a9e 0x137c22986470ca6)))) (q (q (q (w 0x131c23981b90366 0x23c27a84f90982 0x1152047c0751502 0x116c24886370ab6) (w 0x56e10a81a508b2 0x6e40d9c5650f21 0x8540d2815b08d6 0xccc17481c882b7)) (q (w 0x1c540ad838b08e6 0x3540088091012e 0x41408481cb01b2 0x130426184d109a6) (w 0x137c443823b098a 0x17cc3e9899510fe 0x197c331854f0b16 0x7a404786590cca))) (q (q (w 0x352047c07303da 0x6ca082c99508ea 0x25c10a8715034a 0xcc47680d5032e) (w 0x21fc239823b020a 0x13d403a8a81132a 0x1ea42bb87d309e6 0x131426084c309a6)) (q (w 0x20f43d185bb0b7a 0x23e039808f04ba 0x177400a82b31315 0x11d438a80db0672) (w 0x32e204bca8100ea 0xa140e0884302ca 0x17742af85c900a2 0x2a0403a859d196e))))) (q (q (q (q (w 0x1304279846f08e6 0x23442dd87a9107a 0x9742de85770066 0x11cc23780970e2a) (w 0x1ea42bb84f309ea 0x16f426084d30f2a 0x97441e87a30b76 0x18c02f81cd03a2)) (q (w 0x13e2019c073011e 0x2f04538408f88e6 0x198c2a7861d132a 0x2b5428d40978cca) (w 0xce5058032820b 0x23a0adc4610361 0x304627408f8716 0x484667858e832f))) (q (q (w 0xf4c26641b38066 0x8ec35885d50c22 0x1d4540808f0b1e 0x134c26f86490f52) (w 0x46c09080730366 0xce1148033025a 0x146c0d9c36d0ff5 0x28e410b41c7842e)) (q (w 0xd1a0e5c23b0393 0x1cdc01dc4d30076 0x2b6c26085fc84f7 0x1ad411580a3071e) (w 0xc0c19787370396 0x1332019c033060a 0x29fa0e5c51b0782 0x1f42dd8619188a)))) (q (q (q (w 0x1cc443824f0b6a 0x2b3a03ec381025a 0x29fc41e85bb0f52 0x2df430d42b3825a) (w 0x42404b8a71159e 0xacc0e6807d00ba 0x1cda02ec12d00e6 0x18aa03ec303068e)) (q (w 0x10dc5368173160a 0xace0808a20812f 0x1e42174c9490659 0xcc37643d380ea) (w 0x146c1ec80ce886f 0x40406a40cf8a4e 0xace08482b2888b 0x2ce059884512d5))) (q (q (w 0x17203ec30500f9 0x19d437384ef17d6 0x17601980cf0dde 0x89405480210a29) (w 0x2bdc34187170e76 0x2d942cf888e88a7 0x2bdc3ad445582de 0x28b221bc0cf086e)) (q (w 0x216422a811b0252 0x70222ac0a900e6 0x16ac2a685a10032 0x32dc447855f0b5a) (w 0x2a4309816f08aa 0x894427838f06f2 0x184c44381cd03a2 0x1cec11280730033))))))) (q (q (q (q (q (q (w 0x2a415986830e2e 0x2bdc21b86d70042 0xf6a02ec0cf00ba 0x87421bc11106da) (w 0x11665918afa88ab 0x17422dc0730ec5 0x1d2c345801888c3 0xacc27788ef0e3e)) (q (w 0x2a412886df0042 0x1cc02e80330dee 0x56c10a401988c2 0x34433587608067) (w 0x1da202ec6ed0032 0xb72230c6c3075a 0x2eec28c893f092a 0x11d61238521151a))) (q (q (w 0x1542248c4811651 0x125c3b986dd0876 0x149c28d85190782 0x8ec01944c589a6) (w 0xf0400c86c30a3e 0x194c2a7860d099a 0x17400c86f510fa 0x13ae12388f28067)) (q (w 0xb7228ac36b0659 0x24fc59f84ff08ba 0x303a2a0c5190a02 0xebc29184fd08ba) (w 0x72a2a6c5191292 0xce02e80330a42 0x254a02ec0190ec1 0x2f7428d4559890e)))) (q (q (q (w 0x28c1c188c68acb 0x15ce55188e28ad7 0x194c0e6854f088a 0xabe01082ae8aeb) (w 0xe561ca83610999 0x93c0e6825d025a 0x26040d485b30c16 0x230c3e187950672)) (q (w 0x225455286530c92 0x1c74344807309be 0x2a400c80210566 0x3ac157805d0066) (w 0x15ca157c0330152 0x2dac32981cd0a9e 0x1d1c344807309be 0x8415981210032))) (q (q (w 0x2b4c361805d0152 0x640198251055e 0x2a942ba825c80bb 0x2a4010807309be) (w 0xace010889c855f 0x1aea2b9c0330152 0x3442b98121021e 0xc1401d405d80ba)) (q (w 0x2a405982af0606 0x2ae42bd410f8042 0x6a430583948aeb 0x1e5462d83391302) (w 0x194c32488c30f86 0x4b4129889509be 0x17405985730242 0x8400c832f01a2))))) (q (q (q (q (w 0x1062019c0330152 0xaba02ec2f70906 0xcc3a5868b025a 0xcc22d40b380e6) (w 0x1ddc059898e8353 0x2ce03980330032 0x1cc00c87d70eed 0x192443e42538066)) (q (w 0x14041b883370f2a 0x6401987770352 0x1b14059823f00e6 0x1bdc05480190eee) (w 0x66019807304a6 0x1bdc00c8121021d 0x6a4039803304a6 0xce11f84fe8033))) (q (q (w 0x2dba00ccb950031 0x95c059c08f00ea 0x16f2087c7990f52 0x96426081a996fa) (w 0x94e00c812d0f5a 0x96412b811b0165 0x194c32487990f52 0x1ac433886b510fe)) (q (w 0x1b0a059c0190476 0x2ce2c780b30476 0xabe2fd8a0f0dd9 0x1bba17bc5270a35) (w 0x2cc067825308a6 0x94e2628760819f 0x1bd412989350ed1 0x2ce00c80b3019e)))) (q (q (q (w 0x33e059852318dd 0x219a129c4750165 0x1e9443f439588f2 0x33c12984539146) (w 0x153405940cf8032 0x2ca129c0cf0d5a 0x159406786ad106e 0x4b412c85bf0c3a)) (q (w 0x33c00c82530dde 0x2a0a067c0b30a42 0xc1c059425386fe 0xdc45d1888e88b7) (w 0x21fc32988c30f86 0x116c06780a90166 0x116e11f8540819f 0x6406784530166))) (q (q (w 0x2392059c0b30a42 0x643d040cf8032 0x1b5a059c0b30242 0x28c41644538876) (w 0x15363e784e0898b 0x33a2b2c1df00dd 0x17ec5454573825a 0x161e1b583dc8aef)) (q (w 0x194c324811b021d 0x1a2c00c84df019e 0x1cc059871f0e96 0x1b12087c0b31116) (w 0x1dac4c7812109d6 0x2cc0398573019e 0x2cc08787770c96 0x263c18340cf80e6)))))) (q (q (q (q (q (w 0x1ddc00c8b850d8a 0x842b9876b021e 0x1cc05980cf0dee 0xcc43e34019972a) (w 0x13fa039c37f06e6 0x88435640b3861a 0x60454940cf844e 0x80c04a8634821f)) (q (w 0x17741ba87ee861b 0x8a44468b1f0992 0x17941864373825a 0x17742748a68861b) (w 0x17ec30a834689d7 0x163e52e8b168ae7 0x2c3a2cec0190da5 0x308435d459f8742))) (q (q (w 0x2541ba8ca48b5b 0x1d141f38373014a 0x221c0968109088a 0x1ea430e89b71502) (w 0x7943cc87c30a9e 0x194c324865103da 0x8a401084df107a 0x5ec58f4373825a)) (q (w 0x153446b4445861a 0x40406c454d89a2 0xa8421c84288b67 0x5cc36445b589a6) (w 0x11bc44945bf8e0e 0x20340398be48b8f 0x151c324809d0162 0x8413c843d09c2)))) (q (q (q (w 0x1f4c5ad84de8be7 0x17f62dd85bd0f52 0x265452489891781 0x194c328854f0c3a) (w 0x4b40e68389122a 0x8ac2fe8a7f03da 0xc1408480768c0f 0x13045ad89c70cca)) (q (w 0x4b40f6860709be 0x29fc0e68389122a 0x15ea03bc22b0bfa 0xe243c24607887a) (w 0x144c0e68a328c1b 0x239c26e45138a1a 0x184e3bf82088c23 0x25d44238477179d))) (q (q (w 0xf446946158df6 0x194c3e18aae8c33 0x206230dc6490f52 0x802318c6490f52) (w 0x197c3e186250826 0x104e237881b0cca 0x972319c4331061 0x177231bc127044e)) (q (w 0x198e54084f9070a 0x1a44335c1631015 0x1744346467982de 0x7a432987990c6e) (w 0x19e43498c9510aa 0xf7c347816f0d22 0x1a7233cc6a702c6 0x12e44b2405980b2))))) (q (q (q (q (w 0x266c41e867903da 0x133c111812716fe 0x194c3e187990d2e 0x1a54337869910ea) (w 0x2ae410046e78d42 0x1a8c2328679087a 0x1a9c11f834d0a0a 0x88432987c30d2e)) (q (w 0x1a8443a86e70d1a 0x24941f0825c8cf3 0x285c2678a8116de 0x1cde1ba838509ca) (w 0x191c3338679122a 0x19243d486530f32 0x19bc34c88750442 0x1a9a33cc6a10d2a))) (q (q (w 0x19e41b883b5122a 0x164373868d0442 0x49c468868e8cf3 0x1ea439b46e7844e) (w 0x194c32486670f32 0x245426784df0c8e 0x1a5433782290e6f 0x1d1e21186a10d32)) (q (w 0x16451a86e70d19 0x19e434886970d42 0x19e63a386a70846 0x1204373c47917e5) (w 0x1643c1c5050e97 0x49c1b483e68f43 0x1e841b883b50d1a 0x16443a86510c3a)))) (q (q (q (w 0x112442343698d42 0x18c427986a308ca 0x137c11486490f52 0x133c1b486a709ca) (w 0x1a9a1b4c0590cf2 0xda61b48747047a 0x276c32a8ae70d3d 0x1e641108a1714c2)) (q (w 0x21d432386530bf6 0xaac3508423099e 0x1a3c1b486910cf2 0x18c6086858686d3) (w 0x242428789e704ad 0x192433387990f52 0x139426786470ca6 0x2442658a4a8cf3))) (q (q (w 0x76a3a3c2090402 0x17242f547a18846 0x139c23384f08f4b 0x1eb611d86ae88cf) (w 0x18623e7cb110e19 0x3064357461982de 0x17a418b83e48faf 0x30c14b834487cb)) (q (w 0x1e7c26588de8187 0x8fc35745e98f36 0x1e6e10f82090142 0x12463c784910dcd) (w 0x1b2438488c90e0d 0x1e3e2918afe8dcf 0x1f0c3cfc2210bb1 0x1bb23f7c4dd0ca6))))))))) (q (q (q (q (q (q (q (q (w 0xb723fdc02109a6 0x5c43c842898512 0x84270416582ca 0x23c03a85dc82e3) (w 0x18d432d87fd9502 0x1be41048c7f0162 0x2ce401086770dfa 0xea4380465b89de)) (q (w 0x2914207480b8196 0x20b630d84dc9033 0x20c621f80210e16 0x80426589710849) (w 0x194c3e186470c5a 0xa8459c802109c2 0x1c0c15389010e12 0x202c29388330df6))) (q (q (w 0x10961ef88510e16 0x18ec1b089ed08c5 0xd140058a5d035e 0x24423283510186) (w 0x82442e870106be 0x1ea459c865b1976 0x194c32486670f86 0x1c3427284dd0c8e)) (q (w 0x3ac37e86f9084a 0xf7c385880b0042 0x1c02061c8310e0e 0x1c02212ca4f0cb6) (w 0x1194492884706f2 0x18ec42e8a8105d6 0x16943c486670cbe 0xd5401086f9084a)))) (q (q (q (w 0x13944a183c10e12 0x202c41985270e1a 0x1bec38583df10a2 0x30c21884430876) (w 0x30e59c88310e0e 0x30a1e9cc7f07a5 0x31f2061c69302de 0x5bc4cc4425812a)) (q (w 0x202e14788e88cb7 0x5c432985930cb5 0x24440586fb0886 0x1c1c59c816f0412) (w 0x196e38080c31062 0x5c421884430c29 0x1c0432d877d0c92 0x1d0232dc8310e0e))) (q (q (w 0x137c32987c31672 0x30e01080c30cb6 0x313437d8443033d 0x13cc3c884650022) (w 0x2a0426481f703f2 0x164c3d482010412 0x19241c283750f86 0x1be426f85a70ca6)) (q (w 0x5bc01086770dfa 0x2ce43828bdf0e02 0x30c41887070e16 0x30c58d86e08187) (w 0x112c24984b68cb7 0xfac04081a29017 0x31a2040c12b006e 0x1c1a095c1bb037e))))) (q (q (q (q (w 0x1b8423781bf98ae 0x252a418c70b0186 0x10fc3c948358e9a 0x2440538cb50e0e) (w 0x203446d8b350666 0x13a426f86490f2a 0x1a4c41a84c109ce 0x1b8433b86fd0df2)) (q (w 0x196c38083810186 0x27fa053c8310e16 0x13046008649101a 0x82a37ec43f148a) (w 0x13c432f8625168e 0x29c05b823b0dfa 0x10fc52280c30dc2 0x196c38083811062))) (q (q (w 0x30c37081bf0e16 0x20343d48896814f 0x15142b382cc8187 0x92c255851315d6) (w 0x26dc41e87450f9a 0x841e38a17025a 0x1e6432386670032 0x19243d486530f86)) (q (w 0x6fe43a86510c3a 0x20f2166c52d1821 0x4842b380db00f2 0x1d7a289c0210142) (w 0x1a1c38d8743037e 0x18e40878b1e837f 0x177c1b0850d091a 0x2ddc48a8abb08da)))) (q (q (q (w 0x1d9c166877309ca 0x1a1c28986c1037e 0x6401087430e36 0x1ea42a786470cce) (w 0x194c3e184250c92 0x43e125824d10ea 0x1c6c34389570db5 0x270c0dc883c837f)) (q (w 0x843a18687037e 0x270c0f6883c837f 0x1c6c3438b1f12ca 0x1f0c12580210e86) (w 0x1d7a166c8750ca6 0x6fc16645138692 0x19243e187a916ee 0x6fe12588750ca6))) (q (q (w 0x1c6c0df867909bd 0x4c06d41bf8042 0x7dc3e1854f0412 0x20f4329824d0496) (w 0x8443a8b85112a 0x17a2009c1210142 0x2d3c5ba82cd88de 0x10fc27782510de6)) (q (w 0x1ea42e3465b8eda 0x5cc3dc85bb101a 0x137237ec22b087e 0x10fc32f87d3177a) (w 0x208444947938eda 0x1e4c237817311ce 0x1e4e3b6843f0456 0x1ea440681730b8d)))))) (q (q (q (q (q (w 0x13d465e84f29063 0x11dc23f82dc906b 0x211626582029087 0x1a92427c22f0ee5) (w 0x31405b87550032 0x21663c986da90a3 0x219e093822304b9 0x222e379816f0db5)) (q (w 0x1d7a28ac5150a35 0x1e4c3b94893961a 0x1b0436d8ac10a42 0x83c51880290016) (w 0x643528709041a 0x20c448748978e12 0x1f2c3b6489d887e 0x16ec62348d1913a))) (q (q (w 0x24442888db0d82 0x1dcc1c088d10422 0x87c38486db0a42 0x17f461145bb912e) (w 0x17f44db489780ee 0x1a94290877300ee 0x834108821f017e 0x1e4a03bcb1b0d82)) (q (w 0x1dc29087730f96 0x1d5458d86c10db6 0x24ea03bc7090b76 0x2fc3aa8a7d0982) (w 0x1e4c3e582110122 0x1c2436d83890456 0x8a446845bb8ee6 0x1b0405b86db0422)))) (q (q (q (w 0x16ee3b987090b76 0x1e4e44b8b1b0d81 0x16ec35280190eaa 0x1db22ddc7090ee6) (w 0x10c41dc843f1602 0x150410f81e91196 0x1d5458d86c10db6 0x15063ba86a50032)) (q (w 0x235e2de87d317e1 0x1b6c0f48bbd1079 0x49c16886c1044e 0x16ec2a082d10d82) (w 0x1de384877500ee 0x7a4465860f0771 0x28d410686c1043e 0x30022a0c7cb0db6))) (q (q (w 0x15042ddc76d152e 0x1d5400b86a5025a 0xf7c28386db032a 0x150603b84cf0e12) (w 0x1d542a08a350d81 0x1dc1ef84cf032a 0x1e4c3b945418e12 0x5c3aa86a50a82)) (q (w 0x1dc28384cf032a 0xee203bc70907be 0x1f643b94541901e 0x10fc26e86491062) (w 0x87c3e586db0eda 0x1e4e3c0820f0422 0x1f663c087cb0b75 0x16ea46fca9709b9))))) (q (q (q (q (w 0x1ee22ddc1210f02 0x10c42a047818242 0x16f43e9854189c6 0x1b6c3ec85bb0f02) (w 0x1a9442886c10242 0x16ee3848793017e 0x641e88a0500b5 0x1dd438485bb0eaa)) (q (w 0x16ee02d875487a3 0x1a922a0c7cb0a81 0x2c6c36080bf0f02 0x194c3cc87090db6) (w 0x1e3a2a0c7df0a82 0xf4403b8767074e 0x1e4e42c87728f1f 0x2c6c36085410f1e))) (q (q (w 0x1f2c42c45418e12 0xd241e082f68f1f 0x84217bc5ef0bf6 0xbdc19b80910f1e) (w 0x1b041c7875f177a 0x1d541e880770ece 0xbde38487730a82 0x2dc10888d10db5)) (q (w 0x1a943b9822905ee 0x1c242a087550032 0xbdc29182e885ef 0x150403b876707a2) (w 0x2ec14e82c280ef 0x8a42378a5e8177 0x1dc11a81da853b 0x76e0f8826680ef)))) (q (q (q (w 0x27e2174c1090691 0xfa217bc321069e 0xf4618884b31156 0xf422a0c11107b5) (w 0x12dc25d851d0782 0xf4613581390936 0x12ee23781731031 0x1e3e274837509e1)) (q (w 0x20a3ecc52109f9 0xb4c2cf80e7004a 0x219c0f486da804b 0x1b0446b80770de6) (w 0x167e03b888a8107 0x313436d83b91181 0x13cc2328aaf0eda 0x7e42b780110992))) (q (q (w 0x3ac068871b0d0e 0x824197820103ee 0x167e03b86f30b3e 0x116e3b9852108b5) (w 0x2c8c2a0459f8b3e 0x148411f8bb50a36 0xb9c0b583d28a83 0x240c27c82010036)) (q (w 0xe0426484e7066e 0x1d542a0877313de 0x1c6c34380830b3e 0x1bcc1ef80210e86) (w 0x194c2c987c300ee 0x2fc432487a90f2a 0x1a1c1b9845a8107 0x1dc37987430e36))))))) (q (q (q (q (q (q (w 0x28436086a50eea 0x1dd404186a51172 0x194c2a780770de6 0x1d0c39b408397e2) (w 0x5ae04186870e36 0x5ac3b983b51751 0x26dc08786c10eda 0x5c15686a50026)) (q (w 0x1a1c46b80830a0e 0xf7c01087430e36 0x20e03b86f304a2 0x43e03b82210de5) (w 0x20a0b5c3df07b5 0x11f439a4083821e 0x1834156c773021f 0x20c38480210992))) (q (q (w 0x1f0c3db80770de6 0x841dc84e10ca6 0xf4e15580770de6 0x14a43b98b7f0ee9) (w 0x1c2403b86f30a5e 0xf4c36d43db8106 0x1dc66143d387b6 0x106432f8afc88b7)) (q (w 0x150604882090f12 0xd1423f832b0775 0x1dcc1c48541189a 0x3ac1ef80770de6) (w 0x1b6c147845b06a6 0x2c041e9872d089a 0xeee1e9872d089a 0x841dd8aa70ea9)))) (q (q (q (w 0xab21ddc0770de6 0xf6c1dd86a5156a 0x20c38480770de6 0x8426f42ad8eda) (w 0x14bc12285028777 0xf421e9c3b508fa 0x14a411b83d19092 0x245427c877508ca)) (q (w 0x1c221edc0830e12 0xf46360808307a2 0xc3422dc0a50b35 0x29422a0cc17061b) (w 0x13942a0459b8042 0x1a1c1e8859f8eea 0x194c3e187430e36 0x194430e80770de6))) (q (q (w 0x1a945f886490f52 0xab436083d30ee6 0xf4604187090eda 0x1a1c1e885290b3d) (w 0x1ea411b87430e36 0x2fc432987c30c92 0x1dcc35280770de6 0xab4360876d07a6)) (q (w 0x198a1e8c0830e12 0xdd41e88465061a 0x1f0c3d4861d07b6 0x2fc432986490ca2) (w 0x1bcc3a1871b0d0e 0x1b041e9877300ee 0x20c384876d055a 0x275c2ed430d8d4a))))) (q (q (q (q (w 0x74c1c283750f52 0x195c50089150c92 0x1dd21e8c4e509be 0x1d7c1e883db9232) (w 0x1dc37980210e36 0x2fc43238667028a 0x20c38483d30ee6 0xab4360876d061a)) (q (w 0xf4612284fe861b 0xf6a1e9c47d0a5e 0xf4c3b981451126 0x1a921edc0830e12) (w 0xf4c3b983db0e46 0xab4360830d0eaa 0x20c38480770de6 0x8bc37942ad8eda))) (q (q (w 0x14bc39a430d80ee 0x1dcc2cfc47d07b7 0x176e0418709061a 0xab234dc2370d35) (w 0x181a156c76d0bb6 0x1c222edc43d1572 0x9a2303c08304ce 0x1c24085c8690216)) (q (w 0x3002303c6070106 0x8427b87238c92 0x1bcc15686db02ee 0xab4237838900ee) (w 0x181c10f82390ee6 0x13de04187090d82 0x105a303c0e51769 0x4e41344417846e)))) (q (q (q (w 0x20c38484f7046e 0x1c2427b823703b6 0x76c09c44f78106 0x20b20edc23704d2) (w 0x13dc2978773087e 0x20c38482ad0db6 0x20e03b86f30042 0x1ff2156c7c10ee5)) (q (w 0x7c10444f78c6a 0x1052396c0b10672 0x48c44f473782fa 0x8446247df8142) (w 0x1dca40cc0af0706 0x6ac10a482d861a 0x8b436048498016 0x216610f84fe90a3))) (q (q (w 0x1bcc0548baf1185 0x1a9400c870900ee 0xc1e18386c09117 0x224e03b81710de5) (w 0x5bc10480a1060d 0x1bcc35280830ece 0xe9c29687c100ee 0x32aa183c0830ece)) (q (w 0x227e0418767074e 0x192444f8c010ed9 0x1bcc01083070efa 0x1b02183c6db00ee) (w 0x1f0c10480a103b6 0x1c2429988930ca6 0x1db432d8b4f087e 0x213c3b986db0d4a)))))) (q (q (q (q (q (w 0x1bcc0418767060e 0x14cc0ed465b80ee 0x2d9a44fc0830ece 0x1a9444f86c10142) (w 0x1bcc183884f0db6 0x4143af48ab80ee 0x149c32385fb0042 0x1dcc35281bf0eea)) (q (w 0x194c3e188ab0e12 0x20c3b38307109e 0xbda0dfc0770de6 0x6fc44983b90552) (w 0x6fe32d80830ece 0x222a17bc38f11b5 0x1c2404187670a62 0x1a940df87550032))) (q (q (w 0xbdc44f86c0860f 0x2a432483070ee6 0x6438480770de6 0x137c35281bf0eaa) (w 0x6fe03b86f30042 0x1dd429181cb0ebd 0x1d540df80d100b6 0x1d9c03b86f30442)) (q (w 0x12443b341cb8106 0x1d9c29681cb0106 0x24f43aa41cb8106 0x72c3b980770de6) (w 0x1d9c1a888d4860f 0x1b6a248c1bf0106 0x1dd431d86650f7e 0x1d0c38d8687140e)))) (q (q (q (w 0x9445ba80830ece 0x72c3b980770de6 0xdc41d2839905ba 0x1e4a291c0830ece) (w 0x12b420d465b8396 0xfe41fb84ad895e 0x57c0d581b30c86 0x196c2488215042e)) (q (w 0x6fc041876706a2 0x1b0418386c10a46 0x9440e580770492 0xb0413a85ae8357) (w 0xea4154875f0eaa 0xd54190883306e2 0x842c884310772 0x149c0df81ab028e))) (q (q (w 0x5bc0f480830ece 0x6ce36d80770de6 0x1ea428683cd1975 0x191c32484870cce) (w 0x11dc0d784df08c6 0xa543af832b05ba 0x843a1871b0922 0xcbc3b984e501d6)) (q (w 0x2e41d48351068a 0x3440d987750b76 0x1dc37981cb16ea 0x20c3b381bf04a2) (w 0x5f420942498356 0xd1413a82490eda 0x16ec1a883a90172 0x1d9c0d581b30eea))))) (q (q (q (q (w 0x2dd40df80d10106 0x1bcc0e5877304a2 0x1ea427b41ab80ee 0x1924058809d0f86) (w 0x6ce26f88950ca6 0x1a1c0e5cc7f09ed 0x1cb43d487430e36 0x1e543aa86530f86)) (q (w 0x1d9c1a884df0c92 0x1bcc01081bf0106 0x54c579424980ee 0x1c24183c531037e) (w 0x1dcc04187670356 0x14c441642498492 0x20c3b381ab0e12 0xc3415644138492))) (q (q (w 0xebc07986c0855b 0xc343b982ad06e2 0x1d5412483b90826 0x1bcc1aa83510ebe) (w 0x6fc041876700ee 0x1bcc1d788508493 0x1f04041876700ee 0x1d9c0d587090a62)) (q (w 0x1dc379884f0106 0xc360898868855b 0x1c240a9853307f2 0x1d9c12481bf0356) (w 0x54c299826d0106 0x20c3b381bf0e12 0x6ac03b86f30196 0x11dc62644138ee6)))) (q (q (q (w 0x12461dc843f0eda 0x1f0c3d4884b0f6d 0x124426e86530c92 0x1bcc3b982ad0042) (w 0xe6416e837100ee 0x1d5412485331412 0x6ac38481530826 0x1b6c0418767037e)) (q (w 0xfe41e08512855b 0x137432385fb0492 0x14cc15688330772 0x1d9c0d5870902a6) (w 0x1bcc01081bf0106 0xc1c3b3407780ee 0x6ac38480770106 0x20e117854080ef))) (q (q (w 0x16a009c2230025 0xdc43a4405b8032 0x2db400f840c8357 0x92623b84b4837f) (w 0xaa2156c44700ed 0x125c03b42a98846 0x104e2178076860f 0x1da0c9c4230325)) (q (w 0x112403b442f8896 0x1126211844e888f 0x1da225c49300ed 0x128403b444f893a) (w 0x124e24c80768923 0x1da0c7c18f00ed 0x64403b442d885a 0x6360c680768323)))))))) (q (q (q (q (q (q (q (w 0xee224bc88100ed 0x25cc03b43b98846 0x127643880768933 0x1da250c96900ed) (w 0x2a7403b44f79202 0x148e41180768a27 0x1da298c80300ed 0x108c2514541917e)) (q (w 0x16be55980768947 0x1da0b0c42302c1 0x2c6403b45bb97b6 0x196e3f980768c87) (w 0x1da343c4231779 0x310403b42f585ea 0x1b0665380768d4b 0x16b236dc87300ed))) (q (q (w 0x108c37345ad8846 0xda61b480768847 0x236203bc80b00ed 0x8c447d86e78992) (w 0x20a379c38f015e 0x89444a408389ca 0x1c6e0508a1e8e13 0xf2e1e5897f07cd)) (q (w 0x24723a1c22d16cd 0xe0448e47558712 0x1d9e0be8b6c8ebf 0x1db60cf81b50341) (w 0x2b1a085c10b04cd 0x5bc58247738462 0x1da40ca898e8eeb 0x1c123c9c7510042)))) (q (q (q (w 0x1e4e3b487930a5e 0x1f066308ba70a01 0x104028855b0aa9 0x1f0c05787428aab) (w 0xd7c3c8455b8ca6 0x7413f8403013a 0x10542078b3705ba 0x119423c848102d2)) (q (w 0x1cec2ad86bd07a2 0x1f0c0b786830e2e 0x1d44324880d0ca6 0xf4608786090eca) (w 0x13822adc4650e69 0x84087860907a2 0x1762087c7930ed2 0x43c36b43d1845a))) (q (q (w 0x192453288da821f 0x18222ecc6530f86 0x1dac270843b0b76 0x1d440108705032a) (w 0x1f0c11082088b77 0x1c143b485bb0ca6 0x15d22ddc16f021e 0x5dc01984650442)) (q (w 0x1fce38287650c12 0x8fc3f98af10f81 0x1d442dd80af0d7a 0x1b5c3b48793021e) (w 0x1f0c4068746821f 0x8421987ee8b77 0x1e4e11f87c88e8f 0x5c35088250d7a))))) (q (q (q (q (w 0x7a412880210a0e 0x21ec5dc47c182de 0x1f043b5898f0fb2 0x43c3b4874b0dae) (w 0x1fbe29788fe8f83 0x2ee23f9c44b08c5 0x117e39a850108be 0x1da4087852f0472)) (q (w 0x30aa087c7c10e0a 0x2eec27f8b3f073e 0x1f063b4876b131e 0x1ee228bc3070a2d) (w 0x1642401c6bd1146 0x245c650480b89a6 0x8f456048238dae 0x643508ca30016))) (q (q (w 0x1da441187650ea2 0x1502412c10f0dde 0x8f43e0482d88fa 0x141c3b4810f0dde) (w 0x215439447c1904a 0x11ec2de87d3189a 0xd341da8bb91006 0x1da408786ef047a)) (q (w 0x1a8441187650dae 0x6543a88251002e 0x6563e0876b099e 0x654382852f0ed1) (w 0x1f041a085008f83 0x1bbc0ca87050486 0x90c1078769021e 0x43c37781950e0a)))) (q (q (q (w 0x220c37743418ed2 0x1c143b4852f021e 0x3745af47c1832a 0x21a206ec243041e) (w 0x9a209ec267027a 0x1bbc06ec24301ba 0x1da42978341021e 0x1f0405981950e0a)) (q (w 0x65438282430a5e 0x2ce3b4810f0dde 0x90c10683090fc9 0x65611a80c6821f) (w 0xefa103c549040d 0xb7452e847f0766 0x6b60d6806e8613 0x6ce11780210365))) (q (q (w 0x164c10480d30335 0x137c41e86530f86 0x2cc117802103d2 0x6bc005434182de) (w 0xc2410a82970767 0x11943008237077e 0x28427983710d7a 0x132442587510122)) (q (w 0x1ea43db888f0412 0x1d9432986490f86 0x8bc010889d09be 0xd04382816f0166) (w 0x4e448c43098d42 0xc2618486d68273 0xd063d48aad0f6d 0x146428d815b08a9)))))) (q (q (q (q (q (w 0x5740c343bf8a52 0x8460a86d688ab 0x72a1dfc3bf0e0a 0x1f0c3ca87a90e5a) (w 0x137c3a886530c92 0x1cec38b868306a6 0x72e059822f0042 0x11bc0be84330bd1)) (q (w 0x72c1644549845e 0xa4c0c8806f064a 0x63c0058047085e 0x18241664191819a) (w 0x5bc11781910eca 0x1d920c8c0b30dae 0xa9c22184f7059a 0x1b5c0b781910e52))) (q (q (w 0xc24059822f077e 0xf3400687908323 0x11cc0c784a10016 0xab40fb81f908d6) (w 0x21942bd87870c8e 0x1d9436b816f0886 0x1c5c341872919a2 0x139411780210e76)) (q (w 0x1ff2006c75b0166 0x211c3a8834b0c9a 0x17ec3d4885d08ca 0x1cec38b86470c92) (w 0x111c155875b0166 0x2cc117802109be 0x2a6c330400d801a 0x8bc36b86090397)))) (q (q (q (w 0x139400687650166 0x1004659400d8166 0x1af2166c22f0866 0x211c34d8751190e) (w 0x192423288690f2a 0x8436b8a870f0e 0x113422980b3045e 0xc946018728864b)) (q (w 0x1d6c00682cd0eca 0x2cc2728021019a 0xc240c8876b002e 0x20c4324400d8042) (w 0x1bba166cc010323 0x852184c00d16d2 0x3341848235125e 0x2f12184c00d0dde))) (q (q (w 0x56e0d8815b05b6 0x64c04b825b0ec9 0x3437780b303d2 0x129c24d83070dae) (w 0x10dc28d851f094a 0x1c14066815b043a 0x133c00b40978612 0x25e18480970ed6)) (q (w 0x13943b2860919b9 0x8d4107415b8166 0xb6e27c80b28363 0x1b5a184c23504cd) (w 0x197c3084325913a 0x131c31143bf8c92 0x2d840d844378982 0x148a0d8c00d0dde))))) (q (q (q (q (w 0x1d9429486d71192 0x1dac267815a88a7 0x56e059823308a6 0x842229c4e50f0d) (w 0x251c329854f12ba 0x245c35086d7007a 0x6c40c18c430e52 0x25c00686ef02b6)) (q (w 0x2cc2378ae882b7 0x6c600686ef02b6 0x129601e88a1128d 0x8440488c430e52) (w 0x11bc3b289170362 0x1a840ad86d70166 0x56e00686ef012e 0x1bbc0ad8b590d79))) (q (q (w 0x8d4377415b801a 0x4e40e341b1801a 0x83a09cc5291522 0x6c600686ef0362) (w 0x90435e838f05b5 0x273a16dc0b3043e 0x24416d82f71582 0x29b43b287a90362)) (q (w 0x10ec2708649101a 0x2cc268815b0ea2 0x107a16dc00d0dde 0xce44e782750306) (w 0x25c35080b3098a 0x6c4048815b0ea2 0xb6c232800d0dde 0x1e544068a6d0eca)))) (q (q (q (w 0x10ec05984e10c92 0x1daa16dc4d10dae 0x4e4119838f122a 0x2cc11a818f139e) (w 0x34377815b0ea2 0x1d420adc2db0362 0x56c38280190d4a 0x3437780970d42)) (q (w 0x22bc58d88a28363 0x8a40f481b10e52 0x1d4400686ef0166 0x1a840ad87050032) (w 0x1d920d8c6d7012e 0x1c1411481b1064a 0x200a059c0b302b6 0x1e6400c87511636))) (q (q (w 0x2cc26884df0ca6 0x3437780970d42 0x3636b815b0e0a 0x294a04bc8e1040d) (w 0x1ea432987c302ee 0x2b1c35440b38c92 0x19c4041415b956a 0x1ea4006868d0d6a)) (q (w 0x56c36287c30d62 0x3432986490f52 0x13bc5698021002e 0x1b220adc02109be) (w 0x56c277800d014e 0x153c4ca837282b7 0x194430e89890ca6 0x56c096802109be))))))) (q (q (q (q (q (q (w 0x19243d48083001a 0x194c2a789950f86 0x137c328861d1312 0x340ad812d0042) (w 0x6c4618871e8363 0x8426f86470bf6 0x285c5b741b1801a 0xdd41c287990f52)) (q (w 0x137c48a86530c92 0xb6e0f4868e840f 0x1ea44848a811499 0xe141f0812f0cce) (w 0x20f4323864906ea 0x8416d84df122a 0x19bc34a8225001a 0x56c0d886a90d32))) (q (q (w 0x166a0adc021002e 0x28cc20384b902f6 0xe1c0f687f50a86 0x219c50b80e3039a) (w 0x49c55b861f1336 0x1e6432383690446 0x187432985810f86 0x1a6435484df0ca2)) (q (w 0x5c00686950cde 0x1d9c35140e38042 0x8fc282834d08ca 0x3254071868d076a) (w 0x5c35386a906d2 0x295a071c15b0042 0x1f0c45c80a5185a 0x2624329854f132a)))) (q (q (q (w 0x7b426f86510c3a 0x840968221107a 0x73432e8c310363 0x88450b89b7107a) (w 0x26543cc86470bf6 0x18744c486530a9e 0x4b401084df0ca2 0x1162111c00d01c6)) (q (w 0x8fc2828a8d08f2 0x641118759076a 0x165c00642db81c6 0x8426f86470bf6) (w 0xb6e0ad82db0eee 0x153c4ca81b10cb9 0x285c328861d1312 0x194c3cc89b7039a))) (q (q (w 0x84096883d09be 0x1b1405088b88363 0x194c2a782db0446 0x8400680e309be) (w 0x194c2a7871a81c7 0x5f4383422390ea 0x82416dc23f069a 0xed443a86530f86)) (q (w 0x1a4c38682230d5e 0x1f3c0068021002e 0xc960ad80e30e16 0x1f241b4c32b1361) (w 0x194c3e181ff0f36 0x1c3411186af10ea 0x3401080170d26 0x56c071870b0f9e))))) (q (q (q (q (w 0xed416d41ff864a 0x1c2c3e782230d5e 0x1f0c0ff820102b6 0x1a4c38688750ca6) (w 0x8400b800d01c6 0x87c1b4850483ff 0x56c38587cf03fe 0x1c6c35741ff81c6)) (q (w 0x194c2a781ff076a 0x1a4c38687cf10ea 0x340ad80e30e16 0x1b7a00bc021002e) (w 0xe1453340e383d2 0x1ed20adc9891542 0x156c43041ff845a 0x1f62fd807c85b7))) (q (q (w 0xf415d856909c1 0x1f432343258886 0x1b3c010844309c2 0xda6241849880fb) (w 0x13f410f846517d9 0x14b400b43738a02 0x5dc1b940178a42 0x10fc26e8649101a)) (q (w 0x112c43b43738042 0xd3e1a7800c87c3 0x320a6c14d0019 0x14b400644078a56) (w 0xe9e1d3800c88b3 0x321a8c3510019 0xfb400644a78a66 0xebe1d7800c87db)))) (q (q (q (w 0x320a5c14b0019 0xea40064147828e 0x1306293800c8753 0x3218dc31b0019) (w 0xeb400643ab8756 0xe961d2800c875b 0x3218fc31f0019 0xf5c00643d587aa)) (q (w 0xf661ec800c87af 0x321f8c3f10019 0xc8c00643218642 0xc9e193800c8647) (w 0x321f9c3f30019 0x54c006435586aa 0xe661cc800c82a7 0x321cdc39b0019))) (q (q (w 0x504006439d873a 0x4fe09f800c8283 0x3209dc13b0019 0x544006415582aa) (w 0xffe1ff800c82a3 0x321fac3f50019 0xfec00643f987f2 0xfde1fb800c87f7)) (q (w 0xca2006c3fd0019 0xf7c1ae432987be 0x55e1ef815686bb 0x14d21acc3df06b1) (w 0x14bc00b43df87be 0xff61d38ba4802f 0x2c7205ec3530179 0x10d42a645278452)))))) (q (q (q (q (q (w 0x14ae26c88a8886b 0x92296c2d30b1d 0x136453b40258742 0x1f603e85f28743) (w 0x29da299c4e519b9 0x2f2c0e3453589aa 0x142e26a850a838f 0x15361aa815307fd)) (q (w 0x9ee182830304f5 0x1bc43484930979 0xc161d385008607 0xb72249c2431641) (w 0x8f418245698736 0x50443482668b1f 0x17ec641459784d2 0x17ce22388468b37))) (q (q (w 0xb72304c4d31261 0x191c27046118732 0x19360a9826c8c47 0xfda32ec2a709ed) (w 0xc8c161466187ae 0x4f609e82688587 0x64a341c31f07fd 0x2054270469982ba)) (q (w 0x9ec44346a18152 0x150e13d85428d6b 0x1922eec27b0bb9 0x9ec2b1406584f6) (w 0x151613d85448ac7 0x17522f1c27b0bc5 0x9ec29c45d584f6 0xb3e13d82ce8a73)))) (q (q (q (w 0x1fd22efc27b0bbd 0x9ec4b246bd84f6 0x4d613d81348d9f 0x29a236bc27b146d) (w 0x9ec52946ef84f6 0x1c5e13d8a3e8e0b 0x4c238dc27b17e9 0x9ec5cd413184f6)) (q (w 0x9ce13d82728e53 0x215a39dc27b0f7d 0x9ec605475184f6 0x1d9613d8a468eb7) (w 0x2dba3b4c27b1531 0x9ec2b3476b84f6 0x1e6e13d89c28acf 0x293217fc27b05fd))) (q (q (w 0x9ec3e347bf84f6 0x158613d85608f83 0x1e423e3c27b1975 0x9ec65b479184f6) (w 0x1ce13d80728f9f 0x22c20b2c27b02c9 0x9ec3fe47f584f6 0x198e13d86628ffb)) (q (w 0x4a041c27b0105 0x9ec41a401384f6 0x6ce13d81b29007 0x81a059c27b0165) (w 0x9ec275420784f6 0x58c3dd833484f7 0xcd620c841b04ea 0xa0c275c5c90bb9))))) (q (q (q (q (w 0x92622582488f77 0xcd240acca31399 0x21e450e8371043e 0x10c421f877108fa) (w 0x11f44af87709047 0x1764265880d08ca 0x8427086a10c92 0x2a441180a902de)) (q (w 0x11e41b38afa9047 0x90c44184ff167e 0x6438688230dee 0x1d0a411c0191306) (w 0x2c043b848258142 0x13843988431087e 0x20943be8649128e 0x20ce01088230eb2))) (q (q (w 0x5c4198c110d89 0x9457d48339046 0x84c54687c908f2 0x208c3ac8247018a) (w 0x1e8a012c8330dee 0x1bda3e4c1e9044e 0x11f441984ff0486 0xc0a419c70d1306)) (q (w 0xc0e25381550282 0x9a241ac64b09bd 0x20d2427c241029a 0x241c3b1485190ea) (w 0x328c3214857887e 0x11dc3bd846290e3 0x21ce2258b2510de 0xe74330858707ed)))) (q (q (q (w 0x1ae40a38873136a 0x19fc38984310e76 0x199421d80870e02 0x161c43886ea8b0f) (w 0x21c1aa832112ea 0x255c36745878876 0x1514401466193a6 0x1ea4125824d14c2)) (q (w 0x194c32486790f32 0x8a4428887189ca 0x1c0433f87130a0e 0x1152440c43b10ef) (w 0x2b0a22ac60f03f6 0xa4c22a86eb04b6 0x1d5c23e860f0832 0x110c39284311102))) (q (q (w 0xe6c4da4455810e 0x116443c83e11103 0xbac6568392910f 0x4a442e85c30caa) (w 0x1ea4125824d05fe 0x192433c883d0bf6 0x141c4288b6b0c8e 0x10c44394393899e)) (q (w 0x8722e1c43b010e 0x106c20c836f0ef6 0x141c2c3885d08ca 0xc8444387570452) (w 0x26d4380843108aa 0x110c39289750b86 0x1f3a2c3c43b010e 0x9344e9885d0a8a))))))))))) (q (q (q (q (q (q (q (q (q (q (w 0x19e43cc87a90496 0x16442886530c92 0x170c4da835f0b0e 0xc8444387570452) (w 0x21c392897508aa 0x141c218843b0886 0x1156380867f0e26 0x18ec0f483930e9d)) (q (w 0x137411486490f52 0xaac33f8713099e 0x116402e88868727 0xc841c985878eae) (w 0x116417a4393855a 0x11942b08a028b87 0x12c42e89d305d6 0x170c3ab84e50452))) (q (q (w 0x19443cc87a90ada 0xf442a86530c92 0x92c12683930e4a 0x19e2025c2ad0cfe) (w 0x21543ab83938452 0x170e38987250b86 0x1c4c267839309b9 0x12c2e183210b0e)) (q (w 0xeac16e404b855a 0x2efc33043938736 0x13bc380867f0e26 0x12c64e87528b0f) (w 0x115438084cf00b2 0x17443985688097 0x15a6156845910f2 0x2c142e1c1630a81)))) (q (q (q (w 0x194c3c3846503d2 0x1d5c27284dd0452 0x34430284cf0ad2 0x12e22a87010096) (w 0x18dc27f82470d71 0x123232ac79908ca 0x11fc4da46618c72 0xa845eb477b88ee)) (q (w 0x222e4f189b4910f 0x9b2449c1db0d71 0x33443443f387e6 0x8dc0a6826a913f) (w 0x228e1d989b49143 0x3142455cc110d71 0x8e459048af846a 0x22fe2378b6c9163))) (q (q (w 0x140459f84791101 0x177a429c85309fe 0x19fc38987cf0e52 0x1baa440c46b08e6) (w 0x7a434e877515ba 0xf41d082b69183 0x96c00542b78e4a 0xadc46ac44d11a3)) (q (w 0x173c11d8197050e 0x1e6c2b086eb0b46 0x274c452858705fe 0xdd41b0804b1182) (w 0x301c4ed824d1102 0x1f0c2c9856d16f6 0x119423987530f32 0x114c29986530ca2))))) (q (q (q (q (w 0x3ac267867f09ba 0xade128845503d2 0x2f0a17fc73b1711 0x55403745878902) (w 0x8ac45e41558282 0x22f61b385009103 0x104a460c3d90a35 0x4440b548d7854e)) (q (w 0x5ae1e385348223 0x1d4a46cc1e918d1 0x2ac2470c74f086a 0xf641348759043e) (w 0x10cc200830910d2 0x54c00686d302e6 0x238439283550642 0x90c42943098ea6))) (q (q (w 0x68a184c3090eae 0x19242c9880d1422 0x2ec07048e38ca6 0xeac4da849f178e) (w 0xf641ff83650eae 0xc841aa800d0552 0x18143ac88e10e4a 0x2ee06883090e02)) (q (w 0x197c3128a6d0da5 0x2ec114846f09f2 0xd543a983ff06e2 0x1c0447087250642) (w 0x8f442940bb8612 0x1b4c37e88e58eae 0x2ec08a81470d72 0x2ee3a983090e02)))) (q (q (q (w 0x55c5b682470f89 0x90c55f415784a2 0x1d5c0ab870110d2 0x55e3a981730176) (w 0x10cc268882114d9 0x1bf6121882e8613 0x13745b686550ca5 0x1bf4380865583d2)) (q (w 0x1a4184875702ae 0x5cc05d843309a2 0x134432a41578ea6 0xc263a981730866) (w 0x1d5c18486fd0e01 0x1d4c0b988bf0176 0x1c0446f86b88177 0x2ec08a814f0286))) (q (q (w 0x10cc268815700de 0x2ee06686d30ea6 0x87c1218ab10ead 0x10cc2008173027a) (w 0x34430287010ea6 0x2ee05d87590da6 0x19243d48ad711c9 0x1d4c21984d109ba)) (q (w 0x53e11388aa8287 0x119423787350ead 0x55e36987531192 0xfb41cd83ab1115) (w 0x11bc471875709fa 0xaa446484e108ca 0x134419081430eb2 0x238439284330802)))))) (q (q (q (q (q (w 0x1c040f4875302e6 0x1d5a0a1c6d302ae 0x23243d1846f029e 0x1c040f48143025a) (w 0x2ec34e86d302ae 0x1d6205dc7530866 0x53c4d2804b0a26 0x1d5c05d825103d2)) (q (w 0xfaa0a1c753087e 0x161c27f414f8fea 0x1d5c0a187010486 0xfac16f87f482af) (w 0x31a44f584150102 0x19442c9880d0c3a 0x48c43a86530c92 0x119428b86b90eb2))) (q (q (w 0x13fc1b883650746 0x1c4c0ab835f1106 0x1d4c0b9843f0176 0x50c380824310a6) (w 0xb7c35e40818eae 0xf2c4f5841507d6 0x1944333880d0c3a 0x21d421b86470c92)) (q (w 0x1ae43ac8123099e 0xd941d184650a2e 0xd7c44184ff06e2 0x10fc05d867f0e26) (w 0x90c429875302e6 0x78c3ab81430e02 0x1cd2040c08103d6 0x50c38080810b0e)))) (q (q (q (w 0x1d62040c6d30eae 0x2ec28941438a46 0x90c09e40bb8eae 0x2ec3ac86050e02) (w 0x206040869d0eae 0x14ca05dc2350279 0x8cc4494157899e 0xfb611a81388613)) (q (w 0x21d232ac3090101 0x336a37ec65f0fa6 0x1d4c1f687590caa 0x21c29946558102) (w 0x20c413183be8a67 0x11bc369817303d2 0x195438082290ea6 0x672040c0870102))) (q (q (w 0x5cc0f488310b1a 0x21c402542638452 0x8a4291875910a2 0xefe33f871304a2) (w 0xab4279846518e5 0x1ea43ac84e50102 0x1c0418488510c92 0x1062184c6d3077e)) (q (w 0xc1c27b82ad13e6 0xc262918308877f 0x1d6402584551349 0xbd410f81e9077e) (w 0x11f42f88a1d0e02 0x20436983090eae 0xefe1ea85168613 0xc2434e88af0101))))) (q (q (q (q (w 0x50c43b804a8613 0x1b4c184882d0eae 0x50e04087cb0102 0x8a427288850da5) (w 0x204232847d0eae 0x1ae2184c7010286 0x19fc389875b056e 0x1b4c11484e509ea)) (q (w 0x199c3cc87a915be 0x11cc32386530c92 0x50c26a845310ca 0x1d5c27287010452) (w 0x1b4a15bc30914e6 0x50c15b83098876 0x145e11a810a856f 0xbc425a42b7856e))) (q (q (w 0x64c0a142f18832 0x1d6428c849b04b6 0x191a0c9c081056e 0x1c9415084dd0ae6) (w 0x2040c98431089a 0x2e4c3a782b70eb2 0x27a41ea41938286 0x71c27c851b0476)) (q (w 0x1d6426e86490f52 0x11940a18b93056e 0x11f43ab82290ef6 0x145c38080810326) (w 0x27f2040c1430612 0x64e12081438c42 0x2bfa0e3c9070e9d 0x52c03742b78736)))) (q (q (q (w 0x14ac1508a2a8613 0xe9c27e45738872 0xe9c3a584fc8b1b 0x5f41108a948c43) (w 0x1ea442581b28cab 0x6ce01084df0c92 0x8223bdcc7f1081 0x178a00fc01f003a)) (q (w 0xccc003837b071a 0x2794202801b0136 0x9e420688b3082a 0xea4362437b887a) (w 0x208623784f8871b 0x1c121f9c4a707e5 0x194c32487c30f52 0x20be21e87848e0b))) (q (q (w 0x20de41b83a31849 0xc840a3835507fd 0x21c623c84fc9083 0xce41b84790065) (w 0x1b7c01282d10d51 0x9601980170dee 0x382019c17d0bd1 0x8c455445e997aa)) (q (w 0x5e413f8790906f 0x5a427884c7081a 0xa0419d417988ce 0xc7c14c40ad815a) (w 0x5f423785da8533 0xce23780328677 0x1932255c3c70955 0x1fc1f145db894e))))))) (q (q (q (q (q (q (w 0x1b242f886d88c9b 0x221623c8bb890ef 0x1ea22fc52f08bd 0xf9a03dc3c70956) (w 0x248c1ca464d8c9a 0x222e11c85010e6a 0x1aba3d6c2350f59 0xc8425a40a7814e)) (q (w 0x7ac09a80d89127 0x4d6634803d03c6 0xffa455c30307f5 0x22ce1a788af8642) (w 0xfec1fc832106b5 0x7b40f2854286b7 0x2386221857a91bf 0x10c446248e382de))) (q (q (w 0x16a19ac021066a 0x6ca462c32f0442 0x1dec3fe48e58702 0x194c32487c30f52) (w 0x894473c4df0ef7 0x23ae05984dc91d3 0x4fe0a8813f00dd 0x824540817b0f21)) (q (w 0x194c2dd864882a3 0xffc51183f48b77 0x188a476c2d30636 0xa8421c84d1138a) (w 0x136c26387d08c47 0x23ce1178b0c91df 0x1bda47dc05b0e9d 0x29e2480c6eb00b6)))) (q (q (q (w 0x134c65049098baa 0x1dda487c6df0ec6 0x10ec463838f0fd2 0x63c3b182110122) (w 0x84400580b70d8a 0x243c3b88ca3102a 0x1a9439847e98dbe 0x10fc221843b0ee2)) (q (w 0x194c2c989dc921f 0x243c0b18835122f 0x1fa43ac80bf0422 0x10fc2c847e98dbe) (w 0x205640a8210921f 0x556253815504d9 0x4c248cc3c70941 0x265c595864d0796))) (q (q (w 0x148a098c3c509da 0x62c005491d8982 0xd3c663418b978e 0xc841fa49218642) (w 0xf1c1d3834f08b2 0x2440d549298782 0x7e400f8c4a8357 0x80454a894f03ee)) (q (w 0x74c0e78256925f 0x5c60841cf891e 0x24ee0b08ae2926b 0x129c0a683a91165) (w 0x250e11c813c927f 0x176a4a4c7cb1111 0x129c2cb4953913e 0x257622189988b2f))))) (q (q (q (q (w 0x9aa4b2c4650bb1 0x129c134496990d2 0x10f45cb84da92d7 0x4400d819e92e3) (w 0x139c27485dc8037 0x25ee275828492e7 0x21e24bec3070a3d 0xe24489497f802e)) (q (w 0x262600c8604930f 0x36a4c5c0bf0689 0x56141801d002a 0x36e27483751225) (w 0x17a21b6c36d0221 0x205a024c0bf0092 0xc3c3c945e98712 0x26365ac86f6902f))) (q (q (w 0x20240bc23f102d 0x24d437549978a5e 0x205e40b8701132e 0x28024cbc8c90d8d) (w 0x8f437049419282 0x22c1944999802e 0xa6619082988117 0x2142194c021128d)) (q (w 0x84270843b0cb6 0x196e19486fb0642 0x239a184c13b0611 0x5ec10049a18042) (w 0x13cc31a84c9136f 0x74c21346638cc6 0x6ec0da88609387 0x27166388646836b)))) (q (q (q (w 0x271e08e812f0ac5 0x123e31c86cf091d 0x164c5c684350da9 0x10f426884db0ca6) (w 0x27261e28a2e886b 0x13724e7c2a10da9 0x8f43d049d789a2 0x1e6460386d493bf)) (q (w 0x275e21e89d70ca6 0x13444eb89c51261 0xaec03f80d8938b 0x15b4329854f0072) (w 0x13ac14340398ca2 0x2841e842bb84de 0x178c0ac800689d7 0x2cd43c7817882b3))) (q (q (w 0xe043ca880d0f52 0x1934595830082f3 0x278e0b986c693af 0x1a424f2c479181d) (w 0x27a637589e78032 0x25824f6c80d14d9 0xe0427849f1875a 0x2cac326856293e7)) (q (w 0x1bc421e86e493eb 0xd541a789e89403 0x1f3c36885e293d3 0x2a043b2854514d6) (w 0x1b4651e81ed0452 0x206a1e4c3c90691 0x23ba3b2c4cf12b6 0xebc35b47cf89a2)))))) (q (q (q (q (q (w 0xeac23048ef9372 0x8cc2fb446191de 0x1a7c00c874e8bef 0x3c176855491df) (w 0x115a176c1c10386 0x3c10485ab0b42 0xe11280030022 0x1416586d708ad)) (q (w 0x2152002c5630b2a 0x165400180410c9e 0x150c2ab816f0ac6 0x29fc12e811d005a) (w 0x3e1128a6103d2 0x10400285e511c1 0x16842ca85570006 0x5bc00785630a86))) (q (q (w 0x47453f8a610c6e 0xb40f4822504ba 0x67422182ec8007 0x160b7854b0b42) (w 0x744002864f09bd 0x298412b86370042 0xc0f4822514fe 0x164c0b7819b0007)) (q (w 0x1a8a002c1e90f32 0xbec16e400f8032 0xb2e3a4832b0337 0x139409183c71595) (w 0x115e190854c85db 0x153627283c70cd1 0xbd22aac7ad041d 0x16562988879183a)))) (q (q (q (w 0x1aec2d0c0af0669 0x1c0c2f882450dda 0x21e410f837111f6 0x16ae3a7847d143a) (w 0xc0c22b83650019 0x1182334c32106aa 0x262404346d7873a 0x222e297888a90ab)) (q (w 0x1632470c43b0d8d 0x744bd495b88b2 0x241446d84e705ce 0x1ea403a891309f2) (w 0x280e1d3850492f7 0x1a5a502c2331061 0x232c21d84430be6 0x281e02c868f03d2))) (q (q (w 0x49c626829b0d2d 0xed45dc868d08f6 0xa6e34786a900b2 0x1a441238a070d19) (w 0xd3410f897f08fa 0x30f214dc6a90536 0x18ca27dc37109f6 0x11643104a0782e6)) (q (w 0x1a5a504c0590c43 0x313434f86c11906 0x276c3ad87c706c2 0xcbc33786950d1e) (w 0x17ec27284cf1226 0x119432987990c8e 0x206c351885d08e6 0x8a443a86490f52))))) (q (q (q (q (w 0x1b0602c8a090d4e 0x139456f824b0cf1 0x9724edc6470cce 0x133c10388030e52) (w 0x1ea4329879909ca 0x81e43a89db0c92 0x8a4360866f0d2a 0x1a9c3a580588e53)) (q (w 0x10fc351474b8e52 0x141c347829b0f92 0x1b0409387290d4e 0x1a9c02c87930d1a) (w 0x29d202cc74b0e52 0x134c34f429b8f2a 0x61422388988e53 0xbc623f82f08e97))) (q (q (w 0xeae16e83ab0fdd 0x1a7a3e4c36b05b9 0x88449747ef97f6 0x1f0c219843502fa) (w 0x2434324880d0ca6 0x9740f084fa9007 0x194c32887990c3a 0x116443d44fb843e)) (q (w 0x23fc16e487b8726 0x146c22c887b07aa 0x116443d887108b2 0x1a4c22c873490e3) (w 0x11e443886a90d82 0x21ee22c85010726 0xc0e190842f0605 0x1b04349823910f5)))) (q (q (q (w 0x2b94360c8710d52 0x16435484750d1a 0x1f4223ac68f0e52 0x1ca448684330802) (w 0x1aa428c84870a46 0x320434e47d180b2 0x21e40358bb90d1a 0x146424a87d10d46)) (q (w 0x11d434886c10a42 0x1e82035c0590d52 0x2bbc34944758472 0x2c44ec406b80d6) (w 0x1f461e08c828163 0x147a43dc0590d25 0x17b2088c85f0222 0x20ec626451f8a8a))) (q (q (w 0x151620486fb0e16 0x16322f6c0810dd5 0x210437d485f88fa 0x12fa44cc0cb0d5e) (w 0x18ea47fc321089a 0x243638686af0466 0x21723bdc22f0ef5 0x5424ecc28f15c2)) (q (w 0x5460fb87c30f52 0x25ce239863512e5 0x6843b681b909e5 0x26ca3b6c03d12ba) (w 0x8a444e49b3806e 0x1040f381a29413 0x17542ab83eb138e 0x9ec3fa840b0502)))))))) (q (q (q (q (q (q (q (w 0x13e44818a6100ea 0x194c2c987991732 0x119c14d86510c3a 0xa061c086490f52) (w 0x102e11a87f71111 0x3e3a9800f0e0d 0xcda233c06b0d4d 0x84498409b8136)) (q (w 0x1a5c00c87248fef 0x1a9c00c87569417 0xe00181a2941f 0x1112508c8690bb5) (w 0xe5427f44458452 0xbb250ec2451766 0x87c2cb42ed8466 0x1f0c3d48082943f))) (q (q (w 0xaa423f84989443 0x27e4195886f15f6 0xd3c190844d051e 0x234e0be88d28933) (w 0x244050838d0689 0xc84164803111a6 0xe3624c8771069e 0xa461c682910c85)) (q (w 0xb1c270803114b1 0xc8401082a90866 0xa4424c8771069e 0x1f0c406892e8523) (w 0x194c3248177071b 0x1a2c21884e10dbe 0x1dc414882ab0042 0x280a148c32f0932)))) (q (q (q (w 0x15d43bb823908ca 0xcee21e817d0676 0x38e01080e31079 0xa4439886190dbd) (w 0x186643488a08523 0x53411b80f901ca 0x24405086c50752 0x38c38684a70522)) (q (w 0x194c3e1874081c7 0x38c3ac86df10a2 0x18d44b986ee81c7 0x294148c6631502) (w 0x1c7c3458b670cc7 0x1f0c3d486ef884a 0x137c329864901b6 0x845f047418042))) (q (q (w 0x5dc3098c009143 0x28445088330ee2 0x1d043bb80250d8a 0x56a071c0e30042) (w 0x1b7a0adca810c6a 0x8b436240e381c6 0x38c5b88777004a 0x2144631865281c7)) (q (w 0x184c42786c48c27 0x1d6400c870d094e 0x163a309c0e30dee 0x38c37b861308b2) (w 0x184e25385168b1f 0x1e6465887418e1a 0x163c3bb88510ca6 0x163e07186f70dbe))))) (q (q (q (q (w 0x172400a82ab06b9 0xe1413a85dd068a 0x10543c780c506e2 0x1b14278875913d6) (w 0x5e42a7880d0f52 0x194c3248a05086e 0x1c7c34580d110a2 0xd7636f8173087e)) (q (w 0x1e3e36f817312b9 0x1eec1c382df07d5 0x1c7c3b183490786 0x208c01286c50b1e) (w 0x187404f878f0dbe 0x19442fd854f0b26 0x130c27086470ca6 0x10fc4f5895f082a))) (q (q (w 0x1ddc01286c502e6 0x1bdc36f858f06ba 0x192442b435d81c6 0xd7636f835d101a) (w 0x228636f843f09c5 0x168c1bb83c307c9 0x3521f2c0150f76 0xf0c1a440d58126)) (q (w 0x164c4d983e50f82 0x1874325876301aa 0x192432885fb101a 0x1a2c45086470ca6) (w 0x208c0b9843f0e3e 0x11a423886df013e 0x1ddc01286c50b1e 0x22821aec35d08de)))) (q (q (q (w 0xd743c7854b0c9e 0x15e4328885686bb 0x20d21aec6df06ba 0x1cc21e1c5790ca2) (w 0xf9621d84430be6 0x1d6411381e91196 0x208c419847d0d8a 0x1dc42c786df004a)) (q (w 0x31a4398454b86ba 0x15e62a085f302c6 0x22b4634809302c9 0x26cc0b1842082cb) (w 0x1cc418b844d051e 0x1a2c2bc843b02ca 0x164c1e1835d0ee2 0x14e42f384650ca6))) (q (q (w 0xb8c540871f14d6 0x13e4328861d0bd2 0x1ea411988390eb2 0x214432487950712) (w 0x163c2a587770dbe 0x275408380ee82cb 0x5940f581e3037a 0x29ac54084f905c6)) (q (w 0xe2411985e91492 0x1ea432985810b1e 0x2144328861d0c92 0x3be36f854b0eee) (w 0x1c3407781930d89 0x214432987991962 0xd743b8854b0eee 0x38e07186f70dbe)))))) (q (q (q (q (q (w 0x1cc410f833b0ded 0x22cc18288830ee2 0x1c3408a83a710be 0x1b1409181210a4a) (w 0x1b7a077c0e3004a 0x3be07787591046 0x1df4083c6491069 0x1fe03f831882cb)) (q (w 0x6f62c981a10dbd 0x6438684a7109d 0x2dc45b386de83d7 0x7ac37b80a902ca) (w 0x59636280ef0eee 0x1ddc2628795020d 0x190a083c16501de 0x126439887630542))) (q (q (w 0x110c13a82b9052e 0x23620b2c4990e62 0xcac421841f02c6 0x19442c9856d02ca) (w 0x1b7c428803d0ca6 0x41c3ac84990e62 0x4d4081834882cb 0x3ac0c986f702de)) (q (w 0x153c32385fb0d16 0x1d8c26986530b26 0x1cc40b2870d10a2 0x38c08387590932) (w 0x1ebc28b86f68207 0x1c7c34581e30a86 0x4d6119870d094e 0x6f2049c09301ad)))) (q (q (q (w 0x47c08b87c3026a 0x59422181030d8a 0x1ddc428865301c6 0x1264398803d01de) (w 0x40e36f81070eb2 0x30a083ca090ee1 0x30e0b9846f0466 0x40c36f81070e81)) (q (w 0x253a083c0ef0eee 0x1bdc5b8817708de 0x19243e1880d020e 0x1b7c21f88510ca6) (w 0x3bc3bb81030ee2 0x2dc406d86ee8207 0x1ea432987c30042 0x1d62083c8510c92))) (q (q (w 0x1a2c237817916b2 0x41c37b843f0e3e 0x1b1438688510c92 0x40c071812d0246) (w 0x45e36f80ef0eee 0x1b7c08381930ded 0x1c3436281170ee2 0x1ddc081812d0246)) (q (w 0x20c2071c0e301de 0x248c35b40ef8452 0x2bfc39a8b3f08f2 0xb6a081c2390a5e) (w 0x14bc43f8649101a 0x40c35686bf0bae 0x5c4d487348207 0x1ab2081c1030812))))) (q (q (q (q (w 0x40e081810793be 0x21fa08bc16f0d55 0x1b0c35886710ef6 0xfb4356411f8206) (w 0x1eb209ac6c5023e 0x11bc35f416584a2 0x1b0c08f86ad18a2 0xcbc50941798206)) (q (w 0x5e4107811f0d5a 0x9443d6811f0d5a 0x165a0bcc11f0d5a 0x13942688433126e) (w 0x5e408186c3026a 0x3260c280c88327 0x64c35f820f041a 0x1ab4128832f0f5a))) (q (q (w 0x87c4b54185823e 0x10cc49b81530eca 0x1b0c09a84e509a2 0x40e0c281790206) (w 0x40c35f816518a1 0x40e08f86ad030a 0x145208fc4a708ad 0x16c36283810982)) (q (w 0x4d608186af065e 0x192446d80911029 0x6434684d109be 0x11bc35f81030d5e) (w 0x6cc3564179826a 0x1ac4338813502f2 0x4d608186af0452 0x13cc3e785591355)))) (q (q (q (w 0x191c32485fb0f52 0x1b1409a84d109b6 0x40c357832f00b6 0x40c357822910da) (w 0x77c09f41358d76 0x1adc18d83fe82f3 0x127c28d83d508c2 0xffa0c2c6c30a42)) (q (w 0x2f1c19182c3128a 0xaa40bc818500de 0x230400c868d06aa 0xcbc02d86c50a42) (w 0x40c35781350d86 0x61660f834a82f3 0x17ec26881790d76 0x21fc32487950c8e))) (q (q (w 0x17ec268818482f3 0x15ea0c9c87f0c8e 0x1aea0b3c16703ee 0x79c0d041938326) (w 0x1e9c0848cca8367 0x1040d989c70ac6 0x14dc29d85eb0aa6 0x10ec54f81670a7a)) (q (w 0x158a020c01909a2 0x10435541b38792 0x5e439681930556 0x164c3ca861d18fe) (w 0x194c32486510f86 0x1abc358867110fe 0x4d436181070206 0x1b0c4ef80ce820f))))))) (q (q (q (q (q (q (w 0x41c08186af026a 0xcbc10d8b5c8207 0x41c46286ac820f 0x4d619781c8820f) (w 0x40c08385130d89 0x1abc11c8134820f 0x19c43bd4107820e 0x21fc08386c30d62)) (q (w 0x25ec1c08908826b 0x1ac435d84d3068e 0x1b0c03a86470bf6 0x21fc32487a9020e) (w 0x5e415582a682f3 0x40436284f7053e 0x2dec658808f00b6 0xcbc20482291502))) (q (q (w 0x1ea432987990206 0x41c361887f0c92 0x10fc00c82808207 0x192421f80ee82f3) (w 0x1afc08386c310fe 0x12ea081c6af0206 0x203408386c30702 0x64e21f887f0c92)) (q (w 0x20344ff846f14a9 0x287c41841bd8f52 0x1b0c21f887f0c92 0x41e0818193020e) (w 0x22241078c510191 0x1afc128832f0f5a 0x4d43568103020e 0xd0c10840c98d56)))) (q (q (q (w 0x1afc0b182ad083a 0x32435c8831033a 0x21fc32985930c92 0x1acc3a5800a8207) (w 0x40c21f84430d7e 0x87c11e86c3031e 0x32435c80c703d2 0x1432063c6ab0d5e)) (q (w 0x1941b0863d091a 0x276c31d824d0f7e 0x191c33384e5099e 0x15ba032c6490f52) (w 0x68c00881f901a6 0x5bc6298c291812 0xab4562854081a7 0x2abc27986bf08ca))) (q (q (w 0x80426486490f52 0x40e43f86530f86 0x1ae424084790881 0x2be42b741078192) (w 0x1b14083858d0362 0x40c36180170a46 0x80410481f703f2 0x32435c86b10ce2)) (q (w 0x33c43f86530f86 0x1ab40c781170d5a 0x34a063c6af018e 0x1114368410382ce) (w 0x1aba083c1e511be 0x11142a141178dfe 0x194c3ba86aa826b 0x31a08bc11710fe))))) (q (q (q (q (w 0x7a4081419390da 0x64c08b419d8442 0x177c1708bb6822f 0x24840c24193995a) (w 0x134406486b90d76 0x61643f86470bf6 0x6c608b86ad018e 0x21fc32985931339)) (q (w 0x1aac0f480c70876 0x45c35682110d5e 0x2fc45c868c83d7 0x32435c81eb0122) (w 0x21fc329854f0362 0x45e35781170d5a 0x16b20d8c3a10d75 0x134406486b91166))) (q (q (w 0xd2435d41eb8982 0x31c26885fb06c2 0x11bc3ec86c28503 0xb0e08b86bf08ca) (w 0xa06140864710fd 0x182c1cb82291501 0xb9414187bb0b92 0x1aec60f84288507)) (q (w 0x10340df82830556 0x1924316880d0f52 0x324358887f0c8e 0x100421984d10d5e) (w 0xb0c08b86bf018e 0x20820dfc3710502 0x69c35542818452 0x192440680c70507)))) (q (q (q (w 0xb0e08b86bf10fe 0x19c4401823d0d59 0x119429084ff018e 0xa0436180c90586) (w 0x6fc43f86490f52 0x6fe35781170d7e 0x1ea456b87db0d85 0x6fc362887f0c92)) (q (w 0x32440186ad0d72 0x1afc06386af0ce2 0x172436742c3822e 0x18bc4d98471002a) (w 0x5cc4af81e9140e 0x10d4200843309a2 0xb0c34686ab025a 0x153c2c98649101a))) (q (q (w 0x1b1443f86530f32 0x32435780c7037e 0x5608b86bf0ce2 0x31c66484650505) (w 0x32400a83fd101a 0x19243d48ad70d86 0x1afc0df86c510fe 0x256a141c6af022e)) (q (w 0xa0c356876708ca 0x1b0c06380c90d72 0x21fc32487a915ae 0x45c35f81bf0d8a) (w 0x12200ac0150d5e 0x10fc166404980d2 0x5bc0d5820880d3 0x1f8435640c78b4e)))))) (q (q (q (q (q (w 0x1f0c1a986ab018e 0x32435c887f0ca6 0x45e3d68ac0818f 0x6ae0648b610d71) (w 0x5412881170aaa 0x109422d8290837f 0x1a340df86ad0507 0x1f0c3588671018e)) (q (w 0x21fc32487a90ca6 0x1f4428e40c781b6 0x10e460f842b090e 0x54362852909ee) (w 0x21fc323862d0bf6 0x24920dfc2a70d66 0x6fc27283c70a6a 0x191c33386b108e6))) (q (q (w 0x19243d48a8101b6 0x6fe06386b310fe 0x131c148c5b509ed 0x6fc42e84f30d8a) (w 0x18b406386b3054e 0x21fc32487a90c8e 0x2b040d540c78d76 0x87c11786ad041e)) (q (w 0x83c08b81aa837f 0x31c10f822f0d5a 0x52063c01504a2 0x21cc52e41178b5e) (w 0x11941af82ad0832 0x8bc161c85d0f8e 0x19243d486b10d5a 0x31c06486b910fe)))) (q (q (q (w 0x1f7408b86c510c6 0xb3410f82c2859b 0x1ea435881170d8a 0x32435c887f0c92) (w 0x276208bc863018e 0xe8435982c3889a 0x18ec35d87c706c2 0x21fc32487a90d62)) (q (w 0x218c06380c90d72 0x1aca166c21f022e 0x7ac1d0825f11fe 0x1ac41b885df06c2) (w 0x21fc32385fb0192 0x1aaa0f5c015080e 0x7ac425825f8f6e 0x194c3e1846508e6))) (q (q (w 0x1ea454086ad022e 0x1aec10f887f0c92 0x218c06382cd0d8a 0x13cc264825e83d7) (w 0x1ea432987c303d6 0x1ab410f887f0c92 0x7ae00a82510f5a 0x218c08b80c70309)) (q (w 0x1f0c0fc825e830b 0x5212fc87f0ca6 0x6c435942cd8272 0xd8416686c50586) (w 0x1ae432487a90bbe 0x11ac0df81eb022e 0x21fc43180c708e6 0x25ca063c6b10192))))) (q (q (q (q (w 0x31c27a884b136e 0x6fc0c286ad04be 0x194c3e186b10ce2 0x31e43f86490f52) (w 0x6fc42e81390d89 0x1ea406381eb002a 0x52063c87f0c92 0x31c361847b07b6)) (q (w 0x14142418440822f 0x1b0c39c80150472 0x32435c8117018e 0x45e5448014818f) (w 0x121c35d84d312b1 0x10cc43f86470c5a 0x31c35f8117060e 0x140423c873c822f))) (q (q (w 0x14bc06486b909fe 0x1b0a064c0150d86 0x5410f82391036 0x1afc43f86490f52) (w 0x5608b86c5018e 0x1f0c557830b0d59 0x21fc32487a90ca6 0x5406480c70d7e)) (q (w 0x1fa43f3870c802b 0x1cd4623870c818f 0x1e645d883a708f2 0x5c26e865306e6) (w 0x5406386f70042 0x38c354843f004a 0x544c6870c818f 0x1ea450280ef155e)))) (q (q (q (w 0x20d432986490f86 0x31e21f80c70eee 0x6f44188381143d 0x1ddc41a843f0c92) (w 0x24417b81aa8193 0x8d4560820f0286 0x20d432480c90ee2 0x2b7400a40c98eee)) (q (w 0x4e64fe8014822f 0x50e00a824105ae 0x1fa40c2c0e30d51 0x5360a680148357) (w 0x2d643ac80250191 0x6c60d5870d0dbe 0x1c3436f810f0191 0x233c3ac40c98356))) (q (q (w 0x1c3412181850192 0xc0c45740c98356 0x8cc0c84185869e 0x540648777106a) (w 0x1b7c3b8843f0362 0x6462e880148193 0x3220d8c12318e9 0x6ac38640c99292)) (q (w 0x1c6c60440c98192 0x1c7c34587c30f5e 0x8c441a86530f32 0x1d0a0d5c0c90dee) (w 0x20d432987c301da 0x20da0dfc0c90dee 0x9740df81eb82de 0x1f0c3cc81ab03ce))))))))) (q (q (q (q (q (q (q (q (w 0x20d432487a90ca6 0x6ae06486f70462 0x1f0c06481eb0ded 0x20d432487a90ca6) (w 0x6fc1c48952837f 0x38c35481ab0e1a 0x6fe15688728357 0x1cc40df8af50ec5)) (q (w 0x23dc3ac8bb1189a 0x25fc1b886470042 0x20d406486f708fa 0x23e20f5c1ab0eee) (w 0x5dc10f8209018e 0x194c3e180c90dee 0x31c3ac4241906a 0x90409e870d0e7e))) (q (q (w 0x1f0c0f5877102ee 0x5c35488350ca6 0x1bdc0d5877701c6 0x2bc04b40c78192) (w 0x1a6a04bc231071e 0x7ae00a81ab913e 0x31c38680e30d52 0x9060f4877481c7)) (q (w 0x9606380250029 0x13cc069846507c9 0x2abc26481f70ee2 0x164c3d487591852) (w 0x19243bd87990f86 0x943bb88350ca6 0x1c7c345822103d2 0x32437b80e3018e)))) (q (q (q (w 0x31e4e186b4804b 0x52064c0a10029 0x9436f40d38752 0x38e40b8014804b) (w 0x5212fc221045a 0xc4c35e40b98172 0xffc583800c8587 0xb5e1198014859b)) (q (w 0x520a3c1470029 0x2bc1e842db882e 0x2abc0d5870a85c3 0x194c32487c30f52) (w 0x2624010843f09ba 0x6ae00b8409065e 0x129c36a88f30db9 0x1b2401281ab002e))) (q (q (w 0x9419789890356 0x320425341ab8812 0xb9621f86c885c7 0xb8c385846f012e) (w 0x262400b81ab002a 0x5f42048025065e 0x2ce403486c8812f 0xcbc4c480210e16)) (q (w 0x2cac33041ab8812 0x87c3db86c885c7 0x104423284cb0a06 0x5f4324880d0e6e) (w 0x1b2217bc279087a 0x210437d82f70652 0xcbc4c481ab075e 0x103a17bc0150812))))) (q (q (q (q (w 0x192411f880d0f8a 0x5f4010843f1802 0x25c0d586c9002a 0x1024012832f1312) (w 0xc2e13f82728357 0x187403981310666 0x2743338795101a 0x81432386490ca2)) (q (w 0x1b2421f8c01142a 0x34417b81ab0996 0x19dc04b817d0042 0x1024012832f1312) (w 0x4c60108c00812f 0x25c3be86490d92 0x1024012832f1312 0xcbc4c486c8812f))) (q (q (w 0x1dfc1e841ab8812 0x25c05781ab0262 0x144c0124097804a 0xbde29180248357) (w 0xbda18dc3bf0049 0x1f241fa432388b2 0x21541c9834f11da 0x11641f083230a0e)) (q (w 0xc8421984310812 0xb22191c43d0d9a 0x63c0c48ac3008e 0x2b5a0c4c0bf0422) (w 0xc8c36e82c98dfa 0xcee48e80248647 0x146a191c4330646 0x8d436443438a42)))) (q (q (q (w 0xaac153829086bb 0xa0426386d912f6 0x16c012838f0f7a 0x1b2c323862d065e) (w 0x134c26f86490f52 0x189c1ae821f16a2 0x2b5c19d42918daa 0x225c27186490f52)) (q (w 0x10dc3c34397887a 0x8440b186d509a6 0xa44369821f017e 0x10f411e86dd08de) (w 0x4844e28396877f 0x2d4410f83bf0d1e 0x114a1cbc23d0dba 0x1b521dfc7bf08e6))) (q (q (w 0xefc35a810914f6 0x17ec3d48a8114d6 0x191c32481ed03ca 0xee4454883d0f4e) (w 0x1b3433986cb09a2 0x1ea43b543bf8242 0xdf41c88649049a 0x245443a8679107a)) (q (w 0xefc48e8025099e 0x19cc36588970242 0xefc3f0868e877f 0x1b4c10f83970db2) (w 0x8f436e8b510522 0x49435e43978d9a 0x131c3dd840c824b 0x171c279839102fe)))))) (q (q (q (q (q (w 0x2a04406846f0502 0x1b620bfc7a914d6 0x1374324817f1242 0x87c36586d509a6) (w 0x1b745a882910da6 0x19221dfc2ab047a 0xefc1cb43c382fe 0xf463e5880e877f)) (q (w 0xefc21883230db2 0xefe14886d3072e 0x1f4c1edc87d0da9 0xf4436c82810cbe) (w 0x19241ed43e58862 0x1b6422683d087db 0xe241f283ed02fe 0x1b2c1cb82ab077e))) (q (q (w 0x2d4414886d3043e 0x12720bfc23d0dba 0x5fc1ae40498092 0xa4005873302ff) (w 0xa460bf820f041a 0x52103c229040d 0x29c36440c5818a 0xe5e253861886bb)) (q (w 0x27c21dfc0eb0dad 0x2d3438543d1873a 0x1dec26f43e58dc2 0x1b8437c86770e02) (w 0x1b9c47e43ed8ff6 0x17c127440d8152 0x239c353405f8266 0x2ce4010866f0d2a)))) (q (q (q (w 0x105e47787028267 0x1b22215ca0b0df5 0x1a8412f44358b3a 0x5f426985751572) (w 0x138405485d88883 0x100c234840e88a7 0xc8421783e088af 0x116445883aa88b7)) (q (w 0x11860c389c08757 0x1b6222dc45908b5 0xf7223dc4330876 0x44c1fd44838226) (w 0x1c1c4c48752891b 0x5f422986c08933 0x127e01284cf012e 0x12ee22c847914e5))) (q (q (w 0x12ec37081770c65 0x262437d82790d92 0x11e42c68499099e 0x12ee438802508b2) (w 0x4c00a83fd173d 0x1bac33f87130c0a 0x12ec1fec7010102 0x9422c84790b1a)) (q (w 0x112425144bb90e2 0x12ec16e8481063e 0xc7e43883ab08b2 0x12644c4849f0dc1) (w 0x2843a34449804a 0x112438086eb0c0a 0x126424fc23f002a 0x140c25184310b1a))))) (q (q (q (q (w 0x116416e83930902 0xc8443880250756 0x116424f44a3863e 0x21c401284990866) (w 0x11641d5858d09fe 0x29ca24fc4a308f2 0x26244d884a388b2 0x21c401283ab0102)) (q (w 0xfd224fc49f08b2 0xe9c459834f0c62 0x116418f8321093e 0x11f4251431f90e2) (w 0x168437043f5863e 0x541d383710e02 0x13fc10f8879075e 0x2a1a24fc47d08b2))) (q (q (w 0x1b4c25dc73b0ca6 0x16c480867f0e26 0x5410f83f5093e 0x11f41d783a709fe) (w 0xeac22c831f10f2 0x15a418fc871004a 0x2f440ea81f487eb 0x1b8224fc4b703ab)) (q (w 0x126426784a319c2 0x116c1fe89890df6 0xeac22c83f5063e 0xebc00a8871004a) (w 0x11221d7c45909fa 0x9422c8499087e 0x1b241d583f510e2 0xfd443880251312)))) (q (q (q (w 0x12c36943f58756 0x21c4012831f07ea 0xe4c281823d0756 0x20f2025c459075e) (w 0x1634025431f899e 0x4fa025c4590afa 0x8fc00a41d783ae 0x116415b804a8727)) (q (w 0x12c1cd84fc856f 0xb9422043ab88b2 0x25c36083ab08ca 0x12c1cd88790932) (w 0x1b84438802508b2 0x1c0c3108701056e 0x4c4158014812f 0x2624375867f0e26))) (q (q (w 0xadc31080970c0a 0xe6c43c8871004a 0x1bc204bc4590096 0x116443542e5932e) (w 0x12e025839b012e 0x1baa1d5c829111d 0x521d7c0a30142 0x52c1ff43f58c02)) (q (w 0x77c0124327864e 0x824052863483bf 0x1c2a1fec22f084a 0x14b45f94441941e) (w 0x10ec224c2a70db6 0x1b9222cc431175a 0x116e015828f139a 0x16ac00b87cb0dd9))))))) (q (q (q (q (q (q (w 0x110c393891b0c1e 0x9421d843f0eba 0x8a45fc88fa8947 0x1c9c3ae84a30ec2) (w 0x9421f84430862 0x18ec11580148947 0x16a25bc3710752 0x145612884550452)) (q (w 0x110c291c04b0e5d 0x133c4a084de8a4b 0x2fe4224454b89ca 0x145421d84310893) (w 0xefc00a4515804a 0x28c411380148aab 0x25141a64559843e 0x156410f8beb0a62))) (q (q (w 0x1e5402d801900b2 0x94422a84df0c92 0x17ca22ac4cf0876 0x5c2ca4559995e) (w 0xa9c39786e50db6 0x10ec22184310ab2 0x1566012851508aa 0x1cbc298845b1059)) (q (w 0x7ec352843b0886 0x145422a843b0ab2 0xec46644455804a 0x9442be849905ba) (w 0x7a431b801488b7 0xd1c30187990f26 0x15f422d86db053e 0x94424c8929099e)))) (q (q (q (w 0x94424c832b0096 0x1c643428206868f 0xbac4e9806488b7 0x2a04279863b0d46) (w 0x1e643d48b7b0312 0x94424c86530c92 0x8a427287190d0a 0x9424c834f10a2)) (q (w 0x1dbc22d832104a2 0x30fa1a3c025068e 0xf043c483f70b7a 0xbac2ee89250972) (w 0x2a04279863b14d6 0x1cec332866d096e 0xfbc11284e5099e 0xd3c404864288b7))) (q (q (w 0x19225bc0150752 0x145633c847308d6 0xd3c190845b096d 0x1c6434282510932) (w 0x81c1a386f1004a 0x156601287190d0a 0x194c39d8c110029 0x15643b7801709be)) (q (w 0x1c6419783470de2 0x115424c872b0d0a 0x10ec21f84cf0946 0x9421882510886) (w 0xe8e1d18014868f 0x372024c3530091 0x3763b7852f143a 0x17ec21f89fb0eb9))))) (q (q (q (q (w 0x115601288750c8e 0x128e32f87d310a1 0x541b882330c76 0xc0c253893f1166) (w 0x1566012804b0ede 0xb322b4c77b10e9 0x129c1aa800d0226 0x213c00a41138642)) (q (w 0x1e5408986a3098a 0x1cac18184a70c92 0x2d54428804b0ede 0x1dbc2ac80870ad2) (w 0x1a1438c84550096 0xd1c012872b0e0e 0x44e21f843b0886 0xdc41ce82d71229))) (q (q (w 0xb5e23f8c72859b 0x133c04684651295 0x1cbc16b84e50e4a 0x190a16bc5f1004a) (w 0x184c16b843b0e96 0xb5e08984430862 0x21d43298a210c91 0x1c4c33f869d08ab)) (q (w 0x1a6c0f9849c8ab3 0x945bf80150ab2 0xb9c62e45598dd6 0xccc4f985cd003a) (w 0x17bc32c82a3066e 0xe0427289190a9a 0x153620984870dda 0xa7c37683c70075)))) (q (q (q (w 0x942188bdf0a9a 0x156421f843b0886 0x5201dc2d70876 0x25d44dc454d9646) (w 0x10ec21883f510e6 0x25fc397838307eb 0x1cba2acc44306e2 0x156447a844307ea)) (q (w 0x133c26f86490f2a 0x156447a801507a6 0x133c26f86490f2a 0xf4e01d80250226) (w 0x21e4149815d08c1 0x14bc298847d105a 0x1d5a149c6f50dca 0xec14983d30b3e))) (q (q (w 0xb5c21d81130886 0x12c38887568077 0x1d3c25086468527 0xa4c1fd83c110ea) (w 0x129c19083030462 0xa4e025875709ca 0x76e00a84a703b5 0xa4e39286eb0526)) (q (w 0xcdc2fc87c30e85 0x9241df8015015e 0xdc406585250642 0xefe253843b0862) (w 0x1bcc2d2833d0ec1 0x2bc232816f0e86 0xcf418684be867b 0xc841fd83c10096)))))) (q (q (q (q (q (w 0x2aaa186c4a70606 0x120a19ec875045e 0xfec18680150c02 0xc3625383030642) (w 0x1c3c397877b10a1 0x12c1df830d0cf6 0xb5c01d8293068e 0x94221843b0226)) (q (w 0x8c459e430d8862 0x521dfc0af071e 0xfec1c783d7072e 0x11fc4b082cd129a) (w 0xc84124830308ca 0x9402586f5094e 0xc84181848c859b 0xc0e1e88869094e))) (q (q (w 0x541cbc38f00d9 0x1bd416688ff0606 0xc84253804b0492 0xec149830d0dca) (w 0x10ec221843105ae 0x243201dc113004a 0x1c2c00a838f0946 0xa4e3808c57056e)) (q (w 0xd741198b0d0e05 0x11f446842b789de 0x9414982b70e16 0x1c2a149c74b0e02) (w 0xd7215bc04b07da 0x25fa166c4ef13c2 0xb343858531128a 0xadc26f86490f2a)))) (q (q (q (w 0x1c0437d82930dc2 0x110c1a384310076 0x44c01284cf0876 0x217410f830e8077) (w 0x133c26f86490f52 0xec012884708ca 0xec22c84310226 0xb3665788468527)) (q (w 0xa54225808b0491 0x14bc298847d0b2a 0xa4c166872f0a4a 0x10ec089803b0c2a) (w 0xee1a384310886 0x2a089cb1b0029 0xe7c4bf40bd817a 0xb3611b80148527))) (q (q (w 0x5216bc51f062d 0x22c25a40ff81fe 0x8741b780e88117 0x2682074c0cd02c2) (w 0x162400a4303845e 0x1d4c11c82370ede 0x13c211bc21f0932 0x38a186c38b08e6)) (q (w 0x36a071c0a10152 0x306c340430f8042 0xb40cf43478042 0x8430d84de833f) (w 0x9c41a5871487a3 0x8426f86470bf6 0x21bc29682dc8697 0xf4e195828f089a))))) (q (q (q (q (w 0x132c27981b90401 0xf5e01084270f9e 0xf5c21c83490e4d 0x13dc2228a81091e) (w 0x4d41268109004a 0x26540e680d900f2 0xd2c112883d04b2 0x191c31685fb054e)) (q (w 0x1ea4329854f0f86 0x841e984df0c92 0x94260810480f3 0x19ec22280d98d9e) (w 0x4a41e980210e4e 0x67457a86d4820b 0x1f0c323834b0032 0x8426f86530b26))) (q (q (w 0x17ec0828a5b0872 0x137c32987c30c8e 0x416050834b0042 0x41c34086230cf5) (w 0xd2c112810504ae 0x19243d486530f86 0x46c01083d309be 0x14541b08346820b)) (q (w 0x945bb87c7122a 0x89400c810509ee 0x17ec15380a10696 0x137c32487a90c8e) (w 0x1e4094802107a6 0x416260802480f3 0x52083c7eb0ead 0x1374329873b126a)))) (q (q (q (w 0x1c4c33f81070dd6 0x141c01d8757099e 0x5449a8756820f 0x133c26e86530e76) (w 0x19fc38985070076 0x7362e28410826b 0xb5a09ac1350dd5 0xde63481a3006e)) (q (w 0x244568899f05ad 0xde01b81630426 0xfa4112c3c70e9d 0x133c26e86510c3a) (w 0x1d121a3c5070076 0x9341a38037044a 0x19fc096862f0496 0x164c2a787990c0a))) (q (q (w 0x1374328861d0ca6 0x141c01d84cf020e 0x7a409a8757047a 0x1d5c09a823d10a6) (w 0x1dd436940378da6 0x41e26784dd0ca6 0x11ac00a8a6b0249 0x93408386eb15ba)) (q (w 0x16433f82570b82 0x194c3cc871313b6 0x19243d484f505d6 0xdc272878709ba) (w 0x7a43694107899e 0xec3694107820e 0x1c92083c507020e 0x65c46a41259436)))))))) (q (q (q (q (q (q (q (w 0x1724143823b024a 0x93436780150ac2 0x7a45bd875b114a 0x11944e984f505d6) (w 0x1e642c987a90ada 0x192432889db0f0e 0x1b4c428803b0ca6 0x94437585ed07be)) (q (w 0x133c28387130cfe 0x41c20484e509de 0x1e9a092c0370452 0x274c4ab879b0d9e) (w 0x194c4ed87990f86 0x133c28388510076 0x8a408381250da6 0xee33f8713006e))) (q (q (w 0x1d4c26782290a65 0x80201bc0370076 0x5201dc2091482 0x14843ab410785a2) (w 0x19fc40188bf0bda 0x1b4c0b98037004a 0xdc0d541258ea6 0x4d45048756826b)) (q (w 0x4963a986d3024a 0x92001c16f0005 0x197401241358a32 0x21ca0d5c125006e) (w 0x89609281ab088e 0x8944da836b12f9 0x9409281ab12ea 0x8ec00a41ab806e)))) (q (q (q (w 0x9426085ec844b 0x13743298241006e 0x1b4c0d584d10876 0x31840cb88a2806f) (w 0x5437582151646 0x8a411382210eae 0x40a092c125043e 0x49c3cc87c30b26)) (q (w 0x1bac26e85c10ca6 0xdc26887130cfe 0x40e0f481ab0876 0x1a740818add01d1) (w 0xdc0f48125134a 0xde0d586d30876 0x134421d81e90b81 0x79c47286c681d3))) (q (q (w 0x5bc3394103938e 0x175408186750402 0x9bc173825904ae 0x132427387990f86) (w 0x36c3af86531206 0x40e1c084df1226 0x1f3c0b182ad0841 0x1bc44bd84430382)) (q (w 0x9d4232858b02f2 0x236c00e812700a2 0x1e6453085e30abe 0x271c0e981d10ca6) (w 0x175433a81e9107a 0x139c3af890305ce 0x1e544e580db1226 0x40c1c084df0c92))))) (q (q (q (q (w 0x2392028c6c7006e 0xe0432487951396 0x184031824e824b 0x17542d88051024a) (w 0x240c27382e70206 0x16c48980db0ebe 0x137c32487951396 0x92028c0370702)) (q (w 0x8a402840618a36 0x77408840518ff6 0x8fc0048215176a 0x112031c0510dea) (w 0x40e59284ad0962 0x106425884af0089 0x3f403781031586 0x13fc4b08b270012))) (q (q (w 0x944c4847d18c2 0x2d459180f500c6 0x8fc01b80190d22 0x6b2004c0510dea) (w 0x25845da821501ca 0x2c8c004805700a6 0x2602886f5047e 0x1bd411f82150766)) (q (w 0x1bd411f81d900a2 0x116037805500a2 0x112029c23f1091 0x14437a80530c0e) (w 0x2cbc19640458012 0x6434880fd008a 0x212401b80510dea 0x2402886f5047e)))) (q (q (q (w 0x24044d68b9c8013 0x14437a8409019e 0x301c36340458012 0x194c3cc8045043e) (w 0x2c4c0048015024e 0x18141a18024808b 0x543f183c1008a 0x14437a80190012)) (q (w 0xdc58986510c3a 0x11646280248013 0xdc02280170a35 0x1b72029c0090782) (w 0x10638e86890082 0x25f40208b790db9 0xf04328861d0b26 0x1f0c1108c7f0f3a))) (q (q (w 0x9401084df0ca6 0x14c01b822100b6 0x2d92020c00900a2 0x15742a181d1137a) (w 0x5bc53085e5023a 0x1edc06f8c0903d2 0x1c74110879d0dba 0x1e6464080510d12)) (q (w 0x137c329858b0f86 0x14e01b80090042 0x4bc4e381d1137d 0x157446f883d04ae) (w 0x8040fb85e50a76 0x1b5202ac2210042 0x320402a816f1356 0x162c3cc86470bf6)))))) (q (q (q (q (q (w 0x1f0c1108c7f0f3a 0x15e01084df0ca6 0x74411f86450381 0x5bc53086b5022a) (w 0x1b2c06f8c0903d2 0x26144e5809106e2 0x1e64640801500ae 0x19243ca86530b16)) (q (w 0x114283802109be 0x30ec33940578442 0x1cc3a3402d805a 0x144c36c847b07de) (w 0x30241f383711756 0x31fc0168057023a 0x1f0c3cc82210f3a 0x192440686530b26))) (q (q (w 0x8426f86510c3a 0x240208037008a 0x31542ee400980a6 0xb64bb82050672) (w 0x1e42020c2d50a59 0x1b02022c0ab0132 0x15e01b80190012 0x18e09080a10565)) (q (w 0x274446083270ac9 0x97409486cf004a 0x6401b83a90d0a 0x26601081a880e7) (w 0x26403987970889 0x18c00a82210042 0x25c3b787190d0a 0x6a451e407384a2)))) (q (q (q (w 0x25c3b7802100e6 0x7a436c407384a2 0x64c489407380e6 0x30cc2b982a1098e) (w 0x19442b686470bf6 0x18c0e7891d09be 0xdc3ae834f0e56 0x88454087990032)) (q (w 0x111431c86490f52 0x1cc26f86530f86 0x141c34287190042 0x14340f6848e80e7) (w 0x1e6c1b0883d04b2 0x276c27289150f8e 0x11145408073004a 0x1c6434280630442))) (q (q (w 0x1e6432386670032 0x19243d486530f86 0x1dba039c02109be 0x1ce1288073012e) (w 0x2940ad89350edd 0x187412c84251172 0x1e643e1854f0f52 0x20f432986490ca2)) (q (w 0x1c64039812d09be 0x6411080210d0a 0x1952039c063002a 0x10c1f4843d0562) (w 0x14dc2d981090aa6 0x7b40be806300aa 0x20342c5883d03d2 0x964328861d0c92))))) (q (q (q (q (w 0x153c4ca84250f32 0x7dc3cf80a5025a 0x137c32987c30f6a 0x10e11080730042) (w 0x6402189350e39 0x1cc1e88063002a 0x15617488de8087 0x15441e812901b1)) (q (w 0x8843da85e50042 0x10c04b86890e3a 0x1e7c05283d104a2 0x46c46f405580e6) (w 0x179402a825704b2 0x1a2438e82210f6a 0xf441288043012e 0x17ec039879f014a))) (q (q (w 0x1d8432987990c8e 0x944021809707a2 0x4c436e405580e6 0x25c1e8805500c7) (w 0x15612880730086 0x1543be864900c5 0x1cc021809707a2 0x324488404384a2)) (q (w 0x9202ac3710752 0x58c3f6407387aa 0x132427984650412 0x1f0c32487a90e12) (w 0x10c01084df0ca6 0x2661108019006e 0x6bc2318955031d 0xa5c16e84310016)))) (q (q (q (w 0xd14195841b052a 0x191c31680430132 0x132c00c803700aa 0x194c3e1820902c6) (w 0x1c2426484f308ca 0x137c32487a90442 0xcfc20f40558042 0x1324279846500aa)) (q (w 0x58c32487a90e12 0x194c3e182210412 0xdc021802109be 0x1e6402180790032) (w 0xdc01084df0ca6 0x198c45c40558032 0x4b44ca830f0696 0x194c3e184250a9e))) (q (q (w 0x8426f86490f52 0x82202ac22100aa 0x160405080f1036e 0x20f432980150f86) (w 0x4b426f8371076a 0x84128809712fe 0x10c00c80370442 0xf4c49d865c80f3)) (q (w 0x34400a8013004a 0x1a2400c80370086 0x4e02a80790e3a 0x8409682551079) (w 0x25e02a80790442 0xf4c39780211805 0x15400c80370086 0x1e402a876100f2))))))) (q (q (q (q (q (q (w 0x1b74292819c8133 0x194c3cc87c30b26 0x26432e802510ea 0x15403c871d0d12) (w 0x25c1e9801301d6 0x4e00c80370086 0x52021c3090029 0xd444c540559346)) (q (w 0x25e01b870080f3 0xda02dc05b006d 0x11e43f940999312 0x33e15682488193) (w 0x143a019c22f0065 0x10fc19140d989ca 0x3ae13787ba81bf 0x15ca078c4d319a1))) (q (q (w 0xe2c14d40f589b2 0x40e253866881fb 0x114a088c4a71155 0xf2c4fa411b8042) (w 0x4a627d804a824b 0x92097c5210049 0xc1c012415b8a52 0x64e24a802482f3)) (q (w 0x920cbc49b0049 0x113c012419d8922 0x6ae20380248353 0x920d6c3d90049) (w 0x141c1ee40258a3a 0x6de28383de835f 0x52072c0e50029 0xedc00a40e781ce)))) (q (q (q (w 0x2de05b80148383 0x520e7c2450029 0xed400a41d1848e 0x5160a2801483a7) (w 0x520a4c1490029 0x2d400a40c18182 0x7661ce8014816b 0x520eec3ad0029)) (q (w 0x4ec00a414b8296 0x3e607c80148277 0x5207bc0f70029 0x100407a401581f6) (w 0xfea07dc48702f2 0x25ba100c14b03b2 0x320c381423b83ba 0xe8c4b7423f8782))) (q (q (w 0x91e060800a848b 0x11e02380b501c1 0x39c07c40b58c86 0x9160e082448493) (w 0x182127c1d30a01 0x30c069425586da 0x34c1a2425786e2 0x6a409a42598172)) (q (w 0x140c05783928353 0x15d409884650bb2 0x21e4383843f02ee 0x75403b425d802e) (w 0x7044b780c90896 0x230c21780af0746 0x15d409886fb08ca 0x19dc21f817700fa))))) (q (q (q (q (w 0x9741b8804b002e 0x61c0af80c880ef 0xac05783a305ba 0x20b4298833500ba) (w 0x1dc383883b055a 0x5c0fd825d06e2 0xab4626808a80ef 0x1c0c495871680fb)) (q (w 0x1f0c406861d152a 0x192432881f90bf6 0x59c2bd86470ca6 0x127c21786fb128e) (w 0x1f4383843f02ee 0x26c422880c90896 0xdc41d8839f0c7e 0x5c02580210cee))) (q (q (w 0x15d203bc077012e 0x10fc0bb84fd08ca 0x5c03b88790e0e 0x10fc5a482f680ef) (w 0xada064c0770e16 0x57e22186fb07a6 0x1c2c0fd831b1692 0x1d54053418780ee)) (q (w 0x11fc23b896f030e 0x1c2c01080c90e0e 0x21920c3c46500ee 0x6ba059c43f0166) (w 0xfec07b817901ca 0xa6417c82d305e2 0x150420c808d0056 0x82404882ad028e)))) (q (q (q (w 0x226415580cb065e 0x61c32d86530f86 0x170c03b870b014e 0xa9c36d402b830e) (w 0x964626832b14ba 0xab4015809706a2 0xae03b80a7030e 0x1dc385846f0191)) (q (w 0x3ca015c02b0e0e 0x2cc17b408d871e 0x5e2064c6770df2 0x25c020807d16fe) (w 0xab437c867711ca 0xe4454085dc80fb 0x1ea43d78a6b09ea 0x19dc32986490f86))) (q (q (w 0xac17b84e50df2 0x1bea065c0770e16 0x137422182b7189a 0x324383807d0196) (w 0x840fd81870056 0x25ba015c0770e16 0xab4020832b037e 0x1044f080968083)) (q (w 0x1be433b80b30e0e 0x7ec02082b680fb 0x13d4198885a8083 0x20343d48209152a) (w 0x137432986490f86 0x104383843f02ee 0x8437c867700fa 0xac08284e501a2)))))) (q (q (q (q (q (w 0x1d52020c0770e16 0x104053802108ca 0x235a03ec0770e16 0x23aa059c2ad189a) (w 0x1f40598707087e 0x23940db809702f2 0x1c2c0158041014e 0x8437c867700ee)) (q (w 0x28407180a68057 0x300432987c30412 0x2092020c02102ee 0x1dc385407d9052) (w 0x2ce0158693156a 0x1de0598077014d 0x29e21f81770ae9 0x1c19c89810b95))) (q (q (w 0x1094054888f02ea 0x20940698748800f 0x25c1a784970faa 0x1be433b82ab000e) (w 0x1f0c0b380770d26 0x138432487950ca6 0xac23280a70e0e 0x5bc4ae40078042)) (q (w 0x164c37d802b0d26 0x8427080b38ca6 0x29c383815f000e 0x1e03b81fb08ca) (w 0x1de03b81fb056d 0x17cc37d80b3128d 0x1e003802100ee 0x1de329859312b9)))) (q (q (q (w 0x5dc01586930fee 0x1922053c0070e0e 0x1384059c653071a 0x3260108677065e) (w 0x29c06483ab012d 0x1c383843f02ee 0x1e010802b0d26 0x1c0a053c42f1125)) (q (w 0xde42ea85cd19b2 0x253453680fd1612 0x115c025870b08de 0x191c32485fb101a) (w 0x1be421f817309c2 0x12c38540c9899e 0x3ce40286f08197 0x14bc281837112e1))) (q (q (w 0x3f61c1897081ef 0x279426780f7039e 0x12c37586e50de2 0xe0c0e7850281ef) (w 0x704281415f86e2 0x1f0c1704175839e 0x12040ba88b70bf2 0x61e16e804b0a5e)) (q (w 0x5d4111813d0d45 0x61c1ca82dd046e 0x61e29782f50096 0x14bc111894300d5) (w 0x161c0ba81b78096 0xbd407b8187136a 0x23dc0ba41878a5e 0xb74392848102be))))) (q (q (q (q (w 0xbd402580f7030e 0x90c59f40f78a5e 0x3de07b82dd0a5e 0x3dc23c815f12e1) (w 0x5d629784cf0096 0x1e34378823709fd 0x3dc0ba852f08f2 0x8220bac52f05ea)) (q (w 0x6dc581418784be 0x1f0c128825f01c6 0x136c324880d0ca6 0x5dc33f8713099e) (w 0x1b4c0bb8187037f 0x1f0c0ba86eb0ea6 0xbd426784db0ca6 0x112c04584310f1a))) (q (q (w 0x3dc23c804b05aa 0x73c09e41758a5e 0x24cc2ec8697015e 0x1b340af81770262) (w 0x5d4372872b0e4a 0x12c07b84790f1a 0x92207bc52f05ea 0x73c1d18697028a)) (q (w 0x5d604880af0152 0x2b42078a8504e5 0xdc41d184650136 0x1b94441878d02e6) (w 0x19243ca880d02ea 0xd7c2978bad1802 0xbd4366867b0e56 0x133c39280f70a5e)))) (q (q (q (w 0x14bc5fe888282eb 0x5dc4b28b36830f 0x19243e181870dca 0x1b345d68c010ca6) (w 0x1cac39284cf02ea 0x15320bac52f05ea 0x1f0c59b8743046e 0xfbc01084db0ca6)) (q (w 0x2c240df418788ca 0xe8c07c41bf8042 0x2d4c05780e7028a 0x2440df8753046e) (w 0x39e23283ef030e 0x3e60e783a30a05 0x39c11c89230a05 0x37437840e78a5e))) (q (q (w 0x300413c895081bb 0x11944d684cf02e6 0x14bc1d180f91106 0x374267897081f3) (w 0xe0c29785ed09de 0x2eb407385ed01f2 0x3dc29782f50096 0xdec43b40dd82ea)) (q (w 0x9443c684650ce6 0x20344e586c70a5e 0x133c26d86490f2a 0x1402073c04b0706) (w 0x39c07cc1cf0746 0x10f443b40e78a5e 0xbd412880e71402 0x17b406e817501ee)))))))))) (q (q (q (q (q (q (q (q (q (w 0x201c49840e78a5e 0x8405786d9116a 0x1b4c025852f01f2 0x3dc0ba80dd01ce) (w 0x93a06ec52f05ea 0x39e0db852f039e 0xab402e844b0115 0x176025859508fa)) (q (w 0x253a045c0e701b9 0xbba073c52f0ab6 0x11c41c3804f04ee 0x8e43c68cbe809f) (w 0x15f429780dd0116 0x14bc06e8239144e 0x4f41ac82c08117 0x120414684b5085a))) (q (q (w 0x12c29783e105ba 0x22c416e40dd885e 0x2c29780dd063a 0x22e0c7845f0116) (w 0x22f206ec7b309bd 0xb1a045c08b0a5e 0x317a011c2c10046 0xa610687e50052)) (q (w 0x22a07bc91f0f99 0x5cc2a3408b8472 0x22c17b40f984f2 0x5942cb41758a5e) (w 0x10fc0de8722830f 0x133c2728784836f 0x1c1c119857e837f 0x65c01241c18e16)))) (q (q (q (w 0x9b40aa83f103ab 0x16a426d4155894e 0x9260828024846f 0x17d212ec22700b5) (w 0x11dc0cd427784f2 0xa3602586dc8337 0x121422e81050269 0x17d214ac04b05f6)) (q (w 0x241432484e10986 0x1dbc3ab843d04f2 0x9dc2f642978e5e 0x18213bc4c30042) (w 0xf0c26e429986ca 0x1b6436486cb0466 0x8a411b42a78dba 0x21a40d680248563))) (q (q (w 0xb060d688688567 0x41414c819b0529 0xa5600c80368337 0xdc44a6429980b2) (w 0x1b22163c19b08ca 0x10f44324007800e 0x12c58a876f0e5e 0x184c4ee870a85a3)) (q (w 0x257c26581ff0dea 0x19243e18593101a 0x1b740b982d10ca6 0x1dbc397843d0336) (w 0xb1c58a829701a6 0x12c1b8846506ce 0x1bd4116857483ff 0x5cc21f84650c26))))) (q (q (q (q (w 0x12c58a876f0dba 0x1bd214bc367058e 0x119455c86130d42 0x5cc21f819b099e) (w 0xd9c58a876f0dba 0x12c14b80d30eae 0x15dc3b042d1858e 0x138421786470046)) (q (w 0x1dbc21f83211192 0xd5400683c10096 0x34c0a682d10d4e 0x119425386dd052e) (w 0xb1c58a819b099e 0xc8402582fb06ce 0xafc385402383fe 0xb1c58a876f0046))) (q (q (w 0x8e025819b06ce 0x55203bc0771261 0x5561b28869035e 0x1b720cdc73b0ca5) (w 0x9c07f41ff887e 0x3fe112820e804f 0x31214bc7db0131 0x26436a820f0f72)) (q (w 0x194c3cc812d047a 0xafe14b805910ea 0xafc3e683710f05 0x21d409686510c3a) (w 0x8f414b80590132 0x1662c2804b0b0a 0x74414bc0c5041d 0xb4661a804a857f)))) (q (q (q (w 0x1b62169cc0107b5 0x194c38c86850e76 0x15f428242d58776 0xb860e9832b0726) (w 0xb8402c82d50de1 0x92c2b342d58132 0x306c50b899b0956 0x1e643e1861d1862)) (q (w 0x191c32986510bf6 0x133c1e383bb063e 0x1b52125c221024e 0x1a0426782d30336) (w 0x66e170824b0e2a 0x194c3cc87b90d8d 0xb540cd86ed10fa 0x26402c82e1024e))) (q (q (w 0x9c12c419b8096 0xec13e80b2804f 0x8840bb8a9b0e76 0x203432987c30026) (w 0x1b7426784dd0c92 0x1c743b786f503fe 0xcbc02c819b0d12 0x56c09a40598132)) (q (w 0x56c136419b82f2 0x4c37641f383e6 0x64c09a41ff8e06 0x13e189804e8497) (w 0x138a12cc1790049 0x3e2136c09f1136 0x3dc27140f98886 0xf2c4eb40f78246)))))) (q (q (q (q (q (w 0x191c33386510c3a 0x134459980f285ab 0x54c253800c85d3 0x1bc44f6864885df) (w 0x134402586f501e6 0x17fc32b40f385d2 0xba6268804b078e 0x24b43728311110d)) (q (w 0xdc4175811f07f6 0x4f410f863b10ba 0x19d43718153094e 0x19442b686490f52) (w 0xf04268843b09b6 0xbc45bd86e085e3 0x36428884890916 0x194c3338799168a))) (q (q (w 0xba437a84db0c8e 0x12d2174c43b09a2 0x53425383fb0046 0x1bac14c84c50dc2) (w 0x10243ff832107a6 0xe449642f18d22 0xc9401e850905be 0xf0417886e50542)) (q (w 0x144424384890916 0x1e542b68b4501b2 0x191c32486510cce 0x134433a86e310ea) (w 0xba434880f30876 0x12c62486568073 0x1b1c21d80390dea 0x1b942678c028073)))) (q (q (q (w 0x5c42c800681b3 0x1c1c30d870b08f2 0x2f606980bc81e7 0x2eb2079c0f30775) (w 0x1d445308241017a 0x1f0c3cc818f0db2 0x1c6434282210132 0x1a1438c867900ca)) (q (w 0x21ec31d82eb1716 0x164009822116ee 0x194c32487a901e6 0x85a032c4510776) (w 0x31400740bd81ca 0x5e425e40f3816e 0x10c45d6847b0642 0x11c16c4241820a))) (q (q (w 0x94407980fe85b3 0x3fe43e875c81e7 0x49c3dc85bd0fa6 0x2d8a174c6d901e6) (w 0xba41d3876f06e2 0x274412542eb81e6 0xe641d282dd05d6 0x57456142e985d2)) (q (w 0x2fc108807905d7 0x936126876a85e3 0xd4c1a88bad1195 0xbd4175834485eb) (w 0x2fc36c81e90422 0xba617480f3044e 0x3cc11381e916d5 0x1d7417486a30db2))))) (q (q (q (q (w 0xba410d800e85d3 0x23c484400f84a2 0x139c09381190f52 0x244c41e864909d2) (w 0x1d7426684d310fa 0x1264113871903d2 0x3c3b7838f04a2 0x1b6407982e9006e)) (q (w 0x3c11a8706801f 0x3c28b8706806f 0x5260a4806e81e7 0x10ec12081790565) (w 0x10ec0c28bac8437 0x1c1c130815a830b 0x3c3838139001e 0x832159c6e901e6))) (q (q (w 0x3ca01bc2b3006e 0x3c3838037094e 0x3940a68968806f 0x3c087870681cb) (w 0xeaa007c0370ede 0x15400440378042 0x222c383800f0096 0x5e407486d880ab)) (q (w 0x88402a8127026a 0x12c27780590de2 0x5c4458707001e 0x9a02ac00f0de2) (w 0x9e06983510172 0x5340d582cd04d1 0x1c6434288e881e7 0x1bc402a876f0042)))) (q (q (q (w 0x92c16e410f801e 0x27441fc868300e6 0x43c3a980d306a2 0x1c1c00986a3028e) (w 0x3ce079800f0de2 0x1dbc002865301fd 0x1bc436c80f300aa 0x56c16d4005801e)) (q (w 0x9ea002c0050e0e 0x1f0c3d483fd1502 0x137c1c286530c92 0xfbc00286a30b4e) (w 0x8438c86850db2 0x1bc402a876f045e 0x15c2002c0f3001e 0x11ec25b40f38042))) (q (q (w 0x1c1c24c80f3175a 0x1b64002800f0de2 0x3fe25382da81e7 0x164c16689a70345) (w 0x1cac432803d0ca6 0x1d4c06988b3030a 0x129c07f86a30606 0x1c6434280f3029a)) (q (w 0x1b6400280550ede 0x3ce00786f107de 0x1c6434282070e0d 0x3cc00280550ede) (w 0x1e4400d8208821f 0x11cc23587c30b26 0x7dc0fc80db0ca6 0x2eb447184db1692))))))) (q (q (q (q (q (q (w 0x8438c86850e56 0x8bc07983ef0db2 0x3c37880550ede 0x3340c5401b800a) (w 0x6c1a9804701c2 0x1d4c08781450172 0x1411780f317c6 0x1543b7800f0de2)) (q (w 0x6c22a86a28037 0x1dbc38c868501e6 0x1400786f100aa 0x1cc1448c8c800b) (w 0x1840cb8193035a 0x6e1908355026a 0x1ea462980ed106d 0x170432986490f86))) (q (q (w 0x7a4118802109ba 0xb1c0eb83fe81db 0xd541908179014e 0x3b45d6847b0482) (w 0x4c35189d107de 0x1bc402a876f0e0e 0x3b636c8005001e 0x86c4a9807d0d45)) (q (w 0x8436c80ed0356 0x1f6002800f0de2 0xbfa076c19d027d 0x254c38340f38042) (w 0x1f436c8bad01e6 0x1c6400786f1000a 0x192443240f38d0a 0x3cc35188250efa)))) (q (q (q (w 0x3c37886d9175a 0x116a079c07d000a 0x126425d834f0642 0x1438c86850e0e) (w 0x1dbc03e800f0de2 0x552087c0f300aa 0xd5408f800d019a 0x43c25382511002)) (q (w 0x3607986d90642 0x18ec43283710309 0x1e243be865f0c92 0x1a8c4f08753104a) (w 0x1b6408784a7001a 0x3c37880050462 0x3603e80550ede 0xe2400785a70de1))) (q (q (w 0x1543b78005001a 0x1d3458440058db2 0x2324053400d88de 0x774011896f0326) (w 0xd5419083ff03b2 0x51c082800d0df6 0x25ba006c00508de 0xfe4039800f8496)) (q (w 0x34c0a381050d06 0x16fc006809706a2 0xb64105400d8d92 0xcc363817f016e) (w 0x1ea414e4055800a 0x9e42718649101a 0xdc4413823680fb 0x1b341aa832107fe))))) (q (q (q (q (w 0x11bc0a3810500fa 0x3406f82630452 0x154013407d800a 0x5fc03e809706a2) (w 0x37c01982630d8e 0x360a38005001a 0x4c2013c1d10a01 0x1d8202ac77d0c92)) (q (w 0x10fc03ec04b1016 0x12c38581e902e6 0x34146800d000a 0x29e36086a6801b) (w 0xaf42e785eb0631 0x164c2b682a51366 0x18ac31485d30716 0x105426184d304ee))) (q (q (w 0x5cc01e82791612 0x3ce23788c9087e 0x7845a5874d09c1 0x1bec190842f097a) (w 0x25c464817901e6 0x414237843f02e6 0x1c0c269807681e7 0x1de34981730df6)) (q (w 0x138425e81e11695 0x65c3a68423085e 0x22cc09d814b00de 0x3cc06980770642) (w 0x10fc0b9846f020a 0x32c0068693000a 0x7a4504807c80df 0x140b9843f00de)))) (q (q (q (w 0x1b1c40f843480df 0x1b24006868f0026 0xe94007400d80de 0x41427783e50732) (w 0x10fc0468702801f 0x6c37d406f8dc2 0x192438182a90a56 0xd1413a8411101a)) (q (w 0x4142008177087e 0x25c1a886e1001e 0x154104400f80de 0x5dc00780910037) (w 0x6a007c6e10462 0x1c00786930142 0x3e37081770462 0x17643e184650cf9))) (q (q (w 0x5dc21f81310ca6 0x1564c780af0037 0xc14232821f0ae9 0x10fc02a80970b1a) (w 0x1c2c4c786e102ee 0x30c324400f801e 0x1c0c26984e100ab 0xe3c002806f887e)) (q (w 0x184203bc00d012e 0xbc403b83a50496 0x14006800f00ee 0x231c381400f820a) (w 0x1de1c780a3087e 0x1be002806f0019 0x24c20a81690e2d 0xf40b9846f13d6)))))) (q (q (q (q (q (w 0x1bc1be86770df6 0x192440686530a9e 0x3438184d309c2 0x1421f800f0d26) (w 0x27c13989fe80fb 0x1f4459811501aa 0x194c324854f101a 0xdc41c8837d09c2)) (q (w 0x19dc381806f09a6 0x1a4c03b8097087e 0x414002800d001e 0x12c37a400f8196) (w 0x14504800e80df 0x1f607d813480ef 0x10fc3b084d31939 0x3c03b804b000a))) (q (q (w 0xe442368236801f 0x236077881c80ef 0x229a049ca6b0089 0x2aec3c8804503f2) (w 0x1ea40b6818114d6 0x137403b86490e0a 0x2be0bf88ce80ef 0xe3c06f88270561)) (q (w 0x3c364800d012e 0xa9a061c00508de 0x37c36a84d300fa 0x13bc00786c9001a) (w 0x414061832f000a 0x1da006c00f051a 0x1e2007c2310042 0x203412b841504ea)))) (q (q (q (w 0x85203bc46f02e6 0x23240cd4079846a 0x1f6002846f001a 0x42a061c4330335) (w 0x30c2ba40ef82fe 0x3bc363817d045e 0x6ac002846f00fa 0x10fc2a8407d801a)) (q (w 0x1b741e0876109a6 0x6ac030807d000a 0xb34135407d801a 0x50404440c3829a) (w 0x6ac09a826904ce 0x1f40068239001a 0x138c0de8648801b 0x25c385835d071e))) (q (q (w 0x1b24002843f001a 0x10fc64c84e280fb 0x1d7a044c07d000a 0x1b742378229104e) (w 0x25c00680050112 0x3c370407d80fa 0x3e21f86f90cee 0x87c38184d300d1)) (q (w 0x1b24385800f0ff2 0x3e006800506ba 0x3c0028beb1139 0x8741b7853e8113) (w 0x19942c581c3034a 0x7a411283890502 0x334006800508de 0x58c0078bd9041e))))) (q (q (q (q (w 0x22403e80bf0422 0x10fc394808c8113 0x22600780050112 0x79c3b483c90ec1) (w 0x9f401d812710ce 0x17ec3cc87c3101a 0x191c32986490166 0x5dc21f8a9b1802)) (q (w 0x1437a80210442 0x1c74344832f001a 0x1d8448b887c8077 0x2fc21f821102c6) (w 0x1404486a70076 0x16ea01dc00f00fa 0xd4c16986491686 0x5f4237803319ae))) (q (q (w 0x1f45f386c70042 0xec36e80050d1e 0xec34780af001e 0x154271400f80fa) (w 0x341ae8389087e 0x28240024033800a 0x2f643d140338066 0x1406281e9087e)) (q (w 0x3409680d10882 0x3c38580130dea 0x10fc2cc403b8066 0xcc385803b00ab) (w 0x1b1a019c00d000a 0xcc36480130522 0x260c12a400f801e 0x13fa019c393042e)))) (q (q (q (w 0x260c013c0270fae 0xcc006403b9326 0x23240154033801e 0x226125863e80fb) (w 0x1f4232898309fa 0x1b841168819012e 0xd9c4d8407d887e 0x1f411e84ff0a02)) (q (w 0x3c4c1800d000a 0x1702019c6930066 0x13fa03ec1270ff6 0x2e0c27e408d8726) (w 0x240e9812f06e6 0x14019800f001a 0x89c21f807c81df 0x7a4006800501de))) (q (q (w 0x41c035407d8066 0xcc02a800f00fa 0x6a019c00d000a 0x115c0a740558152) (w 0x203430e89af12ee 0x1924328854f0f2a 0x20fc09184e30ca6 0x28c2a3827f0706)) (q (w 0x1c0a03ec43f02e6 0x154370803b0ad6 0x10201dc983087e 0x289c4d8404184be) (w 0x1b8411e80ef89fe 0x260c01d80970082 0x87c09785008077 0x166404b87a303a6)))))))) (q (q (q (q (q (q (q (w 0xec00c812d03d2 0x340028033087e 0x42416b4033801e 0xb4413f87e307d6) (w 0x1e645f289050c3a 0x192432881e503da 0x49c27188cb0ca6 0x10cc12c403b844e)) (q (w 0x25e41d183650076 0x140459f847906e2 0x240bf812f09fe 0xee3648673012e) (w 0xcbc339880305ed 0x13fc59f889081e7 0x1b1c0bf80fb944e 0x1401d812f01e6))) (q (q (w 0xcc364800f001a 0x3e09780fa801b 0xce1c4822b09f1 0x10cc5b684650235) (w 0x137464080b28077 0x2f540f98bc881e7 0x3407dc15b03be 0xe245218a6c820f)) (q (w 0x4f2084c46f0466 0x43e0e7810b8a5e 0x9ac030810d0291 0x4360ad82cd03be) (w 0x45631689550269 0x97c3e180e30411 0x1a3c270803b0ca6 0x1344219825102fa)))) (q (q (q (w 0x3408386c70a5e 0x45432340e3800a 0x3429780e31802 0x134400284330802) (w 0x43405e886881c7 0x194c3e184eb059a 0x10cc2a486a709c2 0x278c45f40bd89a2)) (q (w 0x1407180bd0dea 0x1e205ec107001a 0x2f4006807982c2 0x2f40cd800c817b) (w 0x2f648386ec801b 0x1d5a071c21f052d 0x25740754107852e 0x14f417189c8821b))) (q (q (w 0x100c20282730bc2 0x456333800d000a 0x4be00680590d91 0x1b740e7852f04d1) (w 0x232098c12f028a 0x1c2c5b6801708ca 0x4ee006800500b2 0xee297803b00d5)) (q (w 0x1a9c016c0a90059 0x1e5464b8c5b0076 0x194c324862d0f86 0x136c23884690c8e) (w 0x10040be832f16da 0x74c369403b8866 0x1b740e7852f0a06 0x4ec01d8b6d08ca))))) (q (q (q (q (w 0x4c4006817d099e 0x1b72098c28d000a 0x34097813f8116 0x5c04641318262) (w 0x258c23280590e16 0x133c6008649101a 0x992046c005001a 0x5060a282cd17d2)) (q (w 0x34267843f011a 0x39a046c00502fa 0x39e21f817d04be 0x5f405981b50b21) (w 0x1004323862d192e 0x2574324880d087e 0x1f0c01d80e70d4e 0x192440686530b26))) (q (q (w 0x5f400684cf1802 0x5f4046813b000a 0xd7c185403b800a 0x15f404e895f151e) (w 0x140c00d80b108ca 0x5c1c9824504be 0x1c2c33b80650056 0x1924406843f00b2)) (q (w 0x3426780051802 0x5f40a0401b8076 0x1421f800d099e 0x5c02a401b8036) (w 0x14385887b0082 0xb2015c00d00b2 0x732016c0a904a6 0x6ec26581f71376)))) (q (q (q (w 0x164c33e820508e2 0x1f0c55e8649101a 0x5f421f80b30ca6 0x257c21b81148083) (w 0x34002843f099e 0x1960be890e80ab 0x14ec47883cb0ac5 0x6ec0b4843700aa)) (q (w 0x2940fe806503c6 0x187433380b30082 0x164c55e89b30ca2 0x1c74353802d0c8e) (w 0xac01d808b0d12 0x1e5440689eb0036 0x300432987c30c92 0x5f421f800d099e))) (q (q (w 0x22c353895d000a 0x3004329859302fa 0xec00684cf000a 0x32a00dc01b0056) (w 0x164098801b03b6 0x10fc0e5401b801a 0xcf4006402b845e 0x6c016c00508de)) (q (w 0xee1bf829a8037 0xf8a020c10f0dc1 0xd627687f5006a 0xf2c180848b084d) (w 0x191c333862d006a 0x1a444d986510c3a 0x4dc232815f0082 0x1b1c0b989eb12be)))))) (q (q (q (q (q (w 0x19242c9880d0076 0x10cc37584db0ca6 0x14bc0ba8cbf0802 0x1bd437081cf0096) (w 0x34267800500b2 0xd600d86e30cea 0x20344f58ad91249 0x19241ba83850cce)) (q (w 0x30045b689390c8e 0x133c3638173087e 0x1394002846f0dc6 0x10600d8035001a) (w 0x1340d281730389 0x78400a82190d8e 0x53425380c301ca 0x217456b821f0dc2))) (q (q (w 0x19241b8858b0f52 0x6c43a894d0ca6 0x3401a800508de 0x10fc09740158082) (w 0xddc092401b800a 0x177401ac53b078a 0x115c26481f70156 0x187c2bd82090972)) (q (w 0x1f0c406861d009e 0x1924328864f0cce 0x137407986470ca6 0x133c37c86770036) (w 0x54116800502fa 0x4fa00dc00d00b2 0x340028433087e 0x2ac01a80448083)))) (q (q (q (w 0xd44fd8680806b 0x7dc0fc826f08e2 0x2a5422b894f0992 0x203430e87b50412) (w 0x19442fd86670f86 0x137432386530c92 0x140be84cf0082 0x5400d822d001a)) (q (w 0xd6111887a8037 0x197c3e984cf05a5 0x6c002800d0ee6 0x156c172401b802a) (w 0x1b8437a81750a5e 0x10600d800d00b2 0x197c3e98b550179 0x34026c2331036))) (q (q (w 0x5400d8041000a 0x3340d783f88037 0x254c06540418656 0xb400d800d00b2) (w 0x19240258062805b 0x29c00284eb0efa 0x13e01680150036 0x19943e184eb0d1d)) (q (w 0x13c272881b0056 0x14006822d005a 0x13437a402b802a 0xac002800d0096) (w 0x17b200ac0150036 0x63c123401b849e 0x7443fc402b841e 0x3402c80150e16))))) (q (q (q (q (w 0x5943e28b6c805b 0x14016866b0a5e 0x594399404d802a 0x13401680150f56) (w 0x5409c802c809b 0x1d82026c04d009f 0x17542e682a309ae 0x1e54406897713d6)) (q (w 0x191c324827f0bf6 0x10fc60080f90a8e 0x1404886dd02e6 0x134045871d099e) (w 0x136027800d005a 0x5940fd852f0035 0xb40b2804d020e 0x13bc1ae401b802a))) (q (q (w 0xb6006832f0132 0x10cc01681650055 0x11bc2678015126e 0x3400d84e5000a) (w 0x1f4c600817e8057 0x1410f881b0cbe 0x25c14b800d099e 0xb6015801b002a)) (q (w 0x2c0b988bf031d 0x1406280c10da6 0xb40b2820f002a 0x6e00a801b0056) (w 0x562015c23d0029 0x1be4048896712ee 0x2b44f5820f0cee 0x1e54406803b0136)))) (q (q (q (w 0x1b2421f8c010c92 0x6c1c1887b0056 0xcbc04c8005099e 0x1b22015c015001a) (w 0x6c002802b00fa 0x3419780990df2 0x1c2c0db86c88057 0xe0c26780050056)) (q (w 0x3419780990036 0xb611a80148057 0xb5432684ed0fe9 0x27ac3b083c7144a) (w 0x1944406803b0c3a 0x3f421f8c010c92 0x42c344871d0dba 0x342678005005a))) (q (q (w 0x119c015801b0706 0x6dc19789268077 0x8cc00684cf0706 0xee002801b0076) (w 0x13638e807d0db9 0xec01580150486 0x1b72027c0050036 0x1e544e5807d0052)) (q (w 0x5421984db0c92 0xcbc00684cf000a 0x132014c0d10706 0x1402780290116) (w 0xec015801b001a 0xa423785f68053 0xa600d80050076 0x25c38587db10f5))))))) (q (q (q (q (q (q (w 0x54014800d00b2 0x1b4c057868e8057 0x42c46787568077 0xb600a8029005a) (w 0x14bc44188850f19 0xac016869d0d4e 0x432015c0150052 0x27ac0d3881308e2)) (q (w 0x3ac3e0402d887e 0x13607b80d5070e 0x9b433b82ab0e06 0x2034329854f087e) (w 0x194430e8ab70c92 0x48c26780051802 0x257437d404f801a 0x164c40689eb009e))) (q (q (w 0x10fc60086530c92 0x133c00285bf0d92 0xac00680590052 0x14bc3ab404f8036) (w 0x14bc24940558102 0x2c2c1d8897880c7 0x1b74585839f00c6 0x2adc04f802c80c7)) (q (w 0x153c2c9880d0c3a 0x136c32986490ca2 0x48c00684cf0866 0x1d82016c00502e6) (w 0x10fc13682ab009a 0x2034329854f0d12 0x194430e8ab70c92 0x48c26780051802)))) (q (q (q (w 0x2574397404d801a 0x164c40689eb009a 0x300404586530c92 0x18c0b9802d087e) (w 0x54015804f00aa 0x6c00684cf000a 0xbb4381402b8052 0xea016c00d112e)) (q (w 0x1f4c267802d1802 0x8cc0068ac70cbe 0x21c0e3402d800a 0x58c05f820a809b) (w 0x424430868f02fe 0x12434f404f88de 0xec21f89070e4e 0x1394417804d009e))) (q (q (w 0x1f4c3128389099e 0x8cc0068ac70cbe 0x1b52016c02d000a 0x1f4c01682ed1802) (w 0xac1198ac70cbe 0x1400a801b0052 0x1200dc00d099e 0x52014c00d171e)) (q (w 0x16406584a70a2e 0x45a015c01b001a 0x10cc01485bf0382 0x3400284ef002a) (w 0x634005402d8056 0x11c07080cd178e 0x2e1aa80b7028e 0x2c01dc23300d1))))) (q (q (q (q (w 0x5419780990d92 0xac00684cf000a 0x1b22005c01b005a 0x25a023c43f01be) (w 0xc84217800b0312 0x6c016801506aa 0x192430487028017 0x1bec5c0809700ee)) (q (w 0xa42df86c90016 0x3443d84cf008e 0xac237801b002a 0x129c05d400b800a) (w 0xa600d800b002a 0x5400d81870015 0x133c014868f0076 0x2e006802b000a))) (q (q (w 0x6c00c80c90869 0x2c197800d000a 0x55c0ae89908017 0x34c0628b87008e) (w 0x54006802b000a 0x6c0058097069e 0x8cc02381568053 0x34002801b0052)) (q (w 0xb2400240298056 0x38c078402d801a 0xb400a80970e06 0xee002802b001a) (w 0xec26d82331661 0x2c01686fb087a 0xac00684cf0052 0x5400d8613000a)))) (q (q (q (w 0x2e03f826c800b 0x3632385fb1799 0x112200ac4090009 0x1200dc005055a) (w 0xa2c0024029851e 0xb623e80048057 0x1201dc4210009 0x11fc00240478832)) (q (w 0x13600a82868093 0x12027c0150509 0x60c0024055889a 0x18e20e800480b3) (w 0x12032c4770009 0x2974002406990f2 0x1f6626800480ef 0x1203fc9f90009))) (q (q (w 0x96c00240878c1e 0x23665480048117 0x1204cc2ad0009 0x1f84002409b8e92) (w 0x27e1b48004813b 0x12056cca30009 0x33c00240af90de 0x2ce1e980048163)) (q (w 0xaea05bc34d0009 0x25fc0024015802a 0x2f63a580048177 0x1205fc5450009) (w 0x23fc00240c18596 0x3263f680048187 0x12067c2930009 0x36c141400580ba)))))) (q (q (q (q (q (w 0x1ea432987c3045e 0x17601084df0c92 0x251c221803d17a5 0x5e404c88d681ab) (w 0x36c00a80d481bf 0x19cc33d846b08e6 0xcf4117802f0002 0x194c3e180210106)) (q (w 0x643a86490f52 0x1c3a017c1d31021 0x20e137827101aa 0xd0206acb39000d) (w 0x8bc32986490f86 0x1600b800481c3 0x1bac3bd805d0d39 0x3960bf87f081c7))) (q (q (w 0x11a073c5c9009d 0x240c23282750132 0x3ae110805a808f 0x2582078c9e70dc1) (w 0xc8408180b103ba 0x3ce21784a7023e 0x47c19080b10aa9 0x1c402d40b1894e)) (q (w 0x8a402d40718d92 0xfe4076802480b7 0x964c7839b00e6 0x1c4c33f80e30ead) (w 0x1bb2076c01b01c7 0x13944f78919045e 0x1d8207cc42f099e 0x5bc10284c91232)))) (q (q (q (w 0x1bd435386dd0152 0x191c21780ed01f2 0x133c26f86530f86 0x3e648c86ec81db) (w 0x133c00d80e309bd 0x1b1c09586e481c7 0x27bc32985930d22 0x133c26f84e51296)) (q (w 0x133c27289ef045e 0x1b7405485b881fb 0x3f437a86a70e5e 0x76c071c0ed01c6) (w 0x164c3d4876c81db 0xada07ec6530c92 0x38c076801b0532 0x21d41b1864881db))) (q (q (w 0x40e00d86eb0d22 0x1d0c3be864910e9 0x2b344f0801b0da6 0x2092081c01b0206) (w 0x137c083c6530f86 0x1bd405386dd099e 0x38e07680e30206 0x5bc01b40ed8336)) (q (w 0x40e0838170806f 0x6c083c00906b9 0x10d4347410981da 0x38c084833a8217) (w 0x25c22080f1127a 0x13a071c01b01da 0xb9c00e83170f4a 0xcdc512864d13e6))))) (q (q (q (q (w 0x17bc30b86590666 0xaac37683c71232 0x1bac1c084e5085e 0x38c079804f8036) (w 0x104c14f84d681db 0x152c32384870bf6 0x3ce00d874f10fa 0x169c4934109885e)) (q (w 0x4241c0822f021b 0x2d2076c0ed0036 0x38c0a280ed06aa 0x1d8446680b0816b) (w 0x2c60cd80e3016a 0x1bd4272809901f1 0x1b9436389470c8e 0x235a05ac4cf0162))) (q (q (w 0xf0408885db0952 0x1d4540892506e2 0x4f410f830d0c76 0x13943718099094e) (w 0x19243d486470cce 0x6c37586c7128e 0x1bd405a84cf0dca 0x1e2a05ac0b101c6)) (q (w 0x8bc0798381161a 0xca204cc0b50132 0x26436e872f001a 0x2842006c0b50162) (w 0x38c006849d00ce 0x13c37a400d8336 0x6c1c4810c809f 0x32043ab4067845a)))) (q (q (q (w 0x6c02780670133 0x13e0718953001a 0x139422182330c19 0x133c37a86c70dca) (w 0x19c5bf809880cf 0x38c02789530036 0x1b82006c19b001a 0x13e00d86f500b6)) (q (w 0x6c02780eb01a9 0x14419d404f801a 0x14600d86f50dc2 0x6c00681070675) (w 0x14c19d405b809e 0x16c0288ac9000e 0x3600d800d009e 0x1db2027c0bd0c85))) (q (q (w 0x13c215844309ca 0x194c32485930f52 0x110443d807109be 0x133c006801b0286) (w 0x137a028c00d022e 0x22ec394875f008e 0x25c1ae83810032 0x340a1801b0882)) (q (w 0x3408b80510676 0x7ec25385ec8033 0x6c119826113ee 0x13c252872e808f) (w 0x1d5c35386dd0146 0x11e267801b008e 0x11c04b83970881 0x6ac28b40478036))))))))) (q (q (q (q (q (q (q (w 0x11c02780de80a3 0x190a00cc019001a 0x8d43f84047815a 0x340238018809f) (w 0x72200cc175001b 0x11e00d800d0726 0x1b84023822d000d 0x6c00680570032)) (q (w 0x940d4896080a7 0x2412e89e9131e 0x16e04f801b0dc2 0x3ac1aa80250659) (w 0x16c11680070012 0x14c006801b008e 0x2402540078032 0x6c00680050dc2))) (q (q (w 0x9a002c0070032 0x1904006400783a2 0x231c20b4005800a 0x361668aec8013) (w 0x1a3c04a80a512e5 0x13e427a86cb0ce6 0x194c3e185a71222 0x134426f86490f52)) (q (w 0x30200cc005045e 0xd4c05c807d015e 0x1200dc0550052 0xbf2012c2cd0f42) (w 0x56c03040278056 0x292437683c1078e 0x643484029956a 0x137c328861d0052)))) (q (q (q (w 0x9400283890d0e 0x1b7421d87de8033 0x9400c86a70dea 0x1403c8019800a) (w 0x3340b08a188053 0xae00280290656 0x8c4015892701f5 0xae01480250d8e)) (q (w 0x11e00287790c75 0xac119838901f6 0x3ea015c029004a 0x8cc072843b037e) (w 0x941c480290056 0x2443a1402b800a 0x1fa029c3530136 0xdc407d8a250622))) (q (q (w 0x19443e1861d00a6 0x1b7421d81710ca6 0xaa4014802506a6 0x1401586f50ec2) (w 0x1b7421d817080a7 0x1d5c1ab87950c92 0xac01286f500a6 0xa6014804f000a)) (q (w 0x17743e1817b0971 0x11ac32981f70f22 0xcf443a88950c3e 0x1bac1d780250462) (w 0xe4434e867f0e26 0x2cc012838f06fa 0xac03680248057 0x194c0a886488057))))) (q (q (q (q (w 0x134426f861f112a 0x40a027c0050462 0x1a7437586d30876 0x231a029c005004a) (w 0x1a4437683af11c2 0x18202dc005004a 0x103423280c30582 0x230c270843b0d1e)) (q (w 0x13440d5805b159a 0xa41198053071e 0xac0598005004a 0x8cc4fb80808057) (w 0xac0148025094e 0x39c3fe40538166 0x14c028405b811e 0xef2015c0290056))) (q (q (w 0x15417982ef06ca 0xd54012811f0642 0x2cc028c2a90052 0xda015c02b000a) (w 0x9411686dd0876 0x1401586a70dea 0x65401580b30eae 0xb1401880d6806f)) (q (w 0x154154833904ea 0x9405180290642 0x19242a78795000a 0x1b7421d84e30ca6) (w 0xac35380370eae 0x2cc0028051000a 0x1cd2012c00508ea 0x172014c52f005a)))) (q (q (q (w 0x1cbc34b870f0cf6 0x139407e84da8057 0x1b9434886c70772 0x1426a80250dea) (w 0x40b5869e8063 0x137432385fb1862 0x213400284d50772 0x137401586470bf6)) (q (w 0x1426a80250772 0x5ac37640018062 0xde00280318dca 0xee41c48231037d) (w 0x1ec0d94051800a 0x17ec2c9861d0baa 0xdd41c2846b0916 0x152c32386530ca2))) (q (q (w 0x2a1c0b780471692 0x1c3c33d86cd0e4e 0x8bc01283b909aa 0x11e012872f000a) (w 0x5ac0f580510ec1 0x140128037008e 0x12000c001006f 0xa400040478b36)) (q (w 0x1401280308003 0xe0411781be8063 0x2a44b686dc80a3 0x194c2a780510d4e) (w 0xc4015843909b6 0x1400084d5004a 0x62000c029006e 0x6014800101f6)))))) (q (q (q (q (q (w 0x32b42ef80a1009d 0x244c23584730bf6 0xcf4150877b0c8e 0x1a3c43284e5045e) (w 0x1b1c36686730d96 0x402583b90dba 0x1401286d509a2 0x9d434c803a8033)) (q (w 0xfcc15a81f10966 0xf041fc83fb0622 0x15b442e84650a6a 0x192432883710f52) (w 0x1b3415084db037e 0x1344012822f0772 0x1436384a702a6 0x1b5400c804b0dba))) (q (q (w 0x20c34a40198002 0x76a014c00509a2 0x11ac23981f70126 0x8bc446819f0412) (w 0x1bb4015c16f01c2 0x194c2c987c30002 0x10ec43286490f52 0x1401280190052)) (q (w 0x1401280d88063 0x1f0c000802b0062 0x19243d486530b26 0x64014843b10ca) (w 0x76a014c005004a 0x40c037402b8002 0x4053843b0056 0x64014802b800a)))) (q (q (q (w 0x1bb428580388053 0x1401286e509ca 0x1c4c1a880408063 0x129c07f83bf0126) (w 0x2d24239846b02a6 0x1ea431d837103ee 0x67c11788650c92 0x1f0c2c9888d0412)) (q (w 0x5bc11788650ca6 0x4002843b0062 0x176a018c0290032 0x5bc21d84d117d2) (w 0xa4018806f000a 0x3d200cc0010032 0x80c2658135090e 0x1f0c36a800d0142))) (q (q (w 0x1b3434784e10ca6 0x1344363822f0772 0x9400080190356 0xf040234029800a) (w 0xc40d580608063 0x191c37680250dca 0x1344014843b09c2 0xc600280190002)) (q (w 0x4d424380f50d3d 0x20943db86970996 0x10ec27086530f86 0x34118800509a2) (w 0x640d580290062 0x1b92006c0250002 0x134426d8647055e 0x4015828c8033))))) (q (q (q (q (w 0x60008953001a 0x14e400a85e70015 0xb7c1198a8114d6 0x620580008017) (w 0x437280130df5 0x1bd4009870a801b 0x17437040158002 0x9600086f90cee)) (q (w 0x4c3718675040d 0xa6000887b004a 0xf34005822f0f8d 0xa8429a8509064a) (w 0x1b84364803d03fe 0x19243d4832f0df2 0x10e426d86510ada 0x1405984d5001a))) (q (q (w 0x7bc0d0400b8002 0xc941e782df0ac2 0x7fc15085350a12 0x2b7c33a86c7007a) (w 0x164c2b6800b0026 0x191c32986510cce 0x2cc006843909b6 0x21ec26a84e50052)) (q (w 0x74a005c001000a 0x12c37080bb006a 0x443d800b002a 0x16640178c06801b) (w 0x194c3cc86c70876 0x34009812d1626 0x2c00a804b005a 0x2e000800510f6)))) (q (q (q (w 0x9400a8bfd0175 0x2a426a84df0c92 0xc0c065400d800a 0x3c437c8677001a) (w 0x21ec00580970532 0x9841ae400b8002 0x81a006c00109de 0x153c4ca85270d96)) (q (w 0x4b443a86530f32 0x36000887b001a 0x10ec1b880f70e05 0x1a200ac0050002) (w 0xafc00a80b71332 0x21ec005870b0d92 0x84a00ac001001a 0x194c10f8593133a))) (q (q (w 0x7a427180c50f46 0x4b436e843b0b32 0x96000800510f6 0x285c55b82c307d5) (w 0x7940f687990c3a 0x194433986cb0d9a 0x138c2cc88cb0ca6 0xb74228807d0772)) (q (w 0x4b41b883b1073e 0x9415f8227005a 0x54005800d10f6 0x1662014c001000a) (w 0x2dc0bf802b8876 0x5401282bf0052 0x56002800b001a 0x164c3d4876d0d91))))))) (q (q (q (q (q (q (w 0x10e426d86530c92 0x135438586fb09ca 0x21ec00a80b30096 0x932012c001000a) (w 0x29ac3d189950d96 0x44c09087b91102 0x2c114885d08e6 0x1ea4329854f0f32)) (q (w 0x2cc1dc84e30c92 0x14000802510f6 0x58c3c081908053 0xa3401e81e90346) (w 0x1e642c980290a46 0x941dc84e30ca6 0x2c43d80150166 0x2da00ac001000a))) (q (q (w 0x9600081d1048a 0x21c057808b1585 0x12014c02d00aa 0xa42158417185e) (w 0x34220800b004a 0x42c54386470bf6 0x1400080150532 0x21ec085843b0362)) (q (w 0x40028015012e 0x96107800a801b 0x91c02c87b100c5 0x1e5402a80250122) (w 0x42c0058a870c92 0x140008015012e 0x943b6842a804b 0x194c2c9843b09ca)))) (q (q (q (w 0x32c54386490f52 0xa64085887b001a 0x8940008005002a 0x2a1c32483630016) (w 0xa6400680cb0216 0x1443d8015012e 0x2664501400b8002 0x12006c0010b1a)) (q (w 0x137c3818647190a 0x426880b30df6 0x2240344015800a 0x46a012c0011306) (w 0xb400386e102de 0x1b241ae843b1306 0x105a003c0050002 0x1c364843b0ad6))) (q (q (w 0x5404b86930016 0x802003c001000a 0x774013402980e6 0x7d4042802912de) (w 0x30c25a8193032e 0x41908055020a 0xfec0cb8042804f 0x19416e80730492)) (q (w 0xc8401380230092 0x922011c00b020a 0x76411d40278326 0x10c013835b0002) (w 0x8c215823f03aa 0x10ec27086470bf6 0x41400a84d10d92 0x14000800b000e))))) (q (q (q (q (w 0x1b2421d80088047 0x25c1c786930146 0x32c01180050002 0x1e0008015000e) (w 0x1bb2004c0e90d1d 0x17ec05986e5141a 0x142688b130c8e 0x1a5c3f784de802b)) (q (w 0x1c00a80130166 0x25ca009c00509a2 0x244c48884f90156 0x8e002861f09a2) (w 0xa5404b813301e1 0x4003801300ae 0xa642284288027 0x31a017c1130025))) (q (q (w 0x12018c005098e 0x5fc00740358056 0xd4009800b0dba 0x3e0178007112e) (w 0xbc11381270011 0x26002800f000e 0x3a4009817f15d9 0x1c01782270242)) (q (w 0x2424023400f800a 0x46401889130722 0x1a3c6588bef181a 0x10e434f802f14d6) (w 0x1ea454080b30d2e 0x194c324862d0f32 0x134400584df0c8e 0x22ec053866f0d2a)))) (q (q (q (w 0x1c00780090d82 0x4740184009800a 0xc543478cb116f6 0x236c00e805b0872) (w 0x2c1c089ef120a 0x22ec3378695012e 0x18b4004829509de 0x1ea432987990c8e)) (q (w 0x137c328861d0c92 0x4002800709a2 0x3c005805e801f 0xb3c2db85390b06) (w 0x23c34a80751502 0x40404b84ef1176 0x194c3cc8cb116f6 0x19243d482950d1e))) (q (q (w 0x2400384d109be 0xc2007c001000a 0x40400787bd181a 0x1a3c21d8cb116f6) (w 0x192431687990f52 0x137c45d86470ca6 0x25c268800b09de 0x1c00482950cde)) (q (w 0x1102005c001000a 0x1c14a800b00d6 0x322003c0010012 0x3440034009805a) (w 0x3e00086c88017 0x134423983850561 0x441044013800a 0x2c15c803f02f6)))))) (q (q (q (q (q (w 0x2c00f804c8017 0x9ec4e785c90aae 0xee436686cb0026 0x1ea42b68a810d8e) (w 0x194c32486510f86 0x8a419784d109be 0x3c00380050036 0x22340dc80328017)) (q (w 0x192426487c30f52 0x17f44c386370ca6 0x1b1c010822909be 0xa005c00f0016) (w 0xa84390400383d2 0x19d437286ed0d7a 0x2a0408e80030dc6 0x2dec0098a6101b6))) (q (q (w 0x6c1ae82291962 0x1e64323862d09de 0x19243d486530b26 0x14268843b09b6) (w 0x1b82001c0070002 0xc01a83890b4e 0x1c04e80010016 0x1b1c0e980ba8007)) (q (w 0x4600186dc8017 0x27243df400b8016 0x199c18984870326 0x7b432380dd0252) (w 0x1b342e084dd0f4e 0x25e4228807d0772 0xec427f86730d96 0x2ec00b80cf06e2)))) (q (q (q (w 0x89c008802d0d8e 0x2c268800f024e 0x2894012400b800a 0xa8448585dd0626) (w 0x1f0c30e87030f5e 0x191c32986510bf6 0x114410f80bf128e 0xdc40e9863f01de)) (q (w 0x1b8438580bb002e 0x134400186f90cee 0x4600080050016 0xe00182e10de9) (w 0xc0b78b4b150d 0x2c00881e90876 0x2c008802b000a 0xe003809d000a))) (q (q (w 0x51c1c88045009d 0x9c1fb81bf079a 0x11441d083110782 0xd1413a8077056a) (w 0xa84001832b06a2 0x1429586510ada 0x414125400b800e 0xdc41d281bf12de)) (q (w 0x1bec38181670016 0x10ec33b86f90166 0x2ce4385832b001e 0x1400080030dc2) (w 0x44016800c8023 0x1f0c014400d8006 0x14ac32386530c5a 0x2cc37d87030542))))) (q (q (q (w 0x10ec37084d11672 0x140068091001e 0x343ea80090002 0x234647800a8003) (w 0x26003800306a2 0x241b8802301a5 0x19243e187a90daa 0xee436684dd0ca6)) (q (w 0x1b7433986cb17ce 0x134400180b30d8e 0xc02580050002 0x2421d80188013) (w 0x12005c0050166 0x4005800d91ba 0xe4402740098012 0x19243d48b3d14d6))) (q (w 0x1b2c1dc86dd09ba 0x134405986c70ce6 0x2e400081990122 0x12c00380050012) (w 0x3400a40038006 0x1c04e80030002 0xe0b080048003 0xc10e80011471)))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2481618 : (runProg 6 (evenMask 217) (s2481618,get4 s2481618 0) p2481618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h28 h44 h56 h58 h60 h64 h84 h89 h91 h92 h93 h95 h105 h107 h120 h123 h125
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u27 := (R u91 Z1341 91)
  have u83 := (R (R (R (R u91 (R Z1389 u89 89) 91) u92 92) u95 95) u123 123)
  have u75 := (R (R (R (R u91 (R Z1390 u89 89) 91) u92 92) u95 95) u123 123)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u73 := (R u105 (R u75 (R u65 Z428 65) 75) 105)
  have u11 := (R u75 Z493 75)
  have u19 := (R u83 Z917 83)
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have good : Claims4 f s2481618 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1310 u28 28) u58 58),(R u57 Z2490 57),Z3722⟩,⟨(R u7 Z344 7),Z1732,(R u120 Z2793 120),(R Z3923 u107 107)⟩,⟨(R u7 Z713 7),(R u37 (R u7 Z1962 7) 37),(R (R Z3207 u122 122) u125 125),Z4070⟩,⟨Z884,Z2341,Z3458,Z884⟩⟩,⟨⟨(R u65 Z64 65),(R u22 Z1511 22),(R Z2593 u122 122),Z3764⟩,⟨Z452,Z1773,Z2850,Z3953⟩,⟨Z770,(R u120 Z2054 120),(R u120 Z3292 120),Z4103⟩,⟨(R (R Z995 u19 19) u28 28),Z2362,Z3531,(R (R Z995 u19 19) u28 28)⟩⟩,⟨⟨Z163,Z1538,Z2663,Z3830⟩,⟨Z483,Z1865,(R u57 Z2919 57),Z3975⟩,⟨Z794,(R u105 Z2150 105),Z3324,Z4121⟩,⟨(R u22 Z1097 22),Z2382,Z3619,(R u22 Z1097 22)⟩⟩,⟨⟨(R u7 Z311 7),Z1647,(R u101 Z2742 101),Z3877⟩,⟨(R Z598 u92 92),(R u37 Z1907 37),(R u60 (R (R (R Z3076 u28 28) u44 44) u58 58) 60),Z4019⟩,⟨(R u83 (R u65 Z849 65) 83),(R u37 Z2278 37),Z3382,(R Z4145 u107 107)⟩,⟨Z1182,Z2439,Z3668,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1314 u28 28) u58 58),Z2541,Z3743⟩,⟨(R u71 Z368 71),Z1749,Z2817,Z3935⟩,⟨(R u7 Z725 7),(R u101 (R u71 Z1988 71) 101),Z3225,Z4074⟩,⟨(R (R Z913 u84 84) u86 86),Z2345,Z3477,(R (R Z913 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z69 65),(R u22 Z1515 22),(R Z2618 u19 19),Z3782⟩,⟨Z456,(R (R (R Z1817 u67 67) u97 97) u107 107),(R u120 Z2895 120),Z3959⟩,⟨Z775,Z2059,(R u120 Z3299 120),Z4107⟩,⟨(R (R Z1049 u5 5) u29 29),Z2368,Z3566,(R (R Z1049 u5 5) u29 29)⟩⟩,⟨⟨Z185,(R Z1552 u86 86),Z2676,Z3859⟩,⟨(R Z488 u73 73),Z1870,(R u57 Z2925 57),(R Z3984 u84 84)⟩,⟨Z798,(R (R (R Z2193 u11 11) u41 41) u44 44),Z3333,Z4129⟩,⟨(R u22 Z1101 22),Z2389,Z3635,(R u22 Z1101 22)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1655 u92 92) u95 95),(R u22 Z2760 22),Z3881⟩,⟨(R (R Z647 u69 69) u73 73),(R u37 Z1912 37),(R u57 Z3111 57),Z4024⟩,⟨Z868,(R u101 Z2311 101),Z3388,Z4151⟩,⟨(R u22 Z1193 22),(R (R Z2460 u44 44) u64 64),Z3690,(R u22 Z1193 22)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z2565 u58 58),Z3752⟩,⟨Z440,Z1753,(R Z2831 u56 56),Z3942⟩,⟨(R u71 Z746 71),Z2011,(R Z3234 u64 64),Z4082⟩,⟨(R u91 (R u83 Z961 83) 91),Z2349,Z3512,(R u91 (R u83 Z961 83) 91)⟩⟩,⟨⟨Z141,Z1519,Z2647,Z3799⟩,⟨Z460,Z1831,(R u120 Z2903 120),Z3966⟩,⟨Z779,Z2135,Z3306,Z4113⟩,⟨(R (R Z1072 u69 69) u86 86),Z2372,Z3608,(R (R Z1072 u69 69) u86 86)⟩⟩,⟨⟨(R Z269 u5 5),Z1606,Z2700,Z3863⟩,⟨Z546,(R u101 Z1889 101),(R u60 (R u57 Z3001 57) 60),(R Z3989 u84 84)⟩,⟨Z802,Z2262,Z3341,Z4133⟩,⟨(R u7 Z1143 7),Z2404,Z3651,(R u7 Z1143 7)⟩⟩,⟨⟨Z334,(R u37 (R u1 Z1672 1) 37),(R u22 Z2772 22),Z3897⟩,⟨Z678,(R u101 Z1932 101),(R (R Z3179 u58 58) u64 64),Z4028⟩,⟨(R u22 Z876 22),Z2329,Z3415,Z4157⟩,⟨(R u120 Z1217 120),Z2465,Z3708,(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R u93 Z1497 93) u95 95) u125 125),(R (R Z2588 u113 113) u122 122),Z3759⟩,⟨Z446,(R Z1760 u97 97),(R u120 Z2839 120),Z3949⟩,⟨Z761,(R Z2035 u56 56),(R (R (R Z3259 u95 95) u123 123) u125 125),Z4091⟩,⟨Z989,Z2356,Z3524,Z989⟩⟩,⟨⟨Z159,(R u93 Z1530 93),(R u60 Z2655 60),Z3821⟩,⟨Z479,(R Z1842 u44 44),(R u120 Z2908 120),Z3971⟩,⟨Z787,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3318,(R Z4117 u107 107)⟩,⟨(R u22 Z1089 22),Z2378,Z3613,(R u22 Z1089 22)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R (R Z1629 u28 28) u64 64),(R u37 Z2716 37),Z3873⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),(R u101 Z1896 101),(R u57 Z3013 57),(R Z3993 u84 84)⟩,⟨Z811,(R (R Z2272 u107 107) u124 124),Z3372,Z4139⟩,⟨(R u71 Z1165 71),Z2418,Z3661,(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z340 7),Z1726,(R u120 Z2781 120),Z3911⟩,⟨Z701,(R u101 Z1938 101),(R (R Z3184 u58 58) u64 64),Z4065⟩,⟨Z880,Z2335,Z3437,Z880⟩,⟨(R u57 Z1245 57),Z2484,Z3715,(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R Z1311 u28 28) u58 58),(R u57 Z2493 57),Z3724⟩,⟨(R u71 Z362 71),Z1734,Z2796,Z3925⟩,⟨(R u7 Z714 7),(R u37 (R u7 Z1971 7) 37),(R Z3208 u125 125),(R Z4071 u107 107)⟩,⟨Z899,Z2342,Z3469,Z899⟩⟩,⟨⟨(R u65 Z65 65),Z1512,Z2594,Z3776⟩,⟨Z453,Z1788,Z2858,Z3954⟩,⟨Z771,Z2055,Z3293,Z4104⟩,⟨(R Z996 u28 28),Z2365,Z3534,(R Z996 u28 28)⟩⟩,⟨⟨Z164,Z1539,(R u60 Z2667 60),Z3833⟩,⟨Z484,Z1866,(R u57 Z2920 57),Z3978⟩,⟨Z795,(R u105 Z2152 105),Z3327,Z4122⟩,⟨(R u22 Z1098 22),Z2383,Z3620,(R u22 Z1098 22)⟩⟩,⟨⟨(R u7 Z312 7),Z1652,(R (R Z2748 u113 113) u125 125),Z3878⟩,⟨(R (R Z625 u5 5) u29 29),(R u37 Z1908 37),(R (R u60 (R (R (R Z3078 u28 28) u44 44) u58 58) 60) u64 64),Z4020⟩,⟨Z864,(R Z2299 u41 41),Z3384,(R Z4146 u107 107)⟩,⟨(R u22 Z1183 22),(R (R Z2456 u44 44) u64 64),Z3670,(R u22 Z1183 22)⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R (R Z1335 u89 89) u92 92),Z2560,Z3745⟩,⟨(R u71 Z370 71),Z1750,Z2824,Z3937⟩,⟨(R u75 (R u71 Z736 71) 75),(R u101 (R u71 Z1997 71) 101),Z3231,Z4077⟩,⟨(R u91 (R u83 Z954 83) 91),Z2346,Z3481,(R u91 (R u83 Z954 83) 91)⟩⟩,⟨⟨(R u65 Z71 65),Z1516,(R Z2619 u19 19),Z3783⟩,⟨Z457,Z1818,(R u120 Z2896 120),(R Z3960 u84 84)⟩,⟨Z776,(R u121 (R u105 Z2096 105) 121),Z3300,Z4108⟩,⟨(R u93 Z1060 93),Z2369,Z3568,(R u93 Z1060 93)⟩⟩,⟨⟨(R (R Z188 u67 67) u84 84),Z1562,(R u120 Z2679 120),Z3860⟩,⟨(R Z491 u73 73),(R u37 Z1874 37),(R u57 Z2927 57),(R Z3985 u84 84)⟩,⟨Z799,(R (R (R Z2194 u11 11) u41 41) u44 44),Z3335,Z4130⟩,⟨(R u22 Z1102 22),Z2392,Z3641,(R u22 Z1102 22)⟩⟩,⟨⟨(R u71 Z322 71),(R Z1656 u95 95),(R u22 Z2762 22),Z3883⟩,⟨Z652,(R u37 Z1913 37),(R u57 Z3116 57),Z4025⟩,⟨(R u22 Z869 22),(R u105 (R u101 Z2313 101) 105),Z3390,Z4152⟩,⟨(R u22 Z1194 22),(R (R Z2461 u44 44) u64 64),Z3691,(R u22 Z1194 22)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1339 u89 89) u122 122),(R Z2566 u58 58),Z3756⟩,⟨Z441,Z1754,(R u120 Z2833 120),Z3945⟩,⟨(R u75 (R u71 Z749 71) 75),Z2022,(R Z3235 u64 64),Z4085⟩,⟨(R (R u83 (R Z966 u67 67) 83) u84 84),Z2351,Z3515,(R (R u83 (R Z966 u67 67) 83) u84 84)⟩⟩,⟨⟨Z155,(R u22 Z1520 22),(R u60 Z2649 60),Z3801⟩,⟨Z462,Z1834,(R u120 Z2904 120),Z3968⟩,⟨Z780,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u120 Z3310 120),Z4114⟩,⟨(R u22 Z1080 22),Z2373,Z3609,(R u22 Z1080 22)⟩⟩,⟨⟨Z284,Z1609,(R u37 Z2703 37),Z3864⟩,⟨Z557,(R u101 Z1891 101),(R u60 (R u57 Z3002 57) 60),(R Z3990 u84 84)⟩,⟨Z803,Z2264,Z3351,Z4134⟩,⟨(R u7 Z1149 7),Z2406,Z3653,(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z335 7),(R u37 (R u1 Z1678 1) 37),(R u22 Z2773 22),(R Z3899 u84 84)⟩,⟨Z697,(R u101 Z1933 101),(R (R Z3180 u58 58) u64 64),Z4029⟩,⟨(R u22 Z877 22),Z2330,Z3432,Z4160⟩,⟨(R u120 Z1228 120),Z2479,Z3710,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R Z2589 u113 113) u122 122),Z3760⟩,⟨Z447,(R Z1761 u97 97),(R u120 Z2841 120),Z3950⟩,⟨Z764,Z2048,(R (R (R Z3260 u95 95) u123 123) u125 125),Z4093⟩,⟨(R (R Z991 u19 19) u28 28),Z2358,Z3525,(R (R Z991 u19 19) u28 28)⟩⟩,⟨⟨Z160,(R u93 Z1532 93),(R u60 Z2656 60),Z3823⟩,⟨Z480,(R Z1843 u44 44),(R u120 Z2909 120),(R Z3972 u107 107)⟩,⟨Z788,(R (R Z2142 u41 41) u58 58),Z3319,Z4118⟩,⟨(R u22 Z1091 22),Z2379,Z3615,(R u22 Z1091 22)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z1631 u28 28) u64 64),Z2722,Z3874⟩,⟨(R (R Z572 u28 28) u44 44),(R u101 Z1901 101),(R (R u60 (R (R Z3073 u44 44) u58 58) 60) u64 64),(R Z3994 u84 84)⟩,⟨(R Z833 u19 19),(R (R Z2273 u107 107) u124 124),Z3373,(R Z4140 u107 107)⟩,⟨(R u83 (R u71 Z1167 71) 83),(R Z2430 u107 107),Z3663,(R u83 (R u71 Z1167 71) 83)⟩⟩,⟨⟨(R u7 Z341 7),Z1727,Z2784,Z3915⟩,⟨Z702,(R u101 Z1939 101),Z3200,Z4067⟩,⟨(R u22 Z881 22),Z2336,Z3439,(R u22 Z881 22)⟩,⟨Z1288,Z2485,Z3716,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z1312 u28 28) u58 58),(R u57 Z2497 57),Z3739⟩,⟨(R u71 Z363 71),Z1735,(R Z2804 u86 86),Z3927⟩,⟨(R u7 Z719 7),(R u37 (R u7 Z1973 7) 37),(R (R Z3209 u122 122) u125 125),Z4072⟩,⟨Z910,Z2343,Z3470,Z910⟩⟩,⟨⟨(R u65 Z67 65),Z1513,Z2615,Z3778⟩,⟨Z454,Z1791,(R u120 Z2887 120),Z3955⟩,⟨Z772,(R u120 Z2056 120),Z3294,Z4105⟩,⟨Z1023,Z2366,Z3563,Z1023⟩⟩,⟨⟨Z178,Z1542,(R Z2670 u56 56),Z3854⟩,⟨Z485,Z1867,(R u57 Z2922 57),Z3979⟩,⟨Z796,(R Z2169 u122 122),Z3328,Z4123⟩,⟨(R u22 Z1099 22),Z2385,Z3632,(R u22 Z1099 22)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1653 u92 92) u95 95),Z2753,Z3879⟩,⟨(R u93 Z628 93),(R u37 Z1910 37),(R u57 Z3106 57),Z4022⟩,⟨(R u22 Z865 22),(R u101 Z2304 101),Z3385,Z4147⟩,⟨(R u22 Z1184 22),(R Z2457 u44 44),Z3675,(R u22 Z1184 22)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1336 u89 89) u92 92) u122 122),(R Z2562 u58 58),Z3746⟩,⟨Z386,Z1751,(R Z2829 u56 56),Z3939⟩,⟨(R u71 Z740 71),(R u101 (R u71 Z1999 71) 101),(R Z3232 u64 64),Z4078⟩,⟨(R u83 Z956 83),Z2347,Z3509,(R u83 Z956 83)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u22 Z1517 22),(R u83 Z2639 83),Z3784⟩,⟨Z458,Z1819,(R u120 Z2899 120),Z3962⟩,⟨Z777,(R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107),(R u120 Z3304 120),Z4109⟩,⟨(R u93 Z1064 93),Z2370,Z3569,(R u93 Z1064 93)⟩⟩,⟨⟨Z247,Z1563,(R u120 Z2685 120),Z3861⟩,⟨(R u91 (R u75 Z525 75) 91),(R u37 Z1885 37),(R (R u57 (R Z2929 u41 41) 57) u58 58),(R Z3987 u84 84)⟩,⟨Z800,(R (R Z2195 u11 11) u44 44),Z3337,Z4131⟩,⟨(R u7 Z1137 7),Z2394,Z3644,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1657 u92 92) u95 95),Z2770,Z3886⟩,⟨Z665,(R u37 Z1915 37),(R u57 Z3117 57),(R Z4026 u107 107)⟩,⟨Z873,(R u101 Z2317 101),Z3403,Z4153⟩,⟨(R u22 Z1196 22),Z2462,Z3696,(R u22 Z1196 22)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125),(R Z2567 u58 58),Z3757⟩,⟨Z443,Z1755,(R u120 Z2834 120),Z3946⟩,⟨Z758,Z2029,(R Z3236 u64 64),(R Z4087 u107 107)⟩,⟨Z982,Z2353,Z3519,Z982⟩⟩,⟨⟨Z157,(R u93 Z1527 93),Z2650,Z3811⟩,⟨Z477,(R Z1839 u44 44),(R u120 Z2906 120),Z3969⟩,⟨Z782,(R (R Z2139 u41 41) u44 44),(R Z3313 u124 124),Z4115⟩,⟨(R u22 Z1087 22),Z2374,Z3610,(R u22 Z1087 22)⟩⟩,⟨⟨Z288,Z1614,(R u37 Z2706 37),Z3866⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),(R u101 Z1892 101),(R u57 Z3010 57),(R (R Z3991 u84 84) u107 107)⟩,⟨Z804,Z2267,Z3352,Z4135⟩,⟨(R u71 Z1158 71),Z2411,Z3656,(R u71 Z1158 71)⟩⟩,⟨⟨(R u7 Z336 7),Z1712,(R Z2774 u56 56),Z3903⟩,⟨Z699,(R u101 Z1936 101),(R (R Z3181 u58 58) u64 64),Z4032⟩,⟨Z878,Z2332,Z3433,Z4161⟩,⟨(R (R Z1229 u84 84) u86 86),Z2482,Z3712,(R (R Z1229 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125),(R (R Z2591 u113 113) u122 122),Z3762⟩,⟨Z450,(R Z1763 u97 97),Z2843,Z3951⟩,⟨Z768,(R u120 Z2049 120),(R (R Z3262 u95 95) u123 123),Z4099⟩,⟨(R (R Z992 u19 19) u28 28),Z2359,Z3528,(R (R Z992 u19 19) u28 28)⟩⟩,⟨⟨Z161,(R u93 Z1533 93),(R u60 Z2661 60),Z3824⟩,⟨Z481,(R Z1844 u44 44),(R u120 Z2910 120),Z3973⟩,⟨Z790,(R u105 Z2144 105),Z3321,Z4119⟩,⟨(R u22 Z1092 22),Z2380,Z3616,(R u22 Z1092 22)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1632 u28 28) u64 64),(R u101 Z2729 101),Z3875⟩,⟨(R u75 Z573 75),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64),(R Z3997 u84 84)⟩,⟨(R u83 (R u65 Z840 65) 83),(R (R Z2274 u107 107) u124 124),Z3375,(R Z4141 u107 107)⟩,⟨(R u71 Z1171 71),(R Z2434 u107 107),Z3665,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z342 7),Z1728,(R u120 Z2790 120),Z3918⟩,⟨Z703,Z1957,(R (R Z3205 u122 122) u125 125),Z4068⟩,⟨(R u22 Z882 22),Z2339,Z3446,(R u22 Z882 22)⟩,⟨Z1294,Z2486,Z3718,Z1294⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1313 u58 58),(R u57 Z2499 57),Z3742⟩,⟨(R u71 Z366 71),Z1737,Z2806,Z3929⟩,⟨(R u7 Z720 7),(R u37 (R u7 Z1974 7) 37),Z3211,Z4073⟩,⟨(R (R Z911 u84 84) u86 86),Z2344,Z3475,(R (R Z911 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z68 65),(R u22 Z1514 22),(R Z2616 u19 19),Z3780⟩,⟨Z455,(R (R (R Z1813 u67 67) u97 97) u107 107),(R u120 Z2890 120),Z3958⟩,⟨Z774,(R u120 Z2057 120),(R u120 Z3298 120),(R Z4106 u107 107)⟩,⟨(R u22 Z1030 22),Z2367,Z3564,(R u22 Z1030 22)⟩⟩,⟨⟨Z182,Z1545,(R u120 Z2674 120),Z3858⟩,⟨Z486,Z1869,(R u57 Z2923 57),(R Z3981 u84 84)⟩,⟨Z797,(R (R Z2191 u41 41) u44 44),Z3331,Z4128⟩,⟨(R u22 Z1100 22),Z2388,Z3633,(R u22 Z1100 22)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1654 u92 92) u95 95),Z2758,Z3880⟩,⟨(R u93 Z635 93),(R u37 Z1911 37),(R u57 Z3110 57),Z4023⟩,⟨Z866,(R u105 (R u101 Z2307 101) 105),Z3386,Z4148⟩,⟨Z1187,(R (R Z2458 u44 44) u64 64),Z3689,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z1337 u89 89) u92 92) u122 122),(R Z2563 u58 58),Z3749⟩,⟨(R (R Z410 u11 11) u41 41),Z1752,(R Z2830 u56 56),(R Z3940 u84 84)⟩,⟨(R u75 (R u71 Z742 71) 75),(R u101 (R u71 Z2000 71) 101),(R Z3233 u64 64),Z4079⟩,⟨(R u91 (R u83 Z958 83) 91),Z2348,Z3510,(R u91 (R u83 Z958 83) 91)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u22 Z1518 22),(R (R Z2641 u113 113) u123 123),Z3791⟩,⟨Z459,Z1822,(R u120 Z2902 120),Z3965⟩,⟨Z778,Z2117,(R u120 Z3305 120),Z4112⟩,⟨(R u93 Z1067 93),Z2371,Z3570,(R u93 Z1067 93)⟩⟩,⟨⟨(R u22 Z267 22),(R (R Z1579 u27 27) u29 29),(R (R Z2697 u84 84) u124 124),Z3862⟩,⟨(R (R u75 (R (R Z541 u67 67) u73 73) 75) u107 107),(R u37 (R Z1888 u5 5) 37),(R u60 (R u57 Z3000 57) 60),(R Z3988 u84 84)⟩,⟨Z801,Z2260,Z3339,(R Z4132 u107 107)⟩,⟨(R u7 Z1139 7),Z2401,Z3645,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u37 (R u1 Z1666 1) 37),(R u22 Z2771 22),Z3895⟩,⟨Z676,Z1931,Z3158,Z4027⟩,⟨(R u22 Z875 22),(R u105 (R u101 Z2320 101) 105),Z3412,Z4156⟩,⟨Z1199,Z2463,Z3707,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125),Z2580,Z3758⟩,⟨Z444,Z1758,(R u120 Z2837 120),Z3948⟩,⟨Z759,(R Z2034 u56 56),(R (R Z3258 u123 123) u125 125),Z4089⟩,⟨Z986,Z2354,Z3521,Z986⟩⟩,⟨⟨Z158,(R u93 Z1529 93),Z2651,Z3820⟩,⟨Z478,(R Z1840 u44 44),(R u120 Z2907 120),Z3970⟩,⟨Z785,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3317,(R Z4116 u107 107)⟩,⟨(R u22 Z1088 22),Z2375,Z3611,(R u22 Z1088 22)⟩⟩,⟨⟨Z291,(R (R Z1628 u28 28) u64 64),(R u37 Z2710 37),Z3868⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),(R u101 Z1895 101),(R u57 Z3011 57),(R Z3992 u84 84)⟩,⟨Z808,(R (R Z2270 u107 107) u124 124),Z3353,Z4138⟩,⟨(R u83 (R u71 Z1161 71) 83),Z2412,Z3658,(R u83 (R u71 Z1161 71) 83)⟩⟩,⟨⟨(R u7 Z339 7),Z1724,(R u120 Z2780 120),Z3909⟩,⟨Z700,(R u101 Z1937 101),(R Z3183 u58 58),Z4033⟩,⟨Z879,Z2333,Z3434,Z4167⟩,⟨(R u57 Z1244 57),Z2483,Z3713,(R u57 Z1244 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1500,(R (R Z2592 u113 113) u122 122),Z3763⟩,⟨Z451,Z1765,Z2847,(R Z3952 u107 107)⟩,⟨Z769,(R u120 Z2051 120),(R (R (R Z3263 u95 95) u123 123) u125 125),Z4101⟩,⟨(R (R Z994 u19 19) u28 28),Z2361,Z3530,(R (R Z994 u19 19) u28 28)⟩⟩,⟨⟨Z162,(R u93 Z1536 93),(R u60 Z2662 60),Z3825⟩,⟨Z482,Z1845,(R u120 Z2911 120),Z3974⟩,⟨Z791,(R u105 Z2145 105),Z3322,Z4120⟩,⟨(R u22 Z1094 22),Z2381,Z3618,(R u22 Z1094 22)⟩⟩,⟨⟨(R u7 Z305 7),Z1646,(R u101 Z2736 101),Z3876⟩,⟨(R u75 Z576 75),(R u37 Z1906 37),(R (R u60 (R (R (R Z3075 u28 28) u44 44) u58 58) 60) u64 64),(R Z3998 u84 84)⟩,⟨(R u65 Z843 65),Z2276,Z3380,(R Z4142 u107 107)⟩,⟨(R u83 (R u71 Z1174 71) 83),Z2435,Z3666,(R u83 (R u71 Z1174 71) 83)⟩⟩,⟨⟨(R u7 Z343 7),Z1729,(R u120 Z2791 120),Z3921⟩,⟨Z704,Z1958,(R (R Z3206 u122 122) u125 125),Z4069⟩,⟨(R u22 Z883 22),Z2340,Z3452,(R u22 Z883 22)⟩,⟨Z1296,Z2487,Z3719,Z1296⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2481618 ok2481618)
