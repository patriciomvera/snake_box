import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277077) (lf 155653) (lf 155653)) (node (lf 125906229436579) (lf 15435874321) (lf 125906229436579) (lf 125906229436579)) (lf 55530505183301) (lf 1585320401457250336)) (node (node (lf 1302673) (lf 3227973) (lf 1302673) (lf 1302673)) (node (lf 15906218155) (lf 125357748158536) (lf 15906218155) (lf 15906218155)) (lf 128107132035269) (lf 62129454227529)) (node (node (lf 87421443301523) (lf 3342703) (lf 87421443301523) (lf 87421443301523)) (lf 846777897163456660) (lf 123709085573321) (lf 7449927759)) (node (node (lf 10805813397) (lf 15435874309) (lf 10805813397) (lf 10805813397)) (lf 8389107765) (lf 136903762026649) (lf 2072795))) (node (node (node (lf 73733) (lf 3211553) (lf 73733) (lf 73733)) (node (lf 15503646887) (lf 119856968712216) (lf 15503646887) (lf 15503646887)) (lf 8412634141899923931268) (lf 57731139264549)) (node (node (lf 1319057) (lf 3342673) (lf 1319057) (lf 1319057)) (node (lf 4228243495) (lf 123159664394326) (lf 4228243495) (lf 4228243495)) (lf 129207314784459) (lf 136904835899593)) (node (node (lf 18143619768329) (lf 3424633) (lf 18143619768329) (lf 18143619768329)) (lf 11437260579116744491030) (lf 5839151123) (lf 62129856946225)) (node (node (lf 10805829783) (lf 12080021511) (lf 10805829783) (lf 10805829783)) (lf 1564735) (lf 14967070875) (lf 25636356158))) (node (node (node (lf 1630343) (lf 3178801) (lf 1630343) (lf 1630343)) (node (lf 12416589961) (lf 126455917625396) (lf 12416589961) (lf 12416589961)) (lf 113812943986883) (lf 129757943210148)) (node (node (lf 1220629) (lf 3178845) (lf 1220629) (lf 1220629)) (node (lf 7583703087) (lf 15705309280) (lf 7583703087) (lf 7583703087)) (lf 14027432133) (lf 68727060930637)) (node (node (lf 7969822190145161576596) (lf 3441023) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8120639541) (lf 1761367) (lf 132507057856721)) (node (node (lf 87046200935750735069642768) (lf 15301640199) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 105015844192430) (lf 8389304397) (lf 3227907))) (node (node (node (lf 1417361) (lf 3359035) (lf 1417361) (lf 1417361)) (node (lf 1053937981860438178) (lf 138550679928886) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 40136939708425) (lf 128108608413863)) (node (node (lf 117110136348821) (lf 3424613) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482805) (lf 136355548954736) (lf 1482805) (lf 1482805)) (lf 14966972619) (lf 132507057823917)) (node (node (lf 837756402579759250) (lf 12214255621) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834534455804051482) (lf 122060220711062) (lf 25233924200)) (node (node (lf 6644129827) (lf 12214255633) (lf 6644129827) (lf 6644129827)) (lf 1441185969377509408) (lf 6376054863) (lf 3326217)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229502117) (lf 16107044881) (lf 125906229502117) (lf 125906229502117)) (lf 97926681079912863791333380) (lf 1153045214564909264)) (node (node (lf 1433735) (lf 3227975) (lf 1433735) (lf 1433735)) (node (lf 12684992677) (lf 136352864600136) (lf 12684992677) (lf 12684992677)) (lf 128106595131529) (lf 136904835916005)) (node (node (lf 118208171548823) (lf 3457393) (lf 118208171548823) (lf 118208171548823)) (lf 103366241058964) (lf 132506252353741) (lf 132507192090831)) (node (node (lf 1302559) (lf 16107044869) (lf 1302559) (lf 1302559)) (lf 68723570810909) (lf 136903761928345) (lf 1794235))) (node (node (node (lf 1122437) (lf 3227941) (lf 1122437) (lf 1122437)) (node (lf 127005875364007) (lf 15704719384) (lf 127005875364007) (lf 127005875364007)) (lf 1630279) (lf 59930430971941)) (node (node (lf 1543675923) (lf 3391829) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 131955757547606) (lf 11879702699) (lf 11879702699)) (lf 1053962173398221003) (lf 16712081641)) (node (node (lf 10330428900450345598996) (lf 3539321) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 104465954168982) (lf 1744981) (lf 62129454063665)) (node (node (lf 12819095707) (lf 12482723847) (lf 12819095707) (lf 12819095707)) (lf 4228309039) (lf 8389402715) (lf 141304224751857))) (node (node (node (lf 13490135177) (lf 3375413) (lf 13490135177) (lf 13490135177)) (node (lf 1044936279761125512) (lf 138550545711156) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 127007486189767) (lf 1892455)) (node (node (lf 46732801155093) (lf 3342685) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686383) (lf 126459138850916) (lf 16174686383) (lf 16174686383)) (lf 1695823) (lf 13429734148748914294828)) (node (node (lf 1269787) (lf 57349) (lf 1269787) (lf 1269787)) (lf 101717107974297) (lf 12617996332616565440534) (lf 141303419117745)) (node (node (lf 725166411895472272) (lf 1916935) (lf 725166411895472272) (lf 725166411895472272)) (lf 4228358193) (lf 12839492374438240419868) (lf 3293443))) (node (node (node (lf 1417373) (lf 3277117) (lf 1417373) (lf 1417373)) (node (lf 3020251173) (lf 119859250413626) (lf 3020251173) (lf 3020251173)) (lf 12101424440460528091144) (lf 1071984270166769830)) (node (node (lf 7822230220957885309060) (lf 3408231) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 33538661834773) (lf 16040845519) (lf 139104127590573)) (node (node (lf 1946378261) (lf 13422362629) (lf 1946378261) (lf 1946378261)) (lf 12819341499) (lf 119311441764505) (lf 206716307046456)) (node (node (lf 93469629776035) (lf 13422362641) (lf 93469629776035) (lf 93469629776035)) (lf 6644359235) (lf 123710025195727) (lf 3260685)))) (node (node (node (node (lf 1204359) (lf 3473689) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 16912449553) (lf 56628540203047) (lf 56628540203047)) (lf 125907571876035) (lf 9445746397715736690848)) (node (node (lf 1695919) (lf 3424585) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 123159530176596) (lf 1433647) (lf 1433647)) (lf 8560226109437932765320) (lf 132506789404873)) (node (node (lf 118209782145171) (lf 3391859) (lf 118209782145171) (lf 118209782145171)) (lf 31339772698647) (lf 8855446076609906966672) (lf 131407411994831)) (node (node (lf 6375612447) (lf 16912449541) (lf 6375612447) (lf 6375612447)) (lf 139100906021045) (lf 9150593986187843141784) (lf 208915598770236))) (node (node (node (lf 1105927) (lf 3227943) (lf 1105927) (lf 1105927)) (node (lf 11208532105) (lf 100067638165556) (lf 11208532105) (lf 11208532105)) (lf 56630151028807) (lf 13134568226422340206628)) (node (node (lf 1812127763) (lf 3539285) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 125358956118106) (lf 11745452199) (lf 11745452199)) (lf 663629) (lf 16040960235)) (node (node (lf 88520954929301) (lf 3391869) (lf 88520954929301) (lf 88520954929301)) (lf 1515577) (lf 5704818709) (lf 13577312605488242360368)) (node (node (lf 8191210140627843104918) (lf 14227767303) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 516127) (lf 6107602973) (lf 141304157634800))) (node (node (node (lf 630801) (lf 3506485) (lf 630801) (lf 630801)) (node (lf 32438747504683) (lf 117659958689846) (lf 32438747504683) (lf 32438747504683)) (lf 127008023044291) (lf 61029808365607)) (node (node (lf 99516071190675) (lf 3375457) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959857203) (lf 138553766936676) (lf 3959857203) (lf 3959857203)) (lf 6375989319) (lf 139104396091627)) (node (node (lf 10404224882845128286226) (lf 139269) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614297241) (lf 12617996332616565440534) (lf 9445818464107209818288)) (node (node (lf 2617548835) (lf 16643981319) (lf 2617548835) (lf 2617548835)) (lf 4228259873) (lf 53332690001999) (lf 3449251))) (node (node (node (lf 253969) (lf 3440961) (lf 253969) (lf 253969)) (node (lf 4094042157) (lf 15704997946) (lf 4094042157) (lf 4094042157)) (lf 12101532530700077006856) (lf 1908841)) (node (node (lf 30238650343447) (lf 3539303) (lf 30238650343447) (lf 30238650343447)) (lf 11363464596172608782372) (lf 62128917192783) (lf 9298226494919463764140)) (node (node (lf 4093911069) (lf 14362001413) (lf 4093911069) (lf 4093911069)) (lf 4094124077) (lf 136903762043081) (lf 136904835801273)) (node (node (lf 10773132750418740527108) (lf 14362001425) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 13624729795) (lf 122610245099727) (lf 3211535)))) (node (node (node (node (lf 1597587) (lf 3195163) (lf 1597587) (lf 1597587)) (node (lf 12282290339) (lf 102264782405656) (lf 12282290339) (lf 12282290339)) (lf 125907840344261) (lf 6778806307)) (node (node (lf 270353) (lf 3195211) (lf 270353) (lf 270353)) (node (lf 7449485359) (lf 131955623329876) (lf 7449485359) (lf 7449485359)) (lf 1486230763086635074) (lf 15638257865)) (node (node (lf 7896026205551422750854) (lf 3539315) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11437260579666835947558) (lf 5704933443) (lf 1080995317913600174)) (node (node (lf 4228112407) (lf 1105937) (lf 4228112407) (lf 4228112407)) (lf 1135011022429913260) (lf 6376087579) (lf 140754468831420))) (node (node (node (lf 581639) (lf 3244331) (lf 581639) (lf 581639)) (node (lf 15637880999) (lf 117659824472116) (lf 15637880999) (lf 15637880999)) (lf 56630687948871) (lf 130307766132933)) (node (node (lf 10134659219) (lf 3473751) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 136354072559706) (lf 16040452263) (lf 16040452263)) (lf 893005) (lf 1941613)) (node (node (lf 119307280490633) (lf 3539325) (lf 119307280490633) (lf 119307280490633)) (lf 3825655833) (lf 14497259668) (lf 132507192107185)) (node (node (lf 6509830175) (lf 14630469639) (lf 6509830175) (lf 6509830175)) (lf 4228309039) (lf 8389402709) (lf 3162371))) (node (node (node (lf 630813) (lf 3424567) (lf 630813) (lf 630813)) (node (lf 102816082649251) (lf 126456051843126) (lf 102816082649251) (lf 102816082649251)) (lf 8486466157489772093574) (lf 13208364209916567142438)) (node (node (lf 117110136283283) (lf 3490145) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691405347) (lf 138553901154406) (lf 3691405347) (lf 3691405347)) (lf 14027448519) (lf 130307900350669)) (node (node (lf 120407194837147) (lf 10200743941) (lf 120407194837147) (lf 120407194837147)) (lf 16711622809) (lf 122060287959238) (lf 811059)) (node (node (lf 2886000675) (lf 10200743953) (lf 2886000675) (lf 2886000675)) (lf 11806195463340117327904) (lf 6510338079) (lf 3383707))) (node (node (node (lf 647175) (lf 3391811) (lf 647175) (lf 647175)) (node (lf 7315365933) (lf 116561655005256) (lf 7315365933) (lf 7315365933)) (lf 110514274869385) (lf 66528037642343)) (node (node (lf 47832447049751) (lf 3342701) (lf 47832447049751) (lf 47832447049751)) (lf 11363464596172608667668) (lf 101553310987325458780586000) (lf 62129856897103)) (node (node (lf 499741) (lf 15033171973) (lf 499741) (lf 499741)) (lf 68723570860077) (lf 136904298930389) (lf 136904768684216)) (node (node (lf 12148056227) (lf 15033171985) (lf 12148056227) (lf 12148056227)) (lf 55530236715075) (lf 1004422578034032798) (lf 3326223))))) (node (node (node (node (node (lf 286739) (lf 3162391) (lf 286739) (lf 286739)) (node (lf 12148121765) (lf 15436226662) (lf 12148121765) (lf 12148121765)) (lf 55531042054213) (lf 141302345490649)) (node (node (lf 1433745) (lf 3342661) (lf 1433745) (lf 1433745)) (node (lf 11879686309) (lf 126457259802696) (lf 11879686309) (lf 11879686309)) (lf 114912455598217) (lf 66527500738633)) (node (node (lf 100615582834835) (lf 3375473) (lf 100615582834835) (lf 100615582834835)) (lf 103366442524836) (lf 132505178595529) (lf 7449927727)) (node (node (lf 12684894365) (lf 15436128358) (lf 12684894365) (lf 12684894365)) (lf 8389107757) (lf 136904298930377) (lf 2072763))) (node (node (node (lf 172037) (lf 3277089) (lf 172037) (lf 172037)) (node (lf 100617059360931) (lf 123155503644696) (lf 100617059360931) (lf 100617059360931)) (lf 8412670170696942895236) (lf 59930162520101)) (node (node (lf 1450129) (lf 3162451) (lf 1450129) (lf 1450129)) (node (lf 7449468967) (lf 125358687682646) (lf 7449468967) (lf 7449468967)) (lf 129207314768067) (lf 16712016101)) (node (node (lf 31338296188951) (lf 3449251) (lf 31338296188951) (lf 31338296188951)) (lf 105015777091735) (lf 6107586627) (lf 62129856716849)) (node (node (lf 12819112095) (lf 12080701492) (lf 12819112095) (lf 12819112095)) (lf 4228341815) (lf 122060489179290) (lf 210014103650366))) (node (node (node (lf 1122313) (lf 3211569) (lf 1122313) (lf 1122313)) (node (lf 828759099600830600) (lf 15704948788) (lf 828759099600830600) (lf 828759099600830600)) (lf 118210990497987) (lf 127558718357668)) (node (node (lf 29138736029715) (lf 3195229) (lf 29138736029715) (lf 29138736029715)) (node (lf 7583703085) (lf 131956428636256) (lf 7583703085) (lf 7583703085)) (lf 15906513101) (lf 68727060930605)) (node (node (lf 7969822186296669536392) (lf 3473791) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279119897) (lf 52232641470535) (lf 141303419347153)) (node (node (lf 123705863954589) (lf 15301927012) (lf 123705863954589) (lf 123705863954589)) (lf 105015844192414) (lf 8389304349) (lf 3252619))) (node (node (node (lf 1679505) (lf 3391803) (lf 1679505) (lf 1679505)) (node (lf 1053944578930204834) (lf 109963645616186) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 44535120437257) (lf 131407143297191)) (node (node (lf 6641530511650192507012) (lf 3457381) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339638579237) (lf 138554572243056) (lf 31339638579237) (lf 31339638579237)) (lf 16040714443) (lf 139104396091597)) (node (node (lf 981886983952629915) (lf 12214902838) (lf 981886983952629915) (lf 981886983952629915)) (lf 11584834534455803985946) (lf 123709622509781) (lf 206716307046456)) (node (node (lf 11208532131) (lf 12215001142) (lf 11208532131) (lf 11208532131)) (lf 1441184869865881632) (lf 6376054815) (lf 3178765)))) (node (node (node (node (lf 1204357) (lf 3375385) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 16107315312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 97926681115943859833552900) (lf 1013431976446263456)) (node (node (lf 1695879) (lf 3342663) (lf 1695879) (lf 1695879)) (node (lf 15906218149) (lf 138551887888456) (lf 15906218149) (lf 15906218149)) (lf 128107668971721) (lf 128108608659657)) (node (node (lf 118209782161559) (lf 3482023) (lf 118209782161559) (lf 118209782161559)) (lf 846777897163456660) (lf 132506252353737) (lf 132507192090799)) (node (node (lf 2214846491) (lf 16107217008) (lf 2214846491) (lf 2214846491)) (lf 95509714816837451367415836) (lf 9150593986187843240136) (lf 138554170359994))) (node (node (node (lf 1220741) (lf 3309861) (lf 1220741) (lf 1220741)) (node (lf 8486322024707295297670) (lf 131951596797976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 47833655337027) (lf 57731139018789)) (node (node (lf 1812111379) (lf 3424597) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 136353804124246) (lf 11879702695) (lf 11879702695)) (lf 1053962173398212802) (lf 16175145161)) (node (node (lf 10330428896601853558792) (lf 3187075) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 101167352037526) (lf 5704933445) (lf 13577312605488510992464)) (node (node (lf 12819095703) (lf 12483354682) (lf 12819095703) (lf 12819095703)) (lf 4228309023) (lf 6510305309) (lf 141304224751841))) (node (node (node (lf 7379382255801213173892) (lf 3391797) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044936280432230536) (lf 102266795671606) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 127008023060679) (lf 61029942616163)) (node (node (lf 46732801187861) (lf 3162463) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174686381) (lf 15705342052) (lf 16174686381) (lf 16174686381)) (lf 5436465223) (lf 13429788193594314162220)) (node (node (lf 50031738724379) (lf 1105925) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297269) (lf 1540282755446358038) (lf 9445818464107210014928)) (node (node (lf 1008894837821505680) (lf 1917063) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4228358177) (lf 1826911) (lf 3326211))) (node (node (node (lf 1679517) (lf 3350935) (lf 1679517) (lf 1679517)) (node (lf 4094009387) (lf 123157785346106) (lf 4094009387) (lf 4094009387)) (lf 99135754491495030974873608) (lf 127558852591782)) (node (node (lf 1237015) (lf 3424615) (lf 1237015) (lf 1237015)) (lf 29140480991253) (lf 8781650092566125297862) (lf 9298240007368016167116)) (node (node (lf 4093878299) (lf 13422862408) (lf 4093878299) (lf 4093878299)) (lf 855787295844155546) (lf 123709622509769) (lf 141303956185305)) (node (node (lf 1351717) (lf 13422960712) (lf 1351717) (lf 1351717)) (lf 97322144410151951708749891) (lf 123710025195679) (lf 3293453)))) (node (node (node (node (lf 1335431) (lf 3490073) (lf 1335431) (lf 1335431)) (node (lf 10846928735012479320070) (lf 16912621692) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 117111747289283) (lf 1153045214162190496)) (node (node (lf 927837191354318982) (lf 3457353) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719403) (lf 125358553464916) (lf 3288719403) (lf 3288719403)) (lf 8560262138234951729288) (lf 16175145191)) (node (node (lf 118209782210711) (lf 3424627) (lf 118209782210711) (lf 118209782210711)) (lf 34638307680295) (lf 8855446076609772716176) (lf 131407411994799)) (node (node (lf 2080595991) (lf 16912523388) (lf 2080595991) (lf 2080595991)) (lf 139100905971885) (lf 9150593986187708924056) (lf 17249050861))) (node (node (node (lf 73735) (lf 3309863) (lf 73735) (lf 73735)) (node (lf 15637733541) (lf 102266661453876) (lf 15637733541) (lf 15637733541)) (lf 56630687899719) (lf 13134550210374361710628)) (node (node (lf 3422740499) (lf 3359063) (lf 3422740499) (lf 3422740499)) (node (lf 12819226795) (lf 126458467762266) (lf 12819226795) (lf 12819226795)) (lf 7315529805) (lf 15906726059)) (node (node (lf 101715094462613) (lf 3416479) (lf 101715094462613) (lf 101715094462613)) (lf 3825655861) (lf 1531270608053633044) (lf 13577312604388730732592)) (node (node (lf 1318945) (lf 14228185172) (lf 1318945) (lf 1318945)) (lf 4228341815) (lf 8389353549) (lf 141304157634784))) (node (node (node (lf 237573) (lf 3522869) (lf 237573) (lf 237573)) (node (lf 1342097980676988962) (lf 119858981978166) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 127008023109831) (lf 13208364209916567371846)) (node (node (lf 117108257235091) (lf 3408225) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557187619) (lf 15705358438) (lf 3557187619) (lf 3557187619)) (lf 7449731143) (lf 132507057873101)) (node (node (lf 10404368998033204142098) (lf 1187845) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416622745) (lf 122610110881943) (lf 9445818464106941382832)) (node (node (lf 2885984291) (lf 16644104312) (lf 2885984291) (lf 2885984291)) (lf 4094107681) (lf 6510338135) (lf 3482023))) (node (node (node (lf 385041) (lf 3506497) (lf 385041) (lf 385041)) (node (lf 7315267629) (lf 131953878499386) (lf 7315267629) (lf 7315267629)) (lf 114912455614661) (lf 62129454243941)) (node (node (lf 47830836387863) (lf 3178861) (lf 47830836387863) (lf 47830836387863)) (lf 11363464596172608782356) (lf 62127843418185) (lf 9298240007367613317292)) (node (node (lf 270365) (lf 14362386518) (lf 270365) (lf 270365)) (lf 4094124061) (lf 119311441666201) (lf 140754200363224)) (node (node (lf 10773348923200854310916) (lf 14362484822) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 111063963566275) (lf 122610245099679) (lf 3244303)))) (node (node (node (node (lf 1597603) (lf 3244315) (lf 1597603) (lf 1597603)) (node (lf 15503515811) (lf 109961363914776) (lf 15503515811) (lf 15503515811)) (lf 125908377215173) (lf 6913024067)) (node (node (lf 401425) (lf 3342667) (lf 401425) (lf 401425)) (node (lf 3154468903) (lf 136353669906516) (lf 3154468903) (lf 3154468903)) (lf 1486237360290627659) (lf 136905372803301)) (node (node (lf 1253401) (lf 3252619) (lf 1253401) (lf 1253401)) (lf 11437260579666835947542) (lf 5704933395) (lf 1076488969238724782)) (node (node (lf 6375596055) (lf 1187975) (lf 6375596055) (lf 6375596055)) (lf 1135011022429913244) (lf 6107586587) (lf 7449862207))) (node (node (node (lf 1122439) (lf 3260715) (lf 1122439) (lf 1122439)) (node (lf 12416589989) (lf 119858847760436) (lf 12416589989) (lf 12416589989)) (lf 98530627489893313900199942) (lf 128108474179749)) (node (node (lf 10403094675) (lf 3490135) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 138553095848026) (lf 16040583343) (lf 16040583343)) (lf 14027432139) (lf 68727060930661)) (node (node (lf 119309428007061) (lf 3359103) (lf 119309428007061) (lf 119309428007061)) (lf 8120639543) (lf 118761551593620) (lf 141303419363537)) (node (node (lf 2214830105) (lf 14630838362) (lf 2214830105) (lf 2214830105)) (lf 4228309023) (lf 6510256157) (lf 3187075))) (node (node (node (lf 630829) (lf 3473719) (lf 630829) (lf 630829)) (node (lf 129204361715875) (lf 15704965174) (lf 129204361715875) (lf 129204361715875)) (lf 8486466157489704943750) (lf 13208364209366475784230)) (node (node (lf 99516339658901) (lf 3514795) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691405331) (lf 16108044400) (lf 3691405331) (lf 3691405331)) (lf 14966989007) (lf 130307900350637)) (node (node (lf 120407060603027) (lf 10201636888) (lf 120407060603027) (lf 120407060603027)) (lf 1116994424628740248) (lf 122060287959190) (lf 679987)) (node (node (lf 3422871587) (lf 10201735192) (lf 3422871587) (lf 3422871587)) (lf 1441185969646010416) (lf 6376087639) (lf 3178761))) (node (node (node (lf 385055) (lf 3457347) (lf 385055) (lf 385055)) (node (lf 11879686315) (lf 117661166649416) (lf 11879686315) (lf 11879686315)) (lf 128107132035271) (lf 62129454243913)) (node (node (lf 84022336846697872777953286) (lf 3162479) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103916265447589) (lf 101553901283135817486237712) (lf 62129856897071)) (node (node (lf 10805813403) (lf 15033475168) (lf 10805813403) (lf 10805813403)) (lf 68723570860061) (lf 123709622493337) (lf 1153058409375531192)) (node (node (lf 15369281699) (lf 15033573472) (lf 15369281699) (lf 15369281699)) (lf 55530505150531) (lf 1843297) (lf 3178773))))) (node (node (node (node (node (lf 548883) (lf 3211543) (lf 548883) (lf 548883)) (node (lf 15369347237) (lf 1916945) (lf 15369347237) (lf 15369347237)) (lf 55531042086981) (lf 141302345490641)) (node (node (lf 1695889) (lf 3162439) (lf 1695889) (lf 1695889)) (node (lf 12685025453) (lf 15705112648) (lf 12685025453) (lf 12685025453)) (lf 128107668906181) (lf 66528037642313)) (node (node (lf 118207768879251) (lf 3408241) (lf 118207768879251) (lf 118207768879251)) (lf 103366442524820) (lf 132506252353743) (lf 13503521126143398363182)) (node (node (lf 12684861589) (lf 1916933) (lf 12684861589) (lf 12684861589)) (lf 8389107741) (lf 123709622395033) (lf 1925339))) (node (node (node (lf 303109) (lf 3178789) (lf 303109) (lf 303109)) (node (lf 127005338427555) (lf 125354526933016) (lf 127005338427555) (lf 127005338427555)) (lf 8412670172895966150788) (lf 55531981545509)) (node (node (lf 1712273) (lf 3277139) (lf 1712273) (lf 1712273)) (node (lf 7449600047) (lf 126458199326806) (lf 7449600047) (lf 7449600047)) (lf 981897982156300482) (lf 15638241481)) (node (node (lf 18143619751945) (lf 3473785) (lf 18143619751945) (lf 18143619751945)) (lf 105015642742935) (lf 6107586579) (lf 62129722695729)) (node (node (lf 14966595743) (lf 12214255623) (lf 14966595743) (lf 14966595743)) (lf 4228341791) (lf 6510305365) (lf 210014103650366))) (node (node (node (lf 9739988966106397196292) (lf 3244337) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044936280432230564) (lf 131953475846196) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 127007083520195) (lf 129757741613220)) (node (node (lf 46732801122323) (lf 3244381) (lf 46732801122323) (lf 46732801122323)) (node (lf 11216124826914795126800) (lf 136354475212896) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15906480325) (lf 68726792429645)) (node (node (lf 7969822190145161576584) (lf 3506559) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8120639513) (lf 52232641372183) (lf 132507057660081)) (node (node (lf 123705863954585) (lf 15435874311) (lf 123705863954585) (lf 123705863954585)) (lf 105015844126878) (lf 12839366270349736509468) (lf 3260675))) (node (node (node (lf 1286277) (lf 3440955) (lf 1286277) (lf 1286277)) (node (lf 1417261) (lf 116560715481146) (lf 1417261) (lf 1417261)) (lf 57729796874249) (lf 130857454854342)) (node (node (lf 7822122132367603810436) (lf 3506533) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339638579221) (lf 138555109113976) (lf 31339638579221) (lf 31339638579221)) (lf 14966972615) (lf 139104396091565)) (node (node (lf 1286173) (lf 12482723845) (lf 1286173) (lf 1286173)) (lf 11584825526706189451290) (lf 119311441764553) (lf 25233924152)) (node (node (lf 11476967587) (lf 12482723857) (lf 11476967587) (lf 11476967587)) (lf 4765294659) (lf 105784551419033653416149022) (lf 3195149)))) (node (node (node (node (lf 1335429) (lf 3408153) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 16643981329) (lf 1368103) (lf 1368103)) (lf 112713432342723) (lf 1153045214564909216)) (node (node (lf 1433759) (lf 3375433) (lf 1433759) (lf 1433759)) (node (lf 15906349229) (lf 117661971955796) (lf 15906349229) (lf 15906349229)) (lf 8560262142083443769540) (lf 15638257893)) (node (node (lf 100615985488019) (lf 3506545) (lf 100615985488019) (lf 100615985488019)) (lf 1499191) (lf 8265082710607389065360) (lf 132507192058063)) (node (node (lf 2214846487) (lf 16643981317) (lf 2214846487) (lf 2214846487)) (lf 103916399665325) (lf 8265118743802991411352) (lf 2072701))) (node (node (node (lf 1351813) (lf 3162407) (lf 1351813) (lf 1351813)) (node (lf 11879637157) (lf 136349643374616) (lf 11879637157) (lf 11879637157)) (lf 56629748359235) (lf 59930162274341)) (node (node (lf 3422724115) (lf 3473749) (lf 3422724115) (lf 3422724115)) (node (lf 12819243183) (lf 138552827412566) (lf 12819243183) (lf 12819243183)) (lf 1679437) (lf 16712016073)) (node (node (lf 10330428900450345598984) (lf 3219847) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 855785096552431766) (lf 5704933397) (lf 13577312605488510992432)) (node (node (lf 14966579351) (lf 13422362631) (lf 14966579351) (lf 14966579351)) (lf 516151) (lf 6107603021) (lf 141304224686305))) (node (node (node (lf 237585) (lf 3424565) (lf 237585) (lf 237585)) (node (lf 1044936280432214152) (lf 109963377180726) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 118211393151171) (lf 61029942616103)) (node (node (lf 83417800140907063963435012) (lf 3318163) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1080961229026328720) (lf 131956697071716) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 6376005711) (lf 13429788191944442740780)) (node (node (lf 50031738740763) (lf 1089543) (lf 50031738740763) (lf 50031738740763)) (lf 12416639129) (lf 1540278906820018198) (lf 9445818464107210014896)) (node (node (lf 1008894837821472912) (lf 16107044871) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 4228325425) (lf 53332690034775) (lf 3350935))) (node (node (node (lf 1679533) (lf 3375425) (lf 1679533) (lf 1679533)) (node (lf 7315234859) (lf 125356808634426) (lf 7315234859) (lf 7315234859)) (lf 12101532526851584983048) (lf 1071984270166769830)) (node (node (lf 30238247673875) (lf 3457383) (lf 30238247673875) (lf 30238247673875)) (lf 31339638464533) (lf 1712209) (lf 9298240007368016167084)) (node (node (lf 237595) (lf 14227767301) (lf 237595) (lf 237595)) (lf 1548349) (lf 136904298930391) (lf 141303956185273)) (node (node (lf 55528894275619) (lf 14227767313) (lf 55528894275619) (lf 55528894275619)) (lf 13356277955) (lf 123710025162959) (lf 3326221)))) (node (node (node (node (lf 1597575) (lf 3522841) (lf 1597575) (lf 1597575)) (node (lf 10847144907794593103878) (lf 98966247473176) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 125908377182403) (lf 6913040483)) (node (node (lf 1187857) (lf 3490121) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 126458065109076) (lf 3288719399) (lf 3288719399)) (lf 8560262142083443769480) (lf 136904835915977)) (node (node (lf 6715326495144419672198) (lf 3473779) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 34638307680279) (lf 5839167571) (lf 1080995317913796814)) (node (node (lf 4228112411) (lf 139271) (lf 4228112411) (lf 4228112411)) (lf 139100905971869) (lf 1794139) (lf 17249050813))) (node (node (node (lf 188423) (lf 3162411) (lf 188423) (lf 188423)) (node (lf 12416589991) (lf 109963242962996) (lf 12416589991) (lf 12416589991)) (lf 47834057990211) (lf 13134568224772871192612)) (node (node (lf 5570224147) (lf 3408215) (lf 5570224147) (lf 5570224147)) (node (lf 16040452267) (lf 15705260122) (lf 16040452267) (lf 16040452267)) (lf 630853) (lf 16040943819)) (node (node (lf 119307280507029) (lf 3441021) (lf 119307280507029) (lf 119307280507029)) (lf 31339772813337) (lf 119311307415701) (lf 141303419363565)) (node (node (lf 2214846489) (lf 14362001415) (lf 2214846489) (lf 2214846489)) (lf 4228341807) (lf 8389353501) (lf 141304157569248))) (node (node (node (lf 630789) (lf 3359031) (lf 630789) (lf 630789)) (node (lf 96218878664867) (lf 123157516910646) (lf 96218878664867) (lf 96218878664867)) (lf 7896134315035445444742) (lf 13208364209916567371814)) (node (node (lf 99516339626131) (lf 3440993) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187603) (lf 131956831289446) (lf 3557187603) (lf 3557187603)) (lf 7449862223) (lf 132507057873069)) (node (node (lf 87421711769747) (lf 1089553) (lf 87421711769747) (lf 87421711769747)) (lf 16711622837) (lf 119311441649815) (lf 9445818463007429755056)) (node (node (lf 3422855203) (lf 16912449543) (lf 3422855203) (lf 3422855203)) (lf 4094042145) (lf 53332690001951) (lf 3514795))) (node (node (node (lf 647185) (lf 3522881) (lf 647185) (lf 647185)) (node (lf 4094009381) (lf 136351925076026) (lf 4094009381) (lf 4094009381)) (lf 119310502125765) (lf 66527500755045)) (node (node (lf 47832447000599) (lf 3195245) (lf 47832447000599) (lf 47832447000599)) (lf 11363446580124630417428) (lf 62128917192781) (lf 1957999)) (node (node (lf 4093878293) (lf 14630469637) (lf 4093878293) (lf 4093878293)) (lf 8389107771) (lf 136903762043033) (lf 140754200363192)) (node (node (lf 10773348927599370608644) (lf 14630469649) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 1613893) (lf 1008928926708908190) (lf 3260687)))) (node (node (node (node (lf 873787397950718084) (lf 3277083) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12282355879) (lf 116558433779736) (lf 12282355879) (lf 12282355879)) (lf 125908377247941) (lf 6913024035)) (node (node (lf 663569) (lf 3178833) (lf 663569) (lf 663569)) (node (lf 4228243499) (lf 138552693194836) (lf 4228243499) (lf 4228243499)) (lf 113813212455107) (lf 132506789388489)) (node (node (lf 18143619768341) (lf 3375481) (lf 18143619768341) (lf 18143619768341)) (lf 11437233557518980268054) (lf 6107619411) (lf 1974385)) (node (node (lf 6375858207) (lf 10200743943) (lf 6375858207) (lf 6375858207)) (lf 1135011022429847708) (lf 52232909905947) (lf 25636487262))) (node (node (node (lf 1237127) (lf 3309867) (lf 1237127) (lf 1237127)) (node (lf 15637815461) (lf 123157382692916) (lf 15637815461) (lf 15637815461)) (lf 98531217785703672605851654) (lf 130307497435301)) (node (node (lf 10403111059) (lf 3539287) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715651750) (lf 125359358771296) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 13758980293) (lf 62129722662989)) (node (node (lf 6789122479188201341064) (lf 3383707) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136281) (lf 14295793812) (lf 141303419363505)) (node (node (lf 6509830173) (lf 15033171975) (lf 6509830173) (lf 6509830173)) (lf 105015911309487) (lf 8389402701) (lf 3195139))) (node (node (node (lf 9887797121271134814212) (lf 3506487) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167022243) (lf 131953610063926) (lf 129205167022243) (lf 129205167022243)) (lf 1646665) (lf 131407277777095)) (node (node (lf 117108525703317) (lf 3375461) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959840803) (lf 16644915320) (lf 3959840803) (lf 3959840803)) (lf 16040730831) (lf 139104396091621)) (node (node (lf 102815008776339) (lf 12080021509) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 118761685827734) (lf 203416228479026)) (node (node (lf 6644097059) (lf 12080021521) (lf 6644097059) (lf 6644097059)) (lf 1441185969646010400) (lf 6376087631) (lf 3211529))) (node (node (node (lf 647215) (lf 3178821) (lf 647215) (lf 647215)) (node (lf 11611234469) (lf 119860189937736) (lf 11611234469) (lf 11611234469)) (lf 114912455614601) (lf 66527500755017)) (node (node (lf 84023517438318590189256710) (lf 3285391) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101716973625493) (lf 101553901350691461298487312) (lf 7584211023)) (node (node (lf 10537361557) (lf 15301640197) (lf 10537361557) (lf 10537361557)) (lf 4094074925) (lf 136903762026697) (lf 1153058409375531192)) (node (node (lf 99517413499043) (lf 15301640209) (lf 99517413499043) (lf 99517413499043)) (lf 55531042021443) (lf 6510338129) (lf 3195157))))) (node (node (node (node (node (lf 548899) (lf 3227927) (lf 548899) (lf 548899)) (node (lf 15369412773) (lf 1917073) (lf 15369412773) (lf 15369412773)) (lf 97926090784102505085681668) (lf 141302345490593)) (node (node (lf 1302663) (lf 3211591) (lf 1302663) (lf 1302663)) (node (lf 15906250925) (lf 131954818023496) (lf 15906250925) (lf 15906250925)) (lf 119310502109321) (lf 132506789404901)) (node (node (lf 100615985504407) (lf 3441009) (lf 100615985504407) (lf 100615985504407)) (lf 101167217803412) (lf 123709085556937) (lf 132507192090855)) (node (node (lf 846764701413228692) (lf 1917061) (lf 846764701413228692) (lf 846764701413228692)) (lf 68723570810925) (lf 136904298930329) (lf 1925307))) (node (node (node (lf 565253) (lf 3195173) (lf 565253) (lf 565253)) (node (lf 127005875298467) (lf 126454038577176) (lf 127005875298467) (lf 127005875298467)) (lf 8412670172896167501956) (lf 59930430971973)) (node (node (lf 1204243) (lf 3375445) (lf 1204243) (lf 1204243)) (node (lf 91277957943850287122169894) (lf 15705227350) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1053955576194228418) (lf 136905372803273)) (node (node (lf 10330320810210796666888) (lf 3506553) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 104465954168998) (lf 102157552558725185994768402) (lf 62129722499121)) (node (node (lf 10671579287) (lf 12214919222) (lf 10671579287) (lf 10671579287)) (lf 516155) (lf 6510305357) (lf 210014103650366))) (node (node (node (lf 9740205138888510980100) (lf 3309873) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1044931881714614408) (lf 136351522422836) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 118211393167559) (lf 1062977070777794724)) (node (node (lf 29139004497941) (lf 3277149) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030849709) (lf 138553498501216) (lf 132503030849709) (lf 132503030849709)) (lf 1062963875027697860) (lf 68726792429613)) (node (node (lf 7969822190145161560200) (lf 3539327) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416639157) (lf 1540282755446358086) (lf 141303419314385)) (node (node (lf 123705863938201) (lf 15436144742) (lf 123705863938201) (lf 123705863938201)) (lf 105015575691422) (lf 12839492374438240485404) (lf 3285391))) (node (node (node (lf 1417349) (lf 3522875) (lf 1417349) (lf 1417349)) (node (lf 3288703019) (lf 117660227125306) (lf 3288703019) (lf 3288703019)) (lf 12101532530700077023300) (lf 130857454854310)) (node (node (lf 7822230220957683957892) (lf 3359079) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 33538661834789) (lf 16040714439) (lf 139104127590605)) (node (node (lf 2214830107) (lf 12483338298) (lf 2214830107) (lf 2214830107)) (lf 11584834533905444192282) (lf 136903762043093) (lf 206716307046456)) (node (node (lf 11476983971) (lf 12483436602) (lf 11476983971) (lf 11476983971)) (lf 5033746499) (lf 123710025195735) (lf 3244301)))) (node (node (node (node (lf 1597573) (lf 3424537) (lf 1597573) (lf 1597573)) (node (lf 56628540137507) (lf 16644186232) (lf 56628540137507) (lf 56628540137507)) (lf 117111478853827) (lf 1153045214564843680)) (node (node (lf 1695903) (lf 3408201) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486564) (lf 119860995244116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7969930299079227113608) (lf 136905372803303)) (node (node (lf 118208171532435) (lf 3359091) (lf 118208171532435) (lf 118208171532435)) (lf 31339772796951) (lf 8855378520966094717072) (lf 132507192058031)) (node (node (lf 4228128799) (lf 16644087928) (lf 4228128799) (lf 4228128799)) (lf 103916399665309) (lf 9150593986187843240088) (lf 8389500989))) (node (node (node (lf 1613957) (lf 3211559) (lf 1613957) (lf 1613957)) (node (lf 12416508069) (lf 138548666662936) (lf 12416508069) (lf 12416508069)) (lf 47834058006599) (lf 13134568226422340206660)) (node (node (lf 5570207763) (lf 3490133) (lf 5570207763) (lf 5570207763)) (node (lf 16040468655) (lf 123159932829786) (lf 16040468655) (lf 16040468655)) (lf 5436448837) (lf 9150666052579048063176)) (node (node (lf 10330428900450345582600) (lf 3375485) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 104465886920854) (lf 46734814781461) (lf 13577312605488510795824)) (node (node (lf 14966841503) (lf 13422878792) (lf 14966841503) (lf 14966841503)) (lf 516143) (lf 8389353557) (lf 141303956250849))) (node (node (node (lf 368657) (lf 3473717) (lf 368657) (lf 368657)) (node (lf 1400875) (lf 116560447045686) (lf 1400875) (lf 1400875)) (lf 127007486173379) (lf 61029808365639)) (node (node (lf 83418980732527781374738436) (lf 3342687) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691421747) (lf 136354743648356) (lf 3691421747) (lf 3691421747)) (lf 7449747535) (lf 132507057873125)) (node (node (lf 50031738707987) (lf 1106053) (lf 50031738707987) (lf 50031738707987)) (lf 16711622839) (lf 1540282755446259734) (lf 8892402629997261095088)) (node (node (lf 1008894837687255184) (lf 16107233392) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 4228325409) (lf 6510338139) (lf 3416479))) (node (node (node (lf 918828892453732484) (lf 3408193) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3288703013) (lf 126456320278586) (lf 3288703013) (lf 3288703013)) (lf 12101532530700077023240) (lf 130857387475110)) (node (node (lf 47830433718291) (lf 3506535) (lf 47830433718291) (lf 47830433718291)) (lf 33538661720085) (lf 53331750412361) (lf 9298240007368015970476)) (node (node (lf 2214830101) (lf 14228168788) (lf 2214830101) (lf 2214830101)) (lf 4094124085) (lf 123709622509721) (lf 141303956054201)) (node (node (lf 55528894341157) (lf 14228267092) (lf 55528894341157) (lf 55528894341157)) (lf 13624713411) (lf 123710025162911) (lf 3162383)))) (node (node (node (node (lf 1335443) (lf 3162395) (lf 1335443) (lf 1335443)) (node (lf 11745419427) (lf 100065759117336) (lf 11745419427) (lf 11745419427)) (lf 117111747322053) (lf 6778806339)) (node (node (lf 139273) (lf 3539273) (lf 139273) (lf 139273)) (node (lf 4228259887) (lf 15705210964) (lf 4228259887) (lf 4228259887)) (lf 8560262142083443753096) (lf 16712016103)) (node (node (lf 7895918115861830975622) (lf 3506547) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638307581975) (lf 6107603027) (lf 1080995317913796782)) (node (node (lf 6375596059) (lf 1187847) (lf 6375596059) (lf 6375596059)) (lf 851282596235411612) (lf 6376087635) (lf 141304224653501))) (node (node (node (lf 319495) (lf 3195179) (lf 319495) (lf 319495)) (node (lf 12416508041) (lf 116560312827956) (lf 12416508041) (lf 12416508041)) (lf 56630687883331) (lf 13134568226422339960868)) (node (node (lf 5570256915) (lf 3424599) (lf 5570256915) (lf 5570256915)) (node (lf 12819226791) (lf 131956025983066) (lf 12819226791) (lf 12819226791)) (lf 7315497029) (lf 1071986469458493610)) (node (node (lf 119307817394327) (lf 3473789) (lf 119307817394327) (lf 119307817394327)) (lf 66524279136309) (lf 14497259716) (lf 132507192107217)) (node (node (lf 53328528793625) (lf 14362402902) (lf 53328528793625) (lf 53328528793625)) (lf 4228341791) (lf 6510256205) (lf 141303889133792))) (node (node (node (lf 368669) (lf 3408183) (lf 368669) (lf 368669)) (node (lf 102815948431523) (lf 125356540198966) (lf 102815948431523) (lf 102815948431523)) (lf 8486430125394151096454) (lf 13208337187768711561254)) (node (node (lf 117108525670547) (lf 3473761) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959873587) (lf 136354877866086) (lf 3959873587) (lf 3959873587)) (lf 14027448523) (lf 139104127639781)) (node (node (lf 102815008792731) (lf 1187973) (lf 102815008792731) (lf 102815008792731)) (lf 136901614280857) (lf 122609976533143) (lf 811091)) (node (node (lf 6644080675) (lf 16912539772) (lf 6644080675) (lf 6644080675)) (lf 3825606689) (lf 6510338127) (lf 3547567))) (node (node (node (lf 385031) (lf 3547567) (lf 385031) (lf 385031)) (node (lf 7315234853) (lf 138550948364346) (lf 7315234853) (lf 7315234853)) (lf 128106595147973) (lf 57731273498697)) (node (node (lf 47832446984211) (lf 3309933) (lf 47832446984211) (lf 47832446984211)) (lf 11363464594523139899412) (lf 62128917192777) (lf 7584211047)) (node (node (lf 237589) (lf 14630821978) (lf 237589) (lf 237589)) (lf 68723570860085) (lf 123709622493385) (lf 140754200232120)) (node (node (lf 11611185315) (lf 14630920282) (lf 11611185315) (lf 11611185315)) (lf 46734143692867) (lf 1008928926440472734) (lf 3293455)))) (node (node (node (node (lf 1089541) (lf 3178785) (lf 1089541) (lf 1089541)) (node (lf 15503581351) (lf 117657945423896) (lf 15503581351) (lf 15503581351)) (lf 7822338331541218279556) (lf 1876069)) (node (node (lf 1187977) (lf 3211601) (lf 1187977) (lf 1187977)) (node (lf 7449468971) (lf 119861129461846) (lf 7449468971) (lf 7449468971)) (lf 120410282221763) (lf 16175145189)) (node (node (lf 31337759301653) (lf 3408249) (lf 31337759301653) (lf 31337759301653)) (lf 11437260579666835849238) (lf 5839151171) (lf 62129856946257)) (node (node (lf 10805829787) (lf 10201653272) (lf 10805829787) (lf 10805829787)) (lf 1135011022027194524) (lf 12765570287405265141786) (lf 25636487230))) (node (node (node (lf 1368199) (lf 3457327) (lf 1368199) (lf 1368199)) (node (lf 15637880997) (lf 125356405981236) (lf 15637880997) (lf 15637880997)) (lf 98531217821735768159698950) (lf 129757943210180)) (node (node (lf 84672462880915) (lf 3391835) (lf 84672462880915) (lf 84672462880915)) (node (lf 1450033) (lf 126458870415456) (lf 1450033) (lf 1450033)) (lf 15906480331) (lf 62129722662957)) (node (node (lf 7969714099905612644488) (lf 3408255) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3825639449) (lf 118761551593620) (lf 132507191877809)) (node (node (lf 6509830169) (lf 15033491552) (lf 6509830169) (lf 6509830169)) (lf 105015911309471) (lf 8389402653) (lf 3219847))) (node (node (node (lf 1286289) (lf 3522871) (lf 1286289) (lf 1286289)) (node (lf 837765199746654370) (lf 136351656640566) (lf 837765199746654370) (lf 837765199746654370)) (lf 44535120453701) (lf 131407277777063)) (node (node (lf 117110136316053) (lf 3391845) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959840787) (lf 16913350780) (lf 3959840787) (lf 3959840787)) (lf 13893198023) (lf 132507057823949)) (node (node (lf 120407194820755) (lf 12080685108) (lf 120407194820755) (lf 120407194820755)) (lf 11584834534455804051498) (lf 999917878962077846) (lf 2039929)) (node (node (lf 3422904355) (lf 12080783412) (lf 3422904355) (lf 3422904355)) (lf 1441185969645944864) (lf 6376087583) (lf 3227913))) (node (node (node (lf 9961593105864873607174) (lf 3195205) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12684992683) (lf 123158724870216) (lf 12684992683) (lf 12684992683)) (lf 119310502125705) (lf 66528037642341)) (node (node (lf 84023517546408279781031942) (lf 3309935) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103915996881045) (lf 114912858317001) (lf 7584210991)) (node (node (lf 12684861595) (lf 15301910628) (lf 12684861595) (lf 12684861595)) (lf 4094074909) (lf 119311307448473) (lf 2072811)) (node (node (lf 125905692565667) (lf 15302008932) (lf 125905692565667) (lf 125905692565667)) (lf 46734412161093) (lf 6510338081) (lf 3227925))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f144534c81804600840df812f101e1f4446a85b913221ea44c4855b09ee172c3004c2d990225e462188a70fb224ec6164c8586961de2640c023004206fc097880b178b1f6449d8bc4972b25c407589531296008c0108b450aba172c21484e5190225a4642812f037e25e42f7853701260fb422b8b9517ce25825cac02700421e8449d87d9111a11b4338821f17293216606880a99070d2c4ae4c818b96009c01280230042112c4c087a112761f6440588dd025e06fc4bc87ab0f5e26444c48537083625f430a86bb0c6931fe36f806e98fb1b3c3a74c7b8d5a1de263cc7010f392f7e4a9894b04522f7a63bcb8911b92f7e5ef80928cc32604330855c98eb2e7c5a44c738bae1e925bec027004a2df2638c41b0c7d31be3d085db130a1e144ba4c398dc630e2636cb0710992dde5bb896498cf0cc40138021067e25745aa82210eea260433886ad12d22d86633843316c223ba635c6f718d318543294c678ce2083411086ad0d4626044b4897d0866319630a865698c730144b64c618c2a1bdc339865498bf08843334bfd804e00845aa834b0eea19c43568bfd12d131762e987a098b7112c3324c5984422eaa62bcb8911a131560128023004204bc17c8c491019314e15b809296532ca449d4c5186961dda627cc4910dd313640987d5124e1d92625c4cf0f393126499884a984330843ce4c478d5211c427b8988988b19f43b34c4396ae25d4620c5e70ab530fe2b88c24987b223c61dc93311bd30e6372806e986f1d940978927186b236c4094c338f4225a45b0894498632bfc37b8b8c985f1a9c3b94c2d97c21e844c085cb1857112c2af4c29882e14da613c855127a21b2612c6ad0ee5308e3e8892098432e2c57f4c1f9082205e4958816983b2484491887098371ab45cb4c198f4213543cf4819925a206260bc0250442081c4c0897d0d7619cc5a34c15981a212224ec49d07e5304e3b28c1197161e82607c6fd0f3930363ec893b0f41302e1a7832898130d3c3bb4c01804a008c1c082f91092212c600884c98071ebc4c48c03180a25b42bc8779180f19c411086a30d5a26044be896917c210cc30a894311da195a602c02700462fe2601c8a7115222ac600c7d90f9e1f4449d886f126a1e7c1ed87210f212ffe013802300422d541a587770eea15e42c1867112da25a428a853311521f3c4478bfd88da10cc110898097f7081c352864097f314542994bf786960ca25fac75d109224f44874bf3882614da5f8c6e900dd2fbe48f8bed926624c25f5c34706512fa62b3877897cf0d3c5f14be58ace1dda5f1c22106552d5e013802316ad2f863d7879f0dee26225efc5ef0ab52f762b3877297b71a243bc4bd98ae21dca5ebcb1b10912f562d285b912ea1e044c84bd391be19543e788e8974f18545d34bd18b9e1e825e3c1bf178e25e25e7c5cb0ab52f3637a879e979717cc2b04bbb92a225243b2891d0fb224ec3d0879f09aa2eea5e4c0270046247448f87d90f9e24ec454853312da2f1e2b18bc58ab6172c3d04bc390aa1f645e0c91d0ec92efe1b7835e977b0d3c1954bbb8e0601fa429c7d710a52ee62b68b50976f0bd45dac84b17671f3c5d8c91f0ec92ebe5c58764975b2e343b24bab868e0caa5d4c7d5115d2e9e0138025004218cc46f8ba58f9e223c2368ba3885215725d0c633173f14cc471890b11592e7646d8850973724cc4544b998dee11c43cf8b8911192e5e1aa8778972b06fc4bc856d0ef21dcc33383550f561bd44ae89910f3e0e045a14b93965e213a5c8c6dd0c812e3e2148560971b1e7c5c5c91d171324f449d4b87840e0c0a5c2c6bb12f92e0e5a5891c9703248449189068f8f1f1c0a94b7f8862194a5bec6150c652dee449890b12492de63dd883504a52dde3c1899096eb0e841974831923620c2430c7d910c12dce3c4897496e3254c4a583bf077a024a5b7c7d9123a1d9a5b6c54709a61e725b5c2d116d3009401182f496cf112c59b4b658836125a5b1c6890ee52d8623688958faa22525afc57d0ee52d763d38b5b916e248c4a04b59889619aa444c91b11112d5e28b8532966f15942ae483b966e212a3e3c81d0f8e20ec1294b5586960caa5a9c68f16a31ebc3b94b4f88961a543354b4d85a20ddc1784b4b927a239a5a4c4030c652d1e30a8630968b159c2ad4b43859e24ec4a087d90fa22124436885905e60f7408e831a9683190c32084c50dc201ba59fc6430c82131420f4b3b89ce2cea59ec21b0d2e19aa59dc2bb01252ce646f8b379266247a59ac0f901ee2c32476c90b11d92cce0f586449663030417a4b2f8fa6238a596c0f506352cae3e7884b05e52ca63ec88a6964f1f644598546963f00240f78b1e964b15cc2ae47f18fe21f9602e87bf8f7e1f92591c7b900112c860048b1f80ba1ee449587e2963b247458dc93d10a92c6633f8630962f1fbc495889c962b0ecc3cf4b138d762c461c08790961f112c2ac4b0d841e0844585c00900fe1ef449687f096131fc403f4b078fa224d2582c90f127a2472581c34d02892c06085855c95ff19e43b14afd88962bee110866a95f319fc3b14af781be14ea57ac33b0ec92bce33c876095e3081c3214aef948219e45224aed952a19e454c4aeb81c2037c03789db0672278a574c33b068228c2573cae7159e2b5c3398ae095cf2b9c564867915992b9e33a867f15a9) (q (ReplayFast.packedGroup 6 0x1ebc4c88989190230021e5c12312ba00044ac802500462d5c2c0858912da25a46028b6b0b7222bc3e789910faa234c3d4885113120be427b8b290ba60f2c3004b57978e25845dd812312ba1de45ab87a9131203ac19483a10fa52d5e2fd8b56978f048c4ae802500460b3c17a8849178b1f6449d8b70977700041ac895896e3174c5db484b931a048c4ae800112b203ac012802312e215d45dd884b12da2dc44bc87ab1866310a5b8c84b12da320c425896d16d61f3c447802700421ea43bc89890ce21ab45e24b6b804e00940118bd49097009c012802300422d142ae87790852139433886ad12d211b444787cf10960bd45b582cf12c12dae5b5896516e20ca25abc025004626443da838116ae2e4c17c4bbb800225642ba812312ba03ac012802306a2258416782f510921f6449d855b0b962ede1d687a09733174c62e88b796b6151a330c923116d0c5e49e88b282470c5c091800112b203ac330835716521dda091c31716e603ac3308b990f56048a5ccc97918ba24ec3ec88dd16ae1f4c4c44b73800225641ab80eb0cc21de4594c5810b0e25b44bc8c0516523172330c3a1075a2fdc4b0431792e200044ac83570aea1ddc3bc80eb062e25845fb8b5507421ab44b481230f521eac4c489791732198218bcb730f52262433886a30d2e1f4c4be8981062e185437b8bd316f92dde5a588dc96af19c4347869b11c72d5c4c047d38ce21a8c34b897d13022df437b88e30f3e1f4c4a14b73875a048e33886a30d2e1aa44be89810f6a2df463b8be08003048c4c6834500012d5e5be897c919f083432c484f840e1a7c32048138866194a000c123131a00940118765123e1f3c4258b77024626340008765123a1f6449d80f512c203ac4ae8beb074231ba000c0eb024626344b880010686009401180210eca247c49387cf0faa212c40982f905ea04bc1e5875b037e2f244bc47c3804a008c1678bb6831b081c34f86cf0c8100064678123131a0d144ae884f12c225c407580270046008400089490eca247448f8925124e1f643e787d30faa24ec4548893102604bc0d9818d037e03fc4bc88070f861fcc5dd8981178e25b46218b570ad625d44b485e716e5233e091898d068a2574427896112e203ac02a8951004e008c010800112921d9448e891f124a249c3ec87cf0fa61f5449d88a91126204c097818d037e03fc4bc8803100e1eec3e1889d0fe62eec4c08bc712da310c2b5860312d21584214846917be233c27e4bdf899a312a5e3c1bf12f22f1c2b183a10ab60cbc2f68bde97772eec1d08bea919724ac4654b738ac2183c21484ed08d1233e01380210852112c5b98968909f048c07880eb131a0cf44b88027004600843b2891d123e249c3ec87cf0faa215449d88a9102604bc0df8979109e158c4b6853316ae1d6c4674b738d0a11b2467c95112920eb43cf87a1063213542f282a30ff3233c3e6c07f0f9a1fe2427c0210046263419e8765124e1f54409812f123e1f3c454891d0fb224ec4b883ad037e25e46218bc712d920463d283e10e461802091c84f01ea2584075881102462dcc6334be786ee0d825b9cb7317cd2e3e27b860096e72e3c5fb8b5507420cc408d822113022dcc4bc857912da2f845948c0496e70e845b989910f52262462e8b99127625a43ec857d114e318a5b9c3a10ed6254c4a5801f16e625941ba85b912da15f4025896908662ff43ec893b18b92ff6013802110da22341ef846d057e19dc126820712f92dce2d48b72971f2e3c5f3c33f12b92e3e198877916aa2d8633880270042306c34b896916c22602408c84f01ea25840758b8f17ce00940118811037e25e42bc896d17fe257460288af0faa21445bbc2f907022dda408c023004204bc40887d311262ff44ae8c5519162dde1b78b7697cf30244b04b8f92c22f9c4bc87ab0f5e26444c48b8f12ba2fdc5aa834b180e0e84106857912da300c602836d115a0c0c3e988e3182d2e3e5c78c00980f2fdc5aa834b0ef20e841068c0699170e0462a4c47874231725f3c1bf17cd302e1d0832897cf0084011812f10161f6449d89610ba61e845c7c3a11815213e4b880eb109e2e3c5f34c3d91521f3c4478c4697cf32242b889690ada25e4198802700420ce44b08be70eea260433886a90d4626244be84f716fa30f42384c8986621dda5c7c339067e2e3c4b0895d07422fda5c7cb8f0ada25e42b3896d0ae225a419c896117ce26045cc89890f52320e2dc89909733009c01084f70cf62e625c7c95312960ce419f896112ba2fdc5aa821d0aba156c27281af0125213e4b88b8f109d2f5642588a905ea2e963ad8532971f15b44bc856717aa25b2427c0eb12e22e3c427896d184a25a45ea89790ee619c4621802700422e944544c33932222bc1c087d510a20be2427c025004600845a2855d0b961ddc64487d31022213c0978c3307960eb417c8c8299131dcc338855d0852009c010889308da1ab44b44c33885230ca643c3ed08ad30ce3b98671004e00846128c329907320c4b04c8187420eb41948960985b1a8c3bc4b8f971e0e8407583ad181625825cac2cf05e92e3e4b880eb004e008c0108b950ada159c2b8897912da25a40df812f101e20443e887d311aa224c2dc89910f52262427b860108d2172c5c74bc592d213dc2384b9592e203ac5ca896d185a25a464089791886) (ReplayFast.packedGroup 6 0xbc26d3c06b00da0e5a6d2c1af0789368e33a87631706195a6d0c307060606140724d9f86ea29c259fcb3f1b3b00bc3214d9b898614326ccc2d707460c626cbc6a919992446488875c9b2b07ec3204c53807e314a6c9c02b005e14ea6c8c285072d363e16882cf149536362b385389b1706ac2b04d898c2a2b4a3f7c92b0fdd361e1f784a69b0b2ae42be8a7c96ef194c5bb862e99b71d7466d854691f700ac017853c8fc7017438287e3125623ea67dc07f01f61fd447e8808916733ec4594d8385a20bc26c0c6a71ac1348e052809f085210cc6914d7f8d9e281a6bec3a1065e278a63ec0a501461c1c63e4d4d8afa3532455c9231155238649188e0901f248c4074d719ae2250a6bdc7890789224649188909af315945874d73814a028c35c8d729aef1e244f34d75926a216418d485f90ee217a6b9ca070e0e1d426b8c8ed0ca535be33a867d13fe27ac2b28d489adb276c08589e29ad7006422881150ac131de30a86bb18ed35a63c28a069acf10cc6b2c5470ca6358e47688b89ac3029404f899b010a125424b840f08b52dbe5b788e69abf2e2c3ce4ce3814a028c6714d5d8ce631ac67387a09ab7339c3ce4d598cfe1d826abcc230ed1355610d86669aa72fbc3b14d498ce219f46a44d5187420c9a6a7c6890ccd35363508b649a971bdc5054d4993d62d96052809f16c9351e4a187311213242c4844d4589ee119a6a1c14713b5350634e8c709a7f1b7405280a30f521a6c3aa4b9d840e1a3432148af915e2e741794d3d874e1e7a69dc6f7086634e645b879c9a6f03d419c8cd5075a337418d4d3586362cd418c47f38fe601fa699cbef0ec134c6343863e99c71bd4671493b96de24ea671cce30ea134be3838a069a5b0f9c24c4d2b86861d92694cce90635236646d88d89a4f02044cd80df01b20452692c86f07b9348e24789ea9a43105432ec63f0cba0fca68fc0a1013e0d5c2c08d0c9a3b03ac2a74d1b8ce21d825d9cbb31261346637b879c9a2f02044cd81330172045268ac93910a60bc2689c72b1a2324ec687c93d1205343606f81469a171bdc33c8d0997a61e723ecc7d912761e84683c3a71a0b279c681c787140d3406050809f02160d440a24ba381d62e8a67fc2cf05e133f6050809f06620cec1a289e313b6042c2b48144982f042c60b4cfb8fb224743b04cf999ea1d4267bc6f50f3933d635c862e99e7029404f844b0d2a15c424a4cf18ae21de2677c0c905e933b61d68bb719d70c64674c94110b3248c42c4ce7928223ae49188ea99cb1dfc5034ce38da2281a670c10b0289337e1a2876499bb22ec46d885c99b722d4499891099b3028404f8331068a05144ed4cd7862e247266ac0f50a951f4e3e988ba999f333c1794cd38146027c668c34f18a9333e18b8848999b0d543ba4bfd97fa18c2641c0a3013e0cc419e8c8299972ce43184b058eba2c143b34cc9844e19aa663c1bf171d33163c1878113ce27dc661c3a717a121d64a383dd0faf1f5c43a4cc18ba61e72583cb0711c132fe1a58302997b13dc3954cbb89ee1cca65cc0a3013e0d3c1264cb78cea1d8265ac4010c5d32ce28f87ba996303d4657c3a30635197e32f832e995b0fd429e4cab8d1e1ea43ba485590aa24f44054ca981820c1a653c6f50cc932961d6831e88c31534230812a994706ec06381288f7b24b43de4ca1837e0f8a3f8c7f100fd327e214854c993b03d42a64c9b84ea09bc1f14c99859e0c6a64bc35504992fe60648bf8992b0dbc1ee4c9386820b441b782f099231a643324c8f84420cba646c7e300b9322e19b89e2991318ac2994c83849608844f14c818d0631de201862e973f0b543dd4b23973e18ba3ddc7bb164531be219854698cf0b44631c0c905e523fe03f87050fee233447f4b2582162c921cdc3ef097a10921ccc39b00d20e6262ac2210495312e26184c10c7d310e38782250ccd2e9e2298ba6987b1c3c3a94c338c8625fa60bc5690ab9301e0d1832895ef15fc57b4c0388961572600c207060d2ffe1a0876497fb2ce43b04beb8eaa0abc3a54be1923e1d825eac21906552f4e4a08bc998461d82449c90b11252f1e5c68760977717b4223855e974f1c343324b7387da14da5abc20d0cdd2ca60758be291bf083418c48a987663172425c29907c11f565cd891e8fa71d8c3ea89268fa301240a143cf875a1e7a1e6c20d0ccd0c461ab8776824726340918311000225641e683cf19111f3e106832a879f19c401380210b0216242c3857512da25a44bc8971187a30121e6c3310ee90c46091898d06220f3c33886a30d2e1ab4354897d130225a44c48b7d11be23843e787d1120a24d458989910f5625e437b84f70e620f343e943cf866200044ac8b5712e21de42c085890b0e212c4b6896912f222a43e788d30b7226443d4898909ee2ca42e983cf0c012d865c4892e96af00044ac83cb8aea1de2188c95d024626345ab833107961dac075831112c22d543b58b60862319c418886a30d2e306c4be898112d218542198b7d16d72ddc32b4b5792e22634091833112ba0f2c3b5867101d61a8c34b8c1b12fa26045d38968879700044ac87790aea2dcc4b84123931a048c0008959079625c41ac802700421dd433887770b12161c4258969187a25e2425c58118c50f2e00089590aea2eec3bb4123931a048c4ae80eb10962eec1e589790f56))) (q (ReplayFast.packedGroup 6 0x2a5a71ac8070fe538ce4df8e31914a24fa717cac71c5b1dfc5604e2b957638a63bf8ab49c4f18544524e2590322c22711ce21155e176c5504e218b9e174c54f4e1f85ae0c6270ecac50b522ae270cc4db09ca12526ecc3a306ea0f6a6cec4f509e21fc2635c0f50a9d275e15a82b903d10896112866e93a7010401e855c9397272c53849c7938e273e1d387a0939726fc52d49c7976e292a4d5c9ab15b5270e0168d9c937f0ecc3d049bb94de296416b83b306bd26de016802b060d26ce0d68116935f103c24749ab8d762b2a4d3ca2101ea294a4d1c1110651267e03581609337010401f866e9333295c1a88a24932715f44bbc6950ef1128e20a84a307e5255e2be894f8d421de24a5c2cf1c3124f63398c6a803b262c00e492d92e624b2495c96f1255248e4b189229237264c48d491992f6246248bc98f122d24564c38914922725ac489491192be2442487c95b121d242e4c1890a91fb25fc47e48f592ce23d246dc97711b5024e4ab8092919b255c46648c392aa230a01dc029007500c64a6803090d7007c4354933805a376213dc2a904f5012e014804a808b025c0224047812e011a022c0330089011e01980468127253c0494015802a024a009c013012500460088092803b273c00e492d936e0072495c9b30039248e4d3801c9237275c00e4919937e007248bc9d3003924564e5801c922726bc00e491193460072487c99f0039242e4e3801c91fb270c00e48f59356007246dc9bb003923364cd801c9187266400e408981120072043c08700390106020801c807f00fc00e403b80760072018c031003921ae4a5801c8117022c00e403d807a007202ec86b00b9002643580088fc321ac3f0407f919a01fa3e4c8cd0f911fa647e87e88f9723f43e547c591fa1f123e0c91b0f8120a648d8828900f246c40347ff92361ffa3efc91b0fbd22fe49688f4917724b44614899925a226241bc92d106d209e49688268ffb24b43fe47f592561fd241ac92b106920b6495882c900724ac4014879924621e2452c93312211fb649987ec90ef24cc45f48639266218a41fc93d107d219e43b8866902b21dc40a48a391b622ea1f5c90b07d50a9e48582a68ebb24643ae487b922e1d7243cc9130eb920fe487875c8fef24543ae4527914a149a3fac8a30a4d0fae43d83ea8fdb21e41f542a7907e0a9a03fc7f700fd1fa63fa807e80bb1fb402e47e78fce01723e5c7e900b900263e580088f931f2400447c58f8a00223e0c7c10011386e33c8671040e19f45438ddd8836190a5a1c33516852dde30a8b76966b00d459a4b0d806e2c326d6c0411b5931de33d8c769ad700546b54aeb80562baa3dcc0250f71368e30a8da29b0315f46c04ca3867e328a3bdc3590ef536ae0208daa9bab0d646ea47c3866e1f0a07ec03501f90b1604d82c4838302640e040cf8046033a0f8c02503e107d601281f483e700940f940ff806a03fa07dc03501f5085601b8214842700dc109443b807210ea21fc039087d10f601c843c8813009c2044407804e101a27cc09d09f10116010804489fb027427e44fb813a13ea023c021008d033601180cc9bb309f46ec427b814609ea6cdc0a51b3534062ba8d0098fb1a1c63e4c878082321a669c69719a5116e020845a88ab010422a44598082116222bc04108ad108e01784228a270294289450d814a1432288c0a50a21143e052850e81c700ac07140e580560392073c02b01cd072605081c8839b02840e641cf8142073a025c03b00952cee0208b3a822b00f408a4117807a045a08cc03d0231107e017841e81d300ac07442cd81460b320e5c0a1039508ae01f822a884b00bc2124421805e1082213c02f084d082e016820a9b0f00ac6ee4c9f897a361a1cdc02f073519b618f831b041a1d6c64f866c8f73185430d861d001207cc3dc892b104938663ac82d903e218c213dc27b0599385e0df833f07b93856036839e9c27117c3954e1187421e7a707c0490929383619a8b2c9c170fb43354c5798ae1802498c9310ec9382611884909c0f0ee43cf4e058092051a701c2f1109b248c4264921924624843b24e018bb62a3a6ffc4190c8d24c6498891e9bfb147454646d58da61b5403747ef8fde01fa6e0c4331b81102e237847107ca102a6fdc2a505460c626fcc3bb1bef17643d04df5818e0e2417947eb80ba23343f54df38bb614742a34df18d7219126f7c5a9151d344e27b8d13198137b616780f5066a0c7466e854e9bd715b43bb4de98c2a2a4a6f3c44b19211ef63de80088f7f01743df88429103246c4404de5852e0a5418c4de38dee33026f0c0c105e5377e3ad8cd490ff24b443f477b8d5a16243bd4ddd817605f40734ddb885219a26ecc1e50415375e37a84290cc9375602485890289374e07a8a1c9ba3012424b4dcf96c21e42498c93312621e426e6c20f0c3a19526e5c6ad0ae21dea58bcb1700fd37262e78d089b8337043294dc78d461dd2687c6bb0f21239e68788e69b8b1ab46784dc38a3a2a3a6e0c7570a9936fe3c38a969b7b1cb43c88bed120931fe20c863e8ddb25043ce46e18dc231fa375c6eb00da1bb2442c92b110936ee11083269b730b5c1d983608787089c19743c1878602341e04db78cfa10cc3b08cd70a9d36d61dd8db38bc61e826d8c7591b5f35c43cf4dad88aa1364273874e9b570efc59d4da99076) (q (ReplayFast.packedGroup 6 0x117e37b86730d763ff4396845f16fa23745978b89126e1e7c1e487909ffb00e437b86730c2a1aec4838905120623845f68b89168e18bc5be87910f3e09d4200817911ce3fe63f28ff888bf00e437b86730c2a1aec395872d09e6117c31788dd165e2e2449b879f0f22239c7fc8ffb82f209c43f248e78dee19cc35d82a1052e3184473872c9ff313440ce8b089fef0c6c150831c9feb147c215854c9fe708841a782489fe3030c16a82f29fdf0e0419f884d11c20be417880c701861d6416986310c661b1436383f916413fb620b8f6c9fd7004c00a803c9fd3177463c4fe78e0e199a7f2c7851fc7327c2d14fe18aba3f7e2728c869fbb0fd429b4fdb883a34c27ecc09d012e11c44f44fd78bb62a8a7eac0b901c53f4e274871a9fa33be41af4fcf819234ac41dc83b05e534e637e842f1a713f360eb81f29f971a143b04fc98a2a152c66b87649f8f05b44634fc5819204aa7e1cf53153d3ba6011802102462da477489589f833b8455c4fbf8d761caa7dec7eb1ea13eee2d985b51cbd219e43389389f731e1455c4fb78a662ea443d4c63867e318a7dac47707da10827d9cfb316111fe63fc85e49f673b3441f4fb191d619847c34faf8f3a1bdc5694fad8bde17b47554fab965e1fda7d4c09d01361cc27d3c3b51f4b1bfc3cf4bf18dce2fc27d1c1810c253e8621484f31f3f0ffc2334f9d805600bc29f896e9f37028405286129d6f00b40178eb70c893e662bb85389f2f00e401a854c9f2b1e044dc4f9389f201744504f919cd62b8a7c7c781156d3e362b78e869f171e1455d4f898aee3b9a587c56b161d3e1e2198f858ca61d5c2a341b789ee16f430085bf036d3e0e2df85bd19193e061bc8f7f8d861e427bec2770f213dee1bc879092033c2451d470592021c12467c429119d3de62b98e869eef0fbc25e84209e1b0e9c7864ddd8d4237727bac7df0fcd3dce2158f5a9ee3106c7b64f6f818214f27b6c5650a6d3dae05480fc966307ac5984f698ad214e27b3cf3303813d9676f8aae9ec707841294f61909a0bca7afc589129d3d7676f8e229e9b3d343324c6d98da0bca6b8c701086235c463c4f5b8a3e151a7accc491d853d5e5f68ec29eab1e145144f538f0a2a9a79fcb451b1a02e479f4d9d813a36727a8c8f70d913d3e3c28ad29d830cfc7604f4d88523d2e28a85469e9313dc7a3c6f70e5525de2c489769e8b15c458741b7836e1fc27a1c0ab06cd3d062be8ee69e7f159c6c685371e56038c1f685a300d61e1426f84a69e7b1b3c31f4b918d0e2e4279dc3a71e730dbc70b4f3789ee3cd60b986009e671fa44114f3189621802797c2290cdd3cb611183269e5705f405d80e29e533a9c55d4f278f0238a2721c0390066390c4d64f258d16316a791c4b90fc93c86214846e9d830b447604f1f901e235278ec92511da196278dc78115393c661bc879104da0d7a78bcf011b713c561db83b516113c4e16b8cae86c70d7c1b182df02a53c462bf8ee69e1f0dd4786c1bf07b93c2e4ef8011002a004c4884f098f0a290a6f7c5b91bdd3c1e48f891d10c62e241b085990f413c1633886409e072a5437b8a989e03064c05881529dff0a741294865909a2192463c5c50f96231a77ec013122d3bd652f8ef514591f0e3e189609df71d944e84e459c8a033a77cc1d304d2094a05ac54f0a8e02d407d4b07960e1e4277bc0c10a7113be27786009deb172c2e98e8915553bce0608d8c9de3159c2c08a1e9ddf008c010800102553bb63c28a5a9dd71e1454b4edd949e287476e8a8c9dd3214461a812a9dcf106c29b4ee58a4202c42a54ee3882a14da770c78515b9149e00180070a4d3b7e3c28ac09dbb15d47434edb91da1fda5b6c5e116d93b6626985469daf178445b8c789dab291437b8a409da7100c2364ed18d22316a767c44b0cdd3b3630c86170f793b2e2e98eb09d93146428d87bc9d8f079c12f4ec58f82064c40d81529d87215c49f831b0f422f3e0758bce9d830dbc75a4c038ae6300a75fc22708a63aaa75ec4030a653aee74c8b089c6b0c6c6fd8e3501f934064f189db1a0227ca75cc4030c6d38f62b88e3c9d6f1b5c4c34eb58192385c759cc4f05e53ac628a854a9d5f0dbc0dc83dc9d5b032c1794eab802a004401f4ea98d0e1902753c78515bd3a9635e84f50e553a8e57186f715b12c962258b249d431c1c3324e9f90ce251a74ecabf0dee2b0a74dc3f50a653a662dd85b70fc914be17a87570a5e18ca5c9cb9305e93a5e28c851b0f753a563bf89c89d27172c748c0eb16893a3e29287c09d1b1b2c02e88f89d1728044e287f09d1315a4743c10b0ab53a1629188a49d070dbc1794e818ad214da73fc1eb192539f66af87629cf7042c1944b27964e247273cc3f503d6190a73bcb5b0f3939d662e8e171ce71f5c4a34e719a762a2a737c33305e539b627384549cd71dfc56d4e698efe2b4a733c6890cc9399634d86409cc710541f94e6195a21dfc5654e5f876e0ed43f84e5d8efe2b7272dcaad1cb31dfc5534e57819e1f144004e558d1e1dd2729c5811ca30d443bb4e4f9c962922726c0eb0651392e3bf8a429c93053c5904e478efe28a2722c7ff0fcd390e27b846e9c831dfc52d4e3f8162167a71ec6950ee538ee04e80990c0127de4fb80150022004c46d4009881200244414e2585a222920a8ce2502a138e654e8e378efe) (ReplayFast.packedGroup 6 0x25340158029075a426c18d80eb027e06cc1ee887110da21345c482f30f3e30641dd80a91c69426e1c08955129a007c42b885917da3124438894116220bc484683dd0f421e7c60c8277097205cc14c81910fe142664aa894d123e24744528b8916361e7c60c8319077619443f9909783ba423e4188214a09f1dfc48a4f3388c2256c79985410b0e0d64827508d87020f6a844c2cf06660eac07c831a9d5b0dfc7565055857e0834014802d0ce2091a60ec765183a0f72799c46112b6423c2c2896b211225bc007800d0016245c28a89630bf60b3c1998955129a0eb43b2891d12522c6c18b87d70636417c07c909320aa0f741ed81c11bca3cca82ac96306661d9448e800b001a003c48f8bed18922e2458d83ad12521f5c82f82cf063603e482a908ca12717842178546a0ab258c1d682cf066625544a6801f07021e7c58882f1183237ec2e09054a11f003c006800b122e258c230895b066600ac0148765123a24a458d87d72126425c847813ea12f258c007800d001606cc8438c9586660e8c64a509392c60ccc3b289290fae247458d846112b600ac014800f001a002c48d8381211e04fc0d983ad07b9423e4b182cf066603ac84a508988c2256c2bd8d92a09f00ac014800b0286051c0d081189f3b1a5c3bc446192c6002c007800d06660b3c23089171f3a246c75a904e9f3b002c007800d12c60ccc230891721123e72838c7a118321fe27cec2cf001e00340058fcf209d3ad61c08fce88c3258c1d68460901b1744277446180160034007880d12360e04230897b037e258c16783331d6a0f74495887120e221645968972901b002c007800d101a24b47ce846112f641c44b78ec1210d3e764b1800f001a002c1d19086901b11844bd800f001a002c827896301ea06fc167833312aa007c0648515025220344058c4916360c5c179831b1fee3ac42a685b70b760df47fc446192c60b3c199800f001a002c849897301ea425c3d58f9d0192423c66782f308c2172c4288913186a160c09481b30c19425e4b1909312e603d41678333001e0034005891b0702425c2bc858312de25ac230c0c90a2a22bc179884910a20c5c61a8460a12f002c006800f12360e044b1909312e603d41678333005e00ac29f896f01920bcc4248b1b212b0eb418d50938ada364c4b780c912c60b3c199908f05e631241d68ec2a1231a8c3b9508f801e00340058381211b0dbc843891aa117145c811508986de421e3c188f4a057003c006800b0d4e1a5481550858ada156a42ac12b10aa0c72636cc6d0f210eee1dd831b03361e827bfc3871efd420e1dd80f10635420620084b108cd41fe3b2907d99ae153283dd05112f541e601780290a1615ac24b5045a08a00bc016869f0c8d41de007800d00161e0c48d5075825e118c27d4ba990f61d744528ba910a6247c29982f50c561d9a434c7cb10d141ce2ed885d11463352838c5671b2541be3bf8986a0db003c006800b0ada161c2c18973121e25ac20188ae9f3b003c006800b125615e47ce506b85361fba816d02d10b930ce338802f005a19fc6195069907e2472833c36d12613abe1d28eaea0cb0edc6fb506386863f3a639c6fd18e541861f0817107b5417e0bc905d82e60f7282dc6fd0bae1e7282cc2c11bf61cb269cc5e11a7134ce6998790a04b00bc0169024a0af07bc1be82f0a0ab09dc3f85053877237ec3cf5051801e003400585b9209f23ec495504d875a0c62825c53105e941263838ed0a08f1d9448b50458d9e261a665cccb0ec5410e0d9813ca083308c66f503f912a21ca81ec6170c321eea81dc067005200b481cc249049a0aac16650378aea40d61ac8776a067003c006800b0f5e00741898697130536f637b8dbca05740ac00e50318eae14ca817c60f0ed6182a816c8a3193940ae189890a999f14540648ccf19a940a62ed8bb6a04f10141fe8b20a04b1ae435d864512fd408e3c088daa04306940e5501f8ba6271a36dc5630a711b6636d86d900dd407606f8304a0370db418450198a9a358e6b18656a02f10dc21c8b0aa02b0e4c1ca806ea0271b3c3a548af8a2a03244578532a023142c24a500f87da116a595cb2b10ad40363958b810ec5402e10386409aeb0eb41678d75162140261c281bb07c53e4e3c88385070612c47c9500791c2213431890058eb20bc2801c1a503913eae7d5862e9fff081c36d86d906060c1c0c2806e9c2727ec00980111231354630c82d310f12c7e1c0833f05f23fc4473c1ed163d21fe1068d508a870e1c363879088bf186416988a486271aec30a86730dee384c3cf83130ca623a44758bed120e1e441e4872c86271bdc709879f11ce0e843ce86730c2a1aec01c845f09a23ffc483890511c223ac6118bed168e18bc5be8c610f220f9410684b502f209d47fc887f110e10ec2a1831290ff12d410681d118460e8443f87bd080e146c189c76110f2283418982e713c22774800c34b064d3fe601c8ff89fff1bdc709879d09a2117c01c879f11ce067433986bb1f521cac3f7889d096217f427c4e138dee19cc30a86bb128224fc4a188e111d62fb44848b470c5e2df463087911f5209d40e884b502f21fac4158b1103e1117e37b86730c2a1aec22f879d1282250c47089091c2618ba22fc43308521bdc33985cb08be3ea44f8890711c2308c63b89ed0ec228347fec5670ab1)))) (q (q (ReplayFast.packedGroup 6 0x31dc81d833120cd427628a802f0052003c006800b1d9615344bd84290866244c2c18492a0cf003c006800b0eea1ebc3d4897b0b72246a63bc84512fe003c005800d20aa242c61d86a90d5a00744b58c77209f413c48d505588c200a40168ff38d2e3fca75bc331005600b475b504388c200ac01483a1064a410c1ef50458a2a1532812c46100ce00a401682211b7630cc1214eb7868237ee183895e9be30db46874de5831e06443d04c33855a0b325e2c10b0ade31024e1c1bf019204a2422c845131e1a8c4e14845801a002c0078bc512220d044224bc588c200ac016884b868e0c1a422c00f00160034015802d10960db4184891107022112425c02f005a37c4425429585420a524b1c1db03a20bc214ac29507b5212e007800b001a24c4422ceb712351186619898b08c241144bf4461801e00340058bc5122e30cc4c58dfb12c63794230895f005200b43b2891d12522c6c3eb902507b60f7415f88451226212c4b986ab20ce0934106835320a9212e425800f001a002c2b9856b121e06fc4bd509985b6146c4525067805200b43558246908b37946fd800f001a002c5e289170eca24a43eb902507b6247c61d8c330d06419c84c8295215a427420086370c5e074430a8215058a20c442250ad801e00340058bc5122e40948339099041a1a0c6f28dfb0eca24a43eb83db057e247c61d8c33131600a4016826f168e260c3498246a13b37946fd800f001a002c5e289170eca24a43eb902507b6419c84c829507ba30cc4aa801f02e61f9442182c4a133258c007800d00162f1448b8de50eca247458d8dfb08c2257c70f88f512624262833c00f001a002c5e289170d0637946fd89630eca24a43eb902507ba0f6c48e8b1b123e30ec2308955129a007c139817309721f9c414906706321d6416d82d90f820fe40f88632a0cf255425c801f1bca37ec007800d00162f1448b876512521f5c81283db04e60f740b990668997132c27e5099a132246a833c7e5108630cc14a82c4a04b11844af802b005a406a619c00f001a002c5e289171866246c6f2846112be00ac0168309204a419a845c0a9164130ce84e897b001e00340058bc5122e37ec4b1884b1bca11844af802f005600b484c8c33060e0c244b3876906da0b5c48f8925123a24a461d8b9b11262c6c3eb831b07b60f741a9890f01ea0474090892d0ac615ac4b7896b2116260c5ce897f080642a43938470a117212c6f2800f001a002c5e2891718661da448f8b9b213a25ec4b1846112be42644b382d71bf6247458d831b005600b4183830906da24a43eb83db06a6243c07a892d0ac625bc1ee811d0ad625ac07681bb0586387c107908b12aa253400f8533096a0fdc59050a9880640c4640509d801e00340058bc5122e37ec4b18de508c2257c0158029005a2bd448e892916361f5c84e836d07b60f7415f81b3037e256c1a9813d048603ac106831ea14f10cc27d50a58e4e0f8a336c8590cc219b2425c46112be258c005800d001e212c16b88f52132246c6c9896f0b5e236c007800b001a258c16b90aaa13b11844af802b005a0c2284cc02b005a0e441845055921e3cce07a831e9097212c6fdc3ad12c5212e4258de588c2257c19889b6909711844af802b005a379442f89290eca212c4c74de5801e00340058de510e2308c5e2891708c2257c015802d060e337c1a9895a9bcb37945e2898e9bcb258c18d831901d611844af802b0052003c006800b005a0c241b683dd07b606cc6f29055027e1da448780f5037e24b44bd8d9312de003c006800b1882236c28b9098978b11844af802b005a212e1aa830688c3258c0158029001e00340058333059e11844ad83ad10962f1418d80eb027e06cc85489470fae325484e88f4978b37ec4b98f3312f642944b1484b9bf625cc799897b0ba6258c1d6846112b60b3c1998955129a00ac014801f214e2f145ff898f0b0216244b7896b0a2a42b442b885d10b2312445188711282417c75890930b6e41ec3d280eb01f21f9409e8b090366212a856c00b001e00344b182cf1e6625ec230895b214e2f145ff898f0b0225bc2d288db075a0ccc0158029063603ac09e81b32152251c3eb8c9521571e2447a50a99e66258c6fd897316e225ea5e2c9631e6625ec6fd8bc512e5429e6fd89731e6625ec4b18333001e003400590a7122e1d945e2cbc51239429e230835912b5429642c90a392822dc284ec00f001a002c3c18789123623ec46d85af12dd41ee1be82f1204309bc1ed4dfb92c6003c006800b08c2256c8108575122e42744b783331bf61d92810c46112b63ccc83d810900ca00ac014813f2042156a850c5690a7541ee230895b001e0034005907b213a24aa6fdc91d1712258c1d68f3312f615046fc879f1832258c199891d16360b3c6fd891f18920eb4799897b08c225544a6801f1c6a2c240628e9906fa0bca83dc963075a3ccc4bd846112b60b3c1998955129a003c006801f001641ec2ba89170eca24744948b8916361f5c6fc87a10f3e30642ff8dfb07ba2c241be8e98a0f7002c006800f20f6246c4b183ad1e6625ec03281cb08c2256c1678333005600a409f80eb063621644a087a10b9e408a83dcf3320f5427e7ba8044a13b15a46c9509b905207ca837c4d10ca53cce005800d001e41bc48d838108c2256c799892d0ade258c167833312aa) (q (ReplayFast.packedGroup 6 0x148c747459f8b461e240cf817b02c105462cf819502da0542857c7990a7a18f418450ad91c221348028632a13b142c2bb8608a0f31a4c83bc21f0ccd32d63628cb4a0db278c0098011002a248a82acd7916ce06b408a50478bfe3072821c79f1832379414c8b08a077009c0128636a05725644ec87eaa04b199c3328445044e0102811c62320092d5e1d98b1506321bd45ab490f93b6004c00a8011121d4056167833306313ffe0d581169647100c5914feb85861fc27adc3e51eb5002e00590149f5b002c7d64ebf80163faa5f8c00b17e11b6600586d89d57002c7ff4dfb80163afa6d4c00b1d5502260058088810f002c043403d801600f2045c00b011500fe005803e93a7002c4e94041801601024cdc00b13351b8600586e08dab002c36a4da18016368261cc00b18712d060058b4080df002c0374c77812a254c58fc0c9037e25ac0978e990fba011a4e1c4c5084126de2ed879c931f12f4252498b850a0b324c3c92110e1260e0bf816092ff250413ec33b1241097e13e825e92df002c4b7497b975e26fa4b9c337059e36a43b1496f8dea1bdc4cd890a92bf145469b49558bc60ec43d248e7880a0ff44734917832204a2230c1ed05a60bd2016c0f5025100ae353802c80531f54299401f869e1aa43be400f8d522d42005c02908c2002c1a3895e801b1b1c1c187908017261c005800f001a007c01548458e6e183a00fc01f1306211448b89351621245e00f8983131e003c006800b184641548234845908a25fc230800f001a002c35d898b122a244638388fb8d26317a1e6c6f5079900b62c18772803f002c007800d08c200a41a38911069e245c1a6890f11f625bc422897f131e32dc48f8b9b124e30d462480c912d6007c7e7836f11ea3ad483b401f819221144bf8955003e1d6c299840508060ff401687db191a011c0dd812e92d70df40f782f892cf10cc2e6c51d0b9a151a4adc51d0bb631ba4a6c0eb065d163e16f835e8603177c3d040c78712031c17c42ef8bc231e209bc3130039024e28e9022805f0fe430b8632805b253400f82d505a61eea015c77f123500a66fd903b0056259c006800b001e26dc488836f05a22c7c48b88fb12de263c23082ef122600bc0148c7706520c9c48f8c4905e6032410e902b12b500a64b3800d0016003c4db891106de37ec58f8917131e00a401683a10eca24a43eb824d00cb0afc1ed402f9bf6003c006800b163e245c47d896f131e00bc0148503092210a4223844912e6242c28a876519ae41b2015cdfb005e00ac014800f001a002c01680650602244409b892d05de244c83c897b0b1e024c28184470921163e007800d00162c7c48b88fb12de263c2308c770652249c61a89c2812711841df83bd01250bbe6fd800f001a002c58f891711f625bc4c7884512fe1184014802d0d06100c3b4891f125230ec3eb82490442093448582bf0c2a32045a481ed03de409406482ef12b6410c8564137801a002c007802d1bf62c7c48b88fb12de263c23080290a2a1d9448e8317026e25ac1248221121610cc836413791f625bc007800d00162c7c48b898f0eca247418b85151bf6118409b84290a9a41b4075898306520cac1148449077e024a09bc54112de00bc01580290922124c285858f026e25ec09e80eb1d9541b64c7884512fe11842a68da30f9f03ac3e75067841a0922032c78300c9408e2ed854a93871184007800d001603ac08589c3121d019e0df812880cb00ac016806700ca0c1c1cf4dfb805600b48118dfaa057041c0495023931e003c006800b163e245c3388769124a224c48f8c3b108a25fc47d896f2046262c355869312d6242c20186150c5e2d2413b81ed204a031406480cb097240aa819c7db008940ae4aa894d003e1f9464687dd0f760114216846ca04b31245cd8955129a007c299875b1d2e12e47568c8ca0471c744c7800f001a002c58f89170ce21da449288ed08c24094485902b064e2114811897ea057003c005800d0e3a4094485892511da21144bf8067005200b46198243204708346304b1f908a25fc47d896f001e003400589b71222408c4bd8b1f12361eac3bb87750b0e160c2b6890f12d625cc06484030a2a14cc4538b4b0d52007482a890b086624f258fd02312f621144bf8b1f0f5e40cc81d4b1fa04625ec422897f001e00340058b1f1226160c815877c963f263c47d896f204625ec006800b001e26dc4888381108a25fc4aa894d003e100c3bb906d0b0e15b43ad890f12e6032429988a7115a22c445583171126214c49a909305f22c4458985430c5217042e1805d163e228421584fd08cd41461608ebaa047002c006800f20a2246c47d896f0b4a408a605c0eb18153ade1d887f09b27176c3d04c77908a25fc2308cb71b76260a603c51d0b9a152a09bc46100ca04dc60381ca931f003c006800b0662263c4958c77122e26dc1a0891098ef0cc4007800d001626dc4888c770b02364a4c7c331001e003400589b71222263c63bc33f121d263e63b88e9116a3adc4c7909d06621184032802b0052419c857509d801a002c007833108c221144bf8329064e03ac085820d12e64154485909d18c21aa44c550af80ce00a4016824304921aa461950ad908a25fc33b861508c20ca419380eb021608344b9851508664062833c325027a050c0d18587039531de75b898f0662) (ReplayFast.packedGroup 6 0x19bc3c38ec696671ae459941218242283c6868ce51426340c4f3837521da27bc2fd809512a60e9c737911713e539be87689ef1a06279c0908a0f1a1a029405085630c16172c8724aeb81820bcc06f89de824333945098d0313ce0dd46b490ed13de029405085790f5e182c50585cb074e39bc4f990b11b1a0fd47a689e3137e0b5c4a08947109a216444887d715d6376488a831b07ba03ac090855d085211b4394846895d7278c041808100c202140318aeb06663c2a737ce6f1e9b35a43d78a0b21da27bc2bc8cd3069e280c6168f4c9cdf340c4f383a70142029487689ef0af2182c2e58ce514261e844a08859109a0214040853901820dd404189e305ae44647378f0aa233278c03080631a3e2bac87389daa22f2d942bd8c1d12621d944ed81bb123a24a45c487d71b260f6c25c8273118d343687689ef0142027c19883450682276c4ef857b1a193d367a689fea22b0214041808121da27bc4ed8d1f1e1627cc6808d8d059e3782889cbaf0f3944461c082cf05e5443e3c489f69f3716d42d987e49ad335a487689ef1f36158c05280a10c1e020404285f8a21b1e840cc854aa2170db41988930a213028404f805f028e051405c80e6a20f0d443bc510586760c7a881c997012a254c7f5c2c11fd5440636182c30e5943fe10690149aff35fc4ff50fd8d121dd287dcd690bf143e619c80c907020b3c59590e69c0f1bfc70350f787061b0c49850f581920be2879c0f30bc6152a76cc4d51db12db618b8b8916d943c64cb8095075e0ec458450ef875e1c0c3cf50ed99ca284c812c083010202142d79024a1d70dd43c850e98f0a27da266c4cd09aa1caa873c3ad165943963b283a71821438e37f8b08a1c31a3457d50df8cde08e433250dd8c3a084a86dc81f0381410605280a10c16179c5b289f29adb41044a04cd9867633641a28d6c87af0f5c65d50d98d06100c59c50a5a14a18027e7c307017236825d2c3431f9e03245d250d784e60f6a86ac32f04720ca259cc761167218ca3eac7d50ec1434e050809f066204f4081833b13c54336624838902ee0be2864c8ed128633027a6c7ab0626284a6afc51d1c62364a6a1c0a1013e020408c4cf9940e10a47504c7d9712303a5b2cb650ce243243b0891d17122edc63e89e2990708843374c7d99f2280c5b286710ec224745c490c918fa1e841d080eb191d2d965b289eb19f2280c63e80eb19061d9448e8b89062e247c5cd8541010a350c4ff90c91abe27bc3ce86f50cca2dce5b984549abf03ac050809f0a2a100c2a385330852030409f89db01ea2bec4f14d4396ca33e45018c7d01d6320c3b2891d17120c5c864879d0dea350c7718541010a11543324d439e9a27ba691c20d0cd5320e050809f1a4504660a381450172046263ed0cd19f2280c8648c7d0a9e10a46418ca71abd320e67c8a030a82028c050809f01021d941988c831a86092c4ed8019044204640a24c7d96ca27ac67c8a031146249c3b086830d0a27fc5058c7d140d43363388083010202143b0891d062e024c812cd6913ed2d9667c8a030d3233e45b290c914061504052809f00c6125424b842907da10946a18765123a2e2418b854f01d61e743d086f5074240944ed8c6b191e278a812c0a1013e04fc0699025075a278a6a1c0a30142027c04083311906276c0a2814701720464466822704952d9667c8a03014a028404f868b16ca125424b89ef08520fd428a90cd116a228c5cd89270a661d9406083311906350a866c515014a02842a385cb0ba6182c4fd4d238662051464189da99f31504052809f219a4324869891d17120c5c67c90d513d6348c4f785150a8e10a424a869d1a32282a86ac0a5014610cc7c286f50dee282c50386cf0d3e1d3a691c6490a82358434e841b1416348c37b8f84a1a715043b090cd8c92029404f80850ce219f486589eaa193174c4fd80a10b9602943054fdd85421e7a67cc9ff219a27ec2e989ff219a27ec65b891d124a23b448f8c491876150404280810cea185432480a1013e025404189530ebe435c4ed90d51fba14e406080df1e1633e407581450662118486c8437086610e44f58d61069a432459a89e299f332dc48e8317123e30ec33a8615014a028c2a78d091a461bd437b83f519f2282a7eec6151fba18cc86989fb0c2a19242a081ed21b210cc4f58d610d561eda86cc3171712265c04a89530a8e153c32b8f850a42147c151870118ba1f040cc87f2a1af27fc4fd90d51fba32dc49388d9123a2e2448f8c3b0cea18544cb8095010602044a980850c5e18cc13b90d713ee1e045098cc1062616fc36282ef18ba1c0c02e87e511422c240cc8de51b6e13ec30050d7996e247418b8b89123e19d430a8997012a254c28e8d93012637244528547054a03cc07781d5202d43560418081010a27bc2dc85a514261e044fb50d393be434606f8538a19f18cc3ac82f4a19b19d43b0891d1712150405280a10102021430585cb0bf21e841d38d76a19712548078496a19319d43b18da3124a10cc47689eb18c21aac50550c786ea292a862c6a921870d3c3ba50c18032039285cc3070606061485c50bf860642f61c6838f00dd42ee18383030c82190c0c284c521730a3403744d38ba61e742a384d308793e9614b8fa4a16f1a5c5cb4f8596960c5c7c250b58c461b22859cb810e5942c62b385369d1f))) (q (q (ReplayFast.packedGroup 6 0x2e2448f8b9b1876265c04a895319c642a429987570f4230645a485d904ee3aea671c02f0142027c060834d027933762c586f5087f1bfc21f4c91941e1f644f98b3113d600bc2c586f515fa1d8449487d7124e23644928893068a31cc21fc43f141513be2eb84ee98ef04844fd90651a0931ce09089fb037e00bc2c586f5132e02544a986fd0dfe13dc11086010cde17643cd842916120f841ee90811ff52cc62c586f51bcd1f66507812113f6174c017858b0dea2bf43b087d912392bf63388c5e8b1700bc59886710b16283c33a867f1406282c6978c5e8b1700bc669802f024227ec5988afd0ce2187c0308a030ce619dc50589eb069e32e46c0872913de162c1054afd8ce2187c0308c7315fa283c1a78cb90e52082a57ec6710cea1a0c5018afd13d531ce33880a3013e31cc507867514060d1c62a4c738ce20d2c3bc857113d619dc6698a029663341c5984bc78c2a1952598c12113f62cc45018bc7141e31cc4f985d30f4a250433088eb1f0e27ac87689ef0afa1ab46b04c73978e283c5988a030c2a00bc18685411a021e7c4a0894711d61f5c32a820d1a0604844fd80830102279c1e28f3b2002277a598c02f19a62f1c507472786da07ac18143cf8d7e3232031c6f714161ea4671402f8c3e04844fd80a50146020c0408061010a018c0178a0b079e1bd43938a0f0d521d4c3a787a90de2284c408c5a921d11ca6051809f049a078c1254727824227ec4f1802f14160f3c37a833b0eca24745c4891f18761d7c1d68997012a254c21f8a030c2a19d43808703140e1b4435589eb0e4e284c65a8df9176e1fbc8238383070a3232393c121198a27ea379c5cf176d1b4609080a501461d4c3a786d10f6510fe09080a501461a4c3a9874f0f261eca1e7c9e3087e283c19d8baf079d10fe4f183ad0f3e00bc50586a913c60eb4051809f0106250442c866118e610fc4ef8355049a092c0fc822b0de627cc394872713dd10fe42c884d0146027c19982cf202a10fc408820d13de27cc1238b311b1931ce42c86a9075a04844fd8083010202142e585d313e631cc7858333059e10fc18d8e9113dd31ce354812113f6365c5cb87a90ace284c481c5b913dd2046051809f06660b3c80a8b2d041a276c1ac824a8e53347c4ed83391bbe2cb2393c6610d52145467c85468de71aa44f1861f024227ec6798cdd13de10fc4ef858b9b2e1ea427ac5b9142510fe42c884d0146027c19982cf202a0834123824b03d60d6467789da805f278c1d6812113f6265c04a895309ea283c19d8af90cfe247c48e8927125230ec5c48b1b11b21f5c639802f037e10fc1ee83e104e20b043f787f31612209441883cf0dee1c844a5831b209a03b410a8ecd03a22ff21e7c3cf13c500be507833b15f224745c48925112619fc1d6802f13de1e7c4ed812113f60eb46398997012a1bfc2c589f30ad21bcc4f58df9176e13dc3f785cb0fb615640228f208b1704845b889fa805f283c57c891d062e2e2409089fb0a5200bc4f985d30a2a2d942a387a50b1610a437a86f71922280a017caf9123a2e242a0802f13d61e7c379c6f50dee379c501443f875a17640dc8810805f04844fd8af9123a2e2463989251126247c61d867f09ee100c2388467008a1f6c3ee8885005e30c421f402f824227ec04a89530c2e00bc64082771d3113d638e81210c3e1bcc48184f513b60d642ba9109062233943da44f59206187c37989ef13c60eb409089fb132e0254041808112a602140df833909ea172c2eb85d90b9e27dc393887107ba0f8413890508e4f278c19c812113f62164448872709ee1a04201846708521584075831b05ae35da393c84d101e04844fd89eb18ee1ab42b88b9713bd13d619c812113f606fc1d6809512a62edc4a08945128e238442c88d90fae16ec30083dd07c213d427882710e4e440c39487e7210620a44a549038c3e1bcc4f789e3024227ec4f985d30a2a240c4ed8cd51a4f198485149038c3e1bcc4f7812113f627cc28a85d313c60eb404a895302360d646a1858913d613dc34084031ad22344481888d1a4e180423883d7008a1afc74c87dc9ad304844fd85d317120c5c3d28c6f0a8e1bd450184290d2e1992693c12113f613dc2e98997012a2344481886d111a417c30085b708e2119c0dc8045085e1f6c88187ef1a1b1bfc39846f38e3a278c09089fb0de627ac27b8cdd13e634344ed858106b2350a686c5d3075a33f60df8c0d11a2180266ec0a3013e020c03080632162159c6c6842100360fb42ae8d171a4e1de410586970456090a379c9e3075a04844fd80a5013e020c04080850afa306c3568f0b0ee612543bc8333059e1ed4214835913b61bcc4f98d8d1a2e2d143c085f48de7174c5968cdd18d5048687689ef0142029409089eb0aee182c6b486f3141e02140408ce5142635344ff87af14160c4c5018cf321f51bce05080a521da27bc09089eb0aee182c0408085208217e467e90ed13de04844f58577014202943058085010241042fc8ee713fe172c37984290aae112c5018d6f1b461d8c106891d17122edc6be87a08de71bcc50590ed13de04844f58577014a027c4d7c6ab09291bce87689ef024227ac2bb80a1014a182c0428081208217e477389ff19ca284c2e5809f01060184031871d06262be43798a03123a112c5c489af0f3a129450386f50d6e) (ReplayFast.packedGroup 6 0xb540674d1f81860bd2686cfa51a19018e031802f13fe18fc394ca07005e27fc35c86d70e51338e1d080eb19bb174c2a78b5b18b9018e01789ff00c61a7c5054c9782160d241954c8b802e038a4cbc02f1afd254e167904c80c700bc4ff80630d46283a031c6711792018a394c09f1425018e031812113f613dc0418081010a339450980958d821b0c503878513ee173c09089fb1282416c46a8997012a254c2df86010f3a1f946f290e280c7018c04fc09f204a27ba22cc37718d90286064833505e5027e09089fb005e27fc0508a0f1a9a27ac66e89db010a020c04081471e161a8c6458a03192e36344f984330a7a10542e98aeb0e52233404f80eb0a9e116445a4c978142283c64b8cdd805e27fc656c6a319f1325e0508a0f028e017c4ed80e30172027c575c085010602040a38f0b005e27fc351834f13c633741c08869875a128e5a18bb6813f005c09089fb010a020c04080a1141e051c785802f13fe1a8c64580a3013e30b41258567045627cc19483a118ba24fc22ccbed1a0a338c4f34147805e27fc35180a3013e325a050c12113f6020c040808509463c2c05089db1a56247c5f685a913ee34146bb413b8bae31e2050c02f13fe116405081fb119a034c869814681430214041808109463c2c22c8c8b140604844fd802f13fe028c04f80a101a6233409d824d048619c434f86a50432282c4f589e309ee0cdc37b900c827700bc4ff833102760d346a489e30ec60e04167891f18922baa050c0a10662051e5d980850106020425188688143322c501812113f600bc4ff80a30142027c0a3824d0ad215fc338869f13e627ac3b08a0b0866249427b8893195a119a68bc0df1a0f0d4c18344a3805e27fc09089fb0946322c5018d490ec2247c5f68083010202142d489f721d635da251c02f13fe081c2518535060e442c18444a3824227ec01789ff040e322c50186430ce21a7c3528761141627ac49284f712123d1a22ccc8b140604844fd802f13fe017c00c841508b235bc29b853d1eda15a44f5876101c6249410389090c861a7c7a48a0a88b300bc4ff84150ebe048429b853d08b2081c06f86430d4a164222cc02f13fe105429e8537024227ec00c8c8b0106020402f808501c615fc22c8a070946340a645c02f13fe1a34051809f19c6279c6458a0f19a6278c66e89bf127e2fb468289df192f081c64b4d0586ee1e42645c02f13fe1a34051809f010602040428d050662093412582070442322c7854d0586ea24c2681c5a913ed34066c680b9168933e62c08cf386b21de2671c12113f6020c04080850b52443a66ec12113f6172c2e989f31b1a159c3bc8d17168933661d6901490d32c44785438b90d20e2a65cc36d1a65326e49a879098ef08641934c7386a615fc06f8e04852f0f741f1829705892dae167831c96cb18640e8863085431c0c3cf82a1178d240e2e7910e8da330ec317458b859e383227ac01901c510fe67387a480c73394509402f824227ec017858b087e13d44f98cd3069e280c37b80631416284c35487790ace240a27ac4f513d610fc2c586f5005e0294051809f19a60d3c50186f70c2a19dc2198a0b0d5232e43a7824b03d61ae41068b6b0c6113d62a0843f0b1600bc27a8cd30da113d6017858b087e27bc09089fb19a6280c03184f4962f16043ecc6a90ef11b465018d811a9510fe09089fb141e10fc50186750ec2249c46c891d062e2e242c586f5140e1bdc50586d10e061c04017830d132e02543ec89f30ba62d9458b8c730c0231dc08d859108ba13ec44e8c9b0fdd31de09089fb0fb227cc2e98a0f087e280c33a8761124e2364017830d0b161c0438186f714161bd450386d1123a0c5c5b28b1718e618045c48c7719370ec462e4c77932e02543f987cd100e228485380b498e704844fd8997012a06fc0dc87f3100e02d421986ab13d52c5e33a8761124e236448e8317024227ec4cb80951e6206fc0dc89db0fe6201c05a843313d615fc2db89ee8fb3283c21f8a030cea1d8448f8c3b0c2a31cc31784b5024227ec507843f140619d43b089290fae1f644ed8345037e247c61d8c73168e326c2c587030e021bdc4cb8095162e17643cd807f07c22cc642382c4962f04844fd8a0f087e280c33a876112521f5c3ec89db068a06fc48f8c3b18e62d1c64d891d1712162c3818701132e02544a98b171662323258bc43f1406185409089fb141e19d43b0891f187631cc31787d913b60d1449388d9186a162c38187010dee265c04a8c77162e06fc300817720e931de507843f140619d43b0891d171231da639c12113f6283c21f8a030cea1d843ec89db037e0d1449487d7123a2e242c586f714161c0c38086f5132e029405180950d7212e43a887b30f1a2bf436588f3166331dc3f74afd84e609e41f147d9805e042c3ec802f021604844fd8a0f087e280c33a8761123e30ec2c587030e02185404a89530ae615a44f589ef21b2320467182771d3243c23ecc0a1013e2c0a21fc58b0dea10fc3ec89f3141e2cc466c812113f600bc2c586f515fa1d8449487d7124e236448e8b89124a224c4cb80951a0e1e8460c85cb0bb201fc4238e870ab2276c22581bf13d60f841ee8c73192309c41624b318fb227cc507802f0b161bd457e8b3113d632444ed810b0ad227bc66e8ce307420d341944ce3880604844fd8761123a)) (q (ReplayFast.packedGroup 6 0x1cd43204d758aca35d28a0c847052d44fe0df838116260a5a89ec21d065904d629e81350a6d44ee3018536a2731a0c3b4513784422d6289ac451008144ce1c083dca2631a34335512f88a219ba896c6130bda143a895c7130e22282a894c70d0e1e282a893c8290fcd44961a38dbaa24711442298011008124b600a8011002624b2265c46d099611c2890c24b04920a0c166511f868e1f4288ec06f083a14da88dc06b0302143c30551198af614e288bc201060d44563858d6f85921d3a14dc1d1053609a46b7510f8cea0cdc3b3510b8a2a336a7cfc4b11f3d41f628a907d0ec1422e1c0829505e241ec6b7c2151ade07ca328c3ad0ca2186c8454f23870221c449a8941211a0f745888273208605cc791510987b6313c17851038d5a15f487dc34f0ef100be1a3802ea1e30d1419d8a16a1db0d1451450038c26400c304508b87020ccc167879f128224fc4a3884d10b22fb43eb831906362c4483d82f312c605dc25c908aa1d308a419350e783f6190a872c1f90605438e3338e6d0cd53eee1ba83a721d60f741ed85b30b6a42e43f290429e0f0ddc1688f069f37247c48e8bed17123e6c7dd86fd0bba1e727ddcf811f753e6e48e8b891f4e247c5f68f810f4230642ef8f9b1611435e3ac835e96f30e8c5bc425b84b6004a869cbd317a11d1e3a3860ca17f0fd429f50bd8bb6359a47fc79f183223fa639ca41152a289c6398a82a17309e486b502184ea4082017c02f217142ee01790bea14f00bc85d400b805e002a7d6c02f1f593afe0178ebe97e300bc5f846d9805e1b62755c02f1d5537ee0178dfa802700bc0094011805e004200ac02f00291b8601786e09b5700bc6d546d5805e1b5261cc02f18712d060178b40809700bc0254b3b805e2cea037c02f00dd428e28a90690ec94206348870d089219a283ccd93157541d630a86750c5d33861a68ce0a0a30d0457f5041869a39ea812c33f1fe13bf601780151df9405e017820721752de619d8b790ec53fee5d78d929fb700bc85e48458e6a21124f5c02f065619ac4f586669ec7156c7a6c0b902293d263d28f4799ce2f1a21fc6f7087e3182790c3ad0f49332e33f8cca9d8f00bc0098011002a23d23fec7fd10093ad647689431bc53a4626f83f109493a2e34b866696b31a645ac4e6f82220cba4ebc1fb13ad3836046809108aa372600c811696af069c5ab47438c1a1d0c3054da9830207226c0c5d9161135fe34386669afb1a0c20184669aef19d45204d75888e156208cc049023135ce19e8a309adf20b441244f387060b0c1ed440189e610042334b7992521f5c48e8b1b123e218c5f6837505ae43ac7c08e1f06c20d7c25c816d191a0a540ec8b789ad3043c0434d618d7213b43a54d4d914a3b0a190c3b305ae0c82080c101010d352e1898a4496c334f45b090ea9a93086c1244d458ada1562667c403199d350e11486669a7f229449f87a699ff43ac5b089ce99a710cc667c67716ed331651982d7146132be1998cae98a729cc35d8a6c96af02f40b04b2b946228545198aeb86720e8c7874a138d02100c6a24a0f8cee19cc5434a0b805e004475f4a07952a280e2dc8abe93ff37bc54885af155d27ee15f82448fa30874193406781920cfc03341cd839607340c087d093e72cac59649ef805e004c00a8011123527ae0d58b3a93cf012412549e3857202924efc1130ab5029601780a493b70b5c5ab490b8672439a38bc2cf12151c5638a80910e2d239e01288e6933700e480b4997868a3ad24a6c3331ae9242e19a8cce9207260474548cd8dbe3f6a408c70f20f11ca61368f6284bf0ac476341e583ca097a1cfc49309b2125a17dc02f0026004400a890a83c700bc00880150026266a0a3c22115ad04860178c52814b004c6d440a3953a3b2c556409f902a22c204ac3511ebd021620d853c80bf3844193402f93de00bc4ff805f13d6106c39486a50c7d02064a6854c80c70e04041405f80be265c01789ff012a283c34d864103d6018c509809f03c62504426878f0102278c0a38083866633fa040c02f13fe018c509812113f6020404180850b5227dc04a8a0f00be265c05180a50d361d3c3c28cd30e35078e04a8a0f00be265c05180a5005e27fc34d874f0dea04844fd80830102021469e879d1206279a0a3c14713bd0256031805f132e048405280a30ebe025433887b30ea9025609089fb00c6284c3af809f00be265c05280a30106020404287b30ea235cc37a871b1b9243a2031c12113f600bc4ff805f1a7e283c4cb8083010202143c0878313ee279c2e789cf1282213461187610ce219040f5900b19263c2a02fc06308ba04844fd80830102021450589ef012a283c02f8a03190e19ec37b81e314261e0466289f70bea25042e7866111d63e1c7fe89f283c704844fd8083010202144088a06812b04844fd8095141501866118fca80bf00bc4ff806313de1054394845d0242020c04080850d12190402f87b50efe1e0438c85f51cce199c22a81e31a02233202fc05f0e5200bc4ff89ef0d121e643b987751426160457589da80bf1ca401789ff13de1a243208063082a1174090808300c2017c0428d491a861dd438c82fb0efe0e7a6a4c7950f69350e01789ff010a1a247338bdd08a927be87689ee99cb16944fb40958106020404284f71f96308c6728a13012a027a697c2f105f2) (ReplayFast.packedGroup 6 0x182c0cf85a0a3f31aac8f751f7874e29b28fad17d0c5e296c3c78db914e147ce1d38a76a3e30e9c53851ef884201ac7bb85a316ae43528f6ca77158e292479c8a2ea3d72cac51e51e994ae0cdc51f51e78ba62b028f2caad149229842c58a2ea3c706ac50551e19982299a8efca9d0a2a2ab28eeca6701ea28628edc349060d47660d581a9017e021a8e3c0150026471a8ebc66f22f902f63c280bca3ab3f6c18451cf86761d8a8e2cacf15ca471456b508b92c6422a05ec0bd0d4602f48e783a10ce21a3456e8761171a474e56991d18dee2b6a8e7c69f017947365608adf239716e454b514785a2451a0f1c71903c5472653786f714e5470e5ab85a2a3533f3c195517b9dde25628b8c2d106de0d827f2c36f20c502f63c48781017905862b1816096ef470c56e45a1a352168a226c43316ed0e6e00a801113a505862ad8559141604442268040817b0e6c2d0816107420fd433883c50782024415d82b7017a172c7f2917b0bce46fc8b885790cde45f48c9853916aa434406c8116a2e302448df83f50ce22b7c337917d0d5e45c4242840f0a72036404451bf88ee46428bdc0910f6a17dc8bd91bf0d5e159c60451bf88ee103c59b8111011145ee34b867122f546a68c78538a2f7172c337855706560cc42444fe58d5216841e291a9017916860478fe4817b0e6c0b08091011a0aec15b8c9f0b46463c29c85a1090a463c1d083c1017a1abc8bd866f0ac646461f68454817b36342c08771065602f408b517b82920fd433886af0cde0fb402080bd065631641988adf135629c4244917b165e46443178759228e290a8c8cacf157a28fc1c090468b430e6c046918f0a72121415682b7057602440b083a107ea19c41e085a10af2158c2bd91bf239200641f6811723214726048808908aa02f48c8c66f06562b7419891910ec146fe046918f0a7215ec2b191bf0032045c5d551bf8112056c8df45a18b421d443b587b2a32f367c8d7499f9486363c5388adf1356451a38ac3530609168624084c10a190e6e3c4839a89d70d041998a5e89131e844a08c230ec62b721cdc781091247048d3839b232e06a42d08427133e13ac35586990e29267e00a8011133e10928cbc39b07420fd433885a32352465c244839b0b4606bc8d485cb07420fd43388423002a17a435486972329471e0088914a353172c1d0867122d9463e05d91a8a2f724dc87544898912463c8bd5195a2fa1e844a088e115be26ac8ca517b8d5a45ea8d7c9ab0f2145ee33883f50f02469c15b82bb0cde45f4046839b0742109c8bd85a2a31f1aa4244d1a7056e0aec33791c107ea46bc35784850912463a8e2c31315c1463e15b82bb0cde45f43c082ad074219c41e0918f238a172c8c951c595ba1ec42ac860923872f4c8d9518f868e463c12151af811a0e843388add07361aac21391af0b45109e21184270032267a8e0c4810982109a8dfcb57175546be2e5916ea35b01ac036839ca34f11dc1f6842282c31e240b0519395be45c64d587a1128224fc4708bed0c5e1e44159c381147d05868d38fe500260acc09081610c7607a27f2c1af03523f920b0c78502c108963da877682c345c404682b70566058424281e9002e469c64f91ad044a0fd48c951ada35a168a0b0c225234e327c046801b002e0fd4210806b02c2168c8c991ae844b0aec8df8477044946fe8d38c9f011a006c00b83f5084201ac8d781610b46172c3c081eb074219c434981f90f42250449f88e117da2b7c8dec9ab0c6e1e445368377147d45c63c49170a37709640f451b993562b7a8dbd0f10ec546d61898adaa2e3469c8b8863b235e1e1464f51b38f421e7c8c186f7230946c653a8a6520c628628b8d1a7236611dc00d83f5084a0e6c8d8806b235e005c0b085a30f0a172c00982bb03d619c4112917d236a1a9c56d8acb0c6645c446e51b5802608948c7d17d03d619c48c7519383d60e8433885cb232546ce00d8423083e18ec25e91afa35e46c60d781a90b4546be0098121056607a28d6d1a90a7146ae5368a6f062629ca8d4c17d02c13cfe79f8ffc97cf0b445f351a78f124696048808f0789468e014876081cf050c0a2818101cd468655f8a6f14823ce4513519f94e629145618ec11455467654c85151551466e28a8aa6a333299c28a8a64a32f1a9c34a87850f02168c8be917b8b962b7c4d5917aa32b18bc8b3d1671525464e8ca917d11c2464a8cac9410f4146466118adf2322009450289c91e46290a8c9c633159546468be918f95962ce456e518d8ec22b3a872c35521c945e68be89ab1f5f2b6c8bc8faea3170d541815189955a174c5635187a30a0c4c8b4d1691545461655f85d31549460e55485d3158546062198a84a2ff2b542198a86a2fb3624565517b8f4245e64a0917791c245928bacaab0ba62b128b9c761123a45c65c48faea2df2f4c3d0516d8f4245ae4a08c230ec22b728b4c5d31579459e2dc8abca2cb18bc56551638e5612c44634137826e23f28b0cad90b5e2aca8afc4330a2a119c44a887a96df19d45b78bc6988b0d0c622515d83f235226a9c3411aa62c4a8adc69f202d456616f883ea2af086c89851558d1a19928a9c68d22a307ec59f509f837a06fc84f514f8ad24342850c0df2141453634686669c93052c724514b80ba23e43665149864a19ba8a3c3771a0a45164338360a287))))) (q (q (q (ReplayFast.packedGroup 6 0x78c05e9207090a1e043c287890ad219c493a45698ad21e043c28415239915a600c83ef0b3e486c1f785a302921e043c2878900320fb42b48747011e02340d3871921aa1abc33782330ce2437c8dc8add0ec248c448f89cb0f362fb456f879106da0c0c4cf47478ce21e043578149231e109c36d85390af6439486a8add0ec248c44e586f50f3619bc86f8233060e267a2b4c7850f1248ea242c1e3240e02f424286ab07de1e143c4801907da1a7c349867107ea1e042d181490ad2069c8fa45699306463c21385390e8e15842b4811524f22b748b58760a4f30d1c182516b92521f5c56f8ac11452290c6cf91f11c2d1d1e56e916b0ec112160f1801907de481c2cf8747090a481c0f1801907de1a7c3c28789017a49e434981a70b4605243c083f523e91d1e3a3860aa4f3168c0a487810f120fd48c784270db64464872869323eb19c456e8adf21aa1d8448f8c3b10c647d4565527595be46e493a52078f121e143389206a4ef12e43c8527595ba1d8448f927397da49c66cf8790a40f172c903526f875a297a936cbb714ad49ae28a8c6ea4d3136c27487509a8f351c3ce526794b62a9c38b8a28a4c30c5c9305263a3a61e72930cc6f0eae195a12bc25703d149761d68a5ca46f0eb452c51bba4aa2a620f1c78903c5464e1d68a5aa30f2edc52d4423a376004a0f1c78103c61a5c21150e5834e045a211c1e30d5243940f1842324ba0fd49308f7724c6464a8bccadf15b6461c8bc51938ce21ed491b85670f0a464c932cadf230a460c9328313154548de33885390eee0d6479592372325498e210835524c549968c285d306262af2931d1ad0f6a0c1429a8776826f02240458087026d47ee1898a6ca1cb078c34b81e30d52078c21185790a7249741fa867124c23ddc21084c123f6172c2f485eb026e43948c9c78522fa47c48c950e581b202248d690e4a4c31ab40f1525f9282271a211c1e324ba1ab4211525d8d46078a92dc6f70cb11686287808f09b616828e1d1c30ab549661d18a58a4af494c54a525595c616e4561525394062b62928c78514e1493e53b8ad915c6493637b8d3ca4970dd41c08a32a47b041c50541e383c61a7c91e5249864e04cc1975247874e298a922c57b21a1490e2728456a48336a4306523fa3a639f291ec78503c648ee3468add23a619c43b09239923a2e248f8879ea46f172c2d1490d912a243291aca7714d616e45325233874e29ba918ca5b0ec224745c48b1514e1069e0d681a6a45f29542e98a50834f069c2d14b7796ee1e728f0cd3d23c229aa916c06f2457037488c5229874e489e53585d314cd48961a38302a4470d7c0ca8152a4432a9466a8a269dff0d9477f8360a43f2da44ae521d949a31bc52c521b890a120430551cba3962b0290cc0f51445485e54a8a8d18de29e290ac0c92345078e3c081e2a36346c45195213a24e07c2907c3a314b947be0bb91a2a0d341a43b051bf85ae297a8dec21101ee266a41dc83b0ec5463616b8d36a2e702e401e50a5837e42920f1c78503c5458e19b8343142d3afe5368b1514ad2dde5bb86f714ba26fc5394b7794de26fc52c4137802227bc17d8013026d17ce10b81e889132ab454e8a4917f228ba1bcc1f703d1098e69e8a7683c7098c05e91730a5246e41fa86710b2a12242fd81e30d3245f490785cb15be474c3ce8941127e250c4708bed121218bc3c8897d13fa29b4566817906f2458a2f8c203060508fe2f3855883c717ec29483f50b2a108426081e30a6a2b7425691b90ce21d8448f892518762fb44498fd915be08fc3c891bd02f2009413a88c6857b1ec4307819f0391078e3578f770ce247ec2e585eb0bd2179c0f191bf043e0af43374489a2e619c48c6848508ee1a6420b853916ee156459b85f30be247e405c8ebf042e12247a680dd00de07dc796c25503d112262e58f2d066212225bbc67116ed469e52b831314b946368c685cb15be46e467f8a70a31b108403586af1eee45cc8f785a316ae463429a91a6a423341451e51a7829208fc8ff899e847f46b4182823f061146362d185390b42156c05d808f011a46fc0438719043619ba8b9c4230d3245f424291a723720fd43389173241e172c8e9879d12822384611862f2319483e3d891fca2e719c490785cb15ba45cc56d520f8ce215645bbd1f116ed48362718c9e84c71e14131520b875a292a904c37706c947e62ae80b913a545b66738d3c998b363c662516b923a2e244d9caa7158247c462e42638f02098a2a9c3b3149d098e3558262891347c42444263a3f2154c2e580bd0ce21084036916d0bce17a42f58262857b1bd48b5879c84c7172c33890d514160b2410e832706620d344d98add002e1d8c131891d057a2e2467b4f2d8be217cc2ae89a314163cb44e94553a3f202f43558552a40f2b74902c761123a2e24901d1f10f41154e2e583f50ce21084211806b095a1a4c2a9916c939724745c489ca8aa719c42e5920521aa41042e592050aa6480c29c520595ba45f43b0891f124a247461d889317123f643d08acb167218bc012827715be27245388aa715a62b0417785bf1cbd480e2f885f308ae15740888ebf223e038a8b6d1ff22d9480653b83b314c147fe52d83b314e147f624284810c1147e605e91f90d560fd43388f770b4605243498add0ec2247c61d8863159647d456f51fb8b46) (q (ReplayFast.packedGroup 6 0xaf423d848b95aa2b2456c8d53148111ee0f887b124724714357867108f64af43c4848b0ec111ee33884a0857b17ec0f887b124724714357845d0ce20af456a8ac915b22a542e0847b1b431aec54a8981138a28043b08aa5123e249448e851517da24245c48b6d001a1e447c9872b0e661bfc1e4927f0f410af60f887b1247247143578671057a12865668ad10dee4a1c23d8aa289171854338891f124a247461d8bed11da2e245be928904c60c4c94582a1141229cc4e789171a7a1c0493f847b25750af60f892bd0c2a1e242fd87b12472471435786710b2a4afc95d85150ec2247c492891d251e30ec5cd88ed17122db45be928909164b0c6d091ad0a0e0c0c15e81eb094246e45fe4da1a5864af49608da100dd4b0e0c0818306093686034820303923684047819f0032168c3c284a6a58314542c28049038e0714304806f0a0209941018303060e0a1406082430a66083405284b518c20a4410e8a0915c649fc4e352bf83e21ec491c86af08f715ac304847b0ab14a3e48e8b8906620d1c4e3928f04c72b8c37b8262a51f185449288ed2512247c61d8b7d062628249475287952614543b08925123a24245c48b6d22021e743cf83af250d4af654c831315394aee554831315594ae648f8c3b19ea4a0a95bc57f21a1456674b91590f754ad62148c64a56714545274e13802a384a297cc3b189214bc45252b1802e0392957c9ed08063f62950c7dd254107c63c081f0a55b2f4c4e752ab85d6468a954c36f06820f6a953ca6705a228e2902ca6b05a228f20f8c78515ba19c40f887850f12481294fc6c717fa09d43c8527587420cb28e0c9cf1465450604e809713e210cc237506187020ec44638f7b80fe2f1e0b99140922b0bac29941f19dc248e43c28acb0f0a2b7c0f887852472245468d438d871a17c248ad17d123e30ec67a85950f12418448a891f17da1aac5388917178d24568e0806f0a7a037c49487d7123e2fb45388917122a0afc8f890ed1b3e0f6a48bc6c71ef5245629e80df018249d42e586ab0e3a19c494f81f90466245424f85a316ae2eac8768916a0c319c4355891f187633d438e859504ca0b2c9538bc7923a2e2449288ed123e19c450289c9130a2b4c5428a4325160a845e3867120c14a9e1328203253f24745c4892511da247c50289c9130a2b4c94582a1178e2a14569892511da4914025853d0a6e03042b18aa708663194106824306620d1c48b5061930a2724502891f17da14a42fd929e978f175c560491792521f5c4938c35123a2e2448f8a0513922614569919314524a2c60c90610336245a0f8c78524722b2c91c87850d5619c42ca87890ec22b7c8be871d123e249454b8c3b17362fb44498bc7152e07c4952c5b9158107c62fd891f18762a5c8be8a8521b2320413b81f0978f16e45428a431902150c95241f185c245f454b891f187607c46408a8483e3170c48f8c3b080a24745c4892511da218c3c78a05130a2b4c5428a71191a1f9c5e382a1169220d44148ef903e20b741af52a58d8a1e3c5028985150a2a5c20185c3174a1f9444fc7dd113e011426552a38a863232950c04508e14a7e30a8b1106821b143b188c7124a4174476879b033a0ebc329881309a21fe248cc92b0b72246294ecf2325370ebc94052998e0210e43295285996e0d1448f891d124e39f42df85bd17da2e2446c87010e0600349425297923e249448e8bed251623b45c4800d0542175a94ac09901360f8227dc89d09f54a4e9459280a0c31e7c3818b090fde1f9442082c520c14a462e08a94a51f1d8c48e8b89124a23b415089290fae247c9458bed0b8600345e387eb0fca30644238b09058a06441f045d78bae176458485bf0fc94a3625c862ea0bb24a43eb838520b94a2e61d86c5096a41d2944c039006e195a5e3c615123e30ec202891d1712249447682a116fa1e6c0ce8bc70ca600dc268927f0ff14a1e54989c113fa25f42e0927ea50b01743f288a1161213ec6f28600a50715dc29b4cf58ce20fd467a80bca503170c75b527f8bc62c242e187e4880b1014362862ea4fb1eb43cc417b833e05ec0e452398f0a2b7434f9238a4f700bc8d69224a47319c43c487850ec2474c91c527581b214f2932cd3d14c948ee69e8a32a4630b5c8b88caf032602c4586521b8b8617046465207840e3aac3224103820600f28fac61b0ca52cce6248bed1a0a2ccc5a651c181c214f2257c7cd114212ba8c7c19b231d46561bb82d106bd463e0c8812c895f11b423784af09f918e631c80bca30329c41bb8a42a2f31e843ce925d0dee48da15ec2bd0b4545de8e9879e857b1ec43048585057945ae53c85b914fd3bf654584331559122e307848b0c19260e0088efc8b4314dc29e80df0b21167e5218569940a27244c28f2315bd12167f28a1e884f0e0452341e3952213dc53c41a78c2a204a05ec0bd03c600641f783ed090a1e143c085690b461e2435485a10b3e1a8c35683f50ce2109c0d38bcb0d2e4354932916a8b3f167c81786a32381168635483ef0f1200642cf83ed07ea19c420a840f1ffa104c4c185790b42182a3a3c58121a115a62b487850e8e12128b5d1ff23291d1e2e586a323720fd43388746a1cb45f48bb50df89d21c627d7c5e90bd600526b2d1811ac91d1e34b8746933f29542dc8a4e93071a5c8bc4747a2fa3eba2b4c6a9090b) (ReplayFast.packedGroup 6 0x9a6072817d25e209a45648acd1546145496f8583150219ec83552df8a2a2b24536837501ca2b344fe897d236a165496c91f70f3e2d844a0893f0d821b0c2e188630f961fac40e883d25be43ec52b52df90b20b5c6dc887906be3c043948211064109a607291ab25e2039497e92df15aa2a9454186bb06ea1454340840321d6170c2e08935125e23845c488611d7218bc3ac8d3924663e9c67f835f0bc609a448152dfa5fa03943c292dea60b0d2c3ba53038b0e33ca97ed2fd02fa160c8da8cf2a5fb039497e848195aa1aec1ba8791125e2e242408d3ca6030dd4168915ea5ff0b5c19c8cb0a5fb05f42c191b521f6039495d861502fa160c97880e5236a2e5c28a8cc510f224d487586bb1456297487c8a44a5e30394977d2ef152903960be87af236a03942b68772a05b06840e440e5a5e20d3c0be92f11dd60394536919914960d645338a6f143240b453192fb8b064bfa816c4030866327445a835517362fe451940e5a5e23bac19880e51592296455283a305ae14548168b2d06b2289a816c857114a1e146c440e582fa4bc477580e514ae0e8c16b835920594bce42c8f22a05b0cc45518515205a289407a8b2d10ba228c2a6843325fe2a02816c5830b0e2a045128433205a2cb2072c17d25e23bac97d80e506b2294416b83a306ea26d44f8897125fa287a072ceeb06b20cc43d791b525fe039497952ff8f5e142c30452fb82fa4bc477587af236a160c2c392f325f625c44f889b514a20dd416b83a325fb457c1aa8a38a5f71ebc2c1858725e60cc4072c3a701ca0d5466240e58a2a1854452885711d22cb40728a4ca5f318b417b52f3942e0b5c97952f78c2a215c42d8859114a23b44a0851f0a424a646328db516194bd61d3915ea5e7185450d8a1f0a2a3b6e76d80e4a0cf23ac7f78c6503d6419a978c17d236a1ebc3ba4fc79e323f1c1b044a1958e2af42508abea5df4af454952ed90f23c8a975cf2325d32164657515f867e03247b0cf611e45358616b88a510ae242a3fbc3331d8505fe28a89cf1c4a24fa0bec785239902ee05d8305060e46b40bf40e58a2a18543fb8b2f080619dc0d3915f0c5e1bd46b040bb817605f407252e78aea33ca972c0c91451467e8cf8a98a36b1e048da52e386de2d0a760ca6d147e2a4c55e8a25074e3b02970ce731e7546d68da8f4ea4631e143754daf874648c2667d17d23f6333c52b92d9076636ba667c31315322a1c8e98ccea5bf46e48e98acb25760c4c95e8a8722fe333a835c4331a7634e42f1906aa5bb26445088ae315a22a2c556844d25b71bdc57152d98dee2b3296bca77153a2b1c5178a4925ab47cc76052cd8af214da8dac1f10d4646d4753444d8a2a100c0d3844d11d21afc35e92cca36b1e14565878525a246d2835c6f714da27f44e0897d23ee0dd45b08d3d1b621b0c3608941127e170c4758863191a1964835835ea4ff004493f4ca983d632a28fdd1fb14e539462c38e50a5a7228c43d4c7588060c1418180c103d631d25ccc43317314b4635481f0a59b2e6c96652cf80320452966c53302ee11ea965cb3518c94b261d18ec0a28b0b5c1ba90eb07464512963c4e3094d4b165538b2d14514b06103884aa57f0cec52d52b9868a28520bfc28902fe01ba3e3c3db07ba0a4c0c587c6a51b12d4946529f8406489294bc36f14894a4e0e3860aa5230dbc41d528f92fa27f45668a6d16f2295a943c2f514854a16500914113d149fe009801511f948e691c8a80805b00b4553523995922a4c9358aa2a3fb0afc9545101952a2a340d38a78805b2b045148a5b037e00b260fc153183e0b12830c10500793e4e35e8c8d08c20bd474b862d0a653ade4a0888390b2242a3f0c7e111053816673893c9b430a2414282429aa7174c7904d098c2a2ff257bc341148107c63c081f0919316141a980db038e3812357c785135517c617586328b9317c403744a186262b0a240c78523a511ee02e88c90b910af619b8c9884bb09740f441f183e248e48e286af0ce20af423d8481159a2b2437b8d090dee2af456889c113fa25f43b08925123a24245c491010f3e0ebc2de85d6890319c42408ad515b22afc2508761123e24745f68b89001a1e7482d87a10b7a16fc37f83b11205128655f8ad91302271450087610d76247c4928bed121200342fe85bd0e561bfc2eb44818ce21d842408671062628244c489cd1586128452283410ec6247c492891d18464a5c5f6928b11da2e247918c79001a16fc1508eb6894319c43b08313139a2624504861508ba19c448f929718764a1467a8af7145511ee15e81f12472471492b847b0917459c568447b8ce24af423d8761090324745c4878904c511ee1898a09131227345618761123e247494b8b8918f211ea15ec1f10f6248e48e286af0ce20af425085cb0902122c3388d53159a28fc37b83411cf9354e29485fb0ce2165430a8d5315c6292495c90509aa70c4c5048989139a29141a087631cfa247c4948c230e021c0c5f6928b0fae3c8c0069060890315dc92285390a6e03842409002894347f494142bd8bf607c491c91c50d5e117433882bd0b96179c2508ad515922b649488da0894312845668ad115461bdc94344a18c2a4af495d8761123e249448e88ed17124a2494c847b98762df45f686150f3a1e8437b870314122b8c94f9292857b07c491c91c50ce2))) (q (q (ReplayFast.packedGroup 6 0x33521ccca3d0b7229220bfc34d2279046677085f702fe49443c087590bd217ac2fd85cb0b2a3c6c08c898114020bec56c8291246633fc3d085c10b8624fc5f688631e3246540c3c7eb107a1ca208cc5950b9617ec78d81190f0a47c45538a850f42056e5ad926a823318542ca85cb0bf63c6c17083990eb21d5c2f485eb0b06273c4a0893f0d5a21345f688630e2e181c302895902b60dbc6318a2f012a0d6408c415b86ee43ac35c863f0c821064807841103d608140fd849505ee01bc01d80c102b6061a4acc61d0c3618543ac8ad123ee27f44e0897d06ee170c78c85c126291c5e42686ad0b060b843be877b06620d3c1d3906b0e2e4bec55647178e2e0ddc73c8958a0d72b441bb8fc68fdb1944826417f9dc2172c3f68a95154a05fc5374ec78d524bc23f6cee10bee17a42f585cb20d6299c8cc8ec714ca16543c087eca2171bdc99147ed852227944b289a914ee4c94531843324d6442c76b88b50cc20b4c16a89410b821e841d887cd1612226c3de849b07ee1fb2992ca7707020b842c1932514e647ec37b86a10f3a250443c8cc5220e253c50c83311cf14c962c18a7705c21ebc5f586a70d721df4588893510f20d3c662506b8f0241aa991c67b102541ae77085f70b9641aa952c785150941ae16885fb0b2a3c6c0bf89f112e226d455683a706de17042e189cf128224fc426887917da218c28d85190a5a3c641af82f70fce074c3e04beb8f5e1a9c2858bea9f8f318c5124f1b85a227b44b68a9d06de0e9c67f89cf097224fc5f688631f8d17de7708f1b0f0217dc92b4e718eae39c457145f78eae1e0417085f70f0a4a9456f45f794ca2a34548906b074e17dc5cc8a78a6431d4c6cdcd9b0e991c5e5178a6106de1c5a98fc93f139d17de2c480490d5a38642fb81ad034a3752489c011002a004c489531d86664c6e19f8a16a6330d646e34e578666020c17981ed1cad4af635690c29e374af478d878114ed3c6e7708f1b257a172c3c0817f15593c6e95e8f1aa41f1ea4354920e8987130c2885317927e34f2707c5850a16383a98acc8d0fce1eec41480c503e60bda1d2c3a522e13b860728ee0a6271afc0f78b46a2bf0e048af49f3859e27ca84fc099213d069e33b81a6a3a31c748e84f938d7e3e4a58fc33f163d1136340844ca27f0cfc89f52df875a4b7a328c0370ca1410e04d904298fb178463e4ed788723b5a4a5d03b1295427e010909ea41319d415051538036454a200c681080111661688458995f0b3c657501f86ba407a6fdc2d124111d9e33a8766931f08a46fd43ef87de263a988c09901360f8a987c6d70c814c3637d82950ca94c2e37c8b089d3302ac77f40e58f0203926c0ce991b01467e53f8a351e76286a74fc36f010537fe8cf8a7293770e9c69e8e9f22e10a6e14d89ba8f2f1e5c6ff800aa60f162c52d5221a4422962974ca8d143a4bfc527519f874e467a8d5c81702a5374e6e98a8c81cb46d4072817d0ada1de41aa80e5236a05f42b68779069e03940be856d0ab603ac8da87730f5e1e146628a7123a634f4521894125d2296a8b6d2d7152e16e4535916d1445429e1039224996714846594d358402429a4f9c0c9066a27ca072cea701ca46ac69a52fda3a62d84940c6b9201546ae8da8ec5840e0d548534d359a6a03948da91ab1d8a441c97e9307143225944f28a6f14ca26a45198a73067e0e0473c893512823c8c7bf82ef075e17049404e79819222ac4268bf91cf20be2984c38105e631b4424884d0d821b0c5b6929ca60f46d469a8ec523561e1498351078b0e441a983c375152e290c16891d3069e34f43bc89410b0e2134980cc6314513b163c28ec492b3285c4ac899d13b20ccc791885910f2194480a4ec59a6a2a9c8da93031d8946ae69a87af218a46aa97eca8d14ce25c44f889b514724bac50f51aba36a1ebc8d592fb998a2a34533897113e226d45288a3906ea0e8c8af8a1f25eb161c978c3590ef94bae1d39300a5bb0ccc19c8a14a3571ebc3b985870f0a3b166628ec51ebf29945198a4b21f22862762c3751d8a3d7c4b089e1134a28c497a8a169ebf28a497f88571892318c5214ec592da27b44d88a37149e154c50e80f525bd34d607292bd14ee2b6454e8ac7155a14548c491f3139e2e644a08a8b10b219842a3843708723b1469a8a609d8b3b1407291b5235534d628a8a1113aa264416b8d371a6a28bc1988f5e9d8b4af454e8aad0a2a2b6456389d5132229dc2ca8a4905a246248f989cf128224fc330887910c616ec051861b0c3a45c40588ec490131ed466640fb901203ea95ec7852395483e1ac8774a3570d2c80b516da40a0dd44bc89bd13f24bd451e506b95222a3451b8edb943a0e9c667cf3b1ce63172131c3591ebd03960be80e504c63514214856d15a22b6453b91b516a2120657192db22da24f2131c0e5153a2ab428a8ad915a2185453b817d0bf646d42ca848115c6098c339893f25ba38942c18b97149112065568ad115b21ebc97d8a8b04d20b5c1688a61260a2922134c5150c2a3b6a072c0e5235609a456492d90d5e2d82134c26902fa3514214856d01ca46d424087850ef22b4c8dc8a0f069e333a240c0e5090209a40be856d0ab603ac07291b5257a43ec1898989139a282452e920f20d628ac96f8a4506ae1de296fc2d706664baa835ca09139a26249808c1b1489) (ReplayFast.packedGroup 6 0x1cb439584b11fd5508616790a2a83f08848a65045807200d482289b4a83b00e401a907d1369427e84f8470a837086c9bf54198806468aa0bd3c915c24f2e5668683150d4f269e593c9151150565448403159d504e53583a314a94f2e33f93caa8232b4ca07c6751595503655f86791585502e5a0820500dd0dc694a8feb0fca0dc41ed540986e21f92a03c68926f92eae5d58f0aa80b00d467d54038d2e41da89ec331227950069ed8a8327ff1a0c56453d989ee10bc65d93d90c0115260758548a77f1a649df4dc19b822a0c3428ad4a7fb2afc5488a7f24d62a829fdc2bf07c50b1e10f8049048d085e16386ab042e07dc12253f9869a01249ac53f7867e11629fac049219532863908a6b194228629f9cad118d22b628b1c4eb15d2291a873c6a521cd35ce8b18d7314294d9e3459366a7e32b6c9f7c67f15954fb622283f2a7d7291433f8a3e85530aa40f253e994c629b40d38a66a7cf321c31f53e59542069c55e53e3996622927fac75b06c1370633c867d150d1be621980f5193a3fd46e087570eb6148437c8657165a0eac58653e18596080c12653df834e2b2a9eed3c5149107fe0ff8640a7b719d433e8a80a7b306e47f553d785960934145874ea7ab0d4c80b53d3958e29dc79c8a48a7a3448c33253cf8d062b2a9e6d0f10ec94f2e3428a80a7931a0456753c795c619fc5685211a42229aa9e2d17114ed4f0e1c0883aa783087c8a653bf843e19a29dec1bd07b94bb61f8866491a70884890480d85a229c22eac4f711a6241440686011976175497653bb83a602ac3e35331a67e278c99853b98afa306a9dbc5812069309e18d8c27226530962be8c24a0ef1c4c83b53b588aa4df29d9c221069e4ec64f58dbaa75f1eac3b95397a6fe11242809396a75b137c1f8937ca7571a5c110834f1d1619ac59d8dbaa75329cc70f8a5ca74f0d5c4bb447f86aa11fa9d2c85919314e8e6218012a7430eb4530539f89ca13a4332539d8b0e4d8a9cdc2af0556199a15ac2b1056a199a9ccc4531a894e5e2c18495046e1de29cac8e10c6a0bac43c539388e6182a70ac06b1c294e4652a901514794b969728a42a71f4df40908b3b0ccd4e3615d8718a71746245638aad14c2349c2a3403f807e0104335403d802a004c01e53899d722a129c3ca3f059e295a15cc66b0cca0ae438c53858d2e087c3355383875a33aa6a9c5d31aa511fe3bc847f04954e061a78dba9aa722dc6a9537d8cd6278c3324b3d8d2e115459e937c89bf138c26f8664a6ff199c273866aa6fb115401f866aa6374b7498d49e78d5a0d644f3537ba6ee4db6505936ca6f31ebc35492f4a6ef0d3c3e840e5a6ae04642f3878901c94dd69b58a2ea6e704c43054187859e38c208cd3570ebe1e2408c81869b9f373c3d04285850a1d529b8ca6d14de29cc1898a76a6df161c81a536d869e2ef40908328897f4d9c31f84bf00dd4ace9598a509ea73d4c55240a1859e02829b5ca2714560c4c51253699bca0f729b3c643051618fa9b2cbeb14b14d8e1ac8c2c9a9729045248d4b147d4d864c289c9140a1fc29afc97d138227f43f8403d808200f42b0535d949229841678a4914c228bc9adc33519dd4cbe0858351265e39ea9acc2c9043a092a9abc78102f94d4656c8ad10c2a4d429aac6a925cd4d4e0898a0aa6a319dc5a4534f819204ba9a6ca1d153a28dc9a5c38116851446167915e8927125424984c10a214d261ab83caa68f29ac5488a23147a0dbc63153458d5a4b9a9a1ca1d0672293a78dc6a306aa3c6a9a0cc99146d4cfe0529120a67b0d3c63d533b869e371a99cc65315a51f461de87d099330ccc64c53378192215299ac2cf14294cce1678a42a653464c9945331855e092a5eac10b17a94cbe090832aa65b00f401f832a99d733ac3cf4c758c2a19dc63a532b85b61f02994d1d30f494c9e03580690ddd0ea6034820916810b061d482c107c14c963c38adaa3eb13dc7f5873080132fe407780088fc310dc8fa4409808e1f84204531587ea11b297ec69b1e7900262db80088fdb0b3c19987ed22154bb62df85bd1fd50f464a0890711aa0f4430052bb837218021e8c7a507a21cc2952c589237b1ab467951a7866621643309089202a0c6c8de8546a2170b3c1d6833325d93d4e95d8aa297d7469c5304187a4a23c245f587811e9e03942e5910b20d6273c4a08661030e0d2c4a78f530696253c3ab8a8d153234ec53c4187a21641ac07285cb139e24fc4318bed128221643ac85e90bd60e9c98a92a513e225c4556892d21d60dd42e18f19052217040c3835ea54b172c4e789410cc249ac3c28a8515be1a8497e510b81ca172c83589cf1282198447593250696253c8858f53a54a49ac7a9510b951a2a648858a78a64b03942e589cf1282216498a9325155a33fc35c86a320154c963c285151c66296a98ad2e90b0e4bee3518b96a0d71a6c762494f8b06253a775c3551dc31a8c80b4beb9e9e3c243c08f531dc23bac07285cb17d6273c4a0866124d641ac54592d38b06306a835c9cf127e2fb41ba8785235d2fae77580e50bd217ac2e587af218a0e9c28a87a11c6625048368a610cc233fc93586b917d62932719c2d71c65403e35290169e37081c69a822b849a0924155822a9dc31e148be49598c3240f43e08c8d10360dc478b47178f021ed2303ca25231a295a2fbc2d725a6)) (q (ReplayFast.packedGroup 6 0x51f47b28a2f0b521e24510547d955a16a43c48a9e9eab4624a3e8bb6917b1a3ca03831f06aa32ac45e8a2f0b523d5451048bd917a299c7b2c5d328fa2dc245ec3cd155a16a47e143cd96e233a497f431f94aa288c550831f14aa288c55080f501263d9218fc0f506720eb445e866110be250418f83cd0f3d51f64a088590cc2377aa3dc7891569377e6ef890aa8eb006c8715473875a373aa37c78714b551ae3c38ac0a8d32a8428a8a90a8af174c62e8b5b1e95501e34787af19994e962d78ab4a65b250442c92c4a18f431c5304dc39b86513c546520b8dea51c28f6c3a7241544fe70f91dd063d42564d38a9ea10b16bc29990559516100c5684f1f8b5e2a5a749c3ad14a5370ea278dc29abb515c5564c3da73630f2680d3410e1a501a636c5ef21092f5e3548b96966f28d422c8a6290073f84643808f1e991efe1678b368f474b6c3ce41cb870231b20cfc183033e072a232cbb7075a118e9d289408253331409485cb168a03ac6c68f3f0182118c2e48a550b9e294a231d32d17ae1e8a094c5671dee3402071cac7145e29845248a770b923cea05cc5670a72159c09485cb1ffa2d1405c853701c60fb403584208253159c3bc8331059a3a4c09488491712118c5638a2f14c229240df83ad1aba0f72231c129109a24d44248b89059a159c3bc83311d26030416685670ef20cc4231926d0a862edc588896113c2285c52a86c50b7e1efc89f4129859a159c3bc833117ba030474984630f6a1c74025854102520e045638a2f14c206fc16783ad05ea0f840f582bf048e0834826885912823572094d31105e60be4167938705aa07bc4d28a4d142e29540df8e17052e0ec41d7884110061fbc07f84ef1e3e04a2231c9a112ba277451f8a351492285451e8a31037e0eb45db83dd128225141c1838511c2203c46c812f02521804798846301da11943c78c8d207a18ba749c0c110da2e246808e0b8f421e1c8c94d5d87022edc5304d01998a340443885c9109a28c47418a4a9a03271c4a0884d0f4647cc8f647a3998a47ac1c082f28b9321b45c4887110b2271c7499094859b35742e492e728e6159c3bc834f0f561e8c82a804b06622e5ca3490b11b1a1e04705933907da114c210806b00da038c68085cb0bea02341668247041a1e0c3bf8cc5230e25044a388590fae413499453398aba15640d6946a9c1708bc7598e0b08413ace035806d01c6005c1054d5d8b9251cc2b390b1083a10546c68d5d040a07ec03780d713a535763c986408f47159c2e48779069e4b9c3d190b1083651bc7f04b3786de3acc64a47a38b924b9c2b38b970ef20d3c42d94730f5651a499c8b37168a10a42e587831dee2ddc4a0894711d61f5ca3a83a724361e8c51f8d5d148951d65398a6d127a29ba3d1c7a316ee25044268cc528e94ca69948a54a65b33149965479835a3d3299cc0eb0b924b9c2b38b970ef20d3c19894730f5651a43bf8783198a474c99c94719a7a482c3cf53399282251c42c87d7265b51dc84a93299462285c79d8a4a90b7159ca3845c9a8d2159c35186ad0d2e17248a7885b02163f8429b485b8ce242c47f080eb0efe45f499691d310b6216447689412652172c7fe8429267151de51e8a55075a3262996ca4314b6464c64c45c98b9242c23d1ca27144a28ac50c83a71ab9172634b86ad1fc251bc3d1856728e61ab43b686971fc2044408994770ab21eac6c680e1265a002c2e4532d898a104c05e8783265a17d463b80911b4951de1f68c870082024463b878307891e8e35686971fc21a8ca3781110f463ff47da806b01c636323d1c5670d461ab43c086971fc251bc08994730eda19c43d594690b9617d404887a30a7151d619f8e828f47044402580e300d601a421082cd00361e0c1058243041a1dfc56591d328ea1e8c5135475a3e23d223d1d233157e290453787a31ce739cc79c4fe18ace3f82a39c567184a2f743bb93b70d2e0d3ca38c53728de3f867f08b44a8df159ca35946d811e06b46438ffca8d73d3429c54698d521ea45ee5055a0aa2d9c05c8538879f1af41e745d191d6198442c85d0a8cf15e49d7423b84761dd23b5c63f0ed61e62a32c6dd1a81518e2168431161510ee1f2843a84df2d1c3968b6504de484aa30c9ff15762b1c2d28a9c9ec30e047b0545f8d2e1dd2a2ed2a5150d516e34b93b2a8b316042d28a98995332a4299545794a24514533447588ea107c22a85350db533ee26f84a691171f3444585151d62151c67d8005087912462228411092131fe0378bf118fd515654e85a515752e0e33a8cb7170631929eac6a527a9514e1898ab6a8a31d84572544f8a2e145454f544d862e3b2aa25c1f904320922a24cdbb044227aa68fc34305aa347aa23c3591f391be62ad81090079174633d86f8886b085441788330f7a01fc28f85d1086a151aa22c33f075a4bcc48554439496341451854418f5a4272a1fc33d0ec95056a0a8a9aa87b1e0456f543b867228b2a1cc2090c812eae50580a517553d9e346900a82cf062c0b38f66a86f28640508a32a86b07041f054338d7224c2a18c1f305f150be1ba8a32a85b1a5c666542b914615329a0c6870cc949669a08a4e8aa7154ca14521ba4b2468201ec01100793e067c0921aa8532a4451b8f391439509e16b8a70a8430cdca10542582a60d92a11c7650682290a395cfa9180a) (ReplayFast.packedGroup 6 0x1a0c3b0492b869e1a8ca244923806a00dc5b589a492371e7415287a092271a94638490f9c824d9247ec517217923d64db8a5091b70b842b685791187523452848c194ba295c3398a5890d70d3c52d47718e420f8a303c56d275d17d6551860714d913462628536873702441e342fb981a2342052ca8f1532293c6e986f7007d00f65138ad5157e331c541401da9223c6a00ac5c10fc9004e63c870109a21962008c0150026004450580a5003a0e841d692d68077230425c8c8d0b8a09dc87a40318a3a176c0a88d2d0a8d0076009801500220e6c018896f003900c600a8013002200c443588c30012260c01d8c23293e27bc020803d17560f1a020c3411e4500f60048983293e27bc1cd804105f61c0c01d891d171230643d089290fae2c6c48f886317da00f400a80130022230c43580310bea41b419d88db11ea0b5c1ba8fbb07760f741b087f90ee2059a46dc787238d1dc618b8b1b165a03d43ad82db05b2266c2a645f5a93e27bc01d8c23002a004c00888c310d600c450580a5065a0cc41a38f231e1500f60048983295600f448e8b89002a004c0088a0b014a2edc3d08b75124500f62e585d3007a24b21cdc00913062e34a55426986ce36e413582528053311406480288083004c00a801100820294349866a826f142c4d7403b801252ac4c140098026004400a94a90f1a00247858269002a004c008803b06aa4cfc3518697026d00261cd892d0012384c00a80130022230c01d886b0062282c2fa87ab13de4db483682cf295a5114060890f06b2161c0a147499c220cba2fad36d20da0b840048e130026004400a8269003a00ec505896f0bea243c1ac93b70b0e039a2fac3ad073624b400a8013002203d42c5885d10b2228c4a08093162a42ac46d403f8126176c73b40098e92244c0098011002a09a400e803f05f61bdc0088013002a09a43a48913007e0bec00e80090ce617d493f403f8d2a00fa004c39b125a174c3a489130bf61e744a088e10ee223ac0044771873624b41348013002a0044020803b0eae145428e892b11b615f424986a111fa33d429b4009873624b43f085d30e92004c0088015118621ac50580a50f3a3b5c4a088ab0cc2152c0048655166a2ef449145f58bf609a400980150022010401d86a1092615f42fa892a8013244c2fd839b125a09a400980150022010401d886b0062282c05286150c3a49fc35084930b1215f4487892b19aa00244918b551e151d261cd892d0026004400a8269003a1d2469d82fa8e93004400a845d167a0e6e3a4869700260054008904f002a0e6c2b680130022274c70980e51a051d26009801500221d24134803b267d1d261cd856d1c26004c008801513a624ac3b894b10beb0394672439b80260e6a134c26912261a9c00980150022010401d80a5123617d449689f7121e16243bd89e70e9212522fac2691226004c00a8011008200ec8088a0b014a2d3c2b880e50bea157a4fbc013002a004448d892b008200ec13489132022384c9b6906d01ea349c765491b802600540088041007609a448990111c261a9c9b6906d0afa274c24a892d09da0eb42e992a519fa243a134c0110026005413489d3125a33cc487936d20da0054009801120d6246c3c089f70a3a176c8c69086a0d71aa4134936d20da00540098011118621ac0188f651c261ebc2bc877d06aa3c2c680c2cf288933ce13489198b021aa467942698d52004c00a801104d21ea43d7891913dd09a61348d971e1509a683589f7002a004c0088d0111fa24aca5882fb26da41b416782690b4a24b45dc8e12a963004c00a801100820294335506b802600540088041014a19ac0724d0188ba34048358f0a9a03004c00a80110082340407289f70d3624ac17085af12361ea436e87830f32369c20f863ea95f1ebc86249d38ace274a808c583202152b61d68333059e3d82808c6a7202152ae00a801300221d9457a83411756248a6a3c5db0dee351aa54c91b293f1dfc8e352d7865e248a6c0d49f0eed089627783ad07ba0f8413882c109ee360430040e381c651840728789216e4b5a071c0e306aa2f5c11254a788663ad449e40e381c640d61ac9035293f1de435487b481c729845248333158e527c07194a58f0e2b7aa51c5791ea9038e5308a49059e038aa50c5812379527e2fd8f559eaa2ab2615c56b185552762bd8ee2926724cc13d82429b3730e407086da987b30f49cd870f1b35155e2ab81ad26f9526e9cf937d035a1572a4cc78714d144a63c38ab49807300c768810922514d4e3ad834305e5275e870845104421a349bf941f1cde00fc1e189d726a5525e533913f10b2250462e5495a1963864304549389ce1252a48c34f185934ee37b867b200e174c3ab8d3aa193176c28e8d3a8c7318e49665007a192204a64dd0071935523e2bc8538a91b27844b089a5142e28c452792eb1ebe16bc3c48a52805b203c016540986e65022a45c5cf1575522654b878714c9521e3c38aa6a90b42045055483874236eaa40c0eb18b13d567aa8a2ea8ff295451192ff14d53d567aa8a60a8fb2a8455685a9153d0c7e18f868f276532aea3e8aa0863f501c3478355172e32ac18f856702f90c7e3478b97063e1604a038355195605f60be9460917b267c530431f86aa32aca03868f063e22f453085a91dda294a45ec68f280e0d54655831f117a)))) (q (q (ReplayFast.packedGroup 6 0x8966b5808f057102fe35186070efe2b043d482cd0d46181c973844b08a22cfc0f58207017e114c6a7804b209e0cc41a785530efe08943b58a17142a3a7c50c476b998a33bc52142258896214461a917b189221bc46c87a90aa61dac53989e51352298c5258a19037e08923b5c6f5189221bc4248b89162a4ca22a9ca3714ca0dbc2a98c4f1b0502fe22582cd0d46114459f820703d6454c04392e70c0e0834110821f045e448ca2f8c2d021e1e043c187950f2647b4662876b293e107c624886300d64d1c07494ab017e42ac0a49171146d42ae2d28a21147642ac52954ab94d21694532549f90ae21bc99492dd2099358e2198d6318dd4cb62c383108f531aa43d44d8f9b1e2a3a907ca7d0a2e29e2739cab10a2e2a4a4afca510a3a294a3d4c7a90f021e0c3bf87750ee60cc44af85670af216048628d9714b647b4a4f8cc526592dd68f68a671542287c51c8a511ce62eda4afd20f0f52365c3d4877312be15b43bf87830f022dd27a2c517152d2dd68628b749a6f28ec28b8a3696eb290c6628a7106de52ac4248b89293d257ea5b87811b861ea43bf8783218a33147a2895f154e370c55a85db1a6e2dd24afc7830f02287450f8a210bb6257aa5bc7a91b2d1c6e047808d0e3552d61d38a68a967364c51c54b1817e021aa55ca431452318c54b5437949650dc53254a98b9e2b02a4fca5b15821bcc55a548d954a176c5594fd79fae2ac289fd13f26513d1650a8a3b146628e451885db231939362b8869508963d142748e76980f39346035439907e23744538b4905da14ca7ffd0011ffe2d52a15c5db139d36966d283c50c16023c28753cb8ba628e297ac7ab25e94f26025903986aa081c7b3824d050e40e29d8c7790eea15b43da5039840e40e29d1c6a31999035606a80868dd31ba4a1c536d885244c29adc3570b0e2f6a99fc5830ada29e48648a8c9d6f3adc3cf4e658d9e399296bc69725cd3f8e7f1853690f750ac43d523984421a4c9d851d18af22d42833c7ef0e17210414b43ef8cee419a154c74b0e9a14141f782a90d6d1c26384870b002144064b582f508c20be416a837f204d39463d58e5099ab34ac48f8c49173603241a1867f0d7e44048d18ba50eb63352880c0c9068611843168d1f05f205e481350f5834606841974ebd8d320d3c3ba87790b061ed26b0c6150c32085200ac87109e6170c00a4bf78f3e24fc2d78bed156e343c558439b811e0e6a5f5ca3b16bb16bc51b49a7934e253452943fb8f7a0fec3f24187830e2eda2fbc38121e9124e06e853888b7114c9cf8ffc839b1e2471140e78b12012435680e71baa00640e6808f08b6124a23fc31f274e1ab462c912504423f3c0d58203078a30cc15d847f0cd111360ed86730c2a16b42d8826f0fce409c418863324260b9c226426f8ce64c4c35f826e889b076c90982cf05c64c34109443f8d2e1aa4351843f0efe2b2c8be857901ca161c2fd86710f0617dc8be8a97089a294c52c91d311f911363c68b5d12ea27d455b8ab323a211325aed17d0a82370c8e988fd14e2358451345f78a82370c53e85f7149910fe34b857901ca161c3518355061a2fac7e7823316ba10fc5404beb8d2e15043518579061a03946e185fb0d5219c41aa878d17ee0cac1d08233060e03043bf91d317d61e9c4a088ab0cc223ac91c91011d7a10fa5f5c5db23a625d44fa8a8f156e2fac53e4b5d8a821a5c0728dc30bf61aa4351878d20022d541d080eb0efe2d742ed91d312ea27d45478ab717d72acc2268ab096bb152c8e98b5c887f1a5c3548783150e2a0c53e8a4d0bb61bdc923843f007e08340758b548bef286c3c18a630bb617da5cfcf9d0a2e1a04201871d0c3e1eac7a98991142227545178ad90dee18545f5894111c223ac43c862f0c664fcc0ea86bf0d7a10b42d883cf173e484a5f5c79d0f3e172c1d68e8717d54b0e5438a8b15020c4c541527f87424e02933c6f7136d471e1d68b8916361e7c80a86f50dee08347458abea1cf28d49358a38a17b15e488e85391dc6035e06b8086a1570b3c9ad5087862645fc63247a38f462b62836c703076a1e7a835c7851d221ada742c61b1d09413e890808d2661404620d90e69f771114246c40f09193e8e2288f938ab217b473bc55d0aae1562723c5ef0ab606843054e458c8218fc104841d00dd390607085389c274e7c9be4dd38d1a405a67eccfd1561363e2e78a909b1740ec4be47118e221c4c0084d2d955600fc55c4d278cce4dfc38c4d0394a6169452a45938ac2156c225859299fb19fc55b48b7835e362a044c51d116d021e043808899e70c5c5c48d93134e1532045c76127924f2a044c08b01120042672c5db19c314748c646d38e0e01b4369874f09761e1c35b825f1fcd33560bc8f92981b161c5a94bbd953616bc55c470f8e1e1c340084bab9f5a15825c6c5db15750186030894092bf2dd46c78e4712be39625bad1ed1b1e26944f08961149e285c525915f06de29843bf9266969f2a4c33f8a98967b0d2473d4b3b841a33aa082cba70ab2156c0828109274644d2505cbcf1e2504de2c28049026d27de643853693df3e8c80149e7a58607224e9c6dd109d26be6c98b5b012522de2ed88b71b25260e0f6800308c20bc40ba8e4487cb1ef476483e50a6506960248e87021633840d281cc92df507c4eb822121c22cec0d5832a925b) (q (ReplayFast.packedGroup 6 0x1cee07286390c051c663248acb01ca1cec2b3857d0e322a9a39dc7810c92039439d835906aa0d3c0718a43139228144c2886b145252b47b280c11b1a2a9a39dc7d902bd1c6654286770219180e00c8579001e057a086c02d150a1e045658adf02be1aa48be80190e021c0c0868a430e7633e4514410d805a2a1421987030e021e045658adf02be1aa48be801906aa1d1c0258a290c063d940068a5b26b21c6432b820d1ffe2d54800810d1af51c6647689430e311cee21985d30c0616fc2a18719128223843308cb50a9e03cc9b04719930a28144e486eb98ba3e0c1d887ee8c07174c49a892f0cc223ac5c4854f18d6195c62e80eb14b621ac10692748a772b045698a85200e2a9a0dbc56717ad057e01680190f021bac0af86710d5a02f43c092cd094206dc8588f52836f46e48be91d32586401c6898ad482bf1e0400c91b9005a057c1988355069e352c9b282cf036e523c06081cb15bd06de3c0802d02be0d3c1aa8d4b00320f0c3da8b5f036d057e3c08019005a14ec25083c31ea61de42be815f258625044758603159a34ec5644603a3a6069c56941b78f023d4c25091b90ebe2b7c8e985d302be4b0c4a0893f128a21643308bed11b246bc1c381b70b0214dc1fa90e50c062b346698ad48c0734ec3408ac8836f4d941679375066a03d477489231fee31ac71d917f085e06da29dc0190af21de21e1c7b517b9057e2e99262805b00643c0869702be15e4016831f101108de5838636805b0064271815f0afa012c2bc85670d2e08dca3a83c32326129c33390e30cd61bd41f6879f0a7a2504060802c87871a5c1a783c2846f057c00c84e3041a08842bc856714b608dc2538a5b0f02254c42c83ad0ad1129e96e8a17067e28c2239c24b049251d4165820a846f285451c8f651479057e0af86f500321a5c3b98f9d069e0cc485b878108e61ed438682370c06129c5b9866a894f08343c491ed198a33ac52d423782be1a5c3b987811f3a11cc3da873b094e08dc3318494894f1a5c00c815f0ee61e047ce84730f6a393439e834f09c6038c37a8331216e19ac29b853908f203043c4824703d647846628941128e21343eb82f523d511ce0af80190d2e1dcc7ce834f066242dc271948f259a1ebc0608f2b241a168c3c485cb273e437c2f585e71c26331410f82af232211e412381eb230e2504426928682bf00647ce834f06621e0485b86970ee6138c29d84a70e32004405d86670cca083410d8235088a021c0af84730bd63f8a239c7730f02038c3da853708e61d3c35c878923da270c90890eb292e510a4e1d1ed126a24e442c87d7227d1c662248669046e125428085030f6914ee00c8603094e14ea301cf9d069e42dc27186970172179c79f453b80321a5c3b98f9d069e1e0485b84e30c06038c3da83310cce199411a853b011e2dca29dc011089e36b43c486b91386331429d80c10396290a301d48f259a3cac7bb85a31f5e4e7c2f593b489c71604a2344a7843e3a2a24fc3590449006600c835901ca138c112c5871f3902ee7268c5a80331e2407280bb044a006434b8781177245b21e1cff3093e3152112c0bb01ca1a5c3c48781044a012c1e1834f04423fcc62a9475093f0a0c10543c39486331456f83c312da27b44d88a8d143a511452743c39452296c87c8aa6844b1e0405d801901ca1e248b6810f8b062d4a00cc0bb01ca1e243c080191d7a46e45148adf152e331452180c9067e072a00cc0190f0246e405d80e50f122b7c5218acb152e28a406482250806043a112c33f166d043e064810f27ee299a087cbf9114e2c6ca2d91ff260d00661128019002e02ec07286970f120f0c2b685e7161e31049cc804b021e004410f939b048e082c0368069094e470a1e1c7810f1245b2112c78115be02ec3c091b901ca1a5c1e1849f044a138c30187191d16087c7d78d5c9a2b2c441c0931b1a2935763c4878123da168c0a48d5d1ebe451c521471981ca0f0c11286030f1202ec3c091b90dea47b4a388941127e21645f691e5235e2c44a17460381ca1a5c9d58c5f011e023438c422580361a5c89a92c7270a19ac1108224878703943c091b901761a5c043941b0436199c38c82af271a02341e184e38f0247321e1c0e5010e086c34b83c30ada2d64620804b022a0d3c12543c381ca1a5c043821b0cce1bd43c48117078647b43cf8941127e21645f691e521d63d7c53340bba96e1e04072831f0d2e33343da835501ca42dc34b8ccd063e1e243c086030b06012c8ae8087093e02ec2d1449f893e138aa5bc35501ca42dc34b8ccd063e1e243c08019296e180c2c1856d0176168c26f8455057152de3c080e529570c7c34b8808a93f160c02552ed94ba11945224cfb869e3e72271c4e325da33ea963c4510cc9138e2718719258e02349d642ff830a0a2417f8396a68703d42324fb19f620f42964c35928bd45463d48ac31ca22972896c6a322a1068e0d1860c9b7b1b0c1c18dbca15728bc5308a49158e2a749648a76a09f44b430648518efe0b3454b82cd0d46181c05f80e510a11dae3b58a949d3f03049604e6f9cde021a428cac10b4a2ad23b5cab30b4a2afa2a9c21b16b102fe3c180be844b437c38c808f1ad502fe35192e70c0e0b343d480bf0cd6399c9c290e1041a3934025877f2072437c6628225167e07ac3c0949f18924d1c85593430aa5) (ReplayFast.packedGroup 6 0x1ad67c383b305ae2aac335866522ae083437a8ceb162a0cc44a0901710b2291c2c58a2d15ba1dfc3c286b10d6a2b9469080d32232387259dcae11f1e2a24a0b8add0efe1e145728b3b0ac6387259dc6710cf62b5c359878515721dfc5729077167615742ad91230bde16a45624b3b967644ac9e84b3b811e2cec6b446b383f6086c32086b303d13e3e3388add1f1e2aac2b28ee715ce2d9c6bc8c5b035a44aa7c7cadd0f0a1dfc5728f8f1dce15dc70e415582aa52c27c7cadd0f0a2ae42ed877f15ca3e1c5708acf0d7633fa7c3ca750f0e2b727bbc57b0a723b8c0694ee995ae19c40a3866a89b3143c26c85ed0ab139e630a8d6284df016c13745c9861a1722112c333044932d63c68cb488ff440c23f45d186721742726d21b14dd309e1678c269c77150471d408b8ebe022a3dfc3330f7d375690293469963006c8964ae985ae32c22fbc33f0bed057689e8ae881b319cc989408781b2021a0aac155010d04560ae80868223044404340d381a6021a068c0d1010d029e0538086802f005c08a4117802e045a65eca1d144216bc5174beba5b64e843cf4b039a2232f247ac6db0302413a461c049160502963c286d90dae1b3c35c8eeb03963454a3080a514922b6455d8a9d155a4b6c2ed89b7128219849358a8b0b0652449d08a6108ca3ad407581c71ba9029635180a50326441c5f58d7b0dee2c444978b890a231e7c1d688f51d2502960528583292214445f58d7b0dee2c444978b890f3e0eb446140a58d460294a488e4d15322a5499f8a8e9c9b3ba47268ebd1436289c8648a209c9b3ba42d78a3b07022c4419f8e791269029672680a49eb32d0c3cf40a5952a02945464e4d9c9a3ba62d78a9e9c9b370c7744d1583961e1436b8d1528c11e8ea4587a29a2b1a8c2b694910dae1b3c9738eeb0f0e47b468a8a77249e292453092e3145d3456775856d29221a8c9738787198a072c36b86cf27620cc43c286b91a2a00945f591ed2496373c3c885cb126a24e45f6855b109a21643eb8ec301d650dc92c8923252a4bac50b4d158d721e1477581cb0d4615b4a488beb25ce1e1c6628d149abb29245308a9d27424d741678f5896e74d7454e41cb8d461b3c7a081cb25ce159c29b94911fc21f6436d88031e9a17bc7fe41cb995a3d0477587850dae1b3c35c8b730af214e4a4880c10f0e129c6d68cc5039639346ae851d14712dce7a087850dae1b3c6d68f7716e62ada7bbcf770b523d7a7bbcaaf157e29fc8648aa09ebf2adc5598a7d1a762a7a79fc67b1f0d35767748a3914a22aa41d68d5c9dd33ba42ed89a714753ba68bc89410cc238ea765c79d139e472275ec19314553ad66e18abb14c24794517907315593576588894d070224bc0758dcf1712172c3cf8b451ab93a2e1d68a308a2326244e68a0915c6064c5228a2b14ba0eb42888a989ce32b1c0df8a2e9ca731bc53e4e4d947611645344e3ba44248742a58c6f01ea286a713c20103d1380e54e8a8f0b522a423b7c60b0ede183a6d6cae3155a2b6455d90c9151535ee8b08a949abb1bdca464cd39a162b6265ad0eb246931ae90091e49347268c63b808697772b1c8c48ad925b62ab45458e711d6a4c8a593ca6314d634ec53347d592da1f5460245f383f617ca4acc515164e1d9243fc51516d91f3e2e0838112521f5c48f8c4918464a743f78afd103e00ec0e047178ad62eea295c7570a5618ba0c9ce6b01f6064c0728ab70e2e2a620adc5db02b6364a0c9c581032629743a38a450f9e2adc50489cd131214e406094ad0f022b8a3e7c747148a064c52e895901f62b542c092a5141227344c4887f18d62b0c3e78aa90a3a176c8bc894110b24bd43f68ae298d721fc0c98a5d254a2a1c07d8ad518d6259c9738aa898d719844a086f290ff25643a381930b024a9407d8a5d075a29141678ad50f9e2aa428e8d93127e1a8c7138acc8f9f29745228a09139a26247f080eb25da2cdc2e585cf15c615645618c8709b21eac304419392b216041a887790d46064a215c0df23b5064e07d92a508562aa42c083510ef219c4729830d150e2b5456681930c2a1eac8a891831f1e2b5428e8b9910fe358a0c9cacd01f64a942158aa907ea2a1c56a81932372474c6694193a54a03ec2c083510ef22b8c566842b15521e1c0c9442b82163f820c9c42b0bb6064a215ca8715aa10cc33b8a73074e10ac28e8d931282198447585510f9e421a4acc5810a6d1abe2c0877888571e1455b4225a5e640520c9d1b5156d03ee0c992c90f6a4b5c0c9918301f6229c5c48783139e29ca0c9c0fb11564b242c387ab15c6138c85b8a99126a291458885af156e064c35740fb81f629141ab822508562b0c2719459156e1e048dd442b81f629141ab8f9c81f703ec566868909c62a640c98ab70856161c9d787178b5e2b8a215cab7153216945614193a5920d6461685870e2d03ee07d84e3153103ee07d840328b903ee96b8aa90a2a0b84964811b141227344c4853302ee03146358ae30f562b0c8c185b70b4a2adc3c48a7305a24a5c1d389cf254a515c4a0893f150e10ac3308d5110f2218c76587c506c2064c4ac80fa98d74b243c6849f0f692dce2d48ac296bf3c8c1c08e029677114473b4b379de652b2583c6950896316c4e1c66b0dea2cea4bbc1af271d254e1a8897681771a5405d48098f0a057a3ecc2cd0785))) (q (q (ReplayFast.packedGroup 6 0x48820cdc2c92326296c19d8af5033624a43eb90b883370b2452d91930f3e0cec57a89290fae066c14c878f07b5066e1648a5b15ea247458d8bb72326306419d8649130a1d24910819b0776441416c8c8d105a08525e5c70f0cca114c40880108e931b1456542c993561a4c11082c90ccd19a62f685ef0021198e34982210cd10b264d5870f236a2a9c0898749158217bc2b089ab25762b7438791b5154e044c37a82c90cc60cac197833107421e7c4a08c23279e1d8a3a4c9ab0e1e46d455381130e9231645214749a5762b744d5870f236a2a9c08986f5068216a43b28ab5123a2f2c5c486630e914aee4d5870f236a2a9c089831f148631b4560899907de0efc19786630aba16e42b38a96a36b46d44d592bb063e290c560899907de4b262d4947aa36b26ac95d87af23694aee37a82c915ba2b2c3418761123a2e243cf89b7156a1e248f842c985922a12950c765171626da164c2c9226e2a9a164c9ab25761e3437a86b905920624950834f15ba0d1c521834d14520cc43b2891d124e12e45c48c350f3e1e741d083af0bc2323c91080eb19454aee47d89aa85934a841a7822121021a44008870f05921d3c3a6850b0f654a8611090810d2236ec5f181ab00221c3c1569359277e11f43a75287a7b64ffa4ccc9ab06ba1aa44cc8aa7250e2ad493a801893330ddc16885fb23ce16a42dc85bf156a00b48be92a114b60ecc71989bf0a42147c4a0884d10b2162c4cc89c9130a395a950c5b9152e26ac354835d069e1abc51492e124054a1e4d586a906ba16bc54b92758ace1de41a78128a4bf4d544d5525199d222a24ccc9fd12fa270451486b922ce160429b853921a202f40608a43295a26643bc5241869a4902709c55d0ab20424709524182162f8a910cacb0d8e4d8290ecacb0d8e28148398ad2a21b178c88651358ac644d2837cc8d079e07bc31b4c7998f21c048374f7b923a2e2449288ed241224a43eb8f7b123d486e02d84b909622cec950521188061a0c3ab8b39190207bc0f68e9709723232906c68d03e147fe2b78b00a3f70cdc16783ba96ff1c045bf51eb875a01028f0c5df07621e827eec7031fba2dba825c625209547761a7896ea3870e844eb4b538af22d4a8a8c5cb1af137760f58ddc981f0d2c1938b550356372208bc1ab022d0fbe1f78c0f14ca45442bc8cfb2385263e4c7832ea38745446078a6507de25944f289a91496470c3d58a7723da478451994ad0666030479186db10b2326427191dca3c30fbc6078a6522a247262bc90b6a3870fbc6078a6522a215e434b8772a36b0d3ca2f516194d616a48e151478bb24aea827c68109ee3fac8fa87330dfe1fbc1e74015802a2c2275bc93712860034827409f8a66027c0954c0fa1ca16bc8e14b278bc2303a11fc44b047d0fbe1f78a6501ca2c9c534402b8f5e00aa593c5af21c91dee34d8b5087df45843bd8a67059a29dc1f7812914e50fbe1f7835514661dec53382cd14ee492c8b08359143229bc52591ed0dee3d623bdd16107de0d546628a3306b228645378a4b0ef629cc8f686f71d6d1dee50c896513ca26a43d48d0114ed0fbe8b08a4b07de1a8c537895714c646d45f48a670ef61ebc8f68a6b1eca2e6450c851d228e29a23bdc3ef0d462fa4533895714c629bc8b08a4b12ca27945398b2714d61dec50c86f728e217444a04b2787de255c2a08a73164e29ba8dacdc707dd45861f794910af245465358a710efe29dc3c285a914d10fbe1f78a4b22c2299c8ab87a914ee45444b289e5135246d453585790f5e1aa49bc877d14320d546808a32a387494453451b587de45848a891b514c6292c53394a11eca28628dad16114ce174c1f78a4b14de29b430a896513ca19dc2198d71236a1984475854f1ee64b2a8dad16114ce174c92f83efa2c2299c8ab87a914ee29bc8a88a6d0c2a25944f289a9236a15e42c0857d14d62864531804b0ba619dc21990071ae21c0c375866111d6153c63280eb041a2d5451986a9069e0fba375c935001a250437551b5a2ae1ea486287af22d945868ab87a922a24584a57856722db0d3c6c05161a2ae1ea453b91510253159c3d4935517ae1aa42538bb90251455e8ab8a6ea2a303945378a6914ca45448abd1fb21c945463d485af14ed2c9e2fd8b269ca31a8c320477b94de4de453986f722a229dc72887ab25ea51c481b877b0d46250447593e8a2a34de42c38359185a47ea8a3c35914de25944f289a901ca44fc2c08a330f0229dc6c09379291e47ec0609491295a292a89fc74701c9136e287808f09b64902774c1ed1dd2117a89eca6314321a0c2019214a26b114c2ac512d89aa0a643f750e594e21dfc53b50df992e3e3410e8faca10f15c460d4f7b9ef641ca385c1730e1541ce94592090fe1413e7ff8db30fe12c6635f837d03de401458c4db3876236ca7ffc6ff075e1e7a7f1c3411f5f2be45f78b129f1f0d340d2c57303493e1e16a80c505e93ba63ab875b0a5d2cee76686310c5e07b41fd4b1d94ae19fc52e4867963a0af235ac6d91c8907fe06e8bf10c7e107420a81ff00dd197668288672329051e0a38add0efe1e145de8ae4828f19c45708f8f1512505c33d8ad716761ad462f81471dd2512427390e3069a46441f8865d0d62349c9c68e0d065d1ad67c38a5f07661ad42148fae83ff07fc0694faf95562b743c280891571) (ReplayFast.packedGroup 6 0x15b45cb856d0a6e0c447da83ed098212042f6869708ad12062b68e41168a40b481743118ada1204868856d26c60c421abcf1f15690c462b48bf70f1212042b683110f560d5c0c9811b25de4b0c5cf8fdf206f1e1c5654fdf8f12064c1898d7a97ef0fbc2b4856d09020c443d5835725de03940c9811b25862fdc5cf4fdd97aa437a5cfc7ab0ada15045688b9f15752fde1d3837517ee1bdc6bd456989021a5c9a4448189021eac81b44819fba4b9c34b8d4b090242849b282cf0ada0ccc1d68ec31fba4b9c34b848121424d941d68d4b066615b47ef855b01d6326442c87870ad13f7e9b2833318920b3c5b48bed075a064c2b685cb22f225044a38ced10b23f7c3eb803716264a548338ac8a14315b41648f8d0bda4dea833c7ed166e52b429692ee9fbf23ac42c8ad115b224f4214855d23fe03ac9b293a1193112067ee92e70d2e352c0c983ef1fbe2b444c88a1115162b649278481128224fc2148431085a2164475886323fe31846d793649fbf3f7497386971a9615b49258fdf26ca0b247c685ed265d3f7e0c9830d23da0ccc7ab86bb13fa27044be8ac9166e4b640728bf715253d5e16783ad1eae2c427eec56d26c51bee37d930a9bef294c2d78a4e9aeb0aec8f14d118d7643aa625c5af152930be625850e96e3296c3bf8a6095d728840648a8e935728cc43ac78714851d2634b8c5e8d4f34444db4473863e0d3c110847283371ebc2bc877c821b123456e819b145204349528a8483370434542848d15ba066c54b9103091a2b744d5810d150a066c54b87490f5e2b040df8b7110ea173c55a857d0d4e1de41988a5b0f120fbc16b85c915d521d60868a85091a2b742be89ab0d4e1de4198878f2206464c43a918696e3123456e89ab03362a5c3a487af158204345428aa71eca440c52d4749891a2b744d5810d150a15f4617419b891a2b740cd852901ca4e922cfc6a70a16160c3aa877d04830904a4a448d8ebe4aec0cd917d091a247c492891d11da2e242cf867103e231e455a91e10b6a48722cfc7491582167c1a28b7114511d2695d848d123a2e248778749027620b42df9220905b0ec46fb459fa576503c95d848d123a2e2487789290fae2494476819b22fa1d244d5871d251231e441683b10b3e48845148057009a0e140dd9066905b4aec246891d171243bc49487d7130a1d244d5871d252a417485c87e52442210c385cde51059167e2cf870b1486123448e8b89124a23b40cd917d257631e4877810d150a1d244d591930762277c91085bf15811c2e246891d17122494476819b22fa4aec63c928921de24a43eb8c23130a1d244d5871d07024c4402083b124421fbc02b870a8b3f1234611878d069a0d4c8c9859e96e3043454289ab06620cec1a08a5b1486277e024944b0a161614707849707da03440818142891b4b243b04443888612323efc2d303e514ee2f68d74859317bc4ef410d8fbe11740cd810d15ba4a1c3b0891d12522e243eb853b076237943d085df0bb22ad456082c914522f1495f878f07b90b260868add0a760ec456586c7068a4174164453ba576043456e891d171243bc22e819b250e45f449288ed16fe4a243ef85410e92488402685c3152e16d42df8ac10ff2158c8c3853b16e13dee32b82a30ca52fd61d893688fbf11740cd810d15ba4a1c95d917d130a26ac38e8aa70ec210cc48f8925123a308c44988ed1712450494488130cae0a8c5658b7f1b661b1c37590730fe612bc1c287df008a0d147bd4b71821a2b743c7845d03364a1c3b189290fae4c448be92bb124a23b4944891d171226144d5871d16fe2b2c3d086c707623dea38cc349203914ee0868add08ba066c1a283411452290c7438fdf21410b2695d845d0336043456e928722fa0d143b4892511da2dfc94489290fae24745c4891f130a1d244d5871d140a2b2c3f290731fba210c1d881b51059043622e810d154e14ec55a82c923ce1c645fa851716e12fd652d8a43070228a40cd917d17ea2dc69768a968e3314ec0868aa716e21c62976c19b0b5236348588ac110063f84a3c8d44a4bf2f5c52151e7821a497c5534fdf9fbe2c02164c9ab059252bc5604c9d80d6142480142c98a760b225b8c5670ada27fa38ccbd7135514ee0868aa70a76066c07285670d7226ac38c8bb9017b02f496647198f1a45b229dc19b01ca0434553845d1356180c05cc6a9036e4d5405c410da576043452d853b156a464c5b8894111d6180c560871927bd2dc60cd80e50d722dc43d08ac123ce4b342bc80bd0ee514ee29d8ac10a3a043452d92bb086626ac9bc8a29193a19844a091931b2514ee0868a5b257610cc2e985cd0cc225045db410da576043433b8aca821b4aec2a0845d033645f49768ac10a76043416452eda95e26aa971c75b18dd479e4d587af23cd4b2e0698142a593503c95d521d833645f495d9289130a487295dc19b15a52fd61678bf5014126663c483ee859316a455a419b83362b7416483ef133246d69648ac09333066c56e82c907de26ac5a9897f952e1e249d242c99356066c56e82c914b60ecc4bf8ac113323034514499983362b744d5940714860ddc5a98a970d1e0b2452d89f317722a9a4bfc9ab03362b744cc831f1485066e1648a5b0676464c0cd905d15e9066e1648a5b12fe066a416c2c507c1066e16491930e9230640cd807100e6)) (q (ReplayFast.packedGroup 6 0x3ec62482e106ba1abc98e947f265245ec6ef8ee5130616a43e343f18f1a0d7434787071fce3a8435b878507e241ac26f86d309761d2c3d78911046a5184094899308a9188e624837705a214a42dc8c630b5e1e143c68aaf26f232f208cc19b0e3a2fb443183a717ce05b458884b905a23c6407d8c4902322da47de411997da2c4435c819b12a20cfc19983310e3a218c1d38be702da12e41688f190f1a1aa44ca937902321abc527411987964a943578a9328c2188c08c4995a0563d424a8c33f06660cc462483770f1a0b4429485b912a2285c7e38a230f5e4cea4a8d37928c22af445e80e5012a25bc311d0e1283e40bc1f68e6c83372fb443183a717ce05b458884b9232a0b4478c80fb18920ddc0cd802301561fac3f38c8d105620f43ff88170c46254458989951b060cfc06785af0a5a054c03d8729114926560e981f292a32a646318ebc8c472fb458884b910c60e9c5f3816d05a23c6407d8377189246540cd80230fce1ffc3f5882b191a02ac06085291b1a033c19f8b4d03a607cc7e686bb139a4f8c554419b85e60bdc19f802503a63af43f58b1321d103ee6248bed06ee0b4404c809b01f627b43118a0d16220e9c0cd86b907be28244368b13171227f44ca80c112a20bda0cdc0fb13da188c506809b013231241bb878d05a20e9c1ef886d17121aa44ca80c105e61efc198833f13c2066c4ec858122d926566c689f118ba523c4fc495183d63942311cc4906ee0b445e280c100a201340398075009e01c4599935f05ee07b44ca895110c62fb4682848d0c4622943c289f50b363a3c41c8efe9d37166c4524bc586822f125c0c6bb17012f165f68bc513ea16a44fc8c4900a201340398075009e01c4599935f01f627b41688b4d1d36229428e86db13e13a6e3118d04978b2ccc5f68d050f0a1232599cbed166634125bdcb7b25092cce35c834101f627b46248b4d166607ac1fa841b0c8219c43b1881b924a224c7ec40fb8a5216e42d789f913ea206c50680e5178a03244ec858701f64d8c4fe40fb97da4de468880fa978b14a4072809928b61efc4f0481b8b5e27d42dc89f918920ddc168906313b2206c28a852d13e20bcc5e2833713c1206e16883770b5e2fb468286b90ebe27d46248b9b114a206c06282f703d6188c4fe920d1d36191a40dc2d1114a2fb4682807300e20134431931b103620e40a987291bf54c6e16888a5009e31244148c931f9b188c7e65313885241f2985c78500594c1e6bc8b67035a005a5c0c76117021cca857c799215e03845f852f58c324bce16e883ea1d320ac0f94175a1d248f4194417182e205d409752ed85120614037466d8f0a353a00ac9b91d26294c84a866d12ea27d400a52e18f0e271a967ca2f27422984556879f01ea250401f885915764bfc4cc4fd79ea63f5ca4685db25930c4c55d52bb9456297497f8aa8a49f176c55342fd85fa035436c86408833141c20c84969c0338045464bd98d422f620aacd6902a948863c28e22826704cc7f051e3914213e2353c6a70e6146062c1877a961703cc0778b0aa2831d2462a82af11a5331e53d8cc7143d43ee1a886aea0134b846614d4f95b6474c6a7900909c62a5a804cd4f06b2474c7ce85291a9e45042c391cc9a9f450456f91d321f6478c5608d4f152e402485b85832792057c9d24b5b9b662d6c87950099a9e2a5c514914115be1bf437f8a430b5e2ad43c483ef23020b44064833f18c61164624886f2011479e28e8aa69a9f43ec8f18ac10af21de41aa90fb23c62b042bc8779066228a48a08adf0dfa1bfc52183811a9e24e43eb900923ce2ad42d9921d0b6a4d8427983ad10d548761d881b52265479ea4780c108b22662804c7210d821b0c3b89009036a4d826a7d14115be0e048e990fb0dea2c448d786b91a9e08bc32051e3945245042fd87b515be43ec2dc8a9717ba1dd45538f6510d545068e990fb0dea4504a338ac123c628a43a48a5b1eca1f6455351e3a3a6138c8a0c781156a43ec54b914125ea44ea8a0c781156a2a5c8a087ab227545065148781156a2a5c8e990fb0eea450455385db285a21ac9a18a42a28343ec3b98781156a15b489dc5a5158132a661d8b9b195218ca87dc69723a5428652d8b9f154d02f62bc80bd0ef1419e2b68d450aba17bc967502f8d1218fa816c5670ada472c2b685670f0a27fa7efc3fd0c653df61c38f7d20093ace34c8c549d3317b40084e15819e000c74c4d23a4ce339c6304c8b8d32317a636c6fd0bba39f2604cd2306412fde20a8644976b2ed417c4b9f81ea024a2b4c941184646da240c205048d09ee24085690f560c44025856d21621b6c0608f2b173e0fb4210806b00da3acc70a8c8b22e62d147f08c6d0b96448c34b8cfb2806087c25391b9048e30cc13d836b07de33148c38941127e21345f690eb1d0629225cfc31109021b6c85885690f5615b46a2855d100617b42f7806b00d200447a684210036082c87d80c100961db434b87d1043a090c6a5937507de0afc168836f074e0cfc1798c4f07b515a6188856d0ad235142ae85ef173e3d346c64b9f8ada3022401c4f5191647e22b4c56d0eee36341a78bdd062215a434b88028ad315b429b44818ada12041aa8776890315b47208311009612046a2855d0bda17bc89d80110db63d341a5821d223e0ab4121820303f201bc20981108903) (ReplayFast.packedGroup 6 0x1cc0388051009a013c48893608a0f123c4fc8099013a06944f885d30c022354611834113ba0cc465b901713f906961a089dd067627841a289d9091e0cc403a807300e20144026804f192e088448185070cfa06944f44507867627841a289d90682277459e83a1091e27e45028761123a2e245e88728881b0d044ee833b13c20d144ec807500e601c4028804d009e141c206881713e110361a089dd0676278424789f90662026404e85d30c02235c20686850cfe27a480789fc902f325c1108af31205141e24789f90132027449388d90c02249419d89e1068a276420685d30cf227c49208a00891f123c19d89e0891f123c1a289d8891f0cc4017834113b9103648488931f521bd404b809d0dee2804110866f18be10a434c846f13d100be7ee9245005e123c4fe90170ce21a345bd8760805f491420680c11fba27c44f6851500ea01cc0388051009a013c2c280490a0e468c1fa802f26be206c35588169037013c028807100e601d40268585009200bc9af89df102f282440b8b32805f1a9420c8207005e191a283c67113be282433c9449140110364f68fdd13e201d4039807100a2013402792c126be123c20691da891f27b44f486830ec2100c40d440d840607e42c280491192050c03780eb0206141c2068497091e19c49894907920e28425a6c77f1a9d2cce508882b8efe20aa483c77f26c11a9e0388073009e01d40268051120610cc04d8097013a1bdc7d486a7120e27d444880e5259a0fd4235499587024c42489c7871a9d23de207853690731144833482b809e01d40288073009a01c49b04817813602745c048018f1227d225ec6cf1e7a1c1c3c286b7097a3a4475047f593d215e495747c98f0e27923e3c78313c91f16089912a8e531e144fa465b8cde44ac195459b937226dc4da43f1957637cc55643b58cfa1d821b2c5b50b661faa17bcc2900dd0a763d5877484db0654320423f91ba24bc318879103d60db48c5419583f6081485e40fb8f0a180a061c56b047d02de91586e0815f2fb468284b9015e09dc012829d01f6218c16883a7232a2f9c0e9816d0fd623dc06188a50b3602da061c277216902de0578bed1a0a09dc1bb84b901f600943f5883d0f96207443182d11dfe02dc0a9807b032a2d32057cc4905a20ddc17b8023053a03ec5f68d05097205dc057861f1f7a2fb41688863074e3c62057cc4905a20ddc17b8bed02ee341425c87290182008c6c1811901f6218c08680c30a5a02bc13680cf06860cd408f89d1159e2a6c52f854312221fac56b883d06ca0d846fd8eff1cbe001c0ec8701076a165470e86db1a590ed63808c8d0eae231c3fa813b08722504475865a86cb166c7dc426d97da0ddc68284b901f6218c16887fb1002205c3e5826d1e320d941db859b02a5030e62482d106ee0bdc5f681771a0a12e40118d83023203ec45283b50686030c4e88acf207a4a8a1dac2d1114a2fb4682810d18920ddc17b817709721ca40118d83053a046407d886305c20fc456789c11f7a47a41368f1912220d9456480ab0c3a186c3e287c9103a200441e83b50b5e033a1f8cbed06ee05dc68284b9004603ec43182d10a86117c3e587eb103a200441e8e151dfe16bc1f84729853a312408c8c9315c10a7608c80fb10c631245f6837705a234147bf86b909721aec39485290f8e16542da829d1b060bdc01180c10fca1f2c3f58801107a38541a1811f13a22b3c70e8913132a2a24555851d1a723c544d7429d8f8e218c5f68f7f1a0a12e407d85b5004a1fac41e829d0b3620ac1688fcd11491f1e41c81191f811ca65f680fb02322ccc4c68a9b1f0220d440b85c30f8e0ddc682886318920b445e2872905ed2cce3e3883997da341435d8f7f10c62ccc5e2816d1bf60a740e9909b10712f160128bed1a0a1aec1bb84b91efe03ec43182d10f961fac369881d105620f445281f3053a02dc0e9922287e32fb42e18d0510c60b4429680c5114a054c0ca83f096672fb41bb8d0509723dfc07d886318920b446c182f70686008c0bb87cb0fd62074400883d1c2a1ca629680c5114a0fc41dac3b5076e1ca4a1243f1a32a2f9c1f887288f8f2fb41bb81191a0a12e47bf80fb10c6312416885950b5e16d45de896d13621f2c3f587e7100220f43e38d8305ee0d0c70a47c797da16d468284b901f6218c16887c716652d3677c9194853b0ddc16883611bf60a7477c4b338da622924cac6db1779260e54985af1561254630a8aa28f8f166c74781d31bf51b4e13b91271f99188e35491d0897715e43bd43f180f6054a127cf4f1565066e99d8a528233218c5f682d116220e9c35c919517ce093c0cd81190c3e043431183f109762a5407286151d362a3a25dcbed1622046430f810d0f0a12ea357c7790a720cc46f044bb83360d7435486af23a212ea357c6a924e912ee0cd86a905a22fb458886b910c60e9c8ca824f0232187c08683f117ce05b425c8f1901f630ec3c682e106ba388ca3e89cf1282251c33088eb0fae12ec87d91032342467c219867712b618547bd854f1ae22df44dc8a2101e61fc225dc9cf1282216408c8bed10c60e9c5f3816d162212e48ca82d11e3203ec624837709760cc45b48b4d2046248c64681d327c512ee4e789470fae25043308859101e2fb45888863074e46540cd81190c3e0434311837717ce05b425c82d11e32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e0c4a18d3d135109064758c6483e31a8c0f88ec5134107c605289b510a2275432481f1136203942d789b883e321444ea86a30ace2fa4a488331134a248c16788570702312435740a588d618e44dc89c9014a274433c867d0cea27344d689c10d9e35044d885af0efe2752052c0390c7226e428e80350bb615443308941014a26f468c89cd0f5216a44ea40a5807218e44dc851d006a176c2a88661128215042cd8639139211ac0f885410c921bd437b89cd0f5e02944e08677135a160c285877d04821d4a052c7af014a4bf47328787055111ae31c89b90a3a07c43248037006600d401c874913a23a544ea85db0aa222e444988ed18ca19644e086f51392029431f83f50dee27342d489bd0f5e1d2c276850b08d626b23a4c639137214743a447f18682268231cc785139107c601b8035007219c40f889d10c72270430a8c6511d223bc61d88a30f9226c43f889b919ea4b344de87f58ba6153a3f8c039006e19c431c89c118ca23bc45180350fe118e60f889d10ce200dc01c869b0d42273431c89bd1c8622345a583170cae1d5c7cb463983e2274434d89cd0ce200dc01a80390dee196447788a30f9226c431c89b90fe314742ed85508f93150482241f18c921d7c0f889b90a3a19c43a4c8b31f2d0c5616c932a855f00bc18b8eb101ee2e2443f87a112360c547d9429d951a1694550412784420276892834713d5026e9e58a3c81332adc3d48ab8802b370c2d78a9f14a6288419c8b5b002901d61f78075128224fc42c811918d5025e5c68aac80eb2c54917879c80e714443c4947080e3477c9c540518c860fb459f404f9a964ee49614021805e00847ba8046809b00bc01080330fe100be027804d00a201c40398075005e283414e89031056284415789f501ca1f242bc809713d21ab47c488010e91025e15789f5005e283414e80e50f924b341fa948f018215e404d87f513e201c4039804f00ea01340288903012e026404e843308d2223c44b8c3b102a049c09780f506622784a48877926be185467a47c98fea27c44fc8817140a0e9c3e442af9056284415785a913f10abe4158a11005e283415785790b5e27b2400c02f16a22832157c2af005e283433886a911a90abe0178a0d105628440388073009e01d40268051053a240c40089e1069e52443be935f0f5e0aba400c09b0fea27c4353c0f5075a26ba04dc02f141a0a744ec809b01ca27d44f6882b0b5e284204dc6a7005e28341ac809b162e282204dc82b142201c4039804f00ea0134028829d120600bc5068313013627f433d880091ab026c50446a7805e28342c08359105628440388073009e01d40268051053a240c353877d1d8e1a8c3a4480192ae27a2353c29d005e28344fa913f13ba160441587f513e220044f0916d220e440c3d7867113d21a9c50448019dee20ac508838106664c44627911081371fd44f8807100e6013c03a804d00a20a74481809b013a351a3fac07100e6013c03a804d00a2241c0178a0d0fea0d544ee834f13c20b3c1ac89d906620e044ca8871109a0bcc63180c11b1a27b23fac02f141a1fd4400881b859a159c6c048018fea27e414e802f141a27b407285a513e91fd63fa802f141a01c4039804f00ea0134028829d12061eac3d7856d14222824616831326bd1fd60178a0d053a2f944f680e513ea16946f589f88e934d7c157c31314110a763a489f1055e277414e89f9102e0e8489283ad13c10a760178a0d055e277418f8a090d2e2e5c14e8a11013601d4039807100a2013404e804f0b0e160c9e489e926be1aec34087f5121a1cca157c02f141a1a5c40089e1069e33ec110945f1036161c2c187af009633441579120903700bc506880113c21d244f889f924fe205a400c74913e20a74508802f141a02641d68333226621bc4368119171227946c988008e930a74508802f141a1a5c3a489f90ada33ec5cb89e113ba0b3c40d89ed09c6129c4ca85c90f0e281240dc02f141a1d244fc856d19f6278434b8b9713ba0a7450880990b5e27d4620878901d647b43e3c333184d1d2614e8a11005e283434b874919f62e5c4f089dd059e0ccc4ca838110e221342dc86af13d91d26508802f141a159c2dc89ec853b00bc5068697013601d4039807100a20264026804f0f5228243e3829d13f21d244f6878313ca0e9c40b89f110a23714a2d92d726be27a44f089d908061a0419c8fd9207e0f8240bc099013a174c62b8c5c8e9327e40178a0d0d2e138c3ec899313b227c40258f6522822782157c2af0e911f1e0178a0d0136025c04c833106aa0d641a789dd13b227841d682cf07c221c44078859121627c4166934f13d9123e0578ec2834b14f420e800b061100be01789e1034a0eb42474729815e2ec2247c987252900be01789dd034a1d9449487d7262226541b787c7142100be1a3848f005e27e40d287290136026404e8927125223643eb860107c20e8459e85d313e11ca60d28764891f27640d280970132123c4fe92c1018230da247c9d9034a025c04c848f01d6141e626812c891f27641a381a5012e01d4039807100a20264026804f18b2240c3b38927186a04bc0608305034a1d9c49487d706da4c42206c347201d06962068a090676278424789f900ea01cc03880510132013404e804f034a27c42e9860111aa308c39489030ec219c4283472980ea) (q (ReplayFast.packedGroup 6 0x2c4419987c710ba176c0b990b90972228c82288c680cf02944e28077135a019c2c18cfa80cf02944e28077135a26f403389a1069652ac3c1847e80cf01e44d8880b00ee26b405289c5006a019c4a9899c80f301dc88189ac80ef027c05289c500ee138c4ce407780ee1c7404f80bf136a02944e28033006a00e403c85db0ba626e44de92cd291e15e41fa80c102ba11b444b881502560cc405e8bdb0f0248c20aec09f0af201dc338868128ce27044ea826d0d72057203cc0bf136a01dc22e80350072153c45c889300f2268415489bd1c861a0477589c08553027c05291c9138901e601c80bf136a027c05289c5006e37b44d28079137a08ee2bc8cfa80f300e405f89b5006a153c33089411172224c03b845d014a27147218681138233dca0f4077805e02fc4da809f014a27144e68b53137a1ea44ea807900ee00d44a480390ba6153c45a866117da25042de8cc10476270418f85bf1342150c3f1423b8f52275477589a102320fbc3c485a91371027e05f89b5006600e44d8809f133a0aa44e08403047626f43e488b9112611b43409379139908ee4d882a9138202fc4da823b139a1ea42dc89d4847700e411d8a128553027c4ce89b126320aa44e687a90f5e27542dc89bc8553027c4ce82a9273a26f2154c71d014a271404f899d017e4c644da89b1006600e42fd84f7047611a41fa902f0f6a1b5c4e4423b806a5134446409f88ba02fc05289c50236012c04f833104761a245ed90fd0b1a1ebc19f9039134108ee04f89c104760cfc4d0423b9362100c05f89b50a2a02944e2803300720c7c4e6868108da0aa4446409f817e26d44d8809f138208ec28a8033006a0324095880b05530c5c7cb409f817e26d44d88515014a271401980350072100c04f80c913420c7c4e6868108da223418b87c8817f0cd44ce80a5138a02fc01b8033006a50b434b945b13422f744d284a7055226c219ac0a5138a02fc2ba869725e102fe05f8f95017e0cd44de85a5059a26c205fc335137a02fc2b389d50b7226c205fc0bf014a27141e589cd063e268423e930b137111f619a89bd014a271401a85cf08ca33ec4d243cb866a1c743da4335817e27043d787ab0ada27344ea81f18d76057605289c5006a33ec85b89a5129a268205fc15d014a27140f880bf13a907c619a89b9134a07c419883cb1342248c42b8c490b5e444477989b087970d540f843359dd61e044ea81f1066226844918857023226620f8c1f104773bac4d041f1814a27143448be9047626e43c489a9079626744d880c905a207c401b8033006a0cd442a423b814a27145ed856d137a1a245f485a5136107c68ee89a482bb02948ee89c4814b05740f880a5136a08ec23e89c10cee30fc4d6447d814a26d40ae81f1047619c45ee89b1006e00cc01a87750ee60cc42ba899d26764e8c4d289a105530b3c99b423b814a26d40ae81f10c9200dc01c847d0c2a27244e08d150552196437a86f7139a1a6c732823b0e9911f6283928905522704478885f11de22540ae81f1014a26d43088dcb08fa26b2308c331069e248a23ec0a5136a05740f88033007211f2283d289055227044778895014a26d40ae81f1006600e44d08c3f06aa26b423ecbe51da626c2154c15d03e20aa49d189a0855323c442f815d03e20aa449183311b8d0aa60ae81f1267505fe0198035037e141a0aec9d102ba269419d803702ba269401a8bc3194905760ae80a5136a0aa419089bd02fe0e8482043218bda3e320bfc321135a19f43b0891d13922e245e887851371057619089ad0cfa07c401b8033007205744de8761124a224c476846f1c86319432c84ed139a27244e086f50d9e1a7c3a5415d864226b433e80a5136a0aa4085856f1f1a0b242e5801102ba05fc3b183a118210c8605289b50552042c2b988010e2e11f419089c1118607140088f8d0fe2172c3084817869a2f52400c2a9014a3e3c4da47f18ce219e49fc89cc8c2307c473e89c90dea1bdc4e6850b0d3a404a23ec331014a26d408581f10e2e05740e285ef028a184423e855e82bb02944da810b00221fc459e815c8fe3048464b87f0864300e401b8da28553267415489a1068600dc01980350072368c69589c1124a249c44988ed186a0c8409589cd1392032434f86cf136235044d68f3d0cfa4c52154ccdf124e30d41a28037006600d401c8da302563a7c4e041f183e23a544ea41f183e2274401b803917060aa44d089c103e21e343d8818d13911d264d28639875a4412235c9a1006600d410392c11a2e0304095899c864300dc01c867924b50aa60f889d106820aa44de846b139a1eb419089c888d707c44e88037007219e437b8f1d15fd0c860f889d106822754190891f015e1e1c4d4432183e23bea154c1f10bf63a543d941f1814a26d401b803903e227041548321139a0c4c63089d511de23c43d5889510be26f466c89a5059a0d3c4d88dc5142626b2190c2a903e227043d487af137a275405289b5006e00e41908c6511e2217c66c902d22da2692190c0a5136a00d43388677135a33c4952834f133a26940df83ad0f8d0aa60f889c1014a26d401b803913420aa44e687af137a27241908c650cee421c4d643218f52275405289b50c9200dc01a88f111da217c4a187871352330c19089b9205a26949688c84855307c44e0803706261bdc63089d511da) (ReplayFast.packedGroup 6 0xcac194820d13a92806830855a93fb06f40dc89f9a35605aa4fac00d0b8605aa4f8cf65157927b626e949293d311bc1e540e79c4645e44a086611b8627842a580eb01ce485c9fe85a513cb394c55949e195422a7c2d28a8c81cf0d6407349dd86fe4ef24eccde9152925464a88aa493ab0e847a449d186661f3442c87ec939b11ac0b549c9a66621e24e2c27711a927061d680f521f226bc51d49bd92da287446b8a36889b113463049b9866a05aa4dac971155a23bc51c49b18c2a357a1b2cf530bb63f5c55b431595b2025c7518efd1ab64fca019c03306290abe01982ae805f00bc1b246d3805e1b4a4d6c02f1f7926a6019802f24212696019802f23d52686019802f24352676019802f1615266e017906e933300cc01790708df700cc01786fa8f9f00bc01987ce932b00cc0178eb6930f00cc017904e92ef00bc0198b3a92df00bc019912c8dd700bc01986ea92af00bc0199072844b00cc017822492a700bc0198b5e929300cc0178b3684df00bc13743e580660f92491c02f28111136019802f08992436019802f19a90f3e01783ce87f700bc01983fa920f00cc017946291ff00bc0199100808300bc0198040806300bc0198030911700cc017888a91e300cc0179026886b00cc017843491df00cc01794ac91cf00cc0178f60807700bc01d48d7805e00cc68045d1805e17420b3c033005e059a46ac02f24250dc60198370918f00bc01993d88e5700cc39548c1805e3e022eac02f0066175245cc02f25ed22ce0179404914700cc6594897805e469a446c033005e47d242fc0331cad21760178e8c90ab00bc8a5482b806600bc8af4815806600bc984480b806600bc96f4801805e00cc88547ed806600bc3f647f9806600bc7f547f5806600bc97547f38066456223dc02f08f51fc60178b1e8fdf00bc6d747eb806600bc94e47e9805e00cc3fc47e7806600bc94d45d7805e00cc2eb44af805e00cc2574651805e19423f2c02f006623fa3f1c033005e39223e6c02f00663c8a3e5c03320791f260178b788f8f00bc0198f9a871700bc1c54151806600bc0a847c180663a3a3dec03320851eee019802f11cd1ee6019802f1fdd1d260178f828daf00bc4cd4639805e3fe2308c0331d91166e0198e968ae700cc766454f806600bc75d453f805e00cc72f4507805e231a276c0331b39131e019802f1c6911f601987bc88df00cc3e0446b80661eea234c033005e2c221e5c033005e1fca19ac02f00661fba154c033005e1f32134c033005e1fa203fc033005e01fa0f8c02f0f95069e01787ea80bb00bc02e417f805e1f9a0bac02f0fc905ae0178c8c82bb00cc3dc4131805e2cd2096c02f161904ae7b28a14822f339c0d340d994ba258452b88c1005e00cc30a86f724ce25044a188e111d621e46a8890901b21f8416a8ea5164102fe20b84c6817b0cac08b8326816314dc64e8420814b46fc53a409f94ea2b5c5678a5f0c2a38ca03bc02f0066218c16b8b15137e0ecc78990530776135471a807f016220f41344067956e16bc54c403986be0d9c0b58f00806f17b489a403380ce274401989a506762f0c03389d1006600dc4d24033814a2714019941f0dea1a3401c899d24820d3480b89a100ce27441a08765013e247201cc03300ce27441a2803900ee019c4e8891d101634ac2354039806600e42a080a5138a507c37a809f971234f42cd8789135100e603389d1068a02944e282210d1a4dfc03b89b512de275c19189770ab6158c0bf89bc806b2f348a44033938202944e280bd18b22684019899d069a2f8a019c06713a2270404f89ad0d060d043b18927186a24944498077006600d401c846d02560fd47b740bd80ce274404f89ad0d0600cc01a8039017a26741a28769124a249c4498c3508da04ac1fa80c10a7a01da05ec07700ce274401980350072042c4da8761124a2474449831708da11bc05e854f07ea13b44de85cb0af6182c098853e813f02944e282210d32027c22480bf133a0d344f58174817f019c4e88077006600d41a2817f137a1d942bb8927186a3bdc095409f814a271434c8afa80ef019c4e880a5138a00cc01a89b1017e26741a2817f0eca26f4492891d124e224c18b8c35208a04ac04f80c1134204b44d2822125820d1c62c91251382044c03b89ad08962c3c767865b0bda1c3c9c6412d80ce274405f899d068a1d9448e8b1b006f00dc01a8638817f02fc4d8806713a202944e28037006a247458d8317208a49043a4407780ce2744019803900ed02fe4d8806713a202944e280bf139a3f2c4d68079283a1d9433f89c10662019c4e88341201e268205fc06713a202944e28693017e26b43b2876106621a0c4e08341202e268205fc06713a21d9405289c50d26019c4e88341067626844d2822118b24fe4840923c813f00cc01a8fc480f31a6422585731c2501de3418ed280cf01dc4de8067062e02fc05e89b480ef02944e28077135a1a542c193af13aa01e45a989cd013e07c44e0409f80ee26b47a08079817e019c18b90451361019e4058077135a02fc4da80a5138a00dc01a8067134a01e44de809f133a4e9c4d082cf06660c7442e88a3017b00d401c87f4813f00cc01a81bf067204b203cc067134a02944e28077135a1a5405f85fb0b064ebc4ea80791836268203cc02f075a26d4436892f006e00d44a48cd908ca))) (q (ReplayFast.packedGroup 6 0x6dc5598697151e170c2e08975014228ec20490b7144240b42c18a9f1b8629f40258b5b0d0234e43fc8995165e242475c872d03d61bd437f8ff30029028604c9461036e2acc34b930304822adc0978ab11576026458989390fae24bc5c48935109a22ac1c081b715662a3c2e18def14420cfc81285f7014248743dd8a5327022fe47ff83a1133109060db8ab30d2e0264a308abb151e04bc18f937914762884120902d0b062a7c025847321f2294a120c1b715660c7c51d809928c24de43d78697157633ec6148a52836f0264a308abb151e04bc558897506262adc35487af26f233345108a3b019206dc54f902d0efa0d3c45c41b78132518455d812f15620c4c55b87af0d52333451d93790c9215040db8a7d0b06167c3be86b9069e269a0dbc099151e1454a308abb025e2ac41898ab726f228843d786a9199a28ec06486150b8225d4201867716462fe476b86c711560cfc3f54099825e2ac404c8a21276e138c67c8ab30d522adc0db8aaf0f564b220dbc099144233e43548ab709c62acc1ac86ed025e2ac4a538313153e0b3455d409982361bac51d83552772012c1558099063e1a5c8928c55055a234a04cc2ab102a1bac51d83550dda04bc5588ab30c2a19dc0db8a9f0866026442581eb0a7a0fd431988dd11ca2d2c18b889518ca119c10685fd1a3a2d5204ccab3102a1bac51d811b2772012c1aa86ed055606dc54f8099157610cc0978ab10cee18542fd8975079a1aa4a258e23010e401c6b88c0f0e0609021e6c8150dd628ec9dc8f5f036f04bc5588ab3059a06dca298aba85571bac51d93b902360aac3ba885b153d02663af894d01310aae529811b0dd628ec1aa86ed102a1a5c5f48a9f212a0aac55d8783079a0fba155c12f15620c7c55b86810d2e1aec68986f51a9e1e1c33282ab07dd1bae3758ab328b6237c54f87758eea2052375c8df153e1bac55b894d902a04bc55894a714fa440c3ba46eb91be2a7c0978ab10c2a20542fd89750f522aec71188d70702294c73a834f07420ebc37683270cee10cc6b88241841a090437548df902a17ec4ba82cd0ace363455d80c122da22e64778a52902b046c0978ab1155e15e440a87af0f562adc55d86bb06262acc85b8cfb1476294c7498381134e25345a180f11ffe266240ac579025e2ac44ba8c250eee1dcc53e834f06aa19c4354869714a628ec13d8ab3059e2a7c485843311711dd67b28a528ddb1d7c53e8d8518f510269bc8ab70b0e04bc558932d216e1eac9648ab287a33d1c3cf42ab876610a466e41399962081c97d819b009604e4683422b8aea5242097c3d1081232c43768a3b040e04bc02587750337081c3518355049209341559039131632fc115412f8dda28ec97d8207025e066c2c387b50eeb399455a46ed881204bc37693630b0e5182376c409151e0f4453e86a3025e2aec0cd89751442012c575833f0b7223bc5578a530f5e0d3c55b93b1153e370c40a87f50eb20fbc9bb88d322422acc10686f7086619ec80c8c0b1b611026351812f157632b45108409069e52445868be90af228ec54f8aaf070239d489494b488130f44656804b025e2aec2048a3b163e3c6a204ca2114a625d446b8949153d0f460978abb12ea4a9451083d114760cfc2048a531d260b3c47789531bba2baa204c12f15760d3c881894f151e16e455743d1825e0d549dc894f28c104be09786a3040e4c3c55a412f90a204ba153c7a9169904be3d48b4d025e2acc0cd87ab1c462a7c51d8aaf054e138c6e1892b14a63a4c16783331e42354c4a0842910b2237c89842a78d12066c3d58aaf14423d949d98a52825f28ec3af80990dee2a7c0cd87ab1c462abc30f82a714a652441e886ed14420cfc0df88ab101e19842318d85151e2bac5fc812f0b6e3d6c204446391d6198479f43d1854e294c3af80990dee2a7c0cd87ab1c462abc04a8cad14fa2a3c33d84f724d619841e842a78ebe026437b864903361eac7118a9f155e3d947908a211282098c65686611b8627920cdc75f03360c341d6931913822acc15380990dee21449d1879f212a118c51d42a7a632066c55d8b63156e1a6c3ba82a7185328844ba88d711de2a7c5ee8aea96c72aec4e08ab303364c6451083ad0dee1e7c9d1934b1475270698c8a21033643f45b18c29153e3d945578579151e38a455d8355138130a67148b630ada2abc3448bdd151e16e455d42a786aa28ea0efc1db03be0a9a613c3cb1062084a080c1c5020204fa25ec6870979304674c8f628aaf3b446bc8b670d221c342ab4c019b3649f24c7c6e30f311b96372927c9113172c2d18e228e771e1439d445b91120f2a10fc45b0436087c7d680111ad22d1212cc011077a3cac4c780d7030a09641b5498f90063f544c7845697ab0d2c10490ba978b51b47f04bc383f2212a5c6c0870a7104ae518812b14712e0e5118aa114aa03d4a3b4b81924611a25bdc9f114ad2de62288e6296bf037c1a98c0096a342e44d64a09883a282259dc6f5283d2cc603f8b30966f156c88d8fd4966b1bcc674904c96671dcc3d780e289032c5c78d4287850e1202590c21b28e92c7e10390b706aa2e7429a8306962f1a7c586c347202d2c2e10c8da085ff0bfc3224b09974e1c3c6a1801095f706e43fc4a13955a158c5634a119a9e2b72506c6f5283e474a504c6df0c8d28160bc850693ab) (q (ReplayFast.packedGroup 6 0x1e1400c4099945e298455680f5274226ba038c0e30242161c0ae80e30b0e15d48c4812123be2ab4563811b14c2007454e905515162b444c8869700e22b8c34085a515761e241f792010d3638cc04c80f711ba229c46887cb0a6616dc79b87fb13360332038c69702422b7c750842900e1038e071944704910f0e2f981c08493038c530824902422a7407280150a2e00745688ad90c2a41545458991059e0814452883f11d251842d688dd26f24d4457181ef03da24f4216884681c700740908a9d20aa298451780e3078609265248bd704910f0e0908a9d01920b3c102424982422a7407280150a2e00745688ad90c2a29844c88ae31d462fac4a0893f1286251c47088eb10f2426448487d70899038e07190b71491038e5308a2f01c617ec9d08121153a032434b82490b2a1e241f78b3306de2b8c4f98b431ffe1efc0da8998849300740908a9d14c228bc16780c905c20ce49d09055002a3ad428b853317363b0a102c121153a00745688ad901ca185400a85171f6d0486124820502420f0c2b386a916650f0e124820502421aa4a518b328493081412494af158d09261248aad0ace162a124c3c315b200742c5857d0a823bf4090804b040a1aa4124820d0d1d09261a78541017a092c124820b16aa338c800468f87862b6400e8ad10b1615f454586770ba6185456f8d630a3a3e2a2c5c5fb22d90f0ea2d83c289f72f7c19a84fa878708145a9868f02422ccc2b38f54840b0074102858b0d2e0f0c05d827a8be709a4411458b8be615e45568205024228bc00e8697216e33ec5248a6127420b3c2c5885710b231244a0907902be1abc3c388c28be7081434b85f2862b1e1c3c48d4f06291a6e530869707de48044548cdd128210a442c8c088be704843da90c31ea9121e9288f12862b00fc00a426389f2017445042059d4e005400e8ad115c62b6433986151d46081422e857d2206013c53093a117d60b3c6af8941155a21644758c99174631a2102cea7024200746d6856704f645b407141a18afa31ea0adce871602172c2148e050f39048667c86a9276e1ed42718cf90d5219c4952801d06221cec18a4095835e048200ec15b195a00745568a2f012a06840ad857917b60d3c53093a101ea26bc794415b9d4e056c00e8aad153a025434481a1012e41e44a088590cc23d2c214866b1cce083437a820514c24b3c80a935b1491081600e8aad153a025c0ad9079128219847a5842921c202520adc09507424e049d04095812a00740d08adf02b612ec3c28dac82b752948f98095003a2b645568a8b153a03940ad80148343529400e82051eaa28bc0d0918907de47cc4e789470fae2c349e942058342081453090fb27660572102c1a1003a46245638aad012a2a2c18683ad1dd6292467c91df176e01c45cc894108522b6442c90ff0cd5068600e80950d361a245dd8ae2825f22e454e401d803a1a6c5dc9355025e06841a78be902b906865dc8b330ace0572097c01d0d362ee49aa8eeb23ba2ccc2b390ab0f12518200ec12f003a057434491dd25ce06843c4848721550686097801d28c105760729460803b04bc04a83110ada00743448fa3167e07ac5ed833129224bec6ae401d812a0c44517804b0ada04bc54e8ad901ca005428b9491003a29849d08beb094e29241678ec31686250443c8c4906fa21646778c9901da0572097c567025e1ed4848412f8d462fa41a7812f012a0c445f4817d168a005c04781a1185e1dba0bec5ed0bde216c00882b50be504be04a83110096159c09785ed0bde363477190bd002247e422b939b040a087c123412f97d20d3c7fe8429168a03ac5f483310ace29849d0812f1f4645cc36d412f95c602545458ad91d4619ec6d88d290f3d025604a85711dce02545ec857102fa1ed43508cf10662187c4c88a9d04c60d3c1aa8a612742292416780c3025e145c2d885ad11a621b4424907b26ba05fc41481f303ae3532061c0c301c9234e9d08b8917d61e7c56c86f518b505f604a86a1177205f404a85711dcd22565838ad8812b22548c0809504c63d5244acf41012a22541318a2f153a298455693a1090e292475a89f30f12230e1b783ee812b0d3c44a8095145e264c4a78a9d158e3bac524946111731e2496a83ee912b22e444a834f129d225656388950afa0394a2a48959dce039444a48b9a54a3d542c1877b1d464b3a44acf4128c1121e1038697172e40e43218b1f090e04e2423c0c50196273240ad0eb228a24d42ce88788f9f3d742e99221154d1eee1ac947e8f4b083407590188efb0cec52e477594fe4f9455f46ed9ae62ed2375c34d02060caa281c1a7108d13fe40383ca873f11242818494850701241a684ff00de0e7c207824b0432040c965424b84920a0c12544ff882e13fc24b45fd86ea11ca2cfc765123a2e244e78473a25229a2223c765123e2fb42e187cf162110261c18afd12610f363b2891d171236cc48f8bed0b8614545b68c2300822c441d787ce85571eb455d82ab151e00ac55c850b0b0a0d3402486ab1c1e4fe44618143092e071c0e280c107ea0044273844708924f5c6e18ab300de468c20c867513050aae0158ab901d6042c54f8dc3069a1aac7078241085228ec1a0907e84831aac4ef41b78dfa11a2050c787296902665c483170f4a375c7a540159c522aec0978ab104822adc35d809928c2) (ReplayFast.packedGroup 6 0xc460338a5884df007c2bc933d064e09bc188801f0f0a00541b283ef2466046449f8d93154a52bc13d43658f0e0c42193c26f0702007c2bc878d001e0c9c99e92a526ca4dac1d68b430f3e1bdc4c488d712923d4a193c01f0af2003c188826f0f1a4b0c13d8f5308660d949b2834f0ef219c43c280150a3a0e2c6c9926707422b3486a83270c2a1e921c5c015128219844ad436584f61e141d6878d1ea61d7c00a83650a3a119409189d0862309bc00f85790f1a0434588892f1712003c187c60322ee498c1d6836526ca440c13d426f8702007c2bc84bb195a5244616826f03971a8c0e5826c84df21ac8c98a29168645da124c78715a5019e77b88ee803f00640728a9500ce007a09cc3ad0449019e00c8a8f0d4604e403386f70492293c99f9490849300644b682e10f1a0eb44e8879f1b864b9c9a641398d460b8400c87af0ef64de48628bb911b626f4546401f80322a540728a8f070225b43c68a9325de18549bc8a1d003e293c40083ad0b2e128a00fd379143a1ebc30a830d003e160c2b68a79151a370c700867716b63b5c2198e791ace336c15181db184d043e8f08fe9066902a61618dbc805702a418d4019861e0064087878907de1e140868d4f16c100660878019005614a409c4167a71e0ad41b54145a49e461a087c019021e1ebc6cb40c3838a041c0a240518bda4e6200cc0190b5e09ba00cc0510a5216bc00c801480a3014418740739b26287a028c10f0a521e241f780e50d1200ac06187af181a2ee48628e5500a21bd403940518d124534733822f00a1030e294878907de1e140728d4f018624fc495947081870464521402b8a52043c2c1802b0ef64cf49528c1b0b5e00543c480c307de19b4039c073128224fc42c81191472285497f8a308057043c015810f0a52059c061830e82cf14a4087858318360c441f78167147e291451c86bb19fe176c124801482cf043c2c18c1b0622492c1f791bd0716046449f886f021e17ec1ec936b144a33ec35d83a7094e285c7d391451832059c89943d985a21fd419f8027115e25c21c5c98903261fd451543118f120c3e2d7801485cf0b3c1d687f6821f16e4087415382a62064234426f8f0a0052119c3ef02324c7a102c78913fd077e0258f1a821f043c76f8014821f165429489fe812f0eb452a405f803a017c077810f012d04be4f784c109b5025e72580970f5631442b6877f154e1eac982843f18a1025e3d5877f0f52353c1f7809706aa1ddc2b680731282296c16b8a2911062a9a087c0ef003a043c1f7836f05a2025c3d587a9025e21443bf8d4f1a7a250499d884d10b24c04974412f8d46519a087c0ef07de0dbc16883a7003a017c3d587a9021e1e0413d8579002a1dfc3bb8539066203041798849171204866c98aa6821f0fbc3d4877f1a9e1e0400a810f22fa0b4469e89411e8a21e2087c781002a0b441d380970f56043c6c9894128be28a4441886a821f2a9c34b860681df1e0c00e40998ada35142ae85cb01d634a43d340978f564dba02fc01d0b061ab49d7401d80be007404c810f00be03bc04b411fa0922b7a077cac7003a048404c831f149204bca30409980be0074015812102b9025e9528a2e803b017c04b8099003a1ed471e401d80be025c2b88c1b149203bc53082cf01322b1c0908a9d003a2b4456c80e50f46185400a89410a2e21e2077c05f012e15c499e409980be025c2b8933d00be025c2b88c1b1492048454e80c3002a145c00e8ad114c24e841678333112a18547188bea812f048404c8097155a03bc00a89cf136e244c53b40ef955a2b8c4a0866107e203bc37e843915b2017ca2d92a5259d03be00e8ad102422a745568015128216b42d8866107e210a44a1890911c22b8c02f845d132203bc0ba86bf0586047c56c869503be10f4442889d194e1cbc2d284f883bf19841f888ab0242477c02f8a9d003a2b444c88005000e0ff430b81df07c903be00e8ad102422a745568015128222ac2d691df0b6219841f8894312122384571805f08ba221c07786bf023e10f41fe86170a66077e9ca946125a6292208fcae313224b6c1378d2281df2ab400a89410cc2024c07589470fae250c04b812123be2b8c54e801d15a226440b580ef145e081453093a101ee03e43e587f91c6621e40c3838b061e0f6a077c16b11562d6c07787f908d21f2c37f83af10f2077c4788533023e04741f0420580be007456883510b12081467d8ad8840b2b8c96d867313a901c68f0891b08d1017e038805f1d4e00545458121153a0074568945b15b2185433b82051d46518447e83111559081602f8ea702424de4a30405f82422a7475380150a2e01c400e905515162b444c88a2f0096017c52480c90a66229c45688b116962cbc3eb945b15b208149a886150cee0b4c16a81eb03de0b9c1718233041a31846328655085a1c0c23e8907108606d41d882c507b108ce1a7832704860e8403240e38432097202fc07128b601c41a58a8b02422a7475380150a2e007482a8ad115b2185433b8c75195222d4474895b155a017c42591a91f9e0614958820d043a31942148bab28c1017e75380151516048454e8ad900e2007456886770696415428b8615195222d44ad8aad127e51842b68c8517ae08cc751805e80e3048403894610242026600e824880e301c4071801d024215b404c8abb0493)))) (q (q (ReplayFast.packedGroup 6 0x170c18d84a3143e170483f86391f91128e3b2891f059e0324251448595562a3451c848514cd12465278a31142e3f94525439b9c0642ac00c84a7198a492c5de91b10eca247c05785af14750dae248868b18e20dac36c901109ad0dae808841b173a1a2c773857f0afa3e247b8864303d64d9c63886b9098602140608f2b0ae2124406b9173097e31fc444839b191e09841b6836b15ca1bb4524436b8f2224bc5c4879d142235cc498426184c20daa1cdc68b1dce15f420d8b9d26ce130c04290110922035c63f8571097e1e247c48f710afe3cac44483a10f42250442c8c2307364e34a0f91e509f238721cdc44921c20e6a248c68b0836130c3218445092208c489845718d1631c420d84c3010a40442b8806b264e035c3c082b527d915c63458ee70afe106c5ce8c7126ce02147958f891ee21ae425f8c7f0f1622245388cff287913e66b9876489871a2c63886e12022130c22284d781ae0212261c68b0836190c638934122621cdc70442b589be12a2130c2b504c112467c4841b0d1631c424893ed09ae130a192c32513d5136e345844b0226044420893ad07e5133e0fd868d1a9111b6035856311e90b1e0248247058e086c00880d3020106960d285350c8905f649880e12035036630a8c651ef6309a03ac46d142e03640288a5502fa294403a8a5d0f520c7c5308a310b5200543c48a4b23da333a03acb710e3a05f4528805114aa01d452b86bb099e293434085a91a2619b400a44cf8032293c3c680510f6a309203ac019149e036458f8a310e3a11b40288a5502fa1e342d480150cda1e2403a417d80a229540be8a5d0f52298400c8a4f02521e242d48a5282fb014406c86970e3a1f645278019099e2982028c0d908da285c02f8019149e15e45a98f9d216e29741988a3100a2295c58989390fae48740be80bb01b2017c00c8a4f0af242dc518846d142e3e741988b5314ba014452b8b1312721f5c90e892f171229447ff8b2708d2017c06c8019149e15e485b8a31070211b450b8b5314ba014452b8b13126a213481289610ae63e7419889390fae48740be88e10d76136c31a83f52505136e02f80d90032293c2bc90b714620e042368a1716a629740288a57162624d4426902512c215cc52881ed08fa147c43c946f198905f602f838108da285c52e8a57162624d44269025125e2e2447086bb0032293c4b08a4d04f61a0452887b91ffe07b463e846908fa15cc1fc862e80a3036402f8019149e15e485b869716a611b4773804b04da136c41c8051043e0a1c36d90bd02fa2cda26dc0d90d2e017c00c8a4f0af242dc518846d142e3e74198826d0d722c4449c87d7243a24bc5c48935109a3b9c1c08b5314ba29445908fff18fa11a4413861f0af21abc85e853905a60994060943081b3136c06c8a5500be15e4007878d26ca4bec00f8a3081b3136c23684f90ae24ee42be8a3101b209bc53040d994623d045288a590f521e04529895f0b5603622b8c46d142e13e42fd922f037e29342b887a914ba13dc30088d1171245e22b8ca610b523bb400a44f989b611b4166885b09b6159c530846d277209bc51844db949e039400c805f1a0511b626d846d1461136e3a384da88db13e42b8876d09b6160435186a903423e7452b8a5d149a29641f88a5508da298416694a714a115c667c84da89f34edc26dca4f00322dc20ffc1ff0a71133e3c08d0288db187c3c6871d26ca293434086bb0e3a17ec00c8a4f0f1a25843da846d142e06fca16869714621f645888a5117da1752236c01909c6293a21fcae514c250fc51743e387c616cc2d7896d02e90f8e4ba8a8f06af17040ba41f5802a2ae454785c30b8225d43c694610d721e3c36186bb03ea10fc1ab8175156235ec4178aff0cf2247c4928929173623b43eb83e308da28ec103864507ea133c52987c92931133e10383472582030429987571b8619547ee820d235111b657f89290fae2494476891f189219e44b982f1200a0b4c98682130ca910fe0fa8a8f0b8625d42e086c302ea20843ee86bb15621ae400a8ab91bde1a348058a3b087e1d8c4b9891f124a37dc624889321c2133c2fb82f9085229f4022853108d910fe35d8ab10d721a348058a3b002a2ae4342872514fa133c52982cf00c6418c8848c49075621bc21f44cf802a2ae44ba9137079a2a7a0faca8f0b8625d42e086c302fe20a435d8ab10d72005455c81eb03ea1b4c0f982d31e0a4f0c2968b0487c71c8437d818f87b6063c1f144a38b8617046248b9b0a660bd4179904b03ae0e1c84d817e887b15ac21e446592521f5c48e8b890fce05ac0ba879f12de2084a1a444d8e3e133c3c88335070605aa21fc1c107c510f6225869119923e8c088855c867b2884534833d15d20ecc16b9083133110e67348ad887e3007c02f43e5859e3fda1ecc0af049229ba1c5cab30f1229ba06dc0db16810d9633a90b920423422137c01f0f1a0e0400c8d8122da0cc41c5836504de216c3e7426f8032007c1c0838b04de2504426866110b614e4060911105e6296452692e314a109be00f826f1c160fba1c5c0e5143a293c6c7886886cb1e3400f916d07020d943e7826f07de3d043c3810d28e6296a1b2c78d003e1ab43b987b522da360419881290f0e3dc40868f5714b50c9e2a1816a84df1e341ae811922da24fc4e3401f803e15e4193898104de) (q (ReplayFast.packedGroup 6 0x11bc16a8eac80f738ac1d6801515720cec01d876512521f5c48e8b1b1712247c5f685290bf625d42e1879f176e306404e838300f615046da85c10dda11941518f3280f7005455c803b0a520cec3b2891f17da24745c489290fae0eb42e1809d070630645db85fb12ea17040b581751196210c2f2807b0e1502761ee879107b642e41f187bc80772a3c01d801515720d04350403b813a29f400a8ab900761a145478191156205a4529815314762c3496083470d1a038455987691862249448e83af076252d44768b8902de0e3454f8563223905be37b8b270866204c32c861d184d054e0a9847280770eac55b8a8f03222ac400a8ab902d2294c58b8a3b02a629a43c18abb013a29f42cf85fb12ea00ec5108e89069a2a7c0b78db3124a308c44987cd07420ebc6dd8ab30cfa0bbc063c43301430cd481984ae80772adc0c88ab102d2294c58b8a3b002a2ae40a98a690f062aec1c0809d14fa17ec4ba87651262247c4928929014212e462488930fae0ebc1d880c70076141c2e2833515fa09dc4628bdf156a0be44408911024a2acc14bc67d0815031e1c080570376031c6fa829705a6210c41381f2832311cc04e8a7d002a2ae43418a8f0bf625d40a98a3b0baa1d8c49487d7067a06441ba8e2a83230e9c3418763123a2e2460c89cf1a7a24a43eb891f10c630ec1ee83db03221ef414c8335117621041b9816b204242e413390d70c610dce14c86830ec6247c5f6805b058a34442e3433d82a628ec54785d5074e0dcc1ee81bb098505a600a8ab906762a3c2fd816915761e0c53481531476491419e8bc082d344a40b440a1923e24a40508bed0fae42e43c84169802a2ae41d6833b013a29f42fd897514d2054c16b8375147605a43b1891f01422fb44318f1882d3005455c86710d062ac4a19900a8143247c82e8bed24ee141a04ec09d014205a455a8ab115662adc3bf92c882d33e2454740a1951e0284558869d0836180a050c59f151e510455d8293002a2ae404e8ab30bf625d433a8763123e2fb455a81690f221b1c3628507014241720b4c59f151e51042fe8aba813b05a404e822792222ad204ec169151e089c34c82210f0629a40a9809d1475089e00a8ab9156e0dac67e8ab10b3e15dc55d87b105261d8c7d7891f14762fb4357860d0c123444113850114d243d40fc842282d32a3c1b58ab10c92294c37d8691156e05a471546fb951e38ac52980150b3e35e454f8ab912ea3a4c37d891d18462e2458d89a50f3e28ec37a92451442425448591050eb608346ed8cf28df7005457a8ab88ddb0a4c00a8ab9153e25d4a2785c3097d1abe47b8b8c89af0a4c00a8ab90ec605bc26b459f8b96005455c8e2b0526167a354c2a90e091a862ea8a3a8c0b1d34302874e8d370a4c7154695867625ea112c381044a0b3c845468f98f21fa2344cf13210603b4096466d859e414a303c1dd0429180e79e8ab489f31b140ba43ab9282308c27c435d9af22d9c36d85ef1e990cf65348b1b1712005455c833d05ae414a149c29306ba0eac2ea8a8e8be72fcc5c645d5802a2ae41a284c3a48a2882226cfa7066a23021d5c52906ba0a4c198801515720eac5588207060e030419d834514a628847ee8dc3202e19c48d183f5240e2ad21d5c01515720eac00a8ab9089a046c149835d0a5217ec1988015157225d47ee8dc309862adc1208a7d08061a0c3b091ef123e24942e08bed112600340ba889e8b1744941928c5886bb27fc00a8ab906ba113619d8a5286bb113453e801515720d7455b8fcb123e2fb41d5829306622d7c80e8df115610d76149844d14fa005455c8b1715621a0c55a835d29311136149801515724adc1d5c34514410d7600a8aaf157225d43b0891f124a24745f688ed171216fc48b8ab520ca244455982d98c2a31e44ab4293947600541a08ab882df005455c816f0eca005455c834106760d1451d8a531442081c06d92c082df005468d8ab882d3005455c867f0d76473c492890902d20a4c7df84b102dd0a4e00a8ab9239e247458d891f18760cec5b282d9209905a637e816882df25d400a8ab90cfe473c48f8bed0d762c443c88383067605e44928909123a2c6c0b79059187605d441788d5168e085418c83c907561cb4226873282df005455c867f239e247c5f68c3b0d7625d43ac82cf0f2218c49468179070623520b4c015157219fc8e7891d16362e2448f8c3b12ea0cec18686bb02d20e141c18fff1d262edc149835d0eb218c494685d702dd0d7619d831907760b6e84783ca85272d9416c831882df005455c8af9123e30ec13a86bb0cfe25d43ac81d505b618bc478928d140905a648f8bed1a1d054e1ae94b506de005455c83410b1624a43eb83dd05a2247c62482f302de41ec649886306be4eec8b840ab86de0b44438886f109a218c179835f22e20a7c0cb80ab02d2054a0c5c36f05a20d044a0893f128e213443187d705e60d7c8b883dd20f60f6c0b78293031602ac60f458b802a2ffc55c458990820b122c3c015157219d44888ab28afb25d44e245718c3a11ba27cc0150eca2ae226bc6751561130e00a8ab90cfe2a7c2e185c112ea130c0b5801515721d8448e8b891ffe36cc43f83348987005455c8761123e2fb400640cd8a6647bc06644bf8eca24745b685c11371128e1678765123a2c6c5c49053123e31245f688a51efa) (ReplayFast.packedGroup 6 0x18c83d82251686083c3f681f300ce07d4778403380660f8c3c3810d1e8208ec01983e30f0e04343a3800903bd00ce00c8787152e1e1c565823b00ea0eb4098893f0f0e2fb45888033148615e497d4033847601d41d68131127e2fb458880330476005c51e8cad025500ce11d80170f0e01d45538ac11eca00ca098c019001208ec00b878722ee2a5c8c38acb09761f3a019c747145100b6019817e802f04c4004801708ca00b42b3823b03ae28f460d90d110b5075e23282cd003a075c00b878702be12320ebc13108ca1e1c2b3925e82631194166801d0ace0024098891904dd04c623282cd003a002400b802d0f0e057c261402d859a00742b3800f04f6117400f804e802f1e0c22385671dc600b47a08567001208ec65685371fc22f1400b402d8ace00b48b98538805b159c0048b450aba13947a0845680131e1c2328009163e00b400a8783003a42dc2bc8567063e138c11d80750b522a8451180f5062900263c18131017611942b3869709c61e1c11d804b00122d4c13d8839043e09b426880b9850e1bba004c4650d2e2f742b3823b0f6a02e44668ba7102214dc00484152816061c10d81fb228645320c3c0d702a904c634b84650f0e04c43b9857903ae00b40c341d788ca1a5c09887730af21f3c2718787047601d455384a7230e250442c8661170604ac167904d041a44c42148df302cf1e2400a41318f061194271823b094e1a5c3c38075026215e45a98d4f0f1214444a0885902ce0dac136804b264e4474143820d209a0b3c51c8a15075a3cca0b3c23b02621e1c2328b531a9e1e24288893f17da1e0c00e810d0f220db44a0866110b200542bc84e3094e1a5c03a85390a6e030479589b50a3a176c0eb8da902ce0fb433284d726f9075e047808d0572349c214820d0aa2413407a933482cf1a5c0eb809102cd075e2328b530d2e1e1c11d8d2700220f1c10d939704c201b421041318f1204c40c3c23b00ea11942718783003a1e1c00a810d08e6075c10689350cc21f3c34b94870a3a19ac21481870aa1075e3c3823b00ea007400a810d08e624d425381d7002a0a762d48a3c83af21645b58187891a48645504131802a1194271823b00ea1a5c3c38131119a0ad40c3820d03ae2a843538a2283af129c09582cf1669061e1b58d7f21c61cd469041318f061ed2067ca37066649644ee802b1c2e033c3fe80fc81cf01d45db89470fae250442c884d075a04c451e8b832722020c19980e706b208340f583db0d2e27ea098c015053a01d46e18bb71282198442c854b01ee03e43af8123128e1f5c42685a5146e0b3c0418333030e336409881d7052a10d2098c649002a04c4742893f22f104c67118dc300ea039c8bc84a71282203c42c86610ed645ec4f0904d0a963b5c09844d789d21374305423b8f1208ec07744c3891a128211dc787047512be2d48ac0847708ec560848d8b520052239c5a90f220e0451e423b88e608ec2324473803e11cc43a84650af20d2c24690bd222e038488e448d80da2f52239d03708ca15e43c6861f0f0e0434a2d801f22fa0d3c00787791a9619c41878b89047d11963c18447803a0f8e00c8dbe87ab25f43398b7c879b008c01282f88757169454b436387de29d2149c34120ad0a3e165828e81ff0dfc651902501fd02b62de85d6805702b40154015802a11ca133c3a70f7a0f5440c817504ce0d8a03bcc1905ae01dc00184c6802b00547154021874e2ebc82389ce802b0e9c00a8ab900422abc1498375208e304a1c6c7570c4a468a066c17f11e21ffc066437381be1c5219ec6bd0d7e06f44fe83cf06ce076423542b184ee247c624891d1d5a05ac42a861503da166c41f42ab85aa11ba0fac8a3104907961a08763123e312402b837f1d5a032c5da875b05a60b548d1840307ee11ac41281f28323100c4d49215234603144d0847a82df0f2c16f846e80f724745c4892511da05ba010c69b004100ee8f780cb0c5a23fa010ce2b0bfa005455c8765123e2fb4010803b0a5207d43c84021956a00845588e2b156e05a4559807b126a308c26b407b956e01ec5298021156205a455986cf1c560a4c00a803b0a52167c2fd8ab912ea170c4278a3b07020f345888a9f0b8226b413b81910cfa29f4285856b0c120aac5758bb483232c4413983810ec6247c492891d125231244768b890fae3df4877818f18f2111a0b4c6cf0e0e35fc25e82b10f0e07947544021956e38ac149801500f6294c55c803b12ea1d9448f8925123a2fb44768b890b860084006887f032205a2113c10d21d506466d98956804301ec5298ab7004205a61138ab280432a7c0c8803b00f6294c00a8ab902d228ec294859f0c2a0cf4214802114fa43640f58561068e3f3a010c615002a2ae433a8a9f03222884715803b0b820a4c3b2891f17da170c4938c35123a2e2449288ed12ea117400689f518f243bc010433d8c2a005455c8675153e06445108e2b007617041498765123e2fb42e18927186a24745c4892511da05a44ba8da31ef60cf400689f518f200863f383350f4200848c7433d802a2ae41498765123e30ec86c8c8103a215f20c8c07b14a6167c7c641699c560e0430f8ab70526005403d8a53157200ec4ba87651262247c2e185c10d8e123461d8c4902d6161c8118ee90b3641a416a88f102a717c48d1409d92d614cc25a83fd02d6))) (q (q (ReplayFast.packedGroup 6 0x241f7801f002e00f451b80af074e21bc49f94291e76273c62e85cb0f9e3b742ba82e6807b00f4a2d803d09c600243d4801d0252057201ec0090f52007400f8017007a24640798075198a129c0ae85670b9209bc595415d803e005c007800907de1f3c07d812a81e7003c00f8009003a492c1f7801722da440c2b387cf02ba25745208a15146a28e48e083a7173210cc49f85a90eb6148466e8bed10c603cc2df8f1906c216f44fc415d801208ca01ec7a9001e057200fc16d003e005c01e80e50756005201ec747003e06841aa803d02be017c08c415f807a1ea45eb902d003900f60d0804b02da007c00483ef039600f43d4801d0902043467f403d82da007c00481cb2406251446c89410cc2068400b800f1a9e057c00a819b007a2a0c5408a7b141e06f201ecaa712b600f20cdc3550342012c3518d350335057e1aa8ee102bd072e00787ce837b45f42e9851d1ac906860de8131034106f600793b926ad06860b693b9152d04660728015002e003c00483ef0b9e169450e8a99074e06fc17d811882db1dfc0b641958dee3b2c4a0894508c62364663416d803a005c099c5a900c504760de8afa813316944ec401f81320a9c04c87a91cd6007c96b80990f02005400f9087023a005c007800907de516c03a8b150b9e251446c8119037e169450e411d81320b3400f4117867206fc5db8941128a251c42c88d90fae420c3008f3105823c342788b80803f007c72c80988173007400c800f1c05007e04c8541003e045c05c8dc3002e174c00483ef023a04cc50e918d00ea0d2c23f4133817204c600a85a5002d04762a0801f001e045c2c690b6822f007c0078541274e1ea40c980b91b86005400b85d300120fbc3af811700ea47b44e78e33011226bc4a0893f128a0fa4214812301ee03e442c886311b2046434b866b041a36643bf82b909920f4c2d382d71b720d7c0f0846f0fc609441e541198c0216940f141178f521dfc05c80151a9e520401f40b98f02026600794aa803f0c7c58f8809003e1dfc00a80170b52007200fc4e328b6002400b85d300ea00541f78ce11451005e0078017003e017c54880191c5a007202fc00f1035007e00f811b06aa0024007801700be00741668dd510921ea45618a3d069e471c03a405f801e0d3c00b800900322a44094800f00120fbc1aa8a3d015e21bc42b834f00ea0cc404c8abd003e2b0c35d8c9500be116204cc017001e00241f788510d46007400c8a910ace2fa4a488b97066201d4a099205091e28f202fc11d195d005e00f811b001e00241f7805f01321ea400e80190f9e2a4400b81a10172012c2408a3d01f7273c077c0af127d005e04c87a9003a003c550800907de0d3c1aa80170f7502e60078abd01321ea400e801915221f3c00483ef06ea2a8402f8abf12f2068453f8433074e373c4e780890d8a1b1c4a0893f0a0e1984431816d1fea31ba04cc099069e017c00780b909421ed46e340b99e4e017c00483ef001e0e9c8d9894111d6213404c834f15862afc550801f0236432453f86ad22064af46ea89af01d62d541068c61157a2e1c10387968133017c0078aa1003e046c004941328fe21644a091b280bf003c00483ef00be00743e789cf127e02bca558a3c80bf003c550800907de0e9c00f811b0efe1e044d9801512822164a3f834f165226ba028cd931e4d007e00f800f1446007400c8a910b0240d200fce2d001f017c00c800907de1d7c00f83a706ea014451b800f063e3bac85b8a99152615b435d8b611b9e28443c28e00801f017c00c80e5152a0054007856d0b062a3404c8a78801f017c00c878d001e4bec977405180be006400f896d07e2014424f8a1c80a3017c00483ef023221bc42b869706ea0e9c08d833f07b60f7415f80b900a233eca4f8cd081730cfc789811d11dd007e311801e813310cc044401f8af200241f7805f017203bc00f94910d4632b403a91ed198a129c07d85c91bb20afc773804b013220e410f8195048d026605c80ef00be00241f78579003e524466291ed00ea32b425380fb1d8604640e58a42803f02e407785790012007ca2d8f9d09c61a5c03a91ed198a0cc407d827b0896316c37a809881f7017c004924b0f1a0fbc4b88a39143e26d408c880b023a3492077c57900be1e3485b93b925f609ec7a940b98af202e497d80fb00120fbc02f857901724bec85b93b9002a0e9c6c9893f17da2504330878d258602244ad917f1a222b2205cc57900be00241f780b9003e516c7ce84e300ea47b4662833101f603ba05cc57900be00241f79491195a01d48f68cc5094e02e4077c0151b26250449f885902322cb450a40b98af2524403a8cad0d46017c3c692cd1f12107402587851a9e33ac10680b904d9018e3c28014803f017c3c6801f1a95013e5f285670a7242c4099885a802f28f405788568013119400487a9003a005c019c7872369005e311800980c600cc30f8009002e1e1c6a780ef00be1e0c00f830f1ea6045c02740ef8f0e005c553803300c6187c3c3815f026219cc07780150012362411d801700ea14743c1801d0f9e075c9dc823f062e1d1c71d41d78a3a11cc4e489348263005c11d807515522b0c7b28ebc81df00cc30f80678f0e1e0c8dc406380120922019c0ef047601d41d681311282251c42688590fae0f8c0198875059e0ccc1c0901516d2) (ReplayFast.packedGroup 6 0x59c51942fb8d561a946a542e79f1a19a410e82a6859b0ed451a42b594920d040b642a782160d34195405fa3a6017c565429d8cf2195214acae319a605b2004c009087d09ee004848484df00248b1426d801245d2052c009014909860048592813f002404f41478012051a128c009282d08fe00494148477002493742338012109a115c0090b41087e00484ea83eb00248e241e380123bd20f0c0091cb9077e00487b083af002456241cb801226320dec0090f6d0686004835a8337002452f419580122b820c9c0090f6505b60048ae482bf0024544415d801216420adc0091555052e0048a9a828300245234131801228b2095c00915ad04a60048ace82470024573411980122b1457280090b722a6a08bc82d12360cd207bc78706c503ce14e8a4881cf1d9465b8341147d03964968a4c819f188480240bb944e32dc51240b995ea295c65b8a5881331aac9fa40898d5601242c290ca80eb0024878943b14bd0196086847280bf2dbc569404f821a24c2021c3f50da100f60049450803f448c8aa401d80122b7200cc765002f0d0495c400f80121ec4097400980be01d400c800907de005c0078871128232542ff89ce801f013c00787cf009e00f40328aa900be01d400c8333003e00246628859209a08341f78f1301d600741b7884d1b0607b40f781eb07460bcc01580c1079a224400b800f137e2dd44a38b4306b21f5c75789dd192a0f6c14a8f6b09da06cc15f92a5100a04f41228a7b07f6010c338847080cb006400e805f00ea0ccc00483ef06de21346c181ed0746216400f8cc505e600ac82683cd002e013c2e98129115224fc4a387d713ba019405c852910be147c30b8e2480cb017c03a8019066600241f783a3002e00f41b788a9128e1f5c1ed82bf192a06cc4268d8310b2007c662904d0ba6083478980eb03d60bcc060804f001e0d640a082450b021a5c07280e6803b007402f8075002e00f400c833300120fbc1b783a3009e007c662800f15462b348b4897d13e222a42438ced144a250449f894701f203dc33088630fae0d7c14a81d9254a2a0421a86f708c5007602f807500120fbc03289bf003a2502032c04f0395007602f807500320ccc00f8009198a2164826820d109a00741f7836f0746013c00789bf16ea251c04c87d700c9007602f8075002e0064199800907de0dbc1d1801f198a1d7c2e988a9090e250449f8947024603e407b8ced10c602bc3eb829506be00740ec8781002a14743308088817322a44a387d706660dbc14a89410cc2121c07b80f90746057428a808881331a8c00483ef06b209140f58d828033017c03a801f002e026496e80b9147e32b451b8019003a1e04079409980be01d400f804f1472003c04d8009198a005c04c8a3f238204ac6768941195a4a941068661146e439c7a5936d148102e602f8075003e013c51c800f013600f4522801700124b749528a3509ee1a048e094a71282250c4a28a411122242446c84e30c0228dc1eb84030b6e1afc84f409980be01d400f804f1472003c04d803d148a257400483ef0746331400b812b238233b424392a5128224fc4a1894501ee28d433088631212236427b94a70d023dcc79b86011482138c51b85a528ae16dc19e88c68113225c21a404f8112013c05d864901ca214405c408980120fbc02780bb0c92039400a805f00ea022400f8cc5007a005c08c85cf0326271c37b8941127e4b9c470885911d6218c74286710132195443c8653241e39cc69b843116fa1fba05dc04f001e02ec072876a817700241f7800f002e007c02f8075198a022402791ed0176007496b803d1bfe129c06788510b4a202400a40cf946e25b453c9429143a0dbc43981bf022e40245a188d909de02ac69e40bb80be01d400483ef23da013c2a0801f198a005c00c924b146e25b419980af11ce215c437893f0776033a027c08900be00f400780bb0c920b343da804e817700f400f800f0176290434b87d88177017c03a833300120fbc1d18567003e3314166848f00390226044803d001e1ab43ec408980be0024007801f268a02ec0728089073621447604089807a0024007801f1bfe017c1f791ed198a005c07280150b9e2ddc4a387d71c9a50a437b86150a2e34fa02fc05f002e14a4a2d814a80bf04c402f945b1529017e09880890012516c919815b06a2017a0adc01f1482003c00483ef234221bc05782cd003904c61a78089003e192401e801700120fbc02f8a99146e039437b801520122874115857502b62a4a044c08928b604c4072800f1c6e5182098c08928b60394098415d9db62a320a5c0e501e7169400a4089807a007c00b800f2206516c04480f31472291404d8a350cf613dc76a8fb081e700f400f801700120fbc0798ebd252e2aa4094c3a71ce903ce00483ef05a20224a2d9103007a005c00780f3276e33e465686710f6a1e0400a8e21139e25044a188e10cc223ac48483d50252259c92389b1150104a637b8a7b12a22a8c4dd8b7f1d4a05340a5898681e70224a2d910301e63c9c00483ef007a005c2e781952012286a044d45b007a007c56a8a4122060224a2d800907de005c5528a272466333a044c03d002e003c00483ef276e138c6568981230a2a945418ac909ee1ed41d389cf0f02250c4a280151212236404485a70b56451c2178986807b003c3d4801d0032)) (q (ReplayFast.packedGroup 6 0x73c17085290b020e8419480eb033e3c9a191cdbb17c61a641914581868a288c50f8a2518e608c62e9867522dd067e1a28a19143e0e9c4d7413d82ba0ab42f940df86560e8c0a483310856037c38c81f90a7a104c08194b1033e04f411886ea874749143bf833886570cc4005830506060384101806e847b1d2c11e8750855b086405e4243843231dc195824303560ab41e24149866201d48a785810b0e066c0ad836302920e8c4d78f268b0f01d4922914f066216042bfd2b70afe03920a4c0eb00ea453c92283310b024adc2bf80e5066201d42c09245229e075c0ad8363203e2e2c0a440e581ca0cec48e8a5114aa292c5c4901e8b0709b419d922e82930cc403a8581248a453c95b80df0afe03940cd826d176e24fc4318363060a0db40058db9029214f4209830703f252c22c0c3912039039619d80e514ad15fe5af80748afb06ec3fc45798b9e39f22bacffb154d0a1e0708f670d1a2e7420e841500de021c10d828687a3526c2ac424584860914355804a8773018c00e421187721c0c10883d08adb114c33245678afe14da2a8cdcd0aa2186c23745519b9a19543298211120d14062b785008a9702bc29041fb83f6086c12e44d38ade19a42698a008a430d8c28fc7870039144e0318a108a23059c1b141b78dfe06da280c6690df113fe31786370c3209d41fd44f18a2e018a276c787146513ae02486a50a02161470c860a89c7364c03144dd8d8205d2269c56f1f45116e33c86f721662bca0e6c51d136e246c88684d31db2116a042c01d09ba021420d86a50c8607ac57880c106d63dc47c48a430eca247c48e8c4917120bd41689263039a489a26ec36b1ee23c44352841b15e23e2400e8a4309b20d0c5138a2b1446174c68544d982b60d0c50f44d782da2b6457182b518411346a0f938d13ad12ce0438e411c4e095488e4423a1c21a348c8863e84b33e347c485630db60b2477185591b52115c282860a840312042f686690bde3e242b186db0a6e3b8c64384b323f2088c24f84230402096225dc5ed050911de28586ab0e950a163d687990ac61b6c29b81850352321c17b850b08ee0a120d4c6db030a158c3d6855d23fe12ec7ea4015893e121c166801516ae06a41974443811e044c2f7856108861832114c5630aae14dc16480110e1e130c58482291e5e44bc0588fb5056e369a264c5db24d5114697987f287e711441f944c38d0e2c2224ac49509ce432a25dcc9d001512d610383088967305c9218e888957088469344a9882a18fa130c5cb04c111260a088fb043d0b1e51581bf158506e6556816d12b22a7208ec4f7171e047479a81b9066a0f3c65d411d89ee18042d3811c85171cb4259873083ef04dc22480490a163eec16582c7051607dc3a780d302021c3a253c68328310ade64b82b71679000e32b8f7b184e000c45944758cd23e3202ac05508e912963ac904a864b145c84240538d0a014a191c323064912862ca85f8893f16543c5448f8b2a12a2246c5950949058e2ca84aa82b316540b1401582b20052243c5eb002912162f480148903179c00a447f8e3a048a23ac4b5134111ce1d689d0866f0cdc3364465a07625da13dc02711fd02460488c3c83cb4a9c13d405380a60792141c57f0505118e19f921c88b31364289444786822c62221c3ed08e910fe9478128886b194409c42f78aee0bda218c69f281510be0118846800300044ce41a3835e068a120c3490481109e01388f087f7009446a41618cd205821cfc691073d0cce199911087e3009436943ef8aca110a1f1c81721bd0f7e34686b287af1aac9fc43d58f86072a1e9c77d03290f1e13b8fcc87571174943439b963a066a1afc7d503950d6e5a7814a86b34fac0a04355a81a075a1a8caf702550d3e9e3816c867b4afc00e4339a1da0072196caed02950a9e5778140818701242c280c3054d0bee38788fa854f0884024834e81370d0404d424b80921a641254095a082025415342cd8b46005204dc26f06620d1450a833d1472026c19c82cd065a28d4024834f05f62bda1a7c69917c6092c9ac9484865b0cf451c833906590cf61a28a15147a09bc7c7826f146a0d1450a904104de0cc41a28a1502162f8c57b83a1076a24745c48a4317a2018a196ca3d04de0cc42a0809b059a0cb4520833d123a24b47e58a3f148a0d2e387941e867b2e24137833129061e82196c3b51b6e24740758b89188e0cb219cc541013609bc106822115ee0ce451a867d08661d84492891d11da498219cc26f04422bdc1a28a150a82026c17dc2fb1a162912166c26f06820d1450a810706620cb419c8af7068209bc1df91c11282308c1668af706820d1450a82fb15e6291219cc26f06820d1450a810706622f8a05ac67d076a10cc48e83171f0a02d4380870309fd0bee72582fb04de21d45198f0923820e9c00a85cb1b26330c51c8f8d14790bee52182b504de1aac9fc8af712820bec6118a3d01ce1b3c6a0831f8b7228da125c2211d66092c6198dba85f70c7c1378345142a2bdc1988941127e251c6118bed0fae0ed451a80490b0a030c7858501068a28542c2804914860ad417d8e190f0e28cc92583a721d61ae4304860b03be06cc3a782bf07bd0c7e1378345142a2bdc198831f1282308c1da8a350092161417d80c313da3c2a18fc6f504de0d1450a82e714720c5669e89b7061f) (ReplayFast.packedGroup 6 0x115c8fc8793003a07fc00b923e83ff19c46ca41e980a21b6c0358563059236a4005853701821e0c0f4840f04fe172c0ff801704aa04442a98123049509fe9c9855884ab2d9c2ad81230b96092e3b18b8b1d9507a6005806b00a21b6c2b182c91b521e0c29b80c10a7a182c2e581e903ff05040988363067e0b441b783a7182a0bca0f4c2510016005c3bf855482430d34125405180d604842bb800b1f1214e429b840f0f0607a41b1814102b60b441b783a700a203740698049069a0bdc10c893306f101460a080c102620cfc1798849171201420f4c78300163c9c3bf815982b2104a090c1e1024201ac3c180190af6527488c81ff0a6e034c06e863b083a086488e81e904aa49241e281c51b4900663c18f270016006448e8b8904731dfc20941599282308ca1141218f063c9c3bf81211282104a090c251179101ae005806b0af604840ac87ad0f0651042858613038e071461c927d0ace0e5c6c8827f0512103c88c92690ea2034c4f181e882b31dfc03582391ed20484060815884731dfc00e877f001609bc3c18f2703cf2ebc20941218efe0074090806b00161dfc2bd8a430a721e0c0058cc50f5a09bc06080dd187249f41b68d9110760bcc33888490e9a2e24905412183c21dfc035857b0f0647b400581211d023da4060826f03ce07fc20e8671127615ec4e391770b9600dc28793730ab5079e662826f04a2290c9488a7082431dfc09041459d1652ca090c06b0af60514005826f03fe19c40904145801609bc12881218ec624745c481451e4d01ae035857702421eb40cfc50b2006184c0c085388243078403581210db603043bf8159801609bc5218783198a47b45388159128221347414159a30e45448bb41218efe3c9c19593cc80d701ac3bf878302b2048402f8f2682b31eb400586db0ac632740ac86dd0f320614976900310062e4428289f682b3158c29b87ad01620fb499c4121a3da002c1378765123a2e240908f2680d707843bf8f2700d605642b1853700161b6c02581a10f0647b429e8e471b523d34305855d0cd217b44fb81e7236e24745c4819e83cf19c499893c0833f158c8bb9187006e172c59b4159801609bc195876480d73c9c005825100d61b6c060800b148609bc3c18a71198a4a42035c26f0745017e0cd813106c633940ad400b80d6078402f800b229e05640cf8765123a0c5c5c4834907223c9c11c83a1035e173c60389cf14cd06be1d38a6a833f017c1c891ed001607848a7815900d6037c7934159a48a002a039c1d507f5002e02f8f270efe01ac00581e10eca24745c48391039d002e02f839507260bdc0cf805f00160e441b681e100d601cc3bf87ad1e4e1b8c2848c9d0ac61d9448e89290fae05645c483a70756299a0acc3db07ba0afc0d987550ea2183c27484a10e3606bc0d6865e80e705640f380728447287ca158a1883fb0e9c53941e780be0e443bf91f082b3017c005815904a2067c1ca839103c201ac2b1877f0a6e0b2426081c90ae901ce02f800b02b20944256836d03c201ac3b4891d124e24a45c48c350fae45ec79381a500e631b40dac3db07ba06d42be41a59b262aa20cfc77f034a017c1c891ed00160db40f0806b03ce067c3d686e30a124f3448e892917121f5c1ed82bf179a1d420f3c39507260bda0cfc05f033e1b6c2b185370f2a04ba0cfc05f02b20e440f0806b1e4e094424e405f8efe0dcc02f40df975e082202fc0df00be3e640f0806b1e4e1e0c93c819e837b2ebc0a4c9b70f3a173c550405f81be03840a48fed00de4a7c070822301be05247b68fed00de159435781fd08420784035930700be30e435582cb051e079c12a8247090611e43a78fd30ab1017e0de87990502017c10681e88447038406f81491fda01bc2b286af03fa1e0c1ae82c90a7600441118f2c86bb30040f080df1f120d748f681230ad245da210d0af28ca06f20a4c1490f0607840358f270eca24745c492032452082217fcb7b1545052606f85770d5e3e240a480df01c20bdc37281e10f063c9c209894110b2308c55382ff0a3a176c6ac85f487e70fcc247808f09c235aa06fc77f03c201ac3b28f270f06037c48e8b89039f52a490140df89661e0c0e7871903c201ac06f86db0ac6108407082c90a6e072429e85758c16172c2aaca711276273a29ec4c108b112ce3c181e100d612cc5d789b28967073c793878303c201ac06f8421093b1da448e8b89082510863388b0d04a1104e55383aba3e2364a0e7c1cf0f0647b479381e100d615d21d1c2510ed20cae48e8b8902890bfe95d8a72847324745c4820997a2364c55041cf83c2453c0d286db0ac6300429b81cf04a21e0c99c83ed084213047238f630b96296c4e591ce839f158c29b86db01c23004771911d17e2391420e82090606116411c8e47096630420d2c1e100d61e0c793819f8eca24745c491ed17a22b020acc00b07221b9c20e82ff0a7905260fc9224827b17cc03740dfa4fa30e4070927880d7078406f832b074605241988783027a3fb40258f2700d605641d583a1048617cc0cf86e7040e06920cfc331039e067a121c1f904850eae194911f0226004463b85f3010e14d42aa849c839f19c4a2483aa833f0d148698a2282b30d1450d406b80d62f0c29e84130222268ca5891d902b104f6198814903c2037c1d1832b027a0c8c206845d00d6))))) (q (q (q (ReplayFast.packedGroup 6 0x39e3d686dd1a623c9c3c189d31722041c17d8765123a2e243cc839505120e5c47d81830dea34f44db844314cd02ee3c18f2703ce002c05d8a9703d2039c1b843a5954a289c1b2c3d708e9039e28b917d01ce247c7128a7083d3145c8be9069101a290a05dc7831e4e079c13f812f0f5a002c54b80bb03d250041a383e30a1615ac16489e70c2507a68be8761123e24744948c3b17121f5c90191e10b9617747c68acb23e22b4c19c928d06ca43bc2d893608177104c4a08c2319be1d84a0082410175039e3b280e706a1079e13f812f00161e0c79381e7074a10f454b9241002e1d9448f8c4903d229b451f8a2506de319a0f4c51703d20e9c3b2891d17121e7c37a88fa83d344f451941e784fe0e94793878303ce0cc400b8341018607a21d2c12f04fe1a4c09341078662005c5f1810705f509fe3bf801d0efe09fa14dcb891636478414d427f825e0e9413f86dd0f060eac3b2891f18921a7c3208a711cfe290a1d5c12f13a60e9652d833b075645f43c1800b1e4e1d941d2891e87571e0c8f683ab025d0ef61dd829a87573c9c0058a5b0e3a0cec3b2833b0c92247c48e8b89163647841d2875905350e9654b8517284e22921cacda7131d0dc66bb8a3e8537414c3f2427f93a609ba0dac33b149a1a0c52b412f8efe007414d8783025e09fc0da840d0efe067c1d1839506e10e8e00b810b1f1a1c5c04a439595b647c46184371a4660d44158435d952a29048318a2685371dfc3c191ed025e09fc30f81b503c20d741378cc523a61e7c4a0893f109a308c4318763054e2b6c6188a5914de33ac649836f05350d760da827f025e07843c191ed27aa01d4158d1d3175907862b5868b06b9059682083bd08e904be0da827f02ca1e0c097877f003a0784206834123a60a9c5e9923a83c30cc43459448825f1dfc097801c83bb19e4158416584fe06d40b2826f27aa01d20b2c1e10efe09fc0da8783175e104ca38800b23da2a5c56d8c3123a61bf437f83950d1626145538a5b14e21ba428a876501f20b5c63f891f123a24a40db883f02ca218c58d87d7103220dc1b88f131b3200e402d81dd04a50e5654b86fd0dfe290c5538a5b28421d9407c891d07962c6c418860719b10e4e19f82e702610e461738016851f0a3c1c887130cd10e4614787c518550a3e2258f2f051d0de62b5867102460d762258f92865716b4365432183822bf215dc3e119220f7210fc33f043e04840984229851608a2158c765124a23b43f0891d17122554484891f18922e6c28a887f1ffe11a41e5815120d23ab430e872b08fa3e1c25c82b0850b076c10940d995f2247c6248c3b066a309c5b280d912c509fe3bf81b50f060a1413f801c8557112c9df828f8cd22c3a13fcacb0ad60a3c33881230cfe3e8c2258b0f0aa609fc539855d0b9604444bd8a5c851f29c48f88761123a2e244e791770b962c3a142c01d0f062b6c9f78761123a2e242098f2685030ff44f4427f86620f4c1a280c3145509ee28a88ab109a21e4167819b024204c4064833f17f218ac13d409d8cfe1d8448f8c3b1892111c48e8b891736145437f86fd1dd236cc0db83cb066a027406580c508c906d63bf81b484c72e2458d8c191ffe478416d8cd884ab30ec5cd88a5122a2d22125c33b1b3108e6201851518fa47bc19a83cf0e5508a61318730841717ec4cc40f98bc603e47e441ff8632358445241cf8ae606da0dac5fb00161e0c00e8a8515b629c454b91f11f9624745c4879f22ee073c506801d1f9624745c48c191ffe1e7c49487d716362494449891f0d0a45bc4c2833d14b63c4c16b83bb08d2082c0ff807707fe248c0da420ba0be15147cf8370839f00747e5891d17123ffc49487d716362494449891f10c630ec3428985159606a40e78aa71596100c00e879f0dea26141109241067207fc6f283e10e461c846be8c810852475a0ffcc191ffe1a144cc84690a2e16b48f78370839f007460c879f130a0cf452d8f1305ae0eec03b899908d203b428b857320d106a62018c191ffe1a1428a8db323de468c03f8469066a0f3c41e8eb919023be43ac8f430ae5067e346941f13ae0aec255403b87ee054200cc03b08f5002e3bf801d0f063c9c005801901362f0400c8b890efe073a0a8c2d3055503760a683a481b30dfc1e740b188520362002c00507ce0542035c09b00d62ebc4e3406b8136173c4bc9205157a29ac51e81af00d20dbc3b1891f123a24a44318b890fae0d8495483dd029e16743de85731c4901a655e868314fd01465db8a5480370d3463b401980d601443d680190db6158c16480b100d2006c6d486dd098612ec30640b18db610f40cf853b050a037461c401b803201ac028801b00d3158c29b86db0f061eb4580832101ba0fb422b8c39045249f200dc00b0032158c29b805100d60b2436d87ad016236a4025801b07da13d43098161035201a493e820b0e821d1410e8246803301443c1800b003215ec11c81ff0dba49f46d38493086108e6793857b0f5a51042858613038e071461c84a109d211da0ffc77f003a3c9c3c1800b03d20d0409741e9947e28d451c8a330d06176c956419f8f5a15dc0cf40198efe006400e412f9e4e1d9448e8b890f0608e2028c06b00a204bc2b18321012a3a1a097c0510db6158c29b806b0592002c6d481e91f123b8c29e812f0c161dfc2e585ed09a2) (q (ReplayFast.packedGroup 6 0x15407c834102e202c40d386751302248407e41a780aa024c07c817101620d0402a8763123e249448e8c2318762fb477488ed17122c6c47185430b8603f430a928b241231e40d38957106647ec1098da3085204da07ec54102360e944d28a588163002c56c800b0c2a19d44c885410682046c3b1891f124a247477488ed17122c6c63c80b1114a145c28d861109023de453091fb01f902c6005861518f2161416780b114c2042c8f0848282e3024c07c83410b0a142c02a8171051219c402481370132125c24a8e19088210943b284c50c1624a43a7838103661f5c9fd438b923e3ba425f42898ec6247c48e8c2318762fb477488e30a860a1430a84be850b115c552417180160ad4005805515b2185433a8aad23be03e40498767123e249448e8ee9114a23b45c4831725324434058c2cf016204da07cc45d01260154144828504de05c407c8675144e260452c80c911dd03e622e80f902e3002c4c88a2f15b2298406486750c2a443c167891f124e103c2978c3b18923ba484c8c350a324d4c2cd81ef08de1f6c0238171251a05fa142c285084219d45138d2b123e02bc2d7838a8843005c07cc763123e30ec47180f8850b002c517800b15b20d0c3b3891d1712249447686150cea0c342a0845d18f211ec278800b06861d9c49288ed0cea247c7748b9b0c2a03244c8840f0a660b541fe847d105e221c21d8c651ef60a12144c489098619d45138aa506861d9428a891f17362fb41448bf90a861082261c5c30ec2247c492891d18762fb44768b89062e238c2a180f90686136451385151dae44344ab40f98ec2247c5f685430b863ba425f86150b8203e451344bf8ec2247c5f685431876170c202816b0b3641a416a842725562ce2244c00b132228bc8ef8ad9155a0d0c33a86150ece103c48f8925123a2e6c4768b89062e122494c90f307fa054487783ca8127002c5248493148501ce59c907504ee01ca02ac055012612fc25d801c897f002c02a814b02b614540a0812902da072c25f891104de066c167823b11ce1f3440089531aa2185c0f785c1085d12fe02a801c88c302bc53840558016015451b8a9d06820fb202ac4610126015425dc7070d2641dc6aa84d289471d9448e83171712443425f405589460152259c4570957269452844578b8209e643f87ea80ab002c255834108c2024c08d8aad15a2477c4888a61059e115c54590550d0644e448f892518762e6c624845f114a224c29986170196031402a842f03de401413c863688af002c23084ab06822b4404984570756018a255c00b1492128e2498460893b13fc3c8446194860d0423044838902156a230c47b148604341c0893088af002ca108a61069a030a1eac68314f1024e0058093039605b40a0814b026203241ea891111de066a1eac01d0127002c1ea826f08ae024c54e83ed887a1d92049c00b08ae0f541f6809315a228949c3906306ee0c963c38a6c8127024c1f6845707aa09bc249800b209228bc54580c92272247c5cd832500c50fb61ea809304de11ec0868765123e30ec5cd85af09022c3c1f6445787aa09bc5188765123a2c6c52186931fce08343c38d991465110e2408b0e87ab002c04980f507aa287454e8d2b087b247c057948887ab244421e847b1452043422b8d2a81f3110c0b540f59222290a049c00b0906024c0b68141029604c40ad90f90335024e241826f08c203e450e8a8d149e03d43b2891d062e024c03140f981f2120c23083d5092716bc03143d580162ab45308a2f01ea4e8443393cc81f3120c230826f12ba28fc51b8a3907c228c43b280f9123a0f54031446194862a5c23d810d04de24c40f48387071217040b58461144a2a8c52b851501ea128a230ca2908871d9448f8c4917360324230859b0a66129422144838016120c0e5816d0282052c09887f50a41120e4888a43002e1d9448f8bed08ee11ee0058ade88f3002c5688477821a2c4223ac00b16ba292222bc91f18762e6c1f64443881e10862e182d305aa109a209ca4b14322e7c533440f81922ea21ffc3cb0f821fa2157c515171237e415743ed95962a1497290a887cf11a42d6817487cb14cc4cd80c50f950f8651b851514710f5e28b8dfc87ab28dc51c85db055d03f6402846901fa0f920a9c765123e16c461d83ab08be41a416a842702a50f3e742857111490eae3ac8765123e31242d6829308be185c17ac42f05ea0e36310838c810707bc1be808287470d1c6e943978e0e35fa1cac6150cea1d9448e8b89124a23b448f8c3b18f20e541e5854f02a207bc7ef43958c2a19d43b2891d1712247c09d8ee920d21844234400b8efe002a17dca91149e29942e78694851331245cd8cef0192322205dc927186a247c62480c9094e1fc2005cf270176002c89d8a96816720b445284fb016618040df88b284ff325c085820d256a1582013c02700460094867895c83d30f544ae41e7980a25c20c1cc3b1892111c7ff882d20b6153a05dc77f017600720acc675144902ee3bf80ba825f0b441b78fd11925039e14c92a8817704bc3d680bb0dba3c9c13f80e70f06060c0ac81e703d21d941a08351074619f451a41e98ce224744948b890fae480c2e581e9074e34f437a8a4323fa1d320f4ca6f0cfa298c285856b0c11079e3b0891f123a218c5c4920314e20e9c521859922e1060e09789d30175) (ReplayFast.packedGroup 6 0x2e2448f8ac715c626440c180548033002c000801900a728dc54e835b016100660008019147e0d0402940138fce05d463c8013105e4372029c0530eca002c1288acd15a225f448f891d18462fb45c487cd1efe17043f38379164e2a8a029c00b15a21d8c022c0f9123d006600080190016048c6a583410ec6247c492891d184630ec4768b8911c601147f18bed0a862b54945861518f21faa022c00b0246352c1a08763123e30ec471891d171224944768ea315c62b645b7879f0c2a43bc63c83ad0762036200cc001008a0d0400c805304a219fc4c48381013a048452e827d1349027633f8a2b019224c43148bb480a70d040134019801601141a0864900020d3c5718763123e24747748b8916363ffc00c8a61274233648fd8c1905b50066005800106820d3c571876315be247c61d8c49088e249444989910bf6006404e828f1516014c64089a90756064204ec00b0ec624745c48fff124a242448f8b9b13222ab404e887f1b6608e480682a90962478a00cc00b00020d041a78763123e30ec5718c49088e26442fd890d0d7a28bc920800b0ec6247c624899123be054c00c4045801600045248359148a1aec062833104de005c0619241146a1d841f08403123e47bc2e08044818b002c5248001148a1aec57c85af123e2fb4875830e80fb01f47d282288177018c086404598762fb424e40018016000402281188167002c0eb85b902d9000600580b3146e2a74549800114f210f449640b3808a026c00580450916011400080550166009c2dc80688167002c3b2891f189230ec4c88a8b20aa2b1c34185bb1dd226a425385b704aa1d6430b8293085d009e3b2891f18922fb42a180b31876009c0a140b38eb20312000c045013600040058a9d07da28da000c00b008a122c0228765123e31245f68055000202cc2a180cb243e03140a18675140502ce0058765123a2e244c88ad9158e43bc4168394800301143b2891f17da01540008b110147124c0864001801619240228765124e30d448f8c4900aa11744c88ac70146000403c87f1145d028e0058ac713221d9449388d9123e247422e871d0eb21d6c16785b714c2028c59280bb145d028e0058ac7062e2e248c48aad0146246c43f80b282870e2c3b240cb80161d9448f87590eb6069c33a9252818b1864062400180162b1c3b2891d062e2e2448f918923be2ab405181b91236117c45282af10fe44341f480011115031630b85c105e901560058398808b01140948055025618540a581410286057c11f867701960314a1c851707710316005812b0cee18540b681cb0bf61c74062851b0a32066410981ed08de170c0f785c102fd084e5c98b488333002c38e85fb039605b429680c58cee185412a85c3107e3eac7db888f11d2170446e86c7018a2dfc5a481ed0331032e33b86150296032c3ad82e305ca2e82065c00b0cee18540a5875b04aa23a45bf888f02da072c38e80cb164614cc36386c511561faa065c00b05aa0b4c33b814b02da072c2fd80cb05d60ba485685c1126a150c0cc414380aa0114095814b028204a4144826f0426050c28a851702b615ac2408e8705e30cfc098414384de0cc40a5814105e2002c30a883f125e05b40a18fb70c4e2c420a1c0c1019204c42c28049026e0d940a1842902b603ac43d42f1801605b40a58615107e212449788dd02820bc47db823325f21e42178c61505da14c43194289864a011402a812902960a24005812b0c2a052c0a0816d03960bc429688e7074e1482178c00b028205b441f892f109208cc3c8862905e10c96005804500aa04ac094814b051219c42858615028205b419286c7070e07bc2a1893511c2213431a82f907ea032409885851ba10c96005804502820b3c0cd82d505a61d6c02a812902960a24338816d0b86109c119832506ca04c40648533116222ac429893505f218a43c84325801605b40a585c30eb604ac0ad8ed700160b54169875b0252052c0b681cb084e0c9429988ab0b821faa192c00b02b60b3c0cd875b0a16052c0b681cb018203240988585009204dc04c834d0286125c214844101d610942a684ad0cc21faa144c12b02520a24005814102da0c94005816d0c2a17040a085c3039608cc193851b0a3205fc2378ee903da23a449f82f118f221343f543278c2a229441f887911d224fc46e87cd18f210143f343258d8e0b9e1c381ef19350a260a0821385a214820d3cc3b17362fb477488a50a86170c16a84270be214ca0ccc05d02d6228423584fd07f210b423341718bc645bc0cc8db6808b011451b805515262a540058a9d0cea02c621e876081270e240bb883a808b002c049804515a20d04058876481fb059c53640f997da02bc19284788163247c0578a6d00b316bc0b340458e3a17ec02a80930162500402c80450ec2185407c9401123e30ec47184bf0b8630ec774845f04de0d0c4d482e7143501164c08a8308061d84022891f0eae186430b8bed094e17042a1842e80b3002ca0085fb0e3a2644545905515b21854022c76121b2247c49281ed18760954449875b1352166c02c87db113a132c0bc9063008903e6a0080f901fa1854a0087610b86247c61d88e3097e117c28a89a914f503f655289811506145420187610b86129c48f85c1018a2fb412a87cb064d03e600591df1516415456c861504aa247c01e40b18126))) (q (q (ReplayFast.packedGroup 6 0x245c33a861518f24a2c4ab853f060103ce005800515b211ec33a8763123a2e2449288ed123e018c00586150cea31e41508863189229248f0807f107a1e1c02940e78ec624745c4810f0b6a05aa032c75b05be443436b82a908d237cc44d847d09360faa00ac2d1177d00160028063005e00540328fe315950196002806a80a7002c53b91f3025d001600a802f00a600147f18082800b002c02980150e3a2644568834f158e2be42bc8c6d0b9e247c492891d124e1bd437f887712122e2418b88d9000a047454540058016192422e8c8b1bce298455688a917a2173c28e80050b99014e00a871d005e01941288763123e039c0578053002a039c7f1802e81cf002c00a871d00ca09443b18927186a247458d8b89124a224c48f8c49187631b42fd802f00022b44545847b088e3ffc8f083cb08d2201c0738aad142603cc1d68bb7179e0af2079c00b155a2644530822124820b2451787110cde03fc214840102e9039e0058317171214742ed89b71b26151c37a93a10852320a058cb1b17120ecc50587a080cb005401780010aee1a640328fe301620acc4be8015005e2a8c038c7650bb6247c48e8bed171216d47bf8791164e1374038406580161a640008577002a2b4457c891d1712019455680b1806e112c73b4065801626dc6c986f519164e82029d03714d90056032801500162b440178765123e02bc07e401580160194017801515c60e040298ac3004203ca029c00b15c600bc1c0806500a609443b1891f17da018c8d7405380ca00bc32484431552059c0058ae314e607f4057818b1a7a30644378db301ce1aa200ac0650162059c000802f002a047c9258053122205268f6876503d2308c020411f8aae1d9448f891d015e2e240b3811e828729541d687cc823f489c4e38911136500560b3800124960054031805281b3158c06c4053821a1e4449a8c230ec61a0c54240158d26014c2bb850b002a47b408f85cb090e12146e780110d724454086411f8c1605ec166806309be327c29b40158016088484085771222322c29b870f193e005207cc16700b502ae00593a123c9016e005899114ee47cc168836f031634f44e78c1901564aa45fa83dd053225bc42082c500ae016c83d886504cd03d61d6822481e7059c53940b180ca01ae0058f2880cb002c017806515a201ac041c5a9157901ae0058ad105662b34000806b0ac60364027406b959a2a8c2ed8765123e24745f68b8908f2244493640658eca020c0178001123e24746118bed015e2e2407980b100ca244407a85570f0e01aa07ac14904121e6c2d4805081e729cc1c08787235d02c65f680010162158c23b80d98d263e8c3838ea120ee355489186691ad2156a058cc4917da2c4408689110162008c1998960819f032c00c84aa8197269452640b197122c44086891125c2176c25540a7862e2e2428e85db136e2db4886891b0d51020e017800101061d940058ae3123e24744938b89163630d40588aad014e1a0c08f8a8a814f002c34980a7158e1bcc5e8857914c20e8437a8221258e355473740a7801647846248c3b0d26158c01b8fa3019e172c2ee81050ab628bc0758ca30196036423484651a3e3fc405381eb06de086c56f825d14ed03660058291066e00440898a608197312461d837d019502c60058317171214742ed89b71b261bd41d093a10442198c19784290a91001600281cc810700bc3b2800b15c6247c62480830161033e0058763123a2e2473e8bb70dea23ec53040b1897202c2062c6930aee142c7dd8553018a0aaa041c00b01062b7c4888a608163002c49487d715c602c41bf817307ba4e844888ade819707bc4b59005018242fc31a40b380165292058c00b13222172017c00b1492257451f80b1146200bc480803d8d762be448f8bed0f2205e448e8b891c0e2494484867f18da16cc05985b315f224745c48e0716362494484891f10ee1aec33f827504e2332c39687570eb2185c1dd803d079622642b988310932358418c831d0f3638fa017c02f1201014e2bb850b0d2601240fb8497082e48b2017ca45016228fc0008e8b005e1a0c51a8a4320923fec51c402f80163a2c518895d149219243b18053123e24745f68b89163600340a28bb70f3e00bc2b185cb1066156c075910506360a8c0ed8214818b2d9c6b4870e81870ecc1de40b1801628fc52480b10d762be448f8bed0f2205e406181672495030e005891d17122494484891f17da19fc4ae8a490b6600347ff80b3a3c205d401e40b181ea2912029c00b01e5009e0bc8631251a09d42834019862e2e2428e8d93136e443484982a50d5100060058001003207d400c814b0166009c13783310002014c191825080a7009c0058019025205b400081950d76052c0a08233043e2c4c11f8935046e238445582ed206218ba013c00b000200640ca802704a2052c0a0812902da014c49a884d04660274221815b019e09ea04ec00b0b5e05b2029c00b162605b2013c00b003204a40b68001032a1aec0a581410396009c4378905127e08cc64d81ef00a601567ff8bf50079014e2e18356807b11a40db8bdf1f7d009e0058019025205b40008195029605040e585c10d76170c61d852b18922e6c0d384a507c90066005800100a6002c00c848b0032026c005803d0002006402a80270cfe46ea01ec00b000200641a7803d123a) (ReplayFast.packedGroup 6 0x182a044c96d134a293a00ac0330e3a00540b681cb028204ac1b182d1015e0ddc437893f1a7a0e9c4a9870307b640840878588802b03740c4803301f2063c0ef8e4f087207f41688089034e19f43b1891f123a31244318e851712324c00a827b20da3fa40e9814f13d102260c78e4f01f20dbc16880dd011e00840f78f891c72418c04481cd0bde15ac0e281091f1a01241e0813f1b0e06c20c7c0f9006600840f7861f0e3a063c4ae8a41074e096c51a867d04b1096e0f78f8916b9063e39480f981ba00cc01090e51466259407c825b05aa09c43b1856318460b248f687cc8113142c16890630112073206ec033004217ec06e816d03960504095836305a202bc49f818f074e052c6c988e702b6030436d409d813a052a12dca6f0cfa298a07cc1ef1f120b6a06ec03301f2037415f8a41146a096c51c42bf857e0b9621c8e5b034e0b8e33e87d312b50afe394827194de299c531825b92b6335c1da40dd81f200cc0f7861f0e3a03744ae8e4f148228cc51a867d074e09663b1891f125241742d98bed0fae2d4487540dd81f200cc12c81df087243940fe81a705a219f43b1891f123a218c5c4827101ba3fa483689cf0b3a053c1e783ca84b303e401982bf249600cc01081ef0db603040058cc523da0bcc4248853171221844e385990b2e2f9c3ae8a6f12ca10d4525400b8ac614dc20e8ee30db609642f6800b190e123412d42bf8e520b5212dc6cf0e121adc12d91f881f30afc01081ef1f1200cc2fd80f91cb607f47fd42bf804207bc7c4803308ea00842b5803303de3e2416d8729057d0b6e87282d58b5e299215fc2d11f121a74285843903fa38e41b7851705aa4aa41ee82bf0366182c23d86cf0e12181216ac87110da308c43c8b890ec6192c69e42cd935a09dc2fb4283837a1d92139c50b011106f6018891e831f05b4057893f10de0ddc0e585c30fea0e9c69e8bf507ba306438183c281f31d9449487d7123a2e2448f924b126203e44ae8a37148228cc51c83e10b8643bc1d3818e81f302bc07c418fa172128a07cd24b233229bc4b28a6714ca02de2e087651dae24c448f891d1252308c2e187eb04ee09cc6248b890fae10242fb818f21de0f0a02dc0b71eee014e34f8d9480670ee4019806a8043008408c802b0043014c717805b004202462d78a90804307bc010805b00a625e47178a3d032603e404881bd0eca1bd4611941f028502461b58687119a10c47178381174e1e1c048848f00222de40c394331b2903e602d80531c5e28f453581af1e0e1d9202dc0531c5e28f43b2891f015e016a029c1ef0042014c2e780f90eca24745c486f30f3a2cec5b840f98b52014e38e805301f2393a02dc16714d5014e2d4803380c6059c3b2828314850086019811900661c7401080531c5e016454840538e3a07bc01980210c3e014c2d2816680a71d9449487d7123a2e2448f8c4917da28dc71c896d152a2c442df813b070243bc41685bd066a26b43fd840904ee06fc697402180a61d9448f8021058a16942dc805a858b38e40578a6480a728f4717872914d500ce019802b8282075c290816d015e0e9c49f8c5d005501065219193008100ce14c80530eca247418b871d058a00cc7178439055e396c23d85cd0f0e016a162c765123e07bc34f841b1e7a11ec5f68b110d723502029c053053321d4010ca3d1c9e28cc925802080a707bc7b880331c5e10e40d383b5123e24746248863171204ec877882d00fe20f4059805280671ca401991608507118448f41ed883a10c202ac1ef008a05b40a0819502521aec1738233193607b4589892f171224e43eb89371212015441b85211ffe0e9c129865c8133142c355804901320a0c70c929283df01140e5816d02520504119871d0a420b4405783a710de24fc3d0908d0f3e254c5fa896f053207bc2c442018a9605b2015c82d02da072c16880af1a7a0e9c4e7885710de135479c88e703c600ac263400b8016080215ec00b09ad0ad6005849e8373002c0dc42b380160ad214ac00b052904660058118801f002c007400980160022157c00b1df90aae0058ea28553002c9ba42a580162dca151c00b1ce10a8600593a08527002c8ef42918016431a147c00b1ea50a260058caa84fb002c45e427b80164f12138c00b27b9099e0058d4a84bb002c993425580164bba124c00b239908fe00592568473002c93d4237801646220fac00b03e908a60059234843f002c900421580164952109c00b24a507f600591f283ef002c8d641df801626420edc00b03bd064e005819282db002c0b641cd801628ba0d3c00b15150666005839c8323002c37841738d8e13e2018cbed162212e40578877189224744948c2317120c5c3eb804105de36cc8778469066a226445d88bf103e1b2402b8afd04ee17140e08d1f006103ce09685510f360c62022c00b01e62b4451f80450ec903ce005800501e605cc6a5800b0322048c3b1891f015e4dc418993248323002c0918763123e02bc124937082e703cc00281730cea1d8c48f8c3b11c6062e38e81838cea1d8c48e8b89124a23b4150891f2516185461d8bed023e24a43eb817b1bca0ec482e8503057505ee33a861518f20a8416c807f070a2f1a0b9c0f3176200141ec8a4082a71d94097c0a71239047e363879104ea18c208ec6750ec624745c4892511da247c2da80fd97da)) (q (ReplayFast.packedGroup 6 0x3a63948a7280130edc18040058012247458d8b8904de00147278b71059e03a2048c5a9012103ee225868b1992136c2b040f79efe16fc076d05b08d216f40ba40e986d62d64792820d0dea0c743ce80eb04c1034e63685b3137102869338166804b12047c64023804600945ca89608133178c1db87a0812b10e403ecc311f21014e2d48a6a805308dc14a402180161d9448f8b9b03ce2fb42e1891d171224944848e9d15422b0c1aa94691efe01f4251400b80160084014800b04de041c010402988921c1c00e4021801602640a082f1012a02640ad812b02820084005826f01d200a4029801d029602840af4053803a1a7c36784a900a6034c88c40e98132007404c812b012a056c0a0812901ee18541d382d11abe018a050c0a1116a132403140a182da02bc2d785108133002c00b80e9012a28e452080210bf6002c137830d0e3a046c04c8029146a10cc33e83b502e202d4492891d0bc2224c5c490ef01410266005811b01d2025451c8a41004217ec137830d0e3a000451f8371013228d43b0843302e202d4492891d0bc2224c4768b892412028204cc57b013103a61a0800a80430254010826d028205b406ec0fb0a41035e11b8e5b0872069c05ac17101690256005826f012a035c1c9814081af0254005809d872209ba04ac021012a002c1788140812b0084005826f023200ce7448c1709ca0252010c09b001500562df906505b1002e010801500161924019871d0139033e72d82a11ff5027604e8765025e02ae72d85af1519023e0fe8d931cb5016e1628a36807716bc0a54021807607bc005836b002a192401980210e3a016c0f4808f02da0504098815b11ae066a047c1e9279a24746118b891636051406780aa807707bc00a800b004200ec06b83bf011e0dac46686870862317c110842303860cbc0d6884481af07bc1a5800a8077002c01989110569005606e81ef0042002c06b8015007603b407481e9033608ec0b681410262052c167882a81d307bc010800b0066035c00a803b0d0e17bc587804b01ba03b40d084cf0eca247c48e8927184631245c48c3522f603fc36786e10dbe070c08486f50e7203a4126863d07e504260ab8765123a2c6c61192c70cce35a410681b1074211d480a87cd16e103fe0768ea903d60a942d78089146d03a66b48115296203a40c08e11036103b61df89d681bb07bc010800b0066035c00a803b0d0e0274046c765123a2e2458d808d0dea51c48e1879e811b199c62f820d23da331418c8490807702343438c030075005600a81ee81af1a1c5d3836b0ac63e8c00a808d0bde0b24280855b009606842678d688077454c26940158d0e2f2a005c0150a3e00cc01085fb03de187c38e800b00760b9407680dd0b5e035c62540ed948228d41718a3881bb1c7406e81531549037629485fb0c3e1c7406bc3810eca24c448f8925123a249c49480d70b6616d46248893171230d43eb8eef1fd243bc087887d113a05ac0de84fd04ee2bf453d82f9024a0a5a06bc381123e24744948bed18922e243eb85b516220f348f090ef021e16cc40f832102d500ee0058033004207bc7c484751f120f5c01d81df0872396c71c85db1ff63b5c0dc9113075e0ec421b864f07960544851403b9f12312c2d78f890bf6187c38e8a8d12da0a0a014c69d0a161614139813700920d34273841927ae01bc0e384ea801700cc06e847501ba00cc08480dd01ae002c0c48015006600840f780ed03be069c71c85170b5a1d9448f891d125231245c487d70b623fa4877810f0796207c420816b06fa00a40c781cc805300a401d8c6281db023404781ef0d3e1d9448f8bed0b5e04fc08983bf16220ca419786b9043208bc5d58c870c8d037600a88750042002c2b182c901ba2604188843881bb008400585630592035c2f78189011e00cc0f7805b01ba069c15081cd0cfa311448f8925123a45bc4768b891636177487780ed079503760f7869f070224c435c8ee30a72014c9f391730abd035e019802103de3e24084802103de3e24285800b006603747278e3903be15ac0c480d7059207345b88d2b059e24742d8906317120df47f490ef07cd037601081ef1f1200cc5ae802103de002c06e803281f3044c1df832881bb15ac7c4869d0a16035c16480dd0b5e0e0450e896d149e04e41d6864d1eb103763b185af01b9035e2b585ef038a182a005c01510ea03e4019802103de035c4c084390212002c079d2370eca308c3e640d781f2150400a8033004207bc06b81df034e19f43b1891f124a24744938929189223b45c48b1b186a1f5c7f490ef23c2043c1e5881f1082201c0c781cd01da0c3400580ff1c72145c2d6802902d60fdc1be815120c503b68f08fe903be0a845b88c990f420b3c0768e8501e5063e2fd871d0236059402d82a116e238e415d82cf1d5a070206bc5fb03de187c38e818f01ae1d9448f8925123a249c4948bed1892224c5c48c350fae3fa48bd85af143a29e42318381162243bc33e85b3066a039c43e889d081209dc27e82f9024a102a06bc1ef0ac60e0434f89310d723b8c29c85371b2a035c0f6418f83de059402d85af027f29e4044867d1aad03e601081ef002a03e40194109989610e207cc78708f616bc3c38f89152d03764b6891f123a24a45f68b890fae16d458890ef021e16cc35c816b152e2bf488a81b30cd2) (ReplayFast.packedGroup 6 0x2e2443f87d70f9a2fd4019402180ba011c0108341008a000400580250d0a507c37a805b02421ca4531405b80b600941a081e50eca43dc39485c12226308c4b285e10fd5016e02d893f24c90176023802102ce0d043b1891f17da01747bf8381162212e462483cd015e308c48e805b04f2299a02ec00b07020d043b1891f17da2c4425c8c49079a24a43eb891d1712308c54c8aa90b7221fc3e68bf50b8600ce3f583af0065011e010838100020d04022836b283e43842739433084500c61a08001008a49040464025868203fa010c341008a00040058063033d004e2d985b502d61f8c08340018002002c0ca812b0dee004c49f8d3d0a41004e1008140800300c4000826f012a028401085fb004a0e0413786f70cf241440548c31002639f448f8925075a0ebc2e085c317da3124476896102fe18e458888290ca60f1c8024031800209bc04a80a10057002c4c48921008d00964c080f2803724844d2401384de19e482880a91862247c492891d12520eb45f688ed17121f5c4b0802b0d822c42000c0210016006c000861f0026077c1598e4f08723e441558e39057a00940ee8e5a804b0acc0058f911862393c828892511da172c1d086790bf6150401281cd021615bc19788cf0abd0096727800b1f22414448e8b89124a23b4484891f18922e6c1598c31075e067433c80c90062017401282c306fa116c13b82f880bb12c4145900d079212dc5d240319d5a16c43ac868e804b06740ef805d02ea23e423486cd0999004e00d80210016004c04e8351068228e44ae82a7148a3b541f08a370ec202a476b891d171217043f3879e8027006c1868013004a1d94009806d004217ec48f891d18462fb47bf803113020a1454a4031923e2fb47bf89290fae24745c4892511da3124611867907022c441e684b90056170c01887ea80db00842fd800b15aa262454c919d15520e0405b4033881209dc19a85f721b5004e005895d054e29045228a370ec602a461883af124a24744768b890b82170c00940258eca009400d80010c3e008448f8bed189202bc7bf803313022a5453783810b82170c0b2835d02fe289c169882903e617da019c91f17da3dfc49487d7123a2e2449288ed18920c342fd867918620e0458883cd097200ac3f385c3006331e41f89004804b1d94005801b15322624000861f0042247c5f68c490b8616bc58880250b820b34515401b8016006c15980b480370c34010800b0036099c1538a41148a00c404e8a391f121d8403d8a348063002c00d8a451482290c61883a709d900ae1c08bf51ffe1bdc33c806c803700ac1a080450c3e14a418680210bf6002c7c48dc10ec6247c492891d1252308c5f68c4911da2e243eb838116222fd41e684b90f9a0e841d7801b00623dfc019806d154a31f42348903104e024c3ef90cc80db039c28380930eb20b4c14e8c79184d00ce37b81b70ee2289c0dd81748063247c6248381079a2b540188aa88037006c7bb402b8042158c1a080450016076c7c4846d223a01b422c803320050086005802102da072c0a08233032a04ac0fa86f7005609bc0cd823b08e623bc3cf80c10a5a2d0c0a581311ed2026a015c02102320c340eb816d028200ac19f81e301b9026e00581950dee075c0b682330282056c1368d3b1982057c49f8945128e3c445f688d90fae04c48528b108043026c01080a1012a02b44cf876503d2308c4d2409580160a8404a40ad8016026c01080a1015a04543b281e9123a308c0a18b890ba645e2056c00b0136008405080451ee237043b1891f124a24746118bed12122e240f491790286032c02385d909ee343407b40a1801629047458c311489011e0058029a4ba1f32010c02101361d9448e8b890052002c08b40298016008404d8765123a2e248d98029022a011c55f81af01422b0a023c1150136002c3b2891d171233042e991d30f0e3b2a010c021015a026c0058765124e30d48bd891d1712249448481091c9e38bc21c82a31f220aac71c81cd105a3ffc09d934f0cf216ec19a85b70fb622340234109940e042418f8a3c8213026c3b28927186a45ec48e8b89124a23b448f8bed184604945888f7f0cf21b040848a911446265c3f5875918f104266188d0b033a1d9448f8bed123a2e2408440ad8136002c05680b588723e4461880b303f902b604d82990016026c01080451ee21d9448e8b891b821ca405a879f1cfa02b4a3581ae815b067404d8765124e30d48bd891d1712247c5f680ad02133ffc07b40ad8136002c3b28927186a45ec49487d7123a2e2456a82c721de102405640b592521f5c48f8bed0136002c8e9878707022c446508a728053002c014402182360c3404d80450016044c05a845d1e2200a404d800b0eca24745c481170136002c3b2891d1712045401081091981008604d8021152104960058ac30b722a6208ac00b022a2aa205ac09b00161d9448e8b891b82035c05a8117947a3b546608a38816b02d40058dc101361d9448e8b89123e2fb47bf8115164e04940978981157e461408b8748825f026c3b2807b923a2e240b88fff00f5049653f8de31505045604d8765123e2fb47bf891d17122a844b885bf1ffe20b407640b58016370456a9183150e02d455441138136002c7c78dc10ec624745c4803320820e843cf82ab1d3a04262dc8f02820f20d477f40ff8016)))) (q (q (ReplayFast.packedGroup 6 0x4172017caa106ea0e9c5fa820a805730ec4528b89062e00a697a86750c2a23b494c82df221a4a34836828100c9008600085770d5d006e0108e61087219d430a801b1c7243940ef8763123e249448e8c3b11da2e248368c7903fa11ec014907507fa018c28b800925ea05bc45240299cc210e433a8763123a2e2423d8c3120da24a43eb8e392172018c08788f30655008600d802114da00a45494021803600845378a9500530dd40518930804300842fd86750ec6247c61d928b11c6002c08e80bb0cea1d8c48f8c3b0c2a2fb408f891d0f2241d41bd8a0507fa05ac29584508043006c0108e2f1c721694035402180361d9448f8a0722ce19d45f68cb522ce1aec5038c3b11c6060a00dc01b004210e473086150cea43940ef85fb0a821d8c48f8925123a23b45c48b1b20da31e40148b7105ae26fc6cc83bb114a083c1ff40298002398433a8763124a23b430a891d171231e4872906d12521f5c2b18e41004648941b681fd03322fd461883db04ca2cc2011c001040607e409e40218002008c00d856300160084720802928020bdc13291ed08fe00ac5648a57005e24d44978859171236643269470805f25f487585b50b6626b2015c67514b20b5c3b2829b123900a63b1891f1876238c48e8b1b1712008c00d800b004215040148009023a3fa452b8ebf05ae0ecc6cc80771d0a1a22014c56301622962011c0010036158c00580211c820b241a380230ce2048ca0082f70a1614ec10183ef0022212c10b808680471d8c48f8c3b11c624a43eb891d1712247c5f6837521d60e9c1ed83dd0b6a16cc85c81750f790086000801b0ac6390424092450042048ca00850b0c16391c0e440218ec6247c61d85630a6e0fd4031810d22fa459200dc01b08723984717867521ca1d8c48e8b8908f6330c031401b8016006c01080830cea16a455f40218ec6247c492891d0b5216d44768b89157e25e407e8abc80370dd4031804e802f02ec875400ba2ae29bc4b2818b14d90016170800180160004002816d028208cc0ca8017066209bc19f81312482056c6dd83a1004604a435d8b131b9e24bc2ed8b890a261e7a00bc0290042187c002801702b6002c0ca8141039605b40008649033608ec47787cd109a2164112908910de21b45f68b8916223dfc5938fff003500a600b802100470014000868d18be1bd40118363044243846d5832f01d6056c01f8166804700140a0816d015e4c5a010c0050016051c02a4017800a002c0a3800b000a06540a081cb02da00043248017033608ec02a82cf11de1f3430f884d10b203d4437886d17da2e245888f7f1ffe30641dd801b8d8205dc4dc401780aa000400581db000a05040b69241283e275c0cf806d02621c441d08363015e21bc78781d70346158c01d8062800b000400580051c9e291400d826f002e04849208a3514723f2c48f891d17da2e240108a3f1a2226aa00dc00500162914727895d000200bc00d8685146a0dac51b802314720f843b2891d21ee2e242e180259ffe128a011c0050002002c0178a4500361a1451a91371e4a01e474586f5142a35b43cf401b800a1d8c48e8b89000200bc00d8a39004205144804021800a0004a0f86f50629006e0008005001600bc3468a450ec624745c48fff12521f5c727895d0a82006c745879f20ba13cc60c87a10dea4f048aa8d552246062407680d30fd1006e0028001283e01b437a923a800b006c0118e390682002c0028e5b0eca247458d8b891f2200845b89421211200043248b271ffe336484b83ca8043006c0118341000a396c3b2891d062e2e24149804500020084a0f822121c236ac2148080800b0094005801b1f220d04022800100521a140d3807903c20012014c01b004a2dc41d682cf0002008c71c800b1f22077c1a080450ec6247c492891d125231244498b8916361f5c756907b23f61e7c66c86f5036e083479281750cde3e840d340258036002c7c88001004a1a1489b81a6804b006c1a0804500021d8c48e8b8900da0082011c0010036008c5b8834100163e44022836b034e1a143b1891d16362e241d68cd90f3e083437a914c8047006c1a0804500163e44000836b034e1a143b1891d171202cc010c00121ca2cec69e401b86822ec400d8029004a2fb41a080211892008c7bf8765123a308c2598088803700ac0108341003600040148021068201143458f2508961bd4335820d006207844cf4031859e4e0a00dc0310d0a29344b4801a806300ac01083410ec6016c48f8c231892008c031804080530d04022800106d6008430f86490062059c014802b0d0a29344b482cf075a04e43e6895303a22134131886d01e900ae0108341005500a6010834100161d8c02d8c23131200a2018c02106820522010c021006200cc1a080450002507c37a92a1015500ce1a0804500020dac0188021070200cc02d868514f625a40384033806200841a080010c92002c0a98aa8806300cc02e802106820114000805b0ce200c4036d41f21c236ac4eb405d86820114000836b004200cc02d8685283e43844eb86f5074236ac3cf80ef14c5016e1c083410ec6247c48e89290b6a2fb46248b890fae3dfc1e68bf5008f3ffc069403386820114000800b283e43844eb8dab01d100860b38020804b0e041a0800b13122a6455487650b8216e4498891f123a24a461185c31892) (q (ReplayFast.packedGroup 6 0x3e3c03280632802014c5f040578002002458b8057004a0d145138a19144a288c50f83a70461009600092b70e3250041b68761123e2fb401240578012018c19c8045a29e000201cc761123a0c5c2d78a95151a256c53c4019957a29ac2da8018805f245c16c402581761e4200cc0fd157d002600c90e5001200bc7c88045007200945b8821f034e1a1449d81a70d0a1d8c3cf86f5123a2c6c6cc820d229900e600c802f1f2201140d3868521ca077c7308763123e24744318b8916363e9c0128b71043e0b5c4df8d991e260eec60c826900fe0f2c40e8833107a00e40ff859d0f8207641b3403985ae00e40ec825304d6015c78b4025803243940178f91008a069c3428763123a2e240048025011e34f437a806b80020d1c1108c59248244bc02582430221011600c90e5001201143458025016e2dc410f82d7019e112c4e18f24808b00640178f9121ca00247308af9123a2e2458d8025016e2dc410f8b151b32364c37a820d1d9e396a017c019001200bc041847a805f1c7400c90e500121924730802f034e1a0c3b1891d17122c6c69e86f5008a23ec5b8402f803207f400480251ff6396c824847a804b01ac00cc019011a1d9405485af005d006600c80250012023404980011ece2e745af825d098a012c0378287051a12d2049c0190012024c000868d040e05f435a408d81520064046800881532ecc049806324e1024e000801900121ae47b3408d856a020e343808d097a097c1cb4053821a49ca00cc019012500f68b3868322d500660008009010600941288763123e2fb461d864900c6247402985af005e003c00c803f01561e441b6803d044244941a38c59001602f40d58dc922e649e200cca8700322aa2017c96d0159003e0008563229e1b6c0078536802716d42d9816b005e004a041c06301061c74004891123da2f04004864917122c6c6c980a914cd020e05880090e3a018c4888765123a2e2458d85af010502c6004802500021c1c34980d9174e3f9c6aa92c703264c840438235045a0c1a01fcb851b1500f601282510ec624745c4803d007e1f1c1d98d9312e100f64b28a6d007a292a057ca7900322a32054c04514a1026e00086d50e0e1a4c4088ba71aaa4b1c00880d502a9020e004864914ca0114527404f8b961d0a022c2d70185009600480a906d6020c0278765123a2e2404d891f17da2e6c0208a970b8600944e78aa723362db42f18044809f0024054808301361a2c22582b91e4a13a407d86f5009d026e00480a906d6018c057876501362472057c0090152000479286b11ecd009600480a906d6020c0128a728153020c0548765123e2fb48cb40a9816202bc0544095812a018a057c0b1001202dc041844b00c602bc3b240b18002018c06492b7016e47b404193cd123a2e240d28ffb12e202c2064c009016e47b4041844b0aca35e45b383d101d606b43388711087e1d8c767891f123a08345f68b1b220a4ea46888a4a804b2994533919921ee0092056c0ad14c902de00480b58d320202058c91d062e1f1c20940af923a2c6c5c4800905aa276c01f40ad8f8e2a62055c7c718a502361d48000810702ac35c808301190126000850b0b0a4f541a9804927c2125c2628190815700040048f670106024a051c0010a161a442c28353009204dc8ae839f088a028c06881008107020c004904901531d9448e806301372e2404a40838012020c04d8baf28e21bd404ec6910139028e3878d6f002102863488707013b3554010409b80fa002204ac5af14ca50ac5464093821a02366cf8930811315dc285909d2006184c0e184a0810700040048083011a02243b2891f17da32d435c8f6701250226044808d81060234004836b01271d9448e8b89012647b43b2891d1712247c5f68209002d024e91389c6811b155c00440838012020c48891ca8113002482491ca810700241b58765123e2fb4488810d24e10206093800080fb0004348812680f700041a382ac80f31d8c5f791ae80ef2fec000405380a616a45618d11157901c616b8e1f063603c4096406da0160002032d15b000100c62d78a1c801749140004009801210e40fe807d00020024018800a80670004018c18d08f5006e0009245040e103496086450a6a003a004c009003600c44c08a6f15aa1f1c3b240318002002400d800b0c3e00c41d38c31131200cc70d85af065900c64b28a730cf230c42d980a9075e039a004c00b0012016c56940098036002c018800900b70634000403180b629c2004c765074e247c48e892900622fb45c487d721d63fa4004906d217212e49b0401b8036018c8f882b080bb3c0c932401b80362b4c02dc001031a002a027cbaf28e1006e00d8063009e2f045c48b1b28e21934538824b14b5006e127800b00c6013c33e801b1509013e005861f23e2013a02ac84f000100ce1d38032809f29c44c28032808b2b6c2268a968083079c4b6403f92c21f1c52e401b881a0002005c01b001610e473086750ec624745c4808f00d500be16f846a8017002c56491f718621d948fb897d005e29b2019cc310ec600be48f892900622fb43eb90eb217212e44d6400b80162604537923306ea1d9460e8931123a24a4018817317121f5c3de83da801719d43b1891d1712185449288ed2412247c61d8bed023e238c49487d70036002c08e8015005e026416c8031874e) (ReplayFast.packedGroup 6 0x49142d78014808b0004922803104821c74006c761123e249448e892918762fb44768b890fae238c2d78a93149e2a548f0800d067605ea01fc053003200fc0228051840a000a022c04500a216a4034405180061d8448e85a905122e242ed8050807f014c0c980190122000401f8003009210ac38c804506da3f6c69980830ec21ae449285a9047a23b437a877480a7000400c92b70121013e1ea8a92805b00142e08d3302f213fc295938908060ff4298838d04ea29340169068809300041a9804e808334cc0da8930807f00041a986712892500201ec00103f2038a017c02508f500a601f8988804b1e1c001401982ce000a00aca950cea2a4a004c0011a661c9c5fe400380020024198801500ea006400192c1214e07dc0c290c1004a107c9038338804b0004004801500ea103400140198002002400a80750662000c10392c1081a429c11c8bf701c2012c0438b0b0331000e0008009002a01d400180170442449462c80b5234a35d40d5806b1b9211543374017868a0aa200ac00100120cc400b8dd300120054001801906760e6a00cc009011a000c1e9843f0d7634cc19d8290802f0004004801500060f4c19d890f14b24f5437b8a4d00c251c200ac0010006002419880152482374c0908221224a316412883a1234a35d43379191026a1d8448f891d18762e6c4318b890082005c8728e611c72069c72d81a91f21005e000800300120cc46e982510ec224745c4891f012a014a00ac0010006005c00a820725824f5411c80c11b8219141fa801907c61d8448e8b8900ba468c28b85151f8500660018761123a2e2402e8229042a493410940158002005c00191570246095400c83e3002a0a3a00cc0170006048c8ab8761074e249448e916f11da2e242e580292365005e000830d0236000c0228b5f248a4adc12880d70032009200ac35f0ec2247418b8b89124a23b448f8c3b0a2a005c2e18014805300040018009066239ec1d0879f047e09fc96c40178872398430a8028802b048c61d88e317122fb443f8099089a2b540178acc8007000400483310006374c00480730006005401e8075011a002c01881b5002d00f6000800900ea1a4c04683310ade12ec6e98053127e271c2e581048063000434988c901461b54024401580020024039808d23da000c0c9808f002a160c01880e5138e3d9c49f86b917da32d200ac001011e00240468075066200546e980930dea00f2049c0010d264b1c6aa80d1012607dc38a40938d26024c3a9874b0596026c0c840938ada1432047c0010012023403a92b72396018c2d782fa807b1e7c4a0803d1791020e00084c1045501ce0018009066248e200bc0170ec2247c0318052809f1a4c2c5402b800201f48928c5900d646946ba40178006192438e8761123a16bc05740038002002400191ed002e013c041807300120cec05c8a4b14b225845288a572566293c48f8925123a185401540838002491403a404f8002002404691ed0b06271c8b7893f0ce22fb40188083250232d2018c001001215fc03a4017800200240468075066200c42b780170d3e081c80580db06162d0435c836d038e013c6e74017801200c403a808d00160cec05c8a4b149e247c5f685af002d00c600a8030811b0cec5b84073831a0cf2018c009067609f200ac009008a01d2001c001002a0c340048331006210e41a281cd248a09041f180651c720a4c0d38e5b055e3984a0087611dae05c483e8615124a23b4001403180120cc4047803100e6024c046867500ca02a2046c00100121d8448f8925123a23b45c4808d031a0ce2046c009068a2e6c0208bed1432287c5128a1d122e02aa039c0010062023c00a871d00120cc408d824100ca5004046803900e502360028761123e2e6c020891d1712218c5f68a6f15922a54552923306ea34f448b85c10a2a21fc2e18db312064bd4066829f0b1d01ce3b0891f123a2e2449288ed112643bc0398a9315462a0443f80b080e700148778863187600241988615251631e404683a706ea273c05680b1151a082c2e18403032e01cc1b040b18bf636cc06340ad97da00345cd804114f229ec055c5c31b660b62046c00114ca46645318403195100c60008009002a0f8c047808d068a00c2046c00100120f8c046408f800200540049245162e024c047867501530d14512408f8002002400a92450662015c0478761123a2e241a28222811f0004922808e81270d14513408f80120236031833880ff000492285770d5e390410c81f905ee0b2c1224057800249142b182c91c82008c18181990596091410c821d02c100560008009002a10e471781fd068a073402b8e3900fe396c11b945722de0abc33a93d51cc101fe000801500120d140e6843906623e3c15b8c97167a069c10683c50cfa0ed445b8925085223b463280651cc1015e00081cd061a2c5c02292b72802035a00ac009066201fc00a800100ae002458b801928024adc1a28159144d00663b0891f124a247461d88ed1712238c2d4801880ff015c0488057001201141a285a91445015e004833100ae01fc00ac01500ca020e503867522cd00560008761123a2e24503801522ce06344d940158ec2247c5f68cb51736010448e8317171224944768c3b0c2a1b1c114801515422a44a348029805241a203fc057001201fc1a28a230b72287203fc0090662))) (q (q (ReplayFast.packedGroup 6 0x5600b800d002a0114046800b003500260048004802f002c00181f48027002c001819480170014001800b0023052c004c5af0011002e001801d002205a4001851f0006001400a8363001604c400983a70336005c0ad92ff10ae21645f6894109c6089a00bc0110016031402580168027004402292388017002c001851f0006001405881d706c6004c49f8bed0266089a009c00306c60e9c0c981d7002231740ad802b2416024a008c003003a016c008801300120014001803a8027001c0028003002a0d8c1d38375025604a430a80090032056c28e85db1abe364c67f809f05ba250449f86c7008a1984431807f00263dcc0af40198006001c002800906c6003400a800b026204ac09486150ac602a436a80190336029403a802102be19dc1088023102a177c2ee84690b6a05ca011c003000e04ac094867703360d8c1d38615138e027c6b889410a4a148c42c80708043000c0038005014a066c1b183a706ea142c35582f704ca0b2c3a786f528e233ac49f820f10c63a140094019808a015a00ac0050006075c2d4800880231e1c006c0030039002600183b8800f000c0e5400582da000e017800700520014338800d0006002402980a30106131404a8011002a2cfc860802504b900560048011000600a4041841112fe000c02980290146020c2628095016e001433881fb0159004600180530052028c04184c5012a00341b5804b018100260038005004a4fc2003c003000e016c0048026800f001c00c8f1f003200a40038005122200548248011009d005600693cd123a2e240088014800f006438e80290c92001400685a9000e012c0348017004a008401193cc804300a400286710101001e2d48029000a19c400680030aae01f4018802d0aee142c010809d1f76012410d870d02c6095c0448735017e001c037402d801a01d40164031801a00a403e8075014200b604b80de805300a4002802d087219e40198f90805b0014016803100220cb2018c0290032016c78f802d80520014018802d010a3702016c02d005100c601480050ce2000c055805d00e602f2014c025282200160178005001a009419c4005804a0064002802915b500b60048002805300343b18927186a45ec48e8b890b6a43dc01c4005800a004602c8002800b009454b8003000a0026029869f00aa2824370800780e60252002c02f000a00c43b0891f17da001c012801100522a5c0068075001100a600680030122023c03d83bf1b9245cc01291af06da0262008c031002200945658f1f000a00c43b0891f000e043461d80290492110c0168a96802300143b0891d1712000c0228091011e1f4407c83a10022114c01a4031800a00940868031006e00640068761123a0c5c8508a28806f003400180450122023c03d83bf1b92021c65c8060806300c4003800d236e247c61d8029123a2e2400c802500ea16a42da8079000a461c2e583831af200e40078ac28063001400c8025000601143e880f9002200dc2574007804a001c013cf1f003100260868d330ec2247c0bc8c3b1b1617041c1817f1052247458d8a5b075a2b2c006894b2589001e012810d0e3a0014324800d0032001c004804b002e1d84011c91d014e2a9a00bc6930ac63e8c05480bb0046086c6aa8c43048e19a439e873f0c110026006800300fa46dc48f8bed00421e44024821b06da019412b807305ed001e01291b500050016002800d004a04348be80070e3a2a5c00b8acb0ec601e466583850706247c48e85c1013630ec0ea852b107d001e00280030ec2247c61d88e300b2003450e8a93007a2a52002c009006200948be803f22fa14a400691b7123e247461d8bed11c61e440bc8acb251a047c318809b03aa20fc00285fb23ce009a002c00d236e247c61d88e317da01d48be8ac10b7a001417f8a24800b1e440bc8529001a047c0028631008605fc04d815d1102001c22e8406801300c4006802522fa0104565800900ea010c2d4856315810026022800880871d8c48f80430a6d01068be8541006214a40068041236e247c61d88e315962fb43c88179187618c408f928d013607c429381d5114901068be8031007f01140048aca807b0d140c14031804a0432006c02f0006003401880188073478402340318f0e3c7a006c00b00a200f4018800d000600fc05b8067007100f605780310082003400180b7011e02443e882210242022c1d083bf123a00445c4879f0dea19bc8e5844f007a040a057c031000602bc1b4808e8063014400680030166019c018400187460002002c00509fd03061438000817b12d400040bb971a000205ccaf1000102de6e9800081672d7c00040b1a56e0002057c719000102b617e800081571ad40004087810e0002054ce410001028e7b38000813700141fd4099a4f2000204ad1d50001024662c8000811f4494000408d9d560002041cb9d000101ce070800080cb0c240004061860a000202ec38f0001014e1038000809307e40004045868e0002020c349000100fe1a980008073000495b837306da0102018c001256e0dcca008cb8801b0034000835300c9005652790291519003600180b3003200fc00a8001248a00342d7804e801b0004922871d00621d8448e8b89001a16bc0008693248a293c1d68bb71b26172c546856f020900c6000924507c6012401c4015807e006402280010062) (ReplayFast.packedGroup 3 0x2052007c009016a02440478221008a06ac32d8711234a0f140359191026a3832005c013000a002400186b90d76028c0944009800600140088013000e002c0018015002e02cc09880190012003c0af40098006057c0eb8003002604ac33d800904761bdc581879e80331a9420d80b8802b1ae400b80b300ee00540058003000e004c0af8131001f00240cd812b04761bdc3cf89410ba2003c0ad40158006005c35c80530c8a0fd4036867100ee057c00480b300ea04c40eb8003002600140df84f70d821b0c004819b025608ec37b879f128225144a3889111b21f5c238914709de0b042df804c8013000c00a80090295)) (q (ReplayFast.packedGroup 1 0x1a34059841500be41dc1ef81870d62007a003c78700060014031803b00060d8c03181290016003c0cd80a5000a004c0038b61228a33fc0a6814f039e) (ReplayFast.packedGroup 0 0xd0f0e001400180630076000c0048063000e028c36c80830002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h44 h46 h53 h58 h59 h63 h64 h84 h96 h122 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z880,Z4003,Z880,Z880⟩,Z1705,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u71 Z301 71),Z3635,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1093 70),Z4106,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1837,Z2659⟩,⟨⟨Z501,Z3825,Z501,Z501⟩,(R Z1316 u89 89),Z2042,(R u63 Z2823 63)⟩,⟨⟨(R u70 Z670 70),Z3927,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1494 32),Z2265,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3470,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z933 84),Z4023,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1742,Z2545⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3696,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1127 7),Z4124,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1886,Z2687⟩,⟨⟨Z532,Z3860,Z532,Z532⟩,(R Z1348 u59 59),(R u57 Z2080 57),Z2863⟩,⟨⟨(R u71 Z717 71),Z3947,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1534,(R u125 Z2318 125),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3545,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z994 84),Z4057,(R u84 Z994 84),(R u84 Z994 84)⟩,Z1773,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z421,Z3742,Z421,Z421⟩,⟨(R u32 Z1172 32),(R Z4142 u53 53),(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u70 Z1944 70),Z2767⟩,⟨⟨Z576,Z3883,Z576,Z576⟩,(R u32 Z1388 32),Z2170,Z2897⟩,⟨⟨Z761,Z3965,Z761,Z761⟩,(R (R Z1582 u96 96) u127 127),(R u46 Z2346 46),Z3321⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3589,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1053 u69 69),Z4075,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1803,Z2630⟩,⟨⟨Z466,Z3778,Z466,Z466⟩,⟨Z1269,Z4162,Z1269,Z1269⟩,(R u71 Z1999 71),Z2792⟩,⟨⟨(R Z627 u69 69),Z3909,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1451 u61 61),(R (R Z2222 u105 105) u123 123),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z811 1),Z3985,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R u32 Z1612 32) u64 64),(R u63 Z2399 63),Z3359⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3427,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z889,Z4007,Z889,Z889⟩,Z1716,(R Z2482 u110 110)⟩,⟨⟨(R u71 Z309 71),Z3645,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1100 70),Z4110,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1841,Z2675⟩,⟨⟨Z507,Z3829,Z507,Z507⟩,(R (R Z1320 u89 89) u122 122),Z2051,Z2835⟩,⟨⟨Z686,Z3931,Z686,Z686⟩,Z1500,Z2269,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3491,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z942,(R Z4027 u53 53),Z942,Z942⟩,Z1746,Z2554⟩,⟨⟨(R u1 Z370 1),Z3708,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1139 71),Z4128,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1902 u69 69),(R u84 Z2691 84)⟩,⟨⟨(R Z550 u44 44),Z3864,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1371 u89 89) u123 123),Z2117,Z2878⟩,⟨⟨(R u71 Z726 71),Z3951,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1539 32),(R u46 Z2332 46),Z3301⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3563,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1001 84),Z4061,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1778,Z2594⟩,⟨⟨Z437,Z3749,Z437,Z437⟩,⟨(R u84 Z1196 84),Z4147,(R u84 Z1196 84),(R u84 Z1196 84)⟩,Z1958,(R Z2776 u53 53)⟩,⟨⟨Z580,Z3895,Z580,Z580⟩,Z1404,(R Z2192 u44 44),Z2905⟩,⟨⟨(R Z786 u96 96),(R Z3969 u53 53),(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1589 32),(R u46 Z2353 46),Z3325⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3602,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1063 6),Z4081,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1821 u44 44),(R Z2643 u113 113)⟩,⟨⟨Z473,Z3786,Z473,Z473⟩,Z1275,(R u71 Z2004 71),Z2797⟩,⟨⟨(R u6 Z638 6),Z3915,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u125 Z1458 125),Z2253,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3991,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u1 Z1656 1),Z2410,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3436,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z916,Z4011,Z916,Z916⟩,Z1722,Z2486⟩,⟨⟨(R u71 Z313 71),Z3654,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1110,Z4115,Z1110,Z1110⟩,Z1848,Z2679⟩,⟨⟨Z516,Z3835,Z516,Z516⟩,Z1330,Z2061,Z2844⟩,⟨⟨(R u7 Z695 7),Z3935,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1514,Z2274,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z88,Z3501,Z88,Z88⟩,⟨(R u84 Z980 84),Z4048,(R u84 Z980 84),(R u84 Z980 84)⟩,Z1752,(R Z2563 u58 58)⟩,⟨⟨(R u1 Z379 1),Z3715,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1148 71),Z4133,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u46 (R u6 Z1920 6) 46),(R u125 Z2728 125)⟩,⟨⟨Z554,Z3874,Z554,Z554⟩,Z1375,(R u46 Z2135 46),(R Z2884 u64 64)⟩,⟨⟨Z735,Z3957,Z735,Z735⟩,(R u63 (R u32 Z1544 32) 63),(R u46 Z2336 46),(R (R Z3312 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3569,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1006,Z4067,Z1006,Z1006⟩,Z1786,Z2607⟩,⟨⟨Z450,Z3758,Z450,Z450⟩,⟨(R u57 Z1223 57),Z4151,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1976 7),Z2781⟩,⟨⟨(R Z601 u5 5),Z3899,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1411,(R Z2196 u59 59),Z2909⟩,⟨⟨(R u1 Z795 1),Z3973,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1595 32),Z2387,Z3333⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3616,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1071 6),(R Z4085 u53 53),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1825 u44 44),Z2647⟩,⟨⟨Z480,Z3792,Z480,Z480⟩,(R Z1291 u58 58),Z2019,Z2804⟩,⟨⟨(R u6 Z647 6),Z3919,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1483 32),Z2257,Z3098⟩,⟨⟨(R Z866 u20 20),Z3995,(R Z866 u20 20),(R Z866 u20 20)⟩,(R u65 Z1679 65),Z2419,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3443,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z926 84),Z4018,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1731,(R u57 Z2497 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3663,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1120 7),Z4119,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1875 u5 5) u53 53),(R u84 Z2683 84)⟩,⟨⟨Z526,Z3841,Z526,Z526⟩,(R Z1344 u59 59),(R u57 Z2072 57),(R Z2856 u127 127)⟩,⟨⟨(R u7 Z703 7),Z3941,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1529 u96 96),(R u46 Z2280 46),(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3521,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z986 84),Z4053,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1763,Z2579⟩,⟨⟨(R u65 Z396 65),Z3721,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1155 71),Z4137,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u46 (R u6 Z1925 6) 46),Z2753⟩,⟨⟨Z568,Z3879,Z568,Z568⟩,(R u32 Z1381 32),(R (R (R Z2166 u105 105) u110 110) u122 122),Z2889⟩,⟨⟨(R u32 Z749 32),Z3961,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u63 Z1552 63),(R u46 Z2341 46),Z3317⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3575,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1041,Z4071,Z1041,Z1041⟩,Z1797,(R Z2619 u59 59)⟩,⟨⟨Z457,Z3762,Z457,Z457⟩,⟨(R u57 Z1231 57),Z4156,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u71 Z1991 71),Z2785⟩,⟨⟨Z610,Z3903,Z610,Z610⟩,(R u84 Z1421 84),(R (R Z2217 u105 105) u123 123),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z804 1),Z3979,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1608 32),(R u63 Z2392 63),Z3341⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3623,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1077 6),Z4102,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1829,Z2652⟩,⟨⟨Z493,Z3817,Z493,Z493⟩,(R Z1295 u58 58),Z2033,Z2812⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3923,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1490,Z2261,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u84 Z873 84),Z3999,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1696,(R Z2434 u127 127),Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3422,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z882 84),Z4004,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1707,Z2467⟩,⟨⟨(R u71 Z302 71),Z3641,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1095 70),Z4107,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1838,Z2661⟩,⟨⟨Z503,Z3826,Z503,Z503⟩,(R (R Z1317 u89 89) u122 122),Z2043,(R u63 Z2824 63)⟩,⟨⟨(R u70 Z673 70),Z3928,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1496 32),Z2266,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3472,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z935,Z4024,Z935,Z935⟩,Z1743,Z2548⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3697,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1129 7),Z4125,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1895,(R u84 Z2688 84)⟩,⟨⟨Z533,Z3861,Z533,Z533⟩,Z1354,(R u57 Z2081 57),Z2869⟩,⟨⟨(R u71 Z720 71),Z3948,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1535 32),(R (R Z2324 u105 105) u110 110),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨Z141,Z3546,Z141,Z141⟩,⟨(R u84 Z998 84),(R Z4058 u53 53),(R u84 Z998 84),(R u84 Z998 84)⟩,Z1774,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z424,Z3743,Z424,Z424⟩,⟨(R u32 Z1178 32),Z4143,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u70 Z1947 70),Z2768⟩,⟨⟨Z577,Z3884,Z577,Z577⟩,Z1391,Z2181,Z2899⟩,⟨⟨Z769,Z3966,Z769,Z769⟩,(R (R Z1583 u96 96) u127 127),(R u46 Z2348 46),Z3322⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3591,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1055 u69 69),Z4078,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1812,Z2639⟩,⟨⟨Z468,Z3780,Z468,Z468⟩,⟨Z1271,Z4163,Z1271,Z1271⟩,(R u71 Z2000 71),Z2793⟩,⟨⟨(R Z630 u69 69),Z3910,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1452 u61 61),Z2250,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z821 65),Z3986,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R u32 Z1613 32) u64 64),(R u63 Z2401 63),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3432,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z896,Z4008,Z896,Z896⟩,Z1718,(R Z2483 u110 110)⟩,⟨⟨(R u71 Z310 71),Z3651,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1102 70),Z4111,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1842,Z2676⟩,⟨⟨Z510,Z3830,Z510,Z510⟩,(R Z1321 u122 122),Z2054,Z2836⟩,⟨⟨(R u7 Z688 7),Z3932,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1506,Z2270,(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3495,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z950,Z4028,Z950,Z950⟩,Z1748,Z2557⟩,⟨⟨(R u1 Z373 1),Z3710,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1142 71),Z4129,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1904 u69 69),(R u84 Z2692 84)⟩,⟨⟨(R Z551 u44 44),Z3866,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R Z1372 u89 89) u123 123),(R u46 Z2122 46),(R Z2880 u64 64)⟩,⟨⟨(R u71 Z729 71),Z3952,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1540 32),(R u46 Z2333 46),Z3302⟩⟩,⟨⟨⟨Z189,Z3564,Z189,Z189⟩,⟨(R u84 Z1002 84),Z4063,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1780,Z2595⟩,⟨⟨Z440,Z3750,Z440,Z440⟩,⟨(R u84 Z1202 84),(R Z4148 u53 53),(R u84 Z1202 84),(R u84 Z1202 84)⟩,(R u7 Z1965 7),(R Z2777 u53 53)⟩,⟨⟨Z590,Z3896,Z590,Z590⟩,Z1405,(R (R Z2193 u44 44) u59 59),Z2906⟩,⟨⟨(R Z789 u96 96),(R Z3970 u53 53),(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1590 32),Z2382,Z3327⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3613,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1065 6),Z4082,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1822,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z474,Z3787,Z474,Z474⟩,Z1277,Z2005,Z2800⟩,⟨⟨(R u6 Z641 6),Z3916,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1475 u89 89),Z2254,Z3095⟩,⟨⟨Z845,Z3992,Z845,Z845⟩,Z1661,Z2412,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3437,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z919 u20 20),Z4012,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1724,(R Z2487 u110 110)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3656,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1113 7),Z4116,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1849,(R u84 Z2680 84)⟩,⟨⟨Z519,Z3837,Z519,Z519⟩,Z1333,Z2063,Z2845⟩,⟨⟨(R u7 Z697 7),Z3936,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1525,Z2275,(R u125 Z3186 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3505,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z981 84),Z4049,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1754,(R Z2565 u58 58)⟩,⟨⟨(R u1 Z382 1),Z3716,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1150 71),Z4134,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1921 6),(R u125 Z2735 125)⟩,⟨⟨Z556,Z3875,Z556,Z556⟩,(R u32 Z1376 32),(R (R Z2141 u44 44) u58 58),(R Z2885 u64 64)⟩,⟨⟨Z739,Z3958,Z739,Z739⟩,(R u63 Z1547 63),(R u46 Z2337 46),(R (R Z3313 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3570,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4068,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1789,(R Z2615 u59 59)⟩,⟨⟨Z451,Z3759,Z451,Z451⟩,⟨(R u57 Z1225 57),(R Z4153 u53 53),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1977 7),Z2782⟩,⟨⟨(R Z602 u5 5),Z3900,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u84 Z1415 84),Z2203,Z2910⟩,⟨⟨(R u1 Z798 1),Z3974,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1599 32),(R u63 Z2388 63),Z3335⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3618,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1073 6),Z4086,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1826,Z2648⟩,⟨⟨Z481,Z3810,Z481,Z481⟩,(R Z1292 u58 58),Z2023,Z2805⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3920,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R u32 Z1484 32),Z2258,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z868 u20 20),Z3996,(R Z868 u20 20),(R Z868 u20 20)⟩,(R (R Z1687 u105 105) u113 113),Z2421,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3445,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z928 84),Z4020,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1733,(R u57 Z2502 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3670,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1122 7),Z4120,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1876 u5 5) u53 53),Z2684⟩,⟨⟨Z527,Z3854,Z527,Z527⟩,(R Z1345 u59 59),(R u57 Z2074 57),(R Z2858 u127 127)⟩,⟨⟨(R u7 Z704 7),Z3942,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1530 u96 96),(R u46 Z2283 46),(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3522,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z988 84),Z4054,(R u84 Z988 84),(R u84 Z988 84)⟩,Z1768,Z2583⟩,⟨⟨(R u65 Z399 65),Z3722,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1156 71),Z4138,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1935 70),Z2764⟩,⟨⟨Z569,Z3880,Z569,Z569⟩,(R u32 Z1382 32),(R (R Z2167 u105 105) u122 122),Z2893⟩,⟨⟨(R u32 Z751 32),Z3962,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u63 Z1553 63),(R u46 Z2342 46),Z3318⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3577,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1043,(R Z4072 u53 53),Z1043,Z1043⟩,Z1798,(R Z2620 u59 59)⟩,⟨⟨Z459,Z3763,Z459,Z459⟩,⟨(R u57 Z1232 57),(R Z4158 u53 53),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u71 Z1993 71),Z2786⟩,⟨⟨Z613,Z3904,Z613,Z613⟩,(R Z1424 u96 96),(R (R Z2219 u105 105) u123 123),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z806 1),Z3980,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R u32 Z1609 32) u64 64),(R u63 Z2394 63),Z3351⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3627,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1086 70),Z4103,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1831,Z2653⟩,⟨⟨Z495,Z3818,Z495,Z495⟩,Z1306,Z2034,Z2813⟩,⟨⟨(R u70 Z661 70),Z3924,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1491,Z2262,(R Z3103 u123 123)⟩,⟨⟨(R u84 Z875 84),Z4000,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1699,Z2435,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3424,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z884 84),(R Z4005 u53 53),(R u84 Z884 84),(R u84 Z884 84)⟩,Z1710,Z2469⟩,⟨⟨(R u71 Z303 71),Z3642,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1097 70),(R Z4108 u53 53),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1839,Z2664⟩,⟨⟨Z504,Z3827,Z504,Z504⟩,(R (R Z1318 u89 89) u122 122),Z2045,(R Z2829 u53 53)⟩,⟨⟨(R u70 Z676 70),(R Z3929 u53 53),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1497 32),Z2267,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3488,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z937,Z4025,Z937,Z937⟩,Z1744,Z2551⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3703,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1130 7),Z4126,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1900 u69 69),(R u84 Z2689 84)⟩,⟨⟨Z538,Z3862,Z538,Z538⟩,Z1365,(R u57 Z2083 57),Z2872⟩,⟨⟨(R u71 Z721 71),Z3949,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1537 32),(R u46 Z2330 46),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3547,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z999 84),Z4059,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1775,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z431,Z3745,Z431,Z431⟩,⟨(R Z1186 u20 20),Z4144,(R Z1186 u20 20),(R Z1186 u20 20)⟩,(R u70 Z1950 70),Z2770⟩,⟨⟨Z578,Z3885,Z578,Z578⟩,(R u32 Z1394 32),Z2188,Z2901⟩,⟨⟨Z772,Z3967,Z772,Z772⟩,(R (R Z1584 u96 96) u127 127),(R u46 Z2351 46),Z3323⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3593,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1057,Z4079,Z1057,Z1057⟩,Z1818,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z469,Z3782,Z469,Z469⟩,⟨Z1272,Z4165,Z1272,Z1272⟩,(R u71 Z2002 71),Z2794⟩,⟨⟨Z633,Z3911,Z633,Z633⟩,(R Z1453 u61 61),Z2251,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z824 65),Z3987,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1644 1),Z2404,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3433,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z898,Z4009,Z898,Z898⟩,Z1720,(R Z2484 u110 110)⟩,⟨⟨(R u71 Z311 71),Z3652,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1103 70),Z4113,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1846,(R u84 Z2677 84)⟩,⟨⟨Z512,Z3831,Z512,Z512⟩,Z1322,Z2059,Z2838⟩,⟨⟨(R u7 Z691 7),Z3933,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1512,Z2271,Z3158⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3498,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z978 84),Z4029,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1749,Z2560⟩,⟨⟨(R u1 Z376 1),Z3712,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1144 71),Z4130,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1905,(R u84 Z2693 84)⟩,⟨⟨(R Z552 u44 44),Z3868,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1373 u123 123),(R u46 Z2124 46),(R Z2881 u64 64)⟩,⟨⟨(R u71 Z730 71),Z3955,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u63 (R u32 Z1541 32) 63),(R u46 Z2334 46),Z3304⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3566,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u84 Z1003 84),Z4065,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1783,Z2601⟩,⟨⟨Z442,Z3756,Z442,Z442⟩,⟨(R Z1213 u96 96),Z4149,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u7 Z1967 7),(R Z2778 u53 53)⟩,⟨⟨Z596,Z3897,Z596,Z596⟩,(R u84 Z1409 84),(R (R Z2194 u44 44) u59 59),Z2907⟩,⟨⟨(R Z790 u96 96),Z3971,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1592 32),Z2383,Z3328⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3614,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1067 6),Z4083,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1823 u44 44),(R Z2645 u123 123)⟩,⟨⟨Z477,Z3789,Z477,Z477⟩,Z1283,Z2011,Z2801⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3917,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1481,Z2255,Z3096⟩,⟨⟨Z854,Z3993,Z854,Z854⟩,(R u65 Z1670 65),Z2413,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3439,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z921 u20 20),Z4016,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1727,(R u57 Z2490 57)⟩,⟨⟨Z315,Z3658,Z315,Z315⟩,⟨(R u7 Z1116 7),Z4117,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1850,Z2681⟩,⟨⟨Z521,Z3839,Z521,Z521⟩,Z1334,(R u57 Z2067 57),(R Z2853 u127 127)⟩,⟨⟨(R u7 Z700 7),Z3939,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1526,Z2276,(R u125 Z3188 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3517,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z982 84),Z4051,(R u84 Z982 84),(R u84 Z982 84)⟩,Z1757,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z383 1),Z3718,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1152 71),(R Z4135 u53 53),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u46 (R u6 Z1923 6) 46),(R u125 Z2740 125)⟩,⟨⟨Z557,Z3876,Z557,Z557⟩,Z1378,Z2158,Z2887⟩,⟨⟨(R u32 Z745 32),Z3959,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u63 Z1549 63),(R u46 Z2339 46),(R (R Z3314 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3572,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1031,Z4069,Z1031,Z1031⟩,Z1794,(R Z2616 u59 59)⟩,⟨⟨Z453,Z3760,Z453,Z453⟩,⟨(R u57 Z1226 57),Z4154,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1978 7),Z2783⟩,⟨⟨Z607,Z3901,Z607,Z607⟩,(R u84 Z1416 84),Z2205,Z2911⟩,⟨⟨(R u1 Z800 1),Z3975,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1601 32),Z2389,Z3337⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3619,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1074 6),Z4087,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1827,Z2649⟩,⟨⟨Z484,Z3811,Z484,Z484⟩,(R Z1293 u58 58),Z2025,Z2806⟩,⟨⟨(R u6 Z650 6),Z3921,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1485 32),Z2259,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z871 u20 20),Z3997,(R Z871 u20 20),(R Z871 u20 20)⟩,Z1693,(R Z2432 u127 127),Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3446,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z929 84),Z4021,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1736,(R u57 Z2503 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3689,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1124 7),Z4121,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1879,Z2685⟩,⟨⟨Z528,Z3858,Z528,Z528⟩,(R Z1346 u59 59),(R u57 Z2076 57),Z2859⟩,⟨⟨(R u7 Z706 7),Z3943,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1531 u96 96),Z2289,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3524,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z990 84),Z4055,(R u84 Z990 84),(R u84 Z990 84)⟩,Z1769,Z2586⟩,⟨⟨(R u65 Z405 65),Z3724,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1158,Z4140,Z1158,Z1158⟩,(R u70 Z1938 70),Z2765⟩,⟨⟨Z574,Z3881,Z574,Z574⟩,Z1385,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2894⟩,⟨⟨(R u32 Z755 32),Z3963,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1571,(R u46 Z2343 46),Z3319⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3578,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1048,Z4073,Z1048,Z1048⟩,Z1799,Z2626⟩,⟨⟨Z460,Z3775,Z460,Z460⟩,⟨(R u57 Z1234 57),(R Z4159 u53 53),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1994 71),Z2790⟩,⟨⟨Z618,Z3907,Z618,Z618⟩,Z1428,(R (R Z2220 u105 105) u123 123),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u1 Z808 1),Z3983,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R u32 Z1610 32) u64 64),(R u63 Z2396 63),Z3352⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3632,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1089 70),Z4104,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1832,Z2655⟩,⟨⟨Z496,Z3823,Z496,Z496⟩,Z1309,Z2035,(R u63 Z2814 63)⟩,⟨⟨(R u70 Z664 70),Z3925,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1492 32),Z2263,(R Z3104 u122 122)⟩,⟨⟨Z876,Z4001,Z876,Z876⟩,Z1701,(R u46 Z2437 46),Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3425,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z886 84),(R Z4006 u53 53),(R u84 Z886 84),(R u84 Z886 84)⟩,Z1715,Z2471⟩,⟨⟨(R u71 Z308 71),Z3644,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1099 70),Z4109,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1840,Z2674⟩,⟨⟨Z506,Z3828,Z506,Z506⟩,(R (R Z1319 u89 89) u122 122),Z2048,Z2833⟩,⟨⟨(R Z682 u110 110),(R Z3930 u53 53),(R Z682 u110 110),(R Z682 u110 110)⟩,Z1499,Z2268,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3489,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z939,Z4026,Z939,Z939⟩,Z1745,Z2553⟩,⟨⟨Z368,Z3707,Z368,Z368⟩,⟨Z1132,(R Z4127 u53 53),Z1132,Z1132⟩,(R Z1901 u69 69),Z2690⟩,⟨⟨(R Z549 u44 44),Z3863,(R Z549 u44 44),(R Z549 u44 44)⟩,(R (R Z1370 u89 89) u123 123),Z2086,Z2875⟩,⟨⟨(R u71 Z723 71),Z3950,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u63 (R u32 Z1538 32) 63),(R u46 Z2331 46),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3550,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1000 84),Z4060,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1777,(R Z2593 u122 122)⟩,⟨⟨Z433,Z3746,Z433,Z433⟩,⟨Z1193,Z4145,Z1193,Z1193⟩,(R Z1952 u110 110),Z2771⟩,⟨⟨Z579,Z3886,Z579,Z579⟩,(R u84 Z1403 84),(R (R Z2191 u44 44) u59 59),Z2902⟩,⟨⟨Z778,Z3968,Z778,Z778⟩,(R (R Z1585 u96 96) u127 127),(R u46 Z2352 46),Z3324⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3596,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1060 6),Z4080,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1820 u44 44),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z472,Z3784,Z472,Z472⟩,Z1274,(R u71 Z2003 71),Z2796⟩,⟨⟨(R u6 Z635 6),Z3912,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1454 u61 61),Z2252,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R u65 Z830 65),Z3988,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1653 1),Z2409,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3434,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z913,Z4010,Z913,Z913⟩,Z1721,(R Z2485 u110 110)⟩,⟨⟨(R u71 Z312 71),Z3653,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1105,Z4114,Z1105,Z1105⟩,Z1847,Z2678⟩,⟨⟨Z513,Z3833,Z513,Z513⟩,Z1325,Z2060,Z2839⟩,⟨⟨(R u7 Z694 7),Z3934,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1513,Z2272,(R u46 Z3178 46)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3500,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z979 84),Z4030,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1751,(R Z2562 u58 58)⟩,⟨⟨(R u1 Z377 1),Z3713,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1146 71),Z4132,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1918 6),Z2694⟩,⟨⟨(R Z553 u44 44),Z3873,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R Z1374 u89 89) u123 123),Z2126,(R Z2883 u64 64)⟩,⟨⟨(R u71 Z732 71),Z3956,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u63 (R u32 Z1543 32) 63),(R u46 Z2335 46),Z3307⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3568,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1004,Z4066,Z1004,Z1004⟩,Z1784,Z2606⟩,⟨⟨Z443,Z3757,Z443,Z443⟩,⟨(R u57 Z1220 57),Z4150,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1968 7),Z2780⟩,⟨⟨Z599,Z3898,Z599,Z599⟩,(R u84 Z1410 84),(R (R Z2195 u44 44) u59 59),Z2908⟩,⟨⟨(R Z791 u96 96),Z3972,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 Z1593 32),(R u63 Z2385 63),Z3331⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3615,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1069 6),Z4084,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1824 u44 44),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z478,Z3791,Z478,Z478⟩,Z1286,Z2016,Z2803⟩,⟨⟨(R u6 Z644 6),Z3918,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1482 32),Z2256,Z3097⟩,⟨⟨Z863,Z3994,Z863,Z863⟩,(R u65 Z1673 65),Z2415,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3441,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z925 84),Z4017,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1730,(R u57 Z2496 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3660,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1118 7),(R Z4118 u53 53),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1851,(R u84 Z2682 84)⟩,⟨⟨Z522,Z3840,Z522,Z522⟩,Z1339,(R u57 Z2070 57),(R Z2854 u127 127)⟩,⟨⟨(R u7 Z701 7),Z3940,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1528 u96 96),(R u46 Z2277 46),Z3199⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3519,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z985 84),Z4052,(R u84 Z985 84),(R u84 Z985 84)⟩,Z1760,(R Z2567 u58 58)⟩,⟨⟨(R u1 Z386 1),Z3719,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1153 71),Z4136,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1924 6),(R Z2749 u113 113)⟩,⟨⟨Z560,Z3877,Z560,Z560⟩,Z1379,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2888⟩,⟨⟨Z746,Z3960,Z746,Z746⟩,(R u63 Z1550 63),(R u46 Z2340 46),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3574,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1035,Z4070,Z1035,Z1035⟩,Z1795,(R Z2618 u59 59)⟩,⟨⟨Z454,Z3761,Z454,Z454⟩,⟨(R u57 Z1229 57),Z4155,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u71 Z1988 71),Z2784⟩,⟨⟨Z609,Z3902,Z609,Z609⟩,Z1417,Z2214,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z802 1),Z3976,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1604 32),(R u63 Z2390 63),Z3339⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3620,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1076 6),Z4088,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1828,Z2650⟩,⟨⟨Z490,Z3816,Z490,Z490⟩,(R Z1294 u58 58),Z2028,(R u63 Z2811 63)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3922,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1488,Z2260,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u84 Z872 84),Z3998,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1695,(R Z2433 u127 127),Z3388⟩⟩⟩,⟨⟨⟨⟨Z35,Z3469,Z35,Z35⟩,⟨(R u84 Z931 84),Z4022,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1741,Z2541⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3690,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1126 7),Z4123,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1883,(R u84 Z2686 84)⟩,⟨⟨Z530,Z3859,Z530,Z530⟩,(R Z1347 u59 59),(R u57 Z2078 57),Z2862⟩,⟨⟨(R u71 Z714 71),Z3944,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1533 u96 96),(R Z2302 u61 61),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3540,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z992 84),Z4056,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1772,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3735,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1163,Z4141,Z1163,Z1163⟩,(R u70 Z1941 70),Z2766⟩,⟨⟨Z575,Z3882,Z575,Z575⟩,(R u32 Z1387 32),(R (R Z2169 u110 110) u122 122),Z2895⟩,⟨⟨(R u32 Z758 32),Z3964,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1572,(R u46 Z2345 46),Z3320⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3579,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1051 u69 69),Z4074,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1800,Z2627⟩,⟨⟨Z463,Z3776,Z463,Z463⟩,⟨(R u57 Z1235 57),(R Z4160 u53 53),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1997 71),Z2791⟩,⟨⟨Z619,Z3908,Z619,Z619⟩,(R Z1450 u61 61),(R Z2221 u123 123),Z3052⟩,⟨⟨(R u1 Z809 1),Z3984,(R u1 Z809 1),(R u1 Z809 1)⟩,(R (R u32 Z1611 32) u64 64),(R u63 Z2398 63),Z3353⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3633,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1091 70),Z4105,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1834,Z2658⟩,⟨⟨Z500,Z3824,Z500,Z500⟩,Z1312,Z2038,(R u63 Z2815 63)⟩,⟨⟨(R u70 Z667 70),Z3926,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1493 32),Z2264,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z878,Z4002,Z878,Z878⟩,Z1704,(R u46 Z2439 46),Z3415⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
