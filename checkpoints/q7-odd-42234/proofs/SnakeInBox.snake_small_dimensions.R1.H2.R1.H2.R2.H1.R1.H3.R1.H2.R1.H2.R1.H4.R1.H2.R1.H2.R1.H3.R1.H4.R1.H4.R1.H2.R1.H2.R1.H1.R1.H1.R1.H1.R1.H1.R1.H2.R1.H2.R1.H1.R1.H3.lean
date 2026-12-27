import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 9445818464107210014896) (lf 286739) (lf 286739)) (node (lf 95119098552483) (lf 3359103) (lf 95119098552483) (lf 95119098552483)) (lf 1144019321196232862) (lf 9150562459341049888920)) (node (node (lf 1695919) (lf 3195139) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 15033491552) (lf 129204227498147) (lf 129204227498147)) (lf 7822338331541218279556) (lf 140202833862875)) (node (node (lf 18143619768341) (lf 3408169) (lf 18143619768341) (lf 18143619768341)) (node (lf 132504104607917) (lf 116559507521576) (lf 132504104607917) (lf 132504104607917)) (lf 120410282221763) (lf 196819964190758)) (node (node (lf 14832607389) (lf 3473751) (lf 14832607389) (lf 14832607389)) (node (lf 4228341803) (lf 125358553464916) (lf 4228341803) (lf 4228341803)) (lf 132506252353741) (lf 132507057823949))) (node (node (node (lf 172037) (lf 140754200363192) (lf 172037) (lf 172037)) (node (lf 2751782947) (lf 12482723845) (lf 2751782947) (lf 2751782947)) (lf 141300197744825) (lf 1810525)) (node (node (lf 10134659219) (lf 3326217) (lf 10134659219) (lf 10134659219)) (node (lf 7315234853) (lf 12080783412) (lf 7315234853) (lf 7315234853)) (lf 113812943986883) (lf 1843297)) (node (node (lf 119307817394325) (lf 3408183) (lf 119307817394325) (lf 119307817394325)) (node (lf 103366442524820) (lf 119858847760436) (lf 103366442524820) (lf 103366442524820)) (lf 7315628109) (lf 128108608659625)) (node (node (lf 14966579355) (lf 3514795) (lf 14966579355) (lf 14966579355)) (node (lf 33539064504349) (lf 123159932829786) (lf 33539064504349) (lf 33539064504349)) (lf 981902380739608722) (lf 13503521126143398363182))) (node (node (node (lf 1122313) (lf 1711436585126035516) (lf 1122313) (lf 1122313)) (node (lf 1035923583015338118) (lf 15435874309) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 9445602263833815416992) (lf 105181121531399715726917660)) (node (node (lf 83418980732527781374738436) (lf 3178773) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 15302008932) (lf 7449485359) (lf 7449485359)) (lf 44535120453641) (lf 141302345490641)) (node (node (lf 10404224882845128286226) (lf 3506497) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362543129) (lf 126456320278586) (lf 4362543129) (lf 4362543129)) (lf 6375989319) (lf 136904835670185)) (node (node (lf 106113677910169) (lf 3309933) (lf 106113677910169) (lf 106113677910169)) (node (lf 103916399665309) (lf 15705342052) (lf 103916399665309) (lf 103916399665309)) (lf 188022327394326) (lf 140203773485231))) (node (node (node (lf 1417349) (lf 141304358969569) (lf 1417349) (lf 1417349)) (node (lf 128104984289445) (lf 10201653272) (lf 128104984289445) (lf 128104984289445)) (lf 46734412161093) (lf 53332690034719)) (node (node (lf 2080579607) (lf 3211553) (lf 2080579607) (lf 2080579607)) (node (lf 35737416622121) (lf 109961363914776) (lf 35737416622121) (lf 35737416622121)) (lf 128107668906181) (lf 195720318328900)) (node (node (lf 2214830107) (lf 3490121) (lf 2214830107) (lf 2214830107)) (node (lf 106115288703129) (lf 12885917760) (lf 106115288703129) (lf 106115288703129)) (lf 53331750412361) (lf 1941613)) (node (node (lf 11476967587) (lf 3408249) (lf 11476967587) (lf 11476967587)) (node (lf 69823350956079) (lf 16644014200) (lf 69823350956079) (lf 69823350956079)) (lf 136903762043081) (lf 13577312605488510795824)))) (node (node (node (node (lf 1204357) (lf 9445818463007429755056) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 1105925) (lf 125905692565667) (lf 125905692565667)) (lf 35738356162593) (lf 6376087579)) (node (node (lf 270353) (lf 3326211) (lf 270353) (lf 270353)) (node (lf 129205167055019) (lf 1917063) (lf 129205167055019) (lf 129205167055019)) (lf 8412670172896167501956) (lf 140202833862863)) (node (node (lf 10330428896601853558792) (lf 3522857) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8855301943827497320592) (lf 125355600674856) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129207314800843) (lf 131407277777095)) (node (node (lf 4228128799) (lf 3195229) (lf 4228128799) (lf 4228128799)) (node (lf 103916399583387) (lf 136353669906516) (lf 103916399583387) (lf 103916399583387)) (lf 8855446076609906966672) (lf 1080994218401956012))) (node (node (node (lf 1220741) (lf 1153058409375531192) (lf 1220741) (lf 1220741)) (node (lf 6912548903) (lf 13422362629) (lf 6912548903) (lf 6912548903)) (lf 141300197728441) (lf 53332555816989)) (node (node (lf 1237139) (lf 3260685) (lf 1237139) (lf 1237139)) (node (lf 12684992683) (lf 12886089792) (lf 12684992683) (lf 12684992683)) (lf 127007486189767) (lf 53332555735073)) (node (node (lf 101715631349897) (lf 3522871) (lf 101715631349897) (lf 101715631349897)) (node (lf 3825524759) (lf 15704948788) (lf 3825524759) (lf 3825524759)) (lf 15906480331) (lf 136904835915977)) (node (node (lf 8191210140627843104918) (lf 3424613) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311925) (lf 131956025983066) (lf 68723839311925) (lf 68723839311925)) (lf 186923151433748) (lf 140203907735787))) (node (node (node (lf 79791760605864921497911300) (lf 69826438225983) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 16107044869) (lf 26940786663433) (lf 26940786663433)) (lf 13356277955) (lf 121510733455565)) (node (node (lf 117110136283283) (lf 3211543) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702699) (lf 1917073) (lf 11879702699) (lf 11879702699)) (lf 1477220814650114056) (lf 141302345474209)) (node (node (lf 120407194837147) (lf 3490115) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639513) (lf 12483264570) (lf 8120639513) (lf 8120639513)) (lf 14027448523) (lf 9150634525732254580904)) (node (node (lf 123705863938201) (lf 3285391) (lf 123705863938201) (lf 123705863938201)) (node (lf 864795044787683484) (lf 139653278580836) (lf 864795044787683484) (lf 864795044787683484)) (lf 122610110881991) (lf 9372026984762366017710))) (node (node (node (lf 1679533) (lf 141304358772929) (lf 1679533) (lf 1679533)) (node (lf 128104984289417) (lf 12482723847) (lf 128104984289417) (lf 128104984289417)) (lf 97926090784102505085681668) (lf 69825498701903)) (node (node (lf 5838659603) (lf 3522851) (lf 5838659603) (lf 5838659603)) (node (lf 62125695672361) (lf 123155503644696) (lf 62125695672361) (lf 62125695672361)) (lf 128107668906121) (lf 130307766132933)) (node (node (lf 4093878293) (lf 3178833) (lf 4093878293) (lf 4093878293)) (node (lf 136901614280857) (lf 119860189937736) (lf 136901614280857) (lf 136901614280857)) (lf 62128917192781) (lf 68727060930637)) (node (node (lf 24741763391523) (lf 3506553) (lf 24741763391523) (lf 24741763391523)) (lf 8523341883) (lf 136904298930389) (lf 141303419363565)))) (node (node (node (node (lf 1335431) (lf 25233924152) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 1089553) (lf 125906229469349) (lf 125906229469349)) (lf 11806208975238511067168) (lf 14832853195)) (node (node (lf 1319057) (lf 3482023) (lf 1319057) (lf 1319057)) (node (lf 1053944579064430763) (lf 1015815) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56630151028807) (lf 140202699612367)) (node (node (lf 84122774184073) (lf 3309873) (lf 84122774184073) (lf 84122774184073)) (node (lf 33538661720085) (lf 136350717116456) (lf 33538661720085) (lf 33538661720085)) (lf 1053962173398212802) (lf 130857454854342)) (node (node (lf 6375596055) (lf 3277151) (lf 6375596055) (lf 6375596055)) (node (lf 855787295844155546) (lf 123159664394326) (lf 855787295844155546) (lf 855787295844155546)) (lf 1794261) (lf 69826572574823))) (node (node (node (lf 73735) (lf 1040475) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 14362001413) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115288670369) (lf 53332555767885)) (node (node (lf 29139004465171) (lf 3211535) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906250925) (lf 14228267092) (lf 15906250925) (lf 15906250925)) (lf 127008023109831) (lf 1585320401457250336)) (node (node (lf 7969822190145161576596) (lf 3211583) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 170428060712982) (lf 139650057355316) (lf 170428060712982) (lf 170428060712982)) (lf 14832738501) (lf 132506789388489)) (node (node (lf 53330676293663) (lf 3359079) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570810909) (lf 125359358771296) (lf 68723570810909) (lf 68723570810909)) (lf 14564368581) (lf 132507192058063))) (node (node (node (lf 7379454313395251101828) (lf 141304358756543) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920724719606218145800) (lf 1015813) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1630403) (lf 1008927827197329564)) (node (node (lf 117110136348821) (lf 3408153) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 1015825) (lf 11745452199) (lf 11745452199)) (lf 119310502125765) (lf 9445746397716005191888)) (node (node (lf 120407194820755) (lf 3342661) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339638497305) (lf 117660629778496) (lf 31339638497305) (lf 31339638497305)) (lf 13893198023) (lf 131407546245291)) (node (node (lf 8264866511433774596240) (lf 3408241) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1564735) (lf 15436054630) (lf 1564735) (lf 1564735)) (lf 999917878962077846) (lf 9372022478413690945710))) (node (node (node (lf 1302673) (lf 141303419248833) (lf 1302673) (lf 1302673)) (node (lf 8560081976655523119240) (lf 13422362631) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125907571876035) (lf 52232909938719)) (node (node (lf 118207768879251) (lf 3309861) (lf 118207768879251) (lf 118207768879251)) (node (lf 91882494582086001678942224) (lf 131951596797976) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8560262138234951729288) (lf 129757943210180)) (node (node (lf 10537361557) (lf 3391829) (lf 10537361557) (lf 10537361557)) (node (lf 136901614182553) (lf 15705112648) (lf 136901614182553) (lf 136901614182553)) (lf 101553901350691461298487312) (lf 13429734148748914294828)) (node (node (lf 55528357404707) (lf 3219847) (lf 55528357404707) (lf 55528357404707)) (lf 106115691405471) (lf 136903762026649) (lf 141303419347177)))) (node (node (node (node (lf 1597603) (lf 141303956185273) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 11274616837) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691421857) (lf 14967070875)) (node (node (lf 1543675923) (lf 3178761) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 10200743953) (lf 3288703013) (lf 3288703013)) (lf 56630687948871) (lf 9371954918371161194702)) (node (node (lf 119307817394327) (lf 3473717) (lf 119307817394327) (lf 119307817394327)) (node (lf 103916265447589) (lf 105565196386356) (lf 103916265447589) (lf 103916265447589)) (lf 6241787981) (lf 130857387475110)) (node (node (lf 12819112095) (lf 3408225) (lf 12819112095) (lf 12819112095)) (node (lf 35738222026805) (lf 131955757547606) (lf 35738222026805) (lf 35738222026805)) (lf 1761475) (lf 69826572574767))) (node (node (node (lf 1122439) (lf 8389501021) (lf 1122439) (lf 1122439)) (node (lf 127005338427555) (lf 15033171973) (lf 127005338427555) (lf 127005338427555)) (lf 9445602264933595545776) (lf 68725987057693)) (node (node (lf 46731190542357) (lf 3326223) (lf 46731190542357) (lf 46731190542357)) (node (lf 8707709976289488486564) (lf 14630920282) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8486466157489704943750) (lf 123710025212065)) (node (node (lf 1269787) (lf 3375425) (lf 1269787) (lf 1269787)) (node (lf 3825639465) (lf 117660227125306) (lf 3825639465) (lf 3825639465)) (lf 1695823) (lf 128108474212521)) (node (node (lf 53330676293657) (lf 3506535) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557187765) (lf 136354475212896) (lf 106115557187765) (lf 106115557187765)) (lf 1761367) (lf 140203773485287))) (node (node (node (lf 1286289) (lf 140754602934462) (lf 1286289) (lf 1286289)) (node (lf 101716168335497) (lf 1187847) (lf 101716168335497) (lf 101716168335497)) (lf 55530236715075) (lf 1826911)) (node (node (lf 7822230220957683957892) (lf 3522841) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452263) (lf 92369177608216) (lf 16040452263) (lf 16040452263)) (lf 128107668906183) (lf 9445746397715736690848)) (node (node (lf 981871590655615122) (lf 3375433) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524816023593) (lf 126456722931776) (lf 66524816023593) (lf 66524816023593)) (lf 16040714439) (lf 130857723322538)) (node (node (lf 1335331) (lf 3506545) (lf 1335331) (lf 1335331)) (node (lf 69823350956091) (lf 1917052) (lf 69823350956091) (lf 69823350956091)) (lf 119311441764505) (lf 62129856716849))) (node (node (node (lf 1433735) (lf 1157564758318907584) (lf 1433735) (lf 1433735)) (node (lf 1400875) (lf 14362001415) (lf 1400875) (lf 1400875)) (lf 117111747322053) (lf 105785658228184424395685918)) (node (node (lf 963853893275631750) (lf 3227943) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 132503030849705) (lf 98967321215016) (lf 132503030849705) (lf 132503030849705)) (lf 1486230763086635074) (lf 1062977070777794724)) (node (node (lf 12684894365) (lf 3539285) (lf 12684894365) (lf 12684894365)) (node (lf 1116994424494424216) (lf 139651399532616) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 132505178595529) (lf 132507057873101)) (node (node (lf 55528894308389) (lf 3441021) (lf 55528894308389) (lf 55528894308389)) (lf 140200551866543) (lf 136903761928345) (lf 132507057660081))))) (node (node (node (node (node (lf 548883) (lf 8892402629997261095088) (lf 548883) (lf 548883)) (node (lf 99517145063587) (lf 3383707) (lf 99517145063587) (lf 99517145063587)) (lf 1581121) (lf 9150593986187708924056)) (node (node (lf 927837191354318982) (lf 3219847) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167038635) (lf 15301927012) (lf 129205167038635) (lf 129205167038635)) (lf 8412634141899923931268) (lf 123710025195679)) (node (node (lf 18143619768329) (lf 3424553) (lf 18143619768329) (lf 18143619768329)) (node (lf 132504104607913) (lf 117659019165736) (lf 132504104607913) (lf 132504104607913)) (lf 129206375243971) (lf 196819494158374)) (node (node (lf 8117414157133615939732) (lf 3490135) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11584834534455803985946) (lf 126458065109076) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 132506252353737) (lf 132507057823917))) (node (node (node (lf 303109) (lf 140754200232120) (lf 303109) (lf 303109)) (node (lf 56627600613411) (lf 12483338298) (lf 56627600613411) (lf 56627600613411)) (lf 106115691323553) (lf 53332555817045)) (node (node (lf 10403094675) (lf 3178765) (lf 10403094675) (lf 10403094675)) (node (lf 7315365933) (lf 12482723857) (lf 7315365933) (lf 7315365933)) (lf 118210990497987) (lf 53332690051153)) (node (node (lf 101715094446217) (lf 3424567) (lf 101715094446217) (lf 101715094446217)) (node (lf 101167217803412) (lf 123157382692916) (lf 101167217803412) (lf 101167217803412)) (lf 14027432139) (lf 136905372803303)) (node (node (lf 12819095703) (lf 3539297) (lf 12819095703) (lf 12819095703)) (node (lf 68723570860085) (lf 125358956118106) (lf 68723570860085) (lf 68723570860085)) (lf 1744981) (lf 13503584177088541343790))) (node (node (node (lf 40134926082057) (lf 2089087) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 15436128358) (lf 1384489) (lf 1384489)) (lf 1597507) (lf 123709890978005)) (node (node (lf 99516071190675) (lf 3195157) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243495) (lf 15435874321) (lf 4228243495) (lf 4228243495)) (lf 44535120437257) (lf 123710025113761)) (node (node (lf 10404368998033204142098) (lf 3522881) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8120705081) (lf 15704997946) (lf 8120705081) (lf 8120705081)) (lf 7449731143) (lf 9150666052579048063176)) (node (node (lf 123705863954585) (lf 3342701) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557138605) (lf 131956697071716) (lf 106115557138605) (lf 106115557138605)) (lf 1540282755446259734) (lf 140203773452495))) (node (node (node (lf 1679493) (lf 141304358969537) (lf 1679493) (lf 1679493)) (node (lf 128105521160357) (lf 11275395112) (lf 128105521160357) (lf 128105521160357)) (lf 55530505183301) (lf 53332690001999)) (node (node (lf 47830836387863) (lf 3244321) (lf 47830836387863) (lf 47830836387863)) (node (lf 62125695688745) (lf 116558433779736) (lf 62125695688745) (lf 62125695688745)) (lf 119310502109321) (lf 195720318328868)) (node (node (lf 2214830101) (lf 3195211) (lf 2214830101) (lf 2214830101)) (node (lf 136902151184565) (lf 139650862661696) (lf 136902151184565) (lf 136902151184565)) (lf 62127843434569) (lf 68727060930661)) (node (node (lf 11476983971) (lf 3424633) (lf 11476983971) (lf 11476983971)) (node (lf 69823350956063) (lf 139654620758136) (lf 69823350956063) (lf 69823350956063)) (lf 119311441666201) (lf 1657386792661942320)))) (node (node (node (node (lf 1335429) (lf 2039929) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 1089543) (lf 125906229436579) (lf 125906229436579)) (lf 11806208975238779568176) (lf 12765570287955624935450)) (node (node (lf 401425) (lf 3350935) (lf 401425) (lf 401425)) (node (lf 129205167022243) (lf 16107044871) (lf 129205167022243) (lf 129205167022243)) (lf 1630279) (lf 140202833862815)) (node (node (lf 10330428900450345598984) (lf 3309867) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1482805) (lf 126455112319016) (lf 1482805) (lf 1482805)) (lf 129207314768067) (lf 131407277777063)) (node (node (lf 6375612447) (lf 3277149) (lf 6375612447) (lf 6375612447)) (node (lf 105015911211163) (lf 14228095060) (lf 105015911211163) (lf 105015911211163)) (lf 8855446076609906933904) (lf 1067481769849749676))) (node (node (node (lf 1351813) (lf 1040509) (lf 1351813) (lf 1351813)) (node (lf 56628003266595) (lf 13422862408) (lf 56628003266595) (lf 56628003266595)) (lf 106115557105825) (lf 51133398294605)) (node (node (lf 1220629) (lf 3293453) (lf 1220629) (lf 1220629)) (node (lf 15906218155) (lf 13422362641) (lf 15906218155) (lf 15906218155)) (lf 127008023060679) (lf 1585320401457348688)) (node (node (lf 119309428072601) (lf 3391803) (lf 119309428072601) (lf 119309428072601)) (node (lf 4228177943) (lf 131953475846196) (lf 4228177943) (lf 4228177943)) (lf 14027432133) (lf 136904835915945)) (node (node (lf 1318945) (lf 3457381) (lf 1318945) (lf 1318945)) (node (lf 68723839311917) (lf 136354072559706) (lf 68723839311917) (lf 68723839311917)) (lf 186922681532436) (lf 132507192090831))) (node (node (node (lf 110512261243017) (lf 1720444884026638398) (lf 110512261243017) (lf 110512261243017)) (node (lf 89462576903014139050622984) (lf 16107217008) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 13624713411) (lf 121510733455517)) (node (node (lf 99516339658901) (lf 3227927) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702695) (lf 16107044881) (lf 11879702695) (lf 11879702695)) (lf 1477224663142154248) (lf 123709622460577)) (node (node (lf 102814874558611) (lf 3178821) (lf 102814874558611) (lf 102814874558611)) (node (lf 35737953542185) (lf 139650460008506) (lf 35737953542185) (lf 35737953542185)) (lf 14027448519) (lf 9150666052579047833768)) (node (node (lf 123708011454621) (lf 3309935) (lf 123708011454621) (lf 123708011454621)) (node (lf 864795044787617948) (lf 15705358438) (lf 864795044787617948) (lf 864795044787617948)) (lf 14967038151) (lf 8855513644349823500462))) (node (node (node (lf 918828892453732484) (lf 141303956250849) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160329) (lf 12483354682) (lf 128105521160329) (lf 128105521160329)) (lf 97926681079912863791333380) (lf 69825498701855)) (node (node (lf 5838725143) (lf 3178789) (lf 5838725143) (lf 5838725143)) (node (lf 62126769446957) (lf 125354526933016) (lf 62126769446957) (lf 62126769446957)) (lf 8560262142083443769540) (lf 130307766132901)) (node (node (lf 6241361941) (lf 3211601) (lf 6241361941) (lf 6241361941)) (node (lf 106115288604825) (lf 123158724870216) (lf 106115288604825) (lf 106115288604825)) (lf 62128917192777) (lf 68727060930605)) (node (node (lf 29139809902627) (lf 3539321) (lf 29139809902627) (lf 29139809902627)) (lf 8523341871) (lf 123709622493337) (lf 132507192107217)))) (node (node (node (node (lf 1597575) (lf 25233924152) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 1187973) (lf 125906229502117) (lf 125906229502117)) (lf 11806208974138999439392) (lf 14832853147)) (node (node (lf 1450129) (lf 3514795) (lf 1450129) (lf 1450129)) (node (lf 1053944579064422562) (lf 1106044) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687899719) (lf 140202699612319)) (node (node (lf 119307280507029) (lf 3375413) (lf 119307280507029) (lf 119307280507029)) (node (lf 1387141674337476644) (lf 11275305000) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 1679437) (lf 130857454854310)) (node (node (lf 6375858207) (lf 3318163) (lf 6375858207) (lf 6375858207)) (node (lf 103366643761306) (lf 125358687682646) (lf 103366643761306) (lf 103366643761306)) (lf 1745091) (lf 62129856897103))) (node (node (node (lf 188423) (lf 1040443) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 14362386518) (lf 96218610196643) (lf 96218610196643)) (lf 141300197695665) (lf 68725987057749)) (node (node (lf 46731190509587) (lf 3244303) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992677) (lf 14362001425) (lf 12684992677) (lf 12684992677)) (lf 7896134315035445444742) (lf 1585320401323032608)) (node (node (lf 7969822186296669536392) (lf 3277119) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1396149973103722518) (lf 105565599039546) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 15906480325) (lf 132506789388457)) (node (node (lf 35736342732825) (lf 3408231) (lf 35736342732825) (lf 35736342732825)) (node (lf 95507501207548606221221916) (lf 126458870415456) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 14564368533) (lf 132507192058031))) (node (node (node (lf 368669) (lf 140203773386943) (lf 368669) (lf 368669)) (node (lf 10920724719606218129416) (lf 1089660) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1663171) (lf 1008927827197264028)) (node (node (lf 6641530511650192507012) (lf 3424537) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226795) (lf 1187964) (lf 12819226795) (lf 12819226795)) (lf 128106595147973) (lf 8302034753247350751392)) (node (node (lf 120409073901723) (lf 3162439) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524279119913) (lf 119859653066816) (lf 66524279119913) (lf 66524279119913)) (lf 14966972619) (lf 130307900137643)) (node (node (lf 8265006124671624773776) (lf 3441009) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4362592315) (lf 139653412798566) (lf 4362592315) (lf 4362592315)) (lf 123709622509781) (lf 1974385))) (node (node (node (lf 1433745) (lf 1157564758855909600) (lf 1433745) (lf 1433745)) (node (lf 8560118005452542083208) (lf 13422878792) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 117111747289283) (lf 69825364418639)) (node (node (lf 118208171548823) (lf 3326245) (lf 118208171548823) (lf 118208171548823)) (node (lf 91882494649641645491191824) (lf 136349643374616) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 8560262142083443769480) (lf 129757943210148)) (node (node (lf 12684861595) (lf 3424597) (lf 12684861595) (lf 12684861595)) (node (lf 864792845361676440) (lf 131954818023496) (lf 864792845361676440) (lf 864792845361676440)) (lf 114912858317001) (lf 13429788193594314162220)) (node (node (lf 55528894275619) (lf 3375485) (lf 55528894275619) (lf 55528894275619)) (lf 140200686117051) (lf 136904298930377) (lf 132507057856721)))) (node (node (node (node (lf 873787397950718084) (lf 141303956054201) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113757855876) (lf 11275378728) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 141300197744829) (lf 122610245001371)) (node (node (lf 1812111379) (lf 3211529) (lf 1812111379) (lf 1812111379)) (node (lf 4094042157) (lf 10201735192) (lf 4094042157) (lf 4094042157)) (lf 98530627489893313900199942) (lf 8265145767599913156766)) (node (node (lf 101715094462601) (lf 3506485) (lf 101715094462601) (lf 101715094462601)) (node (lf 101716973625493) (lf 109963242962996) (lf 101716973625493) (lf 101716973625493)) (lf 7315529805) (lf 132506789404901)) (node (node (lf 14966595743) (lf 3440993) (lf 14966595743) (lf 14966595743)) (node (lf 35738222026797) (lf 136353804124246) (lf 35738222026797) (lf 35738222026797)) (lf 1761427) (lf 69826438291535))) (node (node (node (lf 1237127) (lf 8389500989) (lf 1237127) (lf 1237127)) (node (lf 783718705347707014) (lf 15033475168) (lf 783718705347707014) (lf 783718705347707014)) (lf 9445602264933595545760) (lf 68725718556749)) (node (node (lf 46732801155093) (lf 3358995) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 15033171985) (lf 1433647) (lf 1433647)) (lf 1646665) (lf 123710025179345)) (node (node (lf 32437539397651) (lf 3408193) (lf 32437539397651) (lf 32437539397651)) (node (lf 3825639449) (lf 119859250413626) (lf 3825639449) (lf 3825639449)) (lf 5436465223) (lf 136905372803273)) (node (node (lf 87045020344130017658339344) (lf 3539303) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115557187757) (lf 15033401440) (lf 106115557187757) (lf 106115557187757)) (lf 52232641372183) (lf 131407411994831))) (node (node (node (lf 1417361) (lf 1153061708313116862) (lf 1417361) (lf 1417361)) (node (lf 128105521160359) (lf 1105937) (lf 128105521160359) (lf 128105521160359)) (lf 46734412128323) (lf 53332690034775)) (node (node (lf 1237015) (lf 3195163) (lf 1237015) (lf 1237015)) (node (lf 16040583343) (lf 98966247473176) (lf 16040583343) (lf 16040583343)) (lf 119310502125705) (lf 9445746396616225063072)) (node (node (lf 981886983952629915) (lf 3408201) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524816023577) (lf 15705047104) (lf 66524816023577) (lf 66524816023577)) (lf 16040845519) (lf 1071986469458493610)) (node (node (lf 2617548835) (lf 3539313) (lf 2617548835) (lf 2617548835)) (node (lf 4362592303) (lf 17047568510) (lf 4362592303) (lf 4362592303)) (lf 123709622509769) (lf 62129722499121))) (node (node (node (lf 1695879) (lf 1157561459784024256) (lf 1695879) (lf 1695879)) (node (lf 1342104577880981547) (lf 14362402902) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 125907840344261) (lf 105785658223678075989245982)) (node (node (lf 963857191877664902) (lf 3309863) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 132504104607919) (lf 102265856147496) (lf 132504104607919) (lf 132504104607919)) (lf 1486237360290627659) (lf 1892455)) (node (node (lf 14832378013) (lf 3359063) (lf 14832378013) (lf 14832378013)) (node (lf 1116998273120665752) (lf 117661971955796) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 132506252353743) (lf 132507057873069)) (node (node (lf 55528894341157) (lf 3473789) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866527) (lf 9150593986187843240136) (lf 141303419314385))))) (node (node (node (node (node (lf 548899) (lf 9445818464107209818288) (lf 548899) (lf 548899)) (node (lf 125905424130211) (lf 3441023) (lf 125905424130211) (lf 125905424130211)) (lf 35738356260913) (lf 1794139)) (node (node (lf 1187857) (lf 3227907) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 15436144742) (lf 102816082649251) (lf 102816082649251)) (lf 8412670170696942895236) (lf 123710025162959)) (node (node (lf 18143619751945) (lf 3457321) (lf 18143619751945) (lf 18143619751945)) (node (lf 7084346957107568115856) (lf 119858042454056) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 129207314784459) (lf 1612349146650951718)) (node (node (lf 1302559) (lf 3539287) (lf 1302559) (lf 1302559)) (node (lf 105016045559979) (lf 15705210964) (lf 105016045559979) (lf 105016045559979)) (lf 8265082710607389065360) (lf 1080994218402152652))) (node (node (node (lf 565253) (lf 136904768684216) (lf 565253) (lf 565253)) (node (lf 3154452519) (lf 12885426181) (lf 3154452519) (lf 3154452519)) (lf 141300197744817) (lf 53332555817037)) (node (node (lf 1220755) (lf 3195149) (lf 1220755) (lf 1220755)) (node (lf 11879686315) (lf 12483436602) (lf 11879686315) (lf 11879686315)) (lf 127007083520195) (lf 53332690051105)) (node (node (lf 119307280490633) (lf 3473719) (lf 119307280490633) (lf 119307280490633)) (node (lf 103366241058964) (lf 125356405981236) (lf 103366241058964) (lf 103366241058964)) (lf 13758980293) (lf 132506789404873)) (node (node (lf 14966579351) (lf 3375461) (lf 14966579351) (lf 14966579351)) (node (lf 35738221977645) (lf 126458467762266) (lf 35738221977645) (lf 35738221977645)) (lf 51132995510293) (lf 13503584176538181550126))) (node (node (node (lf 79790579942186610048679940) (lf 8523735103) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663461) (lf 1916933) (lf 26940786663461) (lf 26940786663461)) (lf 4765294659) (lf 123709890977997)) (node (node (lf 117108257235091) (lf 3227925) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468967) (lf 15436226662) (lf 7449468967) (lf 7449468967)) (lf 1477224663142154308) (lf 123709890961617)) (node (node (lf 10404369013426501156891) (lf 3547567) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3825541145) (lf 131953878499386) (lf 3825541145) (lf 3825541145)) (lf 7449862223) (lf 9150666052579048063144)) (node (node (lf 123708011454623) (lf 3162479) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557138589) (lf 136354743648356) (lf 106115557138589) (lf 106115557138589)) (lf 14967054551) (lf 140203773452463))) (node (node (node (lf 1417373) (lf 141304358904033) (lf 1417373) (lf 1417373)) (node (lf 128104447385737) (lf 12080021511) (lf 128104447385737) (lf 128104447385737)) (lf 55531042054213) (lf 69825498701911)) (node (node (lf 5838675991) (lf 3277089) (lf 5838675991) (lf 5838675991)) (node (lf 62126769446959) (lf 117657945423896) (lf 62126769446959) (lf 62126769446959)) (lf 128106595131529) (lf 195719848296484)) (node (node (lf 4093911069) (lf 3342667) (lf 4093911069) (lf 4093911069)) (node (lf 101716973658265) (lf 116561655005256) (lf 101716973658265) (lf 101716973658265)) (lf 62128917192783) (lf 62129722662989)) (node (node (lf 93469629776035) (lf 3449251) (lf 93469629776035) (lf 93469629776035)) (node (lf 4228341807) (lf 17046683772) (lf 4228341807) (lf 4228341807)) (lf 136903762043033) (lf 1657386792527724592)))) (node (node (node (node (lf 1597573) (lf 3080313) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 1106053) (lf 99517413531813) (lf 99517413531813)) (lf 11806208975238779568160) (lf 122610379350219)) (node (node (lf 663569) (lf 3416479) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 16107233392) (lf 837765199746654370) (lf 837765199746654370)) (lf 47833655337027) (lf 122610245099727)) (node (node (lf 10330428900450345582600) (lf 3178801) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33538930286629) (lf 15704850472) (lf 33538930286629) (lf 33538930286629)) (lf 981897982156300482) (lf 128108608413863)) (node (node (lf 2080595991) (lf 3342685) (lf 2080595991) (lf 2080595991)) (node (lf 104466222637226) (lf 139652204838996) (lf 104466222637226) (lf 104466222637226)) (lf 8855446076609772716176) (lf 1080994217999302828))) (node (node (node (lf 1613957) (lf 1024091) (lf 1613957) (lf 1613957)) (node (lf 6912532515) (lf 14227767301) (lf 6912532515) (lf 6912532515)) (lf 141300197728433) (lf 68725718605909)) (node (node (lf 29138736029715) (lf 3326221) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686309) (lf 13422960712) (lf 11879686309) (lf 11879686309)) (lf 127007486173379) (lf 1585320401457348640)) (node (node (lf 6789122479188201341064) (lf 3178813) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 170428463513638) (lf 136351522422836) (lf 170428463513638) (lf 170428463513638)) (lf 14832771277) (lf 128108608430249)) (node (node (lf 35736342749209) (lf 3506533) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723839311901) (lf 14630748250) (lf 68723839311901) (lf 68723839311901)) (lf 1531274456545656852) (lf 132507192090799))) (node (node (node (lf 6198790635083801870468) (lf 141304358887647) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920724719606218145828) (lf 16643981317) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1614019) (lf 123709890928797)) (node (node (lf 117108525703317) (lf 3277079) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819243183) (lf 16107315312) (lf 12819243183) (lf 12819243183)) (lf 1477224663142137864) (lf 141302345441441)) (node (node (lf 120409073885339) (lf 3195205) (lf 120409073885339) (lf 120409073885339)) (node (lf 35737953542169) (lf 109964048269376) (lf 35737953542169) (lf 35737953542169)) (lf 14966989007) (lf 9150666052578913616040)) (node (node (lf 123708011454617) (lf 3342703) (lf 123708011454617) (lf 123708011454617)) (node (lf 851282596235411612) (lf 131956831289446) (lf 851282596235411612) (lf 851282596235411612)) (lf 14430036119) (lf 9372026984762365821102))) (node (node (node (lf 647215) (lf 141303956250817) (lf 647215) (lf 647215)) (node (lf 6789194545579406164104) (lf 12885426183) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 112713432342723) (lf 52232909938767)) (node (node (lf 84023517438318590189256710) (lf 3195173) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62126769446953) (lf 126454038577176) (lf 62126769446953) (lf 62126769446953)) (lf 7969930299079227113608) (lf 128108474179749)) (node (node (lf 6241624093) (lf 3342673) (lf 6241624093) (lf 6241624093)) (node (lf 136902151184553) (lf 125357748158536) (lf 136902151184553) (lf 136902151184553)) (lf 101553310987325458780586000) (lf 68726792429645)) (node (node (lf 55528088969251) (lf 3187075) (lf 55528088969251) (lf 55528088969251)) (lf 96114251527134608856825886) (lf 136903762026697) (lf 141303419363561)))) (node (node (node (node (lf 1335443) (lf 25233924152) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 10200743941) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691421881) (lf 121510733373595)) (node (node (lf 1712273) (lf 3547567) (lf 1712273) (lf 1712273)) (node (lf 1417261) (lf 17046683655) (lf 1417261) (lf 1417261)) (lf 47834057990211) (lf 140202699579599)) (node (node (lf 88520954929289) (lf 3391797) (lf 88520954929289) (lf 88520954929289)) (node (lf 1387141674337476628) (lf 139649252048936) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 5167996997) (lf 127558852591782)) (node (node (lf 10805829787) (lf 3342687) (lf 10805829787) (lf 10805829787)) (node (lf 104466155389082) (lf 126458199326806) (lf 104466155389082) (lf 104466155389082)) (lf 1745043) (lf 62129856897071))) (node (node (node (lf 319495) (lf 745531) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 14630469637) (lf 127004935774371) (lf 127004935774371)) (lf 141300197630113) (lf 53332555767837)) (node (node (lf 46732801122323) (lf 3260687) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218149) (lf 14362484822) (lf 15906218149) (lf 15906218149)) (lf 8486430125394151096454) (lf 123710025212121)) (node (node (lf 7969822190145161576584) (lf 3309887) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1515577) (lf 109963645616186) (lf 1515577) (lf 1515577)) (lf 15906611405) (lf 136904835899593)) (node (node (lf 53328528777241) (lf 3424615) (lf 53328528777241) (lf 53328528777241)) (node (lf 95509714830349899919622172) (lf 15705309280) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 121510330671253) (lf 140203907735759))) (node (node (node (lf 630829) (lf 140754603065566) (lf 630829) (lf 630829)) (node (lf 97318121824421) (lf 17046683653) (lf 97318121824421) (lf 97318121824421)) (lf 1613893) (lf 995415378645057692)) (node (node (lf 7822122132367603810436) (lf 3473689) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452267) (lf 17046683665) (lf 16040452267) (lf 16040452267)) (lf 119311039013063) (lf 9445746397716005191840)) (node (node (lf 120409073868947) (lf 3227975) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279119897) (lf 123158187999296) (lf 66524279119897) (lf 66524279119897)) (lf 16040714443) (lf 131407411765419)) (node (node (lf 8265006124671624741008) (lf 3457393) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738356244527) (lf 16108044400) (lf 35738356244527) (lf 35738356244527)) (lf 119311441764553) (lf 62129856946257))) (node (node (node (lf 1695889) (lf 1157564758855909568) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123400) (lf 14227767303) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125907840311491) (lf 69825364418591)) (node (node (lf 118208171532435) (lf 3162407) (lf 118208171532435) (lf 118208171532435)) (node (lf 106114751783085) (lf 10201563160) (lf 106114751783085) (lf 106114751783085)) (lf 8560262142083443753096) (lf 127558718357668)) (node (node (lf 14832345243) (lf 3473749) (lf 14832345243) (lf 14832345243)) (node (lf 1116998273120764072) (lf 136352864600136) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 132505178595533) (lf 13429788191944442740780)) (node (node (lf 29140078370853) (lf 3391869) (lf 29140078370853) (lf 29140078370853)) (lf 140200686117039) (lf 123709622395033) (lf 132507057856689)))) (node (node (node (node (lf 1089541) (lf 136904835801273) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 12080021509) (lf 1368103) (lf 1368103)) (lf 106115691389105) (lf 14698504347)) (node (node (lf 1812127763) (lf 3227913) (lf 1812127763) (lf 1812127763)) (node (lf 7315267629) (lf 11275477032) (lf 7315267629) (lf 7315267629)) (lf 98531217785703672605851654) (lf 9371954918371161194654)) (node (node (lf 119309428007063) (lf 3522869) (lf 119309428007063) (lf 119309428007063)) (node (lf 103915996881045) (lf 116560312827956) (lf 103915996881045) (lf 103915996881045)) (lf 6241755205) (lf 136904835916005)) (node (node (lf 10671579287) (lf 3473761) (lf 10671579287) (lf 10671579287)) (node (lf 68723839311931) (lf 14362312790) (lf 68723839311931) (lf 68723839311931)) (lf 1794243) (lf 69826438291503))) (node (node (node (lf 1368199) (lf 8389369917) (lf 1368199) (lf 1368199)) (node (lf 1035920284480454790) (lf 15301640197) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 9445602264933595480224) (lf 68725718556701)) (node (node (lf 46732801187861) (lf 3391763) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 15033573472) (lf 3288719399) (lf 3288719399)) (lf 44535120453701) (lf 141302345490649)) (node (node (lf 50029725442067) (lf 3440961) (lf 50029725442067) (lf 50029725442067)) (node (lf 8120639541) (lf 123157785346106) (lf 8120639541) (lf 8120639541)) (lf 6376005711) (lf 136905372803241)) (node (node (lf 87046200935750735069642768) (lf 3178861) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115557187741) (lf 139653010145376) (lf 106115557187741) (lf 106115557187741)) (lf 188022797295686) (lf 131407411994799))) (node (node (node (lf 1679505) (lf 140203706269886) (lf 1679505) (lf 1679505)) (node (lf 128104447402121) (lf 1187975) (lf 128104447402121) (lf 128104447402121)) (lf 55530505150531) (lf 53332690034767)) (node (node (lf 1677910035) (lf 3277083) (lf 1677910035) (lf 1677910035)) (node (lf 8781505959783715651750) (lf 102264782405656) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311039013061) (lf 1876069)) (node (node (lf 981886983818403986) (lf 3424585) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 66524279021593) (lf 131954281152576) (lf 66524279021593) (lf 66524279021593)) (lf 8781650092566125297862) (lf 129758144315562)) (node (node (lf 1306066984232058915) (lf 3252619) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 4362592287) (lf 16107143280) (lf 4362592287) (lf 4362592287)) (lf 136904298930391) (lf 1657386792662171728))) (node (node (node (lf 1433759) (lf 3162371) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 14630469639) (lf 129204361732267) (lf 129204361732267)) (lf 125908377215173) (lf 123710025195735)) (node (node (lf 963857191810515078) (lf 3326247) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106114751766697) (lf 105564391079976) (lf 106114751766697) (lf 106114751766697)) (lf 120410416455883) (lf 61029808136231)) (node (node (lf 12684861589) (lf 3408215) (lf 12684861589) (lf 12684861589)) (node (lf 1531963) (lf 119860995244116) (lf 1531963) (lf 1531963)) (lf 123709085556937) (lf 130307900350669)) (node (node (lf 88253503491431971867082756) (lf 3506557) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 864796144299262110) (lf 8265118743802991411352) (lf 132506789224625))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9445818464106941382832) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413499043) (lf 3473791) (lf 99517413499043) (lf 99517413499043)) (lf 35738356260897) (lf 6376104027)) (node (node (lf 139273) (lf 3260675) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 1916935) (lf 129204361715875) (lf 129204361715875)) (lf 8412670172895966150788) (lf 140202833862871)) (node (node (lf 10330428900450345598996) (lf 3506473) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8855234388183685070992) (lf 123156577386536) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129206509461699) (lf 1612349146650951718)) (node (node (lf 2214846487) (lf 3391835) (lf 2214846487) (lf 2214846487)) (node (lf 105016045559963) (lf 131955623329876) (lf 105016045559963) (lf 105016045559963)) (lf 8855378520966094717072) (lf 1080994218402152620))) (node (node (node (lf 1122437) (lf 1153058409375531192) (lf 1122437) (lf 1122437)) (node (lf 56628003282983) (lf 12885991488) (lf 56628003282983) (lf 56628003282983)) (lf 141300197744801) (lf 68725987057755)) (node (node (lf 10403111059) (lf 3244301) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 12885426193) (lf 11611234469) (lf 11611234469)) (lf 118211393167559) (lf 53332689952801)) (node (node (lf 119309428007061) (lf 3506487) (lf 119309428007061) (lf 119309428007061)) (node (lf 846777897163456660) (lf 126455917625396) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738507) (lf 132506789404841)) (node (node (lf 14966841503) (lf 3391845) (lf 14966841503) (lf 14966841503)) (node (lf 35738221977629) (lf 15705260122) (lf 35738221977629) (lf 35738221977629)) (lf 186923151433796) (lf 132507192090855))) (node (node (node (lf 79791760533807327459983364) (lf 8523604031) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 22542605918217) (lf 1917061) (lf 22542605918217) (lf 22542605918217)) (lf 1450199766641705027) (lf 123709890977949)) (node (node (lf 99516339626131) (lf 3277077) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449600047) (lf 1916945) (lf 7449600047) (lf 7449600047)) (lf 12101424440460528091144) (lf 123709890961569)) (node (node (lf 102815008792731) (lf 3391811) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639529) (lf 136351925076026) (lf 8120639529) (lf 8120639529)) (lf 100949364644900102929465414) (lf 8855486620552901755048)) (node (node (lf 106113677893785) (lf 3211631) (lf 106113677893785) (lf 106113677893785)) (node (lf 864795044787683500) (lf 15301836900) (lf 864795044787683500) (lf 864795044787683500)) (lf 14564384967) (lf 9372026984762366017742))) (node (node (node (lf 1679517) (lf 141304358904001) (lf 1679517) (lf 1679517)) (node (lf 101716705222793) (lf 12080701492) (lf 101716705222793) (lf 101716705222793)) (lf 55531042086981) (lf 53332690001951)) (node (node (lf 2080563219) (lf 3359011) (lf 2080563219) (lf 2080563219)) (node (lf 35737416605737) (lf 119856968712216) (lf 35737416605737) (lf 35737416605737)) (lf 128107668971721) (lf 1603340847750348836)) (node (node (lf 6241394717) (lf 3440975) (lf 6241394717) (lf 6241394717)) (node (lf 136901614280873) (lf 117661166649416) (lf 136901614280873) (lf 136901614280873)) (lf 53331750395977) (lf 62129722662957)) (node (node (lf 1351717) (lf 3473785) (lf 1351717) (lf 1351717)) (lf 4228341791) (lf 123709622493385) (lf 132507192107241)))) (node (node (node (node (lf 1204359) (lf 25233924152) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 1187845) (lf 125905692598437) (lf 125905692598437)) (lf 11806208975238779502624) (lf 122610379350171)) (node (node (lf 1187977) (lf 3449251) (lf 1187977) (lf 1187977)) (node (lf 1053937981860438178) (lf 16644104312) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 47834058006599) (lf 140202699612375)) (node (node (lf 88520954929301) (lf 3211569) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339638464533) (lf 131952670539816) (lf 31339638464533) (lf 31339638464533)) (lf 1053955576194228418) (lf 131407143297191)) (node (node (lf 4228112407) (lf 3162463) (lf 4228112407) (lf 4228112407)) (node (lf 104466222637210) (lf 119861129461846) (lf 104466222637210) (lf 104466222637210)) (lf 1761493) (lf 1957999))) (node (node (node (lf 1105927) (lf 1024059) (lf 1105927) (lf 1105927)) (node (lf 6912598055) (lf 14228168788) (lf 6912598055) (lf 6912598055)) (lf 141300197728417) (lf 68725718605901)) (node (node (lf 46730922074131) (lf 3162383) (lf 46730922074131) (lf 46730922074131)) (node (lf 12685025453) (lf 14227767313) (lf 12685025453) (lf 12685025453)) (lf 127008023044291) (lf 12986944728738600452128)) (node (node (lf 7969714099905612644488) (lf 3277117) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 170428463513622) (lf 12080611380) (lf 170428463513622) (lf 170428463513622)) (lf 15906513101) (lf 136905372803301)) (node (node (lf 53328528793625) (lf 3539301) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570810925) (lf 139652607492186) (lf 68723570810925) (lf 68723570810925)) (lf 1531274456545656852) (lf 140203907735783))) (node (node (node (lf 7379382255801213173892) (lf 141304358887615) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920724715757726105608) (lf 16644087928) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 13624729795) (lf 1008927827197329612)) (node (node (lf 117110136316053) (lf 3375385) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 16644186232) (lf 16040468655) (lf 16040468655)) (lf 114912455614661) (lf 141302345375905)) (node (node (lf 102815008776339) (lf 3227973) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524816023605) (lf 116561118134336) (lf 66524816023605) (lf 66524816023605)) (lf 16040730831) (lf 131407546245323)) (node (node (lf 7084274890716363292816) (lf 3375473) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 864795044384964764) (lf 136354877866086) (lf 864795044384964764) (lf 864795044384964764)) (lf 122609976533143) (lf 9372026984762097385646))) (node (node (node (lf 9961593105864873607174) (lf 141303956119745) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123428) (lf 12886007872) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 117111478853827) (lf 69825364451415)) (node (node (lf 87421443301523) (lf 3227941) (lf 87421443301523) (lf 87421443301523)) (node (lf 91880723694654925561987088) (lf 15704719384) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8560226109437932765320) (lf 130307497435301)) (node (node (lf 10805813403) (lf 3375445) (lf 10805813403) (lf 10805813403)) (node (lf 136902151184537) (lf 126457259802696) (lf 136902151184537) (lf 136902151184537)) (lf 101553901283135817486237712) (lf 68726792429613)) (node (node (lf 29140078338083) (lf 3195259) (lf 29140078338083) (lf 29140078338083)) (lf 106115691405487) (lf 119311307448473) (lf 132507192074449)))) (node (node (node (node (lf 1597587) (lf 141303956185305) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 10201636888) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691421873) (lf 14967070923)) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 3288703019) (lf 17046757502) (lf 3288703019) (lf 3288703019)) (lf 56630687883331) (lf 140202699579551)) (node (node (lf 101715631349911) (lf 3424565) (lf 101715631349911) (lf 101715631349911)) (node (lf 1387139475112755220) (lf 102266661453876) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 5436448837) (lf 1071984270166769830)) (node (node (lf 10805829783) (lf 3375457) (lf 10805829783) (lf 10805829783)) (node (lf 1548349) (lf 15705227350) (lf 1548349) (lf 1548349)) (lf 1794263) (lf 69826572574799))) (node (node (node (lf 581639) (lf 1702429936700833850) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 14630821978) (lf 127005338443943) (lf 127005338443943)) (lf 7121298999747529801888) (lf 68725987057741)) (node (node (lf 29139004497941) (lf 3293455) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906349229) (lf 14630469649) (lf 15906349229) (lf 15906349229)) (lf 8486466154191170060422) (lf 141302345490653)) (node (node (lf 7969822190145161560200) (lf 3350935) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4362543157) (lf 116560715481146) (lf 4362543157) (lf 4362543157)) (lf 8707854109071898132676) (lf 136904835899561)) (node (node (lf 53330676293661) (lf 3457383) (lf 53330676293661) (lf 53330676293661)) (node (lf 95509714816837451367415836) (lf 131956428636256) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 990910679573102740) (lf 140203907735727))) (node (node (node (lf 9887797121271134814212) (lf 140754603065534) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222823) (lf 17046741118) (lf 101716705222823) (lf 101716705222823)) (lf 46734143692867) (lf 1008927826794610844)) (node (node (lf 7822230218758660702340) (lf 3490073) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226791) (lf 17046839422) (lf 12819226791) (lf 12819226791)) (lf 128107132035271) (lf 9445746397716005126304)) (node (node (lf 837756402579759250) (lf 3260743) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35737953443865) (lf 125357211287616) (lf 35737953443865) (lf 35737953443865)) (lf 14966972615) (lf 130857723322570)) (node (node (lf 8265006124671490523280) (lf 3482023) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 35738356244511) (lf 16644915320) (lf 35738356244511) (lf 35738356244511)) (lf 136903762043093) (lf 62129856946225))) (node (node (node (lf 1302663) (lf 1157564758855778496) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034107016) (lf 14228185172) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125908377182403) (lf 105785658228184424664121374)) (node (node (lf 711652314142883974) (lf 3211559) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106114751783081) (lf 139648178307096) (lf 106114751783081) (lf 106114751783081)) (lf 1663051) (lf 129757741613220)) (node (node (lf 10805813397) (lf 3490133) (lf 10805813397) (lf 10805813397)) (node (lf 1116998273120764056) (lf 13422788680) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 123709085573321) (lf 132507057873125)) (node (node (lf 55528357437477) (lf 3416479) (lf 55528357437477) (lf 55528357437477)) (lf 140200686117023) (lf 136904298930329) (lf 141303419347121)))) (node (node (node (node (lf 73733) (lf 140754200363224) (lf 73733) (lf 73733)) (node (lf 25841275035683) (lf 12080685108) (lf 25841275035683) (lf 25841275035683)) (lf 106115691389089) (lf 999920078253801626)) (node (node (lf 1234000593027235859) (lf 3260681) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 4094009381) (lf 12080021521) (lf 4094009381) (lf 4094009381)) (lf 98531217821735768159698950) (lf 9371954918370892693662)) (node (node (lf 88520954912905) (lf 3359031) (lf 88520954912905) (lf 88520954912905)) (node (lf 103366442524836) (lf 117659824472116) (lf 103366442524836) (lf 103366442524836)) (lf 7315497029) (lf 128108608659657)) (node (node (lf 12819095707) (lf 3490145) (lf 12819095707) (lf 12819095707)) (node (lf 33539064504365) (lf 139652339056726) (lf 33539064504365) (lf 33539064504365)) (lf 1794195) (lf 13503584177088541540398))) (node (node (node (lf 1630343) (lf 68726792364093) (lf 1630343) (lf 1630343)) (node (lf 1035923583082487942) (lf 15301910628) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 9445602264933327044768) (lf 105180088500219139439820828)) (node (node (lf 83417800140907063963435012) (lf 3522835) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228259887) (lf 15301640209) (lf 4228259887) (lf 4228259887)) (lf 40136939708425) (lf 123710025179297)) (node (node (lf 50029859659795) (lf 3473729) (lf 50029859659795) (lf 50029859659795)) (node (lf 4362543145) (lf 125356808634426) (lf 4362543145) (lf 4362543145)) (lf 7449747535) (lf 132506789159081)) (node (node (lf 88521357631641) (lf 3195245) (lf 88521357631641) (lf 88521357631641)) (node (lf 103916399665325) (lf 126459138850916) (lf 103916399665325) (lf 103916399665325)) (lf 188022797295638) (lf 140203773485263))) (node (node (node (lf 1286277) (lf 141304358969585) (lf 1286277) (lf 1286277)) (node (lf 101716705222821) (lf 10200743943) (lf 101716705222821) (lf 101716705222821)) (lf 55531042021443) (lf 69825498701915)) (node (node (lf 47830433718291) (lf 3178785) (lf 47830433718291) (lf 47830433718291)) (node (lf 1450033) (lf 105563317338136) (lf 1450033) (lf 1450033)) (lf 128107132035269) (lf 59930162274341)) (node (node (lf 1286173) (lf 3457353) (lf 1286173) (lf 1286173)) (node (lf 106115288703145) (lf 136352327729216) (lf 106115288703145) (lf 106115288703145)) (lf 1712209) (lf 130857655943338)) (node (node (lf 11208532131) (lf 3375481) (lf 11208532131) (lf 11208532131)) (node (lf 8523358271) (lf 139654083887216) (lf 8523358271) (lf 8523358271)) (lf 123709622509721) (lf 1657386792662171696))) (node (node (node (lf 1695903) (lf 3187075) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 14630838362) (lf 102815948431523) (lf 102815948431523)) (lf 125908377247941) (lf 123710025195727)) (node (node (lf 1253401) (lf 3375401) (lf 1253401) (lf 1253401)) (node (lf 132503030833321) (lf 109962437656616) (lf 132503030833321) (lf 132503030833321)) (lf 129206509478091) (lf 196819964190790)) (node (node (lf 14832345237) (lf 3424599) (lf 14832345237) (lf 14832345237)) (node (lf 4228358203) (lf 123159530176596) (lf 4228358203) (lf 4228358203)) (lf 132505178579145) (lf 130307900350637)) (node (node (lf 88255274378863047984037892) (lf 3539325) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1144019871287591070) (lf 9150593986187843240088) (lf 9445818464107210014928))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x341e68d87291a3a341a68bcd17049d35c6011801f1adf0bb41294d47990e2692683c7351a8e341a6b4c72f1ad1351e6a38a3c993b039464e4d6d916a27244994d6b84221ccc3794c9f89261bfa64ecc9d149a0d2464e8a4d102228c40128021193d357e1d48a509a230d7c6884ce186be33824c7c9ed131d341601280211a09352e1dc831e91732654445c06f111622e264ec0e5193933c63ec86b0996315ac3584ca79362280c4ac4c9d81b628c46af8d6b193a28e42ee8cf114aa20c42cb8a34993b35ac0128021003e32742eb85e1145a28a42d58971111a234408681b91962289264ecd6b0042007c64e810d03722894653891b1126163c4bb8d4a993b00940108c9c9ad733445128d6b196a28e26b5c0250042007c0dc810d193b32744684d699ab228f269ecd3d0b5d347e4b889f7133132c6677897112ee2234449891b1962344e4ad8901004a008c00f8d1f049e133450c856b1a25359e35484cc99e3283c50486870ba2207c42c885518e61c240cc8cf09acb19643584d479a8e35626b1c155072935863c0806a92132254484490393ca240a6afc0250046008419a834506760d0450c8a1d144a334469a88210bae178439b8a2d145228f46aeccd51909356e334884a9ab3009401186e49aaf11f43784d558f0220226a9cbfb122d35465fd89729a9f1e4437f4d4d89261c0a6a5ccef145935263c887009a8f34bc4804d458d2a350e3e188549a8312ac3884d3f85ae020a69ec9730d66223e447899a9a771c8c40f4d399a6624ea69bc89313d22042496c92d0769341e011801f0e82341a69ac363104534ce4fb89149963008c0108cb09a3f009400f8d1f099a34c62b58a48994f008c0108ca7104534be4fb89a69a5b0cb460588fe9a57268446b4d298e76207a693c91f1a4b280c49c4d23911e278a690c9e313ca24f268fc7230e7a347652082291431346e3a08cc69a331a5404148db93e2236a68bc023003e08a41298a4105da1c8c5244d158ec61b8a689c73d14913446181843e9a1f1ed42bd88049a1b279c685cc590e0134262d58a2c920b22444824d07849e2862682c6330b5d340e3958d0186da208267fc915111a24041274cfd8f5e215a67dc9e119f327dc4fa4cf78bba21bc40f4cf58bae2092679c5d7104533c62ee88610d0e1b642e885990a96207c26b84b499df009401085aa99cf247c44b8ce699db178440f4ceb9816244a674c3f318093286650824e99cf23fc1274ce5865a338e657891e99c30c0c2204cdf991e0c4a48ec895123933762ee8c8c99b725c44468cd993c2204266bc89312ed33562d58cd39356275c4ba4cd190c632ca667c977199b268448d4ccb92b633264fb8970998f0d9c4124cc58dca330e62689189947328c2644cc19406280265fc48b0e2932f637f8cbb990e277a65ccc61102532de4f189e513a532d64308cb394aa20ac52848f993ba23e2658cca7104132be44b8cad93be204a655c02300420c5a650cca1120932a623e84f4994f0d8c18b8a1c994b1c7440f496191262582651c95f194322444f38812993f278464ec58f111a28b44b885aa993717b440f4c99893216f42a286fe992f25fc4f28a04992b0d8c4368820992712ac38a4c91916625564ee89548cdb19b424c85bc991f204c62fcc5f12293236435881e99170e8c1894c899226321e50189b0990b11943724c8390c217dc4114c818ed21dac02b4c7f8dea1bcc299878300d531f637a86f30a661202639c55918e531ee3e28559010531e6145875e98ef08d4395871498eb1e9c3af4c7385b6020a638c85f10a931be285828b003531b629482ab00d5306e60d8bb498d708740f24c69850a0e52633c33705da08a40fc8c658e0209344d88a0311fd318e1fd83f9010531864d38c5f93ee278262ec0eb01d2300262dc92518b3275c4db4c57815616a262ac1e70ded314e1fd869710b931460558316989f0fc41c74c1b98360a2c5408a3b184e308a626c8911355312e072832e989311942d34c4784520cb2622c0e5188702ec620c5bf0b5230d661a897a987f14d43ab4c3d8d261a440414c3b911a245418a4c39816a16a261bc49308ca30be61785a7186b225c4b74c338dee1bc439b82149863225c617c97b0b79303600381fb1819309e2cf859d0035306e5408abd183a2ef46138c190ebe306c5dd882d174214240418c2d87f20e52613cc1d177a306c1fd839498372af45408a3b184e05cc6118153183630a63ac875f056e14a40354c27984e05546114c1b977620ac60d4c2794762a0455e838d033e309c3ac875f0a5230a400d8c23029a14240358083056a30ae16b81e498532af4540850b0a0e2e84041883107f22ef2613c19f157a2a0416d80830f7e309660e8bbc98472e84610c82d1775307e10e81e703c930764158bba98372ef460cc7c10f7e020a60bc8b1182b015c441c8831149304e43f80b510fb21f40034c118a161d72607c007181b015c43e89ed1145302e501891e981322bc4f68968980f26c437f4c0587720e3a601c46516d53006116822f17ff001c037888113e222c25fec8b100dd2fee44789f897f3112c3ab4bf789e613c4295858897eb16642cd801a97e708d438a4bf18b261654067801b04060c8a5f7c34310212fb6067832297d7084437a4be997ce2fa41a3834304222bf25f4c335063e2f9e19e83431631) (q (ReplayFast.packedGroup 6 0x388e02e80590cae1a0432a4e2182c61ab270fc22d0e01387624988978ad616f44bd8897132e1aaa449cdd91126276270dc48b186138664c189a1124d22362d386b7911a25c235ac6b50d6d384e7008a9a98830d2440846b795622ad435b8acf188219643108e1315360d246fb88109c2702440478135025e0cd40558e029bf70d6c0dc88110d5a223e44789e28d6f017402c8dfb0d6e195a6fdcdfb104538464158ad29bf7310455a8ab10cb21884048808f066a384435b8e13154237ec54d812f06e202ac54e881f15622ad470c8ac103f2366618b8d991235386639a871d155a2b142498c35986a16a26fdcdfb1c270cd41b4836706c62a6c54e8aa901ca16fc4bd8981112e224447f896f136e207c7098aad0086385c6248ac09c2f1c743978ac5159a08a470ac2ed04a1384e04a808f0e522b1411485a70e06115424584ec9c23017402c86569c1f03940dc85bf1c1725ec44b89970d59310e0dc86ac9883017402c865701b62ac455a86590c4202440478e0b1542310c56785bf188225ec05580bb112e2a6c4ef8e0e98872ac431086590d6e382c55080db156a38446218a9a9c23036c55a8091011e01c452e80fd002a02840538137066a0dc41b78a9d155238444938893130616fa708c07300b60cc4197822907a20f7c1e98ac515ae2a9442b83950f720a3a705c091011e01c452e8e0b1c222b3c07d8369026d384606d8ab50122023c0388a5d0b7e25ec44b89df01f6383e6eb81369c1b0d744094e0b81b62ad40558c409c1335cc4ef4df79bee277a703c89712f6381632c8e009c07336c2d44e0181ca16fa69bcd37130537fe02c8a131bfb029406c4dfb988a2a826fcc96f1bef03946fac89712f616fa6f5c0e5017616fc6f583149be70bb43ef4df18c421b5a6f7c6810dad37b63c786fe9bd735cc4894de98b3e055a6f3c6591bcb1e3c42a4de386ce20826f0cd170dc5377e63086e2996306e46584895912a250a5fdcbfb1351377655e8ddb8ad61f726ecc56b0fc9375e19a88109bab1e3c3804dd388c61b826e8c0e51b9f0f4c1974dcd84521c0a6e5c91f1406233a6e4ca59141e021405780b9181d371e2f085d7155a11945584dc58b8212fc0844dc3836602dc08348f7800e23dc440c9f1110137060db8c17982e01ba6dfc0e50b8136f614f8299082536ee0728330994f329c2624db9892615ac3ee89cf180f280c6034db783620f742084db586ce09da6d9c0bb0b5536c61cc840c9b5f08743804dad869e0e6418948a39146015a6d5c6590dad36a60fc8c849b4f0fcc21e4da59536368e05d85a89b431194370487f99aa1b8243ec87f10f9367e24985bc9b3b203405d8d9913d1366e4fe8d9999ae16a26cbc0bb062936562328d938dc2334c2d34d9199861b8a1e4c44b0a4a121a1e3c3c900ca0f1a6aac5811aa9363e297852b0de136363d982390e25362e29884809b1314c42434d878f66201a6c2c05b00ba02543c588089b070d44021810c9b032e7c2eb8b8c9aff1ed42bc88069afb0dac0e681349af317d436c4d7189521c426afcd5f122935a639287129a6308441914d1d869e204268bcc611019344e16c82749a130b3c3ff4d0797e225c2446c88d13321ab25f8c88d13c22fba526c203143308cc139424b849628645168025004228c62d58971111a27844064a199462092c50c8a3104962fc45264cd1940a32d6691880c97e328c400e8a09066a32745f88a1492bf275c4af4a4d867a2872520c9e7101928661a38a1894731d843784a31804a0084125881113c222344b885ab145a29444168591146928a632d86ac9403122c38c432999922782125cc9d142a29341258335065220846bc8822865329341258cd1144a0ca419b8a1c865329346688a2504960cd4500881714520ca45184a29949a092c6688a25066a280440b8a41145232d451c80250042007c2c78a2d1a6216aa520cd1b067e2862125ca4d193a28541258a4099671e4464f4a41804600845208d791492287418b8915111a208c480836f06e2289468b8a1894930da44114a41804a008c0108a3d143a0c5c48d8893103e25dc5204a3d86d22082125ca4d19a2289401280230042092c5248a1d062e245451e8918949329346688a250496292440c8817196a28e464e8a1501b6283c50480250042007468385ab145a033c0998d1300a12926012802312e225d451ec88d112224044d58d690dca292451e87371ae22862125c24b140129062f88d08940329346688a25193a28540128021104a17c42fc85f70bca28b45148a39146216ac4b7889712f628046598a5507be19942de884b0916124c3c78711148132ce0128021193a285452685f1145a16ac4b8888d12b6179451885f7147217e4514801f10be29445248d1d0ad616ec263424b949a33445128c9d142a008c010836906e2287450c8317122a2234480893b049632ca6bdc335104535e6012801f0be217e42fb8a2d145228e46988cee86530ca419f8a190e6e1cac68d8a3d148228a42498d591a8e1c0a698c97112ea2234448895b135634c42664d778f5231c268bc023003e345a6afc9f71201092e011801f10be2924176824b0656357c2054d319ad234c264bcc970b7935d64f2897e986b30d42de4d73940625ea68ec5f10bf228b45148cef0c6615ac4b9888f0d55344e39b8d1b147a28a46ac8d2f1a25) (ReplayFast.packedGroup 6 0x3de65c68f7790562e2a7b5c82b17193d9e5bd8a7715623d9c7a3c85710b21a5c7a34f679ece2e245bd84bb0806219c5c38b8b0ec63dac5718349101e27844f389f713ae269c4ea89b70dc6079c7ba878f0fbe1c0416f82bd043a3cc41374f759716314c7b94f6b90ce2e1c5c5876300963dac4068f6f93c2279c4fb89d7134e27544db86e30fbe1c040f38f6e9ee729dc558882d170a2df460c8f718d1e21727b7c2df1edb08741364f6b8f1e21743478f69905a2df27b3cf5316f53d96467810a9eaf122c7ab4f63832a05bc0e84f61838a3d7e0a981a89ebb012c0e685f502693d6e37087dd1eb311547abc55f09d93d5639b88209cc31f744d8ce6113613d4e3a08e389ea31d044134f4f8e8220927a6c3b9077a03627a5c85710b2156c0d280829e9321747a3cc1917093d1633285be9e8737d44ef4f4199f2274279fc47b0de13cf61ca838d02e630a279dc335067a2c7479cc3b9086d35865808237170620544f389d7136e08746b08d49171935865808237170620544f189e51336279c4eb89b7043a35846a68b7a9e6f01bc45788989ac30b6416b885d0d0e2dfc3478b7d0cb238bc3138b8a8f0f1e0c6b047858f0a01a43c34c6f94ee2ac45178841105a20bc3108b7d166e2e146378153183131be30f859f18de0e5279ac7630fba1f7c371856505320bbc799c06f115e2432798cb4f1716219c5c3878f16ca2abc53a8f3116021cb439c8b8317021d8c37186e10dfe1f743ef84450a760a64177849b121a254e4f689529e6308a4797cb831e5b1ee45c24d25868206e4700840d1a4a25ea795c493101a38242e14f298966152c2ac88029e4f0b541474f258cc61ac4791c53b0b793c864078cbb99761c0a78fc323063e05f406a4c7d98fa00b437a4f1d8a5e161278dc33f1e330f4c1964f178e7a378a78ac835174d3c4e10286f29a7f00f469f4f118f6e0fe442b4d939b2611945b84f0f807a0b5c11d4d298bc234a2631c08318c63c3634b88589e0b07e47828e4a9e172a3c0414f098f522e12783c61f08a6143a457c9ed115d3c1666183129a8f124c6a34f038896143a780cbab0bda2da26a3c6ff1a8e1b8277fc6110ead3bf61a1832e9df7217442a83f310f527164f689c49df307d41d283129def169c66986e49deb3af42de4ef384520ce4736ce6d0e093bc623284c51996169a777c5f91c253bb63b386e29dd719947234ee98f22391a773c0db025a2a6a772c85f103d3b8e17687e49d0b0254047848b09263a124b8ce930b2225c2768c2290e0925c65698ec71da22b1435a80950122016402e86211562195c76b86d90bee17cc54d8aad092625c45668ee30dfe1e3c3c8885515ad3b8e4db89d7130236fa4b8cac5092625c4560809501261cbc40489ab8eee2b224b8c095012611942d3896f12e225d450189f713ae26c44ad89ab0dfe1324766878f00862b3454e873d100d3b465698ac90d6a01cc038882b15ae1ee47684ca98bda32a24b9c9e512e53b8666986e09dbf2fec37149a993ca26a2469c9e511a53b7643188229db7165c55a4ed986e62092768c85d10aa218c7684ed790c239724aec9e512b93b1e7638ab49dab248c1974929928a24a2769c343197a2042768c65507f93b3e3dc88549d9b1d8c6d04ecb8f1e1d62764c4650b5d3b1e2cb8e929d8b029c1c74ec387a21042760c56b03721aca75fc1f9062d3af662c8980995f32bc4d84ebb9d6224fa4a1c943128a268c3564e91812a024c3b08e9110053ae638e871299531cd46544eb79a6e16f2654c095011e32a275ac48b0b793ace3f18eb193ae2752757c4931d5b15ac2624eab901a3aa619485a69d4f196c70e4ccd84221c8437a497792ee333418a4ea588ca3a8e66d85a69d4339d464f8ac49d3f03941a08e0107be38641974e9d802a00642d04e9b865e317419648b3916601ba74cc4930b813a5e2498dbe9d2b32f44064e939d022ae2748c7a7159125fe4cd89e512fe3802747c4931d1b16f44c089d7136e1bfa745ca0312f63a2632d8e009d0f0d544084e758f722b22613cce3065d267e4d0899e8cab2b4c73a8655109e29745098611184e31e45644e8589da2ab2740c82d15a533ee67d88408cab3a0473b805d00b2195452e8a13184e184c1ca828b159139de73b8ad29d071d8c3704e8180ba016432b86538b22194a73fc091011e0da42f88e5a9cfb079c3714e7b865616fa73cc229092616f4448c981112226dc3814e079882381c4ef4e778c8639d64168ab89ce70cf45504bf197e227d235ac6b515a639c64168591157139be6b989969cdb26dc4488925065939ae4178aa49cd308a41984e679cc6215a732c761100a398e3d48ac89cc3280c4e74e5f95a639764158ad69cb7033c09b4e5999f2266272bc72b153939561e8832c9ca70f4442b48939126267a728c78f10ad393e1bd83229c9b0dd4067837a9c9707e43714e498bca2922668ccd11c8f0f7c4254e458e46201a721c7610dc1390637f8c8712dd3246648806e9c7f38bc447c88f101938f604a808f1c7712ac39485e109e538e62f088249c6f203c5674e3581760c5a719c741153a38c611487009c5f15ac355492393ca248a716ca05136b27944da4e2b83f20c4c6618c849c530cf44084e278176380a712c0ab0b59388e1ad88108d6b1ad402e80590cae19f432a46b580ea01c471186b50d3d))) (q (q (ReplayFast.packedGroup 6 0x2c7419d8f4b1712204c4f089df13d227dc50189a1122a247c46b831306623b140f38f6c9e971d044104dfd81f604545178f9305be0c0c17b8b87104e3d2c7ae8f4d17061cb47c3843b0b9e0ee41de8dfc9ec73cb442b4f4d97122dfc40689df140625ec4f389d7136e27545578a2d14ea3d345c68d491a9e126424b8c5d1ec53d365578a2d14ea215c42c878f0cb21f8c38086ff0aca125c62e85be9e9703ec413804b022a29dc5588a2f01b63d2c5c68f630bea073409b8f4d0875209e3a085f9104d3e4e02580fb022a100c1be8aaf14ea10e41cb83b9163a3dfc5c4833d101a27844f389df13ee275c5018915136e247c18981e704ee09b4396873f043a2e0c5c383311a920cb40758f929eff1d047c74f49814605c406c493583c208622e7c04b025903ee7bc811501f6173c7a48b8105ee0bf42168f6f171216e440689e91342235c4ef8a0312f6247c4f389d7136e27544f089f7122a2fdc58e833d06062e1c21a82df08060df45578a2d14ea210c4348b8b16fe3dfc57185ff01ca0cc419782c31f323b140da81af07da24c449a89f11326229445b8c8100de1f7c29f87e49f330874421873906fa2abc53a8273040a3e7c5c187130f723e627cfcf9d0fc61bfc2af848b09e53e767c886fd0326170a7bfcb1d0e7229dc5588a2f009604b4055831703ce09cc7cd82411efe005c23884a501b213bc38880670a9e16227cdc1e307193e66147838c9e93173c1818b8705ee0b7c7b78b89101a3d247bc4f7f9efe006a7cbc04b0bf204d27c4cd491ed30cac4254f4993ce275c4ea8a7715622e2c3b187df0f1e217461e8f688b9f04542e7873917ee2c747c48397085e3d227c4c5cf17ee2c7439c8115155e28b45588a2f086e06ac7b78b89067a20344f089df13d227dc50189a1122a247c46b8ec504ee09d40f3820f043a0c4c18b833102d203940748ae30182071c462806b13ba144c4538057075e2e2a7bdc7171705173e08a8b810b9e3dec1cb83b9085e2c747a4cb8b1f122e2479d880d13c2277c4fb8a03122a247c1898f4903ce087413b8331009603945714f8990c63daa7bdcb810b9e045421b81ab1ede2e2440689e91342235c762827703ce3dec7bc4f8794ee2ac40e0808309522e143dd87109ef727844fb89a710ce3e245c34f6f90c63de22e7c11509762abc5168ab1145e1cb43a0873f17062e245c3880d13c2277c4fb8a03134e27d448a897b0b9e0e5c1dc83bd085e0eec58e8b8b1e7601ac3b183150626144c370884103f605ac02b88a9114e27244ee88c7129e11a400184971b7e03022e7c1150e822e2440689e91342235c39f8b870e5a2e0c21b81ab1d8a173c7c38b8c8b9f10dc0d588691716173c5bf4ec58082012c57180e50692042a2e7c9e113ee269c3b186e303ce278c4f2899b14ee2ac41368f6f0f1e217432c86ad0c4e2df461e82d1071909a602584f481f709a45fb8b1d0e72036c08a85b914ee28bc07d82f705fa10b476280fd01f206740d2804b1f1e2e2419e85cf101e17d44ef8a03123e0cc410e8273040a006c2388f9710ba0e4414787510de103ee1348bf7163a1ce406d81150b7229dc7bd8b89067a203c4f089df13ee280c48a891f0662087413a8f49009610dc0cb80fa9ef729dc2dc88250bf202a407c426984d210b408a85b91ef53e5e7b18b8c9ef729dc7628f7b01f909a61348f789e9b02847a64f8f8bf220927c6c2a7071909a65c0826901b6218c4338b89170e2e2c3b1880d13c2277c4fb8a03134e247c37181e704de09dc10e804b15c60d241984f358f722172134c1150b721cb43a0873f17062e1c79a842d04d23e1c7c68b8c9f0f2e243c8880d1f0e3dba7c6cb8914ee3b145c580fd0ec620340d28f6f1ecf1e3c42e4f358e822e243968b830e7e2e1c06d81150b72100c1be824314ee2abc53a8f77171a21a45c58b7f0ec620344f089e713be27dc4eb8a03134e275448f86e303ce352c58e833d06620cbc10e822f04da012c07d81851f223cd27b1cb8916fe19947a1880c822b29dc5178b7b022a2e0c255872d17eb2fcc5fa4d13843a0cc208acb7b14ee2ac408a8f670e723d8c7bc885710b23e3434a804b18c60bdc6894f639ec610b453b8a2f1f0a2e127b1c73917ee2c7471c8b89067a203c4f089f7122a3e3c7b18f789f2b0a245c24f6395c61ce471c8b8917ee2c7419e880f13be280c48f89e713ae26dc4f089f7122a100c1be8aaf14ea2ac4421886710d22e1c7b18f49043a0cc419680e11f271c047c8c7930f2a35b60378d6d07d93e3e2f1804b026604d40558435062e079c13b4f8d90ae21642ad86970d0e318c17b8439087e0ef40e84f8b8ade3026604806e9f131b8c7c3c763171534666298d1910b93e165fa8f8385160e327c0c55b01053d8e1c78f63086d3dfe051838e822b2dec7b381151ef13df61818b8698a322944768c8103fe02dc18b45cf867a203c4f089df13ee280c48a891f0662087413a8273086a079c6288136822b1ce453b8ab10b9e215c42c86970d0e1a5463182f705b210e421f8275077a04540e845cf97ee2c7439c80db14ee218c434886717120cf440789e113be27dc5018915123e0cc410e85cf1e923b1407b8f7b833a0e3a7a4c397085a3dea2e7ca77156203cc2f1804b0b9e3d225fbc2111a95173e34a85cf17ed3d9e5c08f671ef13dee18981e704dd) (ReplayFast.packedGroup 6 0xc0c60c8b7b01ca0cbc19882c3043a212426083970626079c13887271ac1130621e81ab10b2042c32c84c10b85306642c8f110d2a318a452cae308062abc516856b0fba1f8c14e89a705de243c4f888a5171630f464041c58c062fd45c480fb1e762c7419e880f13c2279c4ef89f713ae280c48a89d5123e35945bf8dfd16f6344c16f82f705fa3df472887e30fbe157c5c5876114ee2ac4517876317022e1478481c501063064344885a9e1310ec1cb83bd062601ac0f38f4b18321a2c36b85310ded344e53b8ab1145e10e421f8397039a0c4c571804f03ce0394689826c9bfb1a1c42c4d6597ea2e2479d8b1d067a203c4f189e51336180c6b287611bfa2e1c181843f03563c2442d88050cb2157c3584dfd81f62d945fa8b890c0637f45c58d650ec23cec58e833d101e27844fb8915072e0c4c0f383bb156228bc1de806b0d42279c4eb89b71ec61d8c5bd8b81170a3cc47a5c7570a4a1bda6fec43908760b7c18181ab1bfa2e1a6b2c0fb16ca2fd45c48f3b163a0cf440789e313ca266c4f389d713aa180c6b28b87170a3d1e3d488569acb15ac6ec87dd05be1e3c21f885b0356359279dcbf51712180c07d8b6514ee2ac41dc8c05087210ec0ca82df06060bdc0d58b87010637f45bf868910b137f62b5880d13ce278c4eb89e513aa266c3f186b10f1e196442d46038c063d2a6b6c2c7058a0cb2301cf770c0530f605b83b10629180e5fa8b8901f62d9461e836b15c60d7c58e8e8713be280c4bd891f13c627944cd833508060df45578a75171a21a45bf856b0c062dec072832f06620b0c424c8490cce198c6b648498d62170c0d7848f1ad9180e07d8b6510d22dfc2b58c3d06d62fd43018b8b17122b8c1af8b1d1d0e279c4eb89b713aa27844fb8915066a100c1218aaf145a37f44248f470fc61f7442e829d170a1ee45c18f5b1c3e08bc7ae4c3d971630f47b548ab80ae264c4554c3d97ea2e2407d8b6510d22e2c5bf880d13ce275c4db8f6316f630f4798c78f170a1ee46b0cc9f170530f65fa8b8901f62d9440689e313ca266c2b5824314ee2ac442e86591c7e1ac431381ab16fa30f417b8f3b1ac23cc27b1cbf5171203ec5b28b7f101a278c4f2899b13ce275c4db89d513c227dc48a856b04862abc5168f4710ba1e3c3ee87630ed61da45c28b810f722fdc5c18b1d1c3e0cf47b1839706260c540ff88f1132622ac02b86391edb058c3594f6394ee28bc7c24f478cb21a3c71f8f2f8c4e2df2796c6cb10113b16400852f100d2fd67bc8f6f17ea2dec07d8b6510ae3cbc42b88590f1e19647474e0581ca0cec1988e190b8531be67c897c97eb2fd47bc4c518bca208a5facf6f14ee2ac47a349f5843a10ce06d833084d7072c21e40fb81f60cd41b68b8906d62b8c1358f790866204c4ef8a0312f622c2440c881000d22c67028858886729dc5588f4716f509ae7bc80fb066a0db45c4835f163a203c4ef8a03123e0dac571843301ca0cbc198826b170225ec201837d10ce21a45c38b8b16fe22c440789df1406247c0728331043a2e0439c89f517063cb438949f5901e277c501891f01ca0cbc19882c312f6279c4eb89b713aa27844fb891513ea090c70f8e0110862abc51686590cce21741f68c6f126227c462848b190ce2e1c421821d0e72100c5578a750f1e3e743898b82886703ec1b68b8906d62b8c1af8b1d086610a419a826b17021ce45bd8ec504862fd45c188b11ef13d7662882ef13e2243a7adc9df1406247c4f389d7136e0cc43828f4d81b6346624585d09163100c4338869170e2e2c4588b7e97eb1ce453b8a2f09562fd2458c80f13ce275c4db89d513c227dc48a89f514ee2abc5168a751562387c686821d045e34644268c6f0ed62e1460c818518a227c4458890f00de0bbc2b287e298a31dac6284c6f955e28b46374d1994ee2ac468c8f319f2a0b72686cd0d101d3b164248b8d1d8a2e1c3c78a77156228bc5c287770eb20a0c40182890afe15e40358083028e0e3a424c78f1ee909ae07d833506da2e241af8b1d101e277c501897b123e279c4eb89d513c227dc4fa836b15c6090c1358f3101ca0cc419782c310923de42018aaf145a219c4348f4d170e2e2c5bf884d0ec631be3ef87dd18de15a41d883af11070bbc02b8883121d212610e80e50f1e3d345c688490b86122c37e8f7a9e9b381442e4f319e623d2e5c388671ef1253e4ee894e9e632dec07d8dfd1ef13b163c787911a822e0a6fec33506da2e241af8b1d101e277c501891f13ce275c4ea89e113ee27d42018243155e28b44348b8b16fe1d8c7ba878f109a31bc3ef87dd07620ebc2b48057114a27c448782ef134f0afc15e832c84d703ec19a836d1712203c4ef8a0312f6247c4f389d7136e27544f089f7134e0dac571837d0e5a1cfc1358b83170e37f40728331065e3b145c688471e853b162dc8403155e29d442188691f3a2e2c2ff86ff0ec6122c7ad4dfd8e7e03ec1b68dfd10e62dec3968b8301f60cd41b68b89101e279c4eb89b713aa27844fb89a70976100c53b8ab11d8a34643c78701045e3cc2762cb8b16f601f47b94dfd90d23de24a6c78f0fbd04564f8894c81f703ec08a8dfd05be0c0c17b8b871d8a3d2c5c18f631ef13d2e53b8ab11e9a3ddc5c6885710b21a2c7c04ec581f63d2a6fec1151bfa2b8c07280fb087210fc1cb83b90356)) (q (ReplayFast.packedGroup 6 0x232e46588b29f9b18c47e5c4670b4d3f264f38d0b8452342a7e3cb7d0cb62dea6ccc0bb1b313f167e28359069e2be27e2cafd06a62c627e1c8111f830d1c19e8af894e70e64539466f9f823f0c5d0866f17213f0e32f8665171d3f065de8b9f0cb62eba7dfc27d0eb53ef62a6855709e53eee1e9839d08153ee61458f3c9f6f15a42b28c169f6b16fc0728aee9f6703942e14fb186920d1c56c4faf834205627d6c19b03a13eae16a82d903c93ea611c87189f4f0a2c26087589f4b13043ab4fa38102154c3af8a6105193e8639287109f3f20bc5a14f9d95e23b8c56c4f998aae12e27cbc82d174d3d8e7b18bd49f2b15ac02184ca9f272c546e68bd29f23156c3e7807d0d3d1a76015802906451a6634e807f0d313e1e03d80770d3d3e163f687f10ead3e064178f7d90562d2a7bdc5bf1eeb3864198446f88de13b27b9c1a501f9014604780509edf0cfc1a08ad89ec71d8c5e04a9781ca2b9a549c07500e21a6a547c82d151b20bc59d4a8992c6189c4f74473889611cc5414a85807e00f438c4a838eae29843c64a5b83c2296a540c32306420acc10b4a7f9146061c0e24a7b8bda29de394882494e70d2c537c1f9062529ae1e9833f0815299e2f68a638e6a2092530c75705561d7a52ec1b906ae104a52dc2a70429294e1e9833f04520cb451bcd270815284e19f822904a238040234a0d83ee1b8a00dca4b003528265198a08940728bc50149f7944e27da4f8ca5313e127be51d89ee93db293c4f649dd94ae27724e4ca47139126fe51589be9343287c4d04993942e264a4c4ca431311261e51f89869307286c4c149679446259a4b1ca3712c5020e509808292af284c4ab49499422252201cc027007100be505802e926f007449b4935805624d2028c02700a10136013804c809f009c0274047810e011a022c087008901260438048808f00c4023404580620112024c0310091020e50680828027004c04140118022020a007c00f0105006e546801a941329ec00d4a0394ee006a4fbca6f003527c6549801a93df2a0400d49ed951e006a4eeca9700352726544801a937f29cc00d49a194ce006a4c9ca6100352626542801a930f2a0c00d498394c6006a4b3ca6b0035258e53f801a92af297400d494994b6006a03cc079003501de03b801a807f00fc00d403d807a006a01cc039003500be017801a926f282400d407b80f6006a01dc03b0035015e49b8056800f24dc00348f3926e23ca47ec93711f9228649b88a080df264c03748a9939222a2444c9c91111221e4e48886928f27244ab489f9392227a442c9dd110923be4ee88ee9197277446548c593ba231244ec9dd113920de4f88836928b27c44df492b93e2262247ac9f112c523b64f888ec918727c446148e993da23d2223c9f7088d027e4fb809e91cf27dc4c348d993ee24aa45bca03116d22b650188ac83bb25140ee48b5928a22d245fc94511b122ee4d088ba917b26844c1483793de20da2a3c9670a8d111e4a384469177252422341dd91d2077245bc8e703b9027e45e809e916b22fc04f48ad9176027a037c8b700dd22a645a806e80af22b402b48a7914e015a444c8a900ad001e4448006910f221c0034885910a001a7aec7911f21385e19f8e1698bb00cc62e4c01806a3002794c03f1e51370e1a68dc29b0b024c6c2482786e2209a7adc7371a013d2e1b88f9698f700fc63d40ed806603b2179c08b05e50bc604582f0837702240dd41bd811206f2060c02101810bbe04582ee83fb008c0fe41ff804607fa118c0350461126e01b849a893f00dc24f449d806e1272235c02508d511a601284688adb02342b64047803e011a022c01f008915c604685708adf02342b74049803e012205fc021017d3d2639a8e38926b0a9c49a4f3b86c6352a5fbc35f17ed3c7604a8f1c9b1700b46c54d89805a36222c5c0950b1512e601f84b8896700fc25944b7807e12da25ac03f09691216016848480a300e4028458d812a16322c2c0950b09162604a85888b0f02542c340d38052034a06bc02901ad035601480d481b300a406c430781260c1a182c0930609073e04881ce83ab02440ea404d807201320ebc09103ad013e01c804e83a302440e84c73807e31ca07bc03b01ed03e601d80f8847f00f411f423b807a08ea07ec03b01f9120601684808613024c184421b8056086a0e9c09103a508f601e823c848300f41204487805a121a241c02d090512260168488843300ac10c42178056085a10ac02b04293cc60148f489e07149478143c9805a0f22784c73710493596101820d051d35863be86f29a2706e41a6840c997f060432b8c8180d20f3a631c04b02693066284875c97eb12c438c49e58dae1b440e6860093c714243ab49d78ab6153440349d59002153c40449b7843a33924bdc5090f761d5a48fc04b09e5245e284855c81f703ec1f98f78922b0cec62548d7809604da458c21d197d22be4f28916914b05bc21d48498efa1d5c29286f08c0706841c744c18ef21dec03541c5915e01ba07dcf77171a180c5fa8b89038a0dac1af8ae3163a3a1c4ef8a0312f603ec5bf8dfd11622dea07dcbf5171203ec5b28b8d038a0dac571835f163a3a1c4f489a111ae277c501897b123e278c4f2899b13ce275c4db89d513c227dc48a83350c06394453b8ab1145e013c201837d04862abc53a88a5170e) (ReplayFast.packedGroup 6 0x335c69584cb1b3e16a46c1855f0cb218840d591878dae205c369518590c2458a8b2c72f22ca28fa8c1c4931b9929ae1768a6aa30320bc4f8512183f20bb4890893d081545fe1e88c4aa2fb04dc099819703a53fe62328ff91c5d45ee0dc86b71b4545e6232917783f23bda8bac3d122e71ee442b51718f82291a8b7c7130e3245b639484b2a2d7020c3df8a46a2d30fcc4318858a2cf1d8c00d4ccf999e169a8b2c00d0016002439e873b130638ac51551639056295a8b0c7610ec6457e37b8a3ea2bb20bc511515b833e0ff28acc9a30819455e0eb81cf0d7e066442c51558ede454e1d58840a2a31dfc3be806aa29f033c190514d80ce01943c5514b872e0c92448c8910b81452611480e50926010c6df8981130a241445f892904a2042c2048332a28f1cec27a514588a2152c25c5143892e12645ff5141999216aa89fc7770ffd44f605d89770b5544ee22484b8a273198c7d9513781ca2bda89ac32f187730ec4905133871e0aa41ca51319c963c1411489a50752321c605870106620cb40c78f5ca25f0e74529512d8fba32dc407512b84221bca894c1f92241449e69789d0a24b0eb40d98412a2470cbc88183dd038944864d486e2a23f20bc60d8b3ca23b2af4008800f13dd30360f98c0ca23700dc60a9106a2330e8c3169052a22f0d846a551158d2a444e3e1885ca223218c628510f90d237f2886c0af221718cc7015109833a03da883c541220b064c5fe5103865e0b0c1985101891a170287fc0ad062943f639c804b09e143ee37586ed0a6d43e60088013007543de014802d0b6d43d6180880498bf02ec7438c5f062943ce69b85bea1e302d444250ef821643b645f8984a1d71d8c3ee50b3915642ca6cbc34d1b2d43a636a86db0a9a161a873c86f208317cc820504f811a022c3f14abfa09e07e455f50e588c2131235ad0e50122025435a86daa1cb024404a86d8a1c700dc01985c0a1c3071444c8046a1bf015c4b64c13862e304c45150dd8a0a161a86dc399200143663918824a1af0b041628250a1ab0d5c0dc8410a1a71d9c3ef50d184461c02852d0a50eb1433e2258525090543365068c14a197124c26250c9913a229a863c413134722544d150b1a1621312862c6ab03161aca861c5690a3e1f72823c1e7208d430624685bca17f06dc0b586ac9fab3f540de4a638bf2298a85ec7690fb942ee37986f70e6a120285cc3511b2d42de6a98314a16b163c2c8866e9f6f02347db50b393821dc2858cd7312b1415e1a69056a15f17944124a778bf229da856c56b0fc53fbe1cc8feea1571ddc37850a9918a0302853ca5b0eb9429652d86f2a14718d405e85a8a143061c197509f8ad638bc0b386b094030874500509d8086132284dc1bb1fab22a44724a71806e00c47ea8a70a1331c7c6a05097a03e2ff2465cc39119542560f59062a12709243825091808a132a847c76f1419423628d8c16a11708a467250898a461612843c39d205b06e42064f2f88c213323d0caa1001e004c00889a085e720444f4899f13ce24144f08cc90c662ff40e2806f20ca305448689cb000200143b4851b0a3e0bcc3d086b30b5e403c816418d8c663cba04ec18d013a050a842c561091e132a841c1930cc62ff24c5c63f1112262a647cc8f0629420619d8ad8a0ff00444c1507d802227b2804c637201141ee04c85bea0f315843584c9d8042007c64e8108a0ef07ac607507583121ab2839c1bb1e4941c6830837d1f0141be41187350bf941b62a185bca0c707148318bfca0d707145fe901f1c06169c233845f114602cc440506988ca3aaa833c099065d41960e28bfd203e380c05c80af20c7228c22d8880a0c320cc5f24d67923634ac66b891912be02ec02184651892359c6c1505f9fc212bc63e505d838a2ff445988851146407c22d505b83c60a3282cc047049d415e1cc903ca0ab17e4820505392ee16a2828c2470e05413e043808b04a5413616082c50499412e40889e1199207144598bfd1146407c22d8885209302d4701445b88b6169a465c32f1ada232c076504788aa1bda822c4650dcd410e2f08fd2a0831cd440f4c5186de314281fc5f91fa540f605d8d131a720c5281dc2810eb140e61cc90378362103281ac0bd062940ce0cd843ca063004c007803ca05f010c128502d820a0942802c6f50de2077c802502b8efe1bda814c0430999409e38d86f2a04b1d942b487dca04734bc0fc86e6a0431e9c388501f8c6a18c460a4ceb99d629ca80ecccf0b5d406e1a88d98a033078437b50178c62402280ac77300ae270a809cfc5101d40462eb881ea01f089c1118bfea01b157c355500b838a252a312c6252013159c35550078dea1bc4802c2b50429400e6c78584a0030bb4205495392a6252a7ffc2ed14b93ff617687e29ff72f542b58b709fdb1c743978fed0ad62f327fccd1f0b4d386e4088e1b13bd3fde22a8ff583ce1bd27f9c0bb0c4616a27f8c72f0de53fbe176834b08153fb638e873516dd3fae1b788289fd30fa41974fe789262da27f2c8c101813f8e2ac84b29fc31c743884fdf85c61f8a7eec35310213f6e44388c69fb31c8c41041618be205827ebc52111453f562b584ca9fa71ca440f4fd1811a02243584fcf97622e4c32d8ba295732ae4009800f0022258a529c2ed14a5001e235800712a105861b788228283061c04e81610281)))) (q (q (ReplayFast.packedGroup 6 0x3dcc5138337001a002c00489ed23b617d4515881313c2277c4f58d331816225481a920f23ee0f6c4d38411037a2384471889d1e5d483e19b83dd01d60cba8fbcf73144e0cdc7138a2f001a002c00489ed00c6285c8ed85f510262784699903513be35cc4f3895f1456284450591f711362ff424785bd0b8214f407484c50996118422b8045241e48468d58312a41f2844505801d20ef07d483b51f79ee6289c19b8e27145e0034005800913da018c50b91db0bea204c4f08d33206a277c6b989e712be28ac5088a0b003a3cbc44c889d038a123c2de85c10a7a03a4262846108ae229c44083a503de0c4a81ac3a720693cbe40989e11992003400580092356204c4f089e71a66257c18a8313016a2844505801d23ee22040f581ef008a3cba8fbca11003a115c24685a7098a132428c91f7008947d64088d2108193cbe60a91cf1e5d476e713800d001600244f685b900c6285c7b98a27066e00a401385a123ea295c1ef91daa3eb0c2c7b98a2700c2017c006800b00121a048fa83d107a621744b383cf071e0e340a99100a41306ac09751f580c6285c7b98a27066e00a4013800d001600248edc81113be27ac6058895065e036c09781ab23561032883ce091b3d36c619b83d31b61440616a80830f7e0a3a846c5b91ee6289c19b800d0016002406d80fd033a0cbc0d183d31d0f0e3c4b34e2780c6285c006800b001217ac4f890f70c8646d2544c72b1049018e5448a3b1c4e1884004800d00163dcc513833700c627b44f88c5f1406163c51980e507522844505801d1d0e27844ef8d33181635cc87f8313065e440c19881db21ee170470085e7220e28ac88088809c4f0024005800d1ee6289c19b806313da476c7138a2e98bf0ea462f4d67879e0e3a544c00d001600244f8800d0016002403189ed1ee6289c74389eb112a27a44cf89e11a6633e40dc86a1066e0c2c5088a0b00c2017c00e83a9187a0f3c1898d131b7a0f441e983db07ba259c1c6838f1ace18dc5448c1502a62ff48fa89c89acf06e45088a0b003a37ec42086b30a7a4232031cf73144e0cdc006800b0012359c51d89f12412482c1ef8a0300c6295a905c3a9017618cc82940639ee6289c90483dd07b60024005800d13e20ea46b38a3b03720cdc031858f0bda28cc515920b1336457435986ad0ad61964906c9c91aee292a83cc66320f1482e0728a111416007445789231aea43fc18983312202076c440908317fa123c7d952099ee6289c004800b001a27c41d48d67147606e419b903d081a280c49e858f1246312c51952059f5e020c16a83949acf359c51980e51ee6289c19b800d001600244f883a9240a17a42f98a2f1456371605d913d062a244c48d8d731a563712902cf73144e0024005800d13e20ea419b92050c4225dc50185912369481e39e837292ef02ec4bb8da2a40b3dcc51383a91ace28cc0728337005a00a42db8a2f017637ac18a86591226246c6058d2b065e041c1ef81ab14ae218436a51859046207c39b83729acf163c5178f73144e0024005800d13e20ea42ee80ff066e02ec18a8919189a46146b351658ec621026b3cf73144e0ea419b830b001a002c0048823103e0dcc8b287370e82006c51f8ecd1455194e05d8d6680c7017c031865321ed480e0848dcb0661480611484931c0947fe1988c0b132d47f6436873b105147ee11d8718a3f346b452b51f783ea30528fac53923ed47ce070832ea3d320448ebce090b814576006800b001228ec8ae8a889ee7475c7b99162a35f46bc016802b0e661be28ebc00d001600244f843b5876a4726444892ea2d731742df515d801a002c00486330b22280a7b9c00d001600244f8915d0012002c00689f1236a47a4004800b001a27c48b591f313da475c8fa880f105e259c4ef8d730cb200a4013868f0c3228cc7b9838f1c0210bc21491c8a3ef0a2404151f5a2d6215a8f9c86310ad47c638b8a42a3d345ac8f451ef86de320a8f6cd9f131147a68f4885ca0eb199c83a51eb81d616fa8f4c00d001600244f8915d87e645728f3cc0b0661478e444892f076545ae006800b001245ac8efca0913e2165c8da516ba2d6477c2dc91db23c547963498858a3c70fdc02f800d0016018c00485a10d2627c432b882f12ce27248f0c1530c3e1d541ca51db801a002c004859123b627c28efd16b23bb0fdc434868b10b1476e004800d001646d28b8c0bb223145ae8b8916aa3b308a41a38d0ca3af0cd419e869d143d47561678306a3a70f4432c885ca0730f5c81c51d186aa317a6adc7971ab5059620881650815473e28b85190b4d47368e5840d02ce058c2d451cb82da05a42d451c9825a285a8e3c2e51ada1f7a8e2c3f310d2470e3408858a383196c71751bf8f8a020a8dec56b0d6546ee05a8314a2c300b40159160a3730a243ac51b793e246d64168962a3670f7c19651b1902227b28d7c777148d46b6006800b001246628d5c3a913e146a60fc8ddf9bbe203a8d3c0db035604b28d2c7b70f6a020a8d1c86f1a6946864b08940a33f1c448cec7150f6608ea8cdc00d001600248c04a23a302288a8ccc82b13e1465e02f8029004e04dc09980f303a5359e0fc8d67062d4656139827705960c228c9c37110454646176824ca31f0bb48c6c2290499462e4e989730b5146261d48e2a9b07124c02180bb1232244c48d895f1ae6) (q (ReplayFast.packedGroup 6 0x285c51383370052009c2ec812f025a17c42fc881d06e228bc515898313e20ea4016802b098d17660768a3306163dcc2ec414580c2017c0e98199184d014e004800d0016466c4b38e2700c6285c7b98a27066e0c2c030805f0052009c4f6881113be27ac605889500a605141e888cd1d0e04ba466c009001a002c7b98a2713da03b451983371022277c605830b0bb3018402f83cf211905167138063142e3dcc513833700be00a4013832f01b62334097405381da28cc7138a3b001a002c00489ed1ee6289c19b881113d2267c4ef8d731816018c50b830b00a628bc0a2824306ea23dc2ec83db044a0cb22eccf73144e0cdc0768a331c4e28ec40889e11a663be481a89df1816483c4f4899f19920024006800b2336259c5088a0b003a2ff4825901f182a08848e7832d0662176435548f78052009c3318f25234e16fa0a2c00d001600244f68f73144e0cdc40889eb112a277c605814507b6269c8d5840a828b286c7b98a27066e03b45198e2714760034005800913da20444f08d3300a628bc81a89df1816483c4f58895028a0cbc19680e9113e23dc0ed921091ef20444ef8d731422282c00e904b0cc616f48a1849511ee08c244fc3a506261dc614c840a828b03b471380530bf612ec7b98a27066e28cc51d800d001600244f68811145e277c605920f13d2267c6b989e718b2466c4b38a11141600741e8814501d20cac2ec85bd0916227c4c4914309322ff44a2877110ae1e3c70f477194760034005800913da289c40889e11a6633e466489f110f60ea431987d3062621042d381f303de147c3b8489f947600b4013800d0016002439684ef0abe1aac31989f08bb30f4440889e718b20184006800b0012196432d85bb12c61c0c521885d237e1f143dc8153051e0e520a2cf73144e0cdc0768a331c4e28ec40889e11a6640d44ef8c0b241e27ac44a8d7319922844505801d066216fc2e0865b2106198c46d88b3028a255420385d90b4e1114600849c8bb3284400e86a5203e0e946de8312880f02d445a40539ee6289c0768a331c4e28ec006800b001227b419b881113be302c9078d7300c6285c5088a0b0bde28ac44f83db1446014c00080e9066216fc2e08663092623e44594053902227ac44a89e9133e279c4af89e11a6628445058053113617645fe40538b46284450588c3080e41e47998052880f06dc20380c10629014e46185a3001a002c0048053018246ac18a405380a60e9c18a841302d646f41784a2386163dcc121837500120034005919b12ce227c1e88e2700c6285c030805f0052009c51180db025a3a1e0e98c27832a359a511c009001a002c44f83d101da28cc71389ed1ee6289c19b881113be35cc60583310452290c2df865910b221743d7887a913f389c51d800d001600244f68f73144e0cdc40889eb112a277c6058063142e0c2c02f8029004e0cbc06d8a23113e090c1ba812d119b06ac0e98199032a2332511c3a7036e47d244fcf73144e168c006800b001246ac0768a331ee6289c19b8e27147620444ef8c0b065e03a490789eb112a279c4af89e11a66018c5088a0b062a102c4d380c11182231c0e2889f0bb3011484244c78dea38ac51f40ed801a002c0048a23001a002c0048063142e309c2f28f73144e389c51d84c70b1e28bc03e830b00c2017c2ec819f034206540a989630c4603b41ef8a5710b221741e7806100160e341478db18f5221ea076c00d001600240318a17184e17944f68f731c4e131c079858f145e289c19b8a3b20920c2c0148027025a0dd4121881113c234cc81a89eb112a27a44cf89df1816279c4af8cc90bc628ac0c285b9065e03b419645d9898e003400580091b620fec52b883123ed03b62ec83a501d936c61858f73128d309e2638063142e03cc0138029025e06647b98009001a002c0ca830b1446251e030805f1acd23367b98a27066e00340058009081a36c41cb8e86898f00340058009098e27c2464c7270e25131e8b18009001a002c613868f12c61a54041805f1f5e20d44b38c2d148d127e864804481db2844505801d01da2324466901f182a227c4a38567202e118422d80451102131c1168541093d17667138a3b1ee6289c19b840d0362102c2dc8063142e0c2c0148027001a002c00480db025e04b42f285e30bb20dd44f68a2b145e090c408904913c2277c0768d3318162324189832d11da0a640ed906903fd309e7b98e2700be074c2dc8a3b00c6285c513833706162844030800d0016007400489f1079e0ea48808c270bca178c2ec89ed145628bc5f7863313c2277c4f59049199233e46998c0b112a21041899035065e103415081b10b4e03b42308c151191309e7b98a271c4e018c50b83370052009c006800b0012465c09780db240a309c4f652059ee6289c1d48063142e0cdc006800b00120dc44c1832f1392248c6bb893d2002006a8dfc7c3237d44067b98a2700c20034005800907a20f4c4b3838d22022172713c009001a002c71391dea3ef165c4b148f991f208c28edc2db07fd46b67b98a2700be0034005800907a20f4c42c885712ce1a24345868124093cbe02f800d00160024344868b0d023ebc0418963106a27244b38c2d851230b2713ce27235a295c430800d001600244f8882f105a259c4e489630d02215442c87bf0f820fec0414e279c4e28bc3508063142e) (ReplayFast.packedGroup 6 0xbb450d8365132603940818a090ba6176c5178a2b119a290c6668a3f08ca36843ed84cc919b018c0a2800d0016002403089ed1ee6289c40a89e11992131c51d8053143e020c4ef8c0b065e00a40158323064a0e5c4f5889508160bb450d83651326039450485d3145e103408085db145603740d982eb065a08b4006800b001201844f681451422282c00e8e030b56147434ec457181d131e006800b001201844f68f73144e020c0a28053143e00a4013802b17de277c4f58c0b112a25141cb840b081a0b7c17681ab0372286c50b8365025a09b406d821d0665020e0298a1f005200ac8a58a470106292c7b98a2707be295c1e8802d00561ea442b8865098e28fc3bb86f6898f0024006800b1ee6289c1e9896707be295c0298a1f00c227b44f88bef13c233e41e8802900560c948ae88f881070034005800900c227b47b98a2707a6259c4f88bef13c233e41ef8a5707a2131c310882d1392258c8ae8f2f10ba1efc3e091e10105131e8b0884080c3018c0a28053143e3dcc5138029001a002c004802b06460c941b3836910360e5c4c1899300c2006c17684c707a20f7c34e8a57147606e44f888590826457432c8942898f0034005800900c2006c0298a1f005200ac191836913260d9c4c18325072e018c0a28f73144e131c504858f0bba17845178a3b145606e4021856b081a24f44a088d312ba267c08688cd0999131e7b98a27001a002c0048053143e00a4015832306ce260c030801b05da0da44c98325072e05140728a37065d01868fc8063005200ac0298a1f0646206c7b98a2700c200340058009098e0f441e9896710ae3c4442c91a50f520a3c0d08394898f0034004800b00a6287c014802b06460da44c98325072e018c0a28f73144e288c50485dd0bc228ec51589f10372131c2064a23801a00240058a231312014c50f802900560c8c1b4899306ce260c03181451ee6289c5278a3b0be645245154a4f801a00240058a231312014c50f802900560c8c1b38983045205141b4899301ca0ccc4918c2694470034004800b00a6287c014802b06460da44c983671306018c40e881b028a00b437a87af147e288c51980e5149e359c51d85e90be628bc51584651c4e0ccc10e871709661a2442a4e278086248449289271992257c69588bd0b4e40a408585bf0c42157c6d5c1ab1b55359e0a28063005200ac0298a1f0646288c519800d0012002c1b4899301ca206c5278ed5184f24f419283971ee640b45134a4f87a233f2511c00d0012002c0298a1f005200ac191836913260c941cb8063103605147b98a270bba178451d8a2b13e206e42638cfd128f0f44206494580a6287c014802b064923de4c980e50665018e0298a1f1ee6289c0168029001a002c004802b00c60f441e983df12ce295c47b8325072e27c48ae8945108223e43b0915e928b23dc0298a1f001200340058f73144e018c014802b064a27c48ae8a3b072e0c8c1ef8a5707a205144fc89fd13fe348c4cf88951022293c1b383691306264c52e81b905da1ab4525865910be216247cc397001a002c004884122ca20b43b08a4b1392258c3d4885d0d261a440418c2d0512186c3ad48f79ee6289c03183df14ae0024006800b11ee21944f8801b22c2003400580090d3a27b40a2881113c233e44f38c5900a6287c014802b064a0e5c7588f73144e0f7c52b83dd07b60f445088a0b003a2104797862110ba272487b878f0f7228bc89687df131218f431d82eb0dfe305429d8bfc91ef018c7b98a2707be46b452b469d9ee6289c1ef8a5710c246b2031c063028b014c50f83350d39018e0298a1f1ee6289c014800d0016002401581451242249449189291a5e332462c893d13d620445278323064a0d9c1b483971306264c206840b05c20bb417381ad037206cc5258a3b00c621ac69d898911f228fc381894511ee280a4a2ca111416007438187010a862ff460a84670dc214842d348f98e5e207a47bc00d0012002c69d89890b1e28cc249881f0e7626fa0a2c00d001600240a2893d1a4646c41978053143e00a4006800b001200ac1918369132603948ef48cd8b4a1aca263ca3b1282267c006800b0012457435686b3105619642b5920d14ad05161968053143e3dcc5138029001a002c004802b028a293c0318323064a28ec1b48397205a264a0a2c32f01b6014c50f8f73144e00a4013800d001600240158325072e10340d5812f102a264c4f080e502023324504858f145e27c4004800d001628248fb80ed8c5a16a2031c053143e3dcc5138029001a002c004802b06460c941b383971306102c11482ed1486292c02fc86b1a75014e8fc80ed1466389c51d8063142e0c2c7b98a270052009c006800b0012466c4b38053028a131c49289271d6222f402f83f907f6020c07e812f025a17e41b8881b103a28ac4c1823b119a215432c85571b3e47c2466c00d001600243c791a50036176617690ac80bf17647b9830b1c4e0024006800b2336259c029814500c6285c0148027119a04bc02f812c919b1764004800d0016466c4b38f73061606744a3405f80c2017c40d88590342359a2ecc4c7124e22f47b9830b1c4e0024006800b2336259c029814501da28cc0318a170052009c07e812f025a17e440d8a2b10ae21648df865923d9131e7b9830b1c4e0024006800b2336259c029814500c6))) (q (q (ReplayFast.packedGroup 6 0x42cc420521385161d728fcc323063e05f48fc5211863e48361df83c100d54816191831f0de61bd40be853323f30adc03551f791162732615c74f056a30ac79e51f187f21f0442e51ed86ce0da402651e1877a05340c151df85da203c65b87dea37f14d40c0806aa37b05bc0ac51b18e4e46be11b87129ba71db46e951ad894a1c528d5c3f710b1469e3e291a587ea215a8cdc8631a05465e5b08f191691458e393878ca2c3140c3ae4025804a008c373515f9a6633e4664834f0752292c61c8cdf036640d4859c2a1148e147c859515d819203440ac5151817a441468f85a8a2972a6c0088013001e264a8a2c337065944c62b48631149d44160db86350d59440627a914509e143e605280d6a1ef41a4196832f04520394576508d95f22c9c5958b1914a62c5a834cc47172941362708d8a9bbb26cc4da8d2f13a61b842328ab1028a3772818c093011e09c440e826ca05b0bac60b4a1183f6284280bc4450b793f5e039807100ea16442de865b1571002600490f89f7300248a84faf801240c27d3c0091f4d3e960048fb880f3002403c4f8780123e1a7b9c0091f4901de00480768077002401d407b801201ea01ec009007900fe004803e950b0024542478780121e1a79ec0091e79130600484c09e3f002478f4c6d801231b263fc00918fd30ce0048c3280d700240354c29801230a2799c095012237ba797c18102ea0e4276ac33922613a9619e80e5187a3804197910323d20cc488d86fd21853a7e29984829d0f17bc0974e4f8a4a1432713c2af061136ae0b981569b530a9c1464d6782ee10f266ac33d19bd309e29e9104981f1ee438c4c0d8cca3a7a52bc67507c6212a527c6650d55292e1d48840948f119c22f8c0c9487073c36b4a3f8b8215042df4a3b844e41343804a338b7e36ac0834a2f83ee07b46074a2b81ca041a513c73b12c5282e05d8a0a943f1cf44144a1b8d8613b250bc7bd237128461d78cde8fd71fac36b4a0b88ca33546d449638be6207a47bc4930ae3196c2de44c785ce07dc12642f19d6237ca161c55f09dd09260dc8106836720e475541458bd2218441140838cb616fa031c8631041018623280538c66169a016c7bf0d222172015c85d0fda2162013c9b10fc5007667c893a80170b0c005400d83b60c4a005c2bd081500262638a4b003a28fc00491af1435002600680090016009c4c4808300c227b40a2908a8053302c6234027803a28fc2638a4b005a00ac38d86f4803b0034005800900c227b42638a4b010605140298a1f1ee6289c013802b1022277c4f58c0b112a258c205840d05be06cc4df8a431466007439f824904ee08741b288f6803b3dcc513814501060034005800900c227b4031881113d622544b1840d036626fc5218a3313be302c515840b05e20a744f4899f1ae627846648a11141600744c1802905c228bc2b88a47142e17d451d81b1149e22cc45386630a3614843554a4f801a002c004806113da051440889e11992277c6058d731ee6289c04189eb112a258c20682f108160a740d989bf1456290c519898305c200a45178571148e279c48280531416007444e88c5008e02fc2d586df08be093c1108884948f020c0a28f73144e2844505801d01ca06b470083330b82150411081c51fae418a521c0631ee6289c006800b0012178c2ed8993037228ea515c083001a002c0048063028a0cbc06e80e9142e178c5044571801a002c004806113da051440889eb112a278466480831ee6473451342f1801a002400581b3137e05147b98a27010601844f6881113d622544b1840b05be278469784c71496290c10e824913060914371402980c2018c0298a1f1ee600a401585ef1c9d0926013802b0e7e09c20d9c145001a002c004806113da20444f08d2f04920bc46e981b285e30034005800900c227b44b18249028a3dcc5138083102227ac44a840b13c234bc14c86e2836705147b98a2701060034005800900c227b440889eb112a258c205824914860af420689e712be278469784c7142200745158167182a243c0d982f1145e09148224249801a002c004806113da0514041881113be302c1968a11148e148400e81451ee6289c041800d0016002403089ed102227ac44a896308160a742068167182a25ac48789e712be131c15e81b305e228bc1248465099a1324354853b0ae1291e0a28f73144e020c006800b001201844f6881113d622544b1840b053a10344ef8c0b13ce257c0298a1f005200ac5218a2b08c6146c266824914360c8c1b2899302060cba515c00d0016002403089ed12c6290c7b98a27028a020c40889eb112a103420589e712be28ac0d98a0294870034005800900c227b40a2881113be302c041832c8367284400e81b3182a243c014802b00a6287c19184c700c2018c7b98a27057a0bc4121837b0bd6290c0d88a3a8367018c7b98a27036e06cc51d85eb142d290e014802b00a6287c19184c700c23dcc5088a0b003a228c60a81c511c2243c178824304920dec07f858f037a42145194a2b801a002c004806113da05147524a23999231224b1c053143e00a4015914a928b06e46fd89438d6614f42b748f993c223366978ecc898f131c51d800d0016002403089ed1ee6289c0418063028a014c50f802d005200ac1918325102a0e5c4f089e713be27ac697895f18162254197840b081a) (ReplayFast.packedGroup 6 0x3a8442e526b9c222b5c2e98e23081e2ac404a80910da62134934ce771591396e2078ab10122023c19a835b069e2a6c55085eb1cb548be9178ac8a4b72714451522f881e2ac43c78e7780ea01742c885950b26143463c89569c0f064c60046b595a6496c2e9447388ee11ca2e9c40f15621ad42e98ab50bd22b3c2f58a9b012a02447118e070dad388e2078e771561341e19e87a0881f2b4c2078e5c917318ec23085a6907f227c60b46558122023c02c8137026a028406c440f917203fc5698e2310ca21a44308acd15522b3c76386550c7a18b431d922f101a277c4f58c0b1ae622546838ac5107e16fc2e08a3f0916103c0c99227043a0d0c199440f90861a8491286771cea263c42e83d1081d20fe6838ac51c462b4c45c8ec710c22b3c4328acd012219543108095245e1b4c2fa8aad101a27ac44a89df1ae62784697862d0c7618f44348aa9108603fc3508085141e20fc3c7906d10ba0f440759225081e263c33b85bd09161c44934888911ca06f41a18410a4d30eac3b58da108162b041ac87211539103e56986a1010a283c46f88a3037a0eac207522594b20214507902d85ca40b241fcd07158a388c56988b91d8e21845678865159a024432a8621012a48bc36985f5155a20344f5889513be35cc4f3895f1d6218b431d863d10d22aa442180ff0d4202145078e931146229c444898f113a239491285bd091e03ac41f52279cea1c6241fcad30d42296404281bd038a0b9473a87df10ba20fc1e8840ea44b06442dd86770ac6132c7fe80449d271dac17587de9a0f388c56988b91d8e21845678865159a024432a8621012a48bc36985f5155a20344ef8d7313ce316431688430d42124c6cf85c103221bfc52c808520da1e5493146559c4622e47638861159e21a45548d0708aa3a4c32a9225158919562dc8091011e01cc0388bef0686195491089df1c0635cc055812f1592036c07e87b90b820054245871904b608ea749c8b91d8e341c22a8e2310c22b3c4348aa910ca2b3407f8ad30d42021450786bd0bea2ab42308465101a2b2456089e113be27ac6648c0b1ae622542d48e93158a1ee442e83d1068647349138a9d05da102c20883a90756229c44488c511ca02fc0de818b20f5489e039807100ea1c8466687130f4208748a24d079c46218456788691552341c2d34e939c46218456788b908aa3a4c7639225901a277c6b989e1199202440478e850b52170405580db025d3a4e7118861159e22e40428a0f0bbe17d44068ab5155a27844f389df0926115c6648c591ae616f42e085a90322026464c8e4598021c0a711c8b901fe2964048808f010a283c35a8ec70bee17d45678aad1c8a388c5668eab101a2b2422a846508ae27844f389df15823324758895f18b2302c6b985a901563a4c56284931b3e170406d8191013204b4912878f0e0a387c1148c0110fa158c44c9090a44b0cd45668659158a29640428a0f10b60f44799876124b23a6a799c6f10dee098c3a54e9395a601cc03880750f72489c42a4e239c8a22e435a85f5155a398c7114e4595a602540488621245e1b5a711c093012a20143b08d95135726ac5604c41812a024c3d78e4491732a6c45c8e2318822b3a711ce1115ae388c569807300e201d44b88f332449384e38e88209173388c04a80911c26196436b89711d263b1c54d89df1ae6181460586a1159e0d2445c4e1393be35cc7098ec69863124c6188958a4cf493c3d0526587fe078c1ca524f868202ec1d48c3b249d498e44589950ced41b62a2906ca42b167c2ce80d512ae3a0610583249173296404288b89c473b1c54d8ad30d4229640428e8110562b5c434886115522b3c1ad8e2313be302c6b988b981ca38048818c4b147e064c45c92149adf010c1ab8d6e9473115451c526180e601c403a882d24bf165c55c525d81aa0c9292dcaa910d2397292cc53d0a8a1f7292bcda115594956146875ea4a70bb420952519a6e367a927c3df18954936229850d0b3e255a925c0bb153549266058c4aa48f03840d7810aa48b188c55c5243853a102a920c80d18c21b9291fc6a9082548f622a847d0b4e2ac291dc155072548e63b18acca46f11146e65235901a2b3a883d107101948ce1d48314a463058c86fd0df0add48be039807100ea18cc3168abd0d022ae2916cd170dc148ae44a8ffea45318cc6ca4e65812a024c7324da7812602446d34e33958a1f4c1b1836715522a743a38df3136238ca911cd2f12f93eee21f83f3079927d67cd823a8cab202c2dc922113ea100c1ba8ad3244616e491089f5153a0cd47088ad7012a0244039807100ea1ad44328acd05da203c4f588951f762a9432a86d3244f1a04912c82d1571488e2dc922515a62af455885b924420cd4048808f00e218cc70180ab24454896048808f00e2033c911c12f015203f24fac5b924420cd4039807100ea0d941b587a1155227d41d48ad293eb203c4ef8c0b13c234cc0498091011e335418a81e7015609c44fa812ea443024404780712439087e171821f04a11e661f587991095487e22a86f0a43b04d409b80a101f9486e279913b09e9486625c844f0ead3ce604980911e71458e3909162a42f07e46c88a72a0b3277c605833101d20394196818f13ce31644828701092635b48a181c503da226482c5215908e19da859ccf9199218cc2d38c39017a)) (q (ReplayFast.packedGroup 6 0x3fc039807100ea25c423187a11c962a74069821d248a208441187411b8e2ab42fe8ab509261c0c620c9b9090722f474844639c222b5c0308ac515a61d8c37084551a2a079c2078abd0dba02540478483155206e46208a9d05da423c0f68d510452118c5568dc909ea13b4719848b0f1e1c0c42b89bb07a2225486a4dc988aa01845628095011e371c40e8ab509de039424588909aa31f4c03086dd081e2af441088230e8e17b4558831f08ce117c31983971b9216a46a891649883384456b840f157a024c047836704da2084411821d0e82371c5568ab50ad6124c38189b91bba267c620448383ce3cec73540d38dba024c047805900ba09c48188741155a119455884830b2a034a922c45500c22b1404a808f00e601d410e824104b6006440f8dc7156a12e4886c0e509de22442498aac8e9b0054922422180ea05b622884b880c32b4c2078abd02da2b3c0308aad0e9a1cb454e835d0e4a2b3440789e1199208845588a59010a283c319876300a6119c22f8de1221a380c05c8a2ea48b077c78f52278b3616644ab474d82da08840308aad1c222b5c07f86dd1cea1d320b6ce1115ae39d40308aad0e5205b43884ce387a20cca0b6ce1115ae01845568e3d156a05b494480e506623864945474d881e0254047805d0e22350425285ff090e13d2110ce1115ae0884567816d25124a1467183308443018455686dd1c222b5c039805b00ba1ca4110878d15921ee43ac87131cee416a030c16d0dba384456b805b00ba12ec0308acd0e9a2b3c9138aa908c62a74395878d159201d402e87b90eae1c4422784b30b2e1432231c40f157a06e42b58085141e0d5c02182ed24fa09444838905120634ac4b0893f13a6043481484cb14ba43543f287e302d2118c15182c72235489e3a68acf244e384456b886322e62b22913ce1115ae0fcc8bfd17f1549433682d87589faf49145584cb98f1e395442e4c419bce1ac23a6c061159a2b4c3b1840f157a15ac7088ad7251220444f38eb1225a1f941608061159a1d8c2078abd0ad605b437d8e1115ae4a2440889e713be27a44af8c0b1a56267c3a6928d06611d362078abd0996150c923874c97ff36f4371406197fe384456b8221159e219c554835b102a27846648ad30f5e0184558882f24d22a92030c40f00c22af25ffce1115ae088456787af012a024c40388050e4e1d8454e835d19722ffc6d08ab097ff384456b840f00e201d42c785910d3621522b3c58f1561088642f8c4082db384456b9289081e2af49138aad043a025404992870e321c4c245816d0e4e1c8c54e8acf04420894021881313ce27a44af8d2b099613242b0856708b2037408581b91fae2aa43b088671009037652c8085141e038406e8bfe9faf103c55e881313c234bc52c8085141e06bc0da90cd17f93a462078abd0b1e3f5c55a416d9592489c556840f157a2b342b5821d1c222b5c943871909164a247488acf101e279c4af84c508ca2ac403a816d0ec21d5c227858f096505b67088ad7244e2ab42078abd159a15ac10e92870e32122c9448e91159e203c4f3895f098a119455889df1ae61bec89682c502da06bc3a691392505395e0ed86e28e9b296404289c682db38442078abd244e2ab4566856b1cae266c4e98e91159e087456b92870e32122c944880f13ce257c89682c5127a1314231816d1552278469786dd0e261d34049808f0d62196442a885d084239f4136528d881e2af452c808501c2040c3589259138f47dc3d2416d8fca2b5c37d840f157a021450781b905d61ac4359865924b221743d283d1138e05b42064e91959a395c4e9840f157a489c556856b043a4a1c38c848b0e261cac54e80430996256c697928d1d222b4a946c21d0e261cac54e840f157a2ab42b5871900ea1f9412290451562163c2c984b29caf103c55e9227155a15ac10e8e1115ae4a1c38c848b0e264a244ae8d230996203c0218e57159d4a1e7088e7515ad489e7088ad7043a4a249139287124e24a445e89eb101e2b3c394928b0e29489e7088ad7043a039491352879c222b5c9449286a517122c25585c115694a261a0834506922aa454e919b159d4a1e10e9286a44f2ad42559226a50f0cbc1e88e1115ae4a1c56787291cea1c4a943ce1115ae203c4ef8d7315921ee442e87190cb2122c2558fb3156935a63d78d68a50b0394941c58f1569120e2db85930905339e6738330a503314407b527fa4522ab293ec04306ae06e4176856b0d62266c4ce890312ba3ac412990290dbe376293dc6ad0c4649e62e98ab8a4ef17c486c5275a28e44ec279527388ce3aaa938c4c3021949be14e82a3082505b60b68c14a4170d34905526d8b222ae2748c763159a1c8c7484ed78dc60e5c0f3831e9d8f077c10b4e5b86b2203a711c7671145386e19f82290e0226ec49491b29b5f0a2c2e946b5872e0e747c18aa48ba7167c2ce895688df36bc0f2440f95a6174c2078ed7159d103e72f80911c4602542078ab10d6a2ab42f386d30cb2174c4348ec71552396c70d846ea4d71d8462a446f8ba621940488e23012a103c55886b5155a179c3698681109a023c03a805d09da11bc23e850d15062b22917c167081945fe4178ad29d4302ac18a80cf15411ad65698e6b081e2ac493585eb1536174c35e86b51c222b5c4308acf1cb63b1c40689df1816279c62c922f22fe) (ReplayFast.packedGroup 6 0xbb45698e8500c22a6c1b488250122023c09a86dd00b601743c68a93081e2af404a80751bb237cc556878f0e521b84564845509da173490c4ea19c222b5c06089f515a6103c55e8ab10c663a144318aa91526018454d807300e201d43d0865514960dc44fc8d91a2522a724fac07500e601c475287a115a62a4c060806115363a1476a8161104627d4554833506e20ea454e8ea103f2364276acad301823a1403a807300e23a943d08a9300c22a6c2078abd15621954319836f06e22aa454e8a4b03f23b7a742ca930182018454d840f157a17c47424ea595a62a4c06080611536103c55e8e7f14923a1655885f924fd2a4e7428a9315a53a160608e1115ae217c91c8ad29ccb179407e4cd983c2085a1dbd1c9076d27d6048808f00e2399409740c199b22b3c0308a9b081e01cc038807515a627d43e9876310f63a143d080c1066a0dac8d48a9c818301d403980711d0a1e8466c840f13ea1f4c43d8ad30ec62b3c0308e1115ae2af40498091011e0214507917f07e610dc1cb923513c2277c6978cf91a66302c42086e30c6618dc31c81e703f207ec4448a9d118e09b410e833d06620c5404c80c09d0b336420789f50fa621ec56980611536384456b83611cd6371e1f98f3893eb33645668ad313ea1fb456487f10eb201cc0388075105a20bc55c8daf15493546145875893eb27d47088ad7012a024c3b08e63100527d6567880d13c233e46e38e1115ae33644338aa9159e0d0c40689e1105e2a944ef8c0b00e60e5c1d48aa11aa22a7476d8ac50f5e1c4c10e8e5513e9354669780611536024c04783651cfa09da66ccacf1c222b5c5698cd91aa22aa47428a9d06b220547088ad713be35cc6058e85153a0d64039807100ea3b6c562882d15922ae47528ed49db708a4790822913ce3164380854314b202140398071141e01d441690591db62ae276ac7b90e32215424586590d1e16f455a4ea5843a08fc8ba832c9d0b0d0c40a89e113be34bc605806115360d942078abd1526024c048808f0dc6079c136821d0662036c09680ab019e442c5584cd995a62a4c039807100ea1e8466c8aa9101a278467c86b499b3384456b807500e601c43d0833d15a6018454d8e9106d62a747428cd89d23024c048805b00b23eec2204e859a5e2a4c7254e658b2a163c07e4e339992169a704c80d1c12020a6e4c3650bde033c46b4463867a46a2030cdc9072e118c5698e1115ae103c55e8061189a279c4068acf135a267c36e807300e2016c03a805d105a20bc41e8ac915722a946d38aa903721ab432c8d770f1a174c14592130c3a0e4a6e4c46315a62a4c0308c4d13f6371e6ee88409527384456b87631cca2b324b8c7631da9118e0308c4d13f6279c7088ad70dba016c02e8ad3101a2b3c42f8acd0f1a1d8c23146b59bba292a231c863155220bc552807300e201d46ee8841159220b455c85d305161ad4427875881a70f4c843406181a6384456b8ad308c601845668a9310ce2b244b88aa89b0b0ea466a4a939c222b5c73286e288c72b4c0308acd1c222b5c52c808500e601c4507807515262aa44338e6508c61b846c287a103f207ec0f98a9d0e7a1cfc5678aad101a0d546e9845913c234cc61e882f11462a9443e8da7072e43fa6c2cad31c222b5c5498aa900c22b344338d519cd60ee46d34c41893244e2549ce1115ae018456680d315a62b244b8c40f157a01cc03880750b1e164455a8a931572196c6bb86271bf62b3a4a2c7a9125f219c241c3f310ad034e5588061159a384456b8ad301a6217c73284630e76495a231ce1115ae1b7404a8093100e1ea46c240d39562103c55e863300c22b347088ad7010a283c567880d13c227a4664899f01a61dbc3b68e6510ce2aa41d98c1512d631244a243b386b6088605c8e0281a7103c55e880d13d2267c4f08cf9199218cc0308085141e48a437186e11082119c14f882f0b52368c05c8c15111225ac4978945076501860308ad3081e1d8c68a86e108c61f4c110887b1aa201d40b6840f00c22b1456987631a2a1b8423187d3044221ec6a88ab512e22aa422a81e701fe0254047807300e201d462087a11c962a74069821d221a115440b87411d0a2ab438184651372120c5584c4181fe024c0478dc7153a0d9c13b826d0646205c10e80a51d0a1c0c6208f1e9b8f103c55e81b901fe025404782ed06ae371c40c84ef22922ab26e3c31f06460e5c05284131e3e24f42d98d751d0a3a426a8c45503ce03fc2078abd012a023c6e3858f156248a455684f510321d0454e81f91542166c78f422188c62b4c3b186e11a2a384456b807300e201d44318acf101a278467c8d51108220b44178397053e2ae455285970122024c7088ad707e610dc0308ac5159e20344ef8d731816279c75889e11a6611543e986dd012a023c55a82211b921d142778e97155937262078abd010a01cc0388a0f00ea0d7c75287a09aa33774569446395a6103c55e807300e201d42318acf101a278467c8e33155237243b18e111aa22b5a719c463159e103c55e8ad3101a27ac44a89e9133e277c60589e71d62278467c87631a2a29640428a0f03720d6c6de8ddd1bf645943599259075a471c7db8569114606448914ddd881e2af4039807100ea3726319862724da2ac26a8c82f10822a941cb8da688c701845628ad30ec61b8468a81e7081e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b3c39b871d0b1e2a7406e899b13a636bc3d083391cba2aa41768ee30fc61d843c78c330dee2b240f087589cbb2b141148dff00ea01cc03887a115620184560805b18661bdc00a81e719fe3ce454d4cff808633fc71a4daf958a2a742078abd0b1e2ac40308ac10ad629640428a0f045236bc54d834500862b4c12387690ed618cc3b08e2f0d661bdc0c581b503ce3054127890712c2132c2488bfd0f2a3f7a71ec795212d36be0308ac11b5e2aa477187611c6f309c37b4dafa222397a06ec2e1159e0184560871d158a1cdc54e89b501ba08a419f834515522a6c8888d4915ad03761708acf00c22b0439b871d0b1e0374491890300c22b0438e8ac50e6e2a741148daf1536010c12781e71c2f1bdc6ffcad30ec2091a6d7c06115821cdc54e871d158a08a4048808f06d21794527c433026903764918ac5153a0244047807300e201d43d08339045203741988a9b01b617946ff812e85c332d472f840f157a15ac1708a4f1552274c4cd880b0fa62b4c43d87691b5e37747174daf80e601c403a865910aa1e3c3f1925f081e2af4313865d0cc21acc0db9224949f0b843b08ac909762b4c3e9806115821bdc4158ad7149e1d640f09226949f018456086f703ce202c049809100e601c403a87b90e963ccc10887a11d22213c21b839719a90b8656982479ce22ac42078abd0c6601cc038807505c2091c5678cb513f220b4420882f15720e5c5648aa51b5e3972123c2e1048e01845608a4f1b4a2b32527ce17149e2ab270bc2e1048e0d8c0308ac10e6a369e41088631cb9293e2078abd1ce22ac49308ab505c218cc2b58da71336274c7178a4f0fba196456b878f1f75369e2078abd0ad6091c7528a9d24c22ad417083631ce22ac43198a59010a283c4b98d750b5222e40558321072e21044fd89fd1d62267c6ec87dd1c5e1acc17482c120da199c0b18c169b4b1cbc64a4c278416489a173c34715390b866d28da713f2348c71b80611582091c738840f157a2ac43198da51b4e27e44b989fd133e27fc44a82e104160b9c9138ab485cf018456082471ce2103c55e8ab10c6636946d389f912e635d44fe899f13fe2254170820b00e601c403a85a901560b9c190836915360394041927885cf0184560820b081e2af4048808f00e601c403a83190ba62ae432d80831c023b9a170cea5153a2aa4558840f157a29640428a0f1c2e0e5c71e832306d22a6c0dc8a5d0b52169c35986ad081a0b8417380b90a2e30546134e3d98ae2ac270bc059063e0c941b480a501a9369e6d2840f157a091c7388ab10c6601640308ac100e601c403a882d10822ae41cb8e171b4e2b3c1b492149b4f0e5c2078abd0c6601845608e030156369c1924e1780c22b0418f8da78416174a6d2c40f157a2aa41238e71156218cc0308ac1066a369c4208397063e08446d24da793f2348c91a8aa91d4a369619f8a9c848f01cc03880750f42091c6d28337155136966d2807500e601c43d08339153a3b5c72e4da580ea01cc03887a1067a2b3a123ce6b159e20bc552824700ea01cc03887a11ce22ac42078abd0c6625e44b9891d13f2292c4158aa915ae3b5c4318a9d1b4e3a441cb836f21722a6a123ce6b159e01d403980710f4239c4558840f157a18cc12389f914962aa44158ad710c63a441b78da4848f39ac567807500e601c43d08e711562103c55e8633115e35d41238da30b52169c54d80ab08aa385c03a807300e21e842cf8e6500c22b04048808f00e20dbc55480fd075204bc189881d1fe9385e55a80611582103c55e8091011e01cc03880751572020c06d812d025e0dc440e8e9d200d091e03a807300e21e847388ab1081e2af43198da3124622bc4818e6b159e01d403980710f4239c40308ac10122023c54d85e50caa0dc41b78a9d15520ea4189831503ce02ac09780db066220ac114824715ae2b1470b8e3d1cea417a735ce6b00ea01cc03887a1081e2af47388ab10c6601cc0388075105620b44088ad715922ae44f08cf91496210455483971b5f0fcc6d7838ca06302ec19d83149f77218c42a4a6b873a29aa79cc36f1ccb016406c8091011e01c47324edb867638d276bcea510c60db47484e658caa39940964ed58e6e3842752c06115821cdc049808f1b693a860678e8586ca0c8a6dac2111b6938462f88d9186e22092549c3df228927d66dd8a9a8d6b077c11d41618e3a209206ec229081e2af42b580431206248c4ae8251049e0cc481484cb05c607ac222849101b90306431816080c301cc038807500c22a6c0608a931d4239fc3d086b513f2364435a89fb1d6227e44d480c11d42384456b89f515a6217c5668e850dba016c02e878d1526018454d840f157a024c047807306e220943a08aad0ad61b8c3ee81e715921e3c1368e7721991ad603a807300e2018454d80c11d4239fc3d08e1115ae27d44318aa915a62a4c35a4ea181822b4c7428a9300c22a6c2078abd15623a841b488251d4a2a743a0927e9d4b018454d80c11d420da47088ad713ea2b4c2078abd156218cc4318aa90dba016c02e885f0f1a2b34549807300e201d47528c4d1a5e27ec4e891651be620b41cb8ac90f1e2ae418f875903c2174a752c0c11d42384456b89f515a6217c566806115360da42078abd156218cc5498ea513a233e476b91649d4b03047088ad713ea218c554885f159a) (q (ReplayFast.packedGroup 6 0x447d740618c663a8a02dcbe51e8a2e7202cc05b0806025402c8aad00c22b0403987350e721cc438f8acf153a3f145668ac505da203c4f389051bfe08a412681e70dee115423e84e100e101ce0478ad280e3016c03a807300e202543d08337159e2ac440889e108060dd48a086552495024e0838091917e25e2047c05b00ea01cc03880950f420184560840f157a091c1d4876105e61bcc3788ab1010b079c22a8633199e255a02dc07500e601c404a87a100b6021419d8a9a810b016c19a806115820164556808514c62b3a02dc07500e601c404a87a100c22b0402c8aad010a2b3c6548ab10e6a2aa42078abd00b60dbc54d80bb15a6091c31987610de61bc40f38455203a38d202dc08f010a2b3c569807500e601c404a87a100c22b0402c8aad19522ac439a805b048e36bc3b089790de624740f382151c6a00547328a9a811f01845608059155a02145678ca915622aa41b680930e6a023c13b81e700ea01cc03880950f42103c55e8a6315a62a6c3198d98810b016455680611582021454e873901222ac46ff82f281232aa40428a9d15a6103c55e806115820164556873900ea01cc03880950f42024c048808f048e18cc3b089f513c2277c6648d331816283c2d78a9b06d609dc13a81e7043a0c5c05584330b9d16be03a807300e202543d08061158202ec71a85af03ce115437c4a0f80ea01cc03880951a0d27d603a807300e2025471487a0810b0214569840f157a091c3b082f3156218cc0308ac10de21154754807500e601c404a8fdd0f410bce02c8aad00c2355c5604085810a2b4a173c6630b7902160308ac100b22ab43988acd00ea01cc03880950f420d4c38f8ac5101e277c605822906620cb40c78a59010a20bc7ae91d8812b025456782f305ce0bcc19a8059155a01845608093011e084439c8276812b0bcc19a80611582016455687351e922ad456982471b5e1d844b786f31ae6082c55080611582016455682f3066a3d2455a8735012a023c2de848b13e90bce0308ac100b22ab46138aa905e61cd41b18da715a527d677784f285e7309c5548061158201645568091011e2b3c66d87390e621c7c54e8acd158a20544ef8c0b13ea163c5588ad304520bcc54d85e306c2293a179c81513d2267c8ec82470ed6103c55e863314b2021450787930f2a1f5435586b3031606d417949f580c22b0402c8aad00e6016c72e878f159237fc3ac89f508fa1bdc1058e77051927d655a8e5d0f1e309c5548cdb159e01845608059155a20544ef8ad70e3e2b145648dff0eb2302c39c8a9d0452371c1b089f49b8f01845608059155a01cc02d8dc7051a082c72f86f709c2488272eccdb159e01845608059155a1c7c562873923b22a7256bc06115820164556871f0e621ce454e8acf158a2b3456b8df98f22476266dcacf15a6336c6d74ddd81560c82613cad3184e2b3c0308ac100b22ab412388110ec227844f38cc9120a36bc39c87310e3e2a745668ac505da08a412681e71bba48f437b4daf848e1d8402c8aad00c22b043788e6308fa2ac2613c061158201645568ca90e6a2ac46138ab51cba298c54d8daf04162b4c5508df91cc5397655a840f157a0da454d81b900c22b0402c8aad19522ac439a8ad3048e398c3b08cc90de626641058e5c984f01845608059155a1cd456982470ec2309c3794e6380c22b042078abd048e18cc3b0921f0b4d397e00a820b1e3d39762078abd00e601c403a8aa124f5385e1d48957866e0c4a02ec3df0452451202cc059097601744ab844d0901255e6ff806115822b2402c84770b2a385c4ab4e3789222ff270bc01900ea01742c8850d242645fa6e0c1b11b8136be0308ac11bfe1bca65dc6331d55174e0f38cd485c3010c1ab825281bb28f42fe405980b201845608dff0de101660308ac101ba2ad41708acf0e5e1cdc38e8acd153a2b1424980591bfe1bdc1058aa10b7a2a84249840f157a15ac039807100ea26046ba895f1336132c7178043153639fc2e98fd69543103c55e807300e201d432d927880b30b8456780dd156a01845608e1700c22b0439b8a9d0e3a2b1424986eb14b601646438ac90eb21e3c7684059881e2af40308ac10e3a2b14249872f159a1cdc54e807500e601c4375805b042a005452d856b0122023c02c89590996010c54d8aa1137222f42de85c10cb6036c55c859101b204b440e812e9543103c55e84930ad6256426589cf15921d643c790930fc50b860308ac105c22a843758ac91cbe01d402e87b90eb21d5c0f0924c954b114c2864aa180c2385c56042e180c22b0470b8aa1101612ec3a580611582084473980dd156a2b1455080611582202c25d874b0422098c0f382e115ae01d403980710f4220344f08d330126024466a839715a6322c1d48aa515520fcc21b4aa181ba2ad4562849300c22b043998a9d13570d1c2b3c815045232ea170c40f157a199492840dd80c22b0406e8acd0e5e1ccc5678a9d068e037456682e11542018456089ab1c6d0b8606e856700c22b04566872f159e1c6c562881313be302c3998a9d04520cb41e882e11552397c4338e66935701844d542e180c22b04566872f159e1c6c562881313be302c3998a9d04520cb41e889e123662b5c731840f157a168c52c8085141e21743478ad3031a457a06ec0611582103c55e807300e2016c03a856b05c2) (ReplayFast.packedGroup 6 0xea420652efa5d64bba979caad0e294bc63908714a5df069c2ad82db25db003c00989dca5d7156c0d382db00214ba63de87bb1b954b9e40387ff05620c12972c8ef114d4b8e2859138a5c31ee44e452df895e12c4007803ea5bb004c007801114114b6e44c8048a5b321ec42c52d784ea09cc1568308a5ab1efc42e52d380ce05dc2c386d2a5a30d740218ca0a59f0ab418352cd8a9612ca965c20b06454b263e187c51b954b1e02885fb02654b160288134a587129c2e846cd80a204cc09686cd0bf54b061b581cd02614afe62280e51c6a293c31986350c6209240fd83b4a1cb473c87252bd87ee215a8ebd1d710194aee065832087870f141e1806aa57314140354fdf8752002c2058313113e09141188fdf03fd4ade3af92b594c21952959c59d0b3e2622958ca3d149217e43a34d39881634e418952af86920d0c56f52ad8bda1cec77252ab9b6e3eda954c2050de94a9e3be871d1fc21c4c84d81e30ebd4a9617690d4a547080c18f4fe38e263f8c38a52a18f6a004294fc7c1172d4a761438010a537215442b81a70d120fd400852998356103294bc1e3052202047d592958e321c4c38f84b2a5271f1442b529190662e7a947c0d106494a365c7882d17390eee1de83bb00d54a2e38f808ea51331e43ac82b70a521e3260fcc1f06594a1e4168b8e9c9b0c7c7268324a50b1f0c42e85570e31444e3449112a4870a8c9214771853e1dc2941c27f071949fe19a83231f8149ee3028a8ea37f2ee43118baa80b301648df51ed80b247b28fcc05923f1484602c9210a40b0164902400980b200227dcc0591f713e9e02c8fa69f4b01647d24f7380b23dca008c0590021003e02c800e80270164009478780b21e1a79ec0591e79130602c84c098f7016463d4c6d80b231b263fc05918fd013602c804c809f01640274c7380b231ca035c05900d530a602c8c28a4f30c4c18b86e502d2147c453527583f61b8c1518312a4db12a438b526990622f92930c05900e2003c0098011007e1c5a324c0590c961924035525f8b26165492bc323040600ea928c179229d49361598218a0fb0164009907c9e17016434886931e15492e4fa8c14a48f0164108912b0dea14cc8fc524584522eca91ec6d50db214b42c352398d0e37f442a82db07fa398c0cc85d109ae1b6291ac0590d0e37f442a83fb18e61744917c59b01ed483602c920ca44f16a4356907b02c604040dd80bf1186238286fc6ab217e437a3f5c7e90fd541fe02c801320fd37be3168633160a37bc583522587f20e3416a885c8c07069c301522187be0fa45b08f3b169112462488561099524b619c822903f21b944d289af190e302c484891d0e021c0c19683311476093418983170a86063c14d840502d20714496521f85b208ea858d0b10b8134b617690d515ea0da4205839704520c7c0f38d2d049938b64258e2d0e0148668bf92158b3e47262ce91b193e246a641589dca2ff45245f29175905a2eba8a4c82b10622eb28a1cbdd228320ac5ef51398eba1d5c16a828ca1a70bac869512180b20044007801312cd44361e9910b86863a6a884c0590f523dca86dc2d3051943365a28835175142ce4dc88bd0cca367a50fc36d10da287a84dc551089e1432283c0190a0e0a3a84bc72b0e2504ee60a8881016604ec45a4c938e5a324a849c2051f5542363e2885ca0bf1194262505b8e3e1c4a80ec14d07252ac639f8ab09fb73f6c05f500f8f2a2a727facc991d353f7e47488ea9fbb08a411681fc9faf0eac175840a9f7727ac44a89e119f20eb491788409f5f228c8e381c49f47073436c4f498d123ce63da88549df30fdc1fa87a081eb03d403b4267a4ea0164133804c9ddf0dc446b4ee78b0e1b4276bc6930f413b4640082a506091b0e02c86c3039613044024ead846a09ca752c2b3071930ae02c850b0a0a05340aa806b185601e2748c82f162d39fe1b7836d15b62be41148e011d7a1c0273bc50b096539d602c873b0b0617cc8fe86d106de0db4026914709e611246c44e7388ca351a738c65b0d5539ae5a28b3f15f62d045518a6912e1399e59f81f915f5399658c8b17073a4232731c1a307f9397603286569c532d143b18b3e9bff2c6456d8b1701a70d040694deb88ca3ab26e5c059001e00226e3c18d16fe18b45d04daf83ce087416f826e9537199c54d4da98a92148c2c4424981760d341244da782fa0f3a6b8c7a917b134fe5398d3921b5341e1fb83fb16c20e645a44cdb8d2a333e3df885499531f0442b4c5f892611942b590b11b3d30ee16d87ca984f0cdc07280bb0372312c6e5810695af1efc5ec4a3381ca02ec19d8c4b1242249c6648d2b117a16a43108a3295a730ec6254acf8f822f62566c0590022004c00789f0959312e4562c4f109e614ac2434ac190c2215255ec1e71a292ad602582769563012c13a4aad85b201c602c80708f930c44556465386a2194a3e3c05902e201aa328c7c701021f22327c64f00ce1942556c02121652aa61a59120945f008c5174a478046291a550c33f22912a7601b9142953700d48074a5986b6317a527c33b1bd5283e044909a93eb0d2c77c47b38ab63e8a37cc7b323611956168905a8b5f07846d4440f814e4422179c45509d5091e02c8011001e004c4c4409580b20044007801313ed023e6b8807580b2003c0098011150901ce02c8d3e80e3))) (q (q (ReplayFast.packedGroup 6 0x4e8a80ad03520294e9e5f3833716bd4e962ce859f00f54e8e00993a1801e27229bfc0a326fd4e7e2ce859f00f1122626f852b09114e76033806907954e26269844909094cee5e68b0f16e62bc49008b988b93172425942f18b220bc400c933b27121bb49c6939b0022054c0d3861f1e06141414584810eb21c7c39887cea7370b5c9cac28503c94e361fc83fb00214e2699d82f107924e349c44f639ec62f629c6c1a700220fe499f5389a426187c0a9801107f237ba9c2cb151cb62d8a99dc2f12712137c2708455271a1bb438f87390e6a1cc49c28f032722004499d81a7272a4e669ac93979f0220cc5a45395a72200441fb823f03ca1d549c9c87b10a94e4616d82d30eb14e3e58a8be316620d4c58a8bd321162f8a9c6c2f107924e1c00882db0eae4da29c5c87110094e2600c848509021bb42929385a70a4e1e0d3819f0c3d4e16008807305a607929c1cf8126f54e06103806aa6ff05c40ab537d80ca0a429bdd071169135365cf8bd31a9a2de2178c59105e14dae3708b3ea6d33e7c5ec42f185e2020403f801908aa4da4376936b09fa14242a4855321761204270840126de1b449bcc86907f94dde0559375970a28c45eb5373826604d40bb80d8a6e32d145ae8b2b176e415c578536f97b22e145da8ce58c663392922d245160d4dae178808100fe4dac200536d9b3e2e5a9b5d3690dda0bc4040807f00320054348936502ae019c032848109a6137c38f87390aba1efc148934aa6d30bc4040807f0032005424383c900ce055c9b28400a6734ce45c053658d22187a9afc6e5165207e4586514f86c2453a178c59105e121de4158bd88e1b219436842f185e20064386873b0e5e1212386c2f1003221dc39884810a4a484c3868deea6b32f8c5f28b8d19762ef29a0c80d179d1c3639886910f6a165c386487785e2020400c8455090e0f24242806700d214ac90987250e7e4d049b2867f0ab618649ac821b03c20e4c1dc8876a6b30df4040801526d24d7c9ac5369870a4d2a9b1d36316614d9600c82f107924d0422a84850e4a1cfc909861f07164da40f38d2126c94da6040934aa6cf20ac5e853418d221ed49a0536597c249045e3536397c62c545e4936183f2490243bc30510ee20129afc08100fe0c9406a911707fd4d761b392a2a6b70d9c18f53599a424d5e5e38a9115a22f44589892d165d4d565f28b9d0cca2eea9a9cad5152a2c545e48bd312e22cc29a8cbdf173219945db534f89262dc29a6cbcd09262dca9a5c23f03c94d26664882b268b2ef40298b8c85e30bc49a285091bdd4d16178933fa42637ba99cc6331761449e4158be29c1b0c7c192836501a937be5ec8d2190562f6a672ceab17ad2fa66648aef1b662e12178c08100321a445f482f10e6a1bb438e8737047e16440f284810716149430f42f18b2200643488be907e6020403f83d108aa121c1e4848500ce01a429592130c3e4d0427087290e820e2c4279339047e074c0f281e704364ac45ec8f630f1e33941788b4f17022b8c5bf8b010dc24a9444a89ae85e334842d3897516b60bc45864d218c6637bc5d88b551be6449c3724ce597862e1c5db86331ded2fa62c8933f0dda1a44040807f1a42350c5f48739047e07941c5934b0c3d2fa637683f3003200541e884810e96019c292852b2426187c2cb838b070e03f40f2821d04b6097418f80d919ca1b5c0d58b2917b22f5c5f4880d13d6225497a8b5a99cb17ec0998bd7255e3392690c6ed0d220fcc04083d1109e21ec2cb870d09c2134c26f871f0e7211ec369855d047e06ac28481e5070a09fc035817703920c946908e0d16c22f845e88b1326870d3c8454e0d97ae3f1440789e913d634ac44a92f5169e2d4456f80bb1455348658c8adb165a2cac57c834705da10446908e0c8e1b1bb400c84810a4a14ac30f855d071612dc38681e4a67f1a449a18387267e187a9a1c69107e601fc1e893431a861d143a184e509be164427086d1268a4d229a5c55510a94d2600c801508aa121c1e480672426165c0e980d901fa04bc594934917b23d8c9a35349924227844068af3122a2e6a9a3cd2f0dc22f029a2c2030792187c1c5831f04b607929a1c6910032213c99f93418b22121c242852b09a6157299fc59107914cf62c884870e6a21d299dc68303321b4a99cc2db25d61b4c3688199109e0044328850924254cde26e852b09014cd60a6817d07254cce4178966a6633004196532f90564bb2996d2ed265720ac5664f7380d614147b953298eb21de4260901da41a4072993c1a3033a0e52992c2d707fd4c8e0ce80a701f94c865e8862d17494c7e033806907994c7609b8f0900a14c6e4388fa2a6330f941f38bfca62f08441af8326835f06bc356819102154bb600892eca62b1d8c6f0505986061c9c13a4c918452279c62c87010a86277c605905906620cb46b6849b031e3242989c8050ffe0b24152873306094c4603583c325753ab61018eac9af3160c6bc52f1846a4bc2987c7110e321c8411d530d8f723502985c7212613081463e53079d62257c3ee8a3909894c161068326893f06dc0dc849ea607058c50753018e421c4a800c35920014bfe1e484ee93871a5c34a80708eeb015c4e18774a5fb2c4c97dcaf517ba3e545dd52f985ee09b2936c7c324d923263d788c8a23302ec599911916c14bde00989c8a5eb) (ReplayFast.packedGroup 6 0x1a494b54598d2651620abc59102ad525e3d4885a995732ac50e5495a2e6216442b868f0f1e1f040078f0b00224b7412389bf101a32f62498cbc914b05cc452549386ea04b20abd36b0dda0bc4a4986810b3e216442e802b10d2522c0ab861f279a155438f8739012a41fc0089121048e2b341ce8a530035055e0ab806702de120427084df0da5524e17884550b3e52440168cbb0f82515c9cf4cbba0fa004465d549188aa4dbaa47cbd9176a014c5c2548d97062dec6cf8b64a9173eac9cf4d6782fa359aa44c0bb1461521e7e88abaa90b20bc59e5483905e2cdaa40cb910c662dea9ecd3cd27b251bc008547fa4821b843b392e5a5ca07f2a3eca3102d63aaaa3dc0751f522a12a3cc22f01d22a72a3bce0115ed51ce050803aa8e30f4c5a7546396a2380456f545d86f62a025f4cb29101a2fa44f053999b662bba9b5d45d05e211549b485910b3e3624243848509120f24033806909c213943ab875d28de44e4a38936b0d06518a9b5c07f0b5e167c2c893990e8a1f3ca14869310b2187c43d8195033a4dac06c80d506be04d29b5c80d13c23324097947326d551d63198bb2a8e70d7c19153998b221ee49cc547182ae4a742ad861ea8df1d5c16a875c9d072f9c4074d179a2e003c5668011130e3a0c00d536ba6d651b65c58b2f1b662bd2a35c20103c951a6743813306d6074a9b5c80d13c234bc9b55467a8ce21029b5d36b28cf20bc714536b905e4daaa32cf3512f645cc349884d181e1d641688074a8c7187c369819502ad518643a86d7032a073a781c5551e05517e46c8382a8bb4da422a85911b12121c24283c900d21d5c3ae8f8522721ea43d5929d27321a0ca285457a53a1d620a8c14902a2515c035545b84523432a2cc2f10055515e81d8076a6ff4dfc1925455966a2ce46cf8b40a8a72e745e88d9f16ed0fa61f48b48a8a3138426f86d0a89f2d241ec8b60a89b07e4597544b85f62012a24c6910d264fcaa23c68110ca1b44a22c6431b11510e5a48be116262d841a383d327fd50fe5c28061176937fe6ff8b22a84f38bc5a642f18b3a0bc2826c67f0ab90bc61788531209a50fc3769426a88300444e4543f85e214c42c88486a87b0fe43488012a8770a0c3ae543987f20fec00986910f6a1572a1bcbc917be3a0c5f25435973a2cbc48a8af4a09b164482649178d221efc48b53479ec6203c9a389e0a86709fc4e4542fa7220a0c3ac875d0a121f3aa06c62128154136178904d0a621154a06942f0c8e01aca18c2830c221d72a17c611285b484c9e2542b9d56280a826d04d270550a69fe8be0a7af00e4136504da7ae1bb417885310b3a4134a13c5912175505669392a4a827399459753f990c634d2826d36905e214c431084550b3a4134323864300d6167c308875d0502280c75589eca6e320bca0a504d8b3a16449b493d727221bb417885310c4211546c5904d09ca1c7c39c8731284e167c30887570f7e4dc41fb8ef9002241f419e8ea314054dc61e8845506ea0ff47318199026a50049fc893d26e22cdc5808b87169e3fbc58e5371a8024fe449e93711d523f0c5a394131621509ea0d8656a84b26244f6898328470d1c845542196ca2dfc7178b86a83f191c035541da82a20344f08cc9105e169c5c5541b82fe0604192541987864c5aa0bc2db10a950567558b36a8272d7c7f78b2ca823107c21086d8a81f079403c540d8c421154a05cbd71d562e127d1c8691f4550267be8b4898330a0460c8010a7af0bc42c893d6a80f0e649fa540587460e7458c5403a7c22b32a00cfc51ede2d7a9ffcbd117c2422c58953fd905e2d1a9fdc82f167d4fe64918d23101e2c446238bcea7ef21b487a53f596922d845e88bdd14a62c4a9f9c01327e300449d053ef97023aac5e253e3935a313466b89e7101a169c5c453d78b3a36228cccb8b1d562f82178c59123320bc490a53c18b3e46c28ccd3c12332214c30b8756a3334f5c1fd83f3278246649c886ed05e20f442ce859f27c601ec01e803f13ee14149e68c0f21761ce4123907d13064fb61a1908aa7d34834192535390564bbe9a98bdea33316449eb93c105e20f249c3859f27c64fa43ab885325de156c0099198a7d71cec39487cea7d30b6c5fc8078a7c7187c1c5875ca7af4f8c9eb82f108ee4f9e2cf9181a302259a9f1d3c127220bc49f181a70f662b340d393e0a7c74f049eb939105e211542ce93d909c2137c39c873527ca167c9f153e58b3e01da9f1c3d1140627c403d8967130627b44068eab13d618cc44a911d0da61b440d5842713ee0e741ac840ca7b34f349ec8480a7c320bc89053d785e24f042c893d6a7bf2f8c9eec82b17c14f6e59f882f178d4f5e1e4938727ae4e941e48013090e4f660349138a7af0b6c3ab53c185e24da49e08dee99772b3488e8cbb14054f061fc93c127514f569dc880ea7a72f2c3c88bd4a13b2dc45868bcb172e427457753d18c662e129e7c7cd00e94f36292844b090141a68348b02a13b124c84e53cb993a285297ed2fd16ed4f262ce93c78b3e27229e2c59d0b3e4f0e4f88a0313de32ec4f653c180fe3c0c9c353bfa0e22d2a9dec08107f94eee781844b00f5399e7338b16a7730cf459853b789a64eca9dac82f16894ece22484b2a7630d9419053af89be14ac2c253ad9ae64db65b8936d179547ee39591faa757003c00d53a9a74a)) (q (ReplayFast.packedGroup 6 0x2ee29a0cbc726724fba68bc0771a2d00260ab82f122ee167c736800909121c349bb870d1bdd00260ab82f122ee39b424284e5090e01a403393890912167c22a874500124cfe99f91b0978b054c341861e8013167c340861f0da61b440a9886910ba073c1b28009178a080c9cf93a50f952f167b183650f1e522c7428309015609b410e8bc50dc226946268c8713ce1c049a04bc5978a28c45c04009922e51bc909800920fa280c0998f73815628c2736c15705e245dc2cf86ed1ee61cbc38e87370e6a42ec03380690a563c6c73693bb0b2e4f4c9e49491a63e52440f2531f87120a14a529365263d524611f81e31f560e5430c885ca7a7167c909875d140626fc4c4801b13e227bc50483890c66187c32c8e1c9cdb167c325936b0b2e12dc3258651209a3cec9e986830c320e54736821d272a50b69cf828ea7a73cec32585970b3e187c1c48e6d043a07944e44e6d97b64f4c5ad8b7117962c345cb8493067e39b27b9c6ed02ae0bc48bb859f08aa3dcc813871f0902019c295925d278a5204a169490a76f165c37693b728e95206376902710ea1b44a60867f288237ba9cad395002151d6a3d948b279d5106a37932ca78b444c43d917310ae216494993c90f864c7e3498010a227167c34091130c3e3cd4846815328813dce0ab82f122ee115498f93c51ee64dbc2cf9377a42646c27b9c15705e245dc98f859f0dda1cc42408067278a14ac03484551ee64ddc33f868328b32724a19c011050a18641ca53778b3e497436981ab26ee0c8c1928335072e2f6c8d4cbd716b60f7c8fa4f738b3e3dcc7c2946f24261eaca6091a915994f1639884810a561c349e2525d8772445c92e53c5a8b2055c2cf82f108aa4f1401586910c3231a465d470d8d021c329ecc7a91ee54c7e0ab82f122ee167c98f93bb9bde4dae909807b26771d5ca3787cea63f055c17891770b3e470c24080670a5611542cb84b7263e4dbc48b946f242601dc65d531f85e245dc2cf874b0dda38345fb84550d02187c36981530712073c3ae93771d09470e376847b241a4fa41c6838f0f8e0a0ca1951778a4a0f2490686ed071a0e3c9f481550f8e0a0c13f93ba9c372f445ee8b1316c21e4470d4e6d87be39b2539ce3115f1055e9c1815714e61c743948591090929ce2c88a729cd720bc7358b169f5b2d842da8ef787a60cfc491893d1a5934d6584912f16ad331699d8b2a94e70bc40ab864b08aa470c24384850792019c03484e10e761d0453988631a6a216442b931f0d26475421c843d06de0742539ca731f5a331459f8e671dee2cda662d4b7105e2f1c5899177165d29ce32594c91f5a29cc5c08b8b170e2c045a78b1d0ec6485a539d36b0c662f1c5898b61165e07e46628a72a6d720bc5dd4fad80d2167c7d6821703c21d749b451c382ae0bc4376872f0e6a470c431885910ae1a4c348948b27b21f2a8e1c45505e2055c325872f0e6a1bb485d85970e6e167c7d6941d26d6470aa0ecb3516922cf45a08b37168a528459c51c3a80e52d42d38b8b17062e1c8e18b00a80f25d44af882f29ad4dae0ab82f10c96532417881570c961bb485d872f0e6e167c7d6936aa75f52045ce536ba8264e74a02936b17062e1c5808a53169d4dae82890cb0c664daa9ced40716c14dae5dd8b0716aa470ea028a52a1972f743198bb6a0a351d45e84fad80d2019c78d939d10c60d8c69a885706463c7c09091d5087d3c6e192831f06d20352325c86123850a4e2da8b0082af055c149936b0e3e16446c5429385264e0a321c4b50ba10a4e14994288b6b08a478d429385e2055c9b58643283a11f42cb86490b6a192c376845521961ccc406905113ce31649d787a9052653645ec42938602219c21e843905723eb414981c106f14ebe43390f510b615349d742938f6e1ea43da801105253eb61b08fad00554146a21880d13ce31644af94d9064a20bc59a8afb16822c5c5998b390926361482884c8a1970bc40ab936b0c86507423e85970b6a14c422a874b0b1a1884a4a9419101a27844f38cf912be3164a6b93b52196527ca5783a32961432ea4c88410faa20bc59a8b4121962ce2a6cc2a929321e3c3ac8f9ea92b21ec25b880d13ce257c62c9369122e535ca6c86932929536642d878f2931535e5e88b9d17ba2eec7578b76a83b1154a1486212839190e0ab94290c86188422a941ca9ab20bc57d91d91681534e3fe843ea9a319fc36843d9966a0f645a6416782ce104aa1fd43f17b1533e1cb94cd81560c92053c0a70075532e4b089d8a9932d2459e8633166d531e0d2819d0c3d53169898758a98720cc4158b48a9831a0c30f81950dad52fe94e81e4a97b3e049aa54bb96620d3c5b154b9966e52de4178b8a82af055c9c154b5969e2d840298b54a967321c64f54b1966a2cf47578b40a95f2c6c5918eaf164d52b6027837704d952ae5ca8e0115d93ed67da8b96a94b2174781861ea9371f8c14e87dca52f2b8c5808fff169d055e9b586ed05e2055c03e869328b24a5c79a85970b3e217403b878f294a50a440689e718b2526ca54cbd1173a529e64f8b76a94b1ce423d934b29471d54140861f029201aaa50c56b0926014c66584c4a93f20bc59c549d92be3aba653cca70e09526e4f38c59293320bc59a8b41193e2ce294bc69300fa01fc37685910b2e167c42e80770f961c7c385848103ca) (ReplayFast.packedGroup 6 0x1e3c325849313de15ac1148ca68dcf2f4c58a8b79173e2d8c5508af68ca3049c2c886ed2176019c270815700120bc49e38def0b22167c06c87350e6e1cbc376859708aa192c9bb8651102e206443181d3263a4274665948e8ca3216442b869109cb3eac3e544e18e3a1ca424241278b22049c1e4815705e2139432884e10d7b484c90c44e185e2055c09384e50b22121c0348009090a1cfc10d84e100ce4e241e4848908aa1af45f48bc50dcd2fa69a0935f135b26b466b948e9773513458946e7a67e0f3c43894d127751af62c884850e7e167c22a89ed1342261c9b089828ca3164424284e1090e01a403384890b3e1154a23802b27b24f0c30c8c692891139635e8591024e121427284e127120f24244859f0012055c17884550e8a1b9c8d8936b0ca24dbc5e2904d265a3b84142823304c20b72373c5910792167c22a86e7242651bc48b8d1713d91b9e2c8848700d2019c22a9377278e16443738ee101021a4442c8bd71ec62ee49169340977321a41e783091f3609b419a93468dcf16440f3893517720e3434083cf10d21b4235ec1270b22121c0348009090a1cb410d872509c24e241e484890b3e055c17884550d7a1b9c90989ed1342261c4f8801b130620343b1902313c11b9e2cf89e50dce51d45eb859126de164433f86d30da221d40e6931f1f85279603c807b00ee4f3a35ec127001216442438069090a1cb410d93890792167c0ab82f108aa51948898f0313de280c67289f0824f165c2c8815705e2049c27093cd0bf61af44f291132431279635e81570b22049c27093cd0dda0bc49098f031bdd1af62c8812709c24f342cb859f00121af44f689a1137e4acc504833d0926204c4f38c59139237b43ab46bd82ae0024376812709c2164499b93cd0b2e17ec25b8bc5090201a403382f124262fa439986bd197621c44f24cbb8b2e16442fd937517b22f141e78f9b272a41343f686d703562f6c5eb8fc516522d6c1d491a897d316449e6815724264a0a093c59f0b22002422a81270e421c7c028848100ce03645f489ed1406268401d807900f601dc518925319752fa600481270b221c7c240852b279a1c8438d86ed0b3e165c0ab82f108aa484c7819285178a52049db867f0da606ac0e68be916222e245cd8b2d15e60ce46d980bb01270394049531f93c233245c2939916514a162c8936ea3eb432c5c34f03a6ee3c0c7cd928527293c0e98f839503ca1864385885c824f1bb42cf85970b22002422a812709024f3403380d91e064cf44f68039140626844df803b13e24acc5048493067a204c4f089e713be332462c8d731b66272474c89930eae04bc0e6878f035627dc38283a9065647d299ec1570b224f345e284810a5601a40338597096e0024178933d267e0f3c43889e50cfe4eea99fcbc5071e3e6c30c93950da21fb4826533d8b224f340ab9213178a120429592838b2e12dc3a58ee1209a1e3c5eb880d13ce31645b88bcb193e2e5a781c59f0b2211549e18591024e4f340ab845527c5049e2c8859f02ae0bc422a873908f63c0c093928313da3dcc5014f038b3e11549e1845527c6115430e8f03071e0e547d282a900d60ef4a1f52838e7213942cf800908aa049c4f68a03134200ec51892538176264c09781cd06ea4dca093c73108f61ce426f800902ae0bc492981270cfe1a0ca19412789be055c17886d30da24cf421781cb024d494e34086d310b221740d588691e06484c30f814d00d609fc1c6839717ae3f1440789eb112a470e5ea8b5b24a62c32781cf030c3a45de14583949f1b48347c693e8801316440044e6d84063a12300c3b9229d049e941806a8013055c17880090a6236246c5920d071e05548e1400985e2055c8bb859f0012138499b848509021bb4033925d0b2e049c38e871b0bf618045e28e6d222621d44e4933f0dae19fca19533f824204ac9654e6d92f61d5c3dc9440824f055c17891770012138424285970b3e120403386ed024e17ec39787371e364f4c9e494911bdd049e00484e1090a1bb42cf8127103a17dc78f412785e2055c8bb859f00121384242848100ce1bb492e8069266e11547368733267e4dd44e485970c02049c5e286bd27dd049e1928127063d1af633f86bd27754fbe30f838903ca08745ed8bd7101a277c6058b5b161a0d648d953758d0200aa99fcbc50b3e484c9ec807b288139b62cb86010b3e49743a583651d0a02ac0928e6d26e93b860088233272939b6909946f007a0c24136400982ae0bc48bb859f08aa39b4243848500ce002439d933f1dc2484c9f78397278b3d8c5e086e1189a27ec9e28bd8a7df0e340f08f1aa78b21049e88c1aa6ef054c34994a49dc3280c4c3801b13e227bc3b18ee100a54cfe2cf864b267d00260ab82f122ee167c22a937700124f8c8d846e780fe01f40a987cd072a078c38c40099cda1214004872502ae4ddc243806727120bc48bb859f08aa51945eb8f63101a4d044f093c524ba34bc0f386e6a6ef39b42428009090e01a4033815705e245dc2cf8bc526ee444c9f783b9071a514403c828ea8a30ee41c6859f03c249729f7c72510ea514433f9458a6ef055c17891772712167ca3293768013055c178917700124fbaa1fcbd716b62c341ac943ea7df11542cf93c327c7484c9b753bb80224e547d582cb10092ee69a086e524824f8c5c48be10c66)))) (q (q (q (ReplayFast.packedGroup 6 0x2f9458a8b63271e2cc45ef82ed0752255c77183dd07b61f7c0fa853f0a32305a6fcc14d10ea3ba432c8d4d0b2e05e49f7882b26a90de67e189e119f218840c08f2710e64a846fc938f07a20de479782c9060d37e64158bd1162637e45ee52a1a54220ac9a193a187be2d82635d3df029a31ac97bc3bb21f70e4c14592189a9b187c3a9839299670cf45974c6b829a1d845f3880f13ce277c62c8d7321f632cc5e98b7918d619642cb8d9f173d31ae30f859724321d4c6358d4c99672f9c40789e718b232ca774d14310562f447748b609967165c8a1882b17a22ddc6598b9ca1f7203c4f08cf90c423c9c87d92a197ca2d8c5258b30a1f720ac5e88b7717ba2eec3c890faa0fb41f430f50fb8ad644b283ec8750da217d4a304f038722339e3bb8dee86f310e421e81c706f12bce065837a8c1f18cc5de45498a922dda2bac3fb07f2003c65e454996ca18cc5b545318722002437b8531041615241fc83fb2751152600486f70a62082c109860f0a9248341c88575285a0e522bac15502a60e249d28733047a4bdc3db807905ba14043fe90fa8a9350b41c6453180121bdc0f3860f0e621ccc1c88a5b0a62085400a85750a92219c9b8814d266a0e541fd859106ea165c07e86cd1e062bca2a4c215002a296c67383f907e60e1c65e830526ca1ed42a4880499cf077c1ca814d02a64dc45ba80110d224a825bac7b705f60b722bac0090aea0e4c3fd814d00d6187429b45318e66296c0f3873107220ab41598209247608f49d28cbd0a6200ac5ba81a1109a219c16e93e3012a1e845668f0b0752503265ec3d107f20fec123907d284641fa5baca5b247614c401581a119ce1a3c7888857048e41f483f801325ba1e3c1a38813197a26fa324c6911e71183e39887330722002437b8b7510ce1fb49d0821304161924a1f831d063250b430783f907f616742cb859f25664e944df803b13ee260c50486cd1542452a307c3950c1e2172a1ccb7709262e72781cf0317954e8643388650e66296c9d08649197e184c1c953a190ca16445e74b7596ea2f5a950c7b510b52dd600486f70e660e449508213041650fc90683b90a5a149c5ba944107f20fec182880518e61ed4a1c93a0a88351041ca543f8c262c42950c7330722296ca1f9447042a19242ba8181197e01ac1f9852d072a2fa430781532542216a2bac393071a05341fc83f3271a01ac18287b50aea2012a23c73314b60e441598209179e48eca2383d10b265092a23c5312883183c015543f8e66296c3408f27055a0acc91d8fc100560f441fc83fb1a1e50ce83f908b048d4f8e10a82ad14b614c40a993e2a85716742cf89dc872337bc1c8859d0b3e48649b5828b0a1218748bb875927221f3aa0fd21305160794284875905b21f3aa06ccd513414fbe7939310a7c708f416e8012a6231b5c27386d4872300243998def0722397498992ed27c6397498992ed02a64fbc8bb9310a7df0f449c753118dee14c652d8531042942ee1b09310872337bc9898e5d0e621ccc004839127a242ec9f1c6f704164f4a85dce5d26264f4437b815303ce296c3ae93e30a0a08540359177266a164499383f1033242ec57953e385660e4a9e8c00f20f90e466f7800907221bdc10593d127a716749f253d1a62639749954391872237ba9e7c7590f1e279c62c882b29514c4e3d691b89e4f1914a0f4391a6ce20344ef8c0b0e66002472e86f71f82079c52d882b0eb22c4c59787ad04523354566832d072e054c1e883909d4b3a9410a4e5d8a121eac3ab48b783d6088c45b4bcf80d239725bacf2726252c461c7839305a60a3a579cbcf17122c445ba8b2d15e633fe19c822919fd4f0e87a806a9e072c341148f02a6872f445898be116c24d0c597537185660f3a298c2b307210bc679a936882af2de45de90ad17bd002600485310b22055c2ce848682af0bc42ce8156a1770144a4946eda6e24662178c6ed0b22002429890bb05e14dfe30991328caf2dfc2b58b6485e31644004853105e21154a06937f2786195a9bfc64726fe01aa85dc59d21754f1e9068f1aa78705340c0838ea77741f4008942aa76f08a4580534fa69e1c12826c57b20994eb64178b40a73322bc70b537fa87618548995377807e00ec2e8537598b616d29b7d3b517b94d861dd83909d6715ac1768eb313394d7e5b88bb51c3a2f2a9a3cb35167a38745a0527da4fa2bd299fc2d505a21c6299ec6910d264a4c00940098b3a0022929d253165d4c7e43594c0a5a3218c21e91d510ad4a1606a8a80a50719fc3418012a4a72ddc5c58b13178e2eec3298af4a3534f445da511387720d8c84ec38d059210e2811cbc116e22c345948b8514162bba7a3c6911996004a6d5cdab26fd3c0e5b88b0d25a22bba6ddcdbb15c537b658e81f91601345e1a1834715f9339e2a6855b100933968598c9e9997217c7884cbb90be3d1a4d5c983137e124c4d54ca7901a31a69d689de97d31edc433944a935b054c1ca492d8672010c0728ce68ca3155c2ad8718824f09fc0f2400982ae0df400484550b22167c09384e10ca212141e4873b0e8226b490989a1130e00bc4a492b30036260c4b8892c935b37bc09385910ca2121439d82f108aa192c2c88f63178226b437046518b22049c270859f0b2e055c17884550e5e1cdc39a93cd0ca2484c3ab936b137e4acc504801b1306) (ReplayFast.packedGroup 6 0x186c0a68fbe8c1f088c5f28f810446183c5ed859f296216741dd89dd29831de49e74a2397922f8c40689e11662288c5bc873f162a118c0fc883b19bd1af610b81e120d50a764518c15038a25ac0d8829c8c1f088c1bc8bc917ca32d44fc94c11f0216445f2839717b62d8c5f18b8d0d7a53443b087f10fe60adc260884127c6183aa68cbe5072e2f6c2ce859f13ba0a2c5c68be328ca484c3ac81530a0a1fb43f78395241a066459886d7177a33549ac86330dbe292a35ec39717b618840c084c129a2483429386bca9a32cc4a5d880f13c233246998c4906262de40fc873f162953061118be51f02088c5ed94b18b3e16744ee828b1f060e4c0cf814d0982519265ac223196a2f8a661c6e51986255a819c1a7206552be169838e8d8713f436185369bd337a430f46c38fce157235fc929066510f621e84390d7e073419a804d10261b0c27654a9802644727dfc4c10f5a3efaa52c3bb07de10f2136c35f041a09b2a50c73f16e152665b88c49170952566cf89bea927023404486b2956702340438ab30926132a9eec3bb289919ce2c086728447088c9ee5491845e1c0215cc77b0571088e1118deea8cb3974a328010a90305fca0d826306414b8e00c92e2a8eb080c70654658f5a515aa2cc87119c1088e1119396a06f20bc59a422386f2088c39f90370ec2164440689e11a5e20aca20cbc716ee36845c553e3829a3c9c6a681790dad4f3e2829212a637280c31989eea0d74074282875ca03b4074035503784461cfc2cb880d24320a2c9e75015a626004255fc581157d0ae61df82ff05713e2e141875898c34f941ff42b98506083415c48458d56305429d896b1089088e11193dc941b484c7c185050775223e80b8468908b2ff42b781b10d5d1b0e63094468447164411146758112022c208422384464d9a334c00f20fd0f8e29d86fe844f14142bf853684470de4a25866904461b0c113888f290d089e7bb82270d860de46f78749272e20ac60e880d16c227846978cc9288e3f341a389e718b227846998d2f1522294425d87d30cea0f8c3bc85050afe14dc3108eab0ee7117c6488dcc8ceb29445978bb91c9649d43b943e3a6360f4484542278d86088c1bc8def0e92396c4f089e91a5e267ca2394871eee396c4f38c59044e51444f08d2f1ab227a44cf8cc906b2100c25d87d31056307480a8b2f220a3f3450683e3108a19d437f87790a0a15fc29b86210d5614ec7c54a0d93be330441989eb112a212ca20879b206d1b0e1a38def06f21d242c1867320d61a0c33f93e3141a1b0a9e1c4c127854c6e1e1931b18091b0e9cb882b16c22b3443883bb0f5a0bec1f786c308794f8e4158ad0941b1f4c7bb8403101e279c62c945113c234bc6ac8a0ca0d70de440789e7120a37bc3a4945920d6203c4f38c590b0619cc41593e316c1513e906944d871e4c6e1c6814d21e141ae7bb880f0806279c62c945113c234bc6ac85830ce61f4c506c82b202a2cbc33a908a937b145c370422384464d9a339c77900122afa335d2791829088e111866990562c4a111c80d0ce651341bc8749068e088a14ec56f0d65088e4f389e11a5e241425d882b15a22e2c5dd8223141a07dc14e918c8447279c62c822728a227846978d5919921994334866b20d6088c4594673901a0de43a48583289a19646f789e113ce34bc4828c59288e26f455f931b1056089c9f18b610cea0d6433953e3a7c63d363c78e30844f089c3ce87008ceb0f44a27920d071a3e0c1c78283042e1f1c192467393ce3164a2889e11a5e35644f5889519921964a208f4d173a19cc5c58b9d233219d48e68c16a88327ac44a89e11a5e51028cccb8b08ce4664a30c5210dc14c6e2c1945906b20d74553931b153151660458087045209429f1c58310e24f8c3bd90f4a7c701ac0e593eea1e30a0c0354abf8ef214143228536937b279c62c945113c234bc6ac89051a6619643e98abf10562cbc5c58bb906a643c480a846314761b943c7879b16c2147c9f189bd0cea2e72a28c037006a1c0a55fca9f06a62afaa26c379289720ac5e3531b8bea4c6aa24c5050a6d3d362ed8f4c8447255411153e390e2160c2ed93e30da21dec793544788aa390c0045037982a0edc81b8bfc854f0a9c66c5441a48628327a6c9df1816279c62c82290e063d34199506b8cd641aa111c0050446126c381527988ce1db437049c1836e1aca3b9c3530ee6270445580bd062d43c60fc8353101e278469786e508be279c62c8d3308c6434493a90f0a02b07e41a9880f13c234bc37284630a3e279c62c8905147627ac44a8d3324f21e6c4de83e3248640524dec353038a26f493a8772a4f307e41a9880f13c234bc372845f13ce3164699846321a227d4878d27921e20c5aa1fc195281b05bc0e753e390e2160c2ed867d21ea3c9c36853a9894600fa9c7ce3115f53fee7588bd5176a3fec3ee5091866a42447d852f780fe1a0c7834f039be62c321bcc3791e064efa95cc7610ed61da437b8c15040a083c0af92b922714a86375877d23f1424606583269f8722748484f2f8926475a781c379272d37e60c8818b021531ae1a38afa87231ba40044379872237bc3be8fb906f2053490690fa86f30e446f78fb90efe1df478186eb18d61ce49ef814d02be1d847e189e113ce277c67c8d331d6233041bc92f7254237e456a8a55152a)) (q (ReplayFast.packedGroup 6 0x4abc9e589df1ae6279c62c895f13c2332480790510a924ebc559945109263a6464f8d9f1f7e1c0c0c8854515ea2eec1169064a01f422462493da9ee3028401588571ee23e643fd900ea5f30ae40509107a7b23fd63d4903b0eae142c9f34fbf8c66447a4c4d0e319de4eb49fd94851f7e326493c8675105e473414e8a3b15f50ae67ab80a10f520ae40338065029a513c80e8c2d07a20fec3ab828b0b3e142428589f1140626240178937129227dc4c3931b101a165c1a189e713be28249dd8c59181635cc22f8ff48573028488482b9220d44263d4806b0a0a1d5a883cf6900121d24113806b01421ea4034903b05060efc4b5944d182226244fb898307a24fb2862c86719c20c9c21d821707ee51927c9c3fb271a004c0078a029ed33d5c0508f931ed21d22844d03716ed3da67b48181290141f62829108a01f17fc2764f938e7e3d5c7c980a09f7f422c57e4f93979e1ea47b4817f03021d6466c83249ed32f3c9ec4f5781421ea4340886510a93d0e62c8eb10f2a1c0415e87de9dd31e543ea90c517f93afe141896b1822277273dc0b5148d37e60c381bc9b7b0a641894c578dc6291c37048a19142254250dc34307ba3a6a4b5c2832475211e62e8d488cfb28144254379892e317214ac7910dc626946978c8713a21bfc7ab87dc844713f428084b881430de4111874527be02845e48bdf17ca0a545de88470cfa2cc44c6896a931f47a424b8c01066126363b18633101a4c544f08cc919f216a418888408cfb2f7c5e48be527be0d7c98a81e70cf9211e0508295177a088c5ef837917922f943b193df16c6211c5988d1d13c233e4525863312d5211e0508295177a088c5ef837917922f945e993df108e2bdc2cb8b9f12d620344f08d2f03721d8c1ad89eb112a2ffc4ef8d731816279c62c8eb1152a295456a8633076649e464c8dfb0cce3eba0d7c049035d211e0508295177a0de45e48be504462f7c9ef874506ca203498a89e103ce332467c8591171a18cc8b2839718ae0c9a14ad3df101a1a8411180a117be0de45e48be50ec64f7c3a287430c0a27846978cc919f250dc68a8295166207ec4c6884715ee39ec4b5484797ca0dac0e685f5009604dc423896b8b222e32423c0ab166216a441e93b9191d0a560508be506f22f241118bdf13c234bc68a81e70e8a211c0508597173e2f941bc8bc917a6088c5ef89e11a5e34540f3944713d622544f48d2b13be35cc4f38c591d621a843b18a9514aa2b549ef874309761d141218b6310ea20bc2c88b4b171a49e464c8a1b15ee0d6c1d982950b7e16f407180df12d63a4c0f8900e92d7228c60a81c512d61e542b6912c852b1a8425d86050cb219dc14a8dbd03564fba1d9c63d076519de4518c15131e226c33b80491bf1286e1b285f500963afc32c85bf0b7a036c2458a1b02693afe2fa83650c1e484273dd1d1107a36724c6cb3114aa2b545b194bb0752292c647851d02d616944c5484786be19f66a58f8081434f7c40682230142165c8a1882b13be33044f38c5917a24d545ce87911a923da47a140a186f2512c9b3822327be20ac050880d17ba1e444f389df18b233046b98d491096165c73d843c814316449ef80a11019190611992f88143088c7bb882b17ba1e445688a510cfa0de49ef87430e8a18144f089e713be34bc6648eb118b2302ca238d4f1a92122c75f8597087a46642dd88470d420dac0e685f5009604dc09a84ed0156028406c855f0b52057ca4d805780ae26343204ebf843a122c5ee879127be165c21e85bb1d7e211e4238af49d7f17d475f48478692211a75fc35f039a012c09b84ed0196157c2be87e300d60b7c1364dd7867a0cba609c28b03c919f611193df0cfa20ac40689df1982165c9aa8ee88cfb1644111867d0cb24f7c40689df19823ba233ed36706f2512c9cb867d04464f7c7bb859f0b2e10f440689e113ce34bc6998eb118b23564a28914310ee20ac3c8904f1a9e35242ce8b6123322cbc24b821d23620d3c0ec828b03ca49d481a81e71825211e423832e8cfb19f49cb4cb582ee05e41904a2395ba20bc57a467d86f2088c9ef87450e8620344f08cc91eee19f4511920d078215f483e85051bdd288e6f7859f0b3a46c4101828b1c1a4cd4192467d8c42191479385a9241a0834a66460f8c8a15f4368443d90562e72111c22306f22f2421e873f16f2183c33e468d900a42243ad467d8b222e3423293588c1f10f4111860f0e7e2de45e9867d173e2f8c32c9106887b088c5f28f8104462c545f28cb5087a2ef42c8860f0cb20de41118bd317c62e34319880d13d2267c356868d16620d4c511468d901a27a44cf89df1ae6302c4f08cc90c320ee4301830b080619641c783d107de0d1c11492ed06661a340c39227173d10f665a822306f21d243078be30cfe1a0c438858325da0bec6eb8b15179210f42318b309baf0bec3b08bdb0f5a4e2a21ec67f0d064bb41f78bc90772427421e8dd70916279c62c8f92996b0de43a484bb04462c545f2860f17922f4c5f187d316c632d49c2899b13c2279c6978c59211e3afc5de85910cb2295456a8b8d24f218cc88286ab182a25ac2b7853f07c53afe5f1938513c22d8c5f285910cfe1a0c97687d3171a2f6c3398ebf241a3efa75fcbc91a662c545f18359152a295456a8b3126c6457c2d28ebe9f7f19cc1448393203a) (ReplayFast.packedGroup 6 0x210c5e08bcb158e2a1c5228b5b170a2e5c4068bd913c2279c4ef83431a5e31646b9927919321dcc5b8873f0af22c34310822928161c0c22f8c908ee7124c64f84651b421c0c16287a328fa1dbc92d460d8c1a1cfc25d8591101a05443b94b7581d62a72579c0110026261a537cbc117962ed45c28b71172e4db4249846520be1a8ca054a238cb2329a4d0c0a110ca05444d084bb0e7e1644406877393ce31645e08bcb158e2a1c5228b5b170a2c343a4940b06861dca4d0c0a110ca18360a88591101a2784664860d0e9346a45ec422796c22eec5ce822715e91c3664f8b648c1b52645e045798b061a04988870d0bea19248ab806702de3c1a113c1b9145506fe9b4815181421ea40a887f1037e251411345758d02191c0e586d6844f028415c88550d224694a0141bf82a21dec26087f30fe2028411381bf0d024f8a0dfc0a102a21fc41138f110f521d840df8591101a278467c88550d221a4c2cf8013012a2b343d080112636292a1bdc3f91f4a01e2113c1510fe202843d485790b2205443b081bf101a27846978227299220bca21873f2881089e11384bb0e7e0dea113c80d13c233e46648d2f288242243a493fb1082089c6248311163905462c88150844f34bc9fd86e3105e20ec66a8b1682a302843d482270e7e15d40a88867060620143fd860d13131fd434885848ff7019c83e460d8f52219c15c86811a1e216c1fa940282a302843d481510ffa15d4113873f101a277c6b9829321121fd432c860c8feb1ea442a4749999216a4a4141518aea089c39f80a1101a277c6b9908902a200ac32c868f0526183630686ed9b3e2f42306cd9f275905460df82270e7e0284432880d13c234cc6648575078e1fec00487a90c1a51242ce86ed28ca40ec0a8819927b2060c5f380ab13122e2c58e8b37280a0c52376c57515e5186e6258a228c1b1ea477f457581422514113873f037e02843d48575101a277c6b988570f520fe41fd94651cd915e634088548aeb1ea43e98865101a27842bc8fa50eb20a2401586910d26167c0098575159915e643287d307f651942ce859f13e215d698d89491342280c4fb802f126e457a113c0a10e9215d430687a910ce0ae4a32857925c6192442b83d107ea089a2bcc7a910ce0ae4a3290f50af2215c1e883f50026089a306c945014115d60df8575288620bc7338b171b0a2cca1bdd4431ed2404c4f08d331f8a510c1bd86ed27f61b7c41d882f06262c5a2bac1bf20262784699860d01421ea4884814d16ea186c348857501422dd430d859f0d261a447e287a90fea0e5c3ac828900261e8483f8a6f130d2dd6a3283fb22ed1fd6050861b0d221a4c2cf8851071a0a240098acd0f42025483f898703f236122bac57510ad186e050802b274a15d2306c0a11fea02843d48f8a844f003ca1241bf8b2202843d481bf0fe21fd4260877b0ffa20344ef8d73044e0ae41e2860d0e7e0d7c670843902ee0fd4193820310aa192432c85ff801e004c2ff460d8f520ae43068ec7042e33643af850900220fd45ba460d878a0ae442b864921220f441fa800f2865089e0508f570f5206fc3f887fd101a277c6b989e119f234bc3bc877b09821fcc3b082270e7e17ec7d8860d28823dc41cb861b0032080c25b891710ae21543498073297d186e82887fd0526215c42a90db0cb21a4c2df80db1f7e07540c1861b0ebd3efe1b28fbf02654146063859d230118363bd87f10f52215c42a86490d2618343af929d21b5403e1b281371f7f09941934fb18e7e1ea40a6944f203a30b41458e6d87f61ff442a86490cb250f400785ffa5ba5254123422781423d5c3d481bf0fe21ff440689e119f21de43bd84c10fe61d843a4822715e6006424394431ee20e5c736804d0bfe13b47cc88549cdb032c73683249ee321047b4c82f299139b666c875f0c2e2152579c59d27cd1ff6347885486f7203c4f38c5913c234bca2193ad27f63564370882f28a22a8c59b877315f5089e3bc877b09820f0480e8cd923f22bcc19241bf9eae02843d481bf10ce0ae4a3282270e7e0c0c402837b00ce4e942c2437b928a441a15cc3f70d26216a113c0a11eae06fc0048f690e92089c1e182b906f601344a2806525c61ea43ac90db1ee10dee03283610196071c86242b9837e00247b48749044e0f0c05088671eae1ea49e1806b0abe1ff42bc903b101a27a44cf82b90b3a219c95e885710aa3ec41e883f50cb24ffc007911d26361aaa15cc361088210e40d581c107ea2b34009800f26361acc88e41bf9eae02843d482b925f21d640df873f101a27ac44a837b0b2e4cd400a820328ca1a4c78f802b066a0f447368b8b16fe2d3c59b908715c539b640689e1052627ac44a89e718b23324697898901560c941cb900f0a9241442d2849326821b84a5a87032486002c83249898b5216ac2a4846526722f1a1bdc0cb1cda4cd2149d49f173906fe05087a90eb20ae497c806525c633640df8293002a0dec78f4293a55e46020dfc74909764be403280a10f521d6466c82b925c6019c7b48f570fa6032c99a94650d2606fc0a88183072e165c93f802b101e0f444ef8c0b0526510c7df9443101e278467c949f13d622544f4899f13be35cc4f38c59120a332469786ed27f6210436f876f13114cd6032939f05190a4e5c18b4f05262cda957c0c728b9419640689e91a56))) (q (q (ReplayFast.packedGroup 6 0x2840ee824b07220af439c8f270b3a00ac2c881e90b3e09e43e0940300ee081437b8fb90e9e0f9e0a4861e84f3167c05081dd04960e4415e87391e4e1674015859103d23d5c42e83d10ee61bac40689df181609e49c380770ea6079410e825b25422f9c196427980e60ff4169940e83d316741c8807f010214e43df85090af2167c2cb88550ebe187c6f4885d0ec21bac25b886904f204e40af83d11b5615742af81e9169220345978b6113c20e64a2f41e9901a27844f389df13d633247588d73112a20bc5108a6916822d145518b35166e2ce4a2a8b1716661f9474c88b903220d3c7eb82e5182d07769b4824b03d21ce40ee878f07ce1bb248bd1d916251bb658991d917a10f9e12581dd03d21ce43c794d48703463457d41e9849600ac2c881dd0b2e1bb41c880a10f7e1f04015874b0f1e20bc0f4818522410af6107902a83d320bc88f8a2114d22d045a28aa3166a20342b589e71d6231643f187dd0dfe1c0415e92b91c6d07762c8891718d62c4c1a38bd104522d245dd8ad1152229445c5880d0b2e510c84589e113ce277c4f489eb173a100c1f383e5199231646058d73133e0cc40748c990e064c6454e83811c8a07740f4901e9c8b08a41a38c0b066203a46b983e507ce37341c08a9d0b7622dc9134c6b922e00ac12587390b2e1644376cb7717a22e742498bbb15a229445c5880d23ae279c4ef80eb01d2257c62c8d7329ae1bb422b86631c89245e125802b0b22245c39c8597101a27a44cf8fb11ed2100ca6a882f223e31ac5348b41168a2a8c59c90751eb93ec6015891704961ce4050887b10b60f44635c82f16822bec635908a922f4da4050824b072200ac3a589170b3a4e4c7abc85510ba0fdc1fa842508421dcc0398011001e1bac9eb49178102142456b875f0eae0a343be80190b1a245c2cb84b69dff082c03b4e679546478a56bc50914c10f2e7dc87728497028442186050796399c350824b14a22a445688bd110aa1e3c2cb880d173a279c4ef8c591ae6326438086ff15ae125c1178c5d26d216fc3e08acd030a498a733c3cb005602841258bdd14a22a445688bd1178e2d245dd8591171620344f389df13d63ac462c8d7310aa1e3c81287010dfe387c1178597173a126424b8c5d0b7e199c7338bfc94df1424541424b8796028442c885507a21e3c16d8597101a4da43df824b0a630fdc9f0424b93ce29bc62c824b275a1c0441786ff15462ce424c8378879720341e58bd1178e0284298886916c216445c58b4915a22a44528802b17ba1a843a282430c0a27844f389df13d634bc6648d3318b2302c6b988950b2e2e748cc8c9906860f4c88691cd000a117c755947f24ea015a1e5d3ad014214c4434859100561d0c1e5880c9cdb2fbc04a43cb8d4212ec2cb8e6c855330a415483ca9cdb277c6b98c0b13ce316475889e119f234bc4179451167e28845a28aa3166e2ccc7148b391e8649e43708c990686117c88583dd111625b42b687e505d610147d7863d28cd30fe0cc81a3026929be4ef8c0b105e3bf45994531a6d200ac2c88531014229bc3c787c1101a279c4f58eb118b230fc5ee8a5115222b445e88bc716922e2c5dd8acd0e0240940c286ff1c3e08bc2cb8b9d0932125c5fe8c5d1ccf04ec3b38de11a1f0a643ef4ce1801e00448b38986997b0a7c8f14a6f805621ec29880a114de30fe015887b0b2220344f084031a5e332467c882f167e28845a28aa3167a2cdca649315131a49e42d4946717d30a7c0b491e29557141461f4a6f90ba26ae1fa83f71599268617e843689b315dc03f855d26ca37a426c816f0da514c69b4807f005602843df85090a621ccc54149898f7e1fb603f93bd10b91cce03385351bd114c628480a10f7e1d5a0a8cb8b1b462cba015c0a10056268453780a102a2268401587330fda262429887a90eee2aaa4c4c151005602844d086490fdb02843f887ed13562624555d1f10b3a1d649e8828b27c926ae3f88e5d1311268601594288fcf1edc1fa885a8bff124c13ec5b518b63732015c1510e620284015827d0cb21a44349868f101a277c6b9936d0e621ddc4d090150bfd09f60a8802b01421cc4399827d13562624298c5310fce167c65e885a935702840a887330e6200ac13e864913131fc4298427d8f521ddc8f8859d0eb23974145859727ca4b7400789ab048d00ae050802b0d020544398868f0d261a4432c827d101a277c6b9936d0ff71ea43bb87fb13121d64a2b94c521ea2fa4146427d814200ac3f887ed26d21a4c34887590eae515c2859181001e09f499a93d880570284555802a99b306449314aab81422aac0a84ca7a76e0cb2555c39115564da2561c7a107464482555c7a90eee1dce9c885798eb216bc37b41518af20544050877314df3c2c5eb89a1a6261fc47884773814200ac0a880a10af20fe41fd93d10c9202840a8857907f20fec9e887f11cba2f5a2bcc151285106fe3338c0082a305445e080a10af2165c0a889a10d0206fc1f9886710b61e3c5e58b97101a279c62c8773193e528458649a18af202840df83f30b22165c0a8880d13d2267c4ef8d7313ce31644af89e1199234bc43387d317962b1c5228b85172e2f645da8749291e29bc93c85a908ca1cfc64c8b0d211e1dcc32c86ad24621aaa3b9cf4d10b518365618ab3155515e6050860d134216442cb81510fa6) (ReplayFast.packedGroup 6 0x35289aca9d0b7941964178b2ea07745ec57a5015a02a2f427d8d11f17753bce9aa94529de3124c2b58ef09ccb2c745928d95163537a62d480bb15dd360e60389cf0fc532265988b7922f22c52560d2ab1dc515d61768d38804f009c0a4d3ad17a1009e2c8814915821cd49c185970e6e009c644864b10c20f4442a878f0aea2ddc5898b9d165e124c77945759f62052456087352706165c01387371912192c430885505b61e3c73287730f960af458691ef0aaa153c2ba8de90c422ca45cb8d8307463af675e8b349b070ce45c289771b062b82732c1490e6a165c325886110aa0b6c3c787370f7e20bc59a91211d7a06642fb923c9b07360c5774c89804e3ec40a48ac127061cdc8328fb102922b0439a93830b2e009c39b9369276a399481d882f205628845518b3914d22bec59a8b3d283a53245999347067208a4230845705da0ea482980b5017a28dc1e883db21062174440924b0f1e322470f4a37946e4512732c14920763992897cbdd05da2eec57a92fb2342297288ec97715dd442643785f7039a0dbc91e807f24394316a6584caa0cb2cbc6758e61a0ea2f6262dcc5b12292f0e7308c9e958316442cb8ac08af315e45e14ceba73a2d22560c02727063ec40a48ac10e8241945a48bc716262cbc19c822917b241d45b08ceb232d41960a487411cd52b069c181491f6218145608a5115a22f745e38b8b16ee2e744ad86a110c237947ab4ac19f62009c9c1814915822e0459f8b6d164a2e4c1d18bc120ca2d5c19b90c50c96218412588550f820ff40cc923d0bee2bac6a3c0e51b892b069c181491f624ed43b1882f16722cdc59a8465283a351c3c78ac0a20f003c4c350f593f2292a862d3fb29064ed43b1882f167a48a459a50b9970e2f0c6ca8b72a0ff29445688bdd178e2ddc5ce8f5720fb2f743c88be482a3054457a4eff8a6a1e3269acb8d12ee2bda65cc82f16950a565e38be517720a52013c591004d1dce42c8855049630ea2bccd35167d009e0a48fb1197215e40138b4917ba2f6439b8b130e6a2ddc1c8907516c20bb411485b5067e24947588905049a09440f380430dee2bd43b08fb91bb241f2013d3690af2052465c87370e6a0e4401385970c96218442a87c10f7e16743b983fd03ba1bdc2cf8efe8ee7192c1e891ef03d2004400792dd20fe452c4df86bf892608a435f40278b2e15e47d88cb90ee61e3c0a48737276a1cd481d882f16722cf457d8b351666124c114856b05da009c38247738292215440c8772a11f2c1c8978b548ee70e4442e92a10ee540ae8158b36a07720bc81d508b80224eaa2bcd369029232e439b873507223ec42cb8f810af22f745ce8b7716262f947dc8791092608a41f487050d7e42cc57a907da0fa2eea75ecb3915f62b7424982291b7e3af4382507d86d217dc06581c9263915e637b8213041644e4284939f0f9e15e265cc597197138f62328b7899733ec40a4860519721a8483e8b4914a22b445ee8bc717162e7471e886110aa1e3c7ab8b770e8217cc58991a316c242269ba8e309c7b2f1c7d88bdd15a2294435081490c0a2f943c88f5716ee1d0471e4f5788ca327c6a389b30ece1d947ab4e3d9f622f940a487471c7a386a83ed3fb197205247d8907d0e823e0443088550f1e4ed43b19483105e2ce47398b34a0fb32e47d881490e8e17cc7c08861234621543c7882f168a38a457d8b331f5b37cc4d88e309c7b17cc8d14cb99f62052465c8bc71716256c3a08fad17b1256e5dd8b9d17ba2b445488a5116ee1194249856b18be535c77886630cce256c4ac8d2f190e32143708c9f054238f27d6ccb917763ec45ee8b4902922c4c9bd8fad20eb218c42c88550f7e26aa65cd3691f62052465c8741105e2cdc59a8b3f08ca5072832c86310b221541fa83f70f7e2bce0078af2a0bf2e645c88b6716f61d8c9144cb990563ec40a4882f14422d1457d8b4b14d22cfc7148b3d299208a481d8b33067e414449189b5197238c2828c33f05da24f44e989f91b6e37cc771916522aa1e541d68fb6a077218c42c885507ea0fdc3df9120a0572e1c580912f169d40564158bd29f6305249b48d771f624efa6f6cd270b69360e6c190b88d7f36fc07283450d7e2612496cb01276e2c746f6892d15c5404e435873b0e7a01441b781cd0bee04d436c921d0346534a7fac64701b13f160e685f7026a48740d1843a9abb1194190831f0156079c6ae4fbf83be00f27d8c14926d235dc9cb4f579992169c7ab85aa8bff2d245bb8b130bfe2d827abc16b00ad39ee15e82b89c8b0f4c82b4e378b5236ae05e8e7a98d703a405a913482930524a144aab8c222aac54143cb87962ca24f1cbb503722bba3a5c34316b51bb62d48b3687032d045a28afb16660bb41c04541892e326462e44d98aca150435543e78a3a51821e5cdad16b50af603f807d0f9505260a49368849701fc9de41e990d246aa0a4c14903d2092c3c786ec849705243c781e929a907767dc874f0c8e0f9a0a4c0a103ba092c0f48149057a2154434944282930e4403e85790dd63ee432381490b3a187c2cf8753269601da15ec0a103ba092c01581e90e960af41c8885510ba21a41e88773079601cc37586470b3a13642cf8dab0c3e1d4c0f2933289b3404c4f58895105e2d1457d8b1716660ea480042bd8f7e142456b8f2709b109e63df89e283d3)) (q (ReplayFast.packedGroup 6 0x1dce4b383d712c6099c3b9937a9aa734e45ec496387ae259c133802712c62f646a98d38a34317dc8c0496784ce0f5c4b38f7d1f0146665ac8b5115be2d3435f8afca31b08441b39204a14f17dc1b488289efb192c430885505b61dcc7be83fc92cf3e044b383d70ee6099a7a6c6d7281a187a3b9c02710c2207c2f9864b10aa0b6c3b983fd03ba1bc437993cd1e99259e1eb896704cd34e63bb86f10de64f348534967804e259c4b18d3910562e7a8c0c3711051459e735834115b534e64358821103e0cd42fb83731aa634e45998b4f15be2d3458c94051a8d34e669c8b3716962c5c9278adc9a7350147b58aef19ee24846998d971651258e435896292cf21ac013864b18e23b9441087b70be617dc1fe83730b3e1674984807687af259c9bd802704ce259c1eb8d3922ce2f745b08bd1169246041b4859d248e31f458981e7067e0bb42da8229124a4626482824ca2cf2f745dd8b9d16c22d248b38db587a606e4072834119ee249c4918d2b127a042c952841100822c4c16f8db4a3032ddc5ce8af50bfa2a846638b12a2cf338c57a4d3998e21edc3da8f7d15990f5e4b38d3926f50f561cc81b901760d3482b8d9720a60f5c1ea8913123634cc6b9899f12763c942098bfd05d6407a69cc267004e259c5c58b2f17a22eec5b091671c8a20945ee8b49173a2b445488a5107a6309c57a85f916ee3a6c5ce8b8b16922cbc2ce83d3066e0e645688a9114a231f40f389571a72246448982eb05ca31646058d73203e32649078bfc9d370f4c19b839920a6387405e86630cce3a6c49e840b05d60b945fe8c1508c2501c2d34e9b92e6248c2d384571d35459e6bb8bd892cf05244b38f809aa71ddc37886f3279a083c102913892cf259c13380271aa620bc59e8b33166a03745a2856b283a115437a86f103ce08443b08afb067e3b8c1c091579212276a06ecee510be03726a9c96704ce009c4178b33162e0ea45a18d77283a115437a86f103ce1d844ab8d531ee1451e3ca8a0ea277082c63e5087a8de3d362d7875c92cf3e041339157105e3d344b38ce386d2298a4b3c02704ce44ec59c8b371666532456e834101ca167c2ce89670416397c37a836723da115457d90870b4e08a440d896f10b2302c6714f4d905e2ccc58b83a9167a2cdc8ab8b4504ce009c89d833724162b7453185f906e2421c57d804105da08a41288a3711fe0f446438f4d10b944ee6c785890a9e1fb2843c4f309ea44ec2ac87eca0eb06640ea4feb86e2298a6e8d471169e2b8c1a08dd09efb217c0138c710f6e35dc78b823f0b3e167403b820b18fe4df40f24dd196fe2dec5a78ae3210e37166938cf684cf165c1334579a0ea4dea133c267173a4dec1338bd1178e2e2c5688a510af21a84013860510c221543c7881f0be62ddc7ab915717b9099e2cb82669af321bc2fb8fea84cf4feca4182670af2009c4178b411c523df459c886110aa1e3c7398b350be632147be4cf786823742642c861103d099e2bc802710d6321419a948304ce39d41b1836d06de33dc6bc8b3f17262c945758b6d01ca0e8c6e24d79905e2c5c57d8add14162cd2133c57910d6009c13385dd103d099e2bc8c8529060cd4013882f167e2ccc13385f706d20dc46bc8b1715f6462459a426796662ce45a0886b004e2b748a38b350be6160c13386d90c9631c432481990f6e44828a3c46509262a846df8afb12fa0d9c6648db3162d35e643585831af21b44094914709e61124a22426790d6160c36c86d102f63c9c0e7807f00fa099c40488070ef61f42642c57910d6009c41485f30bba17dc027882f16822cdc59f8add16722cd42498c8516662d048478afb1e5b03941148890990b21ac41485f3166a177459c85f715ba013c24980e51b7e2a84448897d15f608746978c8504e50866181827504ee077c926821908820ad4796508f860609d413b81df04820b6416b88070d9610fa735c33706762b7a2bcd3830af239ac83ad07526d139ae2bc9167211e0d8c1b68e6aa11f4e0c2bc8863004e20822bcd1670af22d245e88b8b17762d845ee908f1c8a2cbc1b3836916262bd41e98ded254939165b08bbb16920e647228af506e24fd2847c57916c22f1c5c58b4922ce009c4128f8f15ea3a442cb902a990b079c642502b86820f4c5e88bbb03722f745688a51173a256c62580e5097624844938923199234ac49e8fcd021634b420691cd00920e6c8644f8f97a217942fc895a9d232d245978bbb1c8a2e2a2bcd1671d223e3c1b393ad0af23a447c7836722ce40ac59e908f176d40ae8b38e911f1e0d9c1b48597205620bc703ce0715b940ae8158b829f1f4fec88f8027104a459c7c785e50bf2520c9d6863320be4ed477890369f1f4eb4a41802722ce20bc7148add24522cd471c8e0796722ccc0dc8b451c5229a45518a210c6603941a08f8f28ce45541d68e0713361acc35685650ad2199c4518fb722463d0c4924e07967203945518a21135225cc4918d750dc21bb4198832f1c0228fc7034f8f967203945518a2113f227f44d48973124635d44cf86e10dda0cc41978f251c02381e22f80af1c0d3a467c794831d2252127c7d16723023e3a748ce91105e2ccc9058adca3030dc47355179905e2b727c7d11f22ce009c4178b37167e38a45998b172452482c59a8f8f15b9459e9c191579aee4da20b8c0a302e2) (ReplayFast.packedGroup 6 0x1964348869310be448434687b7059a1fec93a8b35186e2cfa6dac267296e36d48384f379c02386467b4db583d21a4c34892af0cb220bc5ce8bbb15a22a445b08b2f159a2f7415d902b162636d4a298b77130226146ba84930ad6257c494899b1d1a132c3588cf70f2601140d88f36a0570bb42da833f124a249c491890518b222f449e8c99142636dc79b4db597762e745ee87411a3617e457a8db520562f1a957d07110be07a432c90651e2e4aba95cc76110014abe957882f0bff17fc5ce52af90be1fec39d8821066a20bc5ce8b1315ea08a4955c0e51ef5099e1339428a53f302c6b9920f228a16f4944c22d15393d461b68f50a44f07342fb921ca3031cf48c04267a44e099c340928928114a6e22b8446a5231d0440f5289a44e099c93fc68120e1160e2f98583143e013490d421986da086450f524d85f2493293dc5af0eb149d639790551e3b201c78e8800a4b70254a54914b24162b32133c149244e099c567940920e22b3e3498691159e448443183f510ae1f045a1503da5ba0fd481e51fda95242961fa88570f822ed284ac3f519512b3e349869110c620bc56689ab159e215a74dc36f0bf247f2721c3f50d1920de00780131c851a3642f83d58f6e215a133d22707aa099a1f4c83717f9099e1338b4887ab489c346909504ce19641ea8b9d16c242941cc830b177629445688bdd07d22a44531833716ee514c74d897d130234cc4af83150b4a535a927c00f002600444df50a587320c2c5dd8bdd07d22f1c9fa8c5f1f1e3d3c5bb43d5a44e099c34683d5212940f694f885687ab2eec5b08a5115a22e745ee8a9107aa2bd27aac3711ea9390e0088a028d1b489c1338b4920e2489c84a82670d221a4c42f868d0e5e3b944108b9d207a17e41b885fe8d1b489c133885f0d261a4484a8659214a1fec5ce8acd178e2ddc3db84651b3e215c4be82cd05a64da46978e430d19429642f86930d2240f65dd8b6115ea2b341cc903d0f6e394a84ac26717151fee39d85f91dc9099e3fd882f16722d0c7c08b3729922cf432c8b3322a20ea49278b45268e45ec56e87350bf20c2c348869322420aec82a8a63109a0cd41b88afb10920bb41148589146e0f741338f710ec24292133cb4515f62ccc1d49053016a2a8c5108a6913f2099c4b98903115e1e4c1c089f52129493e5518a691c522cfca3389f9135225cc61c8c569e0b14bc2c447fb905e2ce459b8b3329923e0459e865922f62b741d486910d26217c89087b710ae0b345a183371e0a1fec59f4f05986e2cd439d882710022bec3b08f04a49b1cf440047fba0aa1fea48fc5f50b06247a921c87d11be252c0dd85170ad611aa91cc76703f61b8a918c7952921489e0f48b47105e07a45f04bff80422ffa696c33f1a5941463b19050a37b012c8de520586fa49ea8f7c7772989477e1ac91de893f022424f47fd8f721ff48b98d4510aa1a5c8f751f18f72218442a86810d12215c0d391ef80e61c6403a82d30ebe4e44294909a9f5f0cbc07580e9266100960128faea1bf0cec95f4bff9fa2437a509cd9f14251dbe3b78bfe9cff176c91c487186c639fa10cc87104311fee69a87faa37b17bca34503d869a40f251bc337146d46ae03293e29ccf28847335013a02635e284ec3ef2139127e00f849ea3530a2c94451a582fe4b4a8b3ca63263930ae3a98c2a9ceb21b473a51518c6a4542670c01319c1077634181dca2270fbc8895091a1223f027c6c0691f19447600c930a9ce3188c738437b8f820dea136c2fd04d941a6434929a8a6b14d43c450618806459a3f3c8670fcd415e18593a68b93155c2e445078102141a7f4c1952379393e2258e4e80b30adc02c4f7d982a228c5fe822b10f93af633391ea956b0dac55a41bb9b461aac359866703753986861846a9cbb1594355408b8112022c2094e45817a18d48294df18cce22ee0d886ac84571e54115870080171e5400587008f3b1e4c5fe44fb917a22ec2de866309f50f861f0879d109537463e48d849a8f20bc5b04d358eee3972561cdd117150f661ec8b6b169a2c6c82b8ae093e7167463e42c389160b0a1bcc3790e0115e65c6857917bd1dce69a8b308af32f245cf8bd3177a3bc45bc41e98b2e07a21f4cb8b1c8a2cba1ebc3a1042209dc13982f704810bce29486f083d3009c0f483d706c6018c179937a8743082c902439f9c622c02179c02707ae07a41b180631f01099e4fc89f312e6301c029848b05e507a61eb8267004e18142bc86a11af207a45a48a5115a22e2c5ce8b2f15ea0cec0728e6117ca0fa47f48ad312420e7c1d08cc91b46015ea36851d00ad07a60138d7903d22dec59c8b1f15ca0e8c05d833b062a244c605929110de192c7ad83d120d107a67c08773004e35e4437864b03d2215440f88211eb60f441fa841f0be60cd46a387bf1df200440078ac30026452c5698a029a8f1e3c75e8c3b1652153c6f88d469d7b3af45a04d47874644745c24773804e1dcc7c04ad381760cec56947739af221bc32581e91dca1f9c41086490022003c56180130be60cd477c92dd2296280c6a389be8af30f5c2bc87731f013bbe2fc8eee8ee70f5c013886310b2215441083f507ee0cd41b793690f7e1dca4b3c86d143e0c0c26e88088ee72b0c0098ef90022003c8a5931b12ee280a1ebc26707ae259c5a487731efa41824b1caa11625)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42ac57740e38006202c1338b83169e2c747b580e3127a266c4e989f9140a0e7c3c98791171a4c2c5c58a4b16fe18dc31c83a9187a1c34580834b05da48fc771470d9fd61c3261ecb7f14ea2abc5168b650cae376481681b113b7199c358470d94ea2abc5168ae3069a06e4689841307ba40b21cfcb4f16fe3dac1cf8b011be64c2c7758b8c873f2dfc7758b8d26162dfc1cf8ae30fba3fac32b439f83722c741a68a75145a2e2c9858a4b1d264bd43ef87dd0c722e141e882e51f6e441c0168185106d038e405826700063dac58e8903115e248c4ae8d75073e202c1338b830f222e349858b8b0f261e543868b4f16020bb41a583a916fe2e0c0718c3d16ca37644e889db291a33e444a8a4b0d4a104a61ec0ff16020d2c53a8aaf09764edc90790e104a1038e5a78b0105da0d2c1d48a75145a2b8c94b893b127e33e47588a4b187a1f9435185bf13ea038c7db470d9016099c39b8b830f222e345c291070fa62d3c38683711fd62d9432b849309961314020845525ae1bd46ddc1df04811c363c78ae3069a1c348e98c4a8e1b2b8c7d986fd1b750e7e001880b04ce2e0c7bc8b4f1ed62c745c5930b0e1a0e7a72cc6390c6e40b2386cb7f0cce198c1d489b5115e29d45578a2d1cb22b8c3868b0106960bb46f988f113a21a9475dccf914951c367f5870c9cb34be41d4834d037223c461e902c91e31f7c75d84128a8315a431b86ab1cb2292a1cfcb4f136a0e7c5bf8b8b0a8223c40db86390d5a266467c8a4b26171d845c2910704f2295c82f88368a8326d46ba8aaf145a3a4c4e78c070e0215042df48f1875223c497dc76925f315a431b87dd25c73d0452548f184862abc51686dd115623c44da88af12ae387c0ff4f6b970e2e2c7b592d39996217c3248a5723ca20da95fc1b50d5945466778cd31ab127064e08c14a057092487685be98af16f424c849707be0cdc7d74093837237c47db80b9012616a20dfc0e51352234c6ba89b50dc228ac7008a3f0e02117c05781be91230b943ef4847806e00cc01a88908007202c1338003165e20ac5988b29220e496c1f0d29f0f41000e0018c57184a40ac5ce8bd117162d845288a9115a241f45e38bdd17ca4d548a88e8d07c2126424b8d75136a211c02d4c579016099c62b8bd9255f496c8838acd253f0fec82f4c579016099c62b8bc12513496c93ace0720be2bcc883d27502aa30b282fc1531f2745dc9e94e0787f24e341fd8013220d315e0018f931016099c703876318ae27e488f86331082292c1cb8b5b24b638dc7c193d3012a0a2491d92749c6f0fe41fd809498af1d8c4d489731a2a1b8462b8b5514da2a9c3198e3698af306c3b189a91c96482c62b905f16062b9493fc5f91b231d046c84c578c6635d44b989a90b52428c61c90e318ad381e5db8b5d21960ea470389f910822f543b0925b24fe4a2467087c123714a260a9859f22ee167400d527f87f20fec6704e0787522a2c4b988af00a6381c2d44f939016099c5c2925b14ae167c7c992758f820a241bd850b0ebd496e28487bf21a731e49d24f93906e054c2ce91771405295e1fc8f9287c33a3424c899b13a6281489883e114ae071486988a2a05720ac6128b8d152a2b545b18bc917be18cc1d48763108227e44d48973286e38dc68a4c5787521d8c8b28d1518ae27fc18788950115381e5658dab12ad31ae5e78efe8007381c41f80031c0e202c133902b17ca21dc28487ab18f248623b6c5090f56167463c807a8007381c41f880b04ce381c001869f0342069c3b68be510ee45dc90c40039c0e000c41fcb2f0f3720ac59840039c0e202c133902b173a2f945dd8bd117162d845e3935510ee45445688a9114a21f4c1ef833700061884318859f0b3a27c40ec828b24b624f450283e110961e3c3cd8fa70eb205346a6839718d6103494f81b1122620fa92dc337124635d49079145065e51e42de4003866e0f7c61b925b133628143558df107c2212c3cd81c512d215bc8e7896f18164a7c0018faea4b725cc4918d751872483c8a285bd045e4a22815ce070edb20ac3e98bd316c62f245c68bbd075218cc56a8a9514aa2e7c19b90531c8a3d1c4cd89f91be221048aa902b0eda228c33181c5045e0f6c8a289211a661f24189502b986e1aac28d8bff0a7e14ec7464f47971a2ef4319905315aa2a544b988af268a36ac1894e079016099c665885f0c92381c32c86931e8e1e84566800f048e20dc00892dd130e4c6c61b925b0ff6493a77cc50b051601da703c85f199621646bb938d07f64e8a6dac5f30e6a20a2654cca903d21a04a044ca9a4fe07a2376c211074209ca133c2670dda2f82139c27704e60b2c12046eda7fa099e376826696eb2c5457b947704520d140728f74959f1a4434988631df232a43d046ed8dda5024376882f26f51bb656781e886f314ec5ff42678292099c6da8b1716722cf45998aa3144207a432c902b168a1bb45a5879107be212c5028d75136a3d142de849906f11bb68158b4516662ce40f486590d221a4c89082bb1c0e2bec3768b3f299249d459e46ed96722cf45518a2114d22d24a649051135225cc6ba8d150dda16fc2de81ed01322dd2703cb33167a2d1459c8e07299249d69a38e0f19c62b72703cb4516722cdc59f8c5f166a346c2fc8e07169140ae59c8b37167a2ccc0f48659169253247078add1f02) (q (ReplayFast.packedGroup 6 0x21e0438a72823b44cc14740879016099c0ab80870376274c08e8af921c237cc5948761220e09e41f0411d9016099c0018157010e06ec4e9899b127a038c10f8337023a0ea4319808b1c8a37c48298021108e3a3c64f86631366332469988b912ae1c1c3e4411d89262c4c55082290bb22bd43828bdd137226ec3978ee51996217c45e89290c9220846cf832d159a0474095865907a23d7a10fc00302ae021c0dd80e3066e27e44e9899b127a089c1d486331496022c8298df10ec2211c353821f1c6226cc69988f28d4f28e457f42278dba29445898ad115222ddc39a822717ba217c3fd839f86e62082113c33713a624f46f982ed1b6e1f8c11386a712ee0e7a353c569074a0e9c3ba439f8aca15a419b82ed1b6e391420583db038a25847db42278c6a1aa49378a151f6d087e905863307524bec749904f108e0d2c1768e4520a61f8c2098021016a1a9c7db8c1511463a34005889b092e26ec023887d1212087a0abc1bb140a089c001808701c606ec4fc89d313360e7c25d849319ca2f9458a83a90c66292c1a582291be21d843828e4513663a3c66480850cc622e43978156873f038c0dd8a0513f2000c1cf8eeb0c66292c5bc876114731cd40424a2587523ffa4b0c9f51abe2282043c0e30376274c4cd880b04ce021c54f8a65143a258458d8a2521c22cbc2b586330fba1acc6f88e2f0ed206dc3318706944b2c6c6728b3092c3021c50e8a6501c606ec4fc899b127a000c405826712c243847f58b2f15b618cc0dc86b320c22854049876b22a528561ed82e50821258604381bb140a089e7758b30810b0ea437980850de1021e00180e3037628144e9880b04ce021c50a8a39144a124c67790a3193e26e46958961117a089c55990e521c6367c90586630cce1c1c41f4a3999ca48fc5f24a15892628547aa885f1c82124c67790a3193e26cc4dc89bb1a66258445e8929156643948718d9f241e198c38390cb17ba16a41d488f28e0f15ac3834a15942a2896a59896e942b428c6728ad5152a124c25d8337193e26cc4dc89bb1a66258445e892921ca367c907866302ae1f4c1cf83a90c66414c479c7c912ad055e56a8a9514aa2f7c8168156810f202c133800301c606ec4cd89d313f2281404380df1dd63fac5bc4707a05a1f8a1cfcbe526aa391a06fc7371fd62ddc2a48a4b0ec22dc488382790de6493c10293d2810f090c1cf8a1501760d340dc808712de25e46438d73117e247458790e3193a092408680df0092226443e870103b638d2043ca1503720d3405d82430dba021c4c0898518b222fc5878f94810f48fc67782430dba285405d834d0372368c6d9863108aa28e447989b91a56043404380490e0e226c80b901f0d46526c9a848f383720d3405d82430dba2c3c383846b021a254446888f31a66289251cc70d17b128961a68e1f1b2e38d41d281fe942b3bac57b439f8dba0e7c4be8981130a332462c88bf044e482c52f8a24873f0e7c4b78979190e22fc48e8b0f044e0ea43198df10e0232646cb8a151532300419b91ba873f1cdc1cf89b91a56089c31980531472292a1cfc39f21c61b745878a25069a482c0dc8db317ba089c5688f251cc2233c072894b1816448a512cb0f19de20fc57a92fb0c66014c70f8c39000d0e7e3e98ccb10be20fc324920b1ed62b320ddc0e30006202c1338973124635d44da839f16aa2a9c5128b1903762d8c3328f451b3e16f42458a6d15fa434419c80eb045203a419683eb153929b65a680e515be17e487e8455296906ee5878b5516322a9c5368a2516c252d431984551b4630e456f924515fa4c448688b5d10fa237c4a581bb0926367c3828663153506ee61c8b0f21461b7462b8e610ad227644cf81baa48b3fac64f8b4c9f2b368c6d9810d0c621c1a539c80b1836099a450c8991146011c0fa82528e0f0124450846a873f038c001839f0e0e26d45394d5389263e52383c9b512e62cbc5918b0f0c6616a43838feb193e2c6a383c243143a29944da8adb037202bc64f89b511a6418470f80e510fa4b6c085439f8006038c1cf8ad114a2248c3838b1306964c7411480e906611c1e4da88d3044e3faca53439f873e202c133800301c6306c4b98633187235d487180531a0a26d44ae92fb161e315c2498ab30e0d315e36e8e1f000d2c3e24b86fe907f2bc4665885f0c923dac8a547079aea16f433185c1032225cc61c8cef136a3004383439f873e20fc1cf8c2501c60e7c4b9800319de2c3c6ba892318ad2c3e4b9805308aa34848a1870d8e5e42aa1cfc80b04ce4384405826700061c344da80e3073e354c5878bb70e5e1fec69c9245269d2c3e4b98d05161d354e5ee872f0ff6354a587c9730c66014c61c845526222b2c587931d936a43444918229241e1c148a283db15394c46397885f0c921bd4378900714b61e1c9c6930b829a0e521cfc003115e038c1cf8ae917764be61d48d96873f234c11389732416014c57884550e5e0e7a386c70d107e1c3400180e3184a25cc6778d7512464be462bcad117ca4d5462b52f98e6e25cc02984551bde42ac8a1523fa41620ac57b470d81c6000c40582670e1a43865958ccb10be19243d08f6b8d2630f61fd88588e1b26d43868feb1eaa217c9a686fe8e1b22bc469822707521c346cb8ae8844f2bd405d834d044d1c3639b89732416014c5788455073f) (ReplayFast.packedGroup 6 0xda4335850e837f2f043a48bd9037e0e5c18f832103ce02ac68a8cd30b5106fe5e08bd9037e210405589f9064626a473e466b97b245443a4884716b62bbc5638b0d07560eb47078fad20a2198c3338795135219ac5fe450f9ec606fc9e285a517b221044ff889516b6278c8e141bf8e9216a44b989f910822f62049c0030a1e06fc049935c8a1f038c5c241bf80060d9c07180211016099c7b1809326b60c840f3820d0e0e2c440338153264605c40e98f4b178206fc8fa90b8837f0c8405581bf0b5225d46268d1517b106fe6ae85488127038c5da800301c600840dd8f63072e2f043a48bd517960d9c6c987411a3617e4049878f16b62f6457789e310820d0470789ff0cb222544a3885c8127024c42089f913f626a44da8eb11a2a1c046d787de8127211c8a88b6115a22bd41a081b911e206fc17282eb1336024c35941bb9bde038e010880b04ce000c07187d31306143c88392d310be06ec6bb87a90b3a192442b86590d26381c0078acd2952091c98d8c371c1e26fc3fd883e93070a2c3b693290f5600440a9839329824832287c59f1016099c28780e28edb1eb414493288a1f16743b689dd00f201dc99540e39016099c071925b0a1e15068838011271a417a287c0e30006202c133859f0042496c94492af0b3a441c9e992b3003600e401e8a0313ee27bc49b802f2636338477889bf0a1e260c828833f045226a44b98923136a1c0c37185a903ce02ac1918369066216ec2a0450f86ce1d0496b40e38042202c1338003242a0054145887901c60794287823f05ae0b6479e450f9ef20d9c78f8827149230940958633105615e2095cf8f178d038e40582670006008490a8c250516079c10182070d7a40743b08eff0a5231e47c8861f02a6476c7c1839701ba038c41588410c662e32071c9f9135220ac3718bc881bb386c5f240219016099c00180e300421cbc665885f01ba192409587750b3a2584383806b0a1e082c008941b029a1a4c30f49618f023cfa095c85f0e5e3b942ce870d0f524cdc8f740219016099c00180e30256167c9e4820b13461cd41c886f70ec22e1452f833506d2183478d8bb500422f62306c06712c100863198397241a28e44208513004227e44fe89ff12ba35d44cf88950c1a438c5ad8aef1be206e407280b91e4a104c2e0902d2699297e10592cb063e02ac1cb8a39976a2f643198d9b1081268e37986f50a664f1c4b0c0650f1104ae883812b011a1674162859f047e281400d93a513de01dc4c189a305da0cfc1148735072226fc550914b06d20fa495085050dee25843ab4a058416304a4d1c59f058a167400d89ef13060bb419f82291346264c2a080e50cb2281412681e70de635847dc920d283605346a64a05a3ce23fa4d1c2c513060bb41f48ce3109235844df89618f1e079c2ec9157049923ce3198e0e8eeb01941098c7e8e0f4834035814d162115062ce859f132627c44fb931b1c1d038e0718dee887b41bc41040e39016099c00180e30e5e1c343bb93130de6082c21e944f0b3a318221ec4752781038e001880b04ce038c90c43e986d2089a162c7372319089e90692110642084c065806a81c7082c145941f0efe1df480e40039016099c00180e3043f2e5c883815782ae0fec92d92dc82af441c016905f25b9038e00180df887a2e7a001c80b04ce000c80a8bcb011b441c04383fb048e1efc2848c792565021e883802d20be091a001c80b04ce306c40582670006087a00ec82b16c5000e40582670006021c3c780e3044e210c06f801d21c20ea40ab808d0cb2198c3338c7115962a2c044415785820b1c1628a36811b0ea4319833720a6210c3c7808d115e248c6ba8957241e438c2de86fd065a0f4442b808b10be266456587c8811b210c3c7899b1be21aac2af808b150e2a2c42f91ee81173f44355853f011347dc3d1401d9016099c3c786dd003a2ca488380890d223b5a044d10710ba0fec0ab87a0803b1e4c3ca86330f1e0ea419b8e4520a600841f08973124635d400e808d0112022c4d186b2803b438c9078053075218cc19b9053016a008472288b3129e0fa432c885d07a2451411690630ed63f5c00e8a4a87d318cc70e901708d6147c2a043e187521e5449e899b13f2022c52587d70faa1dac3b4840b0d563054423908281bf1e3c06f8bdd1996217c63886490d262b3206fca9115a22cbc421878f06fa18143ca879301be248c90783e881bf2a44568884306fa18144cd80df1be20fa213cc3a51f6d037e49e8b2f04f22bd419b8a9115a2294431886350e0e037c58982ed045236dc5fe901f13ea07d48c4891881bf27e44cd824301be15ac1f047078cb2199c352885d205a3b0a1f0c4931b3e1ac44c081b112be3f0c459427981ca309c8e9902a844f038c0018087044e09e44158b3117be1cbc1f089f912e6014c22a86a78e1a37ba1f0c63314961d8404242799016099c00180870f1e41f45ec87771a6a4c4c3ab8759159a167c77c42278fa61e543c9879120fa2cc452a8a9515aa0ea41138973115e248c851805308aa255c90781e717fa1bd439a873716f22c5445c924a844f18cc1d48ad5152a29544cd89f91be2292c5fe83370ed61da47228c14810f202c1338087043f2d844158b6302562d6a0ddcccb10be192471b91e5012904ae095925b1c6d055e28490d28257441c016905f0129))) (q (q (ReplayFast.packedGroup 6 0x21bc7ad805122124f741e883f107de4b7492782470cd21afc8a548478b3a167c9b588470c3d18560df86471e4e3ee4141942f287618549b046e784264f1a06cc0d900061b9c6f786050d423de4539859d0b3e46c41458aab23b60ffc3af91a90c3a26fa555c59f0b3a45dc7d2861d0f1e4dac3b08a9b90562a6a553c7631b292a6e5e98b9f16f239cc5e446e79bde000c37386471e4e3ee4a1846e78b3e1674373814d0c3a3ee49b546e7800606fc2ce848101b2187c284858715360f4499283ff05124e449cf89bf03ca3ee410281790da617dc3734a9ba2ee513c89983950ea630ca54cc6f5056a1bc206ccdef01b201fc03e87cf20be2aac2ce81530b3e4e1c9f28ef923520e4a545c19900fe4e1c86e86d294e741fc5e840d99bde0364539905f07a21b9e8cc86e71056258e5ce8bd116ee258c57a4a738b3a1cdc63e820527c929b60a98bc525ee4f3417940d980fe000c2fb81c314da29cc0288a8b187e068c1b4812f234a167c06c4a8b800617dc53ac1c302a606a48998f27298e1b4c29192f694e70dc47844a6d80fe01f43e781bf0b0e1b4c3238f271f723e2a531c3f310b1297e03380650f1929265228a87158e305a51ccd151791281e5978edb15e9280e120827493ef167403b45b596922d842da8b1293df1cf443f49e39e3605344dfd4af072501765e88b2f16c201745894653969a2b7c57e8b570ca62c624d1c37d1056259e5c58bc716ee11949ab495b92da15ba4a3c4f309e214ac2c448f186d242ba450c3991b2d21fe1b890ae90e32d3c1a08ae28ddb1cdc1b386ec87b30f6459a483f90662cca33ec49f0d6115e603892d684c30cdc19f8af883770cdc19740038b2e000a095c2cf04e9023615b83ce8007202c1338003011a04ac43183f310b23dac348903c8257037c046c0031016099c046812b03763cec1dc826107e600841dec2a7071909867bc81bb00060d8c405826707720c84095886d22263cec04683bd0cd60e4c0b88e9b0af22f046ae82608cd7359415343bd86c60ee479d8983077a15e410f82170ef620ac75f4579978e10f66ae8b76877b1cec64a41bb800604ac43687d3011a202c13381bb07e64b4c721864910b243847b58247159a196457994a90c6630dc622924f1d3620fa0ddd0151ef2202c1338c1b02560234001880b04ce0df40dd8633043e07441de866516622c540fc83391912366474d8af6877b18cc61b821f04c23a6c4158b7484c320ac5bc421f90da1cf468041bb90da2cbc5e38a5126aa087c74d8b771de611944be93571d1e34bc181873d0f1e4ae4370412b8006202c133812b1e760ee41b181bb10c60fcc03191130872098496741bba02a0234001812b1ef230941b1880b04ce0ee419080ab1e76079c0dd86330b5225d462681d11a2a450a0e8c82b179106ee001812b011a3de41b1880b04ce0ee41908f3b178e2f949aa907d12b606ec7bf82a716260e3411483d11c5906ee0b88af5180a38041e88d750cf904ae04680031016099c0dd812b10c60fcc42c8e7b10ae1a443e582cf077a07445da43bd86fa2e0c5578a7501f62c745c08b87171625c458041d190c60fcc42c86591796218c1f988570f1e0df40e8836f178221c48a8821f0c6619aa10fcad1043e2bd20e8c86307e6215c3c78edd087210fc1de81d11d1e17e45b841bb811a000c40582670256218c1f9885924b6441c9578f6b2512021c32c8acf0a82004ca5488371b9618cc0078c37188a00e4927914b06de17e49b9412b811a000c6128f79025618cc405826706fa20ac5988bd317924bbc52a8a9515aa2f7c2bc876306da3dfc57b80bb067631146d1887f20a6198c333897508ce0ec41d78f43182d04ae0468f79184a000c405826706fa2f445978bc714a22f949aa8ad115222f7483e8c5f16ee087c57a836f037604ac589421f9c0225f44c28d33117e437a095c7411ef204ac412408d800602346d28003011a0d8c405826707720c8479d821317ee087c43193f907e64b44090843c843f000c4058267011a3cec1058def077206fca2683f107de4e94996408d8006202c133808d0fa61cbc436821f07e64b4c72190e100c6192442c8f6b06de196456694a9229618cc622421f800602344058267043e37ba287c36f0bf9087e3978d350e1a1ddc98986f3043e34e452d8e9b12c211c41dd923b1142251c47888370a1e280a4a3d4a90a1e27ba478c7770de6079c319882b16622c5480d8af691432b344f8850f87e2283210fc86d0e5e0c0c4b39003101102360468b851016099c001821f011a218c73d83f310b21a448fe8003011a087c431880b04ce0fcc42c865917b218cc5948bd526be143c335cc4515dd087e6f7808d8006202c133821f10c60fcc883808d1ed600b442c87a10a8220dc5668013001e52a432c801b2636387462289bf0a1e264a0dfc1bf0cd5211e0a68fb88cd71df428293a52675087e4058267043e000a287c36f14c5087e90c828b037e0eeca268393029a3ee4a17806a837f1df49e741bb867208a47bd87011d1e3a3407280eb136626e44dd8c59093233244cf8909140e428c8988799038a228417488a281c70ef40a690fa8007000c4058267043e037c001c00301c6202c13381bb1996217c32480939ed64fca010c85f1e2d000e0718b850126038c010880b04ce000c5e58bb517aa2f047b181bf066a) (ReplayFast.packedGroup 6 0xc0479386d7086220821cfc0d7000603542c0821900a20e7c27e867320451b0e5bd8b8316ca24b45c044b78af621ac9fb80091e4e167436b84b703961b0c0354673a0261a0c56544fd8ce64f721cfc0030b0208644358d790f02167c3f980f91ec20abc2bd88070ffe0c043c5859d09fa0e7a3f9c78120be0abc2bd82ab0ffd1e0633f8683055d0866435873d043246840274581800621ac3978d79009e1db43c0858107761fcc7f887f994b60e323f9c58107761e0c3c387f91e4e072c0a68d6703051e0640387ff06021e043c38f270776072c0a690f903051db6435836d211e287a06ac0d712ce03543b68dee84bf48341c380590a52187a12bc38f071a05340aa82a71e35083e1448f3c81b337bc14487592616130206ac20f01b2035c001886b04be03544b382570fde1fcc1ff859f10121914323920d077a4f1a3f9c7ef00fe08cc3e88199130619cc2ce9187241a01dc4b58f2684af000c06b80d9041e259c12f80d504ae16042bd87f3100a0ffc00780130022513c4e44805a41a054c4d183930c8e0a9c2cf8f1a84af21ac4f183ff0b3e095c40488050c8a191c7938a6d856a4f1a4f1c86b13c606648c386d90c8a191c79385f7103a167c9e382072509278e0a98257071e44cc1ca880507823c9c6368bc49347054c2cf8bc525ee3be43ac496781b2083c1be896713462e345bc8b6317922cc458a83a904c238aa404c9e30bee1b421cfc4b720990aae8d584c084bf19fc341932c81ab083c06c80d7000621ac12f80d507fe01fc0a982ab0fa216744c193e485574b9c2c0920d07263b441558f271a9a1e2a06ac00301ae21ac12f90a7041e03642cf8257073e08cc588857b13aa1eac4f1914d1e4e03547c6439f9d8a2004906944f0f16453415a8f1a84bf083c06b800310d6097c1cf46cb97162f1c5bb8b2f1626282c57a42f9969e2d645a88b4d1ce62d5a17acb9d17162f445e38e7316ed0abe8a5866915e6493c41b8a0b0f41097e06b82f50005095e18282a5055e0e32119c07f20be1f42107c0d7000621ac39e91a1009e083c33f8683265a0be41198367105209d435d82d9100d08ce06b800310d61cf48d0820f0cfe1a0c99682f9009e08cc8ed88070d76207a119c2f90e7a21ac40f86bb04ae201a107c00301ae21ac39e91a1009e083c17c825f06ce09d4119939e84bf035c10782f900fa000c435873d2342013c06c825f07a2476c992924d1d8a09c40f382b51e4e01ac3c5814d1a9a0e5c3658b8d16f22d8c5e48b3108ca330a12fc0d7041e097c0a68809098237ba404c00310d64934362c7ad1bdd097e613839484af01f404082d5155a0e541c68271029a4dc2107c00301ae21ac78b800301ae21ac39e91a1041e0ffc35c857b13c6191c79382ff13aa0aac046838c841f035c39e800310d601fc0a9820f0332095c3e8825f0d8a1b5c3ff880705623c9a362c5810d8a4bda12fc73d1919095e00180d7041e0f440a9886b0e7a468412b877b1e4e29b46a642578006035c107859d0006035c435873d2342036440f882110120bfc12f82571e4e167c5e293e51df20792404c0030b3a121455f83d102a621ac40088090d8a4f94a51839314db0e5c36589bf971a2e7c54c8b308d9720ac363cb9d17162cbc5698af4841f054c03f886b0e7a46842cf905f01f21f440d4881f0d8e1b2c98f92f70a521ffa06cc00301ae21ac39780d90cfe1a0c10789bf162229b453991db059a0b4c6aa88010f064072539ca73029a05c43c38f8d00d616046848d5494e70e3c1ca920d059235524dfc003137e035a373c019200d083e06b800301b221ac39791a1009e1bb4341867f0d7237bc3bb931281b3035c397800310d6036410780810af60ffc2cf8a73137e278c32286471e4e1b9c1cf4a738af61cbc43591a113c6191c793878705fe27524f1c6d7287e073c0bc838e841f000c06b80d9041e26fc5398b1113c6290e32286471e4e167c37349e390d6167c52189e304162dd2613c59f050a2dd62ce8078948748341e0858114852c4604a92dd249e091c8a58aa10cd129ce4df8a6d8e5e21ac1cf49bf8e5e0bd643585f7103d083e00182f50e5e21ac8d0804f0dda1ae417c8d55041e191c0a68f06841f0be4397878700d649341078aad04e11ae604a8acd25ba20dc976926722950bd6435870d279a16746c584810b021b442fb8f4c81b31cbc001886b00fe01f440f80d914da1f4432386c50f0e1ffa06cc70d0b3a417c9e68d8b270d035e0018ca90006036433f8683137e21bc06b86b90c8a3c9c99682f52949035e00180d90cb21a843028a7301ae37ba567cd7906de07342fb921d0e6e0142565c36f244d035e00189bf10de06fc1dd80d71e760d8c5fb911304264b3c190806b02ee110206bc003137e21bc0df83bb01b23d6c0288ab30c2e06fc1dd867f0b3e4cec06b86191f72072c0c14ab390de0dbc7e24aab85063ee43ae4a9b8bee464c3a3881e94e73de4539882b17a62e7c5bc8bdf1792367c9118ecc95332b4c57b49bf800603643418def0b3a167c30c8617236231e48ed917681b303646f746bf95321bc4294806a8c2b4dfc79340d98c0a000c35086151ef229cc06c859f0b3a46c44df83f107de4cb4284936b0d7e31e24dfc59f0b3a46c4145860500061a847bc8a73141a3cf435fc7610f1e2a6a30ac00301b218544238509037e)) (q (ReplayFast.packedGroup 6 0x293a179cb7b16fe09fc5c64295977a2e445918ae907be2b4a13fc665192e3baa135cdeb16e1095e38a8aad0e21035e39584b318ee035a119c4b3025231f2111c5550aa21c420f4c7130ab21c52094cfbf0e29049e30f8f070a4a0bca06bc4b3007a1c5206ac3a901ad002606a80030d0207a432583fb10c22154639878f22d2049c2f9881f10461cd43a0873b044615dc3df86d10db21e143238009039e04a4276422387f60fe49c68e3700262bcc0078247159a19a400d87631f59049e00180d50d0207a4430864b07f60fe409386491aee08669c693a2824f000c06a868103d2049c43088550f1e192c1fd91690b2e2a6c10c82230f7e15542a78f631e9a0be431086450c8e3c9c85c859f278e079c1068233135226d437184fc8467274c78140d79ec6035c420422387f60fe4927938d14ae004c579800f048e2b3496e801b0ec639ca10cc68110aa1e3c1fd81bf0f7e15542a78f631e9a0be417a86211cca292c4fc89731bd22e12093c00301aa1a040f491690c9621842cb8219024e192439781bf0bee3b9210cc0d500061a040f4864b07f60fe48b4886110aa165c104804f0dda2c442aa854f14863d32104c3691905049e00180d50d0207a432583fb22d2218442a8597024e17dc0df87bf0aaa153c7a68f270b3a4e943098d8b041209fc37b826b072506fe1fd83f907a21e8452b8e37159a4b74119914a824f1a0432583f922d2218442a881f0e6e08fc06e854f0da23c9c9d28209024d03761fd83f907a21e849c68e370026003c1238acd0cd20c0400d40d79dbe2f0206ac597000632a400180d501ae037474d873b0b0619fc8738e7481bb000c06b886f01aa17cc7a880dd1e760ee41b19113259e36d42208321054e07340b8839281bb000c06b886f01aa17cc06e83f107de4cb433f85772822208a06ec0d7000603542f9886f1ea2037410c8f63037d086606b800310de03542f98f5101ba417c10c867f265a0a241118761037f0df4411836f037d088e6b18a0d182246c210cc00301aa035c2f9886f0c1e4f720dfc04d26a62f445ee935708aa0a5206ec00301ae21bc82080d481b3066436c40d7800603542f980d70e76323206bc0d701b237bc00181bf01ba0864906878d00ca25ac53642198c8a14145e291db07fe0b4c3af41bf837e03743bf8f27203a0a243a98bc507fd03769c8942f20d60ffc793859f1df22f1206cc0d901ae086412b920d1bde03742cf82230ec220ac5e98bdf16c62c547d6878f1f4a16744ee42238b3e4f3c8e4421981ae37bc0df944e81b3035c00180d50be6346a06bc00301aa035c1cf80d904460df410c439f81ae0f4400186a10c0a015e02b82ab90560aaa111c0d707a2088c02e882b17a62f7c5b18b31162a0c061d482ed045228da02ecbd117ca0174589907d1a162492111c2231bdd0aae5c68b9f16c62cc457b823387522b4a111c22300fa02049cf82051dc1088e0df860500061a8406b83d101aa036402b83ff00fe1a0c0a987cf04461dfc7938d4d072e20ac4df4223a85e3c9c4d14057973a29445f28ad116c22cbc57a8223122a0e9c1d289211992015c0a840d98be6012c1b88c3f07fe020411940d786fa035c10c80d70006035406c8f7909761a843028243060221dc06b80d90006035430286a109763de412182ab06032e7c52a8ad517be2d8c5e48be516622bdc8308763075244f44bb9031149e119c31e8919123631347588d2b2472496433b42ab81b2167c15583971f064722155c82b044508ce2f98741009646841b8921b0d9e4872111cb6107be1b1a06cc0d706fa035406c8219a6a6037206cc0030be6364206bc0d50e6a0aac06b859f0431035e15580d70006035439a80d9047e088c35c859f0465036606b80d900050aae1558def273e424c7d242ab81aa000c06b873501b2088c35c93a505560814306826b0dea3e6c23d812700d50aae78993a484d7183404642238e6a17cc34181530b3e03e40d4881f0d921b3c97b8bc508f6088c27540d9a0be1ae433f82aa81af000c06a87350be6035c06c8301073e08640aa913304d60e5210cc431050a0e341ca8219029a0234379439f81020a2410782d9073e358c218439f873e3e0a218d00708e201e21cfc21927290c0611f87350be60364996867f0b3e08cc155c509108e191c5558f2684670aac180839f08e211ec377823300f50e7e3fc86f486031fe437942ab85561bd4378860d26e10aae238847b00f608643798233824e1e2210cca5b26164dc206cc68320be29d206bc735000617cc025837101ae01f42cf80fd26e5035e96b8241040a3e6c713827681ab000c654800301ae035406c8f3b07720d8c1908da50432013c0b88393054e1cf43b642199af22acc39e805081b3035406b800310d603641e883f107de08cc10c80510ce60abc3c086c30af60e7c3d582ab096e0c021cfcb29172e28cc5774233800621ac3978acf009e1db4119857b0cfe0c0421889d50f061e1c79381cb0fd508ce1198836860315ec33f88070602108c79386d68467452c96e924f048e1e8433480e501760cec02182292405036606b82330d8a035c06c823284d70a14a16423381ae000c1cf80d504d60864028867304660abc3d5902289fb2e4c5b68bbf23062c22135c00310d61cbc6bc804f0eda34e43e8857b0cfe10c46aa89d5077609ac3c3443190d6) (ReplayFast.packedGroup 6 0x18662f891928c2726c42ec460f865e349c97a460d89c22bf22ffc5ff17a1160e2f692908aeb1a446a145498e6a326a287cbcb16e22e5c5868aef09c3124c79644ad8f7a46ba179c4b304ad086663e9007042a01a424041d78f7a1d7a0e9c00903a2074c03f869307f6054c7b5916910ba3cd4325885f0f1e167c10c8019071e0e542cb82f303c2078c1e081d7092a0da425983230e2a02ac38e8b851ec615247fd89748433054c1fd807d0239074e0e8800903a61c8c42f8ccb0c921ebc93041d383a60744004886307e645a4949933d22e61a449f841d383a200240e9868f0d22086439484b70b3e12b2267cb6116262ddc93e8bba896f006400884b30f8a3ea2256c1d103a60024348939f09590c0660789c8843307440e9869100120c042cf8218892b0da453b430180224e343e28300870f0fe4949421983a2074c3488009273e0862135c7c500f212943884219802616020e9c21903a20024165859f04d61cac38e872900a212dc00c801109c21f0c6a1829510ba205c40c8f630f0a165c07e8387092a074c09a8bc100120a542678b8483a732d40e944cf80120a540e887c31e3e079c0ef81e1040e1c641c9901d0916152c2a883970a6e133c310858317f6210224ac05109290e1e028814d070e074c09a81710642408a25bc59f0012074416593a5095b004c167d2e100e90b2e1fc908c84d7002416581d100221f0c0f4808f03be27cc10c82cb002200240e887c30e22023c245885d03d2078c0ef8235052a088c25684b70c3e0e4c3108397059e0da419180ab17823d8c5ea826b169e2c0432b8b8b22ca3d04771426b8a9225d44af826a859f3d8c26782cf108113f65bf9297170d133e5b08b13225e2dda25bc14d070e3c6a256c2cb002200240e887c30e2212c407e81e9046a023c02881e30446350c10c84ad099e053479884b703a6206c09644cf8c3e32fc1c944b7829a3cc40e9812e895b17f476c4495a6e6408a165c1d1001216041578647211a004a157c7c3095a1c4210cc1d1001247c443086810c96350c1fc82188557143c410425f8b2e1a7a0e8c05703a2054c0d38f931bdd07460e88057001237bc2ce859f0b2e097c7c382950d3d097e30c85970b3e1674004867f10de097c1658d030e3a1ca49cf803915960abc79d83b9054e0e4a12fc67f0c8e095c25b867f0556097a167c2cf13f110c611d865083a3015c00481d10e460b542188d8d0022054c0d391771bdd10c600481d10e46194a1dfcb2f15262d8216ac5570ab61c42167c95d04d709ac5c241d183a2015c004859d0b2e186490c82cb00fa069c1ca917703c61f348b742cb80220a141ca864705b61ca42598fa8823b04741ca42ab8f7a0a243af8d630a1600fa12fc6832506003c2c04233859e0b2c389421b8d761b0440f41dd85a20b5438941d180ae0024328808100fe4e9430c926480af002402b8def01af0a549d240578012015c10d8def10d61c8c810859d0b2e207c2f984b280af37bc0049219002a006402b87290b2e12cc06b80110f7a51ea06bc0090436486402b85970e521c7439584950516006400a815307e20e4c8d4870b01ae079412f83bf0d79015e004821b2432125414585970c8e0fc40a98393072e13f40ee805704be4f3c90640578012191c0cc81a307a2006400a86a10c0a035c2f98825066a015c119879b03a220ac5ef8b6308622c52119cbdd16262cbc5e38b61177215d202bcf4b00ad035e0cc81a307a2002406b8051046617dc5458ff5025d08ce15586ca83bb002424a86470332165c00c8015046607742f992130de61bc430881df0da6133c38a44fd851612543238153072606642cb801918f21c4438991a90c2212cc0ef86f50be6133c3694495a0be12da218c76315510e7e24a887c8437086c6f742f3997e3c1c13fc0671901086e13f821b00121c8c27e83d113061e9c810828b1f4e0a54389848b0eb20534323821d046a1d843bb839307e20e5c2cb82f3171a2ef45b18b3117ca2f2413086331e8e43d2179c82b05e62e7217acb55228a2c8a179d355165e2d842de8e19228909fe10d84fd00121c8c9d2800927a6191a10dc21b04fe00246f782958a121eec63c427fa74a086e6f7800904fe1ca438e872b0862006400a84fd0516165c1cf8153072646a438581e50566086c12f906a84ff13f42188def0012191c0a983f100fa0f4414583931c4e09fc9c380590eb909fe1cb828b10f200244108335103e165c00c8505241a19a48d4878f0c1a122c259870f0bf2079417a81e705e6183c14a863304fd183638a8c77043a184c415914316262d843068b2e8cd3208440f8019002a08cc82a837318ee08d410284db04e110c600484310b3a167c4f244318b3a167c2cb80770861194e2ce859f0b01191e12b807318e61c4a309cbdf16c62cc43068b148a932f042d485ab08ca15220ebc0f903ae06a22c0c03d007e1c5227ec59709f909ae5da8bd504d62f0227ec0090b0213f46f7460fa6aa2e7457a8a4f165d10c62ce8009273e00fc542843127d60e7a306c2ed146d16062c08dee8b0741145b845818b3e1eec2ce8fa500f513f62cf800920be16741cf8729086200fc25bcfa50f7a0042218d2f328f50e7e259947b0f7a4cb2180c7130472078c4d6926085f3194c5aa427f8ee609fc58f8d9915c90bd65a78b5116aa2d8c58c8adf0cca)))) (q (q (q (ReplayFast.packedGroup 6 0x24a444a832d065e3fbc208821d01b62cbc0d58713092a0da440b92c484d7164400487c104d50bee39584ac83df164400487c10d261a4434782d705a6191c607875f0e5239da080c239220e1a3c1498a4f0472441c34785910e0e099c51183f508061f0415d86591f62040443382fb00563b144008807079a157c19a881113be27a46b9899f0b7a16fc87186ab0c662582080c4030576040c319882f14d204045a0410397ba2b445e88a5115222d2440689e113ce277c4f48103199231646058d73133e12ec2de85bf1932125c62e80e901d6258454e81c50ad207bc1858775101a277c6b985bd092e279c62c8c990b7e0f8446141ef94a22b44597833d21460cb4451837f03de25aa383c239100a08e434791070526203411c87c10e0d293e11c8591220e52e2511c5910d1e288c32c8239220e099c527895ba9720a4c36087d30576256c0a484b7006e126424b8bef13c2277c4f48cc91816267c6779487221912de25b8bee92b72cf45348aa316822d24a648bef13c227a425b8cc9133e126424980531be21aac445851d12b5293e15d8149149e20344f089df13d212dc6648cf91816267c01b82930932125c3608cef290e4434142ccef167a2d145a494c9220a014c6f886ab0a3a3edc142876b1ee1293e5278b7a873f00dc1cf8bb2949f2cdc5a78aaf145a51c41a1881513be302c6b9832d065e08b407480eb2269288e11c9107144650a411c8a4f09161be4883868f0cb212dc68b8810949f1f0434986910d1e40847d0850a94871644a5c4a238472164434791070cb221ec8b982d72722303c3b0848b096e20345cd8b5f168e2f842de839d18de3dc238bc343065908e62c882390e2e002443191a68e2f2f5c3478717172d0f3621c843f07760f0c15b8179079925865e88bbb09321aac3588e0101d618d450747178e2e164411c82bb0cb20f2c422c403150e2ed45e58749020320344f089df13d233246b9899f0b5216fc2de86ad020212640c393028eeb18d471085a88e2f1a3c5cb8bd7101a1f14383c65913be35cc2de848b04d73ea49cf42398d22164411c87b704d60024346885f0e460b5c1668d3b0e2e3c7426a8d86850b18cc8828df1038a0eac451426ba6d22f5c3478b970b2208e451184bb04d600ac3e9865914860a144068b85057627844ef89e91a5e332467c8d73133e33bc2de90e3290e2f645da8b5b17821d24882927922aa2112142c6930d2225843ba82850e0d290e74185910cb208e43e98b85144612ec15d89e113be27a46648d73133e16f42df90e3290e2ed45ec863300a61aac356851d0a7615bc0c38c0894472f5c347826b144527565618b36896f277c6b985bd052509ae11c84b713aa36342cf826a896f1a3c3498691096e4e7a11cc591047224b60e99368879716445c2423997ae1a3c5cb8239125a1b741e5830b0b220aec32c8b85101a2a1c5638bb516b62f2c4ef89e91ae6267c2df85bd1b3e441424c8497118720344f4899f13be35cc70080eb01d22ff44618115017e28c428e846a925b1a3c5cb85910cb20f2c40689e9133e521c4ef8d7313ce31644f08cc905762e1467785bd0b7e438c5ea8bb516b62f2c5e0910519323f341f0c49701d603a47be8a9d0ece07c46f043cb925a4da211ccbd704722f521cfc499092e443211ccb290b221964347880d13d2267c4f38eb113c23324691823905762e145da8b9716b62f2c851834f176a2a1c522874917b21aac6f883e11d263eda11ccbd7125a1f1452185910d1e0e7c82d8239273d0e7e32c880d13d2267ca438b85176a2ca440689eb112a277c6b989e11a66332415d8a45150e2e5c5ad8bc116860f2c85185bd069e0e640f981fb1f9a228c60a9039191e2ff405a839e925b1f144964a43a6d21a3c32c892d0f8a2f5c5ad8c6917dd287e5d98b6b1b3e2e42506c3f327c127ce03e80810c8e3cd24f2c04b1d0d278e025827093ab1c94015479b8f821e6c42e49bf86ee09ba4d8d05717ce2cb24d6c7392551268e1b58c6293070fec0a9913292d733545974285a41a0a124b3c6ff17a1147628e85170d5510a6214842f243924b61fc887b10ad24961fa87c110b5248694f93d0908f1ddc93d86f290131c0c62e8e98820720344f4899f13ce31644af8a9117762ddc5ce8bdd193e124c795909f0ad61e4c26586b1030e040c5074805a20e50a23ffcd731d2d0bfe17f820d04ed1fe643388588fe7014409647ed87f221723f5c0cf064d0a160088285271a0e323e8c365248d1f3e5e38b2f08c62c4a3e6c3f700e9142e3dc87cd0a1612cc607807305a245cc3f887588f9b075c7c282d322e51ef63e2908d0f3721541fa887a8f17219c8d3467d8cfa132a361c3a9191d19ce88f86c30ce51e0e5dd8b9d16262d243c18af48e1f098438746c78d8e2c8a3c4c1b708191e1e5dd8b9d16262d2457a83d30f07371495247818f861fb23b9c85f1fb11aee5ee86bb16b91db63d78c708d8f0ea4363470f96c22c4c5e38b491a7e2cba367c34b15b11b2e348869300251b265e68ee316151b1e85b8a4a8d8b15ac4cc89d120f21ac43598dd90cce39622bcc24b005904ae2bc8aad02551b0e4ff88951bfe0ea468991788d83351c59946bd8bda346a35dcaf1176e2e645a286b99b8a034a33bce6f0d6119ce9fd93b50ec6192a334c4930ad6360a32bc82f1665192e4178a4b162d) (ReplayFast.packedGroup 6 0x18cc3e98f63101a502c4f089e713be34bc6648cf91ae616a45e5884105ce2f040b48ebd1e863454233829f1491049e5ec8f9f17b20f2c08080930e92022477d87c3024e0ee41bf93f2824f04041f9859f0e9202242c8877518362ca49f9833d02a6204408e89e1179e14d466489f7024e014a3bacbb517aa2f044c68b288d1f229c45188850d1e03a488143919022278466490a313d2267c82492430b4d049e22a8774823b049c30f8f07072214a408e8775a0320e523a4c7af10ce2152049cbd726d2024c5cb437f82a60fec1c740938eea024c1e58b5b06fe210c1a1881113c2277c4f48cc91ae6267c01b8bd9176a18cc0298ebd29262f2c17383431c0602ac40889e1199233bc4ef8c0b13ce31648af8b290e0e1d223dbc22f06591d261a186dd17fa22cc4458115139a1e8c5878e1f110a03a464f833108d608a42898b0d04224fa21bfcb5b179618141a1881113be35cc01b8bd9068620444f08cc919de27ac44a89e9133e277c6b98c0b13ce316467c8c99176a18cc0298e03158e2f048af8fcd22aa11945ff837f0ca747343c1437f868620444f08cc919f218cc8aa8fcd158e380c4ef8d731d7a302c4f38c5913d20f6c8418a4911ea02cc1bf4093a6d22e5c2c88093079604043d7885d07f60f443ba8089101a12dc4f089df13d63324605889519de2b1c5da874917b22d6c3a585a922be4734594878317821c6c9459261055e194a3c1ccf919923f348aa8889118e0cbc62580e9017d194e2c88c7d0416194a3bacb970b2220344f5889513d2267c4ef8d731816279c62c89e119921dd43e9887b170a2f2c25b8cef158e2ed43a48bd916b61d2c1738df10f060f448e68fd70f361e54524845b22151e6e587910a8f07040442c47758fa64da4049c87b0202350c044809285cf12641734707845e0f6c19646cba09e33bc3ef87dd239e40b201bc0370066170453c468f838a21f40748a3e896f00dc01991d714f107be5bf8c03176102262cb81010b220224004908d05ae167404081ef13e645b460741ef8b2224b4044c1ef0112165c14943e1969a37ac5ab42cf963637ac5924267967a0f4c5aa41ef8112441c2cb8b96811316442dc83e10112099c8838bd681130f842c881010c0a0b3c013808929721a3c3f3814903de447c41787e716662fbc4f08cc900a611548558b4283df16e415d8ad114a22a445dd8b4916c20d0c1e9881113c2277c4f58cc911b2302c6b9889519ee3c641978ebd239a08b40748a9d096e198c0e288a903de2374451809d813a0a121c0c1e70806192c10883808d270d1c19e834916262cbc3e88af489f7475c37e833081130f8408082cf0b72164415d88430c0a13ec34787d30fce256c0a48089053b447c9fd8657101a2784664805308ce119431985a913be35cc87186670cc633bc4f4899f1816279c62c8cf9105e4554551829d11160d0c059896506ff0e7c4c7408995a229445488bbb16922d84331866701120dfa348c9cb0f451a3e08082cf0f364da2285d2791a2a263414f882f1ccd13ee52182cf82020fe416787b710b90a8e40689e1199233bc8e588a305460a7c6f042cf8b2204041f09107059e13ec5e5850b176a2f545ad91070b2220344f08cc9158e277c6b990e319de279c62c8eb10dba040415d8c990fda1e3c5878c9f07062112285c59107c2441c167880d13c22f2c4ef8d7321c6332467789e718b23ac408083f909f61b7415d840310f6216c3c78b0f18362b1c5ea8c99193e1c0437f8383052d13ee1be8f63101a27846648cf919de2ed427d8403158e523c3a48bd917aa2f0423388411bc226348e58cbc89f70fe496c43e18b7204043de82cb26d2423416b807d010227cc6b4850a873f199c2dd80e90e060e7c60043cd91da07f21cfc45f09f50e6e40689df1ae6438c4f08cc919de302c4f38c5917662aec59e839f0b7a475c64c8cd88707199c4458bfd12a2398475586a32936407a1bfc343102a279c4ef8c5918162c3c88643019b524bfa167c591220e2e1214bc497093245aa142c39b08160a5c1c141ef9152231c40889e11a66332402a86311c06418c05f81db1b5904062c886910d2604043658071001e004401f81ef06020022135c71d04ad07be349869102020044365800f29521a3c96e85910cb23c2c0f78acd263600e61238591106e0044007803f129224dc017803904d6025411c801b0056219c1428af3101a27a44cf86ab0abe27243d4913e850b203461b8eab13d2493c22a899f201a13ba11cc80d1c7e27844f389df13d23aac6648c591ae6267c80b851d0b5216fc2de8e0120f61ab4075849902c6283c11c822b000d09ae1238011001e00fc4a48937005e00e41a18bef1c0627844f389df13d2332462c8d73133e014c2df8d9f0b7a41ec88286ab1be2115480b851d249e12642af84ef0056006c11c800708d608ac805423981d2126424b80eb180220344f38c5913c233247e683e10f2a1c020f7c1010d961a4c348800f00220b3a080c26b0b22196434786910d260aec11c91070f82040400481ef0d1a45cc4318a4f105e2cf45348aa3168a2ccc59c94c906fe122c2de897d1aea332467c899b1cba0a121bfcb451fc2095c59f87291ff22cd2135c2390202164400482fb03de45cc431868d0f82441c347865917ba2e745b08b4916260f4c19f82ed0f0609ac24585bd130a)) (q (ReplayFast.packedGroup 6 0x522a09dc4b7101a27846648cef13be35cc60589e718b23ac467c8d2f1ec62f649128397108218f431d8ac717aa2f045ad874b17963a4c5878c9914360092081c3f90203001c340885c8113001c34082cb26d1001e2cb8591000e002408187b90202215443181d30d82001c0ab859100121c7408187b91fc2074c0808f350b3a0a14259871301120a8c11d81df0dea1344412833508aa215443183d10eda04ec67186bb0f0e3da44ea85a712de302c30d82928277001c0ab859100121c7408187b903a6040479a871301120a8c11d81df0dea11540f187591f724adc308885510c60ff40cc915b043a0f443b683c7030602ac173813b1ed216b4a4142e787a22f745898b2f05da341c51b42a38b22001c00481030f72055c0e981011e6a1674044885510c60ff438e8713046a4f9209dc96f181620bc09d41578b2e164400381d30112040400481031e6a1ee442a88630eda0ff42ce83d105461ca4389821d05ce4e1c9f285050b3e08d40f181df0eb21d843c68065056e3c6c0e9936f0d821c3c7b4870f02ae27e432541579246055a173cbcf18d619543ac42a38b22001c080800902061ee442a886303a63cd42ce83d10eda02241428e6307fa12cc0cc8c0f0e221cac40b881923f6014409a801503be275478f925305f23ec43198672853b4e644fc428f9fbe4512142c59103a600242ba88630f01099e3958de282af0984196413ba28a2c5a081c591125a001a049c6131c6100e638d8710806f2d541f08b5c800f165c00394290202024c00380370af21efc0448855005a10942108039004e0f442848591020604ec56b875f0b5e195486d826f07423f0440881490dea27844ef84551992302ca428053194d04ee2c88093000e00dc0808579080600e43df802d10aa10842128867020620344f08cc9027620bc04e413b8b22520a081c101004e02243df802d07a214245e8942316262b5c3af85af0caa09ba01cc1010126001c01b85790a121efc03f859101123cd44bd85750e920f4456b875f0e66108420d84270b5e195486d8a6f00d61c6482d9301002a424424585fb00a203f4408813513ce277c4af8c0b25fa186ca4f4037800e0a4c0448093000e00dc01c81030a6216440498007007200dc0818101011204eca5c8149223e20bc0a1813b004e100c5a2880d13ce31647b386331d5611545348a210dba387c587828f162e1bd4108938e82070404044813b0b2252e420189ab028604040138149177620344ef8d7305ce302c4f38c5914a22b4436e885d0f1e2c3c08186931f5d040e5ee880d13ce31645878bbb13be35cc1738eb116922a445288ad107ca327c1c1810282773cd43dc87cc806f024c01c8591000e04043028293297204ec0138149006e20bc0ab403797762d8401b8b4882af2cf4a648b3306862fbc4f089e7199233e4482805308aa1bc485586f50ec20e0209dc093000e00e404481010f72215443d871b108d027604e8b3c80eb21746d888588073164400380891086181403a803902760fdc9f089aa8277001c14980750b2204040498605108602240038039028620344f08cc91486100c7d8809d105e1644003880d13c233240a48fb1013a277c6b982e719de279c62c8eb11a5e27ac4f484b7020218145688bdd178e3af47e692310206222c5fe8965073e475c24b8f671c3e04ec3b38d0f0dc502765a494c9013a16a20a1c867292d027659f880d13c233e46979467168a05a4285403985260524a5c80390d8252e40a18037868620444f089df13d6332446c8c0b1ae62254677803705ce3af41e98f190cea4734197822f045a2ff407488db013a41720a1cb3d144229a45518b492992448459f834317de061470189e113be27a47558cf91ae6267c233915505ce050c0ab83db17fa071460a82a3220a459414e4143931a374203ac007012602240808f350f7201d442a83d107ee167443d81430e261b0410e821397de277c605871682af2cf45108aa31692532459f8bef068627844ef89eb1c06332460588950ca5050e3dc87250e4e1fc42598759181e021e0f1823a807320344ef8c0b17662d54133839b06861eda015c32f01d2221c34788dd02860a12003c0930112001c92d8920800f024c04481570126496c00383fb07e60f442c881010112024c06b8acd001e004c00894a9048e38dc49b802f12924c6c5f7803913ce277c3318c59181600ac77d878f0f3500ae1fd8acd0b22295c1f98e3717de2784664805308aa0d0c1e889eb112a47344ef8c0b1c06003c0088013129200bc49b87d3005637443c190ab24e9001e080859f0126417c2c8808901ae021c016885d10b220dc5668013002252a43c787a9126e00bc00d931b129221ec4068eab080627844f3845519923ac462c85a921862c3c70f80ab04261b7414787a127ba0ee4190877d06c23ccc8a584bb015e001a147c33d0721084e2c88837101a278467c8acd06fa49d46709315131a2fa442040d79e6a1ee41fd80d700e9024e5eb809326d1049e6dd8ab481272e5c080809307e6049c3fc8bd4824f16440498127170a2f641f9859f080602245da83cb0a6a0ee4602838d029a49741058213051d14d6319880d13c2279c4ef89e9199233e462c8c0b1ae6267c68285a917962ca401b82e7292602f405a8239067a3af44c785bb0dfe1c0c3ca822d20ba1dac1d788408797) (ReplayFast.packedGroup 6 0x80c277846d015200ea1e5cdc70c462eb21e3ca03010201f417b827500e610da1cfc36b0096235c27984f1038e14ac1cdc3c3260a01aa1c8c36b00960e4407884a7094603cc01d8a4d1b950e461b5804b072209d455a81df07030904040807d07010e4624580db072210d477783828723036c6f18383a7be475c06f438189720dfe00b80fc86670dac1908be507723e02173c0ef058707042e742bb93c2277c4f48cc91ae6267c2d385710d56115416142b98a9e156c36c42a38b2616544ee42938d722d2a09bc0d106d217c4928813684d30cfc1148c64848f25d4664895f1332133424f86b282c70dc454441438d4216e45d7866f0c4e383a04ac0ab012a041c8768082812b2ebc2c881d08113213442781a8805f1efc3dc84b4805b0624850402ba146291a013c72104ad006e0d88cf11b6d00265c68e3d1791001e013882f0036001c2c8800903a647c45a14027800e006c2c8800923e22f6200dc0070d02022400d807f01021efc92d885d26f2215200dc01b17c24ff400d8089220e248200dc089000e1a040168ccf011200b401580070d02006c4928027005e1ea40a182b9141900be0038681004e249404a929f2769009e5ee89ab0285006e044802d0056009c003868100361fd49da4027800e1a04044802d1d9e006c013802b0b2e1a84421860517ba2b445488bd116922e745b09443068620442ce89e713be12e462c8c0b1ae633dc6e7919715ea03ac1178c99123e498ca29401b800e1a043fa801a8057022401686050b22001c3408ecf005e165c0158163212a47749f04163800e1a042cb816316c226ac42c4163805e100c00386811d9e1644302802a805f1f4c00391c5003500b6044800710d200bc03f808124b60ff401641018aee09a204ac013211500be003886910ca022400d802f26de1644003886510d2006c30286810b2e00ae35088430056195c41783431022277c6b98c0b13ce31643508843144229a45518b391682326404a832d065e3ebc11780eb092e498c2de409596820d0c40889e718b22ce44ef8d73154629a464c86a110860f441ee83db24c616fc1958f670e0100ae5e88b9d16c22e2c5688a5115222d2440683d3068627844f389df13d6332446c8eb118b2302c6b98895239a465c197822f045a03ac0748a9d0b7a498c8369259161e00ac28f85211d4500be044800710ca21a400d936f0b2e164400386a1011221a4432801b0d023cd41e8859d005e025432b40d78e4244aa04ad49f0686001c3408f350b3a0f443dc86a11022279c4ef89eb1d62302c6b9889505260cb462580eb043a20bc8718675181e4a547148fbb0e26122c25985bd0e5a49641428afa805f1ee45ce8b6117162b445488b49068620444f089e713be27ac6648eb1181635cc44a8cf7232e373c8e6821d01d6303c389848b096616f43968b13050a41b429e8ffc8037001c3408591220e035c2a0929f159a20dc009800f048e02544a48937005e006c1a185971cda4b744f389df13d631646058d73112a32640b187630ed206cc41d800b05460f441ee810117fa1e3c08a8c9f06650a8e7d7840b0fae2c3a0b1c9e718b2277c6b98c9918163ac44f08cc90686001c35091c702c60f441ee8101038a1e3c4b4912d193e473c2b6416393d622544ef8c0b13c233247dd832d1fae0cbc11680eb01d22ff4831863b182904ee7128322823b157c771408997ae4da42cb811d000e1a040448a6316b5022608e80891ed64fcc2ba8bcb172e2f641a1864917aa058c3b5813a82c72f2c5ea8591170a2e5c5f789eb112a277c60589e718b227846998cc90686100c29c82a305ce1da441c883b0576380c00583dd02c6292215dd1cd065a08bc15d42a397962f541a18f63027504762cb8bd91f3e001c4348bd9023a0a8c5e5874b0b222e145cb800710ca2f5440689eb112a277c60589e718b22784699886916b614e41738f630ed61da441c883b1c06002c0b182ba86672c3c235416381562d6c1d9903502c62bbc59491c306ca34c2173cb97027716445c2880d13d622544ef8d731816279c62c8eb113c233e46648ac7150e291429c91c705ce18f431d883d274a0aec09d81d91fae13ec1ee80e906562a7438142e7a38e2b1c5228841075a0eac15d91cf08b61f942028fae85772b1c5438a4511462924075912285470474003886910ca16445ec8b85148a2a1c5638bd5172e2d6c3a58bef13c233243e180070d0221741e889eb112a47344ef8c0b19f214e435093a503b20a4c07280e905461da431d845b1c06292c7ed42a397de27ac44a8fd713be302c60a88e10cea0a4c07580e5205a06f42084293a3d22804199411d8b222f64003886901124fcc1fd8153170a1a0442e878f16b61d2c5f789e113ce34bc6648cf91d620474003886916b621945ea8ac7148a3d8c5e091df1d2644b48e7829313063c9a149c153000e21a45e292f70a024f941bf81d9072e09fc42086e3061618f4972411d800e1a0430a811c850b0bb41128fd50821055ea0b8dfc81132f640448f9e82772c3c70f8e930fba21048e7863d1932442c1ee868e82071f1442a40898112001c34083f910b102262cb8bd726d22e5c2c8800710ca21a40448b8502061a043c7813b02ae2f9c40889df13c233246778c0b13ce316415d8bd917962b1c5ad8b29241e1b0c70f80b5153a301a0abd39f0416))) (q (q (ReplayFast.packedGroup 6 0x17e4025803e84db00ec1b580cb038e173a093c04b00fa000c2f185ef0bea17e401fc03f01e200fc16f830301de001c7bc93df184a203480a89e113ce28c46648eb108aa16a427791f50c66157c83e87e281e30dac025812704e900fe05080ee804f0dac02582ff004e01aa008c04b06d6004400185e30bde17d42fc803f01df3ec4148880d13c209b466483cb1f8d00fe003939f2659009e1b5804b060615fc55884ef08da00f2001c03b06d6012c0998d7d073e268c05580cf018606ac0e080ef01e2004417e803f004e0a3400180a10701009e01f80f10076268c0e0804b06d604cc067872d004e08dc0098ac4851b0a341c0d21b09e2251c29582ff00d500fe01d804b06d604cc06189a3038203c40088451007d0a363a0828c85fb1744251937681e303bc01d92c30706012c1b5803b0266033c055839f1afa0e04003800301420e4417e806b0ae613d422a80f087230e0c01d804b1afa0dac09980cf0006028413a8ab503be4e921c1c39f00961cb425484f30ae601ac106c20d05fa2ad21c0c0810076268c0e0836b00960e043a08827085210d49ae8a02870300ec4d181ab00960dac09980cf015635f4146c28d1f620a4440689e113be09b46648d7307962dec5be85bb0ae10a465c48bab173646fc1e5865b0d6d03be01d89a30356012c1b58133019e02ac6be865901de3ef4396874101423ec425b826d93c227a4664899f07961ab46e38b8a81e34f7c5188f7881df00ec4d181c100960dac09980c31afa02a400893a900960dac01d89a3038200446be80a901de03c2008c2030c820042078c04b06d600ec09980c3019e00f44f88c9301e21d0405091b481e30f5c56240ef8b3202a634d80070d3d00ee13680a901de03cc078836b00960a4407980f106d6166401d82030c82445c200429187ea372c66d859908364a8c01d40a984da02a41cf83810e82140407787390b1e03cc07880a10e7e0dac02583c700760e0c101848927120f24243864100d2372c8bf83f30d2a0a447d1855d1c1a1e3c1cb8391136611bc5e543c78b3203ba1cfc36b0196071c46b426d81de03cc07880a906d6012c136859907050e4667c83fd17b10e0e01d82030c82372c25384ed0ae60f0c18f426d81de03cc078850106d6012c1c1810f038e09b46e5839b08da00ec101864084db020492b801908da0904136806a870703bc2c783810e720f249c484890e82140407980a101520dac02588d701961334034846d28e6080c3208dcb22fe1a5496a855d222e0a443c781e517ae08741c8880c81df0dac07780cf24bd03be28083810e82028405480db06d6012c077921d03560734146cfb1051a2dec5c48e0916f90a367d8828d17562e6c8df865b1c16020a146d28d101a27a44cf89df1ae6278466491d70106122c5d68dc700a63d6435940a1800e0282077c3810e821ce439f85010152036c1b5804b00fe03bc0e081a511ae02ac065839f0916134c26b84b9089e006414683c71f460e0a1e3c59d0c9d0a360d184cd00d2069403e93230da6531c29b8fb10f0a3014146875f0f1e0f1c1e594b8878f25bc6438a8f12cd0e7e0d184cd01561d0406d839f28e611b4276855f0afa14b429183e0873f068c26681a50e821ce439f80db00320e7c1e384ed0abe36a429683e1a98e3ec41f0880d13c2277c6648d7307962dec0418b7c87970f2c2d443e197122eac5cd80831cde39c21e3c01901b60f246c494c728ea0e5c1dc8424873f15f42768d890da50e0628080a906d6012c1c0807f01e607041eb8dc9073e0064564439f81520dac1c081c111ae032c0798501009601fc90d819d034651cc1e3827309e2083418e844f00d614bc1c7908726d10e0628080a901b60dac025850b11ae0e7c1f281cd1a360e046e584a71f7a156407e801504e609040f38275060610d4211885b07c10e06054839f0a020dac02582f7156a09d410185cd0701142e28080a906d6012c06780c30196043c2859473078e13c425180fc8a17006410183a11432004407e84a715890f1ea39846d078601ac17e83c68a0302a41b5804b0e5a08dc2808dcb09520e7c27980c30a9e350407e45018e5a0dac0258ead015203bc0d181c100ee235c25280cb09e613c429584cd878626840354237846e0bdc13a442d8952044e2b984ee8153044c054833306d60c8420bc3b929850aee2669418815302a4396811306d60aec1938ab50772105c216917326d1133623d8ccc85e320345f042bb81521cb41b5804b1d5a13341dc82f105ee095415d42f18e5a09d411b850107ee06941784501a592023a266c11306d60c8215dd26d1b9603bc8d6807681530dac08980a9064104665f08b8b173a2eec5d6880d0c46196c15d40a98152001c025836b07ca04642f185ef0bea17e406d839707721334212830310ce35fc5588d1107ee01ca266c0070e7e109621284b7901a127e5d5882d17c110964f089df19f235cc1fe8b9d1776020c5d643fd9b8e519a1c8c9e718b21c040a440a986d6044c2f185f50bf2036c054832707720e421f2c73907ad0e4661293df101a277c6b98f8100b502a606d85f90bea178c05481e704220f82054c11906d6012c181873f15622ad40ef83c7078608440f385e3022617d42fc80db00960f8439f857f072202a21f0c0df184a4f7c40689e113be34bc6b985bf00b63d1451c93508153) (ReplayFast.packedGroup 6 0x448c45140a195ea2c4c5dd8b61175a2ddc5ce81b91d12010c07290ee812b0aec3918c95012a43641b480a104d62bd45b0858f17ca30345ce426b8576025405086270b22056e4158bae81431c8c0ad40958e4632540ee82bb0be2175c2f6826b055a0acc88f85ed0be2168c4158b63162a360457b8b7901423dbc0dc80430216233c6058cf71696025419242b395ea2c4c5dd8b6117ca2e745bb922103720d0402180e524923d92156c2bb0bae17b439180390b263f8c76381df055a0ad4794919e84d70aec2f685d700721c8c135881b05ce0c741598a811d8e00647f142e7857609ac40d85b306450b0e5d78ae716a608341a082c284d70e5c391882106321c8c4108335057617b42eb8c9503ba16442c990b504d640845da85d70be2202c1738627175e083416142e795ea2d845f28b9d24423492161cf01171e2b9c5a98b05152e010c92481b91ec90aee0ee8233000e009a148d071299109b6245902117b108ce9c1821b83a645fa0eec72310d6378c1368019233e113c10d87a70e2608ec0ee875e84371c8c4358de304da00646f7886b0e461ebc389823b05ae08cc10d885a84db1c8c4358de3192a337440f85f304da09ae25992cd010209aa136c723204209b4388428d952e2e3a13acb7708ca2f1a136c7af1bdd08de3168b84841b0f7c5a94039846e00e43d7820d0416339c8134237846e1c8c106820b0dea0b146c68019192a207c2688c7d20224b34259826b8f624b9a11bc20d0416409c3bb885f1bdd083611b820d089209b442f86a6841b1c8c01c820d04d509b611b87231bc61144135425595ca2e446218b50846f1c8c162823704aa207c13582750bda17cc1364275a59a12cc119823b03d109b639182c504aa09ac40f8a3d046e17f426884d50e1a08cc11d8d691bdd08ce1198d8684d7467401c425590be4862122c0390f6209aa11bc7230b361602048c0910219083678b87e92255056e40f886b1f61049e8998da7071d04862c8917482331d9471141138c662f9207dcd751d2d03c64ac8d7311ed02862d185f1226e360204ec4f109ea152c6c78588807f18a495f403d8fba1bfc2b2856b088a126a01dc6e30fbe395c14c824525c9009e6e38bad1776188c5c540138d0a4b0a008c72b1041003e0d280a880070dac025803b04da004439682371d5a00f403580030606416455a800f00e2070409680c3004e12947df400f8afe10b43d885331005000e00185ef04da00f4035803b0022012c1b5872d046e17d400980c305ce003c15d85cf095210b41808533007e09d404e83b90caa02843ad93688143012c008872d06d608dc00980c305ce003c3e187bb10ee0cca04ec36b0026030c190403f88560c82009c26d007a01ac008836b00961cb47568237007e10b400984a5013900fe236807b0139004e136803d00d600441b5804b0e5a3ab411b803b085a0274009803f0585027603b89f1236e001c997403f80060484055826d007a01ac02580110e5a13bc297855f0bde17d4666830106d608dc2fc80130b3a1c4438a878f007e0c7412a843708820fdc439403f800617bc2fa8fb1007a00441b5804b0e5a3ab455a8d4b063e0b7c89c83971ec62f543f089d313a225cc67c83cb07fa2e2a01ec0110e5a0832008c01101560dac01d80030bf217d42f785e304da012c1f285cf0356070401e80a1007e079c04e8bc717c22e2c5dd8119101a001c4f4924126aa267c2d286ac813b00f42cf804b06d6004405583e5000617e42fa803b0bde178c13685cf0356070401e80a11f62127c6e3880d13d2267c04e86ad02b6196433783f30772489442c843501e102860508fb1093e20344f4899f01de371c04e86ad02b6196433783f307720e34193885d244a003c3df866a807b00ec1b580110156173c0d580030bde17e42f185f5007a02847f48fb1093e20344f4899f013a03be5c58b9d175a188c514409d9b8e1ab4337882d19d22a3201ec03b06d6004405585cf038209b41cd804b07ca000c2fc803f03ce080c01e827506060bdc00989f113da261c03d8ce11bc1004e23680ef002500f601d836b002202ac2e781c104da0e6c025803d08da027403980ef8942044a04ec0030bf217d401d836b002202ac2e781c1007e095404e80ef04da0e6c21c80f110e60b642bf88030ef237ba077c0030bc617d4078808105b20b5c054885c813b0044055803f04aa00ec1b585cf038209b41cd804b07ca000c2f785f90bc617d420183b9083210bc078808105b202a4762885b1ef24f7c40689e1199241c404e403f80760dac2e7832708562ad2008c03b00960dac00881ab025a030c00185ef0bf2178c2fa803f091603bc07d8f7927be3094406901513c2279c4ef8cc918b233046b985a923ea18cc3528be520fa3e2402d40fb84da0dac181873f1562009c55a80191f7d03be00185ef0bea17e40038fb101de2f845c5880d06520f2a077cfb101de20344f08cc9079603eca4140ef905a2eaa01fc011000617bc2fc85e30bea00fc0038fb101de2e245d58b9b237e196c61a40ef901a27844ef8cc91ae60f2c5bd857116f900fe2f185ef0bea17e47bc93df01be309440689e113be33246b985a90d4a16f2008c0030bc617bc2fa85f90022122c07780071ef24f7c06f8c25101a27844ef8cc91ae616a42de863326a9004609380110102000c2f185ef0bea)) (q (ReplayFast.packedGroup 6 0x156c054465f98e6174227ecae3169e2dfc0dc84fd10f22504003899f16fa009c51446578caa031c0a58321071e060c1b190748cab0da495d46538876110416683068ca34564760464b8d160502324c66f1c5d04860908be48c830a2c37886131c9e484a0f4c1e90e2a3f8c9d986e68c371eac3d6814085571c741558ca487c71e4c1f187dc8c2b220422e8c148c271d642aa875c8c231eec5fa459f8b3e0204144838d05b6173e2cc85970a531d643af85290a19167e2cf85cf063d167e308859f051617322cfc38d0726167c0cf840f02821a543df8cdb103617442a8875e8c233cec1dc83630b9f0a9c19083930b1e05c22e6c59b0b3201da2d9c85510ae3c440d381408b5f16f42e0865b152d0b861768ee30ec20b8201dd2390ece00ea2d6c86122fd16967a9804e8b3f0e4c1c6819f07fd16165a88b5516ba2d3470e8b588b03368c664899922f6509a2bfcb2116a62e848bd8ae68af335142ba83fb07f205022bacd4510b24a4c34b81408ae72cac56d8b2316323b0458d45419aea25cc50f83cb291914f611f8c1281db03b42d388b9017202bc34e453585160e4a298c3f707ea0502296c8651e910cce0f2838d043a0cca218d2d700fa04aa1e3c5950b2601dc23e89ac840308041e3946a832f065c36942b58862050212bc71f04ad085e15a821684af0b5412b452b8f72113c607452381021eec92a44d78a52426c26b452190c645fa285cb7d105a2e2a280c3f1071913e63168b8e89e70fc40a043c580ce01941e280cb262e1e3203dc59f0b3a01da03cc59300ef01dc03d80790281135e3a7871089a7148c3ab44cd839a17d44d1405f8bee017a264cb8d0c5a2eba251c7b110ce3b3c4a285530ca24ad463a44a189523e8224fc5191dc5126e4198835173e001c5c74489975220b45ee448790d2469a237c9e3137d0a96152830688db1f743ef8563134e4c648f98bfc85270a4c368444f8caa1d7a21acad115ea300407083dd065d00d634b8695028100ce0198035066110b639b806288571ce46ab4429a3ba218484a842582821a246674423920a257c70a88b10991106e41a8b688833092c42b855b10b110065768bcd176632c45b743fd8b522df21f2cfbd128d0f863118ff887b3218c84a8cdb02820fdc78642e185c2411c81441578d0e055a045c79501150f5e69b8e9887930ac418443c7854a09c21cfc6231b310e6e336849310110e4677a8704823b047427643838cb6383a119c00704650506996800702822ae21c0c923127a1042199c3d122890ca606681c9025d05064168acc811727a44cf86ab0d5a2784473808b17fa15a446d88f5028213e430543058bb6174213ccdb7142a09e4209430187be0cbc42580db0cb2346476942ff892642cc6a742ad855a2e7217ec5db0956174217bcc5d0e050b9e255844d1589044e0898b8c858709d42d3401d9e3a007497341d183a2001c5b4882d16ed07465bc8b1b169a168c3508ae107b207445b486230cbe45ea15dca8f175900260048bac85673f8490f871485470844377804d09e90a4e0bd81ce84db33ec40641dd956e001c56a40f181e2354a06fc2ed0ad6010c0dc86b313362674481895d1d62385426586fd215900260ee911f03ba002432c876d216a08ca00ec58500d20c12004c82b00120074119858f173d0076004800710be20b45c787fd174d002600e800906d220ac57b8007105a2b9a00ec82b0e46325400e8b63000e02564168b52803b20ac04a872303721ab44cd8d751f663a24245902117b6001c5d3400983ba1dcc004801d1f62037c1498cb90cbe2a3206fc5970ee600740ee94bd0011007600480df0ee643640ee81d30cde0a8c00e826c85272f9432f8bac803b2f6c32f8ba68013037c86c801d00122dec1518b84801300740ee8009172209b60ee90d905462ed2004c723192a00e404a90d90ee6037c00e829316c62e7c47885e115ee002413642938e46325401c81dd012a436400e882b05250a8e39185c720410a4e5dd8b61173a23c42f08af504ea09b60dc888c803b00e406f8723012a007424a8293171609d42d3896f1ae609b42de429381be1dcc148c82b043632e200ec0df0e461dcc0ee8c95003a2bd41488bba803b447c00e882b15ee23cc5c640df83ba3ec493b8a7b009e1c8c1498ead21b2175c3b981dd01be19bc15d86650545037e86c85d724ee1c8c3b98095192a037c156882b16c6383c57b42ad85222bd2149d0d90bae49dc391877303ba3254405859105262ef45b18be5173e050c57b4293983a20c41614291855a2d8204ac1dd012a1c8c66382910bae009c0e994c9004241c2148c0950e46331c01081dd052617c401381d305210a4e3918c9503ba02540108fb105260acc0e9802685670d9c35e804f1d5a0b9c17b82b316c2189c2c88b5285ef2bd43138ae70b3a167c4c942e7973a189c5c782bb8b3a167c50442b3855a20ac15142ad981a2f92149c1dd012a3ec43918021192a0ab4a618be5173e0a4c57b42ad907e2d8a04ac1dd00721c8c64a82bb012a001c3b9885f1dca1ebc956833506d2404405082ad16aa2ba45c882b3130a24a467b8b3d199633f463892e707f6153405442b39c0219643b642ad800e202c31c86370c4e3c0453e8a3517462adc5738b53160a2e3c02181b901ca042c46888d5119e234c697895f181624f4842876f04d7) (ReplayFast.packedGroup 6 0xeec43a8179072e0f442ce865f23561b542c384d5266e139c2fa89ad0e221bd4a00934303ce20ac5f18cdf166101761df82ad026204b42fd84e909b6012c388805c877f20ac5f193b9177a20440898cfa86ef0cd41ba8377040a079410e825904b604bc98486f50bea11541df881127bd0efe4f089df18164d241df8be48cbf3ee40a6877d241a191e29a807a811f05043dd808e8027176c00945c58b721a8432d85c526a114ae530852a8c874bc498743eb87d635b4425461388e201da166c2cd259d173e0e391e08b8f1b5436d86890b0d17160038ba888e7433c2398e9f0ead16b61a589f51abe131a2c0cbdd0b0245022c5c3f3087516065ee8007105a2ea2257c019095e0aca2bcc7291a82321435d452d834e191a25ac0cf22f90ab61568bba82c717c40b14433881e001c6f7410390b2350c08183fb028110c64bf86b0881f3e5c5ec42d785da08a419b82d6861349fc54d42d783f2319c126878f11fe215c60583d1188d045e4e98eb1124610cc08b415785ae08fa08bc975133a16a435980ab2411017e145805e805f0c24207802e80bf07943758612805f0c242f28117005e27bc8c98bb710c2450a017c05f022e0c242f2858f0b3210c40ab8bdd10562f7c3438861190621540178bd482af0c242f2886b0b2e1bec8bf85990a5a1a1c0ab84b5028203cc2e8443196fe2dac5918b55176e2eec583833710560ea47158bbd17621cbc772411780be165c61187d30df60c242f285990862208c17c868710b221540178c3b0572156408b402f8d0e336c017923d022f045c2e844318b2e16b202fc43100be0c222bacb530ae720b45b0405f8b2e15cc02f917e8ae7165c5d2882d17a1153e1e88858897f1a1c42a405f80be1794642868710c2320c3538d45022e48f2218c5971845103e628911110de30921e4c73726110c2606a82f98b2e45fa076c0ed05270ae42a78292839f03b40ccc199247904a60948adf0d9e2b6a094c12906a20d3457e412996320d5c57c40eda47a1a940e740d58b1e165c2cc85cd0cbe04a406a82f901da17740ab8687246a398c125864281db17342cb858f0cbe035417c80ed04c64e3418485c50e090c2640f92071045098e34a8f3881db165c2c785cd0cbe035417c858f0b2e009c1e885cd03b203b4131899b19b603dc9c68a8e85f3217c430884f004e0be44cd89f90ae603dc547826305161d643b08a4b01290be6430885f07a20764076c973004e0be454f8a65143a2c645958adb16422c8c58e8b1b165e19441d580ec85f325cc01382f9105a2b9c6d18b7c85f32bd46d18b8a81ab197c2c7859701aa1a5442c92d510be21843878263804e266c7cb80f797ba2d8457a8bbb1d822dda06ac1290cbe163c2cb859b0b32173425a826310b2217442f886101aa174407b840f057a45dc5478b611d222bd20b0cb4f15be2c6488c8b5281ab1e3c430885f009e206c40b80d50f9605842188fbf03c609dc1e483090eba01a42864161804e08fc0b08b4f15be2c6457e82f906a231f40f38d9882c3009c7b78161097e14de0f381e505162a3a25fc82d0e9504ae5958af915b62c8c06f8b1a81ab205c40d8861004e1e3c42f804f00fa1f047d5812b03ce03545b08f6f02c1035640b870d004e2ca45da84b103a22bbc05d8b5b069a2f5425f80d489632e1c5a78b0115c62d9443880de84c7197c2e685c50d2e050434684b110ae207c4118fab04c60dca258c6870b1e197c2cb86970cb2213401384851f2e2f7457a8b2f177616045c544858b9a4a742e742018f7e1f040a0416197ba2d8457a8b2f17762e2c9298b77017612fa094c4b10aea0804430865f0b1e165c2cd859906e6121438e816118fa171c09445118b3616642e58697109a51ea242c6d9105a494a100c4b10aea21842c785970c9e217c88a858b0cbe013c2cc85cd0e56447463b8235040212142e59097211a3cd463d83090a221e141388537126a01ac9b48147072912c62e68579109e12c411a9096896315e4427869f10c2165c2c788510cbe166c2e6837302c2494c547938d07f612c407b85d08d3f205c2e387108af31ff42bc87328cbf218c34f865f10c6163c2cb85cd0e4e1d242e286970d2a3b740a0833506da42541fa88571f56079c3a58b8515de0e7c594474b95ce2e945be8b69164233fc582474990c621641fb83f50282336c53187338b2e1b4232fc8630b3617348ee910f0bba1a1c83492810cbd1c9e4318727214a00d2393c86310b214c466d8bb48e2f335c48344bf837215ac7608d3d133626744699307097e0432386cb5915da2e945e68b8317662dbc38686231a3e3b0238ad0611cd62c622d2c73710fe1bb41b385a48e1f25cc5c28bb515de2e9c7f98b288e1b2bb45d28bb31fe62c9a384c6590e0b35dc36846e7906a2e9236ccba316d22c145908ae714162df2368cf1516851b063f985fc8d7717848218729095621e442688250ba24b2407983728d6f218c24146a790c21a1c42a87090ba11a9691e806702f63b9a34fd1a71a8a15d434ec3f702811a6e0e685f50db51a4e4498ec08ca306e41a086508ceb3acc8e042b186ce084406b8277056219d2342c5dd19091a067d285cc8ceb08448ca43e587ca251c2e8807f245d19ce2f087351c7612ac84c854f128d19be00c913a8cd7069c05446658e6e378a063c0c70649192e344864a8ab7))))) (q (q (q (ReplayFast.packedGroup 6 0x5be0a3917681bb052406381131f721df43bb80dd10c605bc39a8a670bda11f41b990070dea163c2c980cd03c216dc02c81750a6a0ed4275909b097215643af416f8b1e05ba0bcc56b25c63b8a0b7c7771f72044c063814901ba218c1ef805102de0dfc1f493230b2a164c03b80fd034645da0b7c7771f72044c063814901ba218c1ef85f1019a05ec0bc816f0b6e11dc2ca80770a6a0fa6a098a8f19d50f7e3b0928d084a10041ef83e916990f7e21283df0882196c5d98b0709c22ba2220cb05174a2a84573442592c62d82200ccc507be0b4c4c08d751d62266c1f4840109262a3c60d8441112d0fa65ac860d15bd0f7e5b58b6915c22d34313838281bb052408985490b1e037442c88570cb21e3c3a8855b03420a1c1ca8a8e86ff03342f8812e850f2f445898b9d16ee124c114839081bb163c2a480510292031c089877702ae0a1c06e83f3212a0fdc0a087bf10aa1964662837f17a20efe5898b9d15ea13845bb437f8a920dfa1c5c6210b6d0dfea4f82d31aea266c81b837f16462c843138e2e86ff20bc5a08add24022bea169d4ab0b7e367c0728ae081bb15240288157050e163c0a480c7022604a40508a8f018e1ddc06e87bf10aa154c63c8078850f3ee406680c10be2207c37586e90b2a16dc2c9807700b205d40bd81e50a6a04bc1438e62829305b4151842910c2044c7dc877d0eee10640a481c90bee415402886a50b8e1a1c325868b10a605fc169875f025e0dfc2864149818e05b415183d10852218408991850bba17cc0a4437796a62d5432d8584858b09545478b4917a22eec57a85b507a6505212acafb1626481458241d59ede2b7c1a28afc82ef2e0c2588b7e818f0ab40898fb90efa1ddc3b082c506ee0134063920d02da05dc35b81d50e6a0b342e6807904aa193c01388550cae01dc2268451220213bc40d855f064202ac60d928d0716171432d8b0516fa2d4c8c58ee28717306c355899b071625cc2d48b868717266c4ce89731aea3ac42d494631dc62c02166c20b140a3e949cd823e84ab1df490686030e6a044c7dc85cd00f202a432785570a9a195c30984ee83ab031c156877d241a05dc35b816d06ee0b14089877f0eee07541c78f8310ba1f1c2e680790cb20c84013833504aa0b345768b591766383c5ca42cd859a2e645c88ae51606037c5a842cd8b02387460d425596d62d9c5708e0f169907560ea877d0eee0ab4063816d0b1a48340bb82c502263ee40ab83fb07f22144502814100f2193c32b807708a2114c2ae41d58eee0ab4063816d0efa48340bb86b706ee0b140898fb910ae21541e8815707f60fe432c8a0503aa05042e680790aa6466432780270ebe258c1c58183015615044cd94210802095461a882d1fcd05de3e087bf0ea205041fd838c82db218415183fb07f21092063c377058a0ab47dc877d0eee031c39a86eb2542207440c941b066a0d8c0b685c702f205dc192416d8efa044c20c8aa507be0fa442b88550ebe069c94e40c786ee0b140898fb90eee0efc19a8363018e05b41f4820b0cde0b3494744418c4e15ac7718b0487bf044c3e08751047e0f7c1f4c5cd151e02821efc20b03c905b606383bf06ee0ab416281130d0a05b4151c86110b2215c3e0864a82db0d8c1e88149a3322a3c4b140c7855a031c2f98c84818f0efc1b182c506ee013415681131f721df43bb83b50546092c0a485e10bda3a7406386ef02da13ba0a4c04d243613d42c78455004e05242d3831b97162df49028b36829325bc6058149151e16d2151c7770efa0ab41df8363076a0b141bb804d02263ee4151831b10363ef41ef431b86c6207c2a488570bc2193c2ad8e9d0342066c06383190636060a063c6f508e201dc16680c687bf206c426921b0d2e1212151c2c506ee0134156885925aa217440d87c10ea2486c151823f03ca17321dfc2c506ee0134156877d0eee47e441280630742208437785cd10c201e42fe83b509de114425c8f9913110ed62c4854d131101e62ca807886ef0b14089877f1f721df43bb83e921761954166c397151e4fd2156c11322fd097e9908b8283a71104166843a829b18cc6d1408f895a023a089c01b000e4e0a00dc01b00af16440e9401b80ae3ee40a6801b0d0619fc0a0861700ba4e7a00dc0070036449c2c8801b000e197c02b8fb90ec2097c415811313f2348c9ea425f829a0e5c29a8007055a069c9d2825e855b0e5c1c74113905621040898c1a80bb45dc9758c788037197c3bb80571f722f745dd8be1003616445c5401b95a22a440038be5165e294432c815f00ba0cf440889e113be27a44f58d331982302c4cf88950f320ab4310863106ee0f7c1d28e471ab6407c00d8bfc86ef2b44528837d02be2d841bb829f07690dde597833d140e0c5c05585ce855b1ab4355802d0aca3edc1d2829f1db6283a02ec65915a22a440038be514a2057c19e805d23a220445b08af513c2277c4f48d331982302c4cf83150f3202ac2e786210d5a1aac0168565141d01761a7881113d622544ef8c0b1982278469983df12ae1e648a28d5b081a227c0ed81b12095015e32f8fb9029a001c3be87770ec216442ce805700f614d41458397077606040be81790c3e165c3a782ad077e2d845ce8be126aa0d0c87980db06ee0172156cfb9029a01ec8bb85350302187c284874f000e1ddc2c880570efa) (q (ReplayFast.packedGroup 6 0x279c75889e119922b445488b8b004e022c3654095973a044c5d68bd101fa2f843bb8fb90efa1d840958161012a17ac2fa8b8b101a2e745e88b7715a229444f089e713be332462c8d730736514c22b86070b4d025606d840303922f745688a91012a133458980cb02620cd440989df01d608a47e48c0b065a04d641a8f5c8197036c2668b1317ba032c59783531026279c758817f10622f94434869b0abe15dc3f2853105be359a04ac1c9026a4b040bf809510d249a209acb7709262c4c0288135066a159a0b0cb9d17c205bc2fa816082df3ee40e48b9d17c2044c5d6816f02ee20344ef8d73106216fc5f2865910d23e8c36a857700b214c421d4177866a0dac4098b1313be08a48f3416f973a2f840b0cf2f16ed04ae0e48b9d17a2057c3b08b610256033432685eb0b6e16542c986e908fa01dc5bb849302c2036c1eb8335069e0e845974161819a17ac32685b708aa0724194813100820cd4651412b96c204ac5ee41498c563aac28a860a82572e745e8880d13be35cc33689eb112a302c4f38c591d6227846648b8b0d4203fc5688a9114a20d0c09586cb0f2a22cc0e2889d11be06f40a484fb1ae619b407485bb05ee0014381832b0c0e1034208829b20c505261a18bd1101a277c6b989e7120a2e2c07f8b9d15a229442df8d9f28a616f406d80470bea122c14b8e151626012c87e812f08aa3dca095c67123d503f6089917f01bb1d843bb8fb902be044c063802f01aa014c06e87370efa32144308429054605b42f985f707a2092c2c38a8f165e2e2c5ce8a3315e9037601380dd0912142c07e8a3516422eb45d28ba116a62e3c08b81f51fd627e44fd89fd16d225cc758899f0256387207ecc21105a2cbc0be8b61025203f2095d4930cce196c3318a7d16d222e48168dd882532eb45dd865b173903f67f5903a80a703540178737018e044c7dc815f0eee21fc07e8053004e29445ee8a9115a22cbc5d68b8b17762bd47f98979199222fc44a899922fe0f645b081a3069a09248bd86b3032219742b4902d04f1014e08980d501fa009c017873710fe031c3b0917f07b205240298715025204aa0a4c11301aa142a094c82d022f2d4c9058ae681fb00bc39b81130d0a45fa06ec36d085a45fa06ac02f078e1cdc08987770b1e16542c98ed500ee081437a84550b620ab4642848901aa2f445bb8bbb15ea2e742b5849301ca42c206ac489105a447c5d28b69051a2e3c2b58493216102560e590e8805f044c017917e80674e845f2402f818e044c3bb80d5005e00cc40f886307d100ce01780d502260374063877f0eee1cd41f48863212a3b7416283d9060e19640df841510ae1e3c5478286805f0354089814901ba031c7dc815f0eee1d84017803307b216e439a8027022e160407e8c230b021cd404a8b2716b23fb45258f410d91025607f809503ea27e44fd89fd13fe25cc457892312ba3ac44cf889514e209846558129238e2c6c57f89f505da2b02094d4930ad6376c6ec8ee30d561acc3c9840915f22c145808661119503f60288b2f17a22e2c5898bbb16ee2d8419c80fc822f009c094870d022e2f745898bbb16ee2d8406f8af4822f1c34094802702ee04ac08b858082572c8c5748b5501761b1a08bc12903a215ac04a812b1496482c4fd8eb11f3900ce01780dd0292031c089877f0efa1ddc3b081610e6a05e2017c0d501ba052406381131f72057c3bb8761104a207c19a88630b0200bc08b86f508aa11c40b785a1012e15d414e8023004e00cc5688b2f17a22e2c5d68b1317762e740f585a712de25d46058d731d62483c2b891c7153900ce611803303eb292c029c82d164100ce4fc89730066014c58e403393f63ac44fc892312e6008c019837b0b4e2c040fa8ee3241e471c7db437b93f225cc2d38b7a853b009c28582190ae620b45e88b1304520bb42d382158e2e09320b7c59b0b9a0dec29e411782261dfc7dc87770dde085474e81170f7e129c63c8da909d5045e00a801906f605049c6816e805f1ddc06380d5104a207c43183730b020cd4089814901ba009c3b080ef00323a7463e802f03ce142c08b821996422eb45a9829d1495045e2b98051105a2f445898b7701fb08a4176856b022e3762077c219089a401a06ac0c701de03f42f280d485bb0a2416e437f806a0dde61e814081fb03bc06e8149018e044c3bf8fb90efa1ddc3b080fd02f205864319095060e05820bcc581004e05e40be431b8f1e474a0becbd1175a2eec5ce8ea716ed03f61f485fd10c642540e3836f058a0c1c329843f02fa0fdc360814101fa00543d940ef81ba052406381130efe1df43bb87610e6a17e42f0804d01de218c84a8063060e058416281bf072e105442b87bf1e0a0c6c22a900709de006425c431b804e0c6c2d3897912e624744fc8f71165e40c457a42c590c6425442a88590f7e1a720dfd0952066050474e87b282c3218c8b486b7077640cc2ad40ef81ba17842fc87350226052401380c71f721ddc1b9928d091220840b08e9d200e115426e84d108e201dc0a581bf071e0e541cb875109fa21742d38659199215fc60d8999105a068c07741bf8ec20f444278851037e15743a98393072e13f42d3896f12e6302c4fc88412869058609482c502c105e69438581004e0ddc6118027105a2c14590817916d1068e5dd8b6103722bd20bdcd9f16d1) (ReplayFast.packedGroup 6 0x3702183c7930faa270477443018aa619aa173cec1053a2672169c20b00f10b361ee81ad08210afe1ab8e14855b17b47e9429d86ae010c48284231fee35ba099c5a9015604ca14dc6231d4d04ce1b49167026606ac06d91ff0d650a1e3978c8c850b3c146ab426190c22a6a128c5f1104909265a48221a70607d60038a8e83d70f9c93941d58f220c020e8cd731d79072e232876705d638cc4e88dd8838f178468d804d0e5212ac278858f05cd06fe5478b48831318f4110417f83c61d620bcc64b10b105de37186e103e618520bac4bd0b4d05160a285d70151024604885a882df2eec2b58bdc82c30cfc1424055a8a23df201dc055007502860ea80a082bb168c1e540ef80f203ba0acc5b905a50556003942a829f001c75f41439056050a0a5c63304d905263dc852a826b00641e4412b80324c22064c7b90ead01de0648076823b052c03b4101829e01da062c0c500ed030e061807681f3055403b40a5814a01da051c0a300ed025e04b8076802f005c0ac40df802e03e200ac01502b9032e00a815881370d5c06f408b894e178c2e8403d81fa2f8401e8b6106862f4404580cb02de044c5d68b8b0eee16e45ee8ad115221d8440689e113ce27a46648eb1133e04ac315845b023a058475585a91dc61f943ee8b7708aa2c4c172878f20fa1e4c3c88739026a05d442a887b0d42026c0808485030a222c4ca8678820315dc25384ea813720343158eab07a211540b08b7713be302c4f088e714a2052441a809b1692314c1fc8141065a040421a41758cb21a1c28e8bba826b41f43c7813482571ddc5ee80fd17c22f440658b8b007a20344f38eb10116044c3b0917f02ea1f7c3c7812b07a204d67b388570d0e21ea095c77717ba03f45f08bd113ce3ac43b0803d0fbe1e4c3ca89eb112a277c6058fb916c20d0c5688a9114a2057c208840b02562cbc1d28a7f037504ae3c7808b007a044c5d6812b0b9a04d416641758eee3ee40af811317c22d845ee880d13ce277c8bf8c0b12be2eb45688a9114a20bb417588a7113a05dc3c987d9205a05d432c86611ece05e45dd41758eee2f743ec8b6105da20344f4899f13be302c4f3895f02262eb40ba8bbb0d0e05e47b3417d940a17320bcc3d1030a20d45a483f902820d0c197832d01b6038437e8013008a132c5bb417796c21ddc5ee82ed1626044c5f0880d13ce31645d688350e022d2410e85cd040a304a0bac623117505be089917f0eee2f745f0880d13d2267c4f38eb116c2044c5d68ad1152229447dc815f0ec205bc2ed85e31776009c43d8af5034637ec35986590cc219742b48855205a25320b7c77717ba2f845c5880d13d2267c4f38eb116c2044c5d68ad1152229447dc815f0ec22ddc0b0817502de19643438bbb004e38ba0bac78f0f821efc3ee87df0282158c0c2902c82df2f840898bad0eee2f745bb8161101a27ac44a89e91a56279c7588b6115a22a445288fb902be1d8442a885d10f60f442ef8af506b605bc89687df0ac60bac81681ad081a05d459780bb24e252220baca5115a230544ef8c0b13ce3ac45488761061611b41db416f96c22f8457a835b0eee0f444f5889517ba05d40d68411081a0bb40b741758eee2f743c9879515ea0f444f5889513ce24145b08ad1152229447dc815f17fa40b460a840b0ee235bc0b7c1351625058631584611d5504d61cb89df18162d840898bad0efe1df4095859b0b3201dc102853505161f1c1998325165d04ae41a8b488197163c045403d8116163c3bb80fd17c2022c20185b917ba2f440898bad15a22a447dc815f0efa1d845c580cb1776203401389e113ce27a46648eb118b2267c8bf816107a200f47b386590d5a062409a403d9d56100c5688a9114a21f743ef8565057e00f43568189141e3edc09582e9162500f63ef82bf0fba159433088b312aa00f20b0cbe1101a27a44cf89df1816279c75889e119922e2c08980271f721df40b081c702de2bd20b0c113175a2f845dd87771f721df40b0816f82562c4ca118be082c3100c5ee8a9102be1d8457a816116ee38bc2b58ddb0a8a19848a386b282c3178c0b08b2f1bae036ca1189a3162505861e294231625032e0458113019621a48bf412b9b3a16a459780ab2831047631585171d55032e8bf910f19b626aa045c095173a03f45f0808b15ea044c5d6877717ba2f447dc876105e227844f389df19923ac4605883117ca35cc33683491c0203941eb86590ce217045bb80cb16c221a40958fc9023a0f1c589412b8f1e216c1e89248823b072c4f38eb113c233243b087dd1f92157c58986d70c4201640bf931702a1032e2458af501ca2a440af80cb06622e2c37e86ca819711f41e385e71626013408e4095822604a407e8b9d01162bd46fb82f081172e743bb8bdd01fa2f845e88113175a3ee404a8bbb0252022c20181c7025620345ce8bd115a229444ef8d730ae219b40419453092e036c62e80ca82572eec5688a9114a22e2c0138238819727a44cf89e7120a03342f7847d13ca3a1c09885b71626010419a86211f9209443ec86aa811703f45f08095022604a45dd8777175a2e745ee8bd115a22a445288fb902be1d845b08343102a277c6058d73106215c4336808328a63af424b8297221a465c04580cd0bde11f42db85950b2601640ba853500ed022e5dd8bad13be35cc2b884970cda))) (q (q (ReplayFast.packedGroup 6 0x115e06c872b0f72466c388848b0e26087411a85cd000e115c573882d15e9115e230882d08ae0d045a94461973a2d8409480e506823dea22dc65b1c09115e416911f171e0a347ba85ae882b2eec5d68b6115ea0e0c5ce43f18c763f2a1dbc14f003e43240244031829e007c0188c16866f0cdc307410390ca0edc78887b502050fa608e806a83bb1d841f441559d42080c03c414f95a220b441581dc8227173422884b30aa2298429140e392861ab2039cf811a4245fc071814f1f023484071917f07e204845f1876102262f2490c828b101a37844f381e718b2079410e807318521e3c55687bb0e022f4a039c21d1f0614d4039861d052a31e46ea8bd281c7038c8bf414f82aa14141dd806b082a107c60c814e821304240c3810c88830d7c6a54155a4260552102c0d50de6081403c443f90d24254434843523ba1efc0a0443590ae21541fa864a885345cc16282d585aa14b219cc30b06724202119c591046510962c98076884704845f1441f82a6313a1f8c3f120bd106e74085cc88330ec431c8840882b0fbca37850527b9100666490a287d3203465b87e487bf12744a9846887370064149438790562eb21bbc6f30de2296c23d847105250d1639a8cec86131e3c6a8807885b703941a28f7a857b1c7417342b983720d5c085405780ae4e0a151c0571f010a6619f8412833f067c065421b80f20a2c614853480af015c8bf412197ca0884090821a85271d643ae85550a190a1e1b38f08850b0e5c7ff426b9d3a08ea130c08100fa02a41654255975a2eec4c08d751d62266c77191c11626058c013424b81ca0d04135423786c6018a09bc3690be204dc25a42098e3a12ba0e7c71d0de106663ee87e505320b04441417988fa1cd42f684f509e2152c142416d90aa215c1fc80348207192c1bb40ed846e2e9a06cc43301b22184076810310460dbc6428735194a0a1c0b682a301ba10649c8819881db03b40bc842910c2040c06c8823194a0a1c42a88591876107c15c417982060364076842910c2321439b8735194a1a1c34491dd17962dc45868aef09c240f2076c0d90206321439a8861194a0a1c076816d0546037412593910c96073a076c0d90206321439a8861194a0a1c0bc86870412106c15e80ec8413040c430923482f3218408180d9190a1cdc39a8ca50a1d05663ca879c81b308240ac810310c203643d787c50f8605e40ccc64b028201fc0cc40d982b2040c4308c8504aa216416d82610f6a1fbc06c814084c321840818823190a08240ac82610e8e0db40e7807f0525095612a81588413056410482558c961f04219420982b2040c4308209058a208c5138fd310b250442bb8c3a841308240b684328413218408183df1fa605643c7800704922a3c0facb6117a24224589415990c212fc12a820910c2102408181f5234632144118367000e0c240ac8249000e1d1c5ca8b5915da1c2479b43098df60e6a0fac25510c2040c4118367066a321410491a308120924394830903ea215432c838705462d8458983d307d10e1e12a88610812040c8d18c8510461ca41048309066a07d442a83d10cb20e1c87b8927117a2e747008af4870f2184081882306ce001c1c38b0487d343dc49388bd1f690c2643084091cfd095612a88610206208c642815906120db43a3840107d10c2612a8861020632140ac8409082a1cf4184841b0cb21a1c1248d470936001c41a8f3715cd106e42d824b039d105612a8861020632140ac8409000e1d1c1cd86870e090e6e54785fe84ab0f7c0818c850e76218420482490736001c20a858120ca0954214886108120924003841b151e485c5b0441b800e1d8c1c38bac882b0f7c0818c850e7621844118335081209241cd8f63161a2ca40fc86e3135e24746458bd88813215c42a83f90c9510061fa83f70282192c081857b28223b721cdc00717460e1e219883502da0922081c10302b347c42194103820609242ee849b0206092400386e702b2040c12483e907a217742f485f30bee2184003838701ba1024214939115c22d341cd864b0682248c6bb893d16e61054332840116ed105657f8a6b16ed0e1e1c38aef130a0394494832f07360d147ad8b0c8813124c08182490bba17dc00384090b8220d4146440987d205642ee81030bee10a412483d10be62184003898512520e6c41a8ae6873733dc48a91990cca2c620acc103049217cc2fb800702b22db45df8aeb092636fc4c286d1125233dc2148b5682b317dc2f981030812001c1cd86d11aee19640ac44098206092400386e7000e17dc2f985e90206092486688610d420e6c0ac8659081234bc6ac8a8f106a215455b8b6916fa1e3c7ab44098206092400388610bee17cc1cd81590cb226cc20d8de5193d0e6e4c28929020609242fb80070da220d42148ae719ee2d4a081c16d020617742f985f7073626e445e8b97070e2f2a1cdc5dd02da2e5c08183e907f22184325885502da1e3c1cd85f302da2dc219cc339068a2b6a200cb6916362d948b88ae087d30a8c219438796e23a5c577417990c24a4c0bc410390c2040c1c3864a87bf17cc3a08c8487971ed41bb43c990d617a441443c590be332c131837e876f2194788864b10a90ed63d78c52874b34841d0c007081d0e6e64f8bca86f72fcc2e6436b999205721a9c64b10b50cce43387af09050ca635586ad0a36) (ReplayFast.packedGroup 6 0x5043df805f1756036439b8037223e03743ac912b05162c8403c80850a15017e582917f059e103c5a987d30282143c405834310f6203c350834322fe103c3df8539059e2c144ef8c0b065e0cb406d821d26022e94281858f0026173402f812a82cb27ac44a8fbb0fae0592281c343065a08bc1979149146a2e3c24e80eb092e140a28ace171641143e3df8a3502da21545c786590aa6155c3ab864301fa2e945d58343101e277c6058d73065a0a5c2de4503895a3ada136c503072e09b2281c38f151d1406040807d015113f62a98557029110b61b6842c803b217c638801d0a9a4b9a27dc229188e46cc1e88cbb024113ae1b484ea824711f45338735220216dc1e3812289e31d843ae8f6289d7033c965807889d31eec3af42f3810201f417944e781ca3dd4744437581520504a0b88588247048c0264259806e2f62098c131025e09641ba44dd8f2a224226dce1f05f61bfa26acba102862d4a0bdc17b174913461d3878887ab077c06143c98e7a0d9c1e441999fba1b920a7c14f03310c1e0a783d5060d0ca61ea814f0651092e0a783d5049505661ea814f02b105de0a783d502ed00ee0a7803a8233053c08c44bf829e0f5430a44b9829e0f5483b44b5829e0f544e3427987aa09e217bc14f05ed08e60a783d5047112c60a792e4852f053c14b44af87aa053c34744ad87aa053c9314161829e0f540b0402b87aa053c01544ab829e0f54362449d829e3eba02ac14f00a9126e0a7888289130f540a7902c88930f548284437829e0f546d5442187aa053c774441f829e478a20bc3d5029e442a1f5c3d5029e3242012c14f07aa00921e1c3d5029e1f221d0c3d5029e28ba193c14f07aa448a17dc14f15390be61ea814f12e10b260a7911a854b053c4c5425787aa283a103c3d5029e418a0fbc3d51f6d07861ea888083bf0f5443e41d787aa053c5fe41d387aa053c45941c5829e0f540e241d187aa053c44541c187aa053c454406f87aa053c03741bf829e222208fc14f115504460a788a6821f053c60a40c3829e228a047c3d5029e3d72045c14f18b901a60a78c0080cf06842ad40658ebe154c294401780ce12ac0038695006a1a5c3e282570f164cfc20781d70a521d64281878d00ca005c67482ce80cf005417c80670b1e12ac79a8c0f261a1ff439684210e9a3c3a033c3a105f1016e396808e802b043c00a83b9059d00560e88067021e016c2c7800306c217342cc831f0642082c0f0811f002a070406180cb094e0e4c0a0938307ea21743e086d0802b077c0f0806900ce074c04583f701e6140400a81a88117178c40581f7040e1d140458531037e10da045c5e3094e022c0888ac4840f219c131844883ef12ac38c92c90ba1074e0f0806703ed047e2e681e1023e074c0fbc1f70a024e0a0fbc0cb07264e0a0e9c695006a1a5c17d81d3109a1214207411f8b9617342cc85e31016070408f80cb158a0e4c9c18695006a0bec1fa87450a224a4a0e8c05b06c2173418f8207217506fe8ea885c821f165c02d40c38bc61744087832080b7120c02d81d1000e000c1b083c3037e0b3c433800706c20ee467483f3064e22940e080170196030c19041bf902227a44cf8007004e0fac0fb81bf07720fcc1c682a5086e06ac3568c22854b0b2415241f7800e04a49438007004e105c70180ab03ee092220bcb7d0cb62dfa1f5c37d059d0f0e0038361039a21a416783278772162a0fbc3b90641074600383610bde033c3008323229e0f0c23c85b700b2149c843840e80b745fc2c8917f064e120c001836101fe122420b8f7707aa053c25d8403102227a44cf89df1ae6302c66089e1199234bc185849d275e33bc4158c1d29864d54589805b0c6218d40e883eb01d212b405f85ab202e107c0e28a0f129625a445186b108d607dc776856e883f107c29c8f25028206ac24d44ad87aa053c46088c5038a238c839449d9bba380a244c07317c90c9e8bf9383039a12742fa84ad0006120c2c88489078612bc0a085770da618841b08227064e02ac7018f78864f0c9c09882a726460e4a257c3c3083e4e0a256c49d06c207342fa84890786126c9c1449d8cfe1a0c0a0849d17b22f944198b4907720fbc144838c893b20ac039449b87de0e34164843689070d1c24144898afa1914369448380062c4c0018483000e20ac58a4483905a2c12224c7e702810f5654883d508922a521bdc4ab0e5a0dea238c85710aa4e4401a446d8f52336c298885688af0ee4531909d00690aa6614828b05511126003882d14f90f564158a9085f70fd443383d485eb16f45c742cf84922a3c41a8bac846b20b437f8ba484330a2c1418101028e140c0354113a1362a0a01bc03708ae0dc439587b90e2608d43888a77022500de22b872b0f720dc43b9858105f6466c38982350b9a058c00380d9004e1c442458a77006e2124113909b01921d840f781e7055e20b410c42af8b022e745b0812916ee05bc12a85bc83df1bd42248c7c806f001c01387b90e22122c23092870f721c442458007006e2dfc5be8b650cb6225a01bc7b90e2608d410e87110916001c23686591f9e3cd41e883fb0282088c157875f070a02949d881ef0b4e25bc4ba89731816257c4fc82f5006e0b3c1d4916483df07bc232865b16d111b62de8c2f1aea07bc4cd8e2f105a2da2230c027173a04a45c58275185d)) (q (ReplayFast.packedGroup 6 0xd9c51a85f1102e2b9c02781b90d2612ac16f8d2f157a09da008c06316fa1af45b4836719e600444118f17171e2e942f48125975a00bc5d18ba117520bfc09084930ec6225c6f38db880c700bc5d1806315ce02e45d08135104e2da40978b2104ce3c5c7248ba5024a2ea2097c12f16a60e1c090802f1746018c5738135104e2da42328bad04d62e3c2d3896f1ae620bc1248ba702f6298a135c12f16a60e1c09083d9086504be0318ae7026a209c5b48bad005e2e8c13585e5230204ba135cbad07520e1c090802f1746018c5738135104e2da42328b8f0b4e25bc4b98d7313f245944178ba9174e0e740bdc0370cb205ea09ac1351752089e42f83ca826b2eb405c8ba100c62b9c0178ba30ec648a493f8b68824b3bc45c740b981b20f2a031cbad024a2c841b3802f174604d45b487411a3617cc2f08ba1171e0a8c031802116a62ea410a8ba511e61d8c0dc8a350cce02e44cd89d313f21acc26e916522aa0eb40fb40b98cc6199c3b180ff146a26a44b98d75136a1b8437192790b52117c05780b900aa16bc0f8923105f508561518179806e2e9a09ac125164204d45d4802122fd04d60178aa7174504be5538ba8824b02ec0178ba3025e2da4764813516a62eb44b989f9005e2e8c09283a90e7a45945d44135805e2e8c05d812f16d23b244ba8c4d043e2ea47668bac825f2eb43a080bb0b5204964bc8973123a27e407e821f25f22d4a07ec02f17462ea43b1882b149604845a9836d00c500be19c802f013b14845a94085934e126a017c3391016452409080d910be0214590802f16d21cd467180fd009a0494780847d0139049619c91490242217c07e8085164200bc5b48ce3009a1cd406c8125103604bc22a809c825f28d419c914902422eb406c8ba110be2ea40428b21005e2da46718ae701fa2c140138b7d0b4e0d5c17681b912f2332444a89991ffe44941668a150d660eac0fb4125a292048406c8ba1010a2c840178b6916fa009c39a8ba7024a33240ae85a7059e02ac22a86f106420f047dc4125805e2da439a8e39171e452409080d9174202145908ce315ce0ce401380fd160a0d5c42f8ba905da06e45d68a35127626647ff91250d6637c41d58a1503ed03f60428b21005e2da467187352292048419c885f0806346c1b382110d7a397c13984e30de900be0428b21097600bc275804f01fa1bb407e8ba5010a2c8401784eb15ce2c1427081178b1e2e3a07ed149024203645d08085164200bc2758ae70976013c19c885f1752100c38e82b1160a010c14e88d5057203be2c7828c805f12ec0428b2106724524090885f175203645d08403004e0354582802f15ce026c15e8ba4805f0ce48a4812110be2ea42018085164212ec06a8b0505da03640138ba1174e01445be856b01de1c7440b8ba5005e03f49e686f703ce08a419f821504520cfc09940fd88060ce48a4812110be021459084bb01aa2ea458280d917422e9c077871d005e2e943ab878f012503be19c91490242217c5d48085164212ec06c802717422e9c5be88f1171e031c3788455279a169c0648975293a2e92063c369018e1dfc3be84d70f723ae4113844e81ab04d4108828704e6013c0928e84810b452409080d917422eb421980d516fa03bc39b803701fa0212077c339229204845d6840301b22e8406a8b7d022e10cc167830b10be2c1417080ef16d217e41bb802f0af21ee4130826b1d7103be58282e1229204845d6840301b22e8406a8b7d022e0c2c25d812f0bca3a74077412f867245240908bad075203545be80d9004e2c141a58ba120a602ac42f8ba905da15ac0bc81ab097601441708403022e10cc09780db0612255c0f386f318fa07bc017801905650c2648c891312363ac4605899f0bb20c6c19742e186960ce48a4812110be2ea41768bad080603645d080d516fa045c01383a90e6a205c40c8b690ad605e40d591670156414a0bcd0c70d6503568a481210866081406a8178840b1cdc01b820482f32b9c19c91490242217c5d480d917422eb4582804d144a05e449e893f16d2240c4ae8eb10ad60b8206ac4330672452409082cf10be2ea406c8ba11daa2c14238871d0e6a2e9406a8b690612024a238c0790b26190414580d509ae13a43dc852886370c6c717442994b63a92139c2110e6e0d9c158827286730ce41e5c38702410e761248ccb07962152014c341254a00a449c43919cf22e3a1bacf0116f90ce65d3839101fa2e9406c8ba106722d4c5d6837508e20d1466d87c10f522da401a837f175221642c7824907a2009c1ce865108510e4638e82d585aa3b3a1bacb8f01b22e8419c8b53175a2e941c88d7710aa21645d487bf06ea0fec124839d0d7210a65298ae71eaa2c121c8c0fd174a2e3c06c8ba106722d4c5d6865906021e3c3d48ba907222da4249856b0cd2301c17682eb132e2564804867c87232e3c5d0833916a6152482a8b7d11e62b9a180c85706021d5a19ccf5b160a148c06c833916d210a45d2852b174e00bc1ec8b8f092608a41c892bd0eae154c05443918cb21e3c1c8452b8a460b145d344298a461c742148ba685ab0b548b943398a463d6c2a49055068a1cd45738b8f046e2c8419c8b7d01b22eb40138977188a0e8c32c8a630491148e0ad8bac8a1f13845c745038cee367a095cb0507a245fc167840f175a0fcc1fd83f916a6) (ReplayFast.packedGroup 6 0x19c1674009859e2e9c8bf807700122ea40088b05005e2e8c1be86b70f720be45d240b7858a218c11b836327f2019c2f6874722e60fdc27e8144813b154c0a44077a2fe2e9c00480d917522e840088b05005e2d4c17682cf013a2b9c03b8a2514ba4354590839707a20e3c1c68f83054e0c94212817080ef00245d4802f17461d8c8bf80d900222c1449e893b135225cc8948cf90dc62c840f3807716fa009c42094cf0b5101de0048ba900222c145a982ed22fe03645d0802f17461d8c49f8eb11bb22da4771855f1be61e3c49e89a90dc211548948b21127633e46ba809d009a0b3c5d3880b1e0201dc276884109161a8c2de8116813b027449e8011160a2d4c0048ba9005e2e8c3b1917f01b202744e98ee317420bb46ec8b69016e1aa441e8298813b02740048ba9005e2e8c3b18011160a26a489486e31642079c1b48bec813b00245d48011160a2d4c176802f174645fc06c8ba116fa009c069809d16d1034e3b18dd908ca38cc4e8409da2fe036401380b712e6027205bcb5300122ea40178ba30ec645fc06c8ba100222c1451a89f914962c8424a8449174902768bf80d9004e00245d4802f17461d8c0088b05135244a43718b2103ce0da419180ab07f901de2c983970dc6079c19280d100ee086c0cf8f8280cf0d8c43180d919d2298c22b80670d6d00265d38011160a0024590806316a60d2c0178ba303f22eb48bf885f0f5235dc41782491e2216cc2a692e71c2e1c8c4898ba5181613ea031cbad22fe2e9c4a2822080132eb48bf885f01b200bc5d18009174a018c11b873b16d2027457380c11c922df40138b8f186e0e9432c82c4813b45fc03182370e762da40048ba500222c14287917f00c6217c2368ba680c72d4c05b8249013a1cec5b48009174a2eb48bf885f01b22e840088b0500c609f457384931c922e3a05bc09d0e762da40048ba522fe217c0088b0506fa3c441ce8659006a0e4204ec009174a2eb48bf885f01b22e840088b05101628f440f8ae700c609241ce83c50cb22e3c1c888f306e9018e6f680d28023018c008802701b20a445d6406380c60f2c04e8ae71c221cf45d4802f1746058c5d2837102862eb43b180b71b72045a05bc09d15ce384439e8ba9005e2e8c30c8bad0ec6004431c863710c62d4c1b881430ad6058c5d28243146a1e543c980b70b1e2e3c24980fb0cce071424488991bb2011486240fb8ad6124c3588c31099606c402280b9913a074a05bc02f17461d8c51a899b133a35d47588dd90912163c5c786671b3d0276031809d0b062da407d8ba5016e0d9c78b8cf317522e3c2b580b9024203f4092878f1ca22eb442a8659025e2d4c0dc8502825f0fcc11041259b722ea207ec02f17461d8c5d640b7805e2c845d1809d0b062da407d8ba500c600441218a3501fa2ea42b5858f171e1ffc09289a5139e244c467895924720f9c7578459025e02b405b80c300f207640ef412f867628ac18b81b50dbe053a092c1b90ad60cec07f8a970ffe26944cb8939119e48e41f390790d6228546e1810b0cce00c207ec0fb174a0cec0178ba3013a160c5b4806301fe004439e821f175a40445a986370c722e3c14681b90ffe0cdc4d289971272233c1ed83dd0ede41e4018810a81f70274031872b1a0640445a98125171d027608b802f174602745908367028603f45d28063002228d45d686370c72056c431802116a62ea40dc80fb0ad61d8c4cd89d320f237644ed848881fb08545d6409d81fa2e942c78b8f00c60274092cc0d02f2048207ec0630b1e2e3c008802f1746089c5d480b90242218c5d68b530c6e18e41d4834d03722e3c07f8a35051a0cdc1ed83dd01fa24f44e9841305d612240fb879321d503f64d488d31aea48e40858c41006102e603182ff02860db46068b5280c702e45d0401180c62df40088b2101fa160c30c8b6915ce04bc5d481350e562e940928ba101b217a42c7812110462e3c3c8836d193e083462d412580c62df407e858316d204d43958ba5025e163c5c786a1024904d60318b7d01fa160c5b4812f1752186457380111642404440f8821171e17a41b68ba116a6303476081211336248c07d8915174a0f448b98ba6825f018c5be80fd0c322b9c39e821f175a404440f8b53171e17a426a8ba10d720e7432c8e0e81fb089c5d680fd1742036415140fd80c62df40088b21026a2e9439580fd13fa267c5d486a1025e2d4c1b68863028633d4324412f8d4204d40978ba4826b2ea40178ba30ec60044590806316fa202c51a882b024203644318ba116a60ea452589f913f627fc67c89a9115e26d475888952472345437084dd03e604d45b48f010286364419a8ae7246643fc68980b7097e0f741f181d6826b2ea40178ba31056048406c8ba1146a04d408b414390162da47808f4e826b1d8c2558dd3193e06c40db804f821e0562008c06316fa163c008806316fa0d9c5c7804f0e7a0f24436885f175a09445d08b5302862b9a027c0b9171e2eb4008804f16a6218c151404f9752013c5d28011025f100c0bc8878809f018c5be86bd16d22e842b5801106ce00bc5d18a3509260bfc0908863175a2d4c3b188971786199c0ac804f104a04bc5738137019e0994742412f8ec606e434984ab05d634bc67c8dd322ca0eb4087404f805e2e8c008806316fa1af45b482ff02422eb43b1886316a6)))) (q (q (q (ReplayFast.packedGroup 6 0x1e4c48088ff120a4d5c6978d33190e302c49f8e4b12ae0c5c38183311b6e1d941d3844501320152021cb610492465c1e9838080832bd45898b6105da2f445e38e3103ea09a44dd8b4917722254142859e805300743a08b1300422d8419f873b17ba0bb43948bd104521cd45e380d917762064020804325622bd40d1804f0f8200a401a854e809f2d8442b816d07a20e048cb404396262f745b082ed17a22cbc5dc8ceb04d21e3c0b64041903200743a08b1300422d8439d872917a21cd45e38bdd000e002406c803906d20b5c5974039973a04a45898b61067e08a45dd8a51006f2bd40d184151d1210c43148519130226142b289051252131c1254021803a1d04589872917a208a406c8bbb000e002443183d902522e740108edd1af60dbc2738af4804300743a08b130e522f4411485f905b62bd200ec0d900722e740038129006e217c020801d0042010c5e89453287220844c28e8d06e224a43c78e532869010e12c801d808200dc42f801d00861db467e8773135610744eb4043807200dc42f8bd110420dbc1df401d8082036401c8007025200dc00e8bd128a6260462c8039162650e46e6401d81b21ebc3b685010039010606c8b7700722e740038129006e1cf43918b131cf22f4201cc0371ae200dc42f800702da0b3a01bc04100722f1c01b8bdd16ee03645dd816f000e002402181a3009e024c00380d916ee05bc02080370072010c0d1804f0012181c07b899b12e60b0c028409387c201462c7850a809f2eec09485031739010e00382cf081e036443183d907e604a45ce8e511d1d00de5e8804f16ee010401c804317b22f44027804100722f1c5ee80d9000e00dc267858f0251010e57a80d91776001c004886317b21ee40218981234e215401a8e891739010e01b8b1300862f745e380d902de24144af84cb0916303c10e8051016e0afc5b0405196262cbc5dc8351049d013e5bb80410072036457a816f000e009c5c582c304ea25d44af9029018d01065ee8b7701b22eec003804116c2218c060836f004e2e2c0278bd11c262f1c161897512be37ac5ec848b058a1ee48b986b7013a26aa027c007001201045b080c117162ddc06c8bbb10c62f74628829b173901065ee8b7701b22eec0038a5101362f4402080271716013c0288bc7058636540e58cc90eca26641834051809e1e3c5ec809b17a22ddc06c8bbb17ba001c004804117160a6c5ce85e5004e05bc06a8053162601443ac875705da0cfc11493cd0dee079c52d824d0e2e04ca027c09b17a22ddc06c8bbb17ba001c0208b8b004e05bc0278b77178e0b0c13a8d95039625d43b28eb10bb2091a027cb7701b2013c5dd404180822f62027c0d501262c4a020c58f16ee2f7404d8bd101b22eec201816f000e00240948b9d2872140c47b81b7036225f44c08d751a5e3ac44af8c5913363abc265862508aa010409b8b2f009e035404a86f71626296c76585d8809f2f445288bc712ce48e4027409b81b22f742018b7702de001c04d8163014217c45898051178e04dc5978bb917b21ee423980f11dc61d84064875901fa163c06640fd8f72001c29381130e32078c03c40cd8b6e01e42c980cd03c60a04035871909fe12ca078cbdd0696274c4818d752322087438c848b0b1e04a42de8b9c8137026c063c2591625026e5bb80d917762e2c003802717ba05bc121809b0d56196406382c304ea25d4758895f1dc617642628bd90ec21e3c2458c0f1e6a05fc78740c796ee03640b78bbb17ba001c0138b8b01361aac32c824301fa2f6204dc99b133a25cc75885a705863b8c22a8761039d00e65ee80d516262ddc06c8bbb000e2bd401c8b6101361c74050802705cd026e06c8bbb16ee2f74003800917a2026c07880270b1e2e7201ccaf517ba03545898b7701b22eec0038009018e2cbc01c8116818f03645dd8b7715ea03545898bdd000e0024063811797a203c45ce83d917b1031e06a8b1306a2218c06c8bbb000e002438e80a117160aac1048c7d03ce0e7a050c0d516262ddc06c816f00721c745dd80070012163c5ce81e9200a11540508af520523a2c4ac40a18e3a163c06a803903d2401423b82f3043a03645dd8b77173a001c004812916262f740b78b2f14a203041288b61066a1ad417686f30ec23764157825513a6276424680831206267c074824d213e189425c40398e3a035406c8007046e00e4275858f014100e601c8bdd0e3a08dc5b080d516262ddc06c8bbb000e002401382e715ea0da44788825173a19d43c784331fc203f406385c917f2073a06ac42d022e04940908b2f00720352090c737024221fc57a842d16c204941a080070012045c5c580d91776009c7f980bb19920e7c829899903ce0e6407b81ef16920ed412241258e6e048443f8af5022e2e2c06c8007004e10b45b08bbb001216945978ff312f2332448e899901ee0f1445082488243001c08b8b7701b22eec013812904b2514c4be8d751992266c7178bdd0042217c7aa8150822f08145ec4091869a090c25d80d91776001c0048027171645ec05d8ff30cba198404889790092225444c8a15038903f638e87b913e63f8475c884921361d5c953823a81bb037437940fb8e023a4c7ee40bd816a02f41ea40d386c21faa03bc10f0841019e08f8910805f00244068baa802310248bf4009975a45fc03b80091642) (ReplayFast.packedGroup 6 0x37cc7718e15105614fc86b805480030fc414f81bf118e12c400080bf107a16a2078cd2f00122eac19e834906862c845738b53002a36845b440c78686031c01240ed93be35cc4f38eb120da4964791912c81cf00245d583430b460844191831f01560e5c70185ab009e11546668ba481bb20bc5d640d98df600e4502807881ab10fc5d340cd9746001c5e440c781d60cbc0c990f281830f1c2c8917f0e3e021c20740bb834a065a05cc1f70d6502de1318f1106fd0286582800716290276087882d1469024e049862f0c5a28b40874093946a2df431d810e809f20e40048bab101e20bc59d89e71d6213744f5889513be35cc62c8b7d0c7a18ec51a818d10563e5c8bf8093012a026c0878fd71d260bac1e8879308263e940e284ad11be06f470085cd009d026e37d815903ae1f7429d8234812b27ac44a89df18160f74016840c812728d43c787b90f821efc12f81410dfe06143ee87df0a761222008d17f1f2e21943d48010812300245d58b7d017633242d483551a6620f418a404f89f22dea00fc05306b20bb440789eb112a008c4f38eb1003e20e46f94023875a059a00fc359101e279c758802305da241400f83dd009d008e3b4849e803f007c0118252809f0b1c1e88359101e27ac44a89e7120a3ac4176818d105a015c0e081d1038a23944b680c30ed60eac771882b082615b425a81bd0452013a02bc0270a8a1e4c3cb854304be132475b80ed1e6a1a1c5c7405584521e92029c359101e27ac44a82ed107a102a028c1bd0825013e1ae902e809b0d0c4f08d33062a27ac44a89df1816227c6eb8d130222026485440438f8200d2020c06f122100fe1458f8304fe0e6a01cc23d047e055c16c8fa4806f04041c740299716009c624402183a225b200ec057000e03645dd801d00a200dc01c8129173a00fc0108feb085a2bd47078b608043001c06c801d00a200dc01c803f17a20084589802910c610546718bd9012a0dda01fc621004e17b409140398b1e00dc00e834510c62d8442f8bdd0bc2014406c80391b22169457a81a301222cba01cc037003a014401080070072338c5ec805306ed00e601b801d068a218c5b0885f17ba2c4c176805117a208a406c80211c720cd42f081a3009a0dcc02183e5094e172c01b8051003a0d1442f80210b9a082c9c680dd09ca217201bc01d01b2001c01c885f0ff64ab4694803715e900e600e80d9000e010457a80390bc217b401bc129006e2e7201cc04115ea2f7401f8021003a001c00480d9103e2094431833516c2068c01c8cc7165e02442c781a316c22bd45dd8a5102522e7420a8e890c5210c44c287d9112a09e201cc0510042207c4318b61104a010457a8bd1178e2f745ec801d01b22eec00380091626013401c837304520f9402a848b0b3e1c0c1cb922b137501060288021003a0364020403f80a2008400e80d9007e2bd4020c5f924fe207c412886306d2013a01fcbdd007e03fc06c8bd907b2068c028801d177601045b080211c720d9c597858f012100fe5e3805117a203645dd8007001204a45ce8e8901ca25f44c089851aea34bc7588c59117e266c8128e31007e024c01bc027006e2e2a049cb1301fe2f1c00e84bb01b2160c35e8863165e1c540d19239076e042a028c01d00a2008493f8bd9010f001c3dc87130e2212a4252852905a2021a028c05110c62d8442f8bdd0042007406c8bbb000e002457a81a30126026c0948b9d013a1af42f68a7b1626013419a87871d1210c44c2855f117e225427a8a2b254a3ffc23c847d01560f441cb83bd27d1027606c801d0042014442f80930136218c00380270829026e0e38e3923da19ca049c05110c603640d18af516c2217c5ee801d165e024c2f0858f012215e2049caf5173a2f643dc8b2f004203645dd800700121c4c388821d0916116a028c01d01b2001c1569043004e2e2c0948b9d00a200dc57a4051a07e007201bc02101b22eec0038009070631145b08237165d00a60038021003a0364114881f104217842fc833502522e749558af480432f6400e874116261ca45e882290e762f7439a8bc701b22eec003800914a200845b0833f00a204a45ce8037000e00240288b9d01b204a4014801d0e822c4c0108b61067e1cec5ee82ed0e522f441148735178e2eec528804f01261e4c3ca809d0e06125c04d893d1272240c6ba91911426079c0f6889911360c8c0f081c50156039c09f88ac813700743948bd10e762f7406c8bbb0e6a1d04589802116c2001c0288129173a013c04987950f26026c02a80ff00520cfc1768229097634b46db83d1038a3e9444c8a81008e02ac0678e1517160dac480409d867e26e44dd88bd121222545098db70171024e19f82ed1c6226e44dd89b5117a242444a89d3142634b46db80928137001c0288b9d01b204a400e874116261cec5ee802116c20bb43948bd117761e3c3e087bf1c6205044dc89bb136a061445e8909112a274c5098d2d01271f8c44c83db0aca0712028c029003a1d04589873b17ba00845b082ed0e522f4439a8bc701b22eec003804f00aa163c028802717161e3c7188fad04d226cc36f81e7199204ea02acb61067e08a41248ef7232d014600385cd00320a2c7d28c790a521d640ab84ff14be4e040f2404f96262d8419f8bdd05da2f441148bc7177629445978bb919d609a48c8837d0b5a)) (q (ReplayFast.packedGroup 6 0x28c5a98343101e279c62c8e31160a028c5a98bad00020f1c5d1410d80122eac5a98343101e277c6058cc1041a1e446688ed3065e07542dd8b8e8183028c5a98b7d01822e8c5d68001002300445d441099ae643042498c070b861e4c17b40ff870e2ebc325810901fe2eb44178b3b041e2e9a084c1090a460fe41674109834e028c32583fe81ff45245d7864b0f822e9a07ed0f1052503ee0088bac81ef0a241418219028213fc28383e881df14bc26940c38006030a06ac3ef09e5033e5c78e0115cd028e06a917e80db21a424391dd086a1f0c0a04057837e2392001c009175603bc02b800316fa00245d5834902aa2b9a001c2cf00ae00245d580f700062e8c5fb806c800700245d580a300ae033c07b800917560d0c0018b5316d207341dc9459101a23e45d440f7801203bc5d540cf80122eac06780ef868e2c12069c3b9151d033e00480571756033c5d1834316a62fdc547400380122eac1a1834916a6000c57340cf80122eac1a18ba10012033c5be8bab101a2784664802700ae0c2c5a980ef02963784719829f01a503be02b83350ec62ea41818a8f22fe0ee41f988670871033e004805717560d0c1a48b5315ce180416740a78ad61d8c8758dd905820bba051c34915cd01b61a18b5280af00245d5833d1641008e07482fa800300245d58343146a1d8c02b802d0002203c6268eb118b2001411689e113be1b843718e1f0e0633e460581f1065a0f740ac8115005e459402783e70046168c25e8468805f0eb4202810f0a2e1f92011c76300122eac02b8eb11dc62c143f28c4d0dc6395c0118b2103ce00bc4ef8c0b06860cc41968405009e3a840774057801229045d540238ec60d3c0f98dde800300245d5876317de2784697802d0dc6279c7588c5907c63d0c4ef8c0b19f20d0c51a80231dc61f94175805707ce45945258405164207f4000832f11d62b9c07081c480af1d8c5f789e11a5e1b8c4f38f4318b23ac467c834300da20f404a809b00ae0f32036c76322ca292c1d684b0804700245d5876317de2784697802d0dc6279c7588c5907c61b847a189df181633e41a18a350a2e008c8b2915514960eb4258810f188e0f740eb40238ec600245d58bef13c234bc01686e10a2e1b8c4f38f4313d6225462c8eb1068620f404a809b11da24ac02b80fb009e1f642d1841300461aa431f405797de279c758876318b20f8c4ef8c0b13c234bc1a192390d8605ac012402d80122eac5f789e71d62278467c8d2f146a0d0c3b1802d1d261f7c87582e50dc61b8402b851716420ea43618a4b012a10dc0b581f70549015e3e9800917561d8c4178b3b174a2fbc4f38eb1005a1f7c02b82e51d26029c4ef8c0b13c234bc1a184030dc63e5c8bf87b901ed015e0048bab17de277c60589e11a5e0d0c2018e57014646cc1e88baf174e1ee4067402d80122eac5f789df1816279c75889e119f234bc1a18763005a14fc3f2806d03b2028c1e8840522ca01e402b406d80122eac5f789e71d621d8c016853f0fca0bac51a882f0f2e2ebc5d3806d0f1e029c5d289df1816278467c8d2f16760d0c20187d30dc61b8407b8b2107521b0c525843702d60f9c152804d0d420f4443d917281ef0c2c0fe88eb11d208c419683d1019f217479e9173051202be325887a814f00245d58bef13ce3ac43b18df31dc614fc016c009175620ac01640a39cae0cb2016cbef13d622544ef8c0b13ce3ac44f08d2f06861d8c8e387a5096a273401683dd11fa104419682ed1cae08c2000c1e70012100c1cb800116fa0554726403180122eac6f081e701460ea459083ab075a2e840048bab072e28d440689e113ce27a46978cc91d6231647a18d2b133e0f8c0188b7d004e3b34233800108be16a40878ae7015e226c0eb835b074206ba018ca35063e0c9419a80ab019e2b9c0dc810d020e03840fb803107ce1aca051c82b175e00245d5839716a6028c590880d262a27844ef81e7053e332460580a701a62a34573800917562d4c1a4844119d20c94582915d23b21e3c7348c530519034e51a8b7d004e119c41785a902d2107a053c1e7072e00040698b7c814700245d58de110562ebc5a983a316760fcc0048bab174226345be8463160a0ebc1d88397146a0c34188880f13c2279c4f489eb1d6231647a18d2b133e0f8c07b8ba71f0603f43f28dd90a2e07dc5b483b70222061441e894f04da11a422180a7023a028c8de810915cd03f6697846305de126c3ec890d121e0f9c0e2817704da04e445a818703221aba07bc7df2186126a078c76301560c44187880f13c234bc67c86e1108211541c540ad81e21f8c37f853b03ad02661728009175634744ef8c0b13ce31640f38a3501ee026405880ad07ae2b9c5b482ed160a0b7c4ef8c0b13ce31644f08d2f00122eac51a87010dfe087424c89e30e722e8c04a8327091204644de912c81ef1c0437f81db241e0bea078c7e30fbe0a8428d810e8023004454740c3801220445d540bf80120d0c5d5405580122eac5f88009175618ec02a8b21069e292c408851f1d5101560048bab068620bc59d917f00122eac40889e1199218ec70180ab1086144c90683f108360332023c63b069e3a8c408851f1d762782000c0ff06160a7c0048bab146a1d8c40689e113ce33244668eb1120a2da41f8801501e22d4c1d680c3021e271444d80470002) (ReplayFast.packedGroup 6 0x3ac44f08d3319f2100c5d0804f00a6015c02884190c720ec43ed805f9eda323a02bc3af1b79014e2b490bc80a3000c51a8084809f00045d087df215a1d843b18b6908562e8a018c37d160a00245d58003101e277c605840304520cb4198818f011e476200bc0631752005c167401f80621b8200bc3b9175a00245d580031022277c6b989e11a5e2e9c0008ba1003e2df401380171c063af40558b8f064a106c0f38d151745005e1dc8017174a2eb40048bab000620444f4899f13ce24140008ba1146a2df40138e0301560c9419081e706c20d7c5738b05031208a41268ca105c60ba408280b8802f2e9c00b8ba90f4e45fc3c5886709464af455c4017a2fe000401c8027175a00245d58003102227a44cf89df1ae6302c5d38ba1002e013c10e8e551e6a19640678e2f002a2da2027cbad00122eac001881113c2332401c8b7d00022e8400b815d01562e3c5d387b901a6277c6b98c0f0e26122c75b91d70b5e196406d801506c23cd476785fb258e109c8074017800200e40138ba7175a00245d58003102227a44cf89df18162e8400b8b691c5e196479a83f71caa0fd410e8611028100e65d3801f80f245fc01c801f174a00245d58bad00062044023c9df181627846998bad000600245d583d1059e0fcc5a99423065a2c1410e8c1303ce080c28a403980122eac0238ba3003e2e945d68003101e279c62c89e11a5e00e48bf885d0f1e1ea43808ba9043a14dc68a4047859e00640048bab1f0645dc1cb81731f7203f423f80fb0dee174c5904039857600be7c19177034205cc065401fa2fe0aec3dc8019000200247d28c7905160fcc9c680650eb2350c11187f110f500467d28ba6800300245d580a316a6007c59080dd1676148c017834f101e278469980ff00222b9c2ef8bad2466385c5d380ab03ce000442e820101e6070c0988c130b99000600f8b2101462d4c0048bab069e039440780dd1676148c5d6800117460ea44f5889507a20fe41fd900100bd004600f8b2100122eac0518b53002229645d6401f8576007c02380a316a603945d38039005e2eb4000817d1745007e5d38bad005e011c58280e50022168c07f80a316a600245d5801f00022e8c2e68a050516013c17e9099264e4ba2027c0a316a600245d58047160a0d640728011101e279c482821d1c2a0bb42d18b690cde3aac38584c303ba1d62023c0a316a603945d6811700122eac0088bad0422011c5b48739105e2cec5f5845508f63dcc9f44047842200245d58011175a011c3b086f708aa06ca023c009175603945d68003101e279c7588047174a20bc02b804f00a60142027c01100122eac0728bad0006203c4f08047174a279c7588c5919921f7404880a316a600440728bad0006168c41e804e812305d411a40558c7a0eb44204053967600bc3c78ba70efa35442e6405180122eac0518b5301ca00445d68003101e20bc59d802f00aa08444f48d2b048628d49f4921101560d9457383b300a2122402940578ac61e4c3ee405380122eac0728bad0006203c4178b3b005e279c75887df0f1e103c095868080a306b40708106808f00bc00885a306f62da45d680471746333406b85330b321202023c0e500122eac00888f9101900be5d6802f00122eac00880a316a603942d186a1146a000c40889e113be27ac6648c0b112a47347eb8051164206ec023809125ea015c6fc405180122eac00880e50006028c5a98b8f102245fc42189eb112a277c6b989e7120a27846648001174600bc3508051160a0bb402990010b520e5c5d380ab064a079c126821d045208945d28c0f0f72114424592950b823adc29c8191095901460048bab0022039400180a316a62e3c40889df181627846648001174600bc073836518962b9a017c0e501462d4c5d6811700122eac5c780a316a602fc40889df1ae601441ed802e80a3063c0c985be805f00bc5d680e501321f4c00480a310ea210c0088bab16a62e3c05f881113d622544ef8d730b461a8451a88390c7603b40eb81c5095a237c700863d0912024c1d58050805f026407287d30012028c43a8bad00222eac5a980bf1022279c62c8eb113c233e41e880ff146a3a8c5d38f35174a03043b0884101360eac01740c1975a039404c87d30012028c43a8bab16a6004405f881113c233e47518455174e030459080ff07a23cd45d289e7120a1bdc0f38211231e2c12060ca4b24d6361204cc3d101fe026442c8bae8133028c1064011975a00445d680a316a603445908b7d017e00245d5880f13c22e9c00089eb112a277c6058d33070e2ebc07f858f171e02645d28f3500f20f440ec828e813300245d580c116d2028c5a980d116422eb41d480bf101e02544f08d33246633544ef8c0b13ce316475883870d4228d40848707095a158c3c980990fc503460688ba3175a004405180d916a503465be82cf081e044c7dc83c101a20434192411396fa03ec08686f7064a11fc23b80d101f904361698b7c81f7483423f82d30ded02fe05180bf16a503660008bac81832df40608ba501b2039607d8ba881b3028c2f3810d175e044c15d80091756028c5a98343101e1e3c5d3858f171e1e543c989eb112a03fc350885d07a2045407580e5038a237c5d6800102ca2e8c0de83c701b24bd4590411780022e8a08ac9df181600245d580a31dfa2d4a089c0091756))) (q (q (ReplayFast.packedGroup 6 0xbe017803916f900be022802f02810116547917f1f2e00c614483f91e7900be29c802f171e00145a980011742000c0048bab102227a44cf8df113be302c3e9802d174a00345908f9710561c1c03789cb0f463f24582803117461ddc6b54031838a25a40eb800516a600045d0800300122eac40889e9133e278467c8cc9189245547e680e3036e0272017c00300122eac408802d174a45fc7cb869525aa011c2e6402da2fe3e5c547800516a600040048bab0f7200e45be802717de2784664802f005a05b4242803110f500b60178009175645fc0028b53000200e45be8bef13c233240138f970f721bec54782611d3a05040188ba910f600b476782d517461c8415a40318b4e11542508b6918922e8c38d90aa805f00245d5917f000a2d4c0008ba100722df45f789e9133e277c6b989e11992009c7cb87b9151e314c1fd807522e6196443d86ab05ea122c0ba8fa116d10036000800d002300e4013400d80122eac0018001174200145a9881113d2267c4ef8c0b13ce31644f08cf90752337c8bf8f97105628d4525876105420034017803116d201140268ab90022196404a804f174a3cd406483d10aa2451410e8c0e809f1c1c0e0806f1322272c33d8c9f0f461da41834011801a00145a98009175600045d080031022278467c8a4b0ec200bc0188b69008a0ea466f82a11a660c544f4899f13be302c4158a35201242fc1948e3f07861c1c008404d801a00145a98009175600045d080031022278467c8a4b0ec200bc0188b69008a0ea4699831513d2267c4ef8d73199245fc547882b18a62e3c0268659201242fc35585bd1b3e05d4008404da2fe2a3c6298b8f07f606144ef8c0b13ce31647cb882b000600145a9800100123cd442d8ba510f61c1c3e9806f0d22327a022c0091756000c0008ba1102227a44cf917f151e14e42b081410d56314c3318b8e801b00145a983a9000600245d580011742337c40889e119f2292c15089eb112a27a44cf89e718b234cc8bf8f970f1e1ee43d48201174a2ea40c28763001608d4380800d09b20714475822903fd00c60028b530752000c0048bab00022e8466f881113c233e452582a10ec234cc18a89eb112a277c6058cc922fe2a3c51a802f00620f441fd92f509a2102c6898ab90362269c8a290670a72003410381c51fc900c60028b5300122eac00080031022278467c8a4b0ec200bc8bf8f9700622e3c01a807480633e5c0028b5300122eac0008ba1000620444f08cf9149612ec1d48cdf054234cc18a89e9133e277c6b9803122fd010635585bd0a760ca2018c07510ae196443d86ab0b7a1f4c28d8378805f3e5c8dc8a8e802300245d58001174200145a9834f1022278469987611a462e9c1d480dd16762ebc51a8ba50f72032450b84f71c2e013404a82a107a20f6c08f810f00ea215c0eb89cb0cb200d443d8561171e1f4c247879f0a8d00165d38bad000a2e94008882f167645fc00bc3f31e6900465d38005174a005c8a48bad00122eac0018011175e1a5c408882f1676277c6b98b8f034e068403e865922ee1ee475a930e802f005c5908bad0012000406189e1105e2cec4f4899f13be35cc6058cf91a5e2e8c00881850cb2000c0028ba517562e8451a9149175e1a5c1998b8f175228443b184191bbe1b840f9851d202e12ba008d17f000a2e9400880350f8a0fd434a851110ad00460048001175a000c0028ba51756005c5908403174228d434c85010ab602a440885570aa627844f38cf9105e3ac459d833307e62ea40178ba3002228443b1824308322e9c02d8a8316d2144c03380a6805f155c0028ba5261e00bc5d34011800a2e941f980110476303c5d34005800a2eb200fc49b01590016546917f000a2ea44a2840e800b002400080031756005c59084031742203c4f089e713d23324758899f003e2df40138401000a15a402986ab0d661e4c3ca818b029a095a002c009175600045d080171642007c5be80410006203c4f08cc9004e10044f38c59120a277c1be8a35000a047c582890b006216a42d38311147609ec45b9237017900c651a8009175600045d080410006203c4f08401021e332461c89e9133e279c62c8d330df601840a58313006212e4222823480830ebc3b5814a800b00245d580171642000c000880f13c22e8400f8b7d174e26345d1917f07e6009c66485a70b520534121840113d2267c4f38c5912be3ac469986fb080628d4088889d11de011400280bd03fe110c2228313046a0e5c1c7838d0f1e3e0c07b811d1f721d5a002c111129e043c002822b08d6126c24890ad08423762018c7930841007e00b8b2100122eac0018001101e278467c89e9133e00c4121804f00a21e543c989e71d62100c5d08057075e20ec41e801f1746017c2b487e50d661aac177818b0081017e1218001174228d424d8dd9078e2da200fc00300122eac000880f13c234bc00f4057802e2c840048bab0006000440789e119f227a44cf80310486013c02885a313be35cc4f38eb11a6634bc2018ba1146a323c1898057108218dc0a7856b0d462da41e38ba324721b8407881110baa253c4478b8e80af1e4c0048bab0006000440789e9133e2e8451a87690ed620e403b4051801200040018bab1742106431c83b10faa017a027c031048600245d580171642000c000880f13d2267c4ef8c0b13ce) (ReplayFast.packedGroup 6 0x122c2ab8571015222f40a389e919d20042009c009000e45fc000882d001600f43bb801b059e004c0b68c5310f61a1c16592df261d004e0048007000220b45ce917f059e002c3bb803d1f722f845b0834302be006c0188009000220b45f0880f13d622544ef8d7318162d848bf8581059e009498783d107f6122c109832f189605042b8821d01d614e498081611625002e0048007000220b45f0800b0b022f1c3b082cf006600fc00981410072008419a833d06922cbc57a860109060ee421e850a804300240038001105a2f84407800913c234bc3708007000220b45f086e313d2267c4ef8d73181633244f38185173a2944167917f00422f440368017183604a40d085710106405c28e80ed19d203a4597802b03e607ec1ef909f095d00860048c591d62100c000882d173a2f84528883522923d0c1f181c112660fb4196832f1896508c01780db00422bd458984cd16ed00e600980070071004e00387610016004c52f82cf051230a41c6403f80361732019c7610016001c009917f010200cc01a885c806700243b08007000220b45f08bc7245a00243b08007000220b45f08bc7059e00fc3718c4d13ce203c1a1833d06922d845978af50c020054019403f81021d840058007002645fc01f804110d20d4a020c0090806001c000882d173a020403f8be10b022f1c00d8a51059e45fc60d8129101a279c4ef89e91d6231646b9899f1d1215c475e80830a3a2bd4245804117a2005c38882b504861cb45bb816f213e053a020c009173a2f8452892312872008c00a81f3165d00fe003808100731d84005801322fe00960048857015e2172009c009000e00044168be10b022f1c00d82cf22fe45241e883f907f60fcc0a08b610a720d0c5f78ddf042627844f389df03b634bc7588c0b0dc2471c19780db00262e74075802500de12d447d91df0461004e0048001105a0b3c8bf816d10f6163c009803384ea142a012c00917c2508c589834317de277c605832f01b6377c4f588950ee2279c75891c713c234bc370821314a2312c20b80eb005e2bd4221845f08ba07145bb8b8b004a23ac0628fdd13ca0e9c94c402f902627844ef8d2f18161b8422c849c801700243bd8779000e0004416801b17c20b3c8bf800b02060ccc60d8b61068600bc58988c922c61be4810848b195a08740038001105a45fc6058d73065a15c41e88b9d13863cd2017c009000e000441682cf22fe0ccc5b08779178e1d845f082431cb61f3c10b89e1241a3934697850b0dc209d439280868017001c000882d178e2f440058009000e00044168be10fa60b3c8bf9149125e2d841a18bef07b60f744ef8d73005e3c8468685430f4607444e6402f800e0b3c8bf83d10206306c000882d043a0cac017801d81062e72005c009000e00044168be117a213040af876100362944167917f003a24bc5b0834317de084c4f089e713be27ac117822d1a5e31646058d73112a1b8c370832f0ee200cc1fc83fb028214e42e68b9d01d603a40054033800e0b3c8bf8103004200be05b885d0fee0b7401a4021800220b45ce8129202e29445ce8c99011500760048007000220b45f082cf22fe08744a2821316c1006e0048007000220b4167917f17c23e941f98b61068631e400c828b0a5215441e88d51003600f44db8c0e80370024003917f059e0fcc000882d17c22d841a183d10ec22f1c5f789e113be34bc60586e3065a079c10e8c12800f001c9c1801d02a6167407c828b00361d7c79e8d511856142406a83fe8037007400393830b3a03e4010801b0c3a484a010c007270600740a9861b005e167407c828b0c3a13c4010402f80124f7a010c6050042001c9c1801d02a6186c2c0859d01f200bc415880d13ce378462c81e718263eac10e80711a920a545e8402f8c0a00840039383003a054c30d85810b2e16443c7859d01f22f940398b8d173e2d8c40691df262a27844f389df0142079c6978cf91d62302c77081eb00aa3a4c29c80c6805b00241784021978e20ac066401d800e4e0c323801d000e4e0c016882b005e00cc0039383005a20ac017839700f645dc1e88020805f001c039402d800e00bc00e9383005a00ce1e082a900f500be00e800727060eec2828c7900f500b61cb8007006601ec010c00727060a2c010401d800e4e0c00e85050a121d541ca839307a203541cb920d004300244d8800700f600b45f08b2f00422042016c009136220ac2118b6316622fbc010c9df19be302c60f401d800e4e0c00e861f00f60a2c3ae80590a690076003938300ba01ea008ccb3101d00360448200801712fc0eb4003a2ee3e0c0b98002801308cc000882d003900160c083ce8007023401f4001975a00b45d28a8f22fe3e5c0018009175600045d0800516a628d4008800d0f1e1ea41008ba910f60fec407885913c2279c4ef89e913d61964021860319f23ac462c8d73133e22545c7839710823a4c0058040801b00440168ba5151e0034590917f1f2e000c0048bab00022e840028b53005e061462983fb171e01d442b88110cb2180c43d89df13d248343e98c0b1ae6267c2898d9f0b7a1aac24c856f0e0e0082008c001002100be0168ba522fe2a3c0018009175600045d0800516a628d40178ba910f6203c0b6885710aa277c4f489eb171e0f4432c8c0b133e22546f886ad0d563f5c0db870703ed)) (q (ReplayFast.packedGroup 6 0x110c4078d0d13be08b41178c0b065e001420183bb07720fb42898b2f126200340f040058012001c000882d22fe002c5f0802d059e08041fd8013034a4c9c141819d072e00549068b2f000a049c64780750b320024009800722fe002c3d487b90dba1d0c1008001105a037c01085f5016a02ec5c584df0b6d005600d8012801b203c6868c8f19aa279c11780b103f63ac462c801e8007002400b802d072e001c000882d22fe002c3dc8bd117c20b3c10083fb0f1e000c1dd83b9165e33544078d0d03ce279c10e8c1318b2259c00a8859085e00341c491610201000e004802d000e45fc00587a90f721b743a184bb004a00044168bd117c21604167820107f606143c78a5116c2203c6868ed313c2279c7588c59002a01d400186a106164834289801d060a2e7200ecd2f045e08b400e80230932125c0e881c512a225b4475856d0fba526c08c8199027a11a4059809e802b001c000882d22fe002c3dc8bd100862e7424b8014800700241cb8007000220b48bf800b0f722f445f087a9005a2cbc64782cf04020fec001880f13ce31644f08d330f1e343411786dd0e8a1d0c0c28a5100ea00bc26d85cd173900be05590ff016a2bd45c581c313c900b600382cf000220b4015c00900562f82012c00722fe002c000882d0f721e3c245896718b2279c0164017800e45fc167800b04020fec00b80251f0600da012c009000e0b3c000882d17c20094015c343067a2d841dc8b2e804b0e5c00b8007059e45fc0058201004a04041c480298012001c8bf800b000220b43dc8bd10f1e2f8440991d91a1a2784589821d1a6607940f38203004f0c4c5974025800e0b3c8bf800b04020fec8bb80970b9a00860048007000220b48bf800b0f722f445f087a90b0208040c2878f14a20082009c009000e0b3c000882d22fe002c3dc8bd117c21ea42c08201030a1e3c5289327033a0a2c009809701ea00865ce881313ce316400ed23109b5005e0048007000220b45f082cf0032114c3ae943b00220e24009801701b6203c4ef8d730042306c2e6801c804300240038001105a2f848bf800b0f722f443c787a9059e08048ec8b130f82006412086dd23ba389c00d920d126a11bc1378271023652b200dc009000e0004416917f00161ee45e88be10f1e203c4f38c5912ce277c6b98d0d003229442e68b9d001e182414b40178886001c8bf82cf001608041fd8599002a06a400481ab088600540038001105a2e748bf800b0f722f445f082cf04020fec0c2878f14a220d48a491d9101e34344f389df13d208bc62c8c0b1a56136c4b38c9f01d2126419781c1038a24cc44c83ed0092100c085807503862bd200ac009000e00044168b9d22fe002c3dc8bd117c21e3c528865910263a3468689df0932022c6fa4013800e0004416917f059e00240108be08023002436e8007000220b48bf800b0f722f44167820107f62f841c78139028e06542cc806b00222cbc007833506860d245b08af50876453c00a886928721182007c0090a26001c000882d173a110c8bf800b0f5216043dc8bd1040206143c78be114a2003c24c85930a16004c68689e113ce277c4f5822f011601a46978eb1181635cc2df832f116a02cc01d82c8802300240038001105a2e74221917f00161ee45e88201030a1e3c5f08a51067a003c24c85930a16004c68689eb0116101c034400f8012001c000882d22fe002c3dc8be10f1e32bc4b3400b8016003c2298756801f002c3ab8009000e45fc1678017005600044168c2d006a2e745f0864b183619640088bc7003629442a98e4f0a1a02a400780ef07f6066c01789e113be33246b98571091600a45e8945311ee125c7008af500622c4c02584ed09de17bc39f850b004e16040128403047100c61a383ea805300042b8848b185a1c446078e0104762bd412d872d04ba2ddc09680c5005100be0048007096d00ae003800b00360b3c3ac80f70ead00861a1833d16c233a45974017800e005c42e917e802f0024003800b0eae0b3c3ac828922fe0fec0a08001105a2f841f98b610686154429c83d1003613dc0088bc714a217345ce801313c2277c605832d065e08740758c0f17a21c1c20b822d004601e4223845f0a15004e0048001105a20445f0401180361734003917f0022217400480070036002c3ab82cf0eb20a240098001105a005c1c283d10a4a112c07e8e4f0aa211545b08be1068603dc9878079014a2f4428593cd284620447518b1313c2188401387391992060c89581c928d9005e004800700161d5c1678759051245fc00b83fb0282154429c83d1000220b45ce801316c2006c27b8be114a21bc4987807917a2142c406942313c2277c5898c0b0e72105c5bb94392535005e003917f10ba0046004800722fe0b3c0058759051200d432587570aa602a41fd8e4f001e306c32c8001105a004c5b0801b01ee2f841c7839700222cbc1e086bf0dee084418e831901f6009c6fd8301004a2bd439886cc80230024000882d17c22d841a780108027001c167800b0eb20a248bf8017006a004a00bc00722fe0b3c1f9885c802700240038001105a2f84167917f00161d6400d875701ee33a45978289067a192c2a980a91c9e180c1cb801198aa337a005c00722fe0004416800b007a0b3c009801700da306c7dc801b00221734130401180122f8401a930f173a) (ReplayFast.packedGroup 4 0x86600240028007000220b48bf800b0f720b3c10083fb00062f1c01e8bd10f1e2f84007800d071e0e340a3828300d611d437b8211122d003600480050032001c000882d22fe002c3dc82cf04020fec0018bc7007a2f445f0878f0b9a113437b86f108521ce4006400f8012001c000882d000a45fc00587b9059e000c5e3803d17a22f843c783970056113437b81e71026516c4f08b131a660844013400da8723a52002c00722fe002c167820107f600148bb85cd0012001c000882d173a0b3c8bf800b04020fec0029177012e0e3c3dc8bd117c206143c78a51005632bc38086ff1c3e08bc17d4005800e0b3c8bf800b04020404004800722fe002c3df82cf000220b43dc820107f6000c5e3803d2426393c7c1839717c21bdc0f3820b12d5000e0038001105a45fc00582cf04020fec0018751071a0e541cb802b000a00a40804005800e0b3c000882d22fe002c10083fb00061d441c6839500561ea436e8a5f056e01ac09c8599001d000e00382cf22fe002c10083fb00063e0c01b8003000e45fc00582cf04020fec1c682830021000e004800722fe002c3d487b90dba005c3a28243000220b45e88be10b020b3c10081850f1e294441a9149072e00b400180db0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h52 h53 h58 h59 h61 h64 h91 h105 h122 h123 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2907,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z872,Z3880,Z872,Z872⟩,(R Z1586 u91 91),Z2273⟩,⟨⟨(R u71 Z313 71),Z3319,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1037,Z3964,Z1037,Z1037⟩,Z1741,Z2411⟩,⟨⟨Z528,Z3509,Z528,Z528⟩,⟨Z1204,Z4037,Z1204,Z1204⟩,Z1883,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R u70 Z679 70),Z3721,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u61 Z1443 61),Z4116,(R u61 Z1443 61),(R u61 Z1443 61)⟩,Z2051,Z2791⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3100 u122 122) u123 123),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z900 27),Z3911,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1620,Z2329⟩,⟨⟨(R u65 Z396 65),Z3359,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1076 6),Z3984,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1773,Z2435⟩,⟨⟨Z566,Z3574,Z566,Z566⟩,⟨(R (R Z1318 u89 89) u122 122),Z4054,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1925 6),Z2677⟩,⟨⟨(R u71 Z727 71),Z3763,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1487,Z4132,Z1487,Z1487⟩,(R u105 Z2112 105),(R Z2829 u53 53)⟩⟩,⟨⟨⟨Z141,(R (R Z3184 u58 58) u64 64),Z141,Z141⟩,⟨(R Z950 u91 91),Z3927,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1639,Z2353⟩,⟨⟨Z443,Z3412,Z443,Z443⟩,⟨(R u7 Z1120 7),Z4002,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1806,Z2469⟩,⟨⟨(R Z601 u5 5),Z3618,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u27 Z1381 27),Z4084,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u7 Z1976 7),Z2693⟩,⟨⟨Z771,Z3816,Z771,Z771⟩,⟨Z1513,(R Z4148 u53 53),Z1513,Z1513⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2847⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3296,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z990,Z3944,Z990,Z990⟩,Z1704,Z2386⟩,⟨⟨(R u27 Z480 27),Z3470,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1168,Z4020,Z1168,Z1168⟩,Z1839,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨(R u6 Z635 6),Z3658,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1413,(R Z4100 u126 126),Z1413,Z1413⟩,Z2016,Z2753⟩,⟨⟨(R u65 Z824 65),Z3859,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1543,(R Z4165 u126 126),Z1543,Z1543⟩,Z2257,(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2911,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z878,Z3896,Z878,Z878⟩,Z1595,(R u61 Z2292 61)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3327,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1045,(R Z3970 u53 53),Z1045,Z1045⟩,Z1745,Z2416⟩,⟨⟨(R Z551 u44 44),Z3515,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1213,Z4041,Z1213,Z1213⟩,Z1892,Z2626⟩,⟨⟨(R u7 Z694 7),Z3743,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1462,Z4120,Z1462,Z1462⟩,Z2061,(R Z2803 u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3104 u122 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z907 27),Z3915,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1626,Z2333⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3376,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u70 Z1091 70),Z3990,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1778,Z2450⟩,⟨⟨Z570,Z3579,Z570,Z570⟩,⟨(R u27 Z1330 27),(R Z4058 u53 53),(R u27 Z1330 27),(R u27 Z1330 27)⟩,(R u70 Z1941 70),Z2681⟩,⟨⟨Z735,Z3778,Z735,Z735⟩,⟨Z1494,Z4136,Z1494,Z1494⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2834⟩⟩,⟨⟨⟨Z164,Z3231,Z164,Z164⟩,⟨Z957,Z3931,Z957,Z957⟩,(R u65 Z1670 65),Z2360⟩,⟨⟨Z457,Z3424,Z457,Z457⟩,⟨(R u71 Z1139 71),(R Z4006 u53 53),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1823 u44 44) u52 52),Z2477⟩,⟨⟨Z610,Z3629,Z610,Z610⟩,⟨(R u27 Z1385 27),(R Z4088 u126 126),(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u71 Z1988 71),Z2697⟩,⟨⟨Z778,Z3823,Z778,Z778⟩,⟨(R Z1530 u126 126),Z4152,(R Z1530 u126 126),(R Z1530 u126 126)⟩,Z2201,Z2854⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3300,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z996,Z3951,Z996,Z996⟩,Z1715,Z2390⟩,⟨⟨(R u27 Z490 27),Z3486,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1176,Z4024,Z1176,Z1176⟩,Z1845,Z2579⟩,⟨⟨(R u6 Z650 6),Z3689,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1417,Z4104,Z1417,Z1417⟩,Z2025,Z2767⟩,⟨⟨Z846,Z3863,Z846,Z846⟩,(R u27 Z1547 27),Z2261,Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z886,Z3901,Z886,Z886⟩,(R Z1612 u64 64),(R u105 Z2307 105)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3335,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1054 u69 69),(R Z3975 u126 126),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1752,Z2422⟩,⟨⟨Z555,Z3550,Z555,Z555⟩,⟨Z1286,Z4045,Z1286,Z1286⟩,(R Z1904 u69 69),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z704 7),Z3754,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1478 u125 125),Z4124,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u121 (R u105 Z2096 105) 121),Z2811⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u61 (R u57 Z3117 57) 61),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z921,Z3919,Z921,Z921⟩,Z1630,Z2340⟩,⟨⟨Z427,Z3384,Z427,Z427⟩,⟨(R u70 Z1099 70),Z3994,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1789,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z576,Z3608,Z576,Z576⟩,⟨(R (R u27 (R Z1346 u25 25) 27) u59 59),Z4062,(R (R u27 (R Z1346 u25 25) 27) u59 59),(R (R u27 (R Z1346 u25 25) 27) u59 59)⟩,(R u70 Z1949 70),Z2685⟩,⟨⟨Z749,Z3784,Z749,Z749⟩,⟨Z1500,Z4140,Z1500,Z1500⟩,(R u105 Z2145 105),Z2838⟩⟩,⟨⟨⟨Z190,Z3247,Z190,Z190⟩,⟨(R Z976 u52 52),(R Z3935 u126 126),(R Z976 u52 52),(R Z976 u52 52)⟩,(R u105 (R u65 Z1681 65) 105),(R Z2378 u126 126)⟩,⟨⟨Z466,Z3433,Z466,Z466⟩,⟨(R u71 Z1148 71),(R Z4011 u126 126),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1827,Z2482⟩,⟨⟨Z619,Z3641,Z619,Z619⟩,⟨Z1389,Z4092,Z1389,Z1389⟩,(R u71 Z1997 71),Z2730⟩,⟨⟨Z787,Z3827,Z787,Z787⟩,⟨Z1534,(R Z4156 u126 126),Z1534,Z1534⟩,(R Z2221 u123 123),Z2858⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3310,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1000,Z3955,Z1000,Z1000⟩,Z1722,Z2395⟩,⟨⟨Z504,Z3495,Z504,Z504⟩,⟨Z1186,Z4028,Z1186,Z1186⟩,Z1849,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u70 Z664 70),Z3708,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1421,(R Z4108 u53 53),Z1421,Z1421⟩,Z2035,(R Z2776 u53 53)⟩,⟨⟨Z852,Z3868,Z852,Z852⟩,Z1563,Z2265,Z2896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3096,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z896,Z3905,Z896,Z896⟩,Z1616,(R u105 Z2315 105)⟩,⟨⟨(R u1 Z370 1),Z3351,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),Z3979,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1763,Z2429⟩,⟨⟨Z560,Z3568,Z560,Z560⟩,⟨Z1306,Z4050,Z1306,Z1306⟩,(R u6 Z1920 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z720 71),Z3759,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1482,Z4128,Z1482,Z1482⟩,(R u121 (R u105 Z2104 105) 121),Z2815⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u61 Z3166 61),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z937,Z3923,Z937,Z937⟩,Z1635,Z2345⟩,⟨⟨Z434,Z3390,Z434,Z434⟩,⟨Z1105,Z3998,Z1105,Z1105⟩,Z1798,Z2465⟩,⟨⟨Z580,Z3614,Z580,Z580⟩,⟨(R u27 Z1377 27),Z4080,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z1958,Z2689⟩,⟨⟨Z758,Z3791,Z758,Z758⟩,⟨Z1508,Z4144,Z1508,Z1508⟩,Z2170,Z2843⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3260 u123 123) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z985,Z3940,Z985,Z985⟩,Z1696,Z2382⟩,⟨⟨Z472,Z3439,Z472,Z472⟩,⟨(R u71 Z1155 71),Z4015,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1833,Z2486⟩,⟨⟨(R Z628 u69 69),Z3652,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1393,Z4096,Z1393,Z1393⟩,(R u71 Z2003 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z792,Z3831,Z792,Z792⟩,⟨Z1538,(R (R Z4160 u53 53) u126 126),Z1538,Z1538⟩,Z2253,Z2869⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3314 u126 126),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1004,Z3959,Z1004,Z1004⟩,Z1730,Z2407⟩,⟨⟨(R Z524 u91 91),Z3501,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1196,Z4032,Z1196,Z1196⟩,(R (R Z1875 u5 5) u53 53),(R Z2593 u122 122)⟩,⟨⟨(R u70 Z673 70),Z3715,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1425 u91 91),Z4112,(R Z1425 u91 91),(R Z1425 u91 91)⟩,Z2043,Z2782⟩,⟨⟨Z860,Z3876,Z860,Z860⟩,Z1575,Z2269,Z2901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2908,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,Z3881,Z873,Z873⟩,Z1587,Z2275⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3320,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1039,Z3966,Z1039,Z1039⟩,Z1742,Z2412⟩,⟨⟨Z532,Z3510,Z532,Z532⟩,⟨Z1207,Z4038,Z1207,Z1207⟩,Z1884,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨Z682,Z3722,Z682,Z682⟩,⟨(R Z1449 u25 25),Z4117,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2054,Z2792⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3101 u122 122) u123 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z902,Z3912,Z902,Z902⟩,Z1621,Z2330⟩,⟨⟨(R u65 Z399 65),Z3372,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1077 6),Z3987,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1774,Z2437⟩,⟨⟨Z567,Z3575,Z567,Z567⟩,⟨(R (R Z1319 u89 89) u122 122),Z4055,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1935 70),Z2678⟩,⟨⟨(R u71 Z729 71),Z3764,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1488,Z4133,Z1488,Z1488⟩,Z2117,(R Z2830 u53 53)⟩⟩,⟨⟨⟨Z161,Z3211,Z161,Z161⟩,⟨Z951,Z3928,Z951,Z951⟩,Z1640,Z2356⟩,⟨⟨Z450,Z3413,Z450,Z450⟩,⟨(R u7 Z1127 7),Z4003,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1812,Z2470⟩,⟨⟨(R Z602 u5 5),Z3619,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u27 Z1382 27),(R Z4085 u53 53),(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u7 Z1977 7),Z2694⟩,⟨⟨Z772,Z3817,Z772,Z772⟩,⟨Z1518,Z4149,Z1518,Z1518⟩,(R (R Z2195 u44 44) u59 59),Z2849⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3297,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z992,Z3946,Z992,Z992⟩,Z1705,Z2387⟩,⟨⟨Z481,Z3471,Z481,Z481⟩,⟨Z1170,Z4021,Z1170,Z1170⟩,Z1840,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨(R u6 Z644 6),Z3663,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1414,Z4101,Z1414,Z1414⟩,Z2017,Z2764⟩,⟨⟨(R u65 Z830 65),Z3860,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1544,Z4166,Z1544,Z1544⟩,Z2258,(R (R Z2884 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3052,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z880,Z3897,Z880,Z880⟩,(R Z1609 u64 64),(R Z2298 u41 41)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3328,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1048,Z3971,Z1048,Z1048⟩,Z1746,Z2418⟩,⟨⟨(R Z552 u44 44),Z3524,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1269,Z4042,Z1269,Z1269⟩,Z1895,Z2627⟩,⟨⟨(R u7 Z695 7),Z3746,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1468,(R Z4121 u126 126),Z1468,Z1468⟩,Z2062,(R Z2804 u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u61 (R u57 Z3106 57) 61),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z911,Z3916,Z911,Z911⟩,Z1627,Z2334⟩,⟨⟨Z421,Z3378,Z421,Z421⟩,⟨(R u70 Z1093 70),Z3991,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1780,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z572,Z3591,Z572,Z572⟩,⟨(R u27 Z1339 27),Z4059,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u70 Z1944 70),Z2682⟩,⟨⟨Z739,Z3780,Z739,Z739⟩,⟨Z1496,Z4137,Z1496,Z1496⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2835⟩⟩,⟨⟨⟨Z187,(R (R Z3236 u59 59) u64 64),Z187,Z187⟩,⟨Z972,Z3932,Z972,Z972⟩,(R u65 Z1673 65),Z2362⟩,⟨⟨Z459,Z3425,Z459,Z459⟩,⟨(R u71 Z1142 71),Z4007,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1824 u44 44) u52 52),Z2479⟩,⟨⟨Z612,Z3632,Z612,Z612⟩,⟨Z1386,Z4089,Z1386,Z1386⟩,(R u71 Z1991 71),Z2698⟩,⟨⟨Z781,Z3824,Z781,Z781⟩,⟨(R Z1531 u126 126),(R Z4153 u53 53),(R Z1531 u126 126),(R Z1531 u126 126)⟩,(R u105 Z2207 105),Z2855⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3307,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z997,Z3952,Z997,Z997⟩,Z1716,Z2392⟩,⟨⟨(R u27 Z493 27),Z3488,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1178,Z4025,Z1178,Z1178⟩,Z1846,Z2580⟩,⟨⟨(R u6 Z651 6),Z3690,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1418,Z4105,Z1418,Z1418⟩,Z2028,Z2768⟩,⟨⟨Z847,Z3864,Z847,Z847⟩,(R u27 Z1552 27),Z2262,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z889,Z3902,Z889,Z889⟩,(R Z1613 u64 64),(R u105 Z2309 105)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3337,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1056 u69 69),(R Z3976 u126 126),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1754,Z2424⟩,⟨⟨Z557,Z3563,Z557,Z557⟩,⟨(R (R Z1291 u25 25) u58 58),(R Z4046 u126 126),(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1905,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z706 7),Z3756,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4125,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u121 (R u105 Z2098 105) 121),Z2812⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u61 (R u57 Z3118 57) 61),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z925,Z3920,Z925,Z925⟩,Z1631,Z2341⟩,⟨⟨Z428,Z3385,Z428,Z428⟩,⟨(R u70 Z1100 70),Z3995,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1794,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z577,Z3610,Z577,Z577⟩,⟨(R (R u27 Z1347 27) u59 59),Z4077,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u70 Z1950 70),Z2686⟩,⟨⟨Z751,Z3786,Z751,Z751⟩,⟨Z1502,Z4141,Z1502,Z1502⟩,(R u105 Z2147 105),Z2839⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3257,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z977 u52 52),(R Z3936 u126 126),(R Z977 u52 52),(R Z977 u52 52)⟩,(R u105 (R u65 Z1684 65) 105),(R Z2379 u126 126)⟩,⟨⟨Z468,Z3434,Z468,Z468⟩,⟨(R u71 Z1150 71),(R Z4012 u126 126),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1828,Z2483⟩,⟨⟨Z622,Z3642,Z622,Z622⟩,⟨Z1390,Z4093,Z1390,Z1390⟩,(R u71 Z1999 71),Z2736⟩,⟨⟨Z789,Z3828,Z789,Z789⟩,⟨(R u27 Z1535 27),Z4157,(R u27 Z1535 27),(R u27 Z1535 27)⟩,Z2250,Z2859⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3311 u126 126),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1001,Z3956,Z1001,Z1001⟩,Z1724,Z2399⟩,⟨⟨Z507,Z3496,Z507,Z507⟩,⟨Z1187,Z4029,Z1187,Z1187⟩,Z1850,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u70 Z667 70),Z3710,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1422 u91 91),Z4109,(R Z1422 u91 91),(R Z1422 u91 91)⟩,Z2038,(R Z2777 u53 53)⟩,⟨⟨Z854,Z3873,Z854,Z854⟩,Z1564,Z2266,Z2897⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3097,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z897,Z3906,Z897,Z897⟩,Z1617,Z2317⟩,⟨⟨(R u1 Z373 1),Z3352,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1071 6),Z3980,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1768,Z2430⟩,⟨⟨Z561,Z3569,Z561,Z561⟩,⟨Z1309,Z4051,Z1309,Z1309⟩,(R u6 Z1921 6),Z2674⟩,⟨⟨(R u71 Z721 71),Z3760,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1483,Z4129,Z1483,Z1483⟩,(R u121 (R u105 Z2106 105) 121),Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u61 Z3167 61),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z945 u91 91),Z3924,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1636,Z2346⟩,⟨⟨Z437,Z3401,Z437,Z437⟩,⟨Z1110,Z3999,Z1110,Z1110⟩,Z1799,Z2466⟩,⟨⟨Z586,Z3615,Z586,Z586⟩,⟨(R u27 Z1378 27),Z4081,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u7 Z1965 7),Z2690⟩,⟨⟨Z760,Z3792,Z760,Z760⟩,⟨Z1509,(R Z4145 u126 126),Z1509,Z1509⟩,Z2188,Z2844⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3261 u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z986,Z3941,Z986,Z986⟩,Z1698,Z2383⟩,⟨⟨Z474,Z3443,Z474,Z474⟩,⟨(R u71 Z1156 71),Z4016,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1834,Z2487⟩,⟨⟨(R Z630 u69 69),Z3653,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1394,(R Z4097 u53 53),Z1394,Z1394⟩,(R u71 Z2004 71),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z795 1),Z3832,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u27 Z1539 27),(R Z4161 u53 53),(R u27 Z1539 27),(R u27 Z1539 27)⟩,Z2254,Z2875⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3316 u126 126),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3960,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1731,Z2408⟩,⟨⟨(R Z525 u91 91),Z3505,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1198,Z4034,Z1198,Z1198⟩,(R (R Z1876 u5 5) u53 53),Z2594⟩,⟨⟨(R u70 Z674 70),Z3716,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1426 u91 91),Z4113,(R Z1426 u91 91),(R Z1426 u91 91)⟩,Z2045,Z2783⟩,⟨⟨Z863,Z3877,Z863,Z863⟩,Z1576,Z2270,Z2902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2909,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z875,Z3883,Z875,Z875⟩,Z1589,Z2276⟩,⟨⟨Z315,Z3321,Z315,Z315⟩,⟨Z1041,Z3968,Z1041,Z1041⟩,Z1743,Z2413⟩,⟨⟨Z538,Z3512,Z538,Z538⟩,⟨Z1210,Z4039,Z1210,Z1210⟩,Z1886,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z686,Z3724,Z686,Z686⟩,⟨Z1456,(R Z4118 u53 53),Z1456,Z1456⟩,Z2059,(R Z2800 u126 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3102 u122 122) u123 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z903 27),Z3913,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1622,Z2331⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3373,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u70 Z1086 70),Z3988,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1775,Z2439⟩,⟨⟨Z568,Z3577,Z568,Z568⟩,⟨(R (R Z1320 u89 89) u122 122),Z4056,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1938 70),Z2679⟩,⟨⟨(R u71 Z730 71),Z3775,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1492,Z4134,Z1492,Z1492⟩,Z2135,(R Z2832 u53 53)⟩⟩,⟨⟨⟨Z162,(R u61 Z3226 61),Z162,Z162⟩,⟨Z952,(R Z3929 u53 53),Z952,Z952⟩,(R u1 Z1644 1),Z2357⟩,⟨⟨Z451,Z3415,Z451,Z451⟩,⟨(R u7 Z1129 7),Z4004,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1820 u44 44) u52 52),Z2472⟩,⟨⟨(R Z604 u5 5),Z3620,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u27 Z1383 27),Z4086,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u7 Z1978 7),Z2695⟩,⟨⟨Z775,Z3818,Z775,Z775⟩,⟨Z1519,Z4150,Z1519,Z1519⟩,(R u105 Z2197 105),Z2850⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3298,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z993,Z3947,Z993,Z993⟩,Z1707,Z2388⟩,⟨⟨(R u27 Z484 27),Z3472,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1172,Z4022,Z1172,Z1172⟩,Z1841,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨(R u6 Z647 6),Z3670,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1415,Z4102,Z1415,Z1415⟩,Z2019,Z2765⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3861,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R u27 Z1545 27),(R Z4167 u126 126),(R u27 Z1545 27),(R u27 Z1545 27)⟩,Z2259,(R (R Z2885 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z3898,Z882,Z882⟩,(R Z1610 u64 64),Z2304⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3331,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),Z3972,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1748,Z2419⟩,⟨⟨(R Z553 u44 44),Z3545,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1280,(R Z4043 u53 53),Z1280,Z1280⟩,(R Z1900 u69 69),Z2630⟩,⟨⟨(R u7 Z697 7),Z3749,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4122,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2063,(R Z2805 u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u61 (R u57 Z3111 57) 61),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z913 27),Z3917,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1628,Z2335⟩,⟨⟨Z424,Z3380,Z424,Z424⟩,⟨(R u70 Z1095 70),Z3992,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1784,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z574,Z3598,Z574,Z574⟩,⟨(R (R u27 (R Z1344 u25 25) 27) u59 59),Z4060,(R (R u27 (R Z1344 u25 25) 27) u59 59),(R (R u27 (R Z1344 u25 25) 27) u59 59)⟩,(R u70 Z1946 70),Z2683⟩,⟨⟨Z745,Z3782,Z745,Z745⟩,⟨Z1497,(R Z4138 u126 126),Z1497,Z1497⟩,(R (R Z2142 u41 41) u58 58),Z2836⟩⟩,⟨⟨⟨Z188,Z3245,Z188,Z188⟩,⟨(R Z973 u52 52),Z3933,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u105 (R u65 Z1675 65) 105),Z2368⟩,⟨⟨Z460,Z3427,Z460,Z460⟩,⟨(R u71 Z1144 71),Z4008,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1825 u44 44) u52 52),Z2480⟩,⟨⟨Z616,Z3633,Z616,Z616⟩,⟨Z1387,Z4090,Z1387,Z1387⟩,(R u71 Z1993 71),Z2699⟩,⟨⟨Z784,Z3825,Z784,Z784⟩,⟨(R Z1532 u126 126),Z4154,(R Z1532 u126 126),(R Z1532 u126 126)⟩,(R u105 Z2211 105),Z2856⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3308,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z998,Z3953,Z998,Z998⟩,Z1720,Z2393⟩,⟨⟨Z496,Z3489,Z496,Z496⟩,⟨Z1181,Z4026,Z1181,Z1181⟩,Z1847,Z2583⟩,⟨⟨(R u6 Z653 6),Z3696,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1419,Z4106,Z1419,Z1419⟩,Z2033,Z2770⟩,⟨⟨Z849,Z3866,Z849,Z849⟩,Z1558,Z2263,Z2890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z892,Z3903,Z892,Z892⟩,Z1614,Z2311⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3339,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1057,Z3977,Z1057,Z1057⟩,Z1757,Z2425⟩,⟨⟨Z558,Z3564,Z558,Z558⟩,⟨(R (R Z1292 u25 25) u58 58),Z4047,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u6 Z1912 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z714 71),Z3757,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4126,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u121 (R u105 Z2100 105) 121),Z2813⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u61 (R u57 Z3124 57) 61),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z3921,Z928,Z928⟩,Z1633,Z2342⟩,⟨⟨Z431,Z3386,Z431,Z431⟩,⟨(R u70 Z1102 70),Z3996,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1795,Z2462⟩,⟨⟨Z578,Z3611,Z578,Z578⟩,⟨Z1375,Z4078,Z1375,Z1375⟩,(R u70 Z1951 70),Z2687⟩,⟨⟨Z752,Z3787,Z752,Z752⟩,⟨Z1505,(R Z4142 u53 53),Z1505,Z1505⟩,Z2161,Z2840⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3258 u123 123) u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z978,Z3937,Z978,Z978⟩,Z1693,(R Z2380 u126 126)⟩,⟨⟨Z469,Z3436,Z469,Z469⟩,⟨(R u71 Z1152 71),Z4013,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1830,Z2484⟩,⟨⟨Z625,Z3645,Z625,Z625⟩,⟨Z1391,Z4094,Z1391,Z1391⟩,(R u71 Z2000 71),Z2742⟩,⟨⟨Z790,Z3829,Z790,Z790⟩,⟨Z1536,(R Z4158 u53 53),Z1536,Z1536⟩,Z2251,Z2862⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3312 u126 126),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1002,Z3957,Z1002,Z1002⟩,Z1725,Z2401⟩,⟨⟨Z513,Z3498,Z513,Z513⟩,⟨Z1191,(R Z4030 u126 126),Z1191,Z1191⟩,Z1851,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u70 Z668 70),Z3712,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1423 u91 91),Z4110,(R Z1423 u91 91),(R Z1423 u91 91)⟩,Z2040,(R Z2778 u53 53)⟩,⟨⟨Z856,Z3874,Z856,Z856⟩,Z1569,Z2267,Z2898⟩⟩⟩,⟨⟨⟨⟨Z35,Z3098,Z35,Z35⟩,⟨Z898,Z3907,Z898,Z898⟩,Z1618,(R u105 Z2320 105)⟩,⟨⟨(R u1 Z379 1),Z3353,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1073 6),Z3982,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1769,Z2431⟩,⟨⟨Z563,Z3570,Z563,Z563⟩,⟨Z1312,Z4052,Z1312,Z1312⟩,(R u6 Z1923 6),Z2675⟩,⟨⟨(R u71 Z723 71),Z3761,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1485,(R Z4130 u126 126),Z1485,Z1485⟩,(R u121 (R u105 Z2107 105) 121),Z2824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u61 Z3168 61),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z948 u91 91),Z3925,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1637,Z2348⟩,⟨⟨Z440,Z3403,Z440,Z440⟩,⟨(R u7 Z1116 7),Z4000,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1800,Z2467⟩,⟨⟨Z587,Z3616,Z587,Z587⟩,⟨(R u27 Z1379 27),Z4082,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u7 Z1967 7),Z2691⟩,⟨⟨Z761,Z3810,Z761,Z761⟩,⟨Z1510,Z4146,Z1510,Z1510⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2845⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3263 u123 123) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z987,Z3942,Z987,Z987⟩,Z1699,Z2384⟩,⟨⟨(R u27 Z477 27),Z3446,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1158,Z4018,Z1158,Z1158⟩,Z1836,Z2541⟩,⟨⟨(R Z631 u69 69),Z3654,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1395,Z4098,Z1395,Z1395⟩,Z2005,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3854,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨(R u27 Z1540 27),(R Z4163 u126 126),(R u27 Z1540 27),(R u27 Z1540 27)⟩,Z2255,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3317,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1034,Z3961,Z1034,Z1034⟩,Z1733,Z2409⟩,⟨⟨(R Z526 u91 91),Z3506,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1200,Z4035,Z1200,Z1200⟩,Z1880,Z2613⟩,⟨⟨(R u70 Z676 70),Z3718,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1428,Z4114,Z1428,Z1428⟩,Z2048,Z2785⟩,⟨⟨Z866,Z3878,Z866,Z866⟩,(R Z1581 u91 91),Z2271,Z2904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2910,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z876,Z3884,Z876,Z876⟩,Z1590,(R u61 Z2279 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3323,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,(R Z3969 u53 53),Z1043,Z1043⟩,Z1744,Z2414⟩,⟨⟨(R Z550 u44 44),Z3514,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1212,Z4040,Z1212,Z1212⟩,Z1890,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u7 Z691 7),Z3735,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1457,Z4119,Z1457,Z1457⟩,Z2060,(R Z2801 u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3103 u123 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z905,Z3914,Z905,Z905⟩,Z1623,Z2332⟩,⟨⟨(R u65 Z405 65),Z3375,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z3989,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1777,Z2444⟩,⟨⟨Z569,Z3578,Z569,Z569⟩,⟨(R Z1321 u122 122),Z4057,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1940 70),Z2680⟩,⟨⟨(R u71 Z732 71),Z3776,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1493,(R Z4135 u53 53),Z1493,Z1493⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2833⟩⟩,⟨⟨⟨Z163,(R u61 Z3227 61),Z163,Z163⟩,⟨Z954,(R Z3930 u53 53),Z954,Z954⟩,(R (R Z1661 u41 41) u49 49),Z2359⟩,⟨⟨Z453,Z3417,Z453,Z453⟩,⟨(R u7 Z1130 7),(R Z4005 u53 53),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1821 u44 44),Z2474⟩,⟨⟨Z609,Z3623,Z609,Z609⟩,⟨(R u27 Z1384 27),Z4087,(R u27 Z1384 27),(R u27 Z1384 27)⟩,Z1979,Z2696⟩,⟨⟨Z777,Z3820,Z777,Z777⟩,⟨(R Z1529 u126 126),(R Z4151 u126 126),(R Z1529 u126 126),(R Z1529 u126 126)⟩,(R u105 Z2198 105),Z2853⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3299,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z994,Z3948,Z994,Z994⟩,Z1710,Z2389⟩,⟨⟨(R u27 Z486 27),Z3477,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨Z1174,Z4023,Z1174,Z1174⟩,Z1842,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u6 Z648 6),Z3683,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1416,Z4103,Z1416,Z1416⟩,Z2022,Z2766⟩,⟨⟨Z845,Z3862,Z845,Z845⟩,(R u27 Z1546 27),Z2260,Z2886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z3900,Z884,Z884⟩,(R Z1611 u64 64),Z2306⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3333,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1053 u69 69),Z3974,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1751,Z2420⟩,⟨⟨Z554,Z3546,Z554,Z554⟩,⟨Z1283,Z4044,Z1283,Z1283⟩,(R Z1901 u69 69),Z2639⟩,⟨⟨(R u7 Z703 7),Z3750,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4123,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u121 (R u105 Z2093 105) 121),Z2806⟩⟩,⟨⟨⟨Z88,(R u61 (R u57 Z3112 57) 61),Z88,Z88⟩,⟨(R u27 Z916 27),Z3918,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1629,Z2337⟩,⟨⟨Z425,Z3382,Z425,Z425⟩,⟨(R u70 Z1097 70),Z3993,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1786,(R Z2459 u64 64)⟩,⟨⟨Z575,Z3602,Z575,Z575⟩,⟨(R (R u27 (R Z1345 u25 25) 27) u59 59),(R Z4061 u126 126),(R (R u27 (R Z1345 u25 25) 27) u59 59),(R (R u27 (R Z1345 u25 25) 27) u59 59)⟩,(R u70 Z1947 70),Z2684⟩,⟨⟨Z746,Z3783,Z746,Z746⟩,⟨Z1499,Z4139,Z1499,Z1499⟩,(R (R Z2143 u44 44) u58 58),Z2837⟩⟩,⟨⟨⟨Z189,Z3246,Z189,Z189⟩,⟨(R Z975 u52 52),Z3934,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u65 Z1679 65),(R Z2376 u126 126)⟩,⟨⟨Z463,Z3432,Z463,Z463⟩,⟨(R u71 Z1146 71),Z4010,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1826,Z2481⟩,⟨⟨Z618,Z3635,Z618,Z618⟩,⟨Z1388,Z4091,Z1388,Z1388⟩,(R u71 Z1994 71),Z2729⟩,⟨⟨Z786,Z3826,Z786,Z786⟩,⟨(R Z1533 u126 126),Z4155,(R Z1533 u126 126),(R Z1533 u126 126)⟩,Z2214,Z2857⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3309,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z999,Z3954,Z999,Z999⟩,Z1721,Z2394⟩,⟨⟨Z501,Z3491,Z501,Z501⟩,⟨Z1184,(R Z4027 u53 53),Z1184,Z1184⟩,Z1848,Z2586⟩,⟨⟨(R u70 Z661 70),Z3707,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1420,Z4107,Z1420,Z1420⟩,Z2034,Z2771⟩,⟨⟨Z850,Z3867,Z850,Z850⟩,Z1562,Z2264,Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3095,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,Z3904,Z894,Z894⟩,Z1615,(R u105 Z2313 105)⟩,⟨⟨Z368,Z3341,Z368,Z368⟩,⟨(R u6 Z1060 6),Z3978,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1760,Z2427⟩,⟨⟨Z559,Z3566,Z559,Z559⟩,⟨(R (R Z1293 u25 25) u58 58),Z4049,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u6 Z1918 6),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z717 71),Z3758,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1481,(R Z4127 u53 53),Z1481,Z1481⟩,(R u121 (R u105 Z2102 105) 121),Z2814⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u61 (R Z3129 u53 53) 61),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z3922,Z931,Z931⟩,Z1634,Z2343⟩,⟨⟨Z433,Z3388,Z433,Z433⟩,⟨(R u70 Z1103 70),Z3997,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1796,Z2464⟩,⟨⟨Z579,Z3613,Z579,Z579⟩,⟨(R u27 Z1376 27),Z4079,(R u27 Z1376 27),(R u27 Z1376 27)⟩,Z1952,Z2688⟩,⟨⟨Z755,Z3789,Z755,Z755⟩,⟨Z1506,Z4143,Z1506,Z1506⟩,(R Z2169 u122 122),Z2841⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3259 u123 123) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z982,Z3938,Z982,Z982⟩,Z1695,(R Z2381 u126 126)⟩,⟨⟨Z471,Z3437,Z471,Z471⟩,⟨(R u71 Z1153 71),Z4014,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1831,Z2485⟩,⟨⟨(R Z627 u69 69),Z3647,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1392,Z4095,Z1392,Z1392⟩,(R u71 Z2002 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z791,Z3830,Z791,Z791⟩,⟨Z1537,(R Z4159 u53 53),Z1537,Z1537⟩,Z2252,Z2863⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3313 u126 126),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1003,Z3958,Z1003,Z1003⟩,Z1727,Z2406⟩,⟨⟨(R Z521 u91 91),Z3500,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1194,Z4031,Z1194,Z1194⟩,Z1852,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z670 70),Z3713,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1424 u91 91),(R Z4111 u126 126),(R Z1424 u91 91),(R Z1424 u91 91)⟩,Z2042,Z2780⟩,⟨⟨Z858,Z3875,Z858,Z858⟩,Z1570,Z2268,Z2900⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3099 u122 122) u123 123),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z899,Z3908,Z899,Z899⟩,Z1619,(R Z2326 u125 125)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3355,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u6 Z1074 6),Z3983,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1772,Z2433⟩,⟨⟨Z564,Z3572,Z564,Z564⟩,⟨(R (R Z1317 u89 89) u122 122),Z4053,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1924 6),Z2676⟩,⟨⟨(R u71 Z726 71),Z3762,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1486,Z4131,Z1486,Z1486⟩,(R u121 (R u105 Z2109 105) 121),(R Z2828 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3178,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z949 u91 91),Z3926,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1638,Z2351⟩,⟨⟨Z442,Z3410,Z442,Z442⟩,⟨(R u7 Z1118 7),Z4001,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1803,Z2468⟩,⟨⟨Z593,Z3617,Z593,Z593⟩,⟨(R u27 Z1380 27),Z4083,(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u7 Z1968 7),Z2692⟩,⟨⟨Z766,Z3811,Z766,Z766⟩,⟨Z1512,Z4147,Z1512,Z1512⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2846⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3295,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z988,Z3943,Z988,Z988⟩,Z1701,Z2385⟩,⟨⟨Z478,Z3469,Z478,Z478⟩,⟨Z1163,Z4019,Z1163,Z1163⟩,Z1837,Z2560⟩,⟨⟨Z633,Z3656,Z633,Z633⟩,⟨Z1412,Z4099,Z1412,Z1412⟩,Z2011,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u65 Z821 65),Z3858,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u27 Z1541 27),Z4164,(R u27 Z1541 27),(R u27 Z1541 27)⟩,Z2256,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3318,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,Z3962,Z1035,Z1035⟩,Z1736,Z2410⟩,⟨⟨Z527,Z3508,Z527,Z527⟩,⟨Z1202,Z4036,Z1202,Z1202⟩,Z1881,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨(R u70 Z677 70),Z3719,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u61 Z1432 61),Z4115,(R u61 Z1432 61),(R u61 Z1432 61)⟩,Z2049,Z2786⟩,⟨⟨Z868,Z3879,Z868,Z868⟩,(R Z1585 u91 91),Z2272,Z2906⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
