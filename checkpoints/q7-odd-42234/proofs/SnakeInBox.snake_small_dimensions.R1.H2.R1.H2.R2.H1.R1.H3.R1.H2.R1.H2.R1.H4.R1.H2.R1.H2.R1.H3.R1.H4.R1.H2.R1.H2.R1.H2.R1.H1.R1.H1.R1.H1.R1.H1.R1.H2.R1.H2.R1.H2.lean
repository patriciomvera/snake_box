import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1720444884026638398) (lf 286725) (lf 286725)) (node (lf 1053944579064422562) (lf 14630838362) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630151012419) (lf 15504023779)) (node (node (lf 270353) (lf 3277083) (lf 270353) (lf 270353)) (node (lf 1482931) (lf 136351925076026) (lf 1482931) (lf 1482931)) (lf 14027432139) (lf 132506789404841)) (node (node (lf 10537361557) (lf 3162443) (lf 10537361557) (lf 10537361557)) (lf 34638710399027) (lf 1531270608053633044) (lf 139104127639757)) (node (node (lf 8412526040113556504708) (lf 3539315) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551866527) (lf 12839492372788972978204) (lf 132506789224625))) (node (node (node (lf 303109) (lf 141304359002361) (lf 303109) (lf 303109)) (node (lf 15906218155) (lf 14227767313) (lf 15906218155) (lf 15906218155)) (lf 1477224663142154248) (lf 1603340847750594596)) (node (node (lf 5704687637) (lf 3162411) (lf 5704687637) (lf 5704687637)) (node (lf 33538661720085) (lf 16107864148) (lf 33538661720085) (lf 33538661720085)) (lf 6375989323) (lf 8855486620552901755048)) (node (node (lf 999903581619609754) (lf 3473751) (lf 999903581619609754) (lf 999903581619609754)) (lf 103916399583387) (lf 990909030104334484) (lf 69826438324327)) (node (node (lf 15503515811) (lf 3506557) (lf 15503515811) (lf 15503515811)) (lf 5570601027) (lf 139103053717709) (lf 1728691))) (node (node (node (lf 630801) (lf 3260675) (lf 630801) (lf 630801)) (node (lf 4228243495) (lf 17046683665) (lf 4228243495) (lf 4228243495)) (lf 8560226109437932765320) (lf 1062975421309026468)) (node (node (lf 2214764553) (lf 3391797) (lf 2214764553) (lf 2214764553)) (node (lf 846776247694688404) (lf 139653278580836) (lf 846776247694688404) (lf 846776247694688404)) (lf 8781650092566125297862) (lf 13355938164155175485482)) (node (node (lf 12013838499) (lf 3342691) (lf 12013838499) (lf 12013838499)) (lf 33539064504349) (lf 52232909905995) (lf 132507192058031)) (node (node (lf 128105521160359) (lf 11275378728) (lf 128105521160359) (lf 128105521160359)) (lf 55530236715075) (lf 1144036915530023070) (lf 136905775456473))) (node (node (node (lf 918828892453732484) (lf 3326221) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3288719401) (lf 116560312827956) (lf 3288719401) (lf 3288719401)) (lf 120410416439491) (lf 128108608413863)) (node (node (lf 837756402579759250) (lf 3522881) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825639465) (lf 745555) (lf 59930565189709)) (node (node (lf 88253503491431971867082756) (lf 3457387) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100905971885) (lf 122610245001371) (lf 132507192107241)) (node (node (lf 58827831861283) (lf 15704563818) (lf 58827831861283) (lf 58827831861283)) (lf 125908377182403) (lf 999920078052524192) (lf 1711436585126035516)))) (node (node (node (node (lf 1335429) (lf 141304358953183) (lf 1335429) (lf 1335429)) (node (lf 4094009387) (lf 1966215) (lf 4094009387) (lf 4094009387)) (lf 113812943986883) (lf 15772475619)) (node (node (lf 1319057) (lf 3227941) (lf 1319057) (lf 1319057)) (node (lf 1532083) (lf 119860189937736) (lf 1532083) (lf 1532083)) (lf 14027432133) (lf 136905372803301)) (node (node (lf 12684894365) (lf 3178833) (lf 12684894365) (lf 12684894365)) (lf 34638576115739) (lf 119311307530389) (lf 132507057823917)) (node (node (lf 56628003282983) (lf 3424633) (lf 56628003282983) (lf 56628003282983)) (lf 4228358193) (lf 16980353243) (lf 9445818464107209818288))) (node (node (node (lf 1351813) (lf 17249067257) (lf 1351813) (lf 1351813)) (node (lf 12684992677) (lf 15301640209) (lf 12684992677) (lf 12684992677)) (lf 128106595147973) (lf 130307766132963)) (node (node (lf 117108525670547) (lf 3457325) (lf 117108525670547) (lf 117108525670547)) (node (lf 11363464594523139899412) (lf 125358956118106) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449862223) (lf 1925227)) (node (node (lf 88521290514576) (lf 3440987) (lf 88521290514576) (lf 88521290514576)) (lf 102816351084699) (lf 680007) (lf 69826438324271)) (node (node (lf 26940786663461) (lf 3408255) (lf 26940786663461) (lf 26940786663461)) (lf 13356277955) (lf 6376087631) (lf 2040055))) (node (node (node (lf 630813) (lf 3416479) (lf 630813) (lf 630813)) (node (lf 11879702699) (lf 109962437656616) (lf 11879702699) (lf 11879702699)) (lf 1663051) (lf 56631493189671)) (node (node (lf 155035032059931) (lf 3522869) (lf 155035032059931) (lf 155035032059931)) (node (lf 12819308711) (lf 138553901154406) (lf 12819308711) (lf 12819308711)) (lf 14027448521) (lf 130307900334251)) (node (node (lf 15235080355) (lf 3457381) (lf 15235080355) (lf 15235080355)) (lf 4094074925) (lf 12765570287955625000986) (lf 131407411994831)) (node (node (lf 128105521160357) (lf 12483338298) (lf 128105521160357) (lf 128105521160357)) (lf 46734412161093) (lf 14967054545) (lf 136904835801273))) (node (node (node (lf 1302673) (lf 3260687) (lf 1302673) (lf 1302673)) (node (lf 132503030849709) (lf 128654940913716) (lf 132503030849709) (lf 132503030849709)) (lf 981897982156300482) (lf 9076870068535266394310)) (node (node (lf 1286173) (lf 3424579) (lf 1286173) (lf 1286173)) (lf 66524279119913) (lf 14295916739) (lf 68726792429645)) (node (node (lf 99517145063587) (lf 3342701) (lf 99517145063587) (lf 99517145063587)) (lf 1135011022429913244) (lf 999920078253801626) (lf 132507192074449)) (node (node (lf 129204361732267) (lf 16644087928) (lf 129204361732267) (lf 129204361732267)) (lf 125908377247941) (lf 1153042465383121056) (lf 139104127525053)))) (node (node (node (node (lf 1597575) (lf 140204310388927) (lf 1597575) (lf 1597575)) (node (lf 7315267629) (lf 11274616849) (lf 7315267629) (lf 7315267629)) (lf 927851487757353094) (lf 15772442787)) (node (node (lf 12013707411) (lf 3227943) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 16107765832) (lf 12550824083) (lf 12550824083)) (lf 15906480325) (lf 136904835899561)) (node (node (lf 14832607389) (lf 3391829) (lf 14832607389) (lf 14832607389)) (lf 11584834534455803985946) (lf 121510599237829) (lf 139104127590573)) (node (node (lf 96218610196643) (lf 3539321) (lf 96218610196643) (lf 96218610196643)) (lf 1441185969646010416) (lf 121510733455517) (lf 811059))) (node (node (node (lf 1630343) (lf 17249050865) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 15704342545) (lf 1433647) (lf 1433647)) (lf 119310502125705) (lf 125909316706469)) (node (node (lf 954848892909928580) (lf 3244337) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103915996995733) (lf 136354072559706) (lf 103915996995733) (lf 103915996995733)) (lf 14966989007) (lf 59930565173323)) (node (node (lf 3422855203) (lf 3195229) (lf 3422855203) (lf 3422855203)) (lf 846779546229620890) (lf 16711885013) (lf 13503584176538449985582)) (node (node (lf 26940786647049) (lf 3539327) (lf 26940786647049) (lf 26940786647049)) (lf 13624729795) (lf 1576329145188302926) (lf 2039929))) (node (node (node (lf 1417361) (lf 3547567) (lf 1417361) (lf 1417361)) (node (lf 11745452199) (lf 126455112319016) (lf 11745452199) (lf 11745452199)) (lf 12175256455500821782594) (lf 13208364209366475784230)) (node (node (lf 120407194837147) (lf 3506491) (lf 120407194837147) (lf 120407194837147)) (node (lf 16577454247) (lf 138554169589866) (lf 16577454247) (lf 16577454247)) (lf 132505178579145) (lf 129207851638955)) (node (node (lf 1351717) (lf 3408231) (lf 1351717) (lf 1351717)) (lf 8389107741) (lf 122610379350227) (lf 140203773452495)) (node (node (lf 8560118009301034123428) (lf 14228168788) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 97926090784102505085681668) (lf 17248805025) (lf 1121531562716496056))) (node (node (node (lf 1433735) (lf 3277077) (lf 1433735) (lf 1433735)) (node (lf 1080961229026328720) (lf 139650057355316) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 5167996997) (lf 9076870068535266164902)) (node (node (lf 6241361947) (lf 3227973) (lf 6241361947) (lf 6241361947)) (lf 991289) (lf 981901281160872082) (lf 13429788191944442740780)) (node (node (lf 125906229436579) (lf 3309935) (lf 125906229436579) (lf 125906229436579)) (lf 8523341883) (lf 51133398294605) (lf 141303419347177)) (node (node (lf 102816082649251) (lf 17046741118) (lf 102816082649251) (lf 102816082649251)) (lf 8412670172895966150788) (lf 6778806339) (lf 1153060608667254972)))) (node (node (node (node (lf 873787397950718084) (lf 1153061708850118846) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 90673421238059478307651620) (lf 12482723857) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1646665) (lf 59930162520101)) (node (node (lf 945853788618653843) (lf 3424553) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 31339638579221) (lf 119860995244116) (lf 31339638579221) (lf 31339638579221)) (lf 5436465223) (lf 132506789159081)) (node (node (lf 14966595743) (lf 3539285) (lf 14966595743) (lf 14966595743)) (lf 105016045559979) (lf 990910679573217476) (lf 9298240007368015970476)) (node (node (lf 127005338443943) (lf 3391869) (lf 127005338443943) (lf 127005338443943)) (lf 1441184869865881632) (lf 16980353237) (lf 2023635))) (node (node (node (lf 756683911430455428) (lf 3187075) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7449485359) (lf 16643981329) (lf 7449485359) (lf 7449485359)) (lf 128106595131529) (lf 130307497435301)) (node (node (lf 172041) (lf 3277107) (lf 172041) (lf 172041)) (node (lf 6936804533563976614036) (lf 128658162139236) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 16040714443) (lf 13355938164705535475786)) (node (node (lf 3422904355) (lf 3162463) (lf 3422904355) (lf 3422904355)) (lf 4094124077) (lf 1794139) (lf 132507192090831)) (node (node (lf 10920724719606218145800) (lf 1187845) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 15235375299) (lf 17114587343) (lf 25233924152))) (node (node (node (lf 1679493) (lf 3195149) (lf 1679493) (lf 1679493)) (node (lf 16040452263) (lf 138549740404776) (lf 16040452263) (lf 16040452263)) (lf 129206509478091) (lf 128108608643239)) (node (node (lf 102815008776339) (lf 3375425) (lf 102815008776339) (lf 102815008776339)) (node (lf 135252279705766) (lf 17047617662) (lf 135252279705766) (lf 135252279705766)) (lf 1728595) (lf 1062978719843958954)) (node (node (lf 29140078370853) (lf 3539303) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665309) (lf 121510733439131) (lf 8855513644349823500462)) (node (node (lf 8560118009301034107016) (lf 15301910628) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 117111478853827) (lf 17248755921) (lf 208915598770268))) (node (node (node (lf 1695919) (lf 3490073) (lf 1695919) (lf 1695919)) (node (lf 3959857203) (lf 125356808634426) (lf 3959857203) (lf 3959857203)) (lf 7315529805) (lf 128108608659657)) (node (node (lf 6241361941) (lf 3408201) (lf 6241361941) (lf 6241361941)) (lf 16711622825) (lf 46734814781461) (lf 132507057873069)) (node (node (lf 125906229502117) (lf 3391859) (lf 125906229502117) (lf 125906229502117)) (lf 12819325103) (lf 68725718605853) (lf 141303419347121)) (node (node (lf 837765199746654370) (lf 12080701492) (lf 837765199746654370) (lf 837765199746654370)) (lf 56629748359235) (lf 6913024035) (lf 69826438225983))))) (node (node (node (node (node (lf 548899) (lf 1720444884026638398) (lf 548899) (lf 548899)) (node (lf 1417261) (lf 15301927012) (lf 1417261) (lf 1417261)) (lf 6912794691) (lf 15772459235)) (node (node (lf 401425) (lf 3522845) (lf 401425) (lf 401425)) (node (lf 12550840499) (lf 138550948364346) (lf 12550840499) (lf 12550840499)) (lf 13758980293) (lf 136904835915977)) (node (node (lf 12684861595) (lf 3195211) (lf 12684861595) (lf 12684861595)) (lf 34638710399019) (lf 12544200348022960848916) (lf 139104127639725)) (node (node (lf 8412526040113757855876) (lf 3252619) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 17114325167) (lf 12839492372788570325020) (lf 9445818464107210014928))) (node (node (node (lf 565253) (lf 141304359002353) (lf 565253) (lf 565253)) (node (lf 11879686309) (lf 14228267092) (lf 11879686309) (lf 11879686309)) (lf 1477224663142137864) (lf 1603336999258325028)) (node (node (lf 46732801187861) (lf 3195179) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363464596172608782372) (lf 136353669906516) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7449731147) (lf 9150634525732254580904)) (node (node (lf 1318945) (lf 3490135) (lf 1318945) (lf 1318945)) (lf 105015911276715) (lf 990910679573102740) (lf 61030076833871)) (node (node (lf 15503581351) (lf 3539325) (lf 15503581351) (lf 15503581351)) (lf 6644342851) (lf 139103053717661) (lf 135255098540210))) (node (node (node (lf 368645) (lf 3293443) (lf 368645) (lf 368645)) (node (lf 7449468967) (lf 17046839422) (lf 7449468967) (lf 7449468967)) (lf 8560262138234951729288) (lf 1062977070777794724)) (node (node (lf 1261038684136964104) (lf 3424565) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 846777897163456660) (lf 128658296356966) (lf 846777897163456660) (lf 846777897163456660)) (lf 1712209) (lf 131407546245347)) (node (node (lf 15235063971) (lf 3375461) (lf 15235063971) (lf 15235063971)) (lf 68723570860085) (lf 52232909905947) (lf 140203907735759)) (node (node (lf 101716705222821) (lf 12080021509) (lf 101716705222821) (lf 101716705222821)) (lf 46734412128323) (lf 14967087321) (lf 141303956185305))) (node (node (node (lf 385041) (lf 3162383) (lf 385041) (lf 385041)) (node (lf 3288703017) (lf 119858847760436) (lf 3288703017) (lf 3288703017)) (lf 129206509461699) (lf 131407143526599)) (node (node (lf 981871590655615122) (lf 3547567) (lf 981871590655615122) (lf 981871590655615122)) (lf 466997) (lf 680003) (lf 59930565189677)) (node (node (lf 88255274378863047984037892) (lf 3178861) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100905971869) (lf 120410684874907) (lf 141303419363565)) (node (node (lf 10994520702001000833058) (lf 1966085) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 117111747322053) (lf 1153043565163249824) (lf 141304224653533)))) (node (node (node (node (lf 1597573) (lf 141304358887647) (lf 1597573) (lf 1597573)) (node (lf 7315234859) (lf 16644104312) (lf 7315234859) (lf 7315234859)) (lf 127007083520195) (lf 15504007363)) (node (node (lf 1450129) (lf 3309861) (lf 1450129) (lf 1450129)) (node (lf 1466531) (lf 125357748158536) (lf 1466531) (lf 1466531)) (lf 14832771277) (lf 132506789388489)) (node (node (lf 14832378013) (lf 3211601) (lf 14832378013) (lf 14832378013)) (lf 94902964506261946789871642) (lf 121510330785989) (lf 139104396091597)) (node (node (lf 56628003266595) (lf 3449251) (lf 56628003266595) (lf 56628003266595)) (lf 4228358177) (lf 14832853149) (lf 9445818464106941382832))) (node (node (node (lf 1613957) (lf 17249067249) (lf 1613957) (lf 1613957)) (node (lf 15906218149) (lf 15302008932) (lf 15906218149) (lf 15906218149)) (lf 110514274869385) (lf 128108474425541)) (node (node (lf 117110136283283) (lf 3522863) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363464596172608667668) (lf 126458467762266) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 100949364644900102929465414) (lf 61030211084387)) (node (node (lf 1335331) (lf 3490139) (lf 1335331) (lf 1335331)) (lf 855787295844221098) (lf 778311) (lf 69826438291535)) (node (node (lf 31338833174565) (lf 3441023) (lf 31338833174565) (lf 31338833174565)) (lf 13624713411) (lf 8523604059) (lf 17114783975))) (node (node (node (lf 630829) (lf 3449251) (lf 630829) (lf 630829)) (node (lf 11879702695) (lf 116559507521576) (lf 11879702695) (lf 11879702695)) (lf 58829979623499) (lf 61029808136231)) (node (node (lf 155037179543579) (lf 3359035) (lf 155037179543579) (lf 155037179543579)) (node (lf 16577454265) (lf 139653412798566) (lf 16577454265) (lf 16577454265)) (lf 132505178595529) (lf 130307900137643)) (node (node (lf 12013887651) (lf 3506533) (lf 12013887651) (lf 12013887651)) (lf 4094074909) (lf 12765570287955624935450) (lf 131407411994799)) (node (node (lf 101716705222793) (lf 13422362629) (lf 101716705222793) (lf 101716705222793)) (lf 55530505183301) (lf 17248805081) (lf 1153058410315186392))) (node (node (node (lf 1433745) (lf 3293455) (lf 1433745) (lf 1433745)) (node (lf 132503030849705) (lf 16107601972) (lf 132503030849705) (lf 132503030849705)) (lf 1053955576194228418) (lf 9076870068535266394278)) (node (node (lf 2214830107) (lf 3457347) (lf 2214830107) (lf 2214830107)) (lf 8120639541) (lf 14295916691) (lf 68726792429613)) (node (node (lf 125905424130211) (lf 3162479) (lf 125905424130211) (lf 125905424130211)) (lf 1135011022429847708) (lf 990912328639266970) (lf 132507192074417)) (node (node (lf 102815948431523) (lf 16912449541) (lf 102815948431523) (lf 102815948431523)) (lf 7822338331541218279556) (lf 1859683) (lf 140754468831452)))) (node (node (node (node (lf 1335443) (lf 140204310257855) (lf 1335443) (lf 1335443)) (node (lf 4094009381) (lf 11275477032) (lf 4094009381) (lf 4094009381)) (lf 1035937878814244998) (lf 8634112179769926238370)) (node (node (lf 14161191059) (lf 3309863) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 136352864600136) (lf 1482805) (lf 1482805)) (lf 15906611405) (lf 128108474212521)) (node (node (lf 8117414157133615939732) (lf 3424597) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584825526706189451290) (lf 121510599237781) (lf 9298240007368016167116)) (node (node (lf 11342766243) (lf 3187075) (lf 11342766243) (lf 11342766243)) (lf 1441185969646010400) (lf 139103053766861) (lf 679987))) (node (node (node (lf 1122313) (lf 17249018097) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 15704662122) (lf 3288719403) (lf 3288719403)) (lf 119311039013061) (lf 130307766132933)) (node (node (lf 954862087049461892) (lf 3309873) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916265447589) (lf 138553095848026) (lf 103916265447589) (lf 103916265447589)) (lf 16040730831) (lf 59930565173291)) (node (node (lf 6644080675) (lf 3244381) (lf 6644080675) (lf 6644080675)) (lf 855786745484361882) (lf 136903762026697) (lf 13503584176538181550126)) (node (node (lf 89462576903014139050622984) (lf 1105925) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 14161600707) (lf 14967070927) (lf 3080313))) (node (node (node (lf 1679505) (lf 3383707) (lf 1679505) (lf 1679505)) (node (lf 12819226795) (lf 128654135607336) (lf 12819226795) (lf 12819226795)) (lf 12175328513094859710530) (lf 1612345298024710182)) (node (node (lf 102814874558611) (lf 3522875) (lf 102814874558611) (lf 102814874558611)) (node (lf 104465954128038) (lf 139653681234026) (lf 104465954128038) (lf 104465954128038)) (lf 16174948557) (lf 1071986469458690250)) (node (node (lf 29139809902627) (lf 3424615) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810925) (lf 122610379350219) (lf 140203773452463)) (node (node (lf 8560081976655523119240) (lf 14630469637) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 97926681079912863791333380) (lf 14832836817) (lf 1153058409375531192))) (node (node (node (lf 1695879) (lf 3408153) (lf 1695879) (lf 1695879)) (node (lf 1080961229026295952) (lf 109963645616186) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 7315497035) (lf 9076870067985174806694)) (node (node (lf 2214830101) (lf 3342661) (lf 2214830101) (lf 2214830101)) (lf 8120639529) (lf 1744981) (lf 132507057873125)) (node (node (lf 99517413531813) (lf 3342703) (lf 99517413531813) (lf 99517413531813)) (lf 8523341871) (lf 68725718605909) (lf 132507057856721)) (node (node (lf 129204361715875) (lf 1105937) (lf 129204361715875) (lf 129204361715875)) (lf 8412670172896167501956) (lf 6778806307) (lf 139104060407996)))) (node (node (node (node (lf 1089541) (lf 1153061708849987774) (lf 1089541) (lf 1089541)) (node (lf 11879686315) (lf 12483436602) (lf 11879686315) (lf 11879686315)) (lf 1477224663142154308) (lf 55531981545509)) (node (node (lf 1220629) (lf 3457321) (lf 1220629) (lf 1220629)) (node (lf 33538661834789) (lf 125358553464916) (lf 33538661834789) (lf 33538661834789)) (lf 6376005711) (lf 136904835670185)) (node (node (lf 12819095707) (lf 3359063) (lf 12819095707) (lf 12819095707)) (lf 105016045559963) (lf 8117540287063797563540) (lf 9298226494919463764140)) (node (node (lf 15503532199) (lf 3416479) (lf 15503532199) (lf 15503532199)) (lf 1597507) (lf 14832803997) (lf 2023603))) (node (node (node (lf 900799099506311300) (lf 3195139) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154468903) (lf 16644186232) (lf 3154468903) (lf 3154468903)) (lf 128107668971721) (lf 1062977070778040516)) (node (node (lf 466965) (lf 3309875) (lf 466965) (lf 466965)) (node (lf 846777897163571364) (lf 16107995236) (lf 846777897163571364) (lf 846777897163571364)) (lf 14966972615) (lf 13355938164705535475754)) (node (node (lf 6644129827) (lf 3318163) (lf 6644129827) (lf 6644129827)) (lf 4094124061) (lf 52233044189259) (lf 132507192090799)) (node (node (lf 10920724719606218129416) (lf 1089553) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 8338874188302428700867) (lf 17114587295) (lf 25233924152))) (node (node (node (lf 1417373) (lf 3244301) (lf 1417373) (lf 1417373)) (node (lf 16040583343) (lf 139649252048936) (lf 16040583343) (lf 16040583343)) (lf 120410282221763) (lf 135805726957799)) (node (node (lf 120407194820755) (lf 3408193) (lf 120407194820755) (lf 120407194820755)) (node (lf 135252682408102) (lf 138555109113976) (lf 135252682408102) (lf 135252682408102)) (lf 696403) (lf 1071985919098699946)) (node (node (lf 55528357437477) (lf 3359083) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021045) (lf 121510733373595) (lf 9372026984762365821102)) (node (node (lf 1400875) (lf 15435874309) (lf 1400875) (lf 1400875)) (lf 125907571876035) (lf 17248755873) (lf 208915598770236))) (node (node (node (lf 927837191354318982) (lf 3162395) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3557187619) (lf 126456320278586) (lf 3557187619) (lf 3557187619)) (lf 6241755205) (lf 128108608659625)) (node (node (lf 6241624093) (lf 3424585) (lf 6241624093) (lf 6241624093)) (lf 136901614280873) (lf 51132995510293) (lf 139104127639781)) (node (node (lf 6641602578041397330052) (lf 3424627) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12819325087) (lf 68725718556749) (lf 132507057660081)) (node (node (lf 1053937981860438178) (lf 12483354682) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5302198343) (lf 7181459523) (lf 210015244632158))))) (node (node (node (node (node (lf 141841429446660) (lf 1720444884026638398) (lf 141841429446660) (lf 141841429446660)) (node (lf 3288703019) (lf 15436144742) (lf 3288703019) (lf 3288703019)) (lf 6912860231) (lf 15369789635)) (node (node (lf 663569) (lf 3178789) (lf 663569) (lf 663569)) (node (lf 12148170915) (lf 139650460008506) (lf 12148170915) (lf 12148170915)) (lf 14832738507) (lf 136904835915945)) (node (node (lf 14832345243) (lf 3342667) (lf 14832345243) (lf 14832345243)) (lf 33539064487963) (lf 1531274456545656852) (lf 139104396091621)) (node (node (lf 1368103) (lf 3375481) (lf 1368103) (lf 1368103)) (lf 17114325151) (lf 14832853205) (lf 9445818464107210014896))) (node (node (node (lf 1122437) (lf 17249067261) (lf 1122437) (lf 1122437)) (node (lf 12685025453) (lf 14630469649) (lf 12685025453) (lf 12685025453)) (lf 114912455614661) (lf 13134568224772871192612)) (node (node (lf 10182981059645553156100) (lf 3260715) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 11363464596172608782356) (lf 138552693194836) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6375989319) (lf 9150666052579047833768)) (node (node (lf 270365) (lf 3359067) (lf 270365) (lf 270365)) (lf 105015911276699) (lf 6376022087) (lf 61030076833839)) (node (node (lf 8486285992611741450374) (lf 3359103) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5033746499) (lf 9298154428528259072156) (lf 17114800375))) (node (node (node (lf 630789) (lf 3326211) (lf 630789) (lf 630789)) (node (lf 7449600047) (lf 98967321215016) (lf 7449600047) (lf 7449600047)) (lf 8560262142083443769480) (lf 1892455)) (node (node (lf 1269787) (lf 3473717) (lf 1269787) (lf 1269787)) (node (lf 12819308723) (lf 16108011622) (lf 12819308723) (lf 12819308723)) (lf 1513254010252525584) (lf 131407546245323)) (node (node (lf 11476983971) (lf 3391845) (lf 11476983971) (lf 11476983971)) (lf 68723570860077) (lf 50033349713947) (lf 140203907735727)) (node (node (lf 128104984289445) (lf 12080685108) (lf 128104984289445) (lf 128104984289445)) (lf 55530505150531) (lf 14967087313) (lf 141303956185273))) (node (node (node (lf 647185) (lf 3211535) (lf 647185) (lf 647185)) (node (lf 11215841098488869093392) (lf 125356405981236) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 129207314800843) (lf 131407143526567)) (node (node (lf 981886983818403986) (lf 3359043) (lf 981886983818403986) (lf 981886983818403986)) (lf 8120639541) (lf 6107586627) (lf 68726792478797)) (node (node (lf 88255274414894044026257412) (lf 3195245) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 851282596235411612) (lf 999920078253867210) (lf 132507192107217)) (node (node (lf 10994736874783114616866) (lf 1966213) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125907840344261) (lf 1153043565163184288) (lf 141304224653501)))) (node (node (node (node (lf 1204359) (lf 141304358887615) (lf 1204359) (lf 1204359)) (node (lf 3288703013) (lf 16912539772) (lf 3288703013) (lf 3288703013)) (lf 127007486189767) (lf 15504007331)) (node (node (lf 1712273) (lf 3162407) (lf 1712273) (lf 1712273)) (node (lf 1466515) (lf 126457259802696) (lf 1466515) (lf 1466515)) (lf 15906513101) (lf 132506789388457)) (node (node (lf 12684861589) (lf 3342673) (lf 12684861589) (lf 12684861589)) (lf 11584834534455804051498) (lf 121510330785941) (lf 139104396091565)) (node (node (lf 1324083581899038754) (lf 3473785) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 4228259873) (lf 121510733455565) (lf 9445818463007429755056))) (node (node (node (lf 1122439) (lf 141304224751857) (lf 1122439) (lf 1122439)) (node (lf 15906349229) (lf 15435874321) (lf 15906349229) (lf 15906349229)) (lf 128107132035271) (lf 128108474425509)) (node (node (lf 117110136348821) (lf 3178801) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916265447603) (lf 128657491050586) (lf 103916265447603) (lf 103916265447603)) (lf 14027448523) (lf 61030211084363)) (node (node (lf 2617548835) (lf 3539291) (lf 2617548835) (lf 2617548835)) (lf 855787295844221082) (lf 188022797254726) (lf 69826438291503)) (node (node (lf 22542605918217) (lf 3473791) (lf 22542605918217) (lf 22542605918217)) (lf 14161584323) (lf 69825364451407) (lf 2089207))) (node (node (node (lf 9887797121271134814212) (lf 3482023) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12819243183) (lf 119858042454056) (lf 12819243183) (lf 12819243183)) (lf 58829979639883) (lf 1612349146651181126)) (node (node (lf 87421711769747) (lf 3391803) (lf 87421711769747) (lf 87421711769747)) (node (lf 16577405095) (lf 16108044394) (lf 16577405095) (lf 16577405095)) (lf 16174948559) (lf 131407411962059)) (node (node (lf 15235113123) (lf 3539301) (lf 15235113123) (lf 15235113123)) (lf 8389107765) (lf 12765561280206010400794) (lf 140203773485263)) (node (node (lf 128105521225897) (lf 13422862408) (lf 128105521225897) (lf 128105521225897)) (lf 55531042054213) (lf 14967054497) (lf 1153058410315186360))) (node (node (node (lf 1695889) (lf 3326223) (lf 1695889) (lf 1695889)) (node (lf 132503030833321) (lf 136351522422836) (lf 132503030833321) (lf 132503030833321)) (lf 1053962173263995074) (lf 8781695141208057757862)) (node (node (lf 1946378261) (lf 3490115) (lf 1946378261) (lf 1946378261)) (lf 466985) (lf 14698569923) (lf 13429720636300764741676)) (node (node (lf 99517413499043) (lf 3211631) (lf 99517413499043) (lf 99517413499043)) (lf 1135011022027194524) (lf 999919527894007962) (lf 141303419363537)) (node (node (lf 129204227498147) (lf 16912523388) (lf 129204227498147) (lf 129204227498147)) (lf 8412634141899923931268) (lf 6913040483) (lf 140754468831420)))) (node (node (node (node (lf 1597587) (lf 140203773386943) (lf 1597587) (lf 1597587)) (node (lf 7315234853) (lf 12080021521) (lf 7315234853) (lf 7315234853)) (lf 1035941177416278150) (lf 1876069)) (node (node (lf 12013756563) (lf 3375401) (lf 12013756563) (lf 12013756563)) (node (lf 33538930286643) (lf 138551887888456) (lf 33538930286643) (lf 33538930286643)) (lf 8707854109071898132676) (lf 136905372803273)) (node (node (lf 10805829787) (lf 3473749) (lf 10805829787) (lf 10805829787)) (lf 11584834533905444192282) (lf 119311307415701) (lf 9298240007368016167084)) (node (node (lf 127004935774371) (lf 3219847) (lf 127004935774371) (lf 127004935774371)) (lf 1441185969645944864) (lf 139103053766813) (lf 203416228479026))) (node (node (node (lf 4899282953) (lf 1157564759124410608) (lf 4899282953) (lf 4899282953)) (node (lf 3288719399) (lf 1966097) (lf 3288719399) (lf 3288719399)) (lf 128107132035269) (lf 130307766132901)) (node (node (lf 954862087519248516) (lf 3162419) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 103916265447573) (lf 139652607492186) (lf 103916265447573) (lf 103916265447573)) (lf 13893198023) (lf 59930564976683)) (node (node (lf 2886000675) (lf 3277149) (lf 2886000675) (lf 2886000675)) (lf 1548349) (lf 16711885001) (lf 132507192090855)) (node (node (lf 10920724719606218145828) (lf 1106053) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 15235342531) (lf 17114587355) (lf 25233924152))) (node (node (node (lf 1286277) (lf 3178761) (lf 1286277) (lf 1286277)) (node (lf 16040452267) (lf 16107503656) (lf 16040452267) (lf 16040452267)) (lf 12175328519692063703115) (lf 1612349146650951718)) (node (node (lf 120407060603027) (lf 3309887) (lf 120407060603027) (lf 120407060603027)) (node (lf 1107989974287270054) (lf 16644964472) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 16174948553) (lf 1071986469458690218)) (node (node (lf 55528088969251) (lf 3457383) (lf 55528088969251) (lf 55528088969251)) (lf 68723570810909) (lf 122610379350171) (lf 9372026984762366017742)) (node (node (lf 8560118005452542083208) (lf 14630821978) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 97926681115943859833552900) (lf 17248788697) (lf 2072701))) (node (node (node (lf 1433759) (lf 3424537) (lf 1433759) (lf 1433759)) (node (lf 1080961228892078224) (lf 116560715481146) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 5436448837) (lf 132506789404901)) (node (node (lf 6241394717) (lf 3342663) (lf 6241394717) (lf 6241394717)) (lf 12416622761) (lf 51132995625029) (lf 139104396091627)) (node (node (lf 125905692598437) (lf 3482023) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705583) (lf 51133398294557) (lf 132507057856689)) (node (node (lf 129205167055019) (lf 1187975) (lf 129205167055019) (lf 129205167055019)) (lf 1630279) (lf 7181492323) (lf 1153060608667254972)))) (node (node (node (node (lf 73733) (lf 1153061708313116862) (lf 73733) (lf 73733)) (node (lf 11611234469) (lf 13422362641) (lf 11611234469) (lf 11611234469)) (lf 12101424440460528091144) (lf 59930162274341)) (node (node (lf 3557007381) (lf 3506473) (lf 3557007381) (lf 3557007381)) (node (lf 33538661834773) (lf 126458065109076) (lf 33538661834773) (lf 33538661834773)) (lf 7449747535) (lf 9150666052579048063176)) (node (node (lf 14966579355) (lf 3408215) (lf 14966579355) (lf 14966579355)) (lf 103916399648939) (lf 990910679573217428) (lf 9298240007367613317292)) (node (node (lf 11745419427) (lf 3441021) (lf 11745419427) (lf 11745419427)) (lf 4765294659) (lf 16980353229) (lf 1859795))) (node (node (node (lf 237585) (lf 3219847) (lf 237585) (lf 237585)) (node (lf 4228243499) (lf 16912449553) (lf 4228243499) (lf 4228243499)) (lf 8560262142083443769540) (lf 1062977070778040484)) (node (node (lf 270345) (lf 3326259) (lf 270345) (lf 270345)) (node (lf 846777897163571348) (lf 136354743648356) (lf 846777897163571348) (lf 846777897163571348)) (lf 16040714439) (lf 13355938164705535279146)) (node (node (lf 11208532131) (lf 3342687) (lf 11208532131) (lf 11208532131)) (lf 8389107771) (lf 51133398278219) (lf 140203907735783)) (node (node (lf 97318121824421) (lf 1187973) (lf 97318121824421) (lf 97318121824421)) (lf 1613893) (lf 140202699612367) (lf 25233924152))) (node (node (node (lf 1679517) (lf 3260685) (lf 1679517) (lf 1679517)) (node (lf 8781505959783715651750) (lf 102266661453876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206375243971) (lf 131407277777063)) (node (node (lf 120409073901723) (lf 3440961) (lf 120409073901723) (lf 120409073901723)) (node (lf 135252682358950) (lf 139654620758136) (lf 135252682358950) (lf 135252682358950)) (lf 6107603027) (lf 1941613)) (node (node (lf 55528894308389) (lf 3391851) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021037) (lf 122610245066955) (lf 9372026984762097385646)) (node (node (lf 58827831877675) (lf 15436128358) (lf 58827831877675) (lf 58827831877675)) (lf 117111747289283) (lf 17248690337) (lf 208915598639164))) (node (node (node (lf 1187857) (lf 3195163) (lf 1187857) (lf 1187857)) (node (lf 3959840803) (lf 128655343566906) (lf 3959840803) (lf 3959840803)) (lf 7315497029) (lf 136905372803303)) (node (node (lf 85837127663781805736280084) (lf 3457353) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136351858458792) (lf 1531274456545771588) (lf 130307900350669)) (node (node (lf 8412490009117514285188) (lf 3473779) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 17114325179) (lf 68725718556701) (lf 141303419314385)) (node (node (lf 1053944579064430763) (lf 13422878792) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56630151028807) (lf 7181459491) (lf 210015244632126))))) (node (node (node (node (node (lf 1204357) (lf 141304358953199) (lf 1204357) (lf 1204357)) (node (lf 3020251173) (lf 15704580202) (lf 3020251173) (lf 3020251173)) (lf 12027736546106405347394) (lf 15369789603)) (node (node (lf 1187977) (lf 3195173) (lf 1187977) (lf 1187977)) (node (lf 12148170899) (lf 116561655005256) (lf 12148170899) (lf 12148170899)) (lf 15906480331) (lf 128108608430249)) (node (node (lf 10805813397) (lf 3408207) (lf 10805813397) (lf 10805813397)) (lf 34638576115755) (lf 119311307530437) (lf 132507057823949)) (node (node (lf 56627600613411) (lf 3408249) (lf 56627600613411) (lf 56627600613411)) (lf 1144019321196232862) (lf 14832853197) (lf 8892402629997261095088))) (node (node (node (lf 1220741) (lf 141304358969585) (lf 1220741) (lf 1220741)) (node (lf 15906250925) (lf 14630920282) (lf 15906250925) (lf 15906250925)) (lf 119310502125765) (lf 1603340847750348836)) (node (node (lf 99516339626131) (lf 3309867) (lf 99516339626131) (lf 99516339626131)) (node (lf 11363446580124630417428) (lf 139652204838996) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7449731143) (lf 9150666052578913616040)) (node (node (lf 10805829789) (lf 3391835) (lf 10805829789) (lf 10805829789)) (lf 105015911211163) (lf 778323) (lf 69826438324303)) (node (node (lf 1384489) (lf 3383707) (lf 1384489) (lf 1384489)) (lf 97322144410151951708749891) (lf 1826911) (lf 16712130791))) (node (node (node (lf 368669) (lf 3350935) (lf 368669) (lf 368669)) (node (lf 91277957943850287122169894) (lf 102265856147496) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8560262142083443753096) (lf 61029808365639)) (node (node (lf 50031738724379) (lf 3506485) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416606375) (lf 136354877866086) (lf 12416606375) (lf 12416606375)) (lf 14027448525) (lf 131407546245291)) (node (node (lf 12013854883) (lf 3424613) (lf 12013854883) (lf 12013854883)) (lf 68723570860061) (lf 12765570287955625001034) (lf 140203773485287)) (node (node (lf 101716168319113) (lf 12482723845) (lf 101716168319113) (lf 101716168319113)) (lf 55531042021443) (lf 17248805085) (lf 141303956054201))) (node (node (node (lf 148439304618000) (lf 3244303) (lf 148439304618000) (lf 148439304618000)) (node (lf 97318524526761) (lf 126455917625396) (lf 97318524526761) (lf 97318524526761)) (lf 129207314768067) (lf 131407143297191)) (node (node (lf 981886983952621714) (lf 3391811) (lf 981886983952621714) (lf 981886983952621714)) (lf 3825639465) (lf 14698586323) (lf 68726792478765)) (node (node (lf 95119098552483) (lf 3309933) (lf 95119098552483) (lf 95119098552483)) (lf 1135011022429913260) (lf 999920078253867162) (lf 141303419363561)) (node (node (lf 102816082665643) (lf 16643981317) (lf 102816082665643) (lf 102816082665643)) (lf 125908377215173) (lf 1153043564894748832) (lf 141304224522429)))) (node (node (node (node (lf 1335431) (lf 141304358756543) (lf 1335431) (lf 1335431)) (node (lf 4094042157) (lf 17046757502) (lf 4094042157) (lf 4094042157)) (lf 127007486173379) (lf 15772442819)) (node (node (lf 10403094675) (lf 3211559) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 128656283091016) (lf 12550824099) (lf 12550824099)) (lf 14832738501) (lf 136904835899593)) (node (node (lf 14832345237) (lf 3375445) (lf 14832345237) (lf 14832345237)) (lf 11584834534455804051482) (lf 117112149942421) (lf 139104127590605)) (node (node (lf 1324114368627269666) (lf 3506553) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 4094042145) (lf 139103053766869) (lf 811091))) (node (node (node (lf 1368199) (lf 17249050873) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486564) (lf 15436226662) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128107668906183) (lf 130307497681093)) (node (node (lf 810733704834072708) (lf 3211569) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101716973740197) (lf 16107913306) (lf 101716973740197) (lf 101716973740197)) (lf 14027448519) (lf 61030211084331)) (node (node (lf 2885984291) (lf 3178845) (lf 2885984291) (lf 2885984291)) (lf 855787295844155546) (lf 14564368585) (lf 13503516619794991923246)) (node (node (lf 26940786663433) (lf 3506559) (lf 26940786663433) (lf 26940786663433)) (lf 15235326147) (lf 8523604047) (lf 2023655))) (node (node (node (lf 1286289) (lf 3514795) (lf 1286289) (lf 1286289)) (node (lf 16040468655) (lf 125355600674856) (lf 16040468655) (lf 16040468655)) (lf 58829979607107) (lf 1612349146651181094)) (node (node (lf 102815008792731) (lf 3440955) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819259559) (lf 136355146301546) (lf 12819259559) (lf 12819259559)) (lf 14027432137) (lf 131407411765419)) (node (node (lf 8338730055520019054755) (lf 3359079) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8389107757) (lf 12765570287405265141786) (lf 140203773485231)) (node (node (lf 6789194545579406164104) (lf 14227767301) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042086981) (lf 17248805073) (lf 1153058410315055288))) (node (node (node (lf 1302663) (lf 3178773) (lf 1302663) (lf 1302663)) (node (lf 797232803100295312) (lf 138550545711156) (lf 797232803100295312) (lf 797232803100295312)) (lf 1679437) (lf 9076843046387410583718)) (node (node (lf 4093878299) (lf 3195205) (lf 4093878299) (lf 4093878299)) (lf 8120639529) (lf 14698569875) (lf 13429788191944845393964)) (node (node (lf 125905692565667) (lf 3285391) (lf 125905692565667) (lf 125905692565667)) (lf 1564735) (lf 1810525) (lf 141303419363505)) (node (node (lf 129205167038635) (lf 17046683653) (lf 129205167038635) (lf 129205167038635)) (lf 8412670170696942895236) (lf 7181475939) (lf 140754468700348)))) (node (node (node (node (lf 1597603) (lf 1153061708850118878) (lf 1597603) (lf 1597603)) (node (lf 7315365933) (lf 12080783412) (lf 7315365933) (lf 7315365933)) (lf 1035941177349128326) (lf 59930162520133)) (node (node (lf 14161240211) (lf 3408169) (lf 14161240211) (lf 14161240211)) (node (lf 31339638579237) (lf 139651399532616) (lf 31339638579237) (lf 31339638579237)) (lf 1695823) (lf 136905372803241)) (node (node (lf 12819112095) (lf 3490133) (lf 12819112095) (lf 12819112095)) (lf 105016045559987) (lf 121510330671253) (lf 8855504637150434525356)) (node (node (lf 11745435815) (lf 3375485) (lf 11745435815) (lf 11745435815)) (lf 1441185969377509408) (lf 14832804045) (lf 2023651))) (node (node (node (lf 9740205152083120300036) (lf 3162371) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 4228259887) (lf 1966225) (lf 4228259887) (lf 4228259887)) (lf 128107668906181) (lf 128108474179749)) (node (node (lf 270357) (lf 3195187) (lf 270357) (lf 270357)) (node (lf 103915996881045) (lf 126459138850916) (lf 103915996881045) (lf 103915996881045)) (lf 14966972619) (lf 61030076801099)) (node (node (lf 3422871587) (lf 3342685) (lf 3422871587) (lf 3422871587)) (lf 4094124085) (lf 136354006204616) (lf 140203907735787)) (node (node (lf 10920724715757726105608) (lf 139269) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 14161633475) (lf 14967070879) (lf 25233924152))) (node (node (node (lf 1417349) (lf 3178765) (lf 1417349) (lf 1417349)) (node (lf 12819226791) (lf 136350717116456) (lf 12819226791) (lf 12819226791)) (lf 120410416455883) (lf 13208364209366475784230)) (node (node (lf 120409073885339) (lf 3350935) (lf 120409073885339) (lf 120409073885339)) (node (lf 135252682408114) (lf 16913399932) (lf 135252682408114) (lf 135252682408114)) (lf 8855378520966094717072) (lf 1071986469458493610)) (node (node (lf 55528894275619) (lf 3506535) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665325) (lf 121510733439179) (lf 9372026984762366017710)) (node (node (lf 8560118009301034123400) (lf 15301640197) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 112713432342723) (lf 17248788689) (lf 68726792364093))) (node (node (node (lf 1695903) (lf 3473689) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 119859250413626) (lf 1466419) (lf 1466419)) (lf 6241787981) (lf 136904835916005)) (node (node (lf 4093878293) (lf 3375433) (lf 4093878293) (lf 4093878293)) (lf 16711622837) (lf 51132995624981) (lf 132507057873101)) (node (node (lf 125906229469349) (lf 3359091) (lf 125906229469349) (lf 125906229469349)) (lf 1432213954964701230) (lf 68725718605901) (lf 141303419347153)) (node (node (lf 129205167022243) (lf 11275395112) (lf 129205167022243) (lf 129205167022243)) (lf 4899528771) (lf 6913024067) (lf 2089087)))) (node (node (node (node (lf 172037) (lf 1148553160883421374) (lf 172037) (lf 172037)) (node (lf 12684992683) (lf 13422960712) (lf 12684992683) (lf 12684992683)) (lf 1477220814650114056) (lf 1603340847750594628)) (node (node (lf 5704491029) (lf 3522857) (lf 5704491029) (lf 5704491029)) (node (lf 29140480991253) (lf 128657088397396) (lf 29140480991253) (lf 29140480991253)) (lf 5302214727) (lf 9150666052579048063144)) (node (node (lf 14966841503) (lf 3424599) (lf 14966841503) (lf 14966841503)) (lf 103916399648923) (lf 972894631594852500) (lf 1957999)) (node (node (lf 127005338427555) (lf 3473789) (lf 127005338427555) (lf 127005338427555)) (lf 5033730115) (lf 16980353181) (lf 1859763))) (node (node (node (lf 368657) (lf 3227907) (lf 368657) (lf 368657)) (node (lf 7449468971) (lf 16912621692) (lf 7449468971) (lf 7449468971)) (lf 7969930299079227113608) (lf 1044961022799544484)) (node (node (lf 466953) (lf 3375413) (lf 466953) (lf 466953)) (node (lf 828761849185206420) (lf 138553766936676) (lf 828761849185206420) (lf 828761849185206420)) (lf 16040845519) (lf 13355929156955920744490)) (node (node (lf 11476967587) (lf 3514795) (lf 11476967587) (lf 11476967587)) (lf 33539064504365) (lf 51133398278171) (lf 132507192058063)) (node (node (lf 128104447402149) (lf 11274616837) (lf 128104447402149) (lf 128104447402149)) (lf 46734143692867) (lf 140202699612319) (lf 141303956300009))) (node (node (node (lf 1679533) (lf 3293453) (lf 1679533) (lf 1679533)) (node (lf 1450033) (lf 109963242962996) (lf 1450033) (lf 1450033)) (lf 129207314784459) (lf 135805324288167)) (node (node (lf 120409073868947) (lf 3473729) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515577) (lf 139654889193596) (lf 1515577) (lf 1515577)) (lf 5704933443) (lf 68726792478821)) (node (node (lf 55528894341157) (lf 3441003) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021021) (lf 122610245066907) (lf 9372022478413690945710)) (node (node (lf 58827831894059) (lf 15704342533) (lf 58827831894059) (lf 58827831894059)) (lf 125907840311491) (lf 1153043565163249872) (lf 1711436585126035516))) (node (node (node (lf 139273) (lf 3244315) (lf 139273) (lf 139273)) (node (lf 1378133375302656034) (lf 16107651130) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 7315628109) (lf 132506789404873)) (node (node (lf 10805813403) (lf 3490121) (lf 10805813403) (lf 10805813403)) (lf 1531963) (lf 1531274456545771540) (lf 130307900350637)) (node (node (lf 8412526037914533249156) (lf 3506547) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200551866543) (lf 12839352759550854397980) (lf 141303419314353)) (node (node (lf 1053944578930204834) (lf 14228185172) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 6912811079) (lf 106993846205060452603936802) (lf 210015244501054))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x17ac27387a297ef0a045fb400193860a04000879104fe2eec1b889d70ffe1ff42d5872113a6277c2738c8b8c061e8a644c7b3130a261c4298849134a25143fe8c6d0e42275c4f189df18bb05dc34686030de618f2622c49b1889305e1408be106de2fde16e82d7030a2fda49cc99312712fe6033884710d921de62e8876975b1ea43e74b8186860c3a5aacc750ff523fe4a789a711ed21de5fc88770042007c29889cf182e270c60c8915122e21344278949118e0aac1538335069a0cdc13b879113d6271c44ec9b90046008400d8b550fda1fbc08286dd09260184312871113ad21de43b81230f52312c4e180230042007c00e87cf0f96315c17c89cb137e2e040dd8897113a212442788c1122223fc1558423069a130c4f585e90ade166428289ce9703008400f838f0556278c462867d0d1221344ed89d7129231b243bc01d003e030c43b884d11fa226c3d4802300421f3c62b82f9139626fc5c0841f036e06ec13083ff1759321e3cf86d4990b0dbc6084c838f261402640c1bb137d31fe39587fa98fb0bdc3e84c7b81be0cca63cc70700c1227e428889e98ef1bcc3c348999316226263acbc3128531ce12b838698e331943ee4c6f97ae2dda636c02300422ed2635c3e70c7530f63858c3c98d3030c633c879109e263c3dc4c6595d2230a5cccb9912ad318e574891298bb2fe462e4c618bda193262fc5ed0ca5317616f87a905da26fc3e6869713c5316e60c89ce98b3066c3354b3d85122cf260bcb85030a305a62bc7a90f961a544f14c55987e225a629c4bd0f1531463a88816989f095c03d4c4d8cfa1f2a625c2f70f9d312662188da988f06145c24c45893a1fea621c99b1181310647c8c3f9336251261ec70d00c130ee49f88788caf1c8432b4c3987c6146261bc7b5186b212c4c4487b932621ea619c98913162372618c69b179930be3ff84a90ff930b6141832c9857019c06588651853265443e4c27983e22fa612c67d0349308e3db8bc50ffd308629684a70ff5307e42989a50ffd2fde17a8bf7137d30761ad832c98370a2416b4c198046007c6094b559372006c5aa4c178f52008c010801f003a2e1417b87cf0a6214d44e789cb09b614044888849112e23e40db841f137e0ffc0cd89da982b0fa40304c1389b61402608c7a905020bdc16b4c0f867a1f72606c8c5036e302e426889a97e71fbc3f5836106c62fca604c82b13c5301e3888060980b1cf440c4c038fba30064c38bff933626625fec84913321f725fdc2f505ad2e2e011801f17152fe641989e297ef008400e8bf5973a06da5d8cbb111352f864db87b7130a214c4d287ff0ffa12a45f04bf38e1e01825f2c4e717c92fc65c382a297df21245f6c9870f6d2fae19b830c97d3119c2b64be785020bd41694be58b0a159a5f1c7fd10ca2f863968066919321444644bdf8f72261c4cd88c1054d2f7614082f505b12f6e427891697b3188c5ebc50117ab25244ba891497a7245c5e8c93f118d2f3e4cd8910979b0bec3e84bcb967623125e4c7bd178f1ff45e2c9851787269c4d24bc18bda2eea5dfc64d177b2dec4c24bbb804600843118bb996921ee25dbc3fd0c992ed62f68622976723f45d8c97513192d563f783310fda167c2498b54975f14c43e54ba5974a26925d6c9b70002019c0c788671123260c4484bab8042007c13c82a697530c34465c85311952e7644d884d17392e9e13b8794974b214c5d1c9850f712e861f38446973f19dc3e54b9d931a1ee25cdc98f1733107c5cbc84f11fd2e5637d87ec972714cc3e54b91880a14b4254864c971f247c4c589aa971b13842d484050a592e2e26e850097131cf43c54b878f722d1e5a388c09703008c00e8b80970b0a043d482f705b12e0e41987ca9703107c24c842296ff10142fa87230c992296440896f11492df613c834305452dee4d3894e96f3123c0304b77879a188a5bac5ed0c412dce26e879496a312145a84b718c7e18f4248870900c12dbe31f863d09220faa5aec4bd16b92db60fb86da96d71cd436d4b69922225142808623013605441604b678f4e1e8a5b2c5ef0dbe1ae25b1c5ef0dbe2bcc35c8b61932e2d7e4d3895a96bb096c03d4b5b8f4a209c40b4b598bde1b025abc48716ab08840304b53929e269c44a4b51890e1faa5a7c7a1063e159a5a6c6070f452d2e3a18823102d2d264a28b479336261a5a2c97512a92bbe57780049687033c1964b4182a2190259fc0df0acd2cf61be832c967721344a44b39879a13f2595cb2b12352c960ab8b24966f1eb43d14b3586fa207a599c28906592cc63d586090f452cbe41d8004965b212448884fe9657214c4874b2981420a92593c18505b92c96002815f16192c8e27784ed00312c862c98060963f0d7c57c4b1d8daa1b6c116848700c12c6e3d2882110352c664328859809a20f442c4b17907220dc0024b158c1e119c36c4b138c1e184400c4b1181462c3e0028b0d809a20dc4c9885696032c044314b0b85120caa584c7a510422062583c91b160b214c581c9850f652c064c9890895ff0fd42964afd90a60ffc4a7864c95f70df41954af98e061c040304af788ca16f42b24af58f3e1e6c5714af3869a1f6a578c40908c20eea577c067107626544324aed90ca019a575c7d915d3212c4ce4ae792ee269c4c24ae5875e0eac3694ae3833619ba570c2f10f6d) (ReplayFast.packedGroup 6 0xb6441e818510ca06e41308066961b00d420f842108ea2c3268ec09b1a3d2c36179815502b626e403e852f143e00d41e080c3000a04945864b69974e28ec3288a1302ba285c4a2891102a228cc51184db1a4a0a045b48d1d057e0aec04d833509fe0bcc3dc8989131e212c42788dd10f2348a5b4ca3312221944509815b02aa057450b8945144634942f784db050205444dc807d00da014c02789bd1a3215bc69482c116d202c41e380150126023c002846b106e20e442b804d0aea15ac5134d199a4a346427f83c71a3534a65198911128a1944509815b02aa2e9c51d85ef1446349416f8d29147e0cd43dc898f109e21e44c4884b11ba15bc691861f1a6328dc697c6dd1a5b20c43f54d2382aa056c4dc807d078e13ec00288371072215c02681251a4534ae0d883989a53288c69284db0bde26e403e86df0c3e0f1c68d84ff0afa2c3a693c6df0fb534962f786e1079e187a691c3990362030a690c04f137a0aec1618287016134662f7861f0a0a13f43708d20974f1944509815d142e25e44a2891102a2346417b8ba69a43137c68d4ba79a3a2e9c5114d1f85020afa5d3ca330bde187c36e86df147e28dc68a858f0a26289c15f84e1174d347626d82810a02026c15f4ce1811a022c36e8ce09a33346429a8a1e9a3726e403e809f161d34661e68d178a62288a68ac82d0fd5343641087ea95fb0df450d46518ca228bc0a8808b010e343457e4d118e3e19a2686c681146d2c6658c806697130234045805300a21cf45c4871b0f0d2bf60cd81d28ca328dc4cc8151146617bc3288afd0f8e28ec3d9898510a6253c4d28d0d142e055c6888a430e4226e4045808700fa193c326818503a61a6450f83f907fa1ff41208aee9a271b0435d847308a134464118a3f1a1f1b7c5794d0d94660bd457ec5ef0116021c0e781d9030a1f0c34c8a3b143e1ecc4c28853129e342a328c151146617bc046808b010e194436e87890f1a1c7c34b869914762bf40e781850c9e2c16582894e95fb28ec50f85ef05be2bf43dc4d09813a0a92683c0a1182519464a28151146617bc30f8d0714760bc451985ef02a20ef43288a1f1a0e28ec3dc898510a6253c1e08c171a12342e1ff86529a131c9409681a7137206344478b2f907a2cba683c08b010e1a5c17c81d88ca3023404580870d321e2c0e9844103b21c7c0c283f505be19444a78853130a1ee417c8a3a9a0b074c38f81850c9d340e1be82dc9a030b9413c8337054533fe0a886dd16e92e26046808b10462e2267ec36f05b933ee05082aa99f3066c16e4cf790ae013267acaeb131133ce26d80a109fd33c61e6861e99df08fc0f14ced86de0caa675c0a119d32f5c30f4ce787fe14b2672c6df0fb1338e66b891099bf337c4c74ce18f1a28da66fcbdb09fd33761a687dc95fb2bf44c24cdb8fb233664cc8cd7909233564c387b299a70f3430f8bd509f93346033872f10d624ec4b84ccf8f460edc65e85570fd533360ee81e10a92151c063844f08962c3a665cbcb0c4120061b888009993264c48043698756120c1f8436786d2016c1b34cc789ce159a662c7ef0fda168c61e4cc38336075a660c48d091218ea65fc741033e19aa65ecb5108d132ee24980610b3e1c6a65cc48f07d532de24783f0996b1d043c54cb380a2014c046871b0f1932c6300863e995f0b9c590c0350185256e2ca8b208a831f7c4cb885312b625dc35c85410f2932b6206866899570a0416b4ca98cfe19aa653c7b919223062652c2e50f71328e5a487b2994309ac3c54c9f8f1a093c3c14c9d9356326e61a87b2993325d447e4c978dba18ea64ac59907ce148a649c9df0dbe275a648cbcf130d323e114806097332e643264c89830a0b62640c853123614b25f9c7d917c32f0c4cb4bc18e6e2d6a5ddcb8f0a59247e4c5891e96a7194c5a981b691832cac2964877934e246a436cb7b1285211e33e86890a4f149c4ed400190ee279c17880008a4f31b44eb400190ee00043cd89e70042007c29389c30f6e261c42488c1128a0a9c1558bab1775149e3d689ef13ce1ebc4ed89b9003e007400d87b7130e263c424884f122221e460c80c3139e2f044eb8527108e27ac2cc8bf2908f1edc4c6884d113621b44c3884913321f6c42389e28a4f279c3d789db003a007c3d687b7131e213c43c80c317c2149c4f54be193ce27bc3db898d109a226c4368987109226643ea87db108e20d2436c021003a0e2c1c78c891901211e5e089d70f6e2634426889b130a214c4d280450086008400e86dd181226fc0dd838d0ffa2f84390886d0dda211c4b44c098f2e2fde0bb868d0c7922762638494800321dc4f3800113de008400f801d0f6e261c4c78849109e23044888945133221e460c80c3139e048c6048bf713860a9c1558bab04ee1e4419a834d138e27ac412889c981326e44d9838506fa0e0c4e3807b0b72302440b84b30bca15bc2cc8c0f13d532362fa8c1787fe1932000c87713ce008400f87b7130e2124460894500020a9c1558bab04ee2eee3c88335069a271c4f5889d0a4f20c44f1400190ee279c3db89871092244460c89cf130a214c4d289c3050200044ed8bf706de1ffc2d589d309ce1e8c2f586011776275a000c87713ce1edc4c38849122230644e789c30502261442989a512ee305c432883d116e00045fb836f0ffe149c2d5879513a6)) (q (ReplayFast.packedGroup 6 0x23404383ff143e1a3c21f8a2b077a34660ae8bb498971ea4625489b8ade01b40348053009e15442d285c11ae220942e18d7b1a32226a6bbc8771309226e51187990f42360c16f87ed1aee353c04d80a1142e0b040a88d851afa2634426889b01720b7417a8185036e284a6c2c7ed0f32169c40a8d851236214c4c28d7c9aef288c3cc87a11b06169c6c389111092261c4878853123620641968a1b1afa285c19b8d769b0f243c429891b0b4e20546c2c79d0f32288c26d808d010e014c4de852d07ea0b243398a2f07fe287c21f84450c660eb41f84d838f9e28ec1788d731b03353c5f7cbef122135ce04d80a1057a285a68cc5511af6014c02785c30b4a01a403685c1104a35c451387a10f3a1e6451185a70ade1fa46b982d710321c7c0368ccf1b02246c429890f1a3233cc50b4d19923a212449384db137201f4035805106b60acc50d81f90db228cc666891d109225e44ae891b10a6250c48784fd077a190451585ef16e61aec13e86e31a31360640c833500d627d46bb8a1705ba0bd40d28d7f8e7a28da6bec2df18961ee451d4d7789b602846a78bd31aed35ee034804f1af3025c0714d77811a021c03589f500a20b7c15282790a5a286c1fa82dd066607ec3a38a2f034a0ffc0e08445143d35ce3cc8a2300a2013c6b98a3b189635d61be83649ae70cd41b782f10f6e261c4c488491096244446e8d4f016e0e4a6b8c017002615442784d41811a022c39b86f50f11338651985ef0ca2335c67086211286214c4a78d610f4a350430a808d0116021c02989bd104e2e243c58a2f0e3e19341fa83ff143e14cc2208a2307e20eb405083af142e359614087a299c3338451b4d6199ae35043288a330bde290c29a8531143e288c05084db079a2ddc50b89431292214c42689a5122a13f42b78a37011a022c04488330f16179438f85a7190a201268bc71f0f0d335e3288a330bde345c5218a370d2a358450f862110da335a6afc5b50bc932ce34a8cb3143d345e3288a330bde357c51b8695143e2ddc68b4d5f9286214c51b86950cfa287c5178d5f09b2136c2708a231aca289a6b7c4db09f935b638f864c9ad7022c0438d6985f2330a6a0c5351a81359e38f87fa9a83287c51986511a82345a6b2c7a5143e1fd43288615146601a40298051009e26f44138d650e36163c29087ef07da0eac1d780150ad61e8c18f80e09acb17bc046808b0f1a1e2434b867d0e3e284c517803507fe19344a7885311ee250c20f8621077a1b7c290858f147d358e16b836f0ffd3586519808d011601b403586dd19c21f0c33e875f0f11357e1ff88270f4a28cc2f7891b129e14b432685a70e3e205a6aec2f905b1338636f8ce1105a28fa6a0c5ef09b60f3463748e1866a1fca3fac09b0ca21fd46a088e11475218e17d87cc907320e443180669967014c02886150e3628cc2f7808d011632cc3c4867d0e3e305c5174d5b8116021c16f8cc295cf1e5457387b899af19f466b8a2e9ab306845c24d57834219ca6aac1a10cdd354e2c487ee928b1edc4c38849128a18826a8c7170fe535363288a331a8f17bc31047f594661b7c51f8a3710621fd247ec46b0ad91fd647e86dd14661b7c51f8a371a8a0234045806d00d633843c487f50ebe144c33f867d0a6d351641187ec91fb026c51988fd1476351c36e86df147e28dc6a2835b14362b844c2898710a621244d289111a9a290c6a4856f0a26288c6a7c4db09fd3536046808b06e21ff438f8d4b90621e226a4c8230fd5351647e8a3b066a026c3288d449a8f23f451d86511a81351650b82eb1a872e1c1554d41946617bc69fcca30c412da667883cd17ad23f619a8615011a022c02789bd16d223f436e8a37105a1e3468a87c10cfa144c05a80b10562004c00a80931a7b184c3d148fd813623863288a330bde23f2428c85111c134ee4a1862099af0ffc612c7210c992da63288a330bde28fc36f8d27133a212c4a3862091fb14d42988a1f1446136c1e68bd70c49194630a808d0116014c02881510ca221244d488fd1476335c5b48a1302ba285c612828305760d6c38d87a905ae0dbc1be8a430ffa1c7c51b8d3990661e22694cc630fbd30960a88b691426057450b8d2902a201ac03489f500a2013c4de828105760dac3d48b8505ae0e1c41087cd0a6202c451b8013184934a60a88d1e99af23f451d8cd705ee285a66bc15d05f2284a5d3c7a90f992da6045808703b21a5c51b4ae995d2251a41ec2f7107923f666b8650909f1c84327483b85e61ef2328ca33133219445098ba714762da441d884f02ba285c19a82df0f72263442688fd1312212c46e898510a6253c0aa815b128a17bc6938a3f06b6286c69485ef137201f4092852f143e00d469c4d2987260e641b783710352290c51b87ad1046206438f873d0c9e28ba427c6511426057450b8151109e21e614082c0909f2e9c51d8651142620ec16f87b9131e213c43c898d109a23f45b4815502b6251451985ef137201f404d8d29018604942978a1f1a7334cc00288371072215c0268d378dc234d61e5861e9a670f041fb841e9a5319445098b69006a348e2978a1e961b138c58b483d85020aea41dcb69174e28ec3288a1302a2057450b82f30f72263c4278879131a213447e889b02aa26e403e852f143e00d414082bf01362c341ff83f707f628bc00287af1076) (ReplayFast.packedGroup 6 0x382184c71f0da90c16289808d0112013c029856f144e0c1418485a50bce26946bf87e70fc6290c4c48a3a9bd305741534de7968a24826f2c08d010e27d40368445088e0f6420b4de3978a1fea184c599061131363d38c4c9bc328bc3908a329bbf36643fd4ddd9bb228ea184c3050a26023404485e7061228dc41982f11475376e046808b0dba1b7c3c3873514650c26289808d060a02242f38a27147e15bc6ec8a3b0f6a261c51b899b1056266452187d90fba1b7419a83089bb320cc51b4dd7832a19aa6eac035036d300e19a8c029ba71c7c3fe4dd18cee19aa6e7ccd9181d37163008db38f5e19a26d1cae1147536861b783711b45364e2708ce693131ecc184c5ab09c2261c4c489851336262c4d389271356364c2a487ff04ee03141b783091b412e860468087174136464c589891075360e48d8a369aff20bc2f34d21877a2f463d98c9109f9269641285e692931a2c635491b8e0a0234045882d0d121e3248bc91717a20a92433c3710ff90c162ea8a270a26014402789bd00a615bc2708305147614c429a8a230b4a287c4338a2b079a13f44878915134e25d448d8925129e26944a48d7f148616ac296854716560fd42248a2f0f52359c6b086090cd219cc3e486850342284c0be86d30dba1fa4313815d1a42285a6bfc7a5102e1c7c6bf8a2f199f0ffc630495597761fea433c3051476014c02785310b4a14d450f8a23144e13842ea856f10ce290c2d58955142e01ac034856f0f520bdc14087cd1b0635cc1ad8387182125560508d4f1b06243c4d3891b134a14b41fa83ff0f5228bc3008d670cd1219e2ea8053009e0c1451d85310b4a144c3d2881b1446219c57e487d8026005c27848678f4a15bc17f88671a9e245c49f88c710fa285c171833704f20a9243ec2f71b221f32433c5130f4a205c035805100da026c0508a1705ee0a0415e82bf0f9a1fa40b886890cee18b466781f90db21d62182ca2709c21754289804f00a615bc18285ab0b52290c6d98a230b4a1eb440b881b06de0df41788a1b0e3e01f44dc87b9130e26344c4899b12ea262c488897912aa23746a784fd1afe28bc43e8a2b0bda0f3c1e387950c9e09f4002883f1a36260c19c8867072208d4033487d946e0234045887d0e0a287c345878c9b77219c0334db3944e0c142d58a430baa15bc2978599147e287c046808b146e21f46e28788977f1eb440b49018f5a206a43ec71f0e7a36ec517886587fe1ade5df87b2860b289c27085d500fa15bc1828a4305e21ee44c38989130a266c4c589a71222249c4bc89ab1236151c2a487fb0ffe14b412284a7074a019c432899510fa240c35b8a230b3228fc6d98a368d6f353c27e80ed08e2032422983090d6e1e5242bc6750c750c161788a2709c21754289856f0f72261c4cd8911060a16645118d4f09fa0ef44c289a7123614b41fa8989131623743d8808d010e14dc05b84410f5a205c40d836f07260cd43f68761146d0c1651384e1130a269c48d852d130e266c4bc8927133201f44dc856f147e1f643ee85470a9211cc19a80ef042e127c1d280c5009a215c59e8993143620dc4808305000a114c2fe879499af19dc66b8a2a9b9b0ffc6e5c52d124237264ba89550c99371e3468a129b7b1c7c3c44d5b85e6356c5094db7802a037c47e4db5887e287a659c2890f452d863d6881e90a72d8435d484d99b21f72425c3350fb921261a187dc8a2728dc2e38db7147e36d4426856f011a022c028804f0f5a212451d8dbd0cfa1a2434b8a2f1456284c2f685130fba265c4ce88531096253c4a38cb30e6e20643c4837d0dba0dac6d38621142e054441e4513909a36dc51f8335069a285c17b8c4b0502144c15e4dbd8f5a2eba424ca3f011a022c424871f0e7a1cdc6dd8a2f146636f43c68dc58dba336a6decdbd0f6521263d687b3130e21244cc87dd067a286c6e1c37d103136f64c2898710a621244a789990c9a1f641ff8dbc9b8328cc39b87889b7f300c3dc4dbd8dbe287c3458a2a9b771cf439b8a2f0bea28ca6dcc67f0d1628bc2f68a2a9b6f16644264db5909a01b403485850b8136ce046808b0f6a26144c38853109226944cc87fb0fb21c7c36e87889b632f843ee4daf97c21fea6d6cc37133936ae06285489adb0fd46b64da99b1a1e8a6d3c15d16e9369664e87fa9b472ccc50d4da1865a286a6cfc6770eb9367636e861e9b3702841534d999356254e4c589529b2f05741518bcb16ed36560508cdf99be1ee26c9c92512ee26942a387950ff611242f586b70e3e1b4c519489b8c121b4a426c5a70ade01b4034889b148617042e185890aaa213451f8a3b05e21ee44c2898710a621244d289990ffe33743ee836f06e2285c19a8c2d143536463448a369b1f01444de814102f5363600980150c25362e48e899b12f12cae26d83ff079a14b459584fc9b130234043806d13ea014c4de841707e211026c3c0a1142d226e44d8a2309b6169c2b7808d010e170c4268a3b05e21ee44c2898710a6212448d89110a5a353c27e83f5077a10fc50f80a107fe0f3450b8a2f14561eb46c2c2810c021e8a426c5c7175a288c2d3856f0b8e21326c1c4db0d1e19dc50f8a2f07fe35c64608d4e909b312c50b84db0142353c487891510a6213448d89490f520be450987cb1ae214b26bec15d055535c66b88a2f1af719f451b4d7187ea))) (q (q (ReplayFast.packedGroup 6 0x91a07ec8e301f9234e47188d2915724fc45548e9927e24aa473c93f12450e9e4ba83a6843325d410c479593021e52472c97f0f2922f64bd8794917725dc3ca48b992fa1e522ffc9410bfd12ae48384aa874f23ac1d348b791ce0e9a45ac8e9074d22ae47683a6915323941d3427f917a09fa441c8b904fd21ae45b827e90d322d413f4861917609fa123c8ab048d0866454821881fb220c07e406790d6019a42ec86900cd0136430804c90b7216c026484590ba0132002c8450009210e421800490832104002483f907e00125b6c61116d93a8e2f78b7290db17b44364e33806238ca6d4c0951b513a861758d949b6f13bc6db4837804220da714c5ed1c51195e2fa8656980b1eac6024e31806238c266bc28b19ad3a6e3d78e9a9c771ebc71d4c1d850630726c2c7af1b0932fe3068cbe96d718245b5426581060992052c01f01490596010816482c300840b041638042058a1e9c02307a50f4601183d087ab008c1ea44c5810a131201bc01d006d396610e8e5898ef19d463b4d419046350265cc02b197135ae3428d6a996f00ac65b44178062105a208c0310821104e0188412882b00c420a43ef80560fba26bc08d09ad02be01380ae8167009c05940b1804e02c2137c08b04dd09ce045827284eb022c13a4129811204a201cc02d007100ee016803a96bb00c45ae43eb80560faa05ac027016909c60458270830700a40c141a5805e06921f8c02b07e10fb601583ec87e700ac1f94181805206020bec02902f905fe014817e82f700a40bd4e078906381a1b4c02b06d13a7e34887d09d3b05a40b981fa906f17b42fb85f9000a058c41b899311093a6e1448e3a9d33017c1b64e9788ca159274ac4650db13a4e29b85de9d2311943694e8f897e12c43c54e8d8f0a12cc3c64e8b88ca18243a486d29d131194260496192ea25824ccc9990f6d3a1e363863c9d0b0a8c461c98b11853a0e2708bba9d0316ac54c495d9336257273fc7a5103139f60f3825c9cf70f9432149999332261a73cc11d065939de37b86f900c139d60f7832a9ce703e43ee4e71844207ea737c42108460e741ea4e6d86aa1f72735c09d06aa0a92734c0f90549217e026893b10bd399e2d58e6589c214b2731c7a10659398636e86409cbf17b454d4e5d8ade1592643cc87065523c64c188f09cb7026c15248ef932a23ba722c1511c89396609f81809caf051c0a2832a9cab0fd43344e5397c21f6a728c3351333266c4cc87da9c9f08741954e4d8e8e207a725c7210ff52c0658080669c9307dc1954e4787b618ea722c185039d390e34887cc9c830cd43ed4e3f89c22a6271ec3e50c7531e6199832b02062c7238ac70918f11c4e389805f0e2936a604b8da89c77066c16a4e3980ba016c38b4e3789ce163c3f78cc705b71594116810316a20182169c2db0f360b4a62cc7af18b1355630687af1aa938d63c88dc90ff935e614487a306560cc41bd8d789c67104425784bd0f0d38c61bd8b5c9c5f168c2d080609c5b16742cf80609c57017402f83649c531ed45de86529c4f0afc15d810d0161389619e8a7c96df2dbc015863e99a717b46694e2384ee1e8a710c69710c525e64bc87949c3f05ac31e4c419882107a627c02f189d38761be8d7a9c371d141bf88189c3309ac3a2878a9c2f009c015851e9673137459c4e158d12190a709c38510352dce1e68b730c3e2cec4be4e0982ba38246d34e11941601ea707c5670ad20edc2354e0d8bda17bc5614e0b820615aa704cbcb0545381e1d5846a90db1934436861e9c0b009c0868c3c9b171e546c5852c9c07009c015852095fb303c57e4e01945e37f451f8209147628ac182856f0b0a288c26d87b317a2261c1e6899b143e26643ec8a370cfe376a4b5c99312d537fe33f8a369bfb16241824dfb84f20a8a6fcc4fd17ab2f54311491190422442104c3050b120c142c282089bef1e9441387ca9beb33945194db594362bae2b78c0e928f2bac4a349a1811a021c1fa83ff1b690abe01a8420841328fc1578513011a02242b78a231bb2179c29a8a1f041228da4a7c0a113422f6c6a749118f4a205a104ca2f09b60ffc4a78a2b011a022c344878d0f161b74379871f146617d4104899b12a21932104c911133225744bc84fd09fe1f7c35d879507920efc09c82091a35253e046808b0bda0f3427e890f1222269c4cd894f11f2193420f871f006a28dc50986970f1537ce3d48d7b85120b7266bc1a105b931de046808b0e6a31da157cd7b19ae182418287a7011a021c4de80530ade16242c28a3f1446136c6f98a1f0a6a1114223840b077a0fc43e88df5055d37ce2898cd7060a35ec035805113ea01b420c8df30e6a28da157c9bd13ea1f6436e863d055e337450b4df598c613f2489c98b122537ce30487a70cd2104400b84ed08ce1b6c2b681f906521e8a6f6c7a7105237b26f7caeb122537b63a3881699af35ec66b87a71bb21f2a66bccd70baa37b46f78a369be3262c4a34def8f4e1f3451f83050ade35fc2c28a2309b61f644ce898b1226361c27f4ded99ae28dc48d8b891bd735845154b23923e14b2157c2af02e22c8c3d14d8785ee361a43ac98b10e937266e489ac91f7262c47d49a580d601444de89f5134935fe046808b0dba1e243c687350cea28cc36f8a2a96271b4419949a5829a2c4c0fd498980d2013c14487e7851a) (ReplayFast.packedGroup 6 0x2ea619f820b175222fa7e0cb4511713efe2f68d96984316bc6104bbb8b5e2eec63f4f119e2226727b8c2e904f20d0c4c3898517fe310c46688490fb63d446fd8f7b054a11fc0a984f719ee216c41f88bb10f622842fd8f70878720e41e18aec9f7b33dc1e38b169f771e9c3394fb9879e2c627dbc5ef14d13ed604f80c29f671fbc3f6871112b53ec604f83c399ee0f0c5974faf894e14b2615c5f30be22cba075c2e1066e0dc413c88bf1886232c5e188db061e0c343fe87ff072608fc25480eb18553eb661480ca9f57137c5974fa9877a18fa7d3c6030c793e960a281f89f47245c6a74d3b917634ea7d0c28b051a25da7cfc3cd0a013e7603f808303753e6e06285669f330f3427e878f16ed3e5e11c824303693e561d188ec9f271fc42b38335018a0c3a1e1c4df078613f27c8c3bd0c813e3e19a87ee9f1b3e1c0f24f5b861e3d6c1864f8b879a189a452c0cb114a07927c4c3cd0a093e1e26f8f858bf622f27c1c6111f0307b436a4f7f8146353a7bec4db11793dee13c83411ef3028c1524f77802200340174f75806a06e27b9c6bb08e61b0279bc63f0c7604f479b4f7183ca3dbe06583129edb228c5764f638c021bcc7b14f6b8c061bfc3204f69806a108a7b3c28d01313d963008f638cea18f27b0c15d170e37ea7afc15d0c4d3d767708c369eb708fc61542db8fde1fac16d85669c6f2be43f64e0b8b1e1fbc3f5822d09ce380c71b8e0b0df61c3c0308103021a15ac2908f59896e381a705c58f0fde1fac11684e71c0638dc705810d00c22d442b5808f1d75382e11684e70b1e380c28e85210a6612441f680610756382a7abc7290ff93d5639a86689ea70ef42804f5185d20cfe13c833e89f30a9c3c784f90c453d3e09f86409e9b137c58b4f4b9e8220fa7a4c2ef18453d1e3778f45809a25a27a1ca2d16313d062fd8f3f89ca23b279ec4c30f113cee3908de39bc61ed279cc63f0c763cde115817a867f0cfc79ac15905453cce0dd81b9025a063a65ec6fb197a38bc3f54f3189ca2bba65ec7110c061fb4114821f0c821b5436c83e1097232f2797ccc919ed3cb600f8021054d3cae76e8d919b2226aa640cc8113093ca64678929199a0c32793c3ff15213c9642889b09e47098458c4f218bea373278fc6890c793c763d487ca9e3717d439088ed13521fea78cc13d1aaa19ac78bc4bd08213c5630086770f4e19a2789c9ab1e2330d46524e558f5e3952787c8ed19a93c36300863a9e170dd458c4f098f3e0b5a783c2e90f693c164d98b4719493c0e33e87cc9e031e9c780421982b60ce413181dd04313c0634187ca9dff06240c38aee944f289c008800d001e24aa77ec8bb130a329277dc3d3000a23ca77cc8bf13653bde3ca88c913653bd613c88ec9de71e9440d4ee39dc6032243fc83f10fd086637182189de31b8c4c14eef85160692776c8ed13513bae13c8ee991ca2f6c6794ee7879e13f2772c5ed11d9309e1b88c2713653b8e6148aec9dc30bbc1728a449dbf1edc4c28bc31dbb0dc43ff49b3866e26ca76dc1e90dad3b6625884bb08893b5e0fb8c789dab0bcc01a81ba9da71c540308ed187d21902767c25504b2053a766c19f0ce53b2e0fb8e770da93b2673b86d29d8f01e425b8ec58db6264c0fc4ec38cfe19a2760c4bb096e0eea75fc4bb082d213e2fa884e9d733ae475ecad30dbe2b0275dc11d01c13ae65698eb115813ade7068eb58dbe187a759c975127e3ac62f7861e9d5f2b3436f8aba9d5b00a401382be9d571844754c2850f453a9e3b387710da53a96274860f0f4539661f1843e99af182c3344a0f850a1e8c0a182ba941b147c087851894170a1c27587a29413086c36a4a0787560f744fc49ed80260a1c4f64a058cd619cc21786a6940731943ed4a01805e0b4a4ffc05d01c127f60148027058527ee018802f0ce527e636989930e3927de36a89f58c82262e09f898a93e705745be49ed8156275615f82bd045205f24dec4e708ce117c2a983ed0a3126d629986830fa126ce13c82e102ba0a8a4d3c4670775266e29989958d1e1f424c9c6d304421b6a4c5c21d02f5260e0ad8b748033279400c497d93a225f24bdc9ed12f525e64f4897892ef27c44bb497593c225d24b7c9cd12dd25964e28964928327744a0493f93b224fa49dc9c1127524c64e489309257275449549818f5e335a03dc9bd00f5249e4de8926924b26ec492402d804a00b246bc01b11ad25fe0148e588073009401c403b804a00ea01bc07f006d01ee4da807a8023004403d400f801e01ea006c00d00f50066504801892fb27fc00c497b941a00624bcca0b003125de507801892eb281c00c496f93fa00624b2c9f9003125065028018927f280c00c493b93ee0062498c9fb003124ae5008018924f27d400c492593e60062038c071003101be0378018806300c400c402f805e0062016c02d0031235e4d9801880e701cc00c427f91ae09fa026c8d70099001646b800480cf24ec03348439276210a42ec96f10b921164b78844908325bc420483f930620fa444c983111121ae4ca886a924726544b24907932a24c2481c9951205228e4ca88a2910f26544434869932621a2450c993114122364c9888c917b262c45e48b5931622d2476c99b12f122de4cd88b691d7266c49348cd9336233245dc9a7117522a64d388a891c7269c492424791c6)) (q (ReplayFast.packedGroup 6 0x435e0bb86ff0dfa0aec15f810d00c143562f9827b1179434e1a682e3164a0aaa7aac6091ea943461a990cf8dd61f6a866c5f304f623b2865c2f705a9432642c90c2a18f1d4440f50c58c1618344ba50c3894a2bb2860c19b05f2075285fc34d05c6230c6f882ab054602743c8827b0c42188c37486eb217b0f045874c158a3a147c0888c14a17718d431b84949d8b1e7c76250b98b5a31fa7b0c2e91ec142de39a866aa16b009c0158522a1670ef428c4bcb854e2f2c5da50b187d2215a7e7c08500fe3f3a857c7050fd542b62d687faa15716bc63f50a98b562aa2853c4dd0a9142962d58ab2a14720c43f74fe981d629527b8cf7106193f566178aec9f1b02845c34b47968e0a927c2c2e316f93dc6097820703c925561fd8954975304cc0b140eb81d62ea47b84f4b81e23f925d4cf4b13c628d41b88f850a622ea45504f85946a278c7c28ba985ce0d0c13c8ba9133a265c46188cb17862df419f830d0ffa30bc0a9823f1b76019c41f88a71f192ea61a1827910921f6c2bd857d1752217c42c89671faa1bb44f988bf11962f0c18687fd185e08fc5764fd584f23f0c4618f871f953f0e46789ab1fa93e161738aa1146a278c1a182791f8626744cb88c311962f0c5be82a5067e0c3418787fd185e054c04d823f1b76019c41f908d114e2abc0f285431f093f0e51a89e30b563fa27a5c34304f2278c51a83710ffe26ac4d48bff119a21243ed9005061e0b9c078847f10be259c42d88c304f227cc5be86ed02a620fc7a58f871fc93dc607590a3068609e456a89e3146a0ba47b08f071f86261c4c28bff188623345e188490fb60d0423f885f12ce1bb47b88fd5861a1abc3fe4f71930e2ffc42483430fb611fc62182e9068223341ba8f0b0b5a3dc47ea50a381d60d0c56a89e3146a0ba47b08f071f86261c4c28bff18862f0c42487db0ffe1fec1a0847f1e16217c39389670dd942862be857b1e1542664cb88e30a8d320626d8c80a1272124839c8d313452eb61b7898081d70bfc83980eb14b220bc5d685a7212614d42d590991499427e280909d97b62392849c5a7105e0bfc84985ab14992eb613c8371066e1ffc4d588c3175a14c45258b2985c62ca25d6c82f213a0b7c5d6509d866e0dc413c87ff136221444d588c3054a0e4c04d812321360284525509b905e1664291851d0bd2178c3cc84b109121f2c21a84d6984f136c52540eba0e6309c0758ad6a13316243f587ef1c5608b41b28103021215a42f29097895a135a075c279146a0cdc84b8531154240ec2d580eaa12f20bc2d382ff212642562d58aaea12716242f187eb0fde0424848c22d06c9423e21483a907d9423627385850a393e7e0508f9e973f1e9c5cf4c27a0e6309c56b5081876212d4208506992a6247c8344c27905e09e417f8371066e0b8461387ff157626ac4d888c312a621446fd82a5072206a48468531210142363d489e5146e1f2c33b80a1158a2a844278e0b197a2b325e9cbd30a0141ce8398a54a1172cec45c4c078e1e301a844cf9d02ba28a2843c1070bd1420e1e4841aa0ff420c83f5085804e00ac4e885990a45420e044808d0a2617a2840c0a1154141fe044808d0bcd41f62fa88eca0f7013448650798ae22c3a83bcf7b161d41d64c38f06a0e70b8413c8ad513c628d41b883370f6a261c4c28c43119a2f0c19f8d01054a0c3c1868c2f0ffa054c076823f00ce21745768b2f114e22040f28f41019541c64d98aa8992b14bc64a506f81421402836c52f0b0a139c7e6506b9dc21ed2834c3ff20cf19343c7852ca0cb1e9c33e87d0a0c70d1c3ee501185164042830c239048606e282fc2150fb5417637387daa0b702f40dc50598cee18f282bc5f9030e193a82ac3ab20a7120c1f64f818f2e3e02828d00f0a413fce33c8ff2a09f0ffc20d504d82ba366a825c4dd09f941262fd883ea08f0fdc81b504589ce163c28e4fd982763f62821c8c3054941061a1903aa07f18f4320868f07d540f66328848a0770b9c594503998ca0a926e4c72b07fa372463f503789c614b281ac87711ed40ce27088eca063136c29649b58f4e26d2817cebb0ad540b62998fcca05712d42355017a02e1592814c6f30c75409e4c586d8a04b13bc811c28d0f45408633a86010e0a18f280fcacf0bde2af280ec28b203718443d15019806a107a80bc11d0ad5400601a9000a02b068c339501388921b4a808c19d05a9403e080808f015d0d0613c8340a01b17cc2f8847f161d3d6e13c8f5a9cd31bec3f94341868239a2805c47f10b140260a982a6a00f1bec3204d0984f20d046844fc385d23f0a802c3450fb6082c186500386ea2bb2800cc45094e10827ffc6eb13053ff605481129ff7032c1884ff9942e0034008800f12c93fde3db898717fe303a7fac9ab07fe2c8a7f7c279068615cc7f74ff38c0231aa7f8cbe10ffd3fbe424899d11862ca27f6c7a90f453fae11b81b89fd309e41a188490fb611fc5d48fe501e203e418782a51fcf230c4674fe58afe211449a4fe381f22e1e5c382a49fab11fc13c83430afe24bc49b887b1faa01327f0c00f12753f7e0078978975309e45d44fdd95d21f6a7edc721158d3f6635981e49faf1e7c3354fd584163dba7e9c7b714713f461f386429f9f108c50e4fcd87ce14627e5cdfb067e3f260a98b0e9f8f0f8428c4fc59102032a7e1cb871ea1) (q (ReplayFast.packedGroup 6 0x6c39087fb184a213c25291d588063bfa8e9c82b23a31e5c4fe800910321d148e5c1a505b945a64fe82df05d245a28bec009000e002c8e5896505ca45f28e5c9fd004e00a417a82bea2fb002c003800913fa009c01491cb066a0b044b2834d12f60064382917ca397002c003800923961b748be8018846b090411a51cf9376006c58751cd826e04b41514235846a0e428e5c00b000e00248e58018a00f180c80351cb80160024003917d0e0a26644bd51c9893213128e3c3bf161d47164fe80270052470e1ad82c0a38316e403d51bf8ac21b5a8a1c5b9228546f608b8128a37726ec00d86530c9e129c5768859079e2ed430f815508fe3eac27e51b98ae61f728dbc4dd0ae613fa8dac833189946ce325852c9e6b0d2479a51b186920a8c106c20d072146be0fa8332a35b129432651ab97fe33728d4c2510da9469e0fa837f066546961a68390a34707ec1984fc982b23f227bcc34b1ef146864158816a33f1ee46198392a33b16bc1fd852c9aef35dc673500d9376006c6b78627201a188a8cdc5ed1281466634287d0a32f0f1c41f5195965e430a8c9c34d1f194216279805700aa166484288251c061fbc3cc916f06ca444c40d85e506fe0e04259807a9f4702847d15191801600240038335069a25ec8c7c82f0fdd46360058009000e44d28c5c7970f952f4e0ae8bd2a3130cd42b787dca30f1c9c41c4ced83b633b28c2c6e91ebe460e23d87d8a30309440fd517f879611dc20d517d805600a43468642a2f700ac013858f22f3139c29051778a6a27348bac3cd21f145ce0058009000e25f42989084a2e30e7c228516f8f32205a8b6c4e71c0545ae2df8564a2d33ab44e2516785be073a8b2c33522c70bac7c6516189ba13fa8afc825102d457623a84771add456e8ac839301ea03cc6a7515981f603dc6a7515782ae3eaa8aac31d03f1454e2da881aa2a30d0c4cc514f82be0d24151514d83ea1b528a5c58f0a414506327864d20ae0624882461797fe185c3ec513f89f60a9a30bcbcf11da185c27e512b8f6e25e24fec0090016001c1408965228225f40058009000e44ac0058009000e27f44bc802b004e1e84290856f05ca0cdc3db898717fe1f7489f897a928b0ba40ae85ef1289413682689d8a283002c0048007050225948a08337225545260ae8944a28f047c08e832ea28b16e45a551438b7601ea8a0c009000e002c140896513fa25e417282771f1944fe3d0802b004e1664290513d8e8a1d0c03d51399e9a22140b051378cd6092c1374bd3879a2ddc153878f17a534660058009000e19f434b89411a3224ea892c00b0012001c88ac833003137b6871893a93fb1e6c13b800b0012001c4fe897b1bda44544e8828112ca44944ec89e5106644dc3e58535139a0f341a690f8a26f02840058009000e19f434a86971282273449d815d054e44ce1ff80350142136c46288bf118e326443b8bdb1876108467384ff195e130c2d3856f024644be2f287c30bc1280e50182a4a24726743ed4fbf8d123efc4ec51158f42385e2988e169dd315ec5874ded85c644da4fec05700aa20bc88a882f00160024003856f0b32274489289d913fa25bc29a8f01227225024fec59913a220bc003800b0012162449589fd224a276426d856f0f360f3427e890f10ee37b43e585c31dd244ba6f6c59913a244944ec856f1bda169c8994ded93fa15bc2cc89d109b620bc003800b00121624495912513b20f343cd912313ba1a1449d913d0bde25d46f689f10b5644ca89ec4fd122a2cec30f8df90dba05743f682ad1389448e26d83cd09fa243c5bd85ed07fe2cac32685ab22453ba62d589f1058a206a4fec59913a2136c003800b001215bc417879b04ee1e7c02c80290f9a1f3c29a89cd227a276481f86770fd21bec4a089fd13c225942fa8ee8a27b09dc0058009000e0f3414489c905022594171833721f144e62f69138a25f339c29689dd07ea44ba89dc82d003144e626d827711ca2f6c67991378502271289ac695003144ce0058009000e2cac4ee867d003144c61e6815d1bf144be3cd879f058e1f24337512d8cd619cc3418410a2570a2449851299dfe194a893c383103144963cf802b0016002400380290c7e1a2400c51238e3e205c4f851218d361f427dfc00b0012001c33e86970d2a250449d8fbf1399447e051911d879e3ef288dc8bb132d44662fa8dcaa22f12dc2b551158fde0a041448364a22704a42e681171035351e0af8d46a2231bfc37e8060a21f017402d871aa21b0cd41604de79bce194a885c3ff006a194c47fc8ff0841442634a8446a20f0ecc2578416a20b100c2028aeea2070d841b1806096f31fb43f5836106c62de2647c7ed0fd618f40888c8ea2030d741af8e2f00c212443f550ff9c16163c3f787eb06ba0d7c2488060a1fb0dbc19650f1845243c287dc0d70ad543e626d89178142245c28050f789aa111287ac3a9082d43ce26a85e8a1e3040c1b650ef84420cc2876c79b065a0ccc10f836ca1d70cb410f8332a1d304542f0423b847604d40f150e7985a0cc41298e70a1cb05dc31e50e3869a0b840ae90dea16717ac3ce90b30c3d43861a881250731437e6f888c321bb188486dc791054526f6273908d0b0a403c2b389bd0ad5426e2cc87eb0fde08b484d8061091a43662ef85e9023204a284dc109021a426a845d08b0c3d) (ReplayFast.packedGroup 6 0xcdc7df8d1912f233b44ec91eb004a00a41b787b71ec226444e0885103b20ae612f839080f7278472e8009000e002c01489fd004e0ae44b28fbf1a3225e489289d123d600943dc8987187e2f3c621807b139a3e644e081d5033625041ff916c80f7002c00480071a3225e44f08e5d1f7e27f488a83f522da277416b82d9034610341bd807aa22b00ac0129114a2db47ac67689d913fa32247144e5d8012001c005802913fa009c15c89651f7e34644bc912513a247ac01580250f321eb43d787b713e225044c3898d130a136c5e78c9910ee3ab48b6896f08820fd420b8ebf0a5a12d42d58cf31cba24aa8b6cced13b244944e891eb001600240038d1912f21edc4c38c43179e30fc3d789411f7e00940148f9907fe2704714818503a93ab667689d9098613544e683cd209d27860058009000e34644bc91eb13fa015c02a89e10f5a1ebc75687b713e225041b68987179e45b439089750dea20c40048007001627f47568965224a27443f5856f19e545b667689d923d6002c00480071a3225e43db898d168a17b47df802b004a19341fa83ff12de445626a844093c30cd44fe911513c227c41be82d693c30024003800b238a25947df8d1912f233b44ec912513a247ac4dd8025003600a43db8987131a30fc5e78c43168a20c44f086f522da27347cc89c103aa066c4ee81850bda193c3958e2916ee1cb41fc815715dd45b60158025001613542208783097a1cd420b49e18012001c00591c512ca33b44ec912513a247ac68c89790f6e261c61f8fbf0056009401489e10bde45b436e8cf1229225bc4e084d503aa066c220818512820fd4714516d8012001c005883123d634644bc87b7132221447df89fd05ae0dbc1bd8379072201ec12f8e8ca28713343c1511593fa009c014805700aa0afc1b650d3988a13127dfc9fd004e00a47df91e2a09b13dc45d813110d13efe8f5800b0012001c68c89790f7a261c6218bcf187e33b44ec912513a227947df89c10d321a044e68941079a17b430f8b77042a055c0508c43179e26ec00d85010a0a1e4c7a6847f1ef233da7dfcced13b226ec00580090036001c0ae8f9912de19fc4a08bb5079e0f1c7df827b107e028415583490696216a7dfcced20993e6667689d902ba26ec00d83cd16ee3e647af87910be617c423f8f791e6a2c3a68ccced13b244944e8800b0012001c3d491e712ca3efc4bd882f0f9e1f3429a89cd01420f3426d8501122a2cec68c80189f7f0024003800b222a002c00480071f7e25bc29a918d0fa53efe8f5912513a2450c4f88009000e002c8f38965069a33b44ec89bb00360f347df91770f260284280890f122a24644898877193223244ce919d19ba43442bd857d009a434c48683f7098a106a7dfcced13b20f3400480070016479c4b2834d0fa6279468c8fbf12961e4c5ed906e9bdb47946f651438012001c00591e712ca0d343d48ced13b220a48a189c904f245dc3e98fbf0031450e4fe837d10320b5440d82592285253e4a78cdca24b45b489291faa3fb0dbc16b51fb8f5214c43e751f590521f3a8b6c00b000e00244bc8ced13b2479c4b284f323d626ec00d87b9130e26145ff8bc323ea25ec1a68d2712ea45b41b7919f024a47ec4f88cdd15e647cc86886e91fc947ee3d68385070601ec8a1874d102e20ac4f2516d80160024003897923d61ee44c38bff130a21dc5e189fd22da27c48fcc7ad05ad45b600480070016479c4b28ced13b2337457990d10ade1ba485a852f139a47dc8b6892aa3ef26ec00d84e123e615e48ce8373163147d60058009000e25e48f391eb0f7226145e189fd0056009c2cc85210f320b5c8e0c007001600248bd892b06de47cc4f88385210a0e0c8e051f38b561ffa8f8c823103547be66e897aa3db0d348e651eb8012001c00582df23ce0b8c4b251e98e721b4a8f3c9fd1d594796012802921831a1486051e3857e27128f0c56523bf12fc36951dd8e9a16f440f51db903e1d9c40d51d1814246da8b4c25905b944f609485e699db00ac014916913d233b44f287051c293a3e12b81a499db0024003800b19da0062728c5eb0c9e0cac728895099db3a3c4f880070012002c4bd916913d2476c4b289fd00ae015401580291c2a1a241b686dd0de618fc6588af313c217ac4a0899f132e1c844b08bc310ce1aec3fe8ced12613a3e8b489e90f52015c015802913ca209c34487cd0c7e32c417c91d107060e14137807b227a3a3c5ad51db93fa009c01482f7057d475e3ed8bff11b5474e3d789fd05b945f60d182dca2d345a44ee8029005632c433a8009000e002c00c516980160024003801900160024003917d127645a44fe802b004e00a48e986410dba1c144bd87b5130e2ffc3ed8af3066a0b044e251d38c0627843ce85eb0c8a002c004800722fa24ec8b489fd137600ac013801b00521ef44c3898d130a2ffc5a28bc323ae2714160833523a627c439087fd0ff630944338373094a24c441c91c512f626643ee86e70dca15bc67b85210afa27428e9c79723a6476602b805506fa0e0c1c2836b228a01ea8ebc00b0012001c8be893b22d21ef44c88851130e233462185eb0c8a26ec00d91d713e2474c1b7837d07060e144e4807b066e340413c8497061a0e440a988ed0466138c57751d7930a2f0c4c68b450c0627842f5800b0012001c8be893b1376))))) (q (q (q (ReplayFast.packedGroup 6 0x15c02c8e030fe61fbc4188716804b001c00580090032001c0058009005600dc4bd917311ba0a4c4e889dd0f5e01ec8f589fd004a00a417e819b0d02074c12f8cfd072127063b285e4806f0a4c4e889dd00f600dc4e0899d15e5270603d89d113ba0a4c01b91eb001600240038c35225633b44ec800b0012001c6f6403799da27640058009000e1b7436f89e512ea1cd4304803710ab1a0462c40378c121cd43d7805700160bf433e8f550cd6068c137878709aa38ca015c0a119da276414989d113ba01ec8f5802b004a002c0048007006e0d24621898710aa24ec17e84db17a625bc29a868323f6111a01bc0a119da27648f589bb003600dc0ae89e9122a246459d88c9054e0aac3c8834b138233b431189d893d3028426d89e90a012f4e1e68bd717a527a667689d9006e01ec14981a705fa002c0048007079a25bc29a8ced13b200dc4e889dd00f60a4c0d382fd0016001c00483cd12de1a0c01580251c2e111a4f0c5350f9527061e79114806f47ac4e08855130e263c61d803690ab002c004800700f60be44bc91eb0f7100de0508ced13b22f3c6218037054e3de40ab8855079e0f1c8e74855979e304a01bc0a119da27644dd801b0f2614041e783cd078e278442a8cf7006e049406149d199da27648f58009000e002c03d89e905ea259417c89790f66261c6218ead13a202841a4899110a2261443b898d168a2f3c61f85ed1376006c26d8b910a020f3c1e38fb102ae473c1a5915b024a0e64597823715d93ec667689d906922dd41559125054d0d261a4815f05553ab667689d900160024003807b13d20be44bc87b3130a21dc4c68b45130e310c5ff82f512ca069c2f691eb1376006c70190b50a5e27341ff8e290c9a090c756892b22f625ec1a691cd031a223c4498b2f09c62e440334ead8012001c0058965137613845c68ce70b4e16ac4f88dbb210a22444bd91ed0319380e0058009000e15bc2cc91ee93d3191403d8ced13b226ec00580090036001c49d8e0305ee25940ae89e912fa14c48b990b512f615bc66e899d217e25bc8ff8e1789aa27924f4c00b000e27a42798eac9c0727a426c86450016002400389790f66261443b8e030a5a339c1fa8fb09c07002c004800712f227a4322807b13fa009c01482fd05820cd470181251c2e0fd41ff8fb192de46a429789d11d5b3ab42784e1793d2136467689d900160024003893b0bda1ecc4c68b45130a21dc5c8899110a2261c61f879923d627f44dd801b1c5206140c48aed05ba3bfc1b7839104c606a442c83c51769380e4f489fd004e00a403d82fd05820cd467689d90016002400389790f662644428879923d60e4c1b7852b164e38a24f4c07b001600240038e03125627a44be8e1712f21ecc4c38bff1f620bf27dcc56f19b93ec60058009000e27f4015802700520b0429083350ade16643ee897a93d333b44ec800b0012001c49d807b23d63ee47d8894b129a2cec5ed88c9131a1ef44f482f712ca05740508cf3055615bc8c84fb980f647ac0058009000e225c605898d0f7a27a417b89650142478a7d8cced13b213840058009000e24ec2f6807b23d626ec00d8fb902ba056c0aa89c505ee25e43d98987131a26144c78991179e2d1443b8c3b10a22e447d88e290c9e100c8dd8d4f0aea41e28ddc9bb003644141308245037203041cb4fb199da27640aa815b1376006c0c481ad15da20e48dd809f1f6215c442c4fb98016001c0048ced13b217b4322807b16ee25bc7dc89e90a6a47fc8fdc4d500313ee667689d900160024003893b176a0f1c1e785ed09c247ac4dd801b0f66261c4c68985179e2d1443b8b9123f6193c8068fb91f2e353c576857510b147ee67689d90f66261443b84e100160024003893b0bda26345a28b911376006c77f4fb9817206da701ce0313a23ab626d8ced13b214e40058009000e24ec2f6807b23d647ec17b89790f66261c4c68985187e2f3c6058c99168a21dc5c892052412193c38f920b240e05545ba81b7036a1b7405c825f1f72353c4f2857d1d5a1e24418897aa4171c7c39689f113ca1eb42da91a0a01b098c0ad81b49f7333b44ec89bb0036098c13081b11f724032904d20500160024003893b0312061c903c9bb00364412902c4db19da27640058009000e24ec2f687b3131a2d144c288771722261c61f898f23d626ec00d8e290c9a062477f8aed078e22ac481861f08e61ab422a51a999da00ac01291a8a37733b44ec84db0a020f1c2f689bb0036030c0928eff036e06e40ad8261237547ee0058007001224ec03d91eb19da27644b282fd0142478c47c920312de14d48fd520387fe48061e69018a3f747ac0058009000e24ec4b280a123c623e403d82fd23f600628ffc055005600940058447087e1f1420b8ebf00ee44f28fdc02b004a3ab488451e789aa4422701c5851c05479661f8b76a3c733b44ec815d187e310c6d38bb505560a9c10b9125869644928c6c337231a27128d4c43f0886135434f518d93fa009c014910ca2ef0cdc13c8e08a2db0d442bc87dca24b33b44ec89bb003611f488ac3c713c233da04ec355013a0aaa7dfc1a504b246a25e9c15d17a61e445bb4f998e421ff272ec0f7161d34661e085f10c45278600d827b162d01ee0058009000e006402b805500f6479c1b28e5d00f627f416b89c90012001c00591e712ca) (ReplayFast.packedGroup 6 0x1c71b4fb3800e435a647c007191d30560038c149f1f001c84d42db800e0b6a7bbc0071f653b5e0038f769da7001c7694cbd800e32f2765c0071d953b260038ed680e3001c0384e77800e3b22037c00700dd28060038a0080e7001c039402f800e00ba018c007006127ee00389fa9c5f001c7174715800e1c52716c0071c5931e60038c789c4f001c73b4d5f800e389a662c007198932ee0038cba987b001c61e495b800e256a5abc00716ad2dc60038b7080c3001c0304b1d800e2c7257cc00715f12c7e0038b1e8fc7261443b8987179e136c046808900d601a40368cf30ade1fa42f28a270b4e1f8a3f4c08d0112357a3f1c52d0142106427082e50f723a844c385710aea2f3c6218501073a3e3c03e89b9054a0aac13d8b251df51dde0888105065d0ac600387a1006200b4493918d0dba1f8c8ca893f23360ac489b853312f200643d98987187e1fa429084411c0a1ddc3f751378fc644dc3f791a9227625e28d4c0070fc644dc3f787a1231a46548e08521005e00c43cd879f056219bc4a0893f0dba01c401687b3130e30fc5ba81512352016c05689651b4e24ec0e9877904e146a6003918d124e46ea89bc7a10fc646348ca91368563001c8cd91950fc646343d0892723521fbc8e284370a4238140868af9056147163f191a90fde46548c687a1226f470489b8520a38312441f651a9a35246328cdc007231a249c8cd91bb987a00628cdc007231a1e843f18519092246541f6851d006200b408687ef233611148d4c7710031466e8c68777003146568c68705003146462d587fa8fd3001c3cd879f005e00c41de84370c3e19bc8cd42b1845a1e8438b8e3907c60ac429047e3800e46343f189270fd2331400c518da21a00628bdc48308d1455610f9154a2e708941385137821a0ac615880aea2570b9415251258206038288acc9d0ffd44362cc8d2ca16b08740fc5085820a038a83cc2df05a540f637a80189f6318243d786729d5b18243d586729c2f001c0178b849c070af416082fb02f937b641287ea8fc30d343f04b25879e0f1c5924d038f221fec3fe864d0c9e0e7409b824123290a764c3898d130a2f3c5ff8b4517861f643ee87fb0ffa03dc10b84fd08fa217c4b386ed0c2e0a743c883010c9a193c2528137048233b6033886099532e44201845511552f4e2f689e513ba27f45e94c9189aa19fc22049dd96ea260c4ee4bd39dfe2bb40da821110b127f60c48f970c9d27c60d486530c9e08e488249e582b627760aa8b0e93b3136c280815d138a0f1c15382ab0f224564310883f042e216a4e8c007005e09dc13c893113931eb468149c582ae09ec15349bb8d2a278203dc5351e010166648850080ab136c015c0a117a500a617c86970fa5009e6d687d8804b1a5c5c1401ba07a2df2005c6090e964532004c7471031001e03d8025138a01640928055238a27248c6802b23d6002c004800705ee25e467689d90f7a264442889851786261c61f89d11376006c01489f106e230bc3fe839104722fe457689730e5e2164692807b004a271402a91c51392002c004800705ee25e417a893b12fa45ec49589cd13e2009c00c49cd8b563caa02cc07b004a271402a91c5139246348f5800b0012001c17b89790f7a2644428839306e227c4014c9e5004f015401289c513fa009c01482c113a227743d7873d23b2015e411881880ab00944e289fd004e00a488680070012002c4bd802b23d601ec01289c505ee25e467689d905ea24ec3de899110a2263464c898717fe26ec00d8d2712ea015402c90e10fb61ba430e805710b227345ebc90b093300d47b491c9083d015e4e889dd0c1201ec01289c505ea1ebc02b86dd13ca1cd433f9137195101660058009000e25ec03d8025138a47ac17b897919da27643de898717fe349c4ba89d113ba097c4f287350fb61b7402c8ca912dd01664e889dd00160024003897b00f600944e291eb05ee25e467689d905ea24ec3de898717fe349c4ba89e50e6a01540d88609131a32643d786dd0dd218747b4841f09320fd433982c917ae25f402c86d297af33b44ec86e9005647ac0058009000e01ec01289c505ee25e43de898717fe26ec00d87dd0afa41ec262405993a227740058009000e01ec01289c523d60bdc4bc8ced13b21ef44c38bff1a4e25d4304802b130a21dc5e187af13fa01643d184e7125611a425b87dd103e47dc4f8405593a227740058009000e25ec03d8025138a47ac17b897919da276417a893b0f7a261c5ff8d2712ea18244c68c0b13fa015c02a802700521f6c36e89e50e6a2f5c12f8ca9139a00d40db818505820dac36a831923a532a64e889dd0cfe304e26a878697af1ebc0058009000e3b540da896f030a32a2015d1eb00160024003807b004a271417b897919da27643de898717fe00ac4bd89e98dd600de1a787da8057002c004800700f600944e282f51276098c8f582f712f233b44ec87bd132221444c689d113ba1ebc8e289c9231a08641c8897506de0dc44f88747104a2062012c0070016002401591eb006e25ec0128c3522e644aa012c0251356001c0058009005625f401b897b052627444ee87af13fa27a48e082dc93d3001c004800b006e25ec14989d113ba01ec02b819b03460bf413789e50dea1cd433e882d0f0900960128335000e0024005802b12fa00dc4bd899d19da)) (q (ReplayFast.packedGroup 6 0x28bc05d8675146d146e13d90088177356c29484e30f261e3c26c829d145e238451587b3130a2f0c7008ba11342261c61f8a1f179e26346058c9910ee02ec51187ff0ff60914621806b00d201b44f88ff91b66127420d8a37077a1a0428d8a13013637a26d9c07d13722bb459781570c460bac1de89c50136146a6adc29d14561ecc4c28bc31c022e844d08987143e21dc3ff87fb048a01f40358069137201b48ce852d1b760fdc4f88ff9219a20fa4f8c29d145e28ac3d98985178638045d089a1130e287c5e7898d1816326443b80bb14461ffc1b7898f18761ebc14082dd05ae06140cd82df142627c401a81b901360e3406140bb89b60f348ce84fd0a02341c07c8a17017602e4211847705021ebc03e89b90ffe1fec1b7824505ba2bb40c2819b10b2403450948419082220a470c9a1143e0a74517808d0116014c6ad87b7130e261461f8bc311c217ac3ce86010c1628ac70083ed174214643fd8a230e3e28dc6ff8cf091c3268450f829d145e356c3db8985178621dc4c68c991816261c5e7806d11c228ac7008ba11caa288c3fd871f1b66104427483a90a31395603e89b909b60f3429684fd0a020fd41fb80f90172108c3d784770cde06140cd8a13175b27940db48e193420a745178d5b0f6e26145e1887711c22e843fd871f175a288c26d8e550a592eb65d68dc789d23f1a5d6c06d082236ca470c8e1147e0a745178d5b0f6e26145e1898717fe0234045856f0fb21b745d687fb0e3e371a5d6c8e1147e0a745178d5b0f6e26144c38bff0ade1f6436e830510ee14ac2c28a23175a48ce1de863a91c32384688c705146d23864d0829d145e356c3db898517862634605898718862f3c035806900da18ec31e83bd02a248cc7fc8d0714460f842088d110136145c47082aa9a2301ac034806d208a289c18285ab0a3a1fec3cc8d10a46718f40a8863b1ab6287c02990e502e2284c91983eb075200d40db87af030a19ba919c3e1124e13ac055851d208a0c126ffc6dd0f0d19c63cb86709bd30ba46f44de58f5e1e8a4d0c29d134237fc51749a1853a26847008ba1145628bc046808b010e111422383f5077a356c3db8987130a30fc5e188770a5a1e3c3fd871f0c3e1b746e3c787146d2e8604680890b4e17824d0c29d145e02340438679174211142238a2307ea0ef45d688e7131e26825d6c4db053a28bc04680890a5a169c2f0856f09fa2f3c4c389a19ab61eda14ec08d010e26843d9898d130a2d1443b829d1b8e287c6f28a2309b614b41fa8bad0889371e43b808d011601f44dc83ff19ce419c3c784e30e3e1c843958653146e28cc3798eff1b8e1e1a6f2c6451bca2eb63458a3693431ecc4c28b7b178601a4035806d0b56289c04485a7011a17842c28a2309b6162451f856f0b5e01f44dc87b317a2261c1de8bcf17fe268427f87d90fba03dc23e821710b22bb4396865504821ff214eca2b053a41fa4f8c61513e22eb428e92318b0a0c125d6c07d00d601a44dc806d09b213ac27384e9144e249c2d591f3025614b41b9910493e301ac034806d145e380428e84eb09ce13a45138927175a47ca4d2c6230f220a9a14ec7b3245628fc4d2898717fe2f3c322808d010e01f44dc806d0ade0c143ec85850dba1b7c5118a3309b613fc27e829d077a0f3438f8a1f246210fa4d2c98517861ec49158a3f21561fdc41a89a5142e2644428898d168a261c61f85ed011a022403e89b90bc2169c3ff87fb06de0dcc38f8721107228cc4f88a1f07fe194c90a818517ce284a4f8c645011a021c03689f1245b111487a844693e317b4322808d010e01f44dc806d0d321dc450982ef1ffe48b4918843f077a188c30f86e919ee27c48705231882e0ed4917c3b10da548b62f68155030e188c71483bd134126964d28a3f245720c451b49a5852626145e1898717fe1fdc046808900d20144027806d0faa0d345798cdd1a4e0db436e856f146617842d385c10ff61ffc38f836f06e2368450d89890ac20cac06f89a50da5474e33d91d29997057466589b2a4531ea434b82f90f99489e1ad8283065500263d58008a0a72b948294e8f85b23a3c16b5225802a02c2911c1f70db1486e15f82bb021a486a910c2830576487e1ab835900c148761428607057e0aec31e863f021a124490dc22d00c148660fa832b04b61b525e6c7a90d0a2f3290bc79b065a0ccc088821f00c148565bd887720ce14b4395878f09c644a2833cb7b10ee419a909c2fb007148463038640a41f124c0888060a41b139441f520b84fa23b2904d1ff0b3e38b461e920786ba1fb2771c54f0a8e03c47715205910203228ffc7ef0fd60d7c61e51fb89ba2b9a8fbcaf906c61fba8f7cdf11186436c31151ed89aa14bc2ef51eb8d0206643354d358dd234d28f1c7fd185e08e457651d9930e26144c88bff119a2f0c42887dd200a1f6c1868c2f072211fc42c823315d9474e340871ca39f008c0108626a38b1ebc33586690816068401851bb809a25a437651a98c32436a88bc4e7222e331a8cdc7a1232b1e6416c5107888e441c22140b3812602ca8c6c10d015d44ee21b8cb89aeb01440278d7489e31b6c3d183b7012614242ae84f0a26f0afc888c0931abd440e41287e8a06f0e7481b4b798f5a3aaa003c00716f143fe00390fea203001c88050d7800e440a603c007180d426e00391109c6f) (q (ReplayFast.packedGroup 6 0x1e7414e8a3f1bfa146429087f50c1228bc3d9898d168a0144308860f124e02ac0c0879f0f2e17ac04580870a5e287c1ff8653030a074c17e82d892370c14515829d147e37f43ce85210a321fd430486c30a5e1a74289c6f51a590c16300829d147e180c1828a37011a022c035806d0e0a1e1c3c688230ebd0c163618a3b0c0228bc3018a33053a28fc2f5808d011618a43d9898d168a28dc3458a1f07fe1934612871f1486208c3c4429d8d8628ec66c891b0c0e1814493829d0a260c14029806d0c0636dc6da491b8d8628ec14e8dc11a46288c2b784db145e28ac0298bd124761ecc4c38bff1d42285c5e784ff0136246c3cf80510fba1f6419a861d058236240be4dc18c8a18047004d23a4620a72364c0df06610a763648089011a0a742f04d058dbe188248dc6070c2237d4515429d853a181430389270d8628ec3cf808b010e246c16f82eb05e6285c509817703b20afc34980ab0a6d246e034806b00da1e743648053053a180c302846b0aca289c27086c3147618045178607124e01440fd8a330faa1e7c02787b71236261c4c68a2320fa2d146828521011e02ac7fc827914360db41984d058c0228bc2f583e7143e0ffc3268a370e3e370248dc4dd0ae61b0c51d8601145e1e7c2f5808d01161edc66f8987131a026c0508bcf17fe2d1450b84fd23721f6423e8335042e1b7451b82c10c5a05dc3c38a130e3e415c326839d1a350a76035806900da28ac48d829d05be39cc7fc8d0514461b0c51d87b3130e2ffc8688c43179e028426d807d137227146a785010afa15ec7de4d0580da01ac0348e731ff2014448d8611030234143618a3b0c1228bc3d98987130a21dc4c68b450c1e249c364879d0bd614840478cc7144e138447682791a46286a920c5770fb1348e3cf87970bd6138469186530a5a06142d582dd06fa290a691c3ff1a45341651586c31476246c3048a2f0f6626345a28987187e17ac046808b010e014c1de8de90c3e188c21b86dd02ba28dc5098d050f0d39ce3618a3b12361ecc4c38bcf0c1e1844493879d00a639cc9208521248714bc6f452418c1e18444938a2b0d8628ec3048a2f0f66261c5e78e7317fe1b243ea879f00d601a4028804f00da014c511923b248605f492052438d8628ec3d98987179e39cc5ff86c90faa1e7c035806900a2013c0368d8902a24906160833506d649048dc8a26a4831e7459f4d898d8628ec3d9898d168a261c61f85eb011a022c0438d3f16ee28dc36e9240853b28ac3618a3b0c1228bc3d9898d168a261c5e78c3f0c1e1844493879f0f3a17ac046808b010e362414e8e73057e054469f8623146e1b741de852114462ddc920ca1f0d3211046b687869ce71b243ce806b00d201b404d808f0156159c51191b7144d0a76364879f0f3a01ac034806d13da2754511809b011e46dc14e4d898d8628ec30487b3131a2d14308879f0f2e01ac0288181146e36240d282d89bc3310c5ff83551ce60aaa6c4ca2f0bd6022c04381d9039e1a640c28d0b143d246e51586c3147617ac92046c98d8628ec2f5891b1b12378451586c90c12490651986510dbe34fa364c6c31476246c5218d891bc228ac2d3808d011628bc3d98a37130e261461f8bff17861fec3ff8c7f0e3e1c8451986c9247f172c3c446c986de1e7c2f5807d13721b7436487d90fb6187c310833501f6084c23d832b1e16286a6f0c6c31476290c2d38da50c02180c6f04dc1811a022c0298de90c5618bc3c34d898d8628ec48d80bb1485246e3ea891b2482362448d87d5247e28bc6e08a1f0d8628ec36e87b3130e2ffc3ec92390a5e288a920c05100a61c64301871ca47f014402986090c021c6a6e0c5a70d8628ec035806900da16d451384e11aef35dc3d94b89981e286a48dc91b146e169c3618a3b011a022c035806900da1ecc4c288770b6a20ac513878909c21cf46738a2e92372e243ce8a1f123648e4511852f0a31246e51b891b143e1a64509868b14561b0c51d882b1b8233d441d523980d601a403685730b6a289a5c4c3af077a1b0c51d879d0bd6014c5c48a2b24760fb451b891b0d3210dc509851d0f66261c61f861f0c461b7c0ae8a33142e184405589269b1320ac83f4d619946187a5c4c62b146e246e046808b0f0e202c3c646c3811a021c03686c31456180430186051236287c3478417088218bc5c48a36923728dc3618a2b0c061804517923904120234045808900d601a4036891b0d1228fc5c486dd0a6220cc2f28a230f16169c26d875f19ce1fa448e8a2717fe33862b987d897130234045806b00da1e1c3c688270ebd1b0e91c8531171228dc30a808d010e014c511923b0d86287c34a8d888d8728dc3618697142648e43e183cd171228bc2f5808d011633843c486dd0c3e252c5cb920299c31b0c91c87c3171228bc2f5871f041202340448d5b0bc91b0e51b9239011a022c6708d610d8620cc3c64d61811a022c419878a971328dc30a92390c1219f45c48d609b1336241da8440a47b0cd4155523b875e0fc291ccdd920fd48de06f856aa46b36643fe500987fe21b272ac87719cd3706046808b0dba1b7c6e04dff8136030a6f4c3af07d936ce59d899f15e527c629885351446287c26d83ff13e1356e2d38ba189b637324f8c3cd0a5a187c61f891c93430ebc8e048e189c23bb48f9429d8ace289a05dc8e1053a) (ReplayFast.packedGroup 6 0x2cfe6ee82f1167d31de5fc893d927a16c259fc7b9130a136c76f8d8f010e28fc3dc899110a226145e187b100d201ac0368d830ae6289c2b784f3053a01f452188350176172c29b8c771bfa35dc57687fd145e08e438f867f0722471419e84ef167e286a63bc4f30f62290c05d8537010e28fc3dc88351bb626444288d830af615f4046808b00fa26e442c834f13322b8c10886eb0dce0e445158a3306e61a2c63b8dbb0f0e28bc38f8791131a2d144dc864d0c9e100c7d7c137107d376e3dc898509b6376c76fcc211ce7363c5214deb89523eba610c877178630826edc087147e464c50b84db0f72261c476898517861ec4034806b00da360c2b98a270af615f42b784f3053a01f44dc8d8f148620d405d85cb0a6e36e46ed8a1b1bd60d3c42c8dfd0ffa1c7c6bb8a2f238a388e2778b3e9bfb01f41b98aec9bd713cc3d880bb0a6e36e40438a3f0f7226145e1898d168a360c2bd857d053a0234045807d1372266457187870e3e1ff41b98dbb15da216437586e7145628cc8728c77142628bc82b85f7107d376e03e89b9067a0dc48ec4d8f905628da6c3c1710581360e26d8087147e13cc14e807d137228dc419882b1476290c05d82f115c214dc66f8987130a027c5e78bff178613f43ee87d9077a11f410b86dd10b235dc517867f1bb618ec5154d7780fa42ac5768d7586e61cb43fe4d6b81920e7c2a64d4d935626a44898bff09fa1f6464bc3bd192d35062b980a119ba344663191b68feb119c3fa4ae38dba021c4cc8a3e93e30cf43ed465181620b02278c34f0721021e9158086855b119c2b24087855a28ec17889f1011a02246fe85e5010e1fbc1568a3b1486169c2788a1706b63b7c50d44f1855a28ec5158dfd0fde0cd473986dd20fe1ee44c38c3f188643747de8650810f37f43f7806900d601b46fe9103144e138404680890bca0ab451d8e730dba41fc04389f105e228ac2d387b9130e261461f88770a5a0fd46a687ab053a01ac02880090e8e3ab46ba837d03420b24167819b1f4a05f427882be93e3344473947e38cf62b8a043ce73010e34445154087855a28ec517806900d601b46fe9103144e138404680890bca169c83f80870a5e35dc50f4087944628bc2f682ad14761854034806b00da37f48818a2709c2023404485e51ce61b742d3907f053a021c29b82f10f72261c4c287e3187e21dc50b861f16ea14b41de81510ca20fd46a087ad0502110434f87a305ea44da156ce730dba02340448dfd0bca169c83f85310a6a37ac88187ef20de0ab45178d8313e228aa156c3350f4a287c14e8d8f1ad628ac33b82ad0f9935ae3d28a2309b61b7414e8615079a187c4a58d8717b635ac14085010f46026c43e89d49b1f288c26d8a1f0dba01ac034806d1ff202846c78b691455363e511806d00d601a47fc829d0cee1f3416f8d8f0c7e2dbc1de83ad1c4643e26c7c6770c72363a837c3350f4a287c51186dd053a01ac034806d0f2241bc51586fb146617d451786770f9a0b7c1568ff921f20ef46588d8f9ad60a7479c8d8f10fa2d32156c2b3055a18fc5b783ad0f4541be3d28a2309b618541e685ef0bda28cc51780090e8e41bc4a1894b1b0e21dc5ed87cd0a5a140434283f501363ab46ba828103422752837c29d0c4e05446b58a131ebe285c17b82811a3e44443d14deba0fe39cc6c18deb1f7b1bd451b4f8d85ce43e26c3c4db12962f6c6c385009ce737f43f54da1930e2f3c48d4989946601ac0288987130a25745e187fd10ce0dbc6d08a1b13120cac0ed81fb0d7617d44c08a2e9b83249c2088d569b1332743fe4d31994a3fe23fac1f7124d0c160ae8ff8853b0a7451f8305245641fa361c7ff0ff633dc1b99186860b1fd45178609060a28ac32886c3147617ac69f829d147e37f46984c83879a348a48dc2eb1f1a028464147f5860a28ac3618a3b0fea288c2f5807d1372136c3d98987131a261461f8bcf19322d1443b8b911236287c5bb8cf1079a0ffc10a8d6f0a021934329917f01f2090c58c491b80da191420b83050fea014c91d808d010e110448d843e882f0ed420b491b8d8628ec178830514561b0c51d87f514461ecc4c88851130e2f3c14e8a3f1bfa17ac03e89b91236362436e87f3066a370450b8fbd22b60e441088e731ade348c23f8651009a1aa44b486ee9ce7362414e8a3f1bfa1b743f983350d8628ec3fa8a230f6626444288fbd072208444c38bcf22b639ca7dec79f0f2e33f2739c7f514460c1451583c7079e0a7451f8dfd0dba1fcc1ad8a1b0d8628ec3d9898709b617ac03e89b910b6482c41f4dc1853a28fc1828dfd0dba1fcc19a8a2b0d8628ec3fa8a230f66264442889871886136c3cf87970bd601f44dc8dc11a460aac1e783c7219a028c41f82dd10b60dbc6fac211072137061828a2b0d8628ec3fa8a230f66261c5e784db0c3a41ba6c4c30514561b0c51d87b3132221444c38bcf187e1e7c3cb85eb0c3e2dd416e8305145605443fa8a23078e0f3c03e89b906de362450b8dc11426456c4f24dc18116021c6dac2f5039d36261b787f514460c14515807d1372456c5924d61904a1fba48dc64500d605240d28699146d070616e81c105ad1fd648d87f5077a1b0c51d830514560a7451f8dfd0bd602ec5218a371a921b746b04d238f662d24311491b80a60c1492187f592360c1451586c31476)))) (q (q (ReplayFast.packedGroup 6 0x48c6027800f002200344bd522b84b23b5e0278ed69d6f00bc16e40eb834e03aa6a3c6a91d6d1d5e3718d468ce3013c08080608cdb19c433647558eaa01e43ab49e580422792592c02116493fa61498fe8a3270bc48c9522385d24522503c3af140d3d0e4ed8f42a2ef0b848bb4f3585c23cd2858c70721613b1e25f8ec6984b17d461251eb8e8247aa766c60d1d99482e30892229d5b1d1c7564afb85122bea7ecc20b1fb13e961288fa4934318bc4d051558296455285ac13f2169431630490c4a3b3013c007800d00222502656ccad23a7013c0068011001e27ea8e2c66705b9313e0278c4e9daf003c76b517f8eb64712888c151077a190a881c5fb1f9543d641f90dd8bee100c32650cf802605c46af50a187fe406283fc28f0f4541be5e78d6e9f7b2d1460b4eef8dce1b9458c4edf806a0bb40dd4e73931a20ea720c6550bee3bfa700c7ad05120df416a4d9b802602ba606c035181a366a6fec2811abe004c7474ddd802a03826edc3431405376617a82ba9b830d0c3ed4db98f561e8a6d1c2891915363e3d487d09b0719dc3d387d09ae704fc0be4c0386b61fca521c09b058528fe0fb86d494770d348719122946f064c16a4a33987e310c86e4a2f85ee1f32515c393073208dc1324a23802604f46af4a1f8e5a1ff4120808c94370d1486749b998061eca4c4c015015d249e6d887fc911f223c0c747f5a21243d4222429d8422085c1cc40bb841e0992046c5ed0c9d0226199814505b9021e14090ca80db360c0be406b8dbe17bc693862100d30cd40a882ba80a704f40be40518dea1faa027c0511bba013c5118053143e14bc493405380a601b4521405380d628ec1788087147e014c0348a1a80fb03d41c9406d9b1e0142035cdd900a101a61b8833d009e01f44dc919f13321edc0928987130a26445ff8bc310a2303c8f9839108fe08447f2405380a239cc0448d73011a013c511806b147614c42f085a70fee014c14e806900da170427387fb13560a243d187a720d228ba035c051010e28fc0298d73009e288c03e806b00d201b405d85cb05e21ee44c38985131e26445ff8bc3187621443fd87fd051216bc2d5836f06e637f441c8a27120e22b42738565145626243fa87dd08fe15fc02390e101f203d459082648feb01f44dc833506a20d3c19588590dca1fd45194989809e288c6b980510b9628ac2738565010e28fc4c28bc30ffa0dbc1788999066a26243fa832a924f014405d8e7280a70144739804f1446014c519871f08320a740368721051228bc3d787a309d613a46e04053946e013c511871f1b460a7414487a300a61ebc517405380a220cc51d804f144620ac52180bb05e21ee44c288770b96368c6b9806b00d201b45718a270aca28ac2338053124d2b8e27085ab19cd28ae06f8cc680a70ffc02888331476021c51f804f05e21ee44c68c99130e2ffc14e807d137201b402981f716da1b5423486dd15c61bcc29c87d906a20d3c515917f1fc9368e036805309ce13ac274846916da249a503c3e1140d35fe3ae86d4975b004c070408b8dba3902028ca37010e28fc04680891ae6179402885b51486013c51184e70a7241fc2988a3b0a5e287c2d3829d011601f44dc82f10f72261c4c6898517fe32645e187fb0ffe1c7c1b8878914361b7414487d90fb60d441a78fe50f4611dc23d87af08360ffc517405180a228da509c153165d01460278a2320fe01a4035806d144e13840438a3f011a02246b985e50b8214c451d852f143e169c14e808b00fa01444dc80530f66261c4c6898517fe302c43b8ce70a5a411c51783f505e21eb439e8d7f0f121e2c33987d90fb6474c33a818501f615dc5098a2b006a2eb26b9c04f2462288a681c36f0ff92e2626d8bd0967f0d4457ec57d0fb9285e2bd83c909f91fa616b8eef05a5082631d864103921a92027cafd1b46013c5218b3f20fe136c0438a3f011a0224035806900da08243d285350bca1fa450f85a72472289c5c4891d19ce28bc681899d122613f467983cd142e28ac17b8d1b8cee1f32681ccdd181e285c50d837d18212e2626d829d179e2ffc27f84fd23721f641de83cd07920efc19a86dd042e28ac68d863b0cee1f245178d7307fe17e413b8d8a95fb021c51f8b3f009e290c4c38bff1712169c04680890bca15bc3d68afc9713261c5ff804f14862cfc0438a3f011a02243d68b890bca15bc57ecafd10352e264758bff009e290c0438a3f00d601a403685b52472289c85391b9018a0cd459e8b88809f2cfc83f84db010e28fc279808d0116022403e89b9146e340c2f285a7009e1ffc3fd871f048a1e243c586dd1bb628ec29b8da30cfe36e434c868b130e26145178a13145630fc5ff88ed184234fc7ff8da70fb205548508cec9bb701f44dc85350d121a5c33e8a1f1456284c517920307fe485447b404f8fee01b4034808d01122cfc68185e50b82169c51b8087147e41fc26d84f3135626a448f8c3517fe368c29a8a1f19ce28bc6bf804f0fb5340e1048a3b193a13cc59f907f041214dc51b84db010e28fc6d1856f011a022c03e89b9130e26345e78bff168a13f43ec8ddb0dba28bc3c687891b721c7c68188ec9bb7191414e856f1c021f6427e8679192d360e09e8b84809f0a740278335069a0cf450b8a1b05062d9c27784ed0abe02c44938331027e0b026bbc4ed0f45) (ReplayFast.packedGroup 6 0xe142dd881ea743180433c92baa73f047414483331cf2087c0fd507386863704839830ea73b0a2c037539b84a20b7202bc74500ad4e664598a2aa72f065c16e539587060e1400853938a3e28340575391832e0b4a9c7c5cb271d2bd6343840b15e94e3e2e38518a71b16e48af538b980227c2979c75125e54e2623386d2a7034df49c05387a45619ba3f1c6010fc54e1630686730e7e1d040075383849a1e229c0c11f097e096c9bfc00d002225da9bec4bf023e096c0074fb5824a3ed29bdc78b0f06089c13753799112216a9bbc467258d49ee93d832a9c770a0417a8e3aa6eb0424094537385020bd49ac5371981e0c3c8e4c56f1f35108e20f91c908454dbe01c844484e3075c0ea822304e1492e14082f524954db603083e90a314dae02e810709ae17829b4cd5f01624d9e02d817c97eb0bcc01a8bf4a6cb19ac0d18caca6c712bc208536184de38ca9afc1792436190295bc5b7256d4d7639d826b0f0d4d6e143828512ed461e26d8d8aa2bb1ca48c35083a2ba420a790c7211e414d660cd92d2a6af01e403b806101c611949aa82730e2608ba9aac77f0ee208ba9a8d3510acd4d4e2738cc726a3159406b845f00c1402e1a688dd133a26ac8d2839315e6337410891e301ea402a9a7c79d0db6264c7d2534d89da13bc4a0534b8722312662482a2a6930be401c4e7586ba39d26b0c5991ac14d1e34d853305f21f429a2c2f50502486a9a1d19b032600ba9a0ccc526624cfe3f687eb0b42435a99ec21f03f94cee3d7838325654ce60b5863ea66f1c846ef884ea66b05a415d53338fde1fac998c70b21ad3c5e3358f170cdd4cbe0b88640a65b190428782c0a65700e421f53298f220c32993c1f3001d4c963d0816d06c20b02991c5f515cd4c860a281fd00f23b3c98fc6730cd619e4208531d8ea6206298dc1a103261a92768d31b06c20d8c768531b8f420b0498b850d180e1fca98cc77d0bc54c5e3d080ad05814c5633c8caca6271e7432083e90a164c463f9930f86be0d74030530d8fde1fac1af8c06a617112c58c4ed18f3a01846038ed0a613208c8ff53078d5a3b8a904c8312411214e2f78d270dbe214a982c7990f3a1d4440f84bb0ce5431e3cc85b9218d4c0e2d58dcca6030ffc6c54cd18ffa30bc6684df5842e37d2106c21304194bfe071806102360d7497ec1eb06554bee5e28866a5f31ce439d800ca41f483c30786111275483e36986d904aa1ce47f0404f809e483a909c04f2425485e0279216a437013c90d5221809e4882904c04f241147fe02791fea43b013c90e4007809e001a87fc04f21fd44060279100a1af013c86b4c07809e301a84dc04f213538de0278e369f67013c7d94c8f809e323a60ac04f18293e3e0278f8e85b7013c16d4f77809e3dda705c04f1c153b4e0278ed2997b013c65e4ecb809e3b2a764c04f1d9139de0278e76801f013c007400d809e0032008c04f002138be0278e2e8e2b013c38a4e31809e38c2716c04f1c5931e60278c789c4f013c7134e05809e3812662c04f198932ee0278cba987b013c61e495b809e256a5abc04f16ad2dc60278b708073013c01c403b809e00ea5aec04f16b901860278060963b013c58e4af9809e2be258fc04f163d4216198832b0236421297bc4db15cd4bd633f873f25e7103433652f1809e3b5c0068011001e00c433652ef809e16442c680609dfb09e477e4d058bde3412976c6050c0e25e2975c04f21ae1fb4974c22b05813f7e02780111fbd384602785bd0b7e3842973cb2f10b209ec79a52e590324b8e91582dca5c3013c0bb90e50c7e124490d52df8f2e1e6495d52dd8bc6179c24584d6a5b72e948f9521f809e487a96cc22d04560b0a96bc04f15f21b5296ac45b0ac927063b189c09fc3013c0088fe0a5a71ebc16c4e79823e39e2968c51d0a4214bc1f652cf809e165c2cd8060a59b200c6cc808ca59716342b552c9809e0034008903ca58f1b64369825503f14b1643e8eaaa587013c007800d002224c2960c6d30dae184495fc25303f14af602785930b2a435c71b51f7809e47dc3f552bb809e0f9c7e6863b0c7e2834249822b00c146663d39198a57312d41d8846888c7005c23181faa56f013c22f80610b1603442b352b58f4e1a1433552b38ea6207a958c151045d4abe0838128a55b19d433552ab86de47ca954c3cd0835210e42188a6a54f17bc69386df19ca1ca43108d3501f6084c58c52a58cf219aa951c0d706614a860f786d4a53f1c84534529d8a5e13542f0529b823e046c2b35299867a46e294bc2df05b14a561c283831ff14a4e064854ca52316e4947c743102d4a3634c878ca51709a43c452898bde2b9a943c10f01314a1636e84c30f051fd63fa81cb809e072c01c5283882219a2940c4d70bbd49fe4c0806ea4fb086c137527b83b61aea93cc115025149de4338be113e149d64ce89131add49ce0d1866aa4e323b4937c9a9100949b66d78ce4a4d708a4195526982720792933c3ff24cb1c84436526393e249865f08edca4bf2ffc4f84eb58bde3ad292ec46508ce104292dc3cd2011496626d8cd2a4af1a5429a843ca4ab1214235525389b62982928ca7902ba291a927c56d0aca0414070524d8bda187a26fc4df02ae2c42925c19705a94926086836ca48f0be419981450349490e1c19242a48b1d3440b52438e9e206291cc25b0eb1)) (q (ReplayFast.packedGroup 6 0xb44a1a8435086e50f431b93f51c0e50fc9e6800ea87f096c12986d4a7eb4fd4a1f811f001e313c12994418516053aa1fc56901a2003c6278253029e1e842b2543d85a250d42148017077a0fc41b4943300ba4fd40a88013001e038412d85690da6169c932856b0f323b34a1e869527de0dbc56c87ff135637c43118abaa87b50f43f987eb10621a7c0b48e2aa87b05441b79439a7de501c6919438a80f501c56e543ba7de169ca1c862312862cec5e1898d0ffe296c41d8adca8734ffc560543792862cec5e1898d0ffe1ed456e5435802e0fbc1f586070c6e017424193f5a7ea50ce08f811b0ad14fd6009800f189e0384129856b0f42053a932c3850706003a168d26527ea0b4421b807709ce004c88b851d2863040407042d180ee499403c828b27ea139c00994310c0e18dca1984b7097e1b4c168543389ce3a5c273807700f2181c145801305a3445c070805b03fa0b42a18c07724ca4fd400b801307da017407091169a172b2c6858a96a85f2b7c5689337159150b621b851ca85709e45c054178c0e0a2c59b53f5a4ca01e403b801727ea181c31b941708ae12b425b903f07d610dc349868b070e0dbc2f08ded284f048c53f8ad7067a509aa14d2af0581016602c87b2a84f2b5452a82ef233d50962fa864ea847136c5505421953e17d454e5417a4ca01e403b9417070d507e54f93371539507626d8a74a8370a2c00b83eb2636053c02f81fca82f499403b8017002616f49e9940b81c2017407f83eb086e10d42f053f5a4ca01e403b801700260fc41b4805d01c20e1c9e9c5bd0ad1499614793d3222e139c19392650c0e18dc1685265a7a6499400b940b0d2a0fb402f84830912139c2b284bf051e4fd43cb8149282d50666f88953282a504aa0bc69700f209bc3c487c505b150569f7940ea8272ae455b8a8b28230ffc612540f8c46351c534815d14a5502e9e9911706361fcca0584b724160ef41be94050b4e0dbc3ff89ab1be230d43f983bd24161ecca06cacf157a3ad456d540ba7a6445c06b84e700ee005c2b28457095a0fb421b93d4a80f2b3c55e8ac715b63e6463a8d46a80b2b7456f87b328072d2475c53ffa7de500c9ee8d231fb73f6c56753dd95721c8455b53d99056177a9e9d265002e4f4c34a868907dd4f4e2d9926527a6501400b868b07d6120c905848900ba19d434686370c0e0a3c009836f27ba15a49ec832706361c7c3b3814f0ca206142f28123280e1ff44d58953186a4ffca04c7b3158d501e56e8adf14e23b841a6919ea80b1a2c2de874327b14f4e2d993d2a7d74fac53853d3802e49941b483f109120fbc21b93d30ece177aa01c7fd135637c461a862328031ecc55e5357a6ae2b7a9fcc5bd0e864f4a9f5cadd14b62b049f0c15d1a454d5e56e8a5b15823af49118a70a4cb0a3c9ab93eb09ce49943038feca4cb0a3c9ab93eb09ce4fcc88b831b0fe6035c193837d077a500425b920b24ca1a6c1f1806127c24fe2932cad71d5e2b645628acd15763c9c9325401a6ae4fac27391170636035c19380170026159422b83ed00c210dc34d851d27f205b405753f980f209cc11753f38c1a2d9a9f5d35706fa4fcc303868f27d64fd426c93f8a7ff213c9fec65507fe2a3a9fcc5a70d1e19dc9fc511995b22b145668f270e4244629fdcad9158a4cdc56653f986de2b643ff89ab123e4fde2968f279e4e2b129fac28f1fd94fce9ab837d002e0fc41b483ef091210a434185b327d94fc655c9337156d4fbe7068ab90bea2ada9f0c1431fd90b460a782d10f454d5e14793e10c0e18dc9ab911707ce0c9c98d814ea6af16cc9f0837d27d610dc21484350cf24d5c9f6d20b0eaa13029f5c6370c0e0df4147801707d64f64241920b0ad21d54193865d029d4f861be801727c2445c9f584570ac212b41f6843726af4d5c2ef4945959a295455d8ad5128a29aa9f5d3e1222e0c6c3f984e706fa0ef4905856515ae0dbc2d38eaf15b22b3455d85ef27d31ffc63a861ea7c316cc9f053e78326053a9f0c3bd06fa0da400b93e30f3a482c147856927a60c9c3aa865d27c2053a9f2c8350bbd4f8e2d98564a7c305445668abb15aa4f7e2f78d22a7bb4f6c22b9310a7b715a418d87f2a7b318dc303828f002e0fac24184890ad21304193841327af19840a74c518f5631429eac1290bc14f4e2b284e707e20fbc244842909814d5e22b828f002e004c9e88567064e0c6c06b87f3106a1efc347869b0f46050c9ab53d189ce0fc4347931110694f3e1af8060a79b16dc08b85e0886710cc9e5c48907d54f2623b8fe4a78f161429784d5211a4abc2f04d3180ba00440068105021e0444698898717fe4f1c5759217126134c63cd87b705be0af469853c78222043c2b7879b05960af466e8ff8a78b458c4be53c380c2117c73b53c185061b5437b8e272547487c95153bf959215cc55553bd87fe136c20d8b9711c906de0ae82e1036d2ef60468bbd0f694eee1488332855b13b415653b983124ede392864ea6ff003c9bf53b58912123c2f444df96ee141426f84fca7670d8438687eca3870a0c8e153b189ce445c703856aa75f148404d8b86a75b163c2738f770fd61bec6038103021a445c2b58e070a414eae3c487830492086c346826e91ab1e7c15f437791aa0dda9d4c6010cf619aa9d3c0c7161d4c563009314a74b0a3414582b0a747) (q (ReplayFast.packedGroup 6 0x12dc91b54bf8b4e52eca5ec5b3002152ee3159497246e01cca5a86750f5e528aa5cc28909da0f7ca5bc7a30596488291bc4ef246d52d64bb897d12ea25bc7908940a96752741b783bd1c46522c2b2856909b21e643d084ed28d251ac18d897b12ee00bc4bc897d11ae24943d982d900b230d416f809b20160b047fc54b18f6652825cccacf15262b1c52b85f50e420ffc01a8b9897372b7454b8a5b14e22b2c1ff8ca5006a2e6a850ca8f14a6428456154ab9f3229ec13c83431f863702790c4db1e41528e3ad91d2a933136c02c549789060eac1f5543d95022b747f48a6ca04752746a586370c560b441b7943d070e01e4a348e072946169c81187eb0fe615ac19a8103018a51b40708015051a1e8ca1d87af0596172c68f90451c56525c1f587ff0d2626ac4d48c35119a41ac5408a6d04f20c3a811d49d287a0e1c03c8e0705a251a412682531a9618dc315949907c20fa403894af20460b2c2b58d1f01aa52aaa57c0ab015252ae1b394a7845e0182a4cd4a30b4e5274a1e838700f2381c16894691a9618dc1b794a70f521ebc165856b28da347ca4c54a7a946169ca1e8d4b294e1a2433b868f295552b65418adf1fd229baa55caa109b64462a54c98517861ffc56c54a7a946169ca4e943d070e095c12d80791a9618ac1b794a7291e19cca4cd497222a5262a53d43d05a2352c315949d070e51a46b254a5814e0262a51d49d287a0e1c03c8e0705a251a42b254a195ba2b3c5498ac7293f3e641ff948d9b323092a1ecd4b0c560b44a4684e70b6a1eb4a1e547f89da51faa46c5b52919527603b8e072865526e13c8337061d52665518a81159e2b1c536827909b63bb62fa8eed1f31525e5538a8515a62b2c5388add04f20b942fa92f6a92b29bca49c27929230cdc8b14bab9756271a8c9c279232552366a586370c560b441c287ad287a1e8427684ef005e522c16c856928da038402e810307d640fc160869305f950f63d185670aca0254a454d4b9a96139ca1e82d12762037ca45856506361fcca2b93e98b4e0dbc1de837906fa16cc9bf801127d1522e70383ab00e550f66a5945709ce50f49d887eb28da411421b90550b961592928d25114b9521e6f889530c3e504a94fd29f14cd499e55e8acf15b62a4c56386df24cd4fa6918893f12ea17bc36f93e8a0132b0456f8a971d7a402456550698e42201483489aaa8b71b7c4cc543da87a352ca2b84e705a20dbc1c3825b04ae521c2d3948b28b614c4a46545b80f2523c27383bd15ae52449f7869d28b610dc1ec851d015601c2a48c3bd0f5e19cc2f5945b276251b48469373086e1a9aa47c4292905523628e946d2761522e6a59457287a0e1c12d824d290e48fca44d3b128da423291fc5c9247d521e6a584e700f252167038564a9070ea4208547b933e27c2827c94b16762e5c4c687b91526413c563547395a2512e3908ac8a87b352c27393b1023651b4a1e85bd07060044006944b01c150f66a593b1023651b4273856509060eaca1e54378efe1a640bf8367045d352e6a5836928e650dc168948327b650cca3d54839a5a51caa40c17f045d51de5608ad30bde4faaa39d4371a960b44a3b947305121ea4a4084ed075e1e8aa40c3ef0d06184ca3e947f89de0062a3ec7a9196551de1688d4b286e51cc1b4943328be1a5434b83ef07e613b400883af00be15ac2b284bf064a50ec1378788a8e70df41b4943306de51cca3b947b8b660044a3cc00d003151de711856528eb13b400c5473877a51cc2d385b3002200347ef83ef0d3250341778fe0a8e70da41de8e230aca13b41f7897b12f225d449f867f28e31ecc5a48d46a86f0de46a5540da86e51943ff89ab186a1ed4a06543b8f7e1e8a6a5c2d11a960da4a19838706d251bc4ff943aa8df16f42b2946b89da13bc039543b8b6a15a24ffc011001a27fc1f84d4b86d20b44a34856b287601d4a308d4b0d061ea46d49447a24a1fca6a5c36905a251a4a1d856528d6169c126825b28be0dbc6a5944715b151ae40787eaa8770da416894690ad61594a1d946aa8db023ca18546b86d251a42b58565070601d4a3085a704ae0dbc1de946b0d064fbc56b8b8528b551ae1b4856b28c210dca2f88350bd2518e07f8128a87701d4a30824d04b6517c1de87890cfe1a6434a836f101e501c2d39463280650ec14087ff02a226ac61a87b505be27540478d5ea8d313b42778070a8cf3abc3ed54659d722b7aa31d40727de3b849ab87b5130e261461f8c4317861ff49ee9415150629bc4d98a58a8c30fbc1f9801513fd517e21a848907e551762448788a883017402f836aa79b10a41d483ee85a3510416893cd28ae50d2a2dceaf15b21ffc4d589a91be22ffc30f87db28b30d34532545182da08baa20c2d1279a515c0078253189e514430386372881515e08f811b198d51562088ecca8a73abc56b5451a8a21844a1f545180ea4f34273801700264ec4070943128970174a1ed42d07d94f361688017279a50f430386372896513c00780dd023e15a4703845f03ee0fac36a86790d161d72a27c28f04ae51360f8814ea8970dfc1c0800ea87b4f341688369287a047ca1a54498f3a1fcc18d856aa8072b7ca0193f4a88f1ffca22c9ab186a510e3d98ad4a87b15a406e943586f2003a9fac83b14b54f3600b8013279a1e7431583f106d201748178564a79b) (ReplayFast.packedGroup 6 0x182408c007102210a2003c2d10b0a001a409c28d0031001e21482d11a9618dc315848f077a32e481f86930d16001c2c485a706de204ca5494cb8f6650f2409c5510b4e15bc140836f0f460b2c15d8d1f066a026ca65881329bb136c5524813909652a44cb8bc30ffe1ecc56e4007823e15442b783bd101e204c2de87a304ee53747bb8007066a0a341c19265252a4f147ef54dd95aa53d43d98987179e2ffc14095011ade2a92214c2d10852005427694dcaa1352b4a768ad91ade243c4898bc3133a29aca8094ab14f9541e17b8dfcaa0b136c28154fb953e53ec5535503a9423364a7a94fd2a03212453554ffa87a2b64a7a8fe917122982a7cd4a1016253e2a7ecb89154953ee7cc8a9ca9f3347c16082df0f6a261c4c28bff1786212c5688ac91f322b7aa7bc10f02220b02214c2d10b0a10a2a75d4eb15a9509e17a8d1ea37b139c6c244299a9618dc31582d1091e32e489d903f085210d4349868b284e16248de54f594ea50745e854f3a0d62b52a78c8350bce045c95754ef829e01c28dec58b237953b653a8aa71fd22982a75cad70f66261c5ff94e994d6212453f51bd906a46f42f354278b12509a5f7cbef1add509e247903f284d532ea658aa517a22b6aa65c7dd133a244c2818aa0a84f0e0c3d694cb09de155c00c836f24ca130440694270bcd532ea659023a9aa1e8a739c4bf0021352e6a582d11ce6154c811811f0b0a123c65b923b002e3b1c0084e7385a2161473954c980ee01d47b3828b0c223e0ca6487a29d2b07b400786111d293d9e08d8f6700dd539e2c283f0a9cb303c53c4d4b85a216146a5538384b64e0aa71d2311c225386008800f001a25d449f86df19463ac2a6fc5eb0ce64fbaa6ec3ab0645536e1178b8506cd5356145828d00e5335656a8cd529a7514c19254cf9b1a0c8aa3dc6df28f62cec6a354cba8ae381c0068323864615b2a2bc0770236381c2b64d4b85a216246a5508780f20e1a829ca9b17122af27f8c94b16762f6c4c687b31b3f35bc5514d4b85a2123c1f98cb728be0da41de8d4b20a6047ca5e856f03561a543418ad728a60dbc6cf41ab8b4e0dbc7f88abf15a22b7c56d8ad70bde19fc34c8ac914b24cdca0681ab1a453fc6126825b0b4e15bc1b785c70f12514c3ec8ff115b1414e1688e7386d232dc00a832309da15b26cfd3ef0fb226744cb8df11786519430f93dd0ff9352e00a832309da15b4408c5bd27290c965ff87d915ad0c8e082811b01c10b461b782d11a96414c739862b0c6e50fc6cf83e109ce515c1f383e910220c94a608073299a1a2433b84d70eba1b540f7832300c2322ca1d87c1210e1472192c81109ce50fc7119353198e01cc0f7831b064a1b541178c8b0ed6532632d875c9023139c408881510261b5419187a29023139c9a98cc703de0c9436a88111915367e6a58e730c5650fc82982d106de5354a64811f2982367c34783db2989367ea64811f20a6352c739862b287e5354168836f292e533c25f80111b3e5332a64cd4b1ce6414c16882ad1c4652cca4b868b003144d690f82c09ce75354a65945720a639cca6994c11a960b441b794db07b244d44bb80730b4e5322a6dd4572982169c273836f20aa533c2b5871f097e4e0419380110db225bc2f5860923b22014a6cc9ab29af254c60b54d386f2414a739d4cb28ae139c8298d4b05a20ef41568e2326a6331c2b28071127e01cc0f7831b20aa5354a6b86d50bd6006434a86991fbe24ec8f694d3167639caa6bc97700e201cc1b7871f29a236247ef54d586fa414aa69c62302a24d5400c54cba0a6352c168836f06d250cc91b94b32996533c40a84bf0022169c1f780732986534634a86830eb9533e36986d70f3a0c9c2b554cb84b62b9403854b38aca15a43ce83270db1414e82994b328ae352c315943f29960e1aa66c00d2989532ea5994571a96414c31582d107c216d4a1f8cc71d2e038402d92bf0daa532c1c34d9f8d12367aa65ce970e6e0062a59cd4b20a618aca1f82d12966047c763801125821a3c08f800d0022169c1b785b5298552ce6a590530c5650fc16882ad25821a2c9ed80191d2f13bc74b800ca7b7046c03784ef0acd4b06a4b93db07d5414e82982d11a964b04a2b94b3070d532688a8fdea9670b446a592c128ae16d4a53c4e70aca159c82a946d2859414e1688d4b2582515c273825b04a60934a1f902315ca414c3cb879f08be01c421b84350a3a51b405580a9198e169c1c194a70d3605fc86c882f295d529e273851d0156026c12b836f294e1fcc19a82d905be52cca5dca8115ba29b476e8279208626aaa59cc23168f2a1453887b504f22d1aa53c0ab049a094c12b82d9295e072417e52c186d250cc811949d28d6159476384bf2476017c960549d86d227fc008856b07e21e749edc05f258d408e12d8edb2581352e1688d4b0c6e527481194a729661fac3f9831b06ba0d7c9d8806109060f941ef93db0b4e203ca5d54b385a2352c811862b06de52cc1f084e7276252fc06f83250f46204c3d494c592ee169c88a8978a9670b446a590230c5652cc344868f292e48dca6254c79b323e62a62c2890f5251d43d154b385a2352ca599022a98725e488a8976a97f388ca458564a94f01e4129824d28d2381c91b856b00e20c6c06b83df294d52ce31b837d296652741bc94bf0d160f6c00c94c1801a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a240038cb725de540ca9c553b801a3f849618fdf1ff224fc19e8f60aa731cdc3d6943723b616fc2a98edb2a4d54de2b394a70ce2023ca9acf8300dd5496a3682c0a737549434c9437273552767df82dca86f0a04145828d12ca25ec49d893f12620cf47b08978a737001c16187ad23b616fc39b88192a4a10dc34c8af70f461844a99939b07c61474030946d0ad652743689436a93b02ac75b539b86d252749cd86d6aa6701741f8851d015a0bf416b55258b6a5472182cac919ce2a52161c007077a0c1416187990f42139c2778cb707e20fbca2f8369086e19fc34c8d2d2a4954c63d0952f8f320b72a92c05d2a5a500c2d3952505ad54b62b490e901c10b0e161950f1a5954ae9d890452a430474a36548996aa1a8c17a9427201306fc1694b558f5e1e8c32c82dc85870c14a909009086e19fc34c83bd2806169c1618abd159e2b6c5638d470e422d52161d1350b6e52241de91350b6e16cca018e0707e215ac02f805d0b4e3aeca36801302fa0b0aa06c7fb2a560b4a161d441281a0b7c1618ee0aa5726ac16f8c36aa53261c4c28c3f1786351ca2587faa807500c56e5009860a548489a800707da017402f85b31c0e16dc2d383bd2a521a8c2b58ebb2a16004c135819703fe097438f90090ff63274a0355298f5e15ac3f3917d2a15549e76b82dcaa4b501c16f940da81a1ed44c38985187e2f0c3fd93dd2a2e1c846a38ac8a8cb2b045698adf28ca2ba46725523886e10d42ef5521a26a547e2b293df06d14f1e1b88a789c23159470893c6aa3b41541f6848f0ac9546e1b88a82aa331c84433540795020dc4a03551786e229f2182c007077a0c143cc84e723b632dc6a494e328d254563d08799033a0b72a89c15d14dd543e2c78cb6a9c716f42df94e2aa17003407053f98b6a20ac89a85dea7bf1594a538e1180ee381a182c0072a161eb48ed85bf0b7a544c9fc8699077a543c02b8e11001e3b5c0068fe112ea24fc16e93df05020c12a89c613029a003c0a4874510321dfc12e550f8f5a0ef43d194d505160a344bc807100de53844bd53f9800e542c82a83ed07de1a8c02e8489091e4b2c9fc916b0aca0384006874504d61e244048da8aa1719fc3d5873d20aa0fb41f78819103e017402f92cb0efe16fc2de80e10fce004c00681ff04ba19643d154e782ba4f7aa5cd4e50fba339471242d1958a2a446468acc83572b143908acc800f001c16883af0356515e276947ca7ff16cc26042d185a2123c0d5800727fe18ac31b903f09ce51f29ffc2d1226b123ca734e73850644d2191c6890d2a0fb20d5c2d10b120c8c0d58637000e39cc16893ff06fa0ebc27683db0ade0dbca8494b914d6528466c8cdd15ad4ffe0d58637000e0c8c2768e7328ae0ea41d582d1091e162c030950b09da15b4193831b045e1e04a8751a386f20a248d141ab85a216140d54e73875e0eac27686d9287e2b94193856d023e39ca0d5c2d1035615bc1de93e995422e2456a52b18c3e2cec4cf8ad719ca2b327f8d4531fe2187c82941ab86460ebc1d5800705a206ac977943905a206ac977832307b2544c351826d077a001c1d5858f09da515c1be8017002a0dbc9f494050ada4ffc193831b2561544e00383232a2313b41d7950985123792a1cc1ef0db106ae0d5858905a106ae168848f07e619fc003832307560ea4a2f950909da0dbc1de81ab0ada162c06e83270636018458a950f02a250e2a87d355045e4e0c3b5950d898200420d5c00706460eac1d4945f2a120b4424783f3075e0ef408f81ab287e2b9439c80108357047c2d981ab002154261bf8381002216f43a184c086470b442c28322aa071a3434c83eca8af047ca2b54f19f321b943948f42a26b0a3c0bf4ec78db21b54232871f0ffa4dfa744c5bd0e9a3a2274ac28322690c8e1688007091e15bc1de8cb7197218ac31b86790d261a2c191858b00c2532474a87a109de3b1c90f8650a99350fc0f794b78daa1b6489dc4650eb93a562b78e951d8d141605085049d8f0dbc56a8ee10f6a26145e18b8929f53a5614194b69a972e244be4813864e15b2408c95b06ba3dda191c37d000f0b442478d4b0c5618dc003943f10220c8c409903f0a2e4bbc27386910d1250fc3d494c91aca1e8c74a8fa129aa0a344988fe91ff10c8e00b83231d8e047c00848139022001c6a5862b287e0b44247881309ce155c65c86d30db219e4345875d28d607b4a54481385a21614168913b1022001c6a5862b287e18dc2b783bd197210d433c86930d16540c2c494ff29e2204aa81c5530da612fc3ae513b8a2244ea409cd650596347a408c0071a9618ac31b82d1091e540c19188110d1240fc3d284e70f460a2c40955038aa620543694811800e352c31582d1091e15bc1de83230b1616140308cb90d26204426c84ef0aae1b640f6897d17a225e2a7cca81109229b2408d43f10210c8e276832290230e143d687a329aa0a2c1468fe11fbe25f41778bee88531eb46b24323802a119c19140079a960b442b7836f077a10a400383e1102253e434486770d22171c2c485c318965422a80ca5b207629c2a7cc8111a96001c1f083db08520b4431b83bd2a02162400a856f06de5434a7c9502aa1b047ca85c5b30b8e17149c18010a9f315bc14094f729f154064088d4b000e0f8416884290ade0ef433a867b29fe15446c254a98b16) (ReplayFast.packedGroup 6 0xb0c315800708721fcc6a48e8b10124c847a251558ace15ac2de8e069e8b1eb43d1828b051a522c892856a90133a2c16184390fe61fac3158af71e8a16fc404880b0f46550436a9155051a01c27a2ce8b15ee0b0c21c87f30fd618ac2b385650206120c030955d043e542c96b88072a8d3a2e21c87f3000e1e642778f451d164494a9985bd2b0f1e843cc82dd1dae54540175533903e553c2b44e8b8f320b0c315800723ba3a2c369855d103d3d16161843909ce1e843cc8d490c56001c2df93211c9a54cc3cc87f3000e1a4c1f290d71e8945ae170827921f13d1603a82fd0fd110e616186370c2a001c1de843900ea16fc8b593210d52561c26c87990f42139c277881f00de562421b84350d260f942f082732b1a049c0308203045e0b5c19a82df15ae2b5400087b3130e2ffc4cc87dd08fe3d12ac7c313061e08f40f24f45946a2a843768ecd1e89563636781ed0ad203440305589858618ac0039533a92e54cc36c55878f5a10e4161862b2a8f4e743d153218b7e01d403b86370c56381c2b287990f42139c277881f00de1d6433c865d07d6053c02f9320a2d716fc03b800723b61e648b585670906381c39b953488730b0c31580072a8e139c2da85650872561c3d69588ab17003406a955d00c156262738af7198e1e8c40f80950e9e55b2ac3c5b52b031eb4aaa44398b6a20ac21c957d8e6e2072abad2e715d9551e00385b52a8e1e643d084ef103e502c2b4956b89724b8aaa3c5b50aca159ca4b8437086a543ea3185e0a9771e847679468a803016c06a807103f14f7e05080588873381caa785bd10390b0e9ef950f0872139c27783f107de517c1b4805d086e54b416150e9a6f20582766c05901f22f42161d3df0872139c1b4950f09de0fc402e80e10ad24f343f987a10f320b0c00385b31c563b345fd869e9d9b13bc3cc879d13fe3a2e915953093ff474c76689fa88734f7ca878439202e415421b84350b6e43a42b34439a7be543c161800713fe55f4a0087f30fd6529c19a85cb0b4e16cc846809b2a7e043422f905500c2435c21c82250452087c745869f297655ec96b54bb8e3e48ac0e782df2976378c5a34e8ba7be543ca0087f313fe529c3f585cb211a54fc22f90d70b660cd47459581001a003c9618ff91fbe3f847b0893ea80327fc9ef950f0586001c1f883692802017402f85650ad61a7c3f380e10b6655aa4ffd3df2a1e0b0c003951f0b66381c2b5952b07e227fcaa3805d00be1a7c3f9836505ea4e42a95d52b0b961faaaa3d54707e14f7e00393df2aea1e7427383f106d2017c36c92c72b070514a98552d8b6e54b2a99d5330ad155fe0709327097e15a2abad1352aea16dca8e8567086e10d4874557585864f7cabe80072afe169c2d995830d3a1a7cab784372aea1e5c3cf9396aaeb55bc89a958506d255bc56a851d2a861c7c12c957520f21ed2aa1d58508be550436a81e92a85561636982550db1560e9ef957d2afe16cc1619135000e500474586a7086e0f8cac0800d001e4b0c9bf8fe912ca0a045aa55818c121d2caa086d503d2550c28e557fa26a1594a538368aafb44d42da951d0aca159c21b843506d2178408a94a6aaf71e5c3cf81c0aaf326145e18ad92aef3b7453f5575930a2f0c3fd8ad8aae706440a75571832e0972ab7c00d2adb003c00c556b80264b1cab4c7972a4d559e5528d0714dd55960b3814eaac701d43ae9534aac322440c6555f80ea1d72aaec74f03d21b52aadc0db00dd4e76146939c9d171a1c7458609280241541f6951d0da64b2c02e874b023a542a004c0091c9b1eac72640098c123a2c00485bf10163ab43d586d504a2474aa00c6091d1632dc1f8836900be1b6480b9327258d4f7e1618007077a514c9ef84e709de32dc1f883ef28be0da402e84372ab61a1c9f7952d0b4e16d4a00555b89de1e643ce869f2a5a16d42db85b3294651a40cf9530aa4f4e5ca935555903e553c2b2554b9d622b329efc2c3000e552caaa93df2762554408e843707da1a74aa3c05d2a8d556641a92790bc95556aaa83f107de517c02e84372aaf20d486c540195b206ac3fd89ab1be230d430f9400aaab552caaa85b527bd555665b955386d216d42b25551a7be4ec4a90851caa9f12e4703554da8820b02aa5c56f19a955269ef93b10a3a16fca3655478fce2d52185c8cd06154e6e3ce84e700a20da475342c385864e6ca878512a7370b0c9cd879d09ce32dc1f883ef06d2017c36986d91d4e4b1c39c953b264d55161a18312aa83184499386d4a73744d49cd553d850e02629cdc2c32736540c34c805d00be120c1f7951d0ad654fc80b8ebb00264be436b81f90a3a09ac91f5539a02e117ca9a85b7198d54d606880db2a6a0182a99c0db05ba0514037539b858654f421b80072a720f8c28e939b2a661d9ca9dc5b72a4554de7708de2aa6716dca9b543796922ed29cdc2c32a7a10dc9cd9437000e54e428e953f08ca0f8c21a94a70b4e5514aa0953b06ce1e5c30886d12a6605fc030935521b1551639d92f926fe3f849618f2b1fbd54ee36a9541264e550c0f4953b2461550e03081f9015201c2aa0c0ad015601847c18977127624c47958978aa7f1594a90856aaa7b41543518735113554e61f8836900ba017c2b2856b023a3aec3f3801325f24b1c36b87971f4a0b729cdc2c32736123c84783ed086a)) (q (ReplayFast.packedGroup 6 0x15bc8de95b0a9eb052c16194f50d16161465c55b7909e2b3a930d261181d53d6a7a8ad4ab6b2a04ad9cc0f17c2219aa7ac14b0ade0b0c31b94f50d4a1ecc4c38bff15ae212c6ec95a8a9eb15bc1de83e729e956c677087b5130e2ffcad494aca9eb53f46e7cdcf29e956a63ee95a7867a0d3452e552b97fa2b5a21cc14b058618dc31583bd0b0a32e4349868b087216145518adb15023d762b78809a4ea303a21cc3bd087215bc2c294fd0b162ff44048c379eba26725fecc0f14fd20263d682811aca13bc3284439866a16142b783bd06ce10a426c87b317a2261c5fe8aa482970b0c61b843902961fcc404862b000e56cc33a862b07d638ac56a8a7f1b0a2b643d98985178613bc3cc88670e3e26044fd4c37887230dc161814b0fe62024a9595a8ab4b29f45398a7b1f7b263439085f51f7954ae21c8c370586052c3f587f310120cd400383bd10621a94ad284e707d254ac86b8565089256c40d587b3130e26344c2895d19322d145e18fcf0ffa545cad39578ab4b18dca4b83eb1c560a04a13953f0f322fea61bd5a5058610e40a587f3101218ac0038c372b67139c9d2c7af274a1e8aad2c2c30872052c3f988090c560ef4ad2868d2aba0fa456a87f321ae0cd4ad88a7f09ce1fcca7784e70f6647844c28bc31dba169c2b381032a1601840f492d70e3e219aad8ca8515962a5c5388e8b07fe09e43da8b87131a56be64c95ad8172107aad2c7eb0fe6202441886a490131a4c1f2868b21ae099ea148ad8829710e416188090296569413355a9ab362b72ad2c3bd0d1619d4346853909e65694acd87b3130e26344c2899117fe32645a28bc310a23f3c85095a9184a3e641ff95ab86e229caad4c9db14f62944abc82ef15920cf44f88c0f072637d437281251fc9569e612884f0e4217d47cc86c1048204d41ff89cb2209569652089ef150a2b745698adf1596296c54b83ff067a0bbcacc87b31332261c4c689910dca1b9c5ff8c9910a21f7420f8fe5035e568607a8398aa9b15a4ad080e0a8172a4c7908aa284cf0b0c404868b07d6525c21c86750d1a099c0a58637077a5534a0555a3801e0034a5a540bab3a525cacd8ee10f6a26145e1940b0b4e378cacac7ff2b2a545aa05c569281656862778564ab3b2a1456e8ad31596296ca0d8a7104f20ba4991554daa9a026ca3685690b4e567472a559f9dae0b4aacec5a705025104acd82bb0f660b7c4c689851bc632645e190a10ffe565639095789cab2b2c5538a972836140472a890eaa9b0a04aa6557f94f63704533509788ee3da2811c1ab1bc5202616180070872052c1338809204619ecaca83e915b206acacd84e70f6626145e187fb0b4e55fc84b8564ab2b525c1f5848900ba2b640d584130eaa566c6d285a70982532c2b2856b0b4e542c6f1819720f1532e2779586a85329fc7f48a6aa0470b0c003862b0872052c133880929961a9427387af2852408ca5154cb906a0fac24486a50f5e50a4a5185b31d2550a64c087af034601c414682dc901310e4133814b058618dc21b84350cf21a4c41a85df0bd2169c56c81ab0ff626ac61a94cb101250a2aa1c19d1dad099e1618267029601dc703868b2a865652acdca8106e25282acccadd15a62b2c3d985f5131a2d14685559580ee381c1f584892b29565e3cc9016ab2b16dc2b481152b2314dc2f0557986e229ea133c14b00ee381c21c82c3000e099caa1c4e7202d54ee4c68c991ed1506e26d8aa684cf01dc70380750c6e18ac1338693283601bc277901684cf4e7403b8e0700ea18dc31582670d4a506c3d7806f01b615a416b85a705be2b54abc87bc84cf20d4a9d414b858618ac0a5843904ce1a3431b959109ce4784aca86d52a82565cacc8cc727561474aa192c306e253329d5c5cb0b924eaaaccd4011da607a4a85559789ce4784aa086d526fe25dcaa1824903d2147491f8ed301aa331aacac71f0e764be4961937f1fc23f7cac9cd9110cd5646161814b07d2563413353aba7561b52ac6c5b7198e54d408a95898ece4b063b485e482970b0c133868b0c56001ca4b92c10da61b640a28739264e052ca97d52f202d4f8e2db8569022a17928f0c46523c1477e9938f449f9711948ef4e8b85ca29c2500c37114fd099e7e582c30c56001c133867b0f5e30dc2738d850f460a2c14682fd140130de4c092c084cf10e441a8fcb1d160b0c31b862b0d4a557427383e9264253bc26b8dd927c61454abf85cd04ce003c918800d25863fe49bf837111ae24944bc82e5186e402a133d5850ac2044c03081e904ce08baabfc835198e179407f9558a7c7147495785e89bb30a046ec4fcb9d1610e416186370c560ef421b843507ce19e434988350bd2177c2db85b3285253b4a5693e3287a2e242bd8ee109b6169c3d98987130a2f3c6218bc310ee306429680591d9a026cabf8a85067a3f2aabfc5a71bc61c7c36995410aba158404c8edd12613f2e5208a85159629c452d84031f9550a61409428aac7463428e555da92e0fac96086d30db2561402e80132afe01dc3ae5547a7c61e8aa77d3210b6e558c2b353e39f420a2c14689311fd22592990c46527c53d1636a922b29de1d72745c2c328820d9c74586791b0a139c1f54e8b86ce510421c8835058618dc74583eb0d4a139ca1385152a7e043423284d721b13a2e21b84350bd2202608490d88873) (q (ReplayFast.packedGroup 6 0x157ca2685df0ece4ffaaaec4e7292e052c90595d707d6122420986a5296a4ffc38f955d15a9560e4ae86baaabb1ecc168c98d168a0b42aa3c4e71c9e0fac2448413292e18dc277879d029648246f695d70d4a573c3aa93ff003252d63d0879d2969393e2738e4ea91315a49f680dd2ba9393e27784d90cb60ef472793d192f225f49ef89649c9f1a2c1f286930f4218dc315865b0296001c7279583086a052c9e885de9c9f1e843cc85b5103e1c7c727920b0ad2035c03081eb029e061456a8ee10f6a26345a28acd284a2b12727c7a12a9e158c5aac1f70665196e0a580070506196c5aa848f0a2e4bbc90f8e4f1d292d56aae865b09ce2d5421b814b0a2a551c14180072911551e31b947187d23a525aac0070296196ca3884e705062d52a38c4e70a3a551c05595e528e24154351803b2a3a405c2d995e700e20bd4acf55e7850605a400781f1032209ac19582b5039d51c6273851d2bca02ac0568283086a0f8c34c93d9243e018419581ef03d625e44ba94bf128224ec4bb85a728e15796aa380ab015a0a0c34e83e3243e018419581eb0031551e05580ad09ce0a0c31b83e92442487c03082df065607bc0f5897912ea52fc2d385b512ee378c00c87210cea250232dc14b0506001c32d848f196e487c31b8c2d058253dc06f80b08cb7196c21b83ef0c6e052c0039547246e0a0caf287c91abd579632d84370a6d578e56d8adf1592577e5688a951f7b3ef43d954b5801e0644a26465b8296001caa3923718060ef4a5a83f107de017432d86950d06006490595df066a4fbca298abb0c3e2cec4cf95e1a8ce2b5aaefc283065604fc328553381ba16fca99555384ea431e0ce825c97f7183403b807501ba565c3ad8333028a19ca32dd4b507de2fec33f83f100be052c60180072a8e48dcaeb90c70d0e19fc13a88352a4616cc00c82830c1a003c0cf81f104ba0ccc32d855f0f45431e8639552aba3351c5748d26aa872b6c52c8ac928e31c84ae8504d957a293c9ee95d097f752d41f8846f00be052c601945f07de001caa3923705060a4c1de95d717f61a649ec904d2a8651c43cb86132ba7052416e5543a7de48dc141815102fa014c09f832b066a0accae994030c46250c59d8bc3131a267caa185650b4e1fecaee87211a4e2b22aeecacf2bb720ec52955438f320b52a38c3bd02960a4c0039547180648dca5a83f108de575c5fd83ef0d32517c826805d279a4f64aeb92370506574caa185650b6657544bc897528e225eaaa1d23705061e6432895431d6d576650f8b18aa870a0cac195d70ad2177c1908767029e4ffcaa155d3a7de275c5148abd156e293c560893f157204ac3d9898d168a4ee4ae4d1051849413617f920b241e25e44be8941127e235c492897b0bda2e243d984db1a4615f402c898502b6413467b4bfb8296001caa395d7296a0fc402e93cd28be48dc141869f2b92006490581690eaa4ffcae9879717f5575e06e85b70ad1574ea2681912add52d60038c112969555e19081f12a664f4caab55c7a8d207eaa5ac6370c56052c003954718060a0ca5a8f650cf20fac24495c72b95560e2af95830665523e31b862b291e52eaae5c6371eca20d433d862b029648dc2ef93e30b4e16cca4795cb29765422a26d44d001d52ee3cc89ff2976528aae5c6d32b0a1c7c7f08fdf2ba24dfaae3d0c71b71555e2df800ea18f1eac91b85b5218e15a495980dd2ad952d60a58283000e551caab92370c6e1a2c1f5805d2b96122402f868d0c56574cae385a70b6616dca5a95d5801e07c40ce814eaba748dc9e18ea72b0a482c38f87390bbe4f8c7f08fdf12ee169cae8c2ef1bc5572e34583eb09124f662da93d8ab7b1cdc9e155578296300c0039547246e56f41f5805d0912572caab55cfa41601ccae6c6d32b0a1d72ae5c14b000e551c91b95bd07d6017424480072a8e57262da95c78ad2178406e8128ab7b18dc1f2921f1d2a30b406b80b0aa8f0a0c2418369243e18dc1958c2d1d2a037c33881ef03d6522aa77c82f0fd546f6273953f0a391efe037956e8297052cade84e71fda44d4298908d0f7e1a0c808515383460b523dfc14b2b7a14c48468fed226a139c3df869520211efe0a595bd0a6242347f6913509ce1efc808d0552a7d1efe0a584352b7a14c48468fed226a001c8a980a9020e17a42f087bf0f8a16cc2db956f202201c28a9cfed029656f4298908d226a570c8de8fed02961a6cae395bd07c610d489a84e7000e53bc990956f0a621ea48a9954720221e7c74755c7829656f4298908d015602b42738fed226a0f8c21a91bd21b21efcae194ef26423aacae2c0712add56f60a58fed07de10dc1f8805d06d2517c65b80070f52454c21c82d6aabb001c6084fedaaba3fb40a586910d1218ac8de95bcab87139ca9f93b11c0e570603b946cab7f1f1416b55bd89ce551e3d49546aabb001c608814a9fdb052c34786770d1218dc31591bd000e40fc65c955d1fd941068999040a2a71f1486c4fed89121a3ca4b8cb90c56017421c8fed08721a2433b87550d1e1e64277841327fe454ca969586ab771b343d155b9956e29444d98a66ab632ba430f54f585020bdc68f87a3028627528dec14b000e0b0a8a9c7c905ad10e63d0856b202e1f9a161c7a51052454a0a5c14b0b120b0ca7a867515aa10e416194f5029619e465c86750cf6) (ReplayFast.packedGroup 6 0x3aa73c99d132e37c45e18eb929c706ac3fd51558aca159c1b480d70d3a10dc00980af0a39431ea97814b00123cec695865b000e539c6a4915501ae0a3c1de94e30e8a07c4195836d04d2431aa73c009000e55543cb94e6aa5f052c004915501ba3cec1478d2b07de001c34f95810b7a544e3d695269da72b3c56d95d1157934ae1f780090296196c1de862b0c6e3cec14795130d1a1a2ca738d2b0fe60cd41ae835f1da6551ca4b85a70ad60c840a78b9b830a2e6c5cc87b3130e26345e78c9921424cdca0f891b14cd34ae1f7862b0c6e3ceca89868d29ce1a2c0a580090cb6001c6958f59202e0a3c2d995d49a570a3c09582ff077a1594aa384491c0e080c0f58e4f092e0cac0c283352a5e3b84acc8d2b0f6a54dc4c68985168a2f0c43b87ff048a54cc5618a8f07fe339c3c78652aa671ed44c28877266e28b44ed8a8d208e2bbaa97ca39159e2b7456394a10bea0dcc427872100ce2544453895d03c61b02695cee10f6a263461a8b452b3234ac5348a311586277c5688a8f07fe402c3fc86549a573b843da899110a226345a28c99130e2ffc61a884f145a276c5288a6715922a343ee899920160dcc37288391e8624246f080f51a56108aa73c14b0012539aa89c14b001218ac79d828f0c6e0fbc32d95132a5e1fcc1ae95470b6616dcaea552f8c560a3c31b952f0d2654ccaa38f59202e4c6ca26c5b32899551e2b285670906035c0305533851e4c6c727552faa5e169c56c81ab2a6e2b52a97c6a5106a548aa89c14b001218ac79d94e7851e2cda79dc3ef0012052c00394bf0b4e3d6491b8979128225d483c85b51e7625daa5dcf59296b48dc00c5079805e41e273fce7f00c1528e004814b1cfe4d42a44c01927db0a443d153e585d2378a1f7c00907de052c686c6092a110fbe0048d0d02960fbc33f951d20aa405c32d8681246e4f941f6805f03060a3c9cd873f0f5e12ec6abc60d1aad4f961de897e87df00240a583ef2762037c00c87af0c1a41fa9ebc4bb097e19ca1f7cd0d0012052c32d83f107de0da402f8687246e405c2b28183003216cc9e6c28f27371834a26819f001d39fe1ae87f29c9f07ac0a74d0d8296002431595088f7f1e6c14793d08013052c00387990f42139c27787bf06d24f5c00487a10f32001c73f84e70012022468687bf07e2017c32d83ef0d36060c34a805d279a0da4a2f84ef0f42052c003801906da0cb406e939a9a1b002427387bf07de1a6c34a83f100be0174044814b0cb6001c686818309de1e843cc879d1c9e00623dfc4e7001213bc3d087990296001c347949727ae00243d08799000e1efc73fd5bf0fd51efe3ce800909ce18dc81f848900be0174044868f0826525c344814b0cb6001c3df8e7f09b21e843ce94890b4e44629cdc7a10f3a0cb472b855f27da513273fc6890c6e1e843cc879d1c9f393c3e2836d1cae3802727c81b1cfe16f476787588f7f13bc3d087991d6d022633b868307dd002627784e70f42052c32d8007077a393c1f883ef28be0da49e6805f0f7e1fac004939b0d321d9c0c1897f0112037419981452a5d02263d0879927ca13042af8088a7cb1e843ce95d492ff25e44b2893f1276539c4ba400982961efc3f987eb0012139c727836909de1e744bf86d30db2573c405954692ff0024727869f0296139c9e6836928be13bc32d800700324f943aa95d727fe52d4007897f038a4fe60df825ca7cb1e643d084ef1c9e00240a587bf00321a7c3f984e706d21e74003955727ca053c0e48e00a7cb064c34f47bf89ce393c1f7843706d2517c27787a10f321e740a587bf27ca4fe490586d31d4e25e401789770e3e177c94b85a71bc54fe6003814b1c9e00243df84e707e2017c32d83ef0d32060c21b805d279a0da4a2f93ef2bca4fe2a47d51314b14fe627383ef0d3213bc1de897912ca24fc9f0893aa7cb139c1f7843728be4fe23dfc00909ce393c1f78437279a0da4a2f84ef0f3a196c0a580070d3e1efc00c95cf0eaa575c9ff956f296a07c40c89305838a09723dfc4e706d213bc3ce93052416561474487bea60b1e6427383f100be0174a998bfb260a52d42de93d4a60b1e844bf836d06552fee27787a10f3213644bc8965005e4d344e88975252e4c8a004c4e71c9e0fc402f93cd06d2517c1f784ef0f421e640a5865b000e19fc343818317f61fcc004930527af482c75b5305abae13bc3cc879d27a252ec2d993d697f7393c27383f100be196c1f78687030619fc21b93cd06d2517c277814b000e4c145fd920b00312fee27787a10f321e749e88bfb297616cc9f253d180e201cc03794a2a60b393c004c65b09ce0fc402f83ef0d0e060c33f93cd06d213bc0a5800700124c1400c4ca7994e273a727ce4f086e139c29b4e4f89de139c26c865b077a4f44727948f09ce19e41f58489292e18dc0a5800724164c14ae553d7aaba1e843ce856909820c849eb555d8f421e7432e84bf029e551e1908568a60b1e843cc879d2a66551c72b93052899523e273865b09de13641de93d102961fcc273867907d61224a4b86750c6e13bc3d0879d000e482caa395d7291e16cc2b48321029e198432e93feaa8f1e843cc879d2aae0ccc0a7855f0cba207a727c63709de1e843cc80071c9e551c75b814b09ce525c1f5848900be0174209865b000e5574af2c36d2bae1e843ce832d1cae)))) (q (q (ReplayFast.packedGroup 6 0xef42d9801117320f5c34c806102fe51dc0f38269209a08ba5ccc00907560ebc0a684ed0ad6035c00383bd0d4609ac14486d106560cd476990c704d6065c12e871f28191b460f3825528ba01821f7c0d70736001c1de863707b60f8433a868d07be01842d982030022079c134822f066a487c2d383ef148227bc56e8acb14e2566456f8e55154e296c0c38b8901463ba21f7c5a707de1c7c94f825d030a507c5cc8da120d50fbea9b87fb159e2a4c56389ab064717d4a6b414d89da405c8f09585002100261f780090296196c0a683231c461594739951d21da0da2191c3ef29de052c0a680090da23d642b5831f01ae48dc1f7865b06461e947a290791d320fc283cd07921db10dcab150799d320fb27a2c62b0f4534ae3d288271c350c8e0a5800907de05343688f590ad60c7c19a8d2b27e6169c1de83231ce6431c0d587fb13522ffcaf043238da2052c32d800907de05347ac856b01ae3a641914d2b9a5652ea0a6c6d107de00240a58007029a52fcaa3828f25f905367a2814d29753d16695814d851e0cac0a6947c9a5719f43448c158c2651f2368c3ef0012052c0038d2b0da2388c2b2856726a22d3c06e8229182a1e9440d881f0d9a50ea60ac483064611940a58c150c224e6c8ef4c1589060c8c00c46d187de53bc003814b27c21b4469594a3000e052c9f094b5182a001c0a593e107de002432d84b70ac22c4c1b49055086e1a0c28e831d021a43b43d14c15800e052c9f083ef0012196c31586770d1e47849ea9497063a15841998c8b03de1f04876810d182934ae1f780090296001c7248d2b1e8a388c2b2935100e201cc0f78c8705861d74a68867720a93d166958007029639249d594b49ce718aca3e4d2b800e052c72486d187de1a240a5869520aa48dc49f8697127619f44a083bd0cb625940ae8bb512862f0c0398071005e0024a8e85a7202e0c8c02f805d000e483a1f7cd2b07de00240a580071ce64f843688f452a262c4c91b901700e201ccab74f458da2001c0a58d2b1ce64f84a5a8d2b0da2001c0a58e7327c24eaa368c007029634ac73993e10b4e00243688f452a06120c91b856b12f20c8483c86d70e3e1cdc6f189769e8b1b44003814b1a5639cc9f08f4507de002432d9154a7c3482c2b08b54a2ab45543cb879f162648dc75b4b138f3e15845895155877a4f541b493d50ac20a2419981f50d9e4554a9c94c08da339cc2d38d2b0012052c0038e490da2540c02e805f090648dc80b8979005e01c403990790f6a26145e1920f9ace1e5c763c79f05b9359eade93c31ace4dfa724c28f1c911b467a28e731a56052c32d8007077a3b1c2f5879f06560cb473c86d101be483c4bc896527c224fa763c3ef1e8a39cc69580090296196c00383bd289a3b1c8aa544d8b4e0ef4a268561065a0a448aa4f459ce634ac1f780090296001c315863723c23d1434694892a274f5424193d50ac22d54a5194e7a7aa15845aa91e1063a0ccc0f78061021a026400c431d85220c746bfc0711afd5226a44943729473b1c00c5437ab9a4eae2b0832d052200627a2c6370c5639cc69580090296196c0038f45275650dca44c28f03ee395c0a75437a86e169ca2685611665513691b90170da6483c4bc896512ee1c7c9f254378e6e1b4c2b08b3ca75734ac7a280090c56478473983ef0296001c2da95cd0ac20cb45aa879b29113d163158e731a5600240a580071e8a1a2c9ea8483292e0a249ea8561066607bc3678061021a4eac28e53d58ad60c8436c4f458c5639cc69583ef0012052c00386a5086e10d41f2930f23c216d4ae685611e8a2d561478b549e8b52243cd833303de018408488350bd13b1e2df829101be469ca604e739a560fbc004814b000e388c2b2856726a2120c23280dd03de39cca818ec706560a3cae24ec783de03747118b4f04523b1c7a2861100313b1e06e95129ce73b1c32d8d2b029600249a881ef0ace03742b2846507de001c1de869f27aa0cac6438e730ed608ba9eace23169e08a48aa86111d923b3c007515592f2259449f8941127641ac0ae94369d8f34ac0a5800926a207bc1f780070c5618dc763868d16161594232856701ba4d440f78e23169e322c3d68f449d8f052c695800926a207bc0038b0b1a56052c004856508ca159c06e935103de18ac36a922b0c6e196ca5182031c460fbc5a78c8b1c9e25e44bd906b130e26145ff8bc31d8e1a2c7a288072a453b1e4a08071124a196c4b2862b0daa185435486a50e6e25dc763837319ba2bcc23f86ed12c642ac41c4d2ba2aa052c9048d2a9e77064412e4d2b8012052c9ea8f59202e3cec14780072a664554695950300be196c0a5800927aa3d642b580d706d94d5e38f8da4a18f2b0456995d115bd34ae8638d2b0cb6052c00493d51eb2405c1f78f3b051e001c9ab832b1cae262c0a6944ca6af4fbc9ab85a7077a413619a904d260a2b3cae88adaa7ab052c69580092a3a159c21b843501ba035c9ea5305a0d6261c61f93ef209a503ca478622a2ab0fbc69590c702963cec004865b000e45547ac901729ce1fcc003814b0cb60fbc6958f3b218e00248aa8f59202e15ac3aa869f051e0c84aaa87970b66003c0c893052ba955560a58009000e196c1f78d2b1e7645547ac90170d3e0a3c2d99526a9cf169c14783bd15ae539ca3383352a670caca97c1f10b66) (ReplayFast.packedGroup 6 0x3c446cfc7dd069a29aa3bec3d7000e1a2418e863727aa0f5c004848f0d16525c1f5801509da0ea42b6810501ba0184a308d9f06ba3ddc3be8767285e4d52a30c637289b02c474a4e7d99ba29a23c0c4ed0ada03743c0944b1cfa00426cfd3d50c561a2ca4b8009091e0f5c1f584ed0ada041403094390d1a18dc2b783bd205e513438f8d9f158e51765c48a9c9b3f51744a88b45179e26348358d9ea8bb50946468a9317122a1aa12cacf17122a7a9fed42527f95136004848f07ae13b42b6810500c203741d4856f000e1e04a25801103ce09741178185066a1f744ce8953186a41ac56395b715b9512e26693fe8f031e04134950ca88f1d5420984c12ad92e6674a8283043a2e62a1dd4e11fbd0c763d691da83ff50e40f7855b08ca07fc875831d065d50be0f3950ca83f15b40ff90eb0522522aa06c953186a41ac5638add15265044567540ba5de1b642ad93aaa6af19dc34183f2a26b1a2434a83f28aa3087c36c43d78aa2001c16183d68aa300242c4855128160f5c00485530b4e123c2b783bd226a16141d793f907e65614341946529c6534c4d4455187ae1a3c33b862b281600242a985510b4e123c2b785850b660facae68ad929c626a45ff93572a55502e00483d70d12123c34a858507e54e6e64e94e29b4309446d043d7801216241eb528b8e8a4a2a425c2810ca10f5e1de80090ade4f541eb902f15aa502c6e743d78012123c2c580610b8a171c1eb93f927aa4e6c2b783bd04d21e2438f884b281616d42d3902f28ca1fec4d48bff2971212e1eb93f90012171c2e2848f0b16018413487890e8209549cd85b527aa169c2b783bd0c6e0f6c117940b205e47844cb884aa8170024247858b00c2155400393aaa7ab161400453ab851243aa9cdc3d7075e00242a9958527f140bea7e8ada87af0024003814b091e155490b85510b0a0fc41f58f450d160a4418fc28f003107fe14781eb06650026004801509da0eac1d783d7063e07fc2b24d158a62405218fc7f30fd615ac80b943b063e44920ffc3d7000e0b0c9cd8d1500120eac1d7814d07ae001c9ea93f9075613b41de81ff27561a6c34185a72a7e431c3d494e329ea40ba9d5c07527553aee9f7948683ff4fe41d584ed002e005434886770b4e1d542b58ebb00b607fc13a825d030a4fea9eac3e109da4f52043c7a9010d501625f875aa7f316cc2db8010a7c30a0c3d1502fa8a626ac6f88abb1ebf3d7c7588a689ebf3ac47af8a5280ab2a3c5298a6900aa2a7a68ac3d71a2a00241d5939b07ae1a5434484ed002a40bc003800907560f5c1d7814d273619f434b86950d12169c1de93f90f861f049f085bd0b7e20643a28010a7f30f5c003800909da0eac1d7814d273619f434b86950d12169c1de954927c330448639069283226ac739502f87e6017481753d58a625542834cad1152a2b24a8d9068a75751842b5539b80120f5c2769357875e51f21ebc009075613b41eb8564a63b135cac85319a24a549275ad3c71d6a546a982ca8f17ea294a97eca4f1ed22a2a80ad3190bc10f5e00483ab09da00541eb90150ad6405ca235267959e502c563520f88fe1f6a8f0cbc310ee39cc54b8acb2836339a80ac5b5202941363d5931ca02b00241d583d7075e05348269015077a169c56b945315b22b543d98987130a30fc5ff8bc30fb61ffc7128eb1278d405600483d709da0eac80b83af029a41341d491e10b6600443a087af202947862d383bd218e477ca0350c7950a2b7c19e90c6a09b13b41ed904d23c219ec56c8d85285147862d391e115b141361f083db0c6e00541d584ed0ad6405c892953f0cea1a342d3904d23c3566c8efcc9d1ce5413643c959c9ce756543fd4e5597422a8a1f7c7ab0ea640521ebc3ef00120ebc1d58e7309da15ac06b8e5507ae4134a84869ca0f329840ae8a4aa09b48241f74e7fa09a2a3a739c009075613b42b580d71cfe0fba72ac3df1cfd0fbe2da83ee9b43092c1174b9b866a08ba1f7c0092a220fba5ccd21f06550fbe1f7800907560ebc0a685a715aa326c4d594e315b10fbe00483ab075e053427690170ad60fbca88877f0ece035c2d38007077a2e6419a832117363b4c8638da1243e0f5c1ee85b3002243b412e8e73030a5744a174da1877a0cd43bf8767000e431c76985a7260a16ccab8801097370cd43bf87670b4e0ef41ed83e10d1a0f7c2d9921f00222e6c12e4b99800e0ef46d08b99280a0a0c19581db1b424fbc1de8e5515b62b3c5638abd1a8e1b7c390894316be1aea72ac283065636842d383bd1caa0f5c1ee90ed1ce654a43d94e73956e2a2c7908a9a9cab39540304b999b424fbc3bf8767000e0ef45cc86990b660044739806107ba41e456e8a71152e431c5538ac119060a84a4c50798b4e499c87690791b4a455694f8721069a2b2283ccda520f24f72876ca8f160e413283cd5d12895413654f8ac31dd3136c6734e7383ce4fe41174b999b42005c351817f07ae2e6272ac1e72979368631b83df173316cc030801103ce4d521f7c3ef2a220022368c4ed2a110fbe00483ab09da15ac80b83af029a0fbc06b800717320a0c36883d700c2487c19581e70436368400846d18506169c00383bd0d4616cc008826b0da20cac19a921f1da6431c24493570f11368625884bf0f112e6600483ab09da15ac80b83af029a0fbc06b85a7002e)) (q (ReplayFast.packedGroup 6 0x2f0c4c68c991816261c5ff812507163a9c8ae892f0afe11ec84b4ea78ffa1fec1b9838d0b5e36ec4488f3287171f743ec821707161ff461794f09b9f26145e1898d168a32646e78a31151e294c85090ab07fe00d4210847521a6242448588ef07aa20e41d1872d0c99373e4c28bc3131a2d144c3895d050617d4390884f1f321b040c2836f03b60b4c15a832a9b431c846e54d4b88c201ca49ec46100211fa6a7b86508f033b848358985186a2f0c3c047bf8ada121490f827f985a0cc412981fa8297052c711868b0d1a0bfc00385390f7e2c6c14982831b9e1ecc4c3898d130a2d1443b87e915962b4c52d9599152e506c2fa8b91030e339c83e827f12791fa6346868b000e373c3d9899110a226145e1898d1932261c5ff8bcf0fd20dbc3fe94fb185e352c5648a51151a2b0c59f82ef0e52136c50b8da09a9730bc3fe8f990e5a28c44ef8ad1151e294c59f83ff05de420c41c8d4b19ed373e97687a30c8213b40b889788fd31a3434587b3132221444c28bc3131a2d1464c8c0b130e2ffc5e782dd030a1fa43fe94fb185e373c5648a51151a2b0c59f82ef0e52136c50b8f43041a098c0da4dcf909e1cb451889df15a22a3c5298b3f07fe0bbc841883919ee083498247e98fd22b245288a8d15862a7417784db167e0dcc6108a171e860d3c37389989b433d0c6a5c34f1bea266258dccb906de0a2458d4cb9a9423364770906b130e26344c28991186a2f3c5a28bc310ee21443c094fb148227bc5658ad314b6566454b8adf14e2506c59f85f5172206245798a17107237d467b4b1b99722c6c4f38a39158e2a8c5498adb159e29b4a5084db06e650341ff899d17762cfc7778af299732c9cacc4b1ba0d626145e1898d168a261c5ff8c351dc21e0416e81850fd22b245618a9d14ce2bcc37386e5167e136c1b98c211e851fa642790ed0ff24ff23dfce230f2e1e643cd86410aca159c06b87bf02f205c4030845b12ee25e44a0896f1f7a25d23dfc15113160c7c195836f29423b843da8cd9130e26344c28c35179e302c64c8b45178621dca7d8781148227bc5658ad314b62a5c56f8a71283617d45c88de113fa2bcc1ff90830dce2c623c0c7fd253e18dc7cc8a2d13b6402c56446379462277c8058ad0863f08a41b6414b8d16578c003868d0d16161c2c58061063e15bc0a5921f050605e491082c10c820b7c04d86071b4218dc1b794a10f6a261c4c28bcf1786353ca7d463785060b720a5c31f0ade50344ce89ab0fba39f419a82890c6e0dbc0a546378656087419581eb28ad0f5e114832e863f15bc3cb879b0c8205e44c5822906560dbc18f8ac915a22b6c56f906b178a3e6218fc36f2942336483587dd1cfa26145e1814b82963374538414ba2aa1ff2004cac7184a2b3a003c437000e0024247858526ad001e21b83d7001215bc00383bd0c6e1eac8ed814b0b1e4fa20a5c007086e0f5c31b8e4d0f56207caa7875123b64acc004856f02960c7c2c283bd16350c7e24783bd1b6e1b4465b84e70ada0374a1d92308297001c21b83d70c6e39343d5881f2a9e1d448ed92b3001215bc1de831f02960f8458d431f8cf2123c6db86d11972139c18f8f448da313b400880dd0ad918de21b80090c6e123c2b78585077a0fcc33f93e88cbf514c66d463787ae0024003862b0da2139c97783e1029618dc2ad941f03de502a31bc0090da210dc1f0814b09ce18ac97786750c6e0f5c2b6943901be1efc7a2865f1c9e0062368c4370cea19ec33c862b0012123c2b783bd07d613b43688d8529fd196e17190f8886f00242c487e927aa0024247865b07e61e0434d83f109da005c00a843728be0da41eb80070ada162c0708075022a06942f387c505a51fa69ea8009091e196c3c0913524760da42b783bd0b160184a1c945327de4ac455d4781a7aa196c004848f07e213b400a83f3086e517c1b483d70ade0ef42b6858b0fd21e0407081150bce20ac58dd02f1b9e2b523f4c009091e4f5432d83f109da0f5c2c583690ada00541f9843728be48ec2b783bd0f02038403b81150bce1fa475395cc8fd351946a594068f03002424793d50cb6162c0308369247615bc1de943927de3fc49ea8009091e196c1f9869924760da41f884ed07ae162c03094390ada037400b843728be423c2b78007077a1fa490f8283065608746d087810ece44f23f4d02f0fd23b4c404c34d14d91fa68358987187e2ffca0a8cdd14c9196e1eb8007101250bc58d8009285e4f5432d8fed07ae13b44048595075615b424791350d220054070807504e6005c03b895b0c6e18ac00383bd2b9a0804117833521ae29ac3d48f450fd209dc16f90f929d950be4048007058650baa2bc2dd1b4336840d2542f8012123c1eb93d50c6e196c7f684ed0756202489a8691002e0054315856d020a0384030807700ea57340d2820104e6536a404c0090b12196c9ea80090ade0ef48178dcf1546202454053558fba40ba6a5cdcf205d30deada8adc8efb1e842ac90ea8cb718dc31593d50012123c32d9457207d196e004858927aa0f5c004848f0ade001c1de865b00c2035c0888777065a1e8414782910ada522c233846503ea01bc6a5465b80121df49aa83db0cb61a4c9ea856f077a30dc8174d4b9fbe003c6a54c3795aa30dc6cf5355a7aa0024247805b0efa15bc1de83eb002a518456a902f14d6) (q (ReplayFast.packedGroup 6 0x25e42778e23271e169c72a42758296001c3208fcb0eaa1a943df898b0b121fcc1af835d04ea01840bd84cf027a125422b89f51a070deca1a43178296001c3208fcb0356340c0ba81bf0392256c3f982d306360c5c8ca85a71b4946568ca8566a43313b4958845b0b9e42ea681c14b000e19043df8fcb03561d54352898b243205bc09e895b0fe60d7c770827500c21ed42678985092a2f0c22b8d0313e9486632087bf02f608a48c0c5890fe53f2e904814a9f730ccc8c082dc93eb0a3c199825d01ba003a364c2910d911efe601817912b51dde14483308297001c0a587bf0c0627d43bb8fb895e313b45784fb9a4323f2c7dc940da87e047c89e49f58c060a3c90581f713ea117c23286d502de01843ae80d7287e2d5290cd21909da4a1e2778978a4332bc494389788eef1efc301814b000e1ddc141864102f205c4a3f8af1229a169c7e595cd08be154c2b0921f243239e461694c127cb0dbca6147778f7e180c0a587771f9657342338fb906de50fc08f800f29993ee67e595cd08ce15842ae855308be2d54a7394368eef1ecc3df860302963ee43bb8ad69f7313b427795cf08ca158ca3f81f716aa1b54a1f875c9b130dbc0e04777800e052c3df8d89130e2ffc3018af1250e573c7dc845f08ca07dc0b786d526a201843ae943f0eed4a1e14880df26ae388c2b694c908be4a1c0304fb9800e2bc44b2807300e21d7436a81ef1f724d426c4c6030c812bc623383bb0da612f4ae649f5a41607dc0a784650daa09643ae47bf82962b640a589f515e24f943df8ad497e72fcc3fe47bf8c5a181c3ce82831b120b7c910805f0f7e359a6c4c1ab0f6a26145e187fd06de4d5c9824af182964f944fa80070c82052c56a81ab1b122bc2a05d2ef0a411efe14180df0f7e388a578c17105062bc43cc84ed09de3ada578c1770d4a05c4141935715e205e484b85670aca035c06e806108b601c40fd832b0566567a4fac14b13ea4f9456a879f0356359c9ab8d8986de36226b3c6070c0a00624facd670d26052c0d593e513ea0dbca04c7fd135630d4a5853e58b4e5114a71539b8b4e4e6a4fac289029627d456a52b18ace159406b845b00c127d66b3814b27ca27d40b592b103f651a43d193572812159c2b68485242d50260fd946901ae01840fd807108b615942b787b3130e501e5ff8d9f15ad4f966b3800702ea19029eac56f089215926b3c14b03560e2c6b387970f3e181c98280df26ae0ccc87585a703f6094456a8de305be0b529abc0df1c4643ac84b53058c0e18143cf87971d6d4ac6199832b24d7035c18f4d678296359c1c5c38b15a9359e4fa814b1ace05ec147898b065643c68788332a4cf228c861523ba12e0f5a6b3c98b04522b541c58b0a95e32bc403949f5800e19021ebc5e50876178a1c5c36f0f01052e003868d0296180c7f890ed07164dfc2db86031fe243b49bf923b0c063fc4876937f01ba0dec5aa83d68717052c30190ed1fe21a34003838b13ea44f406e811f16aa06946b38c2d24ce19026b3c11f07af19044c583d702f527d61c5814b0c0643b4346800713ea0a0c320817902e206946b3811f1cf2499e15982d29acf169c30190ed1fe2004400694c506de1ecc4c28bc31ace035c1ac8c2c93eb180c8768ff113ea2c5436a86d90e3e1584933811f05120cca933c5a7001e00347fc93e512750e2e0a5860321da3fc43468007071644f4933923b850619040bc81712475499e3018ff121da44f432080dd13162c54933817b06f62d52933c22902de0cc41488978a27b00347ef438b8296180c345868d000e0e2c320817902e20a0c89e923ba47613b4277806ea477037464593510ada117c1bd9216a27b180c87681a505063fc48ec8011001a249449d896f07fe1ecc4c3898d130a2f3c64c8bc3215645343cc84e7227a25f4396908317f2243486982ae8717052c30190ed1fe21a34003838aa3d31b541b7871f178d0e2e30187b3071619028aac71f1f05453684b9350a27b33f45e3438b93161b5436c871f178e0dbc89e838b01ba1e84199438b93160e2c89ec98b001e05ec1148b0aa1db1cec8a650978b0e52a2847d26b02f53fc623291e8871703741eb92b682970e2c3458a970d1a296c56e8ad3159627bc520814b0b4e56641ff87b3130a21dc83390470e463bfa1c5c14b0b4e1a2c34680071fe2169c8478ed31592294454687b3131e30ec27384f30a721614290809b0715423e2d385b30b6e3b4c5648a51151a2a74a0491d909b6261c4c68985131e08c46108bcf181630ec50b8a2d1b76224417980351e663ed41318f429fe32b1c5498acf0e423fb66ef8c8c9e8b161428c4ed38f6626344c28b45178621dc3fd8c7f0e4228c44ef8a8f14a6411c1ff8ed319cd3bbe93387b3130e26145e78bff178621dc77787fb0ffe39fc5648a8d153a299c122872709b6285c7a2857d1e863ef61a9905c9e8b353c3ee80a306a63d0a777cbc310ee1fec3908e7e9da71e3c8944dcf82f23a52580d0eb25dd052e0a584e709e61a2c34680070a7216145f28e230aca1484224900f1d4e373c5208acb15a6296c54b85f507fe0bcc01a87b9131a32645a28421083e19349dc849d08ea2c042624ea7a5da19040bc81710ce2116c4bc4dcf8d161a3430a809b2bc61ecc4c78c3b1b9e2944546838b85e600d4061803505e62b0c51687b3130a) (ReplayFast.packedGroup 6 0xc941c58af10f6544ee89d86d4a5f70a0432087970c0e3a3a578d42f15ae26145e1898717fe4bb497d94111dba1c7c2d38af0a8231b744f84af18c062bc432086d50da605e40b890b508be425c00c9469282150be4c28bc31caa0dd40d5898d168a28d44f18a55158a2b3482b95c8a83f0c941c58a7ea823390403053058c6a1bf490d4fbf9f7e4c140ce94b697e31ecc1c58bf115ad500613c8a6a97e34bb4192838b17e229fc4c3860314d60bac5a0cc4317fe37045be86dd16812fc6192838b14fe2f1e3d981ab25f527de58d92ef20a10e2e19292ed0716180c37989f7178e19040bc8171258e117c233806126b6507c4bb4bc795be2a1434686f30c064bb453882790686190456e8a5b14e20ba40a88bf093ef0e2c3798603064a4bb44fb864102f205c4963845f08ce01845e3897909de0a1ca084bc7a5da27dc1c586f30c0619040bc832502e24b1c22f806108ce1a34140942f178e507c49d4bc785e6180c14081790de605c4963845f00c2119c3da8371178e1c7c36a90b5280251a4a528070a85f24c4a0fc4ef28230354a52540b89ce02b4a054e4181aa159a4fbc32507161bcc34692ed13ee390456d539b97f2243423a4e4194da2a0413c834314ae180c1b8830905ce230c5a08b7c8613233c4d5830d0ffa076c18449f7864a0e2c379868b0d1a4bb472087b30c0627dc97d5305828a3efa7f5c34304f20c32720c603138e28645398a7b148e297472089f78e3e27da720c2e90f6a26145e190ab131a2d141ff8e41182d3dce0c48fea88eb107c210847509890e2e192868b0d1a0e2c52089ef15962b745428adf15a6296c54b959903121ecc4c3898d131e2ffc4668b45187632343918f73067a1f743ed847f0dce1abc18880f116313dce5ff8189030a2a144f78a4106de0cf43ee87db08fe1b9c1698aed05be2164769c0f901ea2c82753c12516310e2e345838b1592577c56d4b05960a32321c5c38b064a1a2c9768ed313ce28e45638acf15262a0439085f5294232344a88b4517fe25744d687fb2156169c7b98a811472279c3ee87db0ade1b7423f86e71e1615f455184e717ca14842b280ab1d4d3dce1a2834706063dcc7854ed38f661a2c346898d168a3b4c528912994a650445244ed38d1656944c288771786263464c8987119a2ffc34686151da62a3456188670e4e1ca419e87dd0fb611fc37386af22520c440788f42a2531c9c4ed8a2d0ff2400c785915d208e23bc2be890907aa434c7b44ed3ab4a26145e1898d168a32644c388cd17fe185429c93051462277c54783ff21563b4c19e87dd0fb611fc97d872d0ff22fe4486893712d2434c376841b008e40142bf8791077e44a2982c721184a213c3fd84a5191a100c4e58a1d1dfd4bb6319843687170c94346868b0a720e2c52089ef15962b745428adf15a6296c538827906860ba45c387b5130e2ffc621907d109237047a884f7068211fc7f2438b87162b2456d8a8315a22964537872105d23bbe97d87b48717566c1c58a5d253e564c522438b994a14e44c38985186a2ffc62188cd17865694424838b1dde54645294eef86860dc41748f990ffa30bc1a08a311eb50e2e1c58ac290232544646438b86e252aa192c14b0dba18d4408838b0dfa426c37f80d7260a0a249cd8693064a4bb419a8ad520d63bbc4c343258ade0c94a79539b8512425c9cd8ad4a8130d344cc539b906a2b5c06b86dd2736169c90c833527cb33643ed521986621b2c90c539b81ae15a465c84650212135c2f2530581ae0a0c90f94f725db0cc465c86cb0b4e486691b856b0f4213b4198832d03ee4f9265cd3510ad21e843658330864b0c944c3438b9022052c31a86290716486402e84870926123456a8ad9273632e290cc2830e32487c74a922100b60884364832b01620b2c2738d649ddf2ffc3ed8ad69cab06ac3fe4d4b92ba1ae21c5c81102961b741c5869315b2395438c805d090e124c246836d1a963bbc2d394e3232b26a45ff8ad71f972bcc5354eefa46e0a242b4856501ba1e642768327272e511a72ac221045a352e144832b15b20dbc0d5940887172b640d5838b0e3201742438493091a2b547708de30b4e32e6aac856887172b641c58221045a2c2a408c14b0c6a18cc31486f30d1a1a2c38487070e2a035c4088cb90506487c13f8e792a5e0cc265cc5a701ae0a246a5832d1cf2468c1b795d519724bbc88b4d4b8dba0cd4027810d22f23bbc56e8adf1d162662408c7730ee220441418e9529ee041c2f24b1ba5de331a408c0d7212e159c663879916351efea608e22862f352ca3742758b7a4a3a0ffc3ff1529052e003814b04ea180c32087bf062e204457881ff12b639a41af806108be48dcae741ff8c0608a4a6481ff1cd12046301868d0ece262c36a431790221faa13ac2751f962b6213ac14b04ea1e5c3cf83171caa4bb27dcc4490d8139565678ac70b12388c2d385b30b6e4cdc006818513eb0de416e4317862e1a4c13a86050f3a052c00385890fd61fcc1af835d00c255ec18d94492536159c22b85a7271e0de4ad1431784ea3f2c0a580070d4a181c3cf87970356162460187f306be0d748358061130a133c5e18495062e169c2b0880306de3ee218bc79d1c46159c18d930484eb3f2c0d5814b000e190418b8ac7159e17d413a869302d605d4549895b0fd61fcc1af80612432))))) (q (q (q (ReplayFast.packedGroup 6 0x36961e786e90c3d364654f89df14621fe432690c9079e15eca1243018f02052c1808a51156e3694a328d911592511c7a45465930e20ea6c8c9db145a30fc5ff8d051a8e3394693815b08f603ec6c886c29b4b2adc29c883b130e369456494618b1220c4999544786de55e4140835b244e307406f80d7187a300c4ad858f043a1fa26d2c9db145a30fc5ff895d1a0a351c6728d27042611ec07d804d19ee2414687915d16c9343e250917086031e040a593ef0d461c846878301288e3692797c7fb135225745ff89ab1be249b46828d471a4e2d9423d821301f6127c7979170a88f2844178927b8e421ed45de8987131a26145a28bc3184a3e64252837300ce224c0c68525026e23b291ecdff0f424f528eac987131a261461f8bff168a2f0c6828d4719ca349c6128a1f042611ec07d90c886034fbc20c82f3060137fe61f8bff00d50c0639082930f6a2ef46f18987131a26144c78c0b168a2f0c61d8c2506024754040807f1f3a219c0a88a191bfe470a8eac18703121c8486188670a4a511a180c7b5130a2f0c7cc898d168a30944c3899110a21c845de81870312378c149923d23aa139c2d3830127aa28f2180cbff21861494180523d9f32129461f8c6d030e0624390836f12ba0a4c91e8aed0102020c51e83990502219c36f833524f6286291ecbff1f560c06476886b05fe0c04693951aa3ab1ed44c38bff187e1c845528a211a8e339423d940e9a1f052c6878a4e9c23384428c4d0f85e628a44eb872127de1ed44c68b4523a91e060a593ef0f021f546878a3113be2ae45618a6914a6488c0ae82e90dba1ed40038987188648f454f945782ba0ba43da8987187e188c1e3922308fa26345a28c0b13fa513c3958bd385d220e44b186ef008e2f4aa27c15d05d21ed44c38c3f0c460f1c17487b5131a2d14326864f1bc6129477f4d0f82961e046878a6714a20ba43da8987188656e49048a7aa47b163c8bc87f3013648f2a24c8310fe1475661293b920ae4412687c7210f02052ca9b85a71a1e139c2c782db0ace1dc400386bc9a1f41ac4c68b45109e26145e18f9904821c84a9b8c251816261c4ae8c43187e3b849f7853923aa31b46878a15148a2984861905706e23eaca23c86b11d9343e12084a50eae343c5088a4b1072019c6928cf71126028c4e2818c9a1f1d5c12084a521120dc4911815d1a1d51162c291eca81f1ed44c68b451bc61934861839d11de0f428eac9d71452293c54d87b309b626344c28c21168a213c8ea8c24964f0574682478182964fbc29c878120d6261c4c68c3f12ba2d145938a3d15922afc568951b14b2550ca398a6f109e3094a4782ff06e61d5c91184a51a1f430c31186e11146240c1ce823b08a22d62593c14b20d626145e1898d168a261c6218bff187e3b845938a3113be2ae45618a6914a639f450f90d1230a0d340ae82ab01f221648558aec964f2c9c0a5906b130e2ffc3518d0f0e4254dc2d38eb4a7ab25745ff8ce527aa2d9275acbe50a5e161480a8ca7822a518a593c14b20d626145e1898718862ffc61f8ee1281e343c3908867029641ac4c38bff1dc230fc621940f1a1e1e045938bff187e09dc144907d29723ad427a8a74964f052c835898717fe3b8461f8c43281e343c4c68b450f020dbc9f78ca7164e213a653c799194d503e9f78ab914d2294c54f8e7d281e0d340ae943b89f60aaa653d06b130e2ffc6538d0f94ce343c55b4ca7a0d626345a2898712ba2ffc7708721109e3094a9b82410b4e329c29288ed026e50ec2b7856508922d945149104a8771f746729458a8232b144278acca6bf05c4747534580be4d7a8c0d345288237627d9ca7b0e4229f2192c0ab22f1052e0a58fb315b1052e7d9814b15a9082e48f8ee882974bb4192820b0df6180c32081511f66052c8c0817714d60b943da89871886340453f5181a5da0c9410586fb0c0619047d9814b0df64604a089428a86f4414326541184521bec301817121ae117c963420b84163ecc56a420b82960c9497694110502082c17a8177057e37641b190d7180e164c32087970f3a54fc22b81c117ba4a6c627420b993a50441408fb30356052c1928e731caa169cabc95170bea082c36e8c070e1e18d42ca836324360b0416f81010ad21ef42248d4b130d082e0a58fb31caa545c73986a5282206ac19292ed2302435c2c984cf092a1124105526790ce29d2105d5790f6617d44c3898d12ba2d1435c86c1184a213c105823d026a149447683071432499c0f154119f66507c4d59410a83f30d46528a6aa82350440a58fb31caa545cabc85f50d2656ac0d58864a8233ecc0a594288d7b139c828414b9f660c940a586dd0df618a4603870f0c6a06ac06b859506be507c1418c1d21ce0cc41b7944f03b650d400785b30ad21124a088ac7159e3e64a1786bca86b01dc2db8e0ea83f0c940a58c0706be165406b8fb30df6507c3498289065a0dbca509411993a3954a0894e2a83f0c940a58c0706be035c7d986fb03561b74a0f8ac7159e17d41448331065a076c1b786bb1f3250be4b089aca83f06ac144832d1dc22f261b78bc8a823169c1b78e630acd3ece192838b8e0a16246964325864a0e2c56c4bf1906e23b25e3c36f05a52bc62b6810521350c96192838b15a90c96a0f8bf105020e2c976832505ea2f1c0bb86031f661902192d41f17e2) (ReplayFast.packedGroup 6 0x15ec6d28ae926a9522ea2e815d281e230c4a991ef055652a41e380a32ae9503e4ce900b1fbf0dcca3b48b59186402a24fc14b000e1a8c7a2849e89a31cac202864c893f041c0a58abd158e1a8c55186a915b617b452b8a3913ce14e4a2e84d11fbe2a049318edd24c21ba44d589a90afa254c026885b120a22d422a849f0e56193245ac5ed09b623b413e883f078e100c45a540d86f60de489e4fdf89aa503c90f943b1fbe16dc2d9913d281a07d4308860f0d9225e2268c4d115b62a8c2d3945d1472279c7ef8a81286215f42bd885917c626ac4d48953295216bca284be386e228e46178be2a8bb3ffc57489e8a8a330fc7ff8b18a8632a0419e86a90bda28e44f385390fba56cc4ce899709521cb46f88da509b62bb445d890304fa11545979105078e22d27efd21f28760a0ca188e23055a52cc4bc84650c2207dc876833101ba3f7aa18d09703de2c54364833112f2156c905535385d250223c0d2ef26a50c060f69450820f052c35183010f0250c437c87710ee6389c9778106a85b4bbc273940b015a50b2083c52f0bd2041c8465431a8621e02a2bd40b00c150ee141921f28c950c6003814b1e8a1a8a817c08101060e5a795ccc7055a0c948bc953528611e06180814b0d461e048178a51156e144c79584d189a2503a795cac9153a0bbc41d8f2b130e261453d8c3f17fe310c5e187ff06de0a24a328335243e1f6c3ee8a6723520574a1d8622a05f0c04289902ea79f1bd43f94fe1801a3f828dfd24d164a2dd28d9d4651cea4f3a8a0d0d70fe540be3c0814b06021a8c8178a9b157e293c26a940f14521aa41778f2b0f6a378c53c8987130a1cac3968bff18862f0c3ff836f05122bb44919465066a487c3ed87dd14ca15ec376815919f540be3c0902f14b2292c50889bf05e21ed46f189870e561cb45ff89e917a540be179830102961a8c26a940f0f02450481787b5130a21dc4c68c0b00fe020c51081b909b646cc6f1502f8f6a26145e18edd131a2d14a548987187e31b48178aa514ea36447ff90ab1bc61ffc38f836f15da0a2442c80e91c4e01840f791bf21d540be3da85ed130e30fc636898517861aa43ff94571ffe40ba8a0c14b0f6a2644428898d18160c04351878122825172a32c32d0656035ca505141a9164502a2ec7b5130a2f0c76e898d168a52a44c38c3f18da1354a07945d154a29d46c88fff1bc631fc3ff871f06de2bb4144885901d2389c0308f8321d607bc06f8b1512f951762f687b5130e30fc63684d5281e1aa4a2e8fff205e5192a2ec7b509aa503ca2bc98d168a52a42f68987187e31b44c28bc30d5231fc3ff8bd3205f5294a2b8a6e97a72ffc6c894768f030c04289878117a62944564902f107506d67cb87fd046e09040da502f85de40baa07c6f7000e52628c1cda510b140be4c38bff13d22a744c88851130a2f0c4c68c0b179e276c51685af205e509482dc26106e60e5c3fe824320b540be54e83cf0af651725e9c78117a6296452587b3130a2f0c4c68b45143e261c6c88bff179e28444df89e9288d3f563da8985178626345a28a1f130e36445ff8b3f13d23f524d3c60f134d3f5642c940f1fa92f4e41d814b0d4613543c085ed0b4e0c044c3898d132230fc5a288511b3a2f4ca4c94a3230652a4a5282ef205d52a60c4872d011952961b7951b0506487c1958e49065a07bc0be8671058140be2f68987187e31b44c88851179e51942d78aa5205e456c58c5465932221444c38c3f28c940be55283cf205e522623f861ea30752248c154a385e6522e14080830102522c1cb5447a81e511aa50c1ef00c1526637b845f0b0e1252a45c08301020dbc1b8839914320cd41958e49065a07bc06f9097055a24928c1c9871b2226145e1898d168a287c61f8fff18da460c1798985178630bc5108aed10b2513e4c88851130e2ffc1a8807d0fb9460e51085ed131a2d144c38c3f18da1fe482b94369b232ffc61f86e9230649325e9c5ed131a2d144c38c3f18da302c35491411b2229bc552948f05d2513c91189fd0c461cac23e83c717a536466c89489930a2f0c4c38c3f1ffe503c61785ed1b4a26345a28a1f18da2ffc5e79424a81f17b44c38c3f1b4a26145e1898d168a287c6368bff179e1fe432684a52849450650a82e9211136464c28bc3131a2d1450f8987187e31b45ff8c350bda1064530907914420ba48c28623281e1fe4805478182960c0455b8a4f0f02144e2c485128f031ecc4c28bc3157e1e046ba85f90bee42ac51489d715dd1e0617989d714521e043fe872d185e2644428898709e23642829c45f092913c613184f09b232ffc5e78a9b1452275ca12857b20a62bf623e87d88f0326345a287f9228119461aa8afc8603052c35193ef0f020c0455c8d910ca2576ca43c987187e36747a2c4e70a5e3d126cec3bd1b3a10da328ca5315862ae49f787b3130a2f0ca438edd14fa4454141835b06de489c60e80d701be19446b9c21d1ae5521e3d9898517862a7c56889871462277c63f87fb0e5a2ffc61f8fff1b4a51de59f8b189b230c04561814b15721e049f786a328c23642a32cdf513053646aed8987130a2f0c56885a714a63644708c4e70a5e16147084d91987e2a7c6d2898d168a287c7ff8bff179e277c5188d91288f30bca12caed1e9221626c8ca9f187e3ffc5ff8bcf1b223d262be91590fb9)) (q (ReplayFast.packedGroup 6 0x26e40df91550b4e041c0a58fc49fab159422f806101a203546b6893e9f8b001c5f1909700c239dc720893e9cef1a647ea4b89837e001c2d381070d324ddc73b87b3130e30fc5c4948a81df1e4c89c812d025e02343fc872d062a0c3442e80ef1f892e265528a95159217b46418215147a27ac3548be31712018423f80e91e8d4dde2738ff1a5de2c6c2b2845f0ce245e273bce770f653f567ea8d6c9cef06fc73b81069adb18447f88d6d001d4be6766885e948705445215155802e183c9bb4e77800e169c5f1909700c239dc720c4ef1c8139de2d39097055a001c5f180610d3239dc8aa87670ed23a4a8aac6111fe21a64aa08fd5824e14dc80a4e77930a2f0c4c68b45130e2ffc5e78c3f12fa25044b7892511ae0f342f68d91143e16bc691924d042a50926b6c73b2a8133b610a9446837f26e42d3814b020e06fc55f8a791452275c10186a903922a6c3d98987130a2ffc5e18ced14ca21246e086510af646ea676ca7919da0ab48b3886722aa24fa676c56f29c906fe4dc85a7029607240df41e98c1e119c1dd8d6d1ced0726273805f0b0a2f94156958d28da4b420dfc9b90b4e041ca5181bf04061aa434c89eb15922a545528a830bda320c3d98987130a30fc5e1948b03921414537847f04f2055c37788bb1e9a258a0e4ca83055a459c433915512f506fea5189b9020e3f54136805b0b4e33b427785672642036c04a950b25f207a436a879706ce08bc0df81c905b133b62d382ad04da0d9c0f68ced128107b60b381ed045d3f563d98985178626345a281730b4e0ab413691671faa18440f682851f06559438f81850ffa0234abc516782e613bc2b3808f284d3f56016894112fa249446b802f22ce3f52a51c56f2945141654a8aa514de0f343d98987179e1412a51ccd9294552ce30784671325528e08386991372528c5c4ca95154a0f345c454a3840652c4a5187b2a963303c53d54a3a94652966078a74a947528c4c68b45130a2f0c50f8987187e31b464c8bcf0fb21ba41e68fcf288d528e6078a72a933303c49849b98b4e052c083869913721b7437c8e270f02035c3d98987187e2ffca4c948b157d526636e87d90fb615bc19a8cb8a9172b2454a8aa5079a4932a16c0d7212e32e4788c1090bc926e60a589b9020e169c00387b3038a3c4453251e988be482a788c9851786261c5ff8abf25462f8c788909700c2388c9a880d723d224fa788d2a303de50b466e856f1c46159c990893f01ba3c420e2c5a7038926e60a581071372139c2d392a30b0a2f94711935101ae16142738ae9000e2f8c05792d0a86317b457982e519ba1ba43da8fe5131a513c5a287f9182d50b63d0879d0daa1b6438f85630ffa0dbc19953e785220262951c60f08ce3fc487686d09d6b0a0c95180609373001c2d381070d322f8c75a87b31372425c03082ad1c464d4406b894123d31e748f449b9953a2a3456483cd03de09b458a89b91c464f9c4a049b983de2c543d98987179e15bc27e878f13713ad60038be30b4e041c34c81c51d6a425c03082ad1c464d4406b879d09b21ecc4c3898d130a30fc5e78bff168a2f0c63691e912ca24944bd897d21a2364450f8c21284947a60fb91e916a93ad62f685a703de09b458a8eb51c4633b49f3c61102ce4d5614793e69e231844876800e9d6b07bc58a856f1e223ad28b1c79d0aae50e275aca95154a29bc1e68eb517a20cd43c991629e2326e45308ec99e2233724dcc9b91d6b08bc364815102ce320c4b741c5800e07145f1c4d3293107165f181c5039a4882574c35704da2ba2676c96511ae24944bd897d05ca3f525f1c283243e2ba4030909701ae0ab4711935106621e640fb802f17b92ba60f78173045d127e86b87ee820f2ba424f870d12b61bd43b88107029647fca454ae9893e1dc4083814b157a1a8c29c8adb15d2460c2d3944519d92ba60838ae915022b6c0a5849f0dba2af456386a31c4e498c0748a570b4e3ad456d8aa3150228e44f3945d13e250c44cb857b178621645f14ae9820e2b6c0a58abd0d4614e49aa810715b6127c3b886dd14ae052c55e8ac70d461be471386f715d250b47648a6c95d3052c3518ac7157a295ca5180d7212e4864536815d15d22b6a90cc283243e4862a51c5a701ae425c91d81091971127e083814b093e528ca52948b9502295c55e8ac7159e1c8443389ab118626cca4554a5a412127aa51c513093d522ea308a6c893f041c0a58abd0d4614e456d849f26ab460c67685a71c21460e5638acf0e4228e44f38f2f0ff636640044ced9546295c0a58abd15b62b3c36f8ac70e4249dc5408ced1d9336cc6d34ced82960bfc5638abd159e1c8456d945d0bda28e44f385af09b633b41b98aed11463b240f19057027241f44a84ec98dbe1aec429895f06a237c48c14ced958e2b3c3908abd0bda28e47cc89ab12a622f49dc905719d9127e0a586a31d92127a409c28909ce204c9ab93550e721cec89e938981ba43ac58d5355962225e4307938890270dec1bc913d08ca1ce440986d69d93001c7a24b118c220a3c764449f893e052c0838ac726aa052c0838a57157a29b40ae8adb158e2ba640482e128ba2a8c56d85ed1472279c26d8ae9162226ac63f940e9623230c8f790d505560f1c588535785224d5a9aaca57157a2a8c5368adb0bda28e44f3880905c216bca458ae9879e) (q (ReplayFast.packedGroup 6 0x644282d2ef28763ad403083272816486421b41ed81de052c08381ed158e2af42828aa29cef082c76e450595b61a645498505123a3ba2282c699152617b46e483cd187e2ffc5bb8da50c3e0854282820b841626aa282ca3913ce1fec396947683db1aa4077814b020e1a640f68505145a276c5468ab7153a2b2453387b3130e26344c28c3f179e2ffc64c8bc321a219443fd87ff048a2f4c67b896b0e5e33b6253849d25512f4e69a878f142d141634c850515162a6c3d98ae9930a21dc77445058d521a642f68ae913d628f454a8aa519da29bc1e68c8302be055c282847f0dde258c4b38f4d25f12ba634c81a70a721ecc4c3898d130a264461f8bff1b2232645a28bc310a2287c63f8ae918da2f4c5108a611c8343441a682e51b6b33747f28c7580ce03d49cc4bd3987e31b42f683cd190633c47e7821517a52f8e328815719ee3d3445d8aeb853e1402574ca8714be28744e58bff1b2243443288b1883db03bc0f68ae90f6626145e1951b0ffd2ba60f680ef02962bac57487b3130a2f0cabc87fe95d7137c53c4ae995d207b407781070d3206445f1806101d232742f68dc90ff61ffc3968aeb1dba29d2575c5ed079a320c3d98021130e263461f8d91193233c47e786eb1e162baa5f1cc9d040617b46e487fb0e5a3b745754b898afa418a575ca75138e28643d98bd3130d2ba60f680ef020e26e634c8a7309bf327476e41ed81de1ecc4c28bc30ffe0dbca1d81918dee001c5f140ef8296041c34c8191157a2a4c0778acf03da2a8c563872115b62a4c953881083db2b1c5678721157a2b6c0e2c6df24b503be0c88adb0b4e041c07784e7038a29b426f8a8104f207b49778b1b055a1594062845f08ca018406880d5227a25e439d826b03e63cec6b6836f0dba41ca0f6c14b0b4e07b226fc5a70f021be440941c581de139c2d381070d32052c0e292ef055a1594a8e845f28ad071608385a701de07140a581ed8df207220e2c8490f0103be0c88adb02962af456385ed020e1a645498aa3079a07140778a6d03da434437595b083db2a0413c85ed03da3df44ce41ed950209e41a183cd0bda1f742bd81ed0c46250c4a688bb119213dc15441ed947219444f38cf7114221ec13c83430d5217b429c81571e9a22f446781bf8196563a077c1070d32169c26f8191020e07142d380ef22aa001c84b81be81df06440e28adb04060a4c54081070d322a4c0a58abd15460f3456385ed1472279c2d381a70a7207b44ce89971be2244c4a988cb1a6a2ddc07784fd117a15f413e90e881df44e4096808d095203ba0f6c20305262a0434c8a9315460f3451c89e7034e2bac156916713e22cfc4bc86e910be04ac7c1888b0e3e05844338c750c4507160c88aa315b6041c34c85a7038a07b426fc7710ee61be44dc41ed83da4a8c0038be3212e01849a88e2301ae1e744bc8b5503ee35b408b95890da907b69518a6d020e1a64549814b157a0f3456385ed1472279c101826d03da2ba466e899d1be2244c69a84de95d34a8c2b78e23169e25e47c18d6d0ece1da406e85e5022e43aa0e2c1070b4e21240e287710ee62196a168e26838b071408348498df22ba20f6c1ef0d9207b44bc41bf97c6018473b8e4112f106460a581070d3206fc9f78191156e4f744328a8a832306fc0a593ef020e1a640d38539032228f45648ad1152a51cc3d98775930e26344c2895d168a2f0c4278c251f32090425290c307f236ec48188911a2604d40c64191971206fc0a5810703221eca38dc35702e60a0c15d419189ce4fbc2d38699130e2ffc0c886dd0eea1f642b788490e36121c2b24849930e3f149538fd48323261c61f8d9d17fe1a6429c8191256236d442486df2afe261c61f86df239e2ffc69389851786257439091d51f321aec1818a189093261c5ff8a7d143621226dad2ef130e1a64a058061254e26444288db504be545c1788e25072136d619284e70b4e1a646da816925aa25d2958c699130e30fc0c88985178625745ff8c350a72080c1368fc510921b7c6828d2702a20cd411781db0d764a7c3fc94aa90932b0c53e8a69130e2ffc4248d9113be28c462184f31fca0bac1a04fc5930e05cc9538db5951e2b0c4c68b4500760ffc62f81851b6906464c38bff09ce169c29c92a715862a3c7e292ef1636388c2b292b101ae03744ba806108ae003c1358191284a29a486889df1462261c5ff84f32861511e38f8c16a84b05a401d8db49f8b261c9538fc51fa94a9e5ff8c3f09ce169c36f93d5239e1c843938a2d254e2a327eac985178626345a2898718862b0c5478d91143e29a44ef8a310406069c17585af07fe36ec41c8c5f112233dc1aa91cd03193f161ab8e9382e637625c4c1bf0296041c34c8b89160b2adc9ee8a8b160a2ae2676cca329152e260df814b27de041c34c87b3130e26344c28ced187e2d145e189eb147a2b245688a95154a522c4278c251f32320c1e68d250dc62e22676ce93130e30fc67686df239e33c450e91d5151933b64c38c3f1b4a26145e1898d168a2ffc5e78a3113be2b0c5478a1f190633b46784e93953a2a7c51089cf23a92e26120812d2192430c7d58ecc837f06fc71386f90ee61dc42d3814b020e1a645c484e725de2c6c2b2810120aa45e25c4c5a71373425c74941bf9372169c0a581bf22aa2e247e284e725de3f5458d4fc59712) (ReplayFast.packedGroup 6 0x3af40b0800703924dda0b0c14b00122b0456f8c9b133a2a144f886eb0dd20cf469388cf159617b456e89ef148214e45538b3f19ee216c43d8889178e1a8c54b81a7079a320c3d98987130a2f3c6978be302c134be13e812f1edd2f1e6648aa70bda27bc29c869914b64fd41778987131a26145a2887728364bdc5c8827d08aa2c5c1e38403116d04b60a58009193626745e38d2f0296002466d8c9b133a2b7c75e87db01f60d3c4af8acb025a13cc0a5800915822b2c2f68add13de290429c8e111fca2a5c23d847705e2413c69a412d99b62b7c17f8ac10bda27bc5208539154e15ec67b88a1199204b45698ac10bda2b7452d93f51bbe26345a293b8825b2a9c56f8ebd15822b7434c812d152d377e56f857b15a63af456085ed15ba4fd4a018987078e13d483e8d3f0262078c35d86bf0e461142697ce23055a25dc0fb828f1c920cc408d80d71c4e35b25e3cadf0ade336c6078bc71509326e0048c9b15b9336e56f8add1d7a336a5e3c58b212e389c5e381ef25461ce439d86c926fe25dc06e8ca3851e0cc25e3c1ef25463e0c3648976960b16248ff4a378ee63c4461e49cb84a60cb24dcc279117525e62c78cc50eeb01443f58c3d1c0a040c9d891788d8749e41eb45058892076c36044f99c4e1cec76d4475987e310c27c88ec820f004c05840098296041c34c847527de1dd45638a93159e1c842828008817336349f64009817200242c784e708ea1dd408386990296159416d90550ee2566c2c78cc722f2300c807400988ea1dd45678ac70e42041c34c8a9302964fbc00485058b4e536472540098296041c34c80b908ea1dd42c48abd27de1b0c5408a9315460f345678ac71472279c418946114da09e4a8c89ab135237c44a988bd119a1414758800909b21b741fe90031f251dd623a80b90eea48242d391de8eeb11d4083869902961dd4582491b993a219a409cb4528251dd60a581070d3202e423a85890eea272c54693ef153a0f343d98987187e2f3c67886dd106251843f88a67066a246a3bac4750d86052c0838699017216249f781a70a7225e44dc87211026139c663951f05b645e43d9877128da26344c289910fe64a6c5a28bc310a20cd44278e4b030a1dd4169808101060b7c1cc48138a721ecc390898d130a32645e188131c9526e64bc8475029602e42c489b91397139c41882da93734fbc54f87b3130e30fc6978cf092f311d4361814b020e1a6405c858927de29cc418946114be09e43d9898711da136416d46c38172162436148138eea28841e68fce8d8720c48ff4513a46e25f2282cc3f11da455c31144758a2602e2077c33705ca0e4205cc14b0a7203bc05c8475157a460c56d4475817203bc0a581070d3214e4af1847527ba377ca094475a7de11d451689db151a2b0c3d98987130a30fc5ff8bc31a6a07a46728d2701f61b0a23ad3ef034e07b46e483ff0f66261c4c68985132230fc5ff8d9119322d145e1906710a231b40f49063143e309462f87ff030a0dbc169806715da0b7c17a88b310b24a7c73e834d086f03d451541ed9396287454787210ff63cbca4641e98dd634fc0e6c2130fb504b66518cf0817f0a2c51b40b9820e1a6405f8a9301de2b6c563814b157a17b451c89e703da13cc29c819107fe02e45408edd135626a46f888c3123e254c5ff88cd1b3a34d462f8c17030a1c7c50d907319ce29b4a7c87931fca0d0407882df178e2e0205cc1070d3202fc5498ac7029607b41ff858509ce4c840c880ef157a17b421b8505017226ac4a98c5f182e07a40c2871f051250345888fc503820b4c4bc8797039a4d5c91b8c790d9648fa05cca6d07fe161456d85ed1b9228e40d387fb0e3e1cb47e2880905c621745fc8067126a2434459812d11b623e448e847519ce02f405c879314561bac501412d95b613cc29c8c3f17fe34d466e8af30afe1b7407488131faa018205fc0ef0296041c34c89b915162adc51489d707fe1ecc4c3898d130a310c64c8b45178621dc83387ff18fe339c823872d06de4e6c3c787931b76194c41f8185025a02e405f82d3054e0bd453249b9993a3cec07787ff137207b408387b32af2546c4c68c99130e30fc0c887fb0e3e13cc0d385390bda31b48318d9d20e6261c6c88c7f132221445ff87fb0ffe091472090fb9dba2972839c58509ce14648bc80ad1c4e01847958fd584da48fa0f4c4e708ce07a406b85910ad53cee4dc81ed01de052c08381910a0a327479d8ac914de28f44f587fb18fe1cb43d98987131a26141ff82eb1886326443b939b1b76411c05c89c5107d3cee34c84e70b0a10dc27981a70a721fec3ff82450f66261c4c6898513222ffc6218c99168a214479d8a2d13b6299c86882eb19ba2bcc23f8fe51b6a39ac3c98c209e772ffc61f87fb0ffe091438f81910bda31fc6c88c6d20c63cec8688fd4a0c7021403f83ff08413f561b7858509ce4c840c884f30a720a24a3283350fb61f7436e8fe501d201840f481ef2b1a55a436a4f3b86de069c50a83ff00ce4e6c14488b3017e02f4a3289e9066a28aa21bc43720aa43ec7134505909214124dcc0ef020e26e408381ed01de3cec34c8a5f152a2a3483187b5130e26145ff8d91178643447ea506385ca297a7eaca5f152a28744e584f3034e14e463f87fb0e5a1ecc4c882eb10a236d61a68db49f8b139c28c4f3b9092)))) (q (q (ReplayFast.packedGroup 6 0x1b0e3ba8d6d0f5a09d218ec31d0b6a1dd218ec31d1faa1dd218ec7750b6a1dd4361831ca433045407f950a8d7b1af466351ab822a51b2361c7750d8635b48d551e982060daa8d5d2ed0d161ecc4c68b45235647563d68385070647528efc4850ad9475613a8817001a476400780110e3e25d4646896ea3673fe41a192c2a3571cdc3799166a3131e7431695250acd460e6639179023651b28b3c603287e455e36a90b50c811b0e36187750b6a20ac18e91398f5a0e141c18275227927ce17489f2a0e728b48318a1ca0a71eb4972504f801e004449f46c38eea16d43ba86c31fab0df418e4f9b86fa3e4e3d6828925c92c062aa8b00966b100c41f4b058f5a2cd2361c7751ada1b0c2da858916093e0e3d68b4a9edf2a1c52f84db13713cee53d8a73283a339a797ca9d199e2a1a47ec3852a16004447e4b05960a1e6416d4b05902e1d846a446c39ada2c143ba85b51e5e1b0c2b78f3b1e571eb413a8f2a9e773364a5c46c389aa16d41eb93d91e761e642b380ff0d853cee13a911300ba03fc7074f2f8eea35b42da87b3131a2d147978ac9157e2a54667871f177d3cbe3ba8b051ada3cbc3d9898717fe52e42b787ad0b6a205c3b4853727b13cbe3ba85b51ada139c2c28be5288a159482a852128da046c08a92c110393cae3d6881723b61d14788c38524613b6e4f88a78961b2c344764d31820a15b42329231001e34c275ac37f162201c273ec7ad2485393ea538e4589ce159ca3685209c831e6c04c43b5876a104a708c58900a1377e5648ee9154905363078467029936d636a879f066535b641587749a5f016ca054d0b86fa50ea636c79b0579269e27689a6968f0e0c0064b058eea20ac39b85b5177d1dd6004877493bb2a1419b8b468297163c27387ef0fd60d6c86b8491090e04b6a9f91788013052c0048abb001204b456a459595f2165458f87ee825b0024562800902961a7c09681a70bda2772574d00f276104b6004814b0d3a04b45828ae90dba2be40748a6b0bda28d417587b5130e30fc6ce8b75249a3d145928aa095d3052c004869f034e31b40a580090d3a04b458280071a161ecc4c38985186a23345e187f315d229aa685c58902591b260f786c899b7164c98787ec9973037c0394ca992a6213a64dc5930fd52ba619a8ae9261e29fc184837104f23b74187879d0b4e3e6a184c371066e09e41844b05960a002456a4b058296002434f81a7160a31b69f789dc969f34fc0a88dd8960b052c004869f0d3a04b43d989851786261c61f8589160a01748a086dd169e31b40a8816916ea55e49a687ff0b4e0ab42b380d5207931b61b18dd897c71b2c0a74b4f8b1201748a0836300b60a0c06b91b31d6a32e412981f70b6616dc9644b058b122be400387f30b1247dc86b87e515d3133c82949dd835628d45628acd05e249ec6f149d9a57a47da444c61103ee4d52096c12d0eeb002456c46cf853e188a2b0c04d126e16022a9c4ed09de4d0a27cc2eb14d507a60fb814e839318440a7412d801220d40a58ad50d3a1a7c09681c90b4e07a45628abb09e6069c29c85ed09f229bca438ca489f328d44f18a6b05ca1ed46f1898713221cac3968bff1b2221444f48db483d314bc2c284e7211a1464056843521b107262c295231e8904b60048ac50012052c55d800915aa2a842f687b3131a2d142688987130a2f0c56b85ed187e31b45ff8d91143e07a451a9476801313e4004858f039220c42c78774801300242a98699152e13e40968acb15ba2a9c2d394611d162ba43dc45538012052c56e84f914b62b04a308a7105d21ee44c3946114e220c462189b3160a2a1227cc4f9001204b42d985b726fe09ac34c8a9715960ffc56e8adf0b4e052c56085ed0aa61ecc4c38985187e21dc8338d9d19ce1c7c26c8793283615845388e8b069a4eba2b0c519007648fc36e82f5111113e600484f9150a2b7c0a586a315822b2c2f68add19364fd419e899d130e26344c2898f0fba1f6c61f8b4510ee1bac6ce8f45150a2b2c4f78a410a722a9ca0d86ce89f3052c3518009025a2b0456585ed15ba326c9fa899d130e30fc6ce8add27ea261443b898715be3d142d985b726fe296c2d38ac10bda2a9ca0d852d080615840c889d9243e13e24eccac1187e36946218bcf14b62b7417789ef148229c49f591ab09f627622b0cac10bda30fc6d289ef14823af459f89dc89f30a0c0c881f506623ad42b080d709f1154e2d985b726fe15bc2a9858b212e13e466d4889959617b44c3898d187e2d143108e451a151b3e2f688ed04fa30fc6d2857d19ee33245f18b171a8e32a2366c6f723d104b6004814b15822b2c2f6812d0d9e22245a78a85066a2b746978a711d1609e43da8b87130e026c61f8d9d22f21b32697d46102592f8e1e384f511da2f1e13e8b16969f2b742c7859321ae1b32444d20902591b3e0b0812c839307243f746cd954e2a14a498a7083931dc43f941619062354a096c00902962b0456e8acb15be326c4ce812d066a349c56981c9288205841b387dd0fb6139c2b786dd055a1594003935b1e5645e4192871f0d9e1b3415b8977029e0bc40c28bbc90cb0a3c72741c995be0cd46938ad3039222243b88773045a2192444cadf066a349c56982ad1c4625dc0fb8b4f1ada03741bd83328393462456f412d993626740048adf029604b454289f10dba) (ReplayFast.packedGroup 6 0x8a458ac10300c11a767fc8d0125850f5e10483d725da1bec30192e50c82256c8aa815102ee05ac73487b306ca261c0818c430ace13bc4988d0112c90f5e104831d0eea1a74412858907ae22943a6874f243215a43628dec914b1624412916f05b508ce1c8823311491f9e23d9488886b29942f68a6686170cdc5354209863a2b5c3ba831d162a10d418582090fce13b46b387b3130e2ffc5fe856f170248e4a654b8189de1e8425c946b0ad205c498c47e79ace0a0421487b30c0a261c5ff8bfd25aa15bc25c9189288211aa104cb15086a0c74104830b25da1dd453f8ee120d61f9c4c3879d17011f9e6b3906b130e2ffca7489f10ade1b742b28567097248e491587ad1d8e1e8c320828b0fce016c0bd4b15886a0c74104877517361e7427684ef162a29fc97687b3130e2ffc00c89f102e239825cdc7750f5a1dd421a830b063a082458a881f06de29fc9d1828108521ecc2f58987131a2ffc4668b4517fa15bc00085672312031419a830f06221f6c13e8acd0d5e077c51a943715892c569768a7f162a1e74770906b130e2e065a08a6a962b29fc3d6881f06de41ac4c38a6b04a709e45ff88cd29d247245c042098eea1eb418e8ad7063a0c2c21a92ed0eea082453f879d04a605dc8c0864084a713b43ce8bfb173605ac7304209863a0c2c1298d67177e0c7421a86930eea4bb453f8429162a2e6c1b786dd0c8208248044d6780ee01d43ac4bbf886a0c74185862d0f3e094c5df942705ea51b416b856d097248e25dfc31d14fe1e7c6c48b1484a70c7456b87750f5a1dd440f93a304a52e6ea0f8b47933a27c2129c4350eea2e6c5a3830b189e2efc3d08d6704a651a40b5814e9acf13b4627800f17ba2fea5dfc77517360c741c18c4f06de4b0c5ee8b14968f10d4185831d0f3a18143038d67168e046c9ed856d0b0e11aa5a3cb470ee92e6e3ba843525da0dbc185831d00f22e6c5df87a128d605ac0c98641029e08840fe4bbf86de10a458a8a7e973701e403b843506164bb418e879d0c0e18b41008a7f162a3764a13944122e651b4086856700c215bc5cd4b15a83e29ac19e88cf133a1f748e4942a885f16148c1430b8eea1eb43ba8bbf0e9e10d4301831d06161a9421792ed254e2c547488ff1a1361b142c592969d2313b4277806f0e9e180c32090b502de1b6422f856300c2049c91d880d02412c5630187a31d2e1bfc7b5821d162a4e725dfc775086a180c18e830b0d4a10bc7488bbf0f5a4a8a748d2ed00ea455c37f8e970f324e8a5dfc7750f5a1dd421a8603063a0c2c352842f25da207c8b38bbf189e1b7431a858b055a3a446b287a109de4c1498c82df0ad21ed43658987029e2ffc4f889309d2349e4835442f8e9a119477e9097085d34c63a68e90861710d4349831d0c064bb43ba92e5212e0ab41858d3115922a543d983ff131a2d143d692a30e3e1d3c32a9231030a3a5c3d084ef12f605ac0a786c70c813a5e84b92b70ac934c63ba84350c064bb49729097055a0c741858e970f321e842778d310e9e3fc4037816b0c82426c362929781a215a27f8c60324564b0c3d989871fe22f747fc4ff1a52e2d02698ce970f321dd421a92ed063a34c440f4e978eea10d497692e50d26425c18e8ff1061615942b3845f09ae018407f95909a631ecc4c38bff22ce1b74744430b8c064bb403b80790e9a4c842328d3122ae3a5c3d086db0ad2207c36e863503b603141b7931925362a0c3d98a6f04f2261c19b830a9fe34bb48368ff10d494d0e2fa89b8a5ab1e743cf862d0ada1594a36856f0fba0cd416094e8973705d43d9898717fe4b543ee862917352bc62738af10dfe3dac97cc21d16292bc623382ad15e245527f8c4e71fe24b960ba8f6a9a631e6403b807915ee455c698909aa5ab1f6436e864102ee53a28abc60322ad4b06aa0958b00e13c460b8806e9dfb11944c94bbfa136459a21ac31d15ae1dd418e869d086a2efc77e87ad1036096c3614efd80ee1d3425c94530f66261c5ff87d90ade0f5c9e98d9d81fe55325dfc775086a2efa403c7ad1036096c78846c3870a4a9a21ac7b3100e2b2455f85ed0eea10d4552831d0d861a7c4c3898d187e2d146ce87ad09b62b242f68a8325461c7c406864d0c9e0fd40c292c10eb23bf49258a6ea5831d3c4d39231273a0b5417a9494a547207c9d183832461201e18e8ac5100e4a8a958c33d14f1201e3ba86c3063a1a7c958880d100e1ecc3a78987131a30fc5ff8b4525aa53942b782ad25814b563a7871f0bda367432683f5134e4b06ab7939d03814ac63ba87ad25614af658e821f06d54ac63ba86c3063a1ecc40f898717fe2ff42b782ad070a0e0cab752a989da532a21ac31d0d3a14bc5f28585255204542f084351e894aa62c28e4ea54f0044ab746c3863a1b0ca29929b15ad10be264807709824f4caa6842f01fe1782951d45325371ecc93cc98724872ffc744c9f114fd1b0e3ba84650e9a0c7403b927924f627e4361869d09923a242049242a4f70174249954ca48701dca6a84650f3a2bdc2b6856f212e51b4116822b248549e618e86c308ca1dd43a6807900ee1b4c36b879d0f3e184485a81f9043e2bdc2b6856f28da490e16087b3130e2f3c5ff94e91adb2a946798a6e8d871dd4273858515ed0c763ba85b5063a1dd436187ad1ada476c91fc385227935b63d6838323b5)) (q (ReplayFast.packedGroup 6 0x20b49d9895b2665094e99887ee838b07141298ac490231a4417b86291ac90c9604880b084a7071456b82091c9e4bb442381c528161a3c3d28691064a24ec53f820914d60d0c13c84e714aa2a4456682e104a61f0c28c851f0ade026c81c95a884a71e94779881706de1c7c12988109277139c3018af10f460a2c146939d127624c44b28e4505c215bc977801b02a23daa423c1c50412393c3478691064a3be45418aa5152a29645378279066e211aa05c1c5064a0824a058e4e9df33be4535540b8d22099a77cca7f1542295477c8a90a6bf3f0460b4e4f838a2b5c0e28abb04120714192935f1c9e14cc34d8a7f14aa29ac0ae84e705c245dc00d856f0dba001c28c4e4f84124d7c27385851a3e393c82a9016a6bf4d7c10487a5064a0714414881727d61a6ca01cabb27eb17b453f942314aa29ac9f6c2791ded4fae55d871f0bda29fca118a9114d6333c13c8fc0a6bf4d7c104869b064a071456b92fb94fe2b644f18a351542508c55d8a9114d617b41e682791dea422c97d93bd13521bac23c857d20f6434a9afc1c5064a099a9aacaa115764964548534580ee557a97dca7f2b5226745358279284622f2754cfa31541318e3038ea8864b318c10487a905ee0a0419292ed0d2234bc314934506d64d7c15d4d158f523a3a314c62d0c524bea192c28104121ea463184e7038a0c943d18d150e26001c6978e170c2605245c24e17977e4e546084d1585021ea42738eab20823a9434d951d1a2a1f0c28f80ab1c2d34563d493551de50c961928d1515ad347e27385850a62146268acd1515750c9614082f70f52139c75590411d4a1a6ca8e8019064a02ac97781731a3d23fe47f864c98c7082463190cf8d22433a9ecc4ad0902135a867c28105ee1ea48678e8ea7330a14867535b879a2a5a995c223044a0b02631c1c515ae0714631871328a6001c9958a7f26b62b0494b9276a6ef14d4625532b84121e941618829102e359c91c8b5d096612e499582fb0502154c3d194cf0ac94cae350853526554d6e6318209038a345668a8ad898c7082463187a5058620a49aac8170e9a44ce1c2922b1709318e0e2820922662a8460882810f520bec2a98eab0f46183c9aa8f6727b6026c2b78d4f18c62ff29aac387032e2e1296ac05d00be117c2c38e972a9944ce91d8208a09f3efc5c24d47801a413a68ec1511a39345617b8d471599196e09e919a838b082468a81c515924ddc53d8a67068609e41048689156e1a545468a9d079a1a5c7c68a50838b082468a82090d1207145e0865b158217b45428695152e1a5c52d8aa7283648ec9aa8a708cb7082468a865b154a08243448abf0bda1a5454a8a83038a1a5c26d923b14de523c13c92d48cb7082468a865aa0831ea4863465b84121a540e286890d2e196c5458a9b14f2293c9ad8a651df309e48204847a26640ea32dc2090d2a1a2434b85ed26ee196c4e38a19148e29d4a0e8a7314ba49441ff83cd28ba0b841a68df9177647bc2bd940e8cb717b434b86950cb629247b78ef914bd196e34b88b5079a0cf434b83ff09b62eec4238a4504f2196a45ac9cf1442292c53089b305c20dc445a5377838a08249adc69724771ea417b90c709de13b491d8dfc908f136c1e685ed240623e447b8c3f179e3bd45bd88471a6a35bc50a94a90afa51429aac27902ba4b5645d923d92862dda521c3cd18de09dc45d8943121e2ddc521850098df0f3415e82bb01360544637523ba336479609e802ea1970ffc5dd83710bda254461f8bff11da34d459f8e350e5a5142863c2f71d5642861408e8e838b082441981c49d7753644334d478f521c84140923d12a226a44278f99030a0dbc86541c58412071427385850a62177c28c8773000d071610486890d2a071453d8ab715862a745468ac910db0f34a3d41c584121a240e286970d2a14e49f7934d1a8e2b7c56889eb147a2a5455f84db07fe51cc1e6886d0c9a1b843718951179e48ea6a3cd47151e2a5c53993551515351e9a693ef1a8e2b0494b9413278e136c1ff89511c6a23b26a3d34d0f524fbc1e68d4715a6277c5188a531c4a545ca2e84db07fe4b545dd8ebb0dd2431c17b8dfd214205448f288f8a18f506495182e1281d3aee75d91229a8f0f346a3894316f60ffc61290c6a69b2a9453a8a9f15362a9c795934ca6ab4a6c9a6c6df24ed46ae1e694149a2b139c2c28be50a6234548d5851ca47713f491d8500a5cb48d460b52d5a7de305c4a88b45187e26b43fe94fb079a3ae2951d29f14e14a6e5478721152d4a5e9ee8ac09e572a7c3908aa6838b082441387a51de609d440b87450ec2001c0e284e7230616342c888fc838b082441387a5102e1d1438f82751de61a2434a8f2b070a49949ca91d9001a25bc49f8975038a25f264dc4e70b1e0b6a387c70f193510be217881ca47703e42b0521985020b725b0c27d22090826104831d15a90f5e1b78b6084130c743ba820907ae3a428e4c71102de19028c4c1790c8146065629423159a4d0c535516f897211aa804c7f3180e18d48045157980e1fcc320822906c9402608082c09d8f05dca134e91904a16244528d671d8e1e642778d531036449474892389d8f162441282da9d2312e42b44e6186c23a4a5fdc7ad0706207a5dfc077002a1184070856c87af082418e877507ae1a7c37d85891bd92e6e73485671703) (q (ReplayFast.packedGroup 6 0x4e028bdc3ab22f5013e116804e9f4f020404183989c231bec7d3480386e61cb44014209838a082470891b3105e16245788d530fd60b6c7158af90f32040c08487cb0ad2179429a846509ad47562438716a3670824417820912cb16245788d530fd608b4715896506c93846104882d1c220824423882d0b12354c3f58e2b187a042408185e5099a383a219c82d1eee1c1470487eb0c0a256c11482251c2a10cc3c650cf854a432e4dc88bea09f22fc5944e098e1e1c146474d5f890e18ea488c1771bb1154e3018d64861705c490e4209838a154c1858ad706162a0c537833704f22a9426d8ac90412071441987a924521f2c52c85352076409c45f8ad10bea22ea31bcd5f204d0c2e0e2830b0aa71ea417b8281145e164c3e889110baa159a185c637061629fa133c0a11226230c683826705550c2e19e830b038a082431b904f14d61ea4301902504f2325c7f482f90aa61f443e687a30baa0a2c1568e08992f09e464b8aa6a09f0cf45508a6b04f22b640d588671f5326ac4618b28861720a410481c50f4a1f3431b82f9058629fc1c28817038a0cf418586030e9a409494a939524ca09e4704cc9712f90c2e91c84b309720c2c3fac5e528c615a231bc209038a20cc70487f50f5248a43e682df204e18dc53d89db145a2a745338ba7159518de31b8a19283a2a145398a7d148e3ecc1ff80350bea2eec612935f12ae38d45cb8373273518de19e86371f51409e30186f30c7618f4a4b90268c6f136c19e863714be29c453492a307fe0dc42fa8e3526bd18de13c8b29117e230c45d85f515a6545c31b4fa9939e28845538a8714c2292c1b8900b07fe00d446188fb12a6309420f8dfb153e0ef40a886030c7d2e9e1b88ba69edf088c3c64e0990661e941618bc116b609d43a2838524ca4a549ca91b3258600344be89d112ea2ca426d88bf268647626afc6030de618ec31e949702ea05ac9634c9781420b8c87c8c971bb52e060b88b6e916b561485a86d88cb7180c214426782a23ea2104c267154a2a0c0e2865b04122b5a403c2f71b1d082655f8ac910661fd454a820904f228bc537420989b617b410447f5906614d43fa87d28cb7099c3d28829102e2b5c13a880684cf22d455d88b5158a2e0445a81c50f52357c414826725f61f442ea865a9abf22d40e28a2f25f6071451787a927d6205a517c7a9145d2e0645a8b8115892e9e19e82791abd2e0629a88b5038a1ea45c0882904ce1f425c0c8b5038a1f4c62582f927e927868278a66916b2e9c45a8833038a1ea417b82f9170229e4a0e8a5d148e00ac4f08a7297032e9c9a482f905ee22d419e8b81156e299c52884db04f200ac7c68a8d077a14d48f34b81974e0bdc19e82f9116a2e044eb8a2914ca293c26d8279207622fc45d93ef17822b049e38d5e97031ea441981c50f962e9c17c853505ee22d416f8833038a136c7048f6f1386285452f8a71148a0ffc5dd920321962e0447c94a90afa15eca284e098f5220cc1618bc104ea0e0c1c2926523aa01549ca9295001a25444e8907c8feb20cc26a85e70bbe042c84b812900ee01d43fa878d0f161be43af48b594ea0cf454d8a9d05be0bdc17c8a61116a292c13c8e09154e1b7c5e08a9ea09f2a34528904389b600ae173802aa08318741544fc185c63e8a5d3c1c510662e9a104cfc104113dbe19e85ed04f2028415288c5117e2d141048f6ea07b1e943e64f4ba00a3d2c187426785ee0be41334d5f85c60284663d04320152e0626d85ed181e56cc4ce872b0e5a244c45e8dbb09fa09f48cb4a3789b6276676e8ef51351244605882bd057e51045c048d58452018232dc5930502159c3d180b111aa0af4a7a817323d1164e14084ef09da466c8f28d5e8413136c2f688b916760f3466793bd0c3e1c7c94240b1811e040405841c5841207140b084e71c16163c3e1851d198e1464080800715f2570a0b0c1c5041205842c986890cb620843878f771de6244416d87eb09da1bec603916f2472040c9e9465b8412164c3448161038a208432d8691061715bc1854593841207140b088210b2616246a98ded045a28dc1b28e9102062762754ca6714c2299492c8a5e9c1b4d5456249d9904224443f586c50ad10c2e52a8a7f14d60c2c17082791d5124ee00a84ef22de15b22c9c161038a08244108ef31222211c4ec9239097224ec2c98e0d21ae37640e2820902c2208442389d912223bcc91c84b9127638343d295069277208477987eb1c7224ea706c59312b6435c11587ec92cb040c0848e0f0ad212b42f24161841205843448691219e099a32dcf770e1e435a0b0c209038a058417c896482c3196c10481c502c229ec5628a9d15962adc5288a6704f21a5454695b9066e0b844618d970bd6383437a8308a073427427e41618cb608240b0869528053be62f693ec82c3071410486a1105a05842c48a370fd5393e5388a9714b6506c898465b84120714423865b15892bc641785891aa61fac86b8487091a4f8c93d4965905e16242a982da8cb7196c10482fb0d3607144238abb0bda08240e2884715422a44140942318de304486b83630b2624ec4178b50927750ccaa6432584564b6419282ba8e0320bc9bb465b8412071432d884714fe2b640d588671356254c62394108cb708240e289d90f8a211c14090410f3a13bc276904f207a1c0432d921a908f) (ReplayFast.packedGroup 6 0x36be76b8e1c9b5343ac0fd4d7785f23a7a6aec7a905120b5266dc689061132ae2df8c978702206a3f0cbff0fc11c3e387930e97371ea41448d5c93930a244e44b6199b61faa516ca2d0522037c8d34a3788ce1b42516c74f03ea3ad430784670db5276620183d092b736bc66e48018f520a2416b924705b918de3ff87fb06de1c7c58842578c1e35da0f6c1ed14ba29fc40082090b6a29d42d985a704ae29ec53c85ed150a28644e38a8314fe18dc5398ee91656247448f857b1b922ffc4d589e910db3f7c3ff46378d2a256a0f6c63703da21b44008ac490db21b410485a710023b744d5891f0f520bdc4238aa11dd22a424adc8330a6a13543e99213245921b610485b510022b62423c535132920064198689145d07b631b81ed1002095c5644801956e08242da8acb0b6e16cc8ec85a724c61b7436f8ac5158620cc39d880083db18dc0f68257905e16243f790d716a247dc10485b70f520bdc2c98da883db08242da88470b4e07b43c885ed0bee17e455f8ac11452275c93083711dba15ec4ec41ed841216cc2db81ed05ee1ea49538cab04ae2e120f6c847041216d42d3853910661ea417b8a2f24521a5491d8dfd02a221b48c3906923c248f40f6486d95be2b0454b886d15a5211e4ad88471541256e10485b70b664dac2da8aa70b4e2a949a68aa124c620cc39d86dd10032e6c91d4637841216d42d985b70b4e299c5308ff9100217b42fa843514d218dc5354801841216d453885b70b663fe41188a670b4e298426d8a15138643ec4d5891f117a2d84296425390464ecc4ad82531a910c26301902885531ea417b85931ac9058640793912b3d021e0c28086801310cc0b085b515ba002454082791546136c56385a7066e20042f585ed0bea17dc2fc8abd159e28b437d83091226230c1544a2d95ba0dc413c8a3913ce2b6c93192611dba11fc4ecc57d13522ffc4669005161d20064ec8adc886705842d385b70b6616d4400843314f64b0c2f685f514f229f453a829314fe18de51b863688671e442da85a7145a16244178d530fd60cd42198c97153a2b2c7d48edc992f17d464b86fb1599325e2f68aba886710cc02893ee945b1e442da85b30b6e169c29c8f4b192e276c51691d915962b24118957924c2498c3ff857b0afa26a45ff88cd200a3fac42f88a71fb1325e29c85a70b6a3d2c2f585b3052617b42fa8c970c6e2b6476e8fe9230e26ac348891f21e63ba454a50f39dba26a45ff89f10dba18eca4b95cd159918de87991870d1218dca8b9167151d461e9e38a8b22cf082c3ff50f395822b4c3448636992f17b429c85a70b6a3d2c3c885eb192e3b744d588c311c9382629a82f90fa5325e56f8ac1066e1a3c64b4a378de6327a400c801153a29ec26d8279117622fc13c8a9d11cb0cdc594480182c216d42d985b70b4e2004a0e92c3150a29d4149853911ca162441787eb0fde08b41b28109146e29cc53f86dd14ea10cc37a8a791f66496a51bc82f21e629fa472c2311432271c54188e514e60ffc77491871776247448f827b179e26ac50b8e4b17f22bb44828b2f08aa0efc45b48e594fe14d454182311432271c4198c9f0d2a1b743e98af3133a265c45e827b05f2291c8829214900305842da85a7146e20bc2c487ef066a200455084db154209e445d88bf1c21200641785890fde0a4c3f5822d06ca042436e827908661bd470490f309b6239447688e713523ba454b929b100143ce29a90f29c132a6c8bb8e08946f05842da85a70a723d2c26d827922ce28da64fc8330d2a135464f53ad849e1e325cdc26b17353d2e13c8a21139e2a9c552833724c20dc49318edd08fe26a45ff88cd1e954e8e85a86d4a7031e941c19380a73f369c52a4da98ad636a4892536b801a00449b55381904e1d1440c5377801a0044007896ea197432c9a1536b801e25f251bca3715bd4d564169228a6870cdc708518b844a1e2279ec25f1e7938269148a4a886720b4344843323163822943c00f05164994a8a87a2a2cf22ec45f9111867a384613c8b2897371a5c3c242a98142341c88882a882c3082456381610526459c2c493430bda17d455e8acf07161bec7088e69055a37b4715943d173605ac94353479352219a8b3c20926862b6c1048ac70bea2b3c2f685eb15aa082455e8209150205848b38add154628e44f38ba6a2cf1bcc4158737103a1e0c369916709aa525a9a1c20915020cdc13c8aa309b6413e45d904ea2731eb489c881aa663028c27f48118f5220427c7c7a929e9039600980e48c5720bc7c746298c5618a2965c11f2595355e3d78d56997b4eb465e52ff90624ecc71693329eb712a47ad4e518f3e394297dc0df27cd4baeaeb952ca3c7020c8f148119b0a204296cc05b2859039697f80e4981b0b9c6064f8f8a623e3a5ddc405177518a6300862884ff0a0c13f52cb80ea4e7a964c10f26d54b1e02f92eaa1cf0a0c87340eb852603aa7f8c5b71fe12e6602f8b98a567145cae152a5823e4f6a94ac5f527714a1600792c89bb709e46ed4eb58e9e3ad28a9c7af22a549ee13c9544a4af1eb49d152398c024a9290ec4e72595480e3d592b2a3d3135492b451b85d2146a765c6111d95472630391c8914b16d44524fc58b1e3f12687c4711a1d479e25d84108fc71ebc3f151b38f524d1a231c07908c545c62389170a16318048584815902a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x398c5534ea9a8b2015436f834d1d51410e5528abf152a29bc8218a58a07f3f846a3937726d6410c7fc5027a6d20a243d4883305ba20040d28ed701ae395c266923d06da08943c64fcb84de086c112832a9e9701dca1b875e9e4301ac75bc833245139fe11581809cc73af492d48118f32485c2b3470f80ea01e412a922b06660cac93581d28c5b005c79c45558bca329c09485670212398a1d7c06b0d1220cc3d48e43145e409c1d785a70b6616dc0f6837925524ef43ae41eda6d607b49bf43af80d620cc3d48e430d124da42aa8079099a4dec25c87f50b0e162c84b87150f1a088c70a8b71075e0faa2aac06b26d21a2441987a91c8628bc813843306de0de46818011001a25d49bf91d9293e4dda219c7a926ae4aa43ae41ed80220034007937723b23c844ba406b8f6201ac05cc43303d901ae05c85b300d6155484b8289276643aa1efc60303de426c36c406b87be02e42d3828910222b64387945315ae538c31689ab13520bdc6f8891f12a62ffc73f806b28251c3e40880b907be20bc3f787eb261e121c3874d7f93c22ada4b7c2890f520be45cd8c4f05ad1c3e1ad85a715b20a243d485b70b661c3c2b5831b05ae0b74a9382df030a2a849f88055266e2782408c2890f5202e42d98257276635fc589861129690f7e3d483de8c5b3f2ca7143df817216dc2d9903f07be1c3c8b1862d246e28bca4b88108e1f13b427792a906de340c4b7462d817216cc387903f230e0f7c2d38ad929c62b5c4d48bff14d62bcc36e862d05121e8c75b86050f92458c91b846b0902017486c462d8512466c3e643df8172461c2e583df05ee4e646fe87d10c5a3d2a1efc0b90b961c3c81f85a7230e2b64a7189ab15ae26a45ff89130b6e16cc5358af30dba4bb43e28eb70f3a13b431d92a907d6340c1ef4eb78172169c8c38ad929c626ac5358913051216cc83f87a30c0a0f7c23592371d6e1d721efc05f02f6190c1de8d0707bd4bb614487d123374bb4a03879d09da13bc8cd8641027a4782a03c28920fe3a3a8c3c2f91c86172c74f503f8c0635fa387c82f0e1e1fba6bfc0b90b6e16cc144947d204a095c6bf4a0fa87e18ec243806086530ab471186032b9e461c2b440b98f522d841948ad726d2501c3aa945315b202e427684ef0032283c1b7903f2329283ea2885630ab2283aa28c28928a20cca507c4ed082613bc3ce82890ad2035cac393ff098e01840f5832b066a08a4a338865133a06144a994108173501c5b0832915b206aca298ad726d251f405c836f06f246543fe82f713522ffca3387d9066a15bc5078565127a184a05cd47d280e0ca405c8b610512515cae98018a8af514c1dc85650ade3832a03c28916c20ca45508ad704ae212c3ce84ef003207dca03836f27661194ae786db0dba1c7c92d903f2889496e5658a9724b62b02a22c7fd1f9726a45ff8fcaa80f13bc00c879d16aa392406b85632b9e48f481fc2f70b25212e14482572036006406f93570ada11949d94513a92e50fa194c84b212e161c14483290f3a13b4277855928ea07ac0b78331009e40fa194d44506de212c2c3856f16c20ca483f8513280e513672a8ad8a80f501c4d4451385ee144aa22c84b212e4d5c3be875c90970ca4a22945716c2388c1b7947509da104c3d0879d0eaa340ca2680d70ac60c6c9ff84c700c205bc425903f0dba2b648cac1ab232a1ff2a26ce2316c215a4a4b84ad08ae518c02d81eb02de0cc481f944d2479518e03087190c761904897813f02120cc2a2bd44506521d549b484ed08261e84711945701ae158ca31958727fe131c03083eb03d605bc195822d2421518e276946b2b0d515e3d090eb0666571ca28c1f110015116711832922c741fca3e875d0c0a3ade1b7896f92ea25bc4a0949f12ed1d7683f828928fa181475b43298c060ca42c590972136458ca1c81ef299241fc232855b08ce36d49ab80710eb90ca63018e23055a0ca4a2280d70ac6426cae7544586520ab471193690ad211946bfd5871a060062194c2ad1c46180c990856726a241fc64583290dfe35faa1fc63f045618eaa1bca3701ba4d5c5aa806e946f01d403b8a36a6d3037403a837b10012d8641785891aa62d841af930f091a2d442f295d7025136364ea87a31b1a4da238ec05d00b61c72a18c2590db550b67958a9ca77b0a4406f800d01324ef44e5542793be28c458c542593ae28a458c541989261c62a0ac3872b3d075e135819703ad502e5648abf0bda2dda83fc60720fd272e4e58330a8071e343c1824f04dd4fd685f900aa7d71b7c534501b851e406a9f3cb85189e3042890c2f92241390e17c8e42a4ab15b492a8566a7c70dbc7cc53dba98e30929e0c7f3092a4c3a9dec10d01694ee60ba863ca7670de41bd92a6a69b08a40c14fbf83ee3efc90586d51aba119412d875ca48f08ac0c1523d845a0db22cac59516c1478601782d8a34f35cc058833098df17b4637518781ae426a8b3cdff135143ce6558dae817f0df405f46cd850618440fb90f327821ce400780dd06621b3490f4d7189b635c2879c73b03ea4f0271ec7071c7940a602e9028a0d318f431f8491289a40a602d87189fb3180c141817103d13ea602d817916e1144e141921f24420af40bc80b104fd0f7e24183df091e144a7a5c7a905ee0a0c747869105f64b8275ac641000e18f270ec2752461) (ReplayFast.packedGroup 6 0x1c3e05c801700d6071c3418411016a04f47dd8f2f1301071e05c828f016a01ac3d381c70e1e4f3403a80dd0eb60cc40a2866a8e1f0a3c09e813f0cd63cbc19541c780d61e9c05c8017016a357c20885350fa2004c5b08995038e487c1ac82b32426161c26793cd25d6381c22341c7802e1e9c6af84110026071c9a693cd00ea45fa0e3c28f032a4ad43ad824f1d9e3cbc0e3870e932b14d400b801316c201ac4ca855b0c7a18ec0b7831f084a425c08485e093ff2a8455d89f99a0a393a05cc0b500d61e9c7df8c14816b01ac05a8d0301711b2621285e0817350dc63d40b5a8fe01ac4ff86830cee1a145b087a70172453474d80b50d9227e43a5903e8d93388c364800d009e002a4fcc9fb08ce27e205ad14d00b601ac74d80b493ff2d8403587a71e9602e48a68e9b00b627fc05aca3700de02d497d49ff96ba4d5c4ff8ea90dfe119c008874b13f136de06f8db71c4544ee33387869d33017474c506988ca41a289ac28f27e601aa887c3cd152141a63a48b6ca04f07ac1984db7a3be36da7dfc4ed09de4f427a5c4ed09de3aa25aec9e1189e2d743354f2f84b61d6a790c6b9285e1ff2754c02f006219ba74dc28316cd398e25c84b51aad39460d088649c9f3e2c5474df38f4e36d60d0884a9b1b2a9c54b8a7114b600ac56049ffa6ae50dc0058011001e00c44ff4d5f8cde19a412c875a98f72c443a5800e93ff4e1c4ff4c15aa1201aa5d0c2f91d352c2e306860b00312786337922b0cd1265633b86010f4e41a40b893d08feb180420887f516dd24f625c84b50cd1212e33584bd0cdd20061f2930e8feb479433742098ad2383c2418d5e80d701ac2da820906fa0b0a3aec38106fe36ba05cc05f0b0e4d42035c7b100d602e2194d1a7057901ae0358535065220cc34a8f1c8b2b045c2f345938072111a219cac5159a10262fa86ba8653164c194806b0a6a1c043d482f726d22654219836f06f24ecc91d875528a6102456b8ad905ee0a0c72a89a917fe519c3ec83350ade0aec3df91e5170910ce3d482f705060b5a194c43306de01ac29a837b06f215543fa8329254e16cc2ca875d15b116561bd8379254e0a243d4836f04ae212c23285950f3a13bca3582c92b9e07dc923814e865301ac29a855508660de41bd87a906de1a3c1948ad90072200472a486d994e15a2400c9ab122629ac95384c9088e0ef46838aa086530a243018257204a200437f90972ada16cc23283289003180c31e95cf131644ea3aed453232916563d4884b08ca1e74a358b6d1f7e1c7c36e8ad7288a2b62204c4c9081224f49ff4433886601ac2ca87f510022b640d5880128a601d403c82890f524aa416e947d030a09443ae480180ea01e414487a903ea095c19980df2b0e406c03847f58a6a20bc2c487ef06be4c3c26790d88ebb2b5c7288ac48b2b14d42aa82890f5216549b492a70b66132440082dd01ae329c0d28e5706da17840a4877d28f916564178b610b2a16cc2db93f92552003c60a443380d614d4347859300723c743ae807900ea48b42e784328ebb01ac9b4875d26ae16cc006475da6d21ea429a875d10024aa465385590abe1dae26485e08b2701ac29a85548ab740a491e45558f5244821d7d09708d60eba1f9c29118f501ae3d8806b01710ebe0f883212b8e15aa02ac0551571050e2d985b7207d01ae1d78f21028601aa1dacca70bc908bea398ba080d708bc035825b04b237ca035c22f06f201aa0c8ce530ffd01ae2aa822f00f2105403583af10660ed426185c91e3a06441d793ef0b4e3c8403588330f520a243e782df05ba06141f98acb152e442c52d43f3a7e2015499b89e115390ed6117806b241220cc3d4828905ba0944125832b06660ed43c4419183ea06441f991351b6a037c3b543f38dee389c1f980d727761daa2aac22f06f2164c1178079082a01ac1d793570aaa517c3b5806b24120ebc9f7822f00ea01e479087a90512410c95482dd28fa0614128819d0c260ee41958565066a15bc2ad87f50fba26744a9886d28262a747958f2e90db37c44a991ab28251fd6546929b151e2a2c9fe93d512a1155603a88330aaa425c0f382690f12013c5854593845e164c035476b9622269c0384593a41220cc3d4828906f20b74128824b06560ccc3c283b581ae48f2117cf21075e08bc0a1c2830f5248ec17b85931bfa51f40a18d8c845f01ac90483af1e4221b473183b50ec21dac3b4871f1d520dbc41987a905124da4821903f09721ce43fa93ef0ade162c84b81290bce1f2416c8e8f027a05141178335124e156e5538e4f15810ed60359209075e3c844368e6310660a249b4903f099a156c3c4826f044a016c10d83b48ab71334904936910660a24813910f22c648f41dac129066244bc2ad855928960ed4a3e4ea980d648241d78f2110da398c4198ea90ed23d2c2aa90970efa461a8cdc94b17b635ba8c3c7a9051251f416e814903493aa60359209075e3c844368ea8a2c739c45ab8017001e104ca255027a5b2389a754c8330f520a249b48fcb207e133416e85550f1206940278e5690db169c2d985b727f200349188fe1001e351c9bb936b23b24dfca2e88d7124a17b45958ee91b9215ec48e891f17fe26ac4364e6380d620cc517806b24120ebc790904310661ea49b487cd05be409c1b7903f099a4dec38f873909721fd42b78ea9124e)) (q (ReplayFast.packedGroup 6 0x19dc81287c91d5108060b083f309ce080482a85110f8616f42df948307de01742c6921d237a542c3e38e1687df0fb46f483ef21651f0e82a87a5212654743058b0b272a1e8c40d82c70f8a19ba288d05509ce0fcc8b187a528fa182c6f4951d0b1a16f42df923700e236ba100c2f705f2139c1f991630a2208043e38e4f1c2e1f0c2df90b3001a25bc00c47c387e6385c72787a509ce27dc40d805f00b623f2100c4e707e6458c0bf87a51f8a146428f93930b1a403c14682010b7a16fc0068273870645f2100c01509ce495449d807916b608041398713295d144617b83f30f4a0df414485110f8e393c6558e171b5d1446273851927262c049ab416189ce0fcc8b187a50076144430086771b0a409475487cd07c23ce40b090c48a23139c1f98c1b22c61e944059055256627b42888565202e51bc3e194830f9a27844078f0893db41943e890451be5202e27383f3183600ec8b187a5141a27b42de85bf0f861f34407880b2b3e068c7eb91528f8716fc2de867d0f86385c85994789c2f0e0c82649ed89ce0fcc8b187a5267644b43e68821104e1c4c138827321fe0a0469789ed1c2e478287fc367226a27da506c3f30f4a139c3e88a0d21fe16f42df93e72725458e14593f2a26b0804a404271833609c2896c3f30f4a19f43e18e4f0d86206a506c3f30f4a139c3e88a0d21fe4e4c1408e1727e6478287fc28d204a196416c4c1b8f4a306a1f9c82907e525062f585f5204a2502862c9f702ea0764113864293ef139c4fb4b4d85162d3260dc37d183505862de85bf02c142ce2de85bf0021424e1d4951c9f7f30fc5ff90b30ade33927ddc60325753a6e2998c3087e73a6c3d28e7d07e6139c3d28e9b1cfa3efc849881b23ba3eea849c7a51cfa0e148498817038a1d343e6800d058a56ec9275093870a16f4006801124ca00621f9ccab07e647746d743f3945a32ac84983f3102d424e3a6875c934341544d086d69f7f3a6c2da8bc0934341544d086da9d373a6c2de8ef306fa3efa834c2fb0e353efe74d85bd19361e9413a84e7102e12e42b2856d018a15bc779836f038a28bc53f8ad714d6424ca154fbb8b7e4a9a7afd5b914f53cbe4d080069d37139c2c28d1f0b6a5212728d0ff1f891f261f08f390f924e4a0a5c4e70b1e052c3f790ff231a1482727c5bd18a12e4e3478b929be71c4c003496f8cfa25ba143c28716cd36de20889e09b632dbc79c817b00be0faa6d4c19b05f24b4a6afc82f0f9525964178964977f24f41d889e097371b7431d945296c31d2c36d4b0b8ada15940828bbe92df1cf497843f38b7a36ba1bfc37f209909561bf9202816b1d442078668811300bc161806b0b6a20a462887a70eb900be035802f0112182c3068609016a037408f89fe816b01ac12a867d01121804305802f0b6620cc4b78a2f016a050c2088741075f068c336425580d6022412a86590c12182c3cf802f0b662c2c06f800d1396037c0068b8516c20de474c83f321d60eba5b0c82f0b124c3c1b4cb51246d095603580890c121834305802f0b6602d42088255189e3cbc336425584aa4bc4336807104a20fca12ad40504aa0fcc03840b580d61e9c0178089064e02d42d986010c121834305879f0a6a1f2c3e8882f06d2198c01892f101be48dc4e58f5908d6111c9098e9886d3111421e802d06d248da4ffc07500de0a442e44995997e003a44ecdb10ff5170ea0d8d8c811300bc03587a7011219f43be85c3197e003c08f898090db1b747b245c380d61e9c01780890cfa1df443687351eaa16dc5ae85c325e121b6035802f01124b2c3d3867d0efa2d744368ea9001a071c1f9486d8f4e19f43be80110e82156441983270f151df625d84bf0cd11c3ea11852c81130224017806b0f4e51f43d084ed0abe1c3c3be8075023e0ccc5aa81450eb644b23bec7a7001e07c41998b5d04b61a0ca2a470fa8fa022401794690b6e4fe4a3c45c99b520cca2e1c74b03ea1b6c1f9846700611566127824b0cd50c9e2e485cf0f95071e12882550cd502d62e185c70f950226017806b0f4e4f5ca3e81a128d500be0358089016a20cc3d3867d0f9614d43e68b610c121804306860b0f3e1e740e38db708224314017897b12ee24fc336871f27aa26a467e87fc838f20cc33e807900e61cfc266935726f60b245cd40b580d60224304860d0c161e7405a8db7003102d65b0806b01121824300860d0c161e7403980df26ae388c2b6856f097212d405a86850d0619645c2899514d502d63d3866d05921f342ea87d0811301ac3d380b5011219f4419873f099a24f43c58783044e425c43685e482db1df484b40899abe1c3c147801700d602d40e38b611be619dc04487130ab20c9c44e921f1cc60bdc2b482bb057a05b4338489d88ae2272193c06b016a1c3c6af85591be61a0c33b828f038e2d840d08e630ad22604193814f02a22b5c535945315e626746f889fe8ab30a3c84b855903d60cc41148e509be71c3c0358df30169357e89a870e98f72a84a118c15957629540158a90932b2aec550945315ae1f644ce8df11ebe27fc1e6815d14911c3e05a946b28f9071e83484650e923bf4a3590970ac902d603587a7016a19f441981c7002e1f2c29a84111aa9071e03587a7016a19f47a58cb2817307bc37c86d4816b02e400b806b038e1a0c20880b50e1e4f3403a875b1aad) (ReplayFast.packedGroup 6 0xe049ab80af01ba20ac1448b3d2a120ccc2e4833502da05141048e0128a60b7c4cc42538012461c12987ad0b7e387456b42db90221e642c3856684a749ac16d80090b6a0254707831b1d2245141c5825326d64114581431ba4d600245ad85b505b6206c2c488a509724f4c18d8d529c1f49ac2c480090b6a393c879800d1aa644942b48b511c1d49ae2da82db1036162408d943316a250d2879ce4f05b600248795187904a20ac56b5181a8a62afc6788a94801316d40048e138f5a0e0c40d4bfb8f561d4c40b42db8f3216d42c482da801302544158e1317f6461c8c0800914d946062da8a7f14d6460465251878b6a461a6bdc7ad24312fee2da8bfb04b20e0c6bd4e138b6a4cea2dfc7ad0b7e384a932c7452189218e3428862a49f0ec420840e1801a4954927800d01c211aa92dc0dd24a9491e38487869dfb180433a86689be711943cb87991dfa1b6c6f9801303f1490e66c94989a434c649e94c1b830a0fd46908c1aa3a71eb472687470c120e148e94d21855a269c2b78d20a3bb1eb41be91dd286e2d6a7a7c27705b908262b382090ad2383c3d08633090e17247a78332a4771364476523782e23d2a90ec21d03f5485e76b9218a427066c9d45045801a004400792c31a8e3fe426d904512e9480e06e89810b91477e04d91c2a3570f3402c51a795260f3455e5195867a4dc28c6c60125591f2655d87c90f65460e5b8817500c1460603a8079012a26148c19180a30f01d403c91838f5a2fec1c1828125c545fe3a78bfaa2fb0ce442c51538bde362a89ac601263d44b633b860113c1449e7fc8bdd1fc1320664087b2a1ff27c453a50b384fa42ca862c7ad224d42ce2018b16a12732043dc509195462a7c54d945b154942267828a4aa0cb1b7ca044d7b8f5a35ea822c5ef137116f634385bc9ffb2a446788aba93ef1fbc4fb87ea84bb068c12e47798ef2092436a4fd781aa3ff27e2c19b25e52cc6598856c9ed707ec57d4f458e7a19fc3364e458f5a0e0c0ce828b05b9342e50a9089142132ae1359570812b16d404a8be50a5e32ac047908c995732ac27385b50b0a159422f809520da2f941568f4525a23914685946c9e8b16d42738cab0b0a02545f2906d0aca117c156900f25a13b6e5da8abe9d8b013c9744ea9957e31845644e978f5a4092722c06f0f5a40726f9c07708ca493a6d7c693267132ae04a84e70b0a16d42978be50aca32ac70380770992543a655cf450129306e9ce82dc96f319e4300943e966312d41d892549043359c08d881e81c3017422d806f01c11e060b892108cb71e5c40d442fa282435c97443d787064e5a18ecad10bde2afa0b0c0390881036e305860d00e102561eb80db0e6e306c04a85b502c2139c2c28be525aa20ac57b82ad1be6205c217913d0f2e547437992c081b7058456a80958b6a0f5c04a816109ce16145f28af7055a159422f80db0e6e20ac18e8df3102e1e5c32d8daf0de64b04655465b81721e0206dcb7901b6139c32d83d681b72de41eb85b50b0a0ab45f2809509ce306c0e288211d2e036c37f8b3100dd208604a85b5183607141eb8b790c06139c2c2856515ee2084722874f0d8a48c49618ff90c7a32941758151130e310c5be4e4589ce16d42c2856517ca2de41eb8af708be0ab4ab786032582426c06a941700e1306e2da83d70b0a139c57b8be5145a03745ad4b7989ce0f5c2c285b5055a2f9460d80db00de2de42da84e707ae1614156951d0d7933565398ccf14f1306e2da84e70b0a306c66a83d698370f5c2c284e715ee306a6f9c2ad0aca159c22f80d11c4e54d26d7c4e719ab0ab4a8e8e4499574e8c31e4c9b82f23daa627c793061d306e5168b5b8f5a36ba4fdc7b31203261c5ff8bfc87af16d40b083d715aa20ac89c43d789ce16d42c2856510420254279853916b60f5c4158c1b099a381c8c1890087af2b345488ad7158a1ecc4c3898d13f6490c64c8b450dca1b9c83989e31fca3234178944f0e3e0f5a60dc82b17ca16141da4b5b89ce16d42c28be50aca03743d68289160a0df4ab54b318c0e05bc31e4b0b980e01843f982290c7928361908b570fe5281e3d98b49249927ee4c38bff2a5527de71c909093db261c5ff9466901f44043f742cf957e29bc9118a58812b139c04a85850b6a2f9457b82ad1c9a046c2088c4f1d5902563d584e70b6a025440786010f460b3c2c2882112761592167c7ab0e7a207c167866a9277180449e8e070c7640a450742559dc22fb2057c60b0c1a01ba04ac2550f560584273880f0c0219d43d180950ade163c14094ea812b203c31987ab09ce18043d185b504aa159c04a8e4522f203446c280ae8c6718cc003480f8b6a1eac407873d234123f66938a7c901f058440781610b6a095427385650892415441088fd0e3e24ec4c394429277514c5ff895d15ae519c7128b651db523f63d59183103d20864128c9a901f15bc2c78cd484ab16d412a480b8c02542205ac7ab0c1602d212ac2550f562c141be82890ea24e246d747c9a7aa261a3e2cacf157a1b7c56d43f3869a2e1a0b0c7a502c214cc1f986830f8720a43e545bd833219b2288c2831d2a0d5c10e833087df0ec466b42018e7a2d6a0b0c3f30f4a139c8b181610c121d1c598902528fa27ec2338ec5132639f49c092ef1042281c096416189ce0fcc8b187a502c20be417b82010c02))) (q (q (ReplayFast.packedGroup 6 0x3400880191dae2e147fc87a9001e00440068031124a00b446b82e303da20cc94d853124524ddc78e8c4d1fc21a248ec893f02ba17b46b8937f1d220a2490482dd24620dbc9fa4e91a6fe0044007800d124a235c76b8931070e0dc44d982dd11860ac480592309ae30044007800d00123e6c4e88a271262138477b41ed9066003c008800d12fa4acc8f082f91dae2e147fc8031005a07b4748929b207d07b69bf800f002200344be91d900d6289c2d581ed0142003c008800d006200b46b883ff25364dda0f6c06b144e003c008800d12fa00c4016856f0ae625ec02881ed253714d494d52b39dae2e147fc82e30022003c006800912de209c7cd89d1144e476449884dd1fde0cdc4bd8b29117e3e8c45d856f0bea01440b652ad8b3201428f0c011001e00343d491e105125052950c8a513354a6e34a90f6a50735842cc822d1bd939662678e58a4ff166428e443f89aa10fa935c52f0b323f3291fc011051200340078603144e3b5c8f987fb06de1c7c16982dd247e4a9c37986d322f611a4184864100ba1a34071817b05660cb2924c05b03de4b5a91fc7970dfe4a8290bc4e30bf623b2890c7ad22411226244848f0bc9477614092e0810f0dbc04342c585920b144668c4306de340419b827902a20c3415281db01363d9c306814ea3a748b403b8ed90bcf177c2f391a7821604a26bbc7a91aed464e22687230d71154602781110c1e190424783ab0aa201825a4c7b9169234128c3ca25001229028bfc4a108a545f63198d1ea247437c89151398a624232896c33b22f9449e95c86d2a24b0fbc057893d250502be30680af01b601cc978510389ce2d9a87ac79d09da3d2c0d08f16a1e7506c0048e3e9d4f10449b180791d4d23f653c88fd15053af675e8adea08b16ac402502795522acc36f8aac9e232a541e68abe9d4f1cfc9bd4e3f89b638fa74bc67d106628ba2acc55919693a463d38efd0e7e44b2727c34d1405387687592490659383e14790269b9f1fbc3818e2c9b3b14c46af4d5387f20ff45774d31905e34863f687eb06ba38b2663c34d198d3476027933e99731e9c34287cc983734742804bfb927a11aa59ac391072609847534b039f4a50c257bc40b07b61102516c5ed1a7d2826004877493f730fc68281570eae2ffc2f78ce51a4e1f9c14d835511da216c9068fe492ef180433c863a92eb12cc25f85e6928313a42758976914b1a3c29992de849309bc124824d0655204641787ed0fd61f262ce90d68f7f0be48cc806a8e1f2c9428046c38f4e180433b884b226916fe171834d0b6b15cc7d14147828e1e6c3d0879f109619ac3a586c5202e003a16dc83123d90b0e97c915484eb078c35f40bf954e4d6c5604095a34e2a8a004c0090b6a20a404a806b1c9e2fec10086c3058500262da800904ea16fc03c874d05b637cc05f88168b7f1eb413a85bf0b6a002440b881b0e9e48fa2dfc0bf04eb00242da82750b7e01e43a682db1be6205a2dfc00904ea16d43d68e7d0b7e205c39b92a68cbf1be45048784886705e431e431b93a2524213ac0091056209413a82db14fe2b5c3d9898717fe27c460786dd0ade34c43ce8af685b711943a685b516da51ac8a6856d296632e213ac095104a20ac00485b50f5a09d416d81c522fe29fc56b8aa1158a4a9c17887b9063626343c88b4508650c6e19e89e3146a1ee44cc92f7130e1b742f685f70bf22ffc6218abb181e0c6c2bd8a6b0546085483b45539dae449a18dc603063510ce92b871f070a136c3d685b50c9e306c35b431b8aa613b42778f110c790b6e726838323a509d62da8a2d23b9094e33d90e481c315ec42c400981c216d4004913915a9038600480bf90562b52004c2db0b6a02fc00482530f5a205c13a80e10ade27ea070c4b3097201dc2da93d31b3a1792004c0bf001203842df816c81c3094c16d80bf012a00242da831b0f5a16fc40b881b25864dac0088ed7001a003c8ec871f06de0cf449288d701c225043d082d905be1ee497b8999131a513c13e8317168a43d218dc009017e16d43d5881b102e1cf436142db817e0b6a18bc6e50dce216a16dc5b504131eb41be881a817f20ac05f8acc82db0044006800f12e902fe12980bf00120bc44158095154229fc19e942313c628d43ea87f70a721ee44cc8987130a514c37286e717fe310c43b8c0f167e15bc67b89390412125c32f816d158a42cc83e416d8f5a20ac4f18a3514fe1d440b6921314d60b6c52a42098f5a0cf404a942313c628d455085b50d86207c3ac86010412295416d8a6b1b0a485c74b84ed24fd0b6e88189b8841338ec8c98a6a82db01dc300842905023a5ca3581711cc6348205fc0bf10562b3205fc16d1056094c2da820905be0b941778a6b14aa1eb41be8b05017e4d5c38f946b00e61f2430293e084130c6c4158ac50bea278c51a809504a605b424b8aa109b601dc00485b50fee14e43dc92f7130e261413b8bff12ba21dc59f82db0f7e0c5c09582090af62c1438f84330dce216c67b8939166a197e2d8870e88672664219833503b62bea16dc56f0b0e0b6c84b42098faa082432f431b82da1d442da8b0485b71f543dc8cdf130e026c5ff87d90fba514c1a68dcf14d508263dc898717fe3b2466f87dd14d6026c19a8d8682db20ac00485b502da1d645ad838101ba0b6c40f416d8012094c5ad87d50b6a) (ReplayFast.packedGroup 6 0x240c0708a27247e24fc95a92d71b2248c2070ced700220034007802d06de0ac49bf837112620a2416e87970e4205b438f92a701720c6c16981ed27860174a1d82fc805b0044006800f03da44f418d8fe105de0ac49bf87bd130a2f0c3228031005a1ff495380e123e624ac3ba84410c8e0ffc97b9377106e25f2220c645056207b4006800f002244f418d8fe105de4dfc3de898517861ff461780e123e624ac3ba872d124a2bb49538031005a235c2209377106e25f497b85f90bee2cba220c2b126fe07b489e831b1fc20bbc3de898517861ff43968c2f0022003c0068925131a32645ad40e1801e00440068ba312fa07b489e831b1fc20bbc158937f0f7a26145e187fd01c2192c3c987910e5a1c7c9538c2f1f32263464c86450062249401688d723e624ac576877512063bfc5ad937709aa11049bd83bd10622fbc45492310af611525d1c1ed227a0c6c7f082ef05624dfc3de898517861ff4070864b00220034007872d254e30bc4c68c990c8a00c4492802d23e624ac3ba883726ee2d6e01a939a81c31e440f6913d05624dfc008800d001e0c6c7f082ef0f7a26145e192a7131a2d143228031005a194c070897d23e60ffc49593770eea20da070c1ed227a1e4418d8fe105de0ac49bf87bd131a2d143298011001a003c4c28bc30ffa1cb49538c2f132221444c38bcf0c8a00c4492802d11ae456c8f983ff080624ac9bb8b5b15da1dd426a8ff908824bfc1de923117de13c40704b5b8f2209ec41f8eff1b761cb432748378a5e43da158c1ed227a0024513869d0f72261c27082b08d3b0c6c7f081ed05de44f2158cba30022003c00682b1127e17b434e8ff913a223b234ecc3f0022003c00682b1127e0cfc36e928516ea05b40a8907d04ee4a9c411933329ee30f219fc8251bda1f243f642b196b6003c008800d106e25ec0f6913d06363f84158897d0f66261c6218bcf0012289c26e892511ae24c41778d471ff21a745f889d1067e054c1de88ed09fa17dc2b890769a8f0044007800d25fe00625f8c00f00220034158897d03da44f43d98987106e25ec0048a27188613747fc869d13a2054447685eb0bea190437d816c85630ac45d1d231106f2d6c0f6913d0f662644428898510ee261c0048a2706363f84008800f001a249446b8ed712621eb42708b8d106e15dc2bc82ef067a2e8c90c836f072213c47914ba3802200340078931067a07b489e831b1fc20bbc4668c4317fe0024513892511ae3fe434e89d1229a0cfc0a9907d11da22842fb93a72b1d20de008800d001e07b4921913c85630c6c008800f001a0ac432287ad1d1e209418d81ed254e4d0417e431b801e004400680311dae3bdc9bf831b1a8e2e8c41b91d897471eac79248379a9220dc5d18ef726fe0044007800d13a207b489e87b9132221444c38c4323620a4c0048a27034e13845ad8bf10d393c9633d86010cdd352677b937f034e3c925d1cef726fe069c0f6913d05ca3c9218dc8371dee4dfc0048a27034e07b489e8011001e003418d92310f663c944c88851130e310c5ff892511ae0b944e891b11d920d34579944f0aee0a8c8d4885b0aa7055c90688ec86370044007800d0032003c008800d063625f42cc8ef726fe0044007800d063625f441193411ff207b489e82e5198a4c240288d49126238ac0b68e050bde07b489e861500224b4426c89b917450c6e77b937f03da44f40d38011001e00345ad87ad12620c6c2a948379dee4dfc0d388371e4b1eb42a948379dee4dfc0078011001a20dc5ad89309b9f373c69048379dee4dfc008800f001a27440f6913d106e25ec1b78ed7066e1eb416e82b1278920de77b937f0012289c27081a703da44f4008800f001a3b5c3d9898717fe310c960893113e21eb45ee85530d3a274410a88ed1e4a20dc8ec52c19dee2d6c9bf52b38a9a11cc3ec514d924a235c66e89d1069a2bcc2bc85770546085467b4ef7834e0044007800d124a235c76b8ef7130e26144c88bff188623ac5e1887710a24b0491892b3229a0dbc1b8837312620a2416982dd05be0bd43d78ff923b233741a68af3215611fc41c8aed115a240c96b892f008e4b52497c92f08fe33dc2bf821519f54b5e27085ab1dc614b41d28452a29b003c008800d00320044007800d11ae24940f6913d1dee30d4960923125be26145e187ff0b4e1fdc96c8387229a4b5a96fc2e520154536959816d034e3fe42a988490f32453296cd2c124623bdc61a8011001e003449288d71dae0b4c16f82f520163fe2959cef7130a2f0c96c8f99254e4acc8ec52d9a58248c477b899110a226145e1898717fe069c008800f001a249446b8ed706de0dc41b9893105120b4c16e82df05ea1ebc7fc91d9069a2bcc85586e50dce20e467b88ad25ab049451552c18022003c00680191dee26145e18011001e003495a92d50e3e4b0295ac37125694b5677b899110a226145e181ed227a1fdc95991d91f3205b437a92ff1ff20b9496a92d7a3e6289a96ac8310b121dd43f88785066a0ae2960c011001e003443392b5a41224c2959cef7130a2f0c0078011001a00c476b86811ba7374c33651e18436074a81fcaf90fe53c963d585eb001e004400680311dae3ab4337816d0cf617bc49f4ef783da1ecc89e4b07960e2b8a748c5a71b95373e58f8dce9ae31ff479291a4989b0be465c41ed801e)) (q (ReplayFast.packedGroup 6 0x54404d8aa71ece02640a781fd02ce00ec218842b272507861fa8ad30bde29044f788c5117e2584465830f061a07840ee81df09562cc455a44ab9e6213942a1854509564e9c23c86b892830cdc13c836f117a22ec46788bf061a340415281db02a2026c0a78f66870f0cdc13c84d9117a22ec46788bf061a340459481db02a22a9c0a78940858b09e416f923b0589074e3b78fa126e64d6417c8add05be2b045388e0315a617bc0cd86810f3a18340e992f5070e351c006826b06f22a1426a8cb50f0e20c436e915115bd0e1e7b3837b0236047c04d8a8524aa09e419b8ab5054a22fc27089b883a71e743b78fa126e64d6417c8add05be29c43dc898703a60dec1628a8483a72b049b98a710ede3e849ac82f915ba0b7c7018ad320ca2b7c01d860d03361a046a3866d198a074c1359209070d33163408e7f038638ca3b7c19b198a1a043d7819b0c1619bc33583a90766380c5608a7122961a040cd87af0c1619ac337840b24520be43b7803b1985452e56e8ad30bde0b9483287b915be261c4c28c4325222a1413c89b9066e43cc27082a5156a026c8a5529185124a1671882dc9e2f005c3068f169e3b14c44198f1ca48b20e44568a2aa48720cc56c4fbb8a663eea645c6f315b10a46301901b19163ce414883e100dd029605280c28c5b212c3378f17290618b291fc7690ece17a408c85dea3cb005c00991e50cba18f2918c7390e76003290cd2b7202d47ee1a489c505560d2c88e51e1822e0b7284cd0990fb13c0e3d38f02878b2cbc1e28858a3b30a0c19851cf8f3a471e36a84b90db146be36a86db090e11a267dc34d19f5457e3ce921f056a1474247851ea2670de48d7508780ee421a897c82f0f9314d478e47c1a3ee1f24194407190221f048af881b22661d342598e39222644bc027859d00e1468e8d1832c971f2e3c5714e438f52390a8d3ce390fd93f1e29890710a3a3f1c8a6c0a900dd388e1568e2300dd44f67938c5ea1430bdc18581770f52428289bcd1119c143de18582811d1e1804658863d0922486a85ec4dd236e13f450b809f238d2fa62768be8994707dc65143758e5a0dd43fe4f3f8bee3cfa85bc82b0f324a42842c4eb09d201bc3ce83e71b5d059e0b391e12ac941de20583d9087930de61b8adaa0e34b3c9b64ff98c7a18ec0bc83e900c13f86056859b0a3908ae115817c80e719ec0394fc58f4244da7a2d1cf13ad34a68db85731a513c963a4874b00193c8e335884b0eb50c9627784ed00dd01ce30092e080e338e4192871680df01bc039807100193bde39a86090dee1e1c24086d29daf03442b54eb38ae635ba756c573154d3a0e37b84d30f05380e3d7819b0d0204ea6d0caa70ae62ad26a4caa30ae62ac26a3c7410e7e0032672c5e50bc6135429b4cc58f5e2f725f8c40d1d852f2e5768bf910b225cc6c8872e8bff20ec523413b8c1242da002c47b061e0c34078813b1df6001441f8ce710b607742ff4ba395b6227456e4b39815a0182513c52f1f9927468d385de92ff0e0c1c28fc5001925f6471899692f716ac741412da5de04b249fc7fb048a1ffa498c4e126bd24ae00685b9248924960ae859924fe146404d83bd1795235e26e93028b3f3484603859f06be1fba411c5ab1b411fa63f5863b0d3b123c647449385f2294a220c38500190ca63f7859f1c6d0ac6149833705460ac49a19078863741c452642b196522a6a0b6c6d7163a1e241dc84cd08d1041619482ba803320bc00c40318a321474248867080330d6c3f7801900620024070c58f005d00661ad87ed0fde124c00c82830026038471b806121ce023c96340e180b6043c701403186b61fb43f7849300320a0c84282211c5e01843f4810f027e380a016c2f705790066141835b0fda1fbc5ca8c070e220414a7b817104fd004678b83b30cdd00360078011001a0064070937f0012289c0078011001a00c401691d91dae3ab43d5869d06363f840f6913d1e8a1cf49bb8efd29be24fc3dc8987179e310c0b6897b10460ac47fc9333268215bc59c897c8563208c4e891fb02ba0a8c4be8335198905b60f6913d06363f8476b80e126fe003c008800d006200b48ec8f4526ee1a743d5873d1dfa24fc3dc898717fe30fc75694df02da249446b8ce51a0a1b7c69a8d2701f6056c0aa90bd1d65038601691d903da44f40078011001a00c476b87b3130a2f0c158871f01c23ec40b640e183da44f422092310f6626145e1800d1dae003c008802d23b20384158871f006219b418d8fe105de513c4c8885109e2261c61f892511ae45749538cf70cea19fc49f93770bde34d23bac57b0dca1f62220c1ed227a0c6c7f082ef088226145e1802d23b20044007800d1dae1dd438f82b08eeb1dd401691d9001a3b5c007801100623ec23bac00d1dae003c008802d23b203840f6913d06363f841778441130a2f0c01882b10e3e19b495386750cfe24fc9bb91f3125620c4a30897912fe0f344be40e186e20382220c1ed0f7244f2158c8670ffa0386498836f05121ebc16e402d83da44f4008800d001e00b4158937f11ae0c6c7f082ef0f7a26345a280e120ae43741b98925088216bc577444181c207b489e831b1fc20bbc1588de326fd0386008800d001e00b4158937f06e224c41b981ed227a0c6c7f082ef0f7a261443b8bc3130e23ac492872b0e421fe4576816d254e) (q (ReplayFast.packedGroup 6 0x1d6e89c8d1f0b0a2ba20c0d0c10302330a21cc43900d61a143d3875b00761efe17c819b2182330c78b8181844606023adc5350f7d10e69b9806a87df14d401d402f8b1200ba0a5c00918222e149528c72805f20bc01740db85f24662057c19b0cd900be057814b00d61e9c0178601204900be002814b00d61e9c00480af005e27dc43184ef0fd61fbc11691d52a7e3e3a057c14b00d60fbc05787a7001200bc06d86770eb6301c21c8b0b0fe618f43d192371c551d6e0a5806b01b619dc1f780af0f4e1d6c6da80af029601ac06d875b002e01ac33b87a7105e01ec3fa475b8cee0fbc3d38f4b0ad6040c4178f7681b700140a58009005e036c41789f687df182c306806e86d3017471c914081b7052c004802f15e216cc2db93e6815f53bc002814b00d61e9c0048487015e19dc38b822d231d02be06d83ef015e2fea06dc4b90eb645bc03a80db177d052e0a5882f1c15052e41780e18012038404487ef261e0da40a54493892632e24b2c37d1de5232e9868e2f0e22481a447c28906fa082440c84bf1ace414a416c82f0b3d1fb653a8a73148e00ac53c47e992fa1522158caa505622a523cac97509662742085c10b0c57045c96e448b9f6a15d45968872889b0b8c1768a44864f15cc00d42b194de29640158abe82174b7408581288387033c19941b7889a4c2a0d6c62b000b48243d488cb064e001433e8697038620b415881b714f2291c53b8a7b0bda06b4928848b00ae1fa2245c03507fe271c50c85ab1046373490a8a7d0e3e225447b86f51dbe3cf421041ad905a06b49a08a74836f06b446580050cfa1a5c0e181b71652122a0dbc8cb064e001433e869703861fb40db8aa9149a2aac77c8a62836f0ac43f688cb000a19f434b81c312ca276c55b8a512b72299c01a815d118a232413c8c0b0f2a06dc76f85f3185609844474965905a1ea402b81c3000a1a5c33e88cb05621fb41ff882d0f521fa42d585990a6201443e793ef1b9a208c94b92a31df2124a492c3ff1bce339a3f6c82d268106b60d687a5000a20b493287ed23b62d2c22047ed835a20b42acd26503f90ac6002867d0d2a232c34b81c3056106b600286970d2a06b433e81c311964824158d2ff0ab106b697f84f311960c9c00286950d2e070c15881ad1b190ac65548a4d0056298a0d6d209000a19f446586950d2e070c2d58d7f09e6339c48e8c43035a299453c827905c60ac20d6cce712422d1464c891d187e0ffc1e685ed0fda317c20f8b77035a4a02465c3271c7e20b49a08531105a1ea43c984d9064e001433e869703861f3c16f84e115522934531892515551fb62f693008fd329c45608a8514b63be456545599516297c5398a491df22a32245ca9b14ea292c54e8ef914c10c9e002867d105a25e40354005905a1ea44dd8004828701dc03a875e800b3edc41687a926aa323c9998005038620b48798d8d00af451402b9265088100163f4882d0f521f3416f8c8f0fde0cd4999935509161bd40e18fb723fe1b7402a81431c7e0c9c4eb8a2914ca2a6c53c90a9151609e415890f91f4622fc1df88cb10ee00144dc43279c7e0b7c2f7832714be2a1c8658a72864f38fc3f68ccb2475050e7db882d0f524d546479333091647fc37a81c312ca01ac2ac8143064e093465a4ccb8bde39fc6cb8ccb14e939fe5318ea314c11fb62f792810fda28544e18a6114ba39fc1e6827d0c3e250c5e18877100a4674823872915dd1fa67db882d0f521f3416f93550916323c3f78335266647fc37a81c306de56aca8b93c70bde156471f91a725020dc43f48a5ca503291c13c8a44a34f469c91dca4b22ea29128d3c37114ba365c53a4559905a1ea47db9355091630f464787ef02064ccc8ff870b0dea070c4b285b700d6050c19385b3255215642b5860b08d545463058bbe9f6f20b43d48bae9edb0dc453b4099813201ba650cd471942003202bc05703fa47c2660cfb714c932ee40c811f102d323e24586f503861c3465d47ed84f21fa60158a748b3b2a1413c8a7089171ea441687eb0fda04443e5859d00c208942e9878c838720b43448705191e1fa43cb87cd0fd61fb4088822500c2123c2458e150386500a3f4c7050d1220b43f4469d8d3a1faa647c7050d1220b43c68c8f0e0a1a24416878d0f2e1f2c2e987ea991f330464744a189423db40f1410ba5ba017408592809c7b1a2c71e514b97fe23ac3ee8549066a0314197506594a61b7c5274fa18bf223b409b86529ecf1664a244de58c1237920f0c31503c21532798c71f16393c7e1b191a6902347dc194804f102139fe2d385ab12ca298a5c0c0170c0e2e02662c82f10221f0c1b18c0698a719dc34791189663088c13742478312098412348578c02215a4a0c26f0f0d23464a0836106c6301c4684b29a5fe2a824a0c8250f8523a64188e2d28061fc426990d691a338b46f648158162470a3e1c7ed0fde1c4471640a7814e01ba3b7c18517e9151621293ca83fb16e40fe44e590fa41fa255c7a905ee28bc40887011bfa18d4350443190fa3a3a215c7a50f850e1e30186f31e3d07f62dd800c83c323a446841d388224d8c62941678f5e066c3b78fa105ba1dbc7d0937326b20be456e82df158229c47018ad30bde066c3d7868106de074c337866b109647ac5ae871f1c62205408d8a8504f20cdc16283871282078468082a51652) (ReplayFast.packedGroup 6 0x29fa5e0ca7f14f201ac53b8a75000a2a0c2b98a73079a137453d8cd309fa1b7c4878a7d10ee2f042d38f3a9b6f16ac59585731b6b2c2c5414d8f916a3ad26c6c15708ea43326bfc82500ad34be34c8e189a37209402b8a7e9a2314d48904b5d8f5a2d7267dc7e7079e2f42671c19b0f5e0a3416e44a9895208e441c4cb989ba322e064854895ff29d42b984dd133a244c48f84fd077a0f345398c8b15fe47a2645c6950a6a37dc2d58a8499033b440b880e280af1eb402b4c758afa027c66f4afd8f72261c5ff857b15fa2fba631cb3f0eea33dc7ef915d0ff92fa663a8be39b2257625b0c3850e864b0a23ac78f0f2611d25aec82503e639f459ac1fd10352c2e0028a7e9607033404c46598cb2068457ac0e30f45282e00f8b5c93ff0bb459a49a79ef63d6a245c09f091524ae05582dc8abb038c2ae489b803e3972411c5f51045208608e88208f8f0b8c67d479b8bea464a3bcc24f0ef11b2e06c89fe89d70c94a5f419d850a067216dc59905b513a63a3889a851b2bd405540e389d20a32055c28b01c501be055806e81a7034c03740cd819a01ba06cc0d900dd037e06f806e812f025c0374093812601ba146c4eb00dd023e047806e81c70a340374015802a038a073c01501cd004e00980e28d9329645fa8a948d8729342b98a4a879334448dc426789ba15c41e48bd081ab003c37d86f30dba180c06a82cd0c6a2b5c3488aa10d86298c1a68af305c6099c4ce46c3a26e02845354635859a18ce2988d7689db2b8c54842cd8c6a13b437986fb15ae180c37986fd2136003c16686350d8618cc06a86dd0d9216ac5318fe914ed1b26ad38e532aed1b0e298859b0f520a24a3e8ea509d601bc35e86c30bc2135c25684b316d91b0e0fb82890d86040c067832b0b824df458546c396aa2fa465c46bd821203fc65146358df61bcc31a8ad68ce32f0c8c8463581aa1bcc53586f315421b74379800f014244dc5574633859a322a2e8c99d122647422aecdb1075a3ce227ccce7151113be0678b5489db1a3c29983e70072441c7dd44258ade148a166c7a510520ab60a381f39cfa0e14495419d82e2053a0a3c8290f4a3bcc40c874f03f904b65058ea500dd043e2f087c70bc9035614086fd05ee4c14850921a81534efc54e40918f5e409480e806e801f1bfc84b81f30df6003c84d810f025a024403780d501522f9484685cd06ce3f5a048c28b21361bfc84b81f309ce4c8404882ad001a180c0a3819c855b425c90c40918d963b5c993400f8dfe043c0f9812d09ce02440078a09212e426c3018d2f015a18e4156806f050a0c2c63182c102060b345f1856a855b02b427380d52a7907ce048800f14121bcc30181f315aa13e416f82f323ba2952143c9cf19c630620f9c0910012003c37d86f3021e426c07486dd13c628d456b8ad915422b545628a7f1b5a1f6c3ec83450af633dc3dc898517860dd4639883883db0354037419fa7161ed20cec1f30122002437d86f3021e1b74301819d029e05c4a56943d089a569c4cc414782d655ca007c1ed050e11943628147001e067c00b87af2269051e14386c508ca051c0f6801701221bfc84b909b0dfa1bcc30181270b6e4adc3cc9135027a0ab45b78cb10cd2109421385e0855b19e498e4287828e07b404886ff212e043c84d8603050e0ab436d8fa509da01dc2d985691be603fc3399315095e5642276c017001e565c89a42ad83da1d247f8800e850f07cc5b0414783da1bfc84b909b0c06139c99081471dae35fc00741478dfe425c2739321213641b40f680170c064adc36586c5001e067c0a38d2f0d7a479c89a866d0f3618d40a741478c0618cc31c8147029d07b637f9097021e426c30181ed09ce41b4990812d00de0354054856b22f24adc3198e411b6d04b6273846707c204b20f6c6f30012024437f9097021e180c0f6806f09da0ab423393f90b4e2c0c3a5828707ea36143d79213287a3204a764287934e18cc33641ed8c061ebc81240918dfe425c087909b0df6180c0f68013002a13bc06a856726423f1c2db806b0f4e19dc1438db70f4601ec04885d106ce044a0f6c6ff212e180c0f6806f09da0ab423393f91f8e01ac3d38677038e2d820f6c55d0dfe425c087909b0dfa180c33880d1227201ac3d38677028e1e8c2b181ed0e924d3c425455d8dfe425c84d86031a361e64273806b0cee15742b484650d8a44946e88f150d8614d409e800f1962049c364455d8b6e16cc2ae81ed83da35fe9938b608d87005c0cf86c29a371ea45a6410f821e426c06b85b70b6633fe0068ccb851244ca661c56f004d32e65aa937d16d9323e37d86f315ad2fa625b8d02821f426c06b810f16aa328c088856908ca340a087d09b01ae2fa4711806f021e13bc97d4c7389b63082638c34d130e310c41c892e985700343a48cac983f169ca7144f58f1e1f6427a861e841716ac10591f2977f178c2f485b909ad2dde26e8aa096bb15242a380ed073e2c3a5a5ccff029d2cb61b78c1e963f2ca41ae8b1f1c5e1faa594c7ef0b4638da585c4b716d92bc63d38d1a95d331c415149d1a0160d34742497d823e2d724bcc15121811d6e4ba8697087214c441987d308720bec3ad4975887200bc3898975000f001c68f497585f210e42988d8e90c73f7431347bf81b614cc01d86850f4e1efa3facd470cd9060634282f90301))))) (q (q (q (ReplayFast.packedGroup 6 0x2154057879f0c1638cc2088da90589080636887af1d5e1b743ea88fd06de0e141c1837d001a125c10087c50fda02bc25d91a08fdb1f548328f4b0fda1ef247eceaf105630123f6c99110a2261c5ff94b9289e1f5c23f8c9e815f1a0405746d19d5e1b4474b8f5b0faa1cf475e871f023220cc7298fb709b60d3462683ae8da31f54757873d1d7a351c3a0871f0f8a409436f87b3130a2f0c3fe919106de409c70b9516875f3edc83284190faa00ac7e187ed0112409c854857311390b163ea87c505e23abc39f80791d7a1ebc3dc898517860b1442a884b0cd241940d0840f11fa02ac36842c58faa1f1417887b9132221444c28bc304be01e43cf860d0c160b1483286d111f90b163cf819b0f5e4dcc16e8f5b06de469208cc7af1d5e1b743ea8f770cfe0b147a5811900f21cfc79d8bf1081a132c6ab8cd70f0e0ebc3e2882b174a1f5475e879f1e96419436888fd0f751b46137822504363f2c198836f01be47cc81343af9d5e04647bb840d058a1b4208ccf77058a3abc08c840b075e1b4601c929a875f1f54757840b0f5e19fc66b873d1d7a1f143a0871f0c1627841628f4b178a1eec01c9027130a2f0c3fd85a71922381c3688cb682333abc7bb867f02322f246a383af00192f2616280390faa2f247ad8dd320761f1465b8ca4a0774a6c7574dd39d5e19fc6aa8c1386f61b2a5e2c7bb178a46425e4ceaf0cfe35543ea82c51e963a5c3e28bc90f7626145e18c130d9632de3ea82c51e96419475788fd1d7a1cf492b48fd930e2ffca5c847f0fae2644428898517861f5447e8edd06e216bca278c9f872209847eb4c1386de0e141648dd31d792f263ea8eaf1d2e1f1433f8d5501560b147a587af05ae0dbc08f838502363af496d9027064a49521f8cf6114f904667bb82c5007202ac75786dd0faa13546098bc90f8a327c29a88331ca600348848119276a0fc25e4c5a71d5e13541fa87d5058a3d2c33f87af0dba2f243c1882b0f763af44c28bc310ee1ffc296836f09c20b7481381a30b6e0032609ceaf09aa0b1401c83f501561f547a5867f0f5e1b7460987c517921e0c3c3882b04be1eec75e899110a232dc7db852f20760dbc4c082d705ba0bf40d1806f265609ba81dd2db072e409c09185850bc132de3dd899110a2136c8498c750b5e2bf47eb8373072e0e4405b87d719bd2f263ea82c51e961ebc757871f0e7a199c75e8bc905b9304e26a85351066394c8848cb70bbd0b1675782c50e7a1f5475e871f20760be43e282df0f7626145e187fd06de338a162c7d50dba3abc609903b05ea3d6c1a682f90f8a0b7c146819b0f5e21542f5860b0f760b744c3837b17fe0b1447e4c1383364bd433f800d1a8e09ac609503b851a4d62812cae1130a2f0c3fe87fb06de42a49e38e178512480a6cbc7851d1a1d7a4b7cab70dbe2b0a413c60120ca00147a585eb0f4e20cc74b8e5313763d6c7db8f7704f20d0c6cb8fc2840319f44138e170e7a08046028783070a12c44b75003979e42f27f8c6ad0a8d3f0e83287d51e96136c55c86e50dce28a44eb8fef068609e4813903b1f46002445f88c30afa3af442c8c2120063f0a7ebcfc715721baca134fc78dce1b7ca124fbb8dbe1bac5188be315853ede54f86df15353dde54786df15153d2e7a582ed20c93d6e9f58a649e970bb452c4f3d83fa207279dc67f09961e0a784c7971e113b46136928c9d57123c1f64ea398fe1cac8d64be9930a2f0c4c68b45143e26444288be9130d39fe41892ac98031ecc60086509cbb1cac5db4df785361f6a6dac34d2371353e30d913e95ff353c88f84fc80f720bc03d42c392f229fa048c00f01220b0c31e497992f246d457f49798a6a00145418df714ea36d457f803b1d2e2974a0e8cf31232232472e89790fd9397657f8e9714ba36d46fb8a7519e6244c4ce89191192001454195a70f8e1f7c0a8886c9ca714c48da4e41a10a4aea048c609012138de14087a722c61e8c305806e9c17201c14087a70cb22e126dacdb514ea37de57f8531236a29fa6f9ceab00dd379e2998f009ba304f40bd4db595fe36d474b8a7e9b6b13cc57f8a5d1b6a19dc3428683283a1fb26dacde71b6a2974171803b14e6136c57f87a7138e28642b9857d0af629dc0048a8521ea37444ce89ab20162bcc6f98fdf10be33dc2d78c2112ce1fec487915d1a0e0f343764df395e61b7410189e91f7a29e453e860122aa02426e8ca5d15fe230c6e8897992f21f1a6f3caff00f620cc53f4dd194ba244c4618d070f8e0ef40a88cb124a136de41987a913752e4e94a8bc095ff29fc5c9806b14ee29d457f80050d122a0c2b98833145e253c52e4b9395fe1ea42988b8314fd0ab63d482ac97071a245c148a5914a2e4a185d1dd1d8e0c2c5b0c60500dd2bfe57f88290f4a29fc9c081fd1de62d8440b4d1d965234748fb4b0b8bda30fc69a8d1916152f061ff88f9123a2e349cd4b0b987e310c7ff809d161d2bfe57f853114fe2a1457f8a7b106600143d48a8314f2271c50c8c4b24521f2c52e9251089a291c34a8a3b28ba29cc37486df217e29f44ce89ab20163374855837315da21642bc89bd14ed2bfe0358aff150a29ec53b8a7514f22c2c6db8a72961714d453f800510662a0c62585d18ae656a42e88a5c95ff2f0457f87a50a6a47d257fcb0b14f20bdc541806b14ee29d42b995a915fe) (ReplayFast.packedGroup 6 0x16e47c94b538ae642f2584c82916a51b0e16188290d862c245a98ac4961314d45488009155e14c45508147159a20a432285f517d22c2456b94530ae63832584cb091de61c7c6ad4be9828e2b342fa8535152228d44f18009155e14c455087f721e620a45f4907d12ca09e456b8cc514d52fa6548891d12a2339c2d39447103925962b98bcf17fe41f413e90bd068a1b9c3ef46c38586051c29a853110521e94004800517d21b0c5688ac3155a2a3c54f857312ca1a243e682df1fde28bc53449659572046492c46c397d20b0c29880090d862aac4b28c1114cd1b4655b86d1079a49d43ef4965800a09e44b24be9905230124b2cac90b7e2a72361c00505861fdc29890f30a6a00242fa86c312ca0b7c17b8be904f226e419b88bf11ee0a9464f864520e631346498a94993f028454c4c93989a16fc5434c4d8bea23b42614be9938628545318a6f14c2297c2b995a709862f3c5ff907d0fbe09f437390bc92cb17d42988535028e1b0c0d3800505861fdc879800912ca1a245f48c110562298c5308a5f14ca304e08c857324b12fa62fa81a70c8a0a4c13c89b9056223b44a188f7164e41cc55484c315152596414903c8d870014161853500761fdc29890f3105200245f486c30d2e075c4b246c3800a296452586c31dd630445224be985ee0be45228a59250229342df8a4a972720a4695896496a741344b2c1fd1de50dfe414896506fe07f24b5c68518b11fb6304947d01c6482c73187d39a062602043c2811bfe25444d4884f010e3e62261c03512a22e4a08cc7d50fda1f1475788330faa1fb43e2811909863ddc75786dd03971a5426a85350f1a1f4c0e591d28fdb130c368811927de324c3f687d512f23af4004902717d2304c8328f4b16a6261c4c68bff11d6302c5a28c4d193e3edc2b984dd2372303c5e88cdf11da085c67b804d10f625ac4799293073e226c1e9813120ae1b7c4fe84a30e61327e3ea8c1316a6261443b8be912f23af4004902709863ddc36887ed1d5e1354415852f193e15bc2ef81fd04622e347eb4c9f8faa25e475e8eaf1056304c5a9898510ee261c5ff8be90012409c36887ed29722e347eb8231196d31363f6806300ca3f5a609ceaf09863ddc34c87d512f23af4004902702324fbc36e84d510563864768878303fa1d0c4b7800d1f6e15cc26e8ec91eb60bc45708cdf25ee261c04d827717fe1f74a5c833507020cac74e82c097d31f544bc8ebd00120d448138579109925e63d884c31eee1b4408c93ef1d5e1f545708987131a26145ff8b4517862fa450486991d46409c832916d12f12fa65708985178626345a289870da204649f78be920ca304c7518978982704645f487d51e96130c7bb8eaf09aa2b844c88851131a2d144c38bff0da24fbc36e8351167e1f747db856f0af203d4297902709ce0e6412f87870e3e378c32685a707ea1594aa7843c97d30bc40d386d115c226145e18d75132221444c68b4502324fbc3f68ea31fae011c01e8351024a49125a9cf4b0f75138e3eb84fc89872d4c3ea8ebd09c6106408c84c30f8a1b449f78c930fda1ecc1ff8987131a26145dd8c99168a21dc8318fa11656504c6128e6715da240c5978455078222a25a9c4e302321f5426187c50da24fbc3f68eaf10561ecc1ff898d130a2d1443b8c1717222cac609871f103a3f5c1b78351024a0bc48cf4b2b8ca6090c32644e382321f5426187c50da24fbc64987b307fe13842718987131a26148138bff19322d145e1800920c6305c3298ebd252e39743758eff17c60d443ee82f117d1123e02e84d3091e4362261c4c31eb60bdc3d486d107fe04649f787ed1d5e1f544199229189641947a58531006a3edc0358e3f1bfa409c0a8848b165616a47eb818916a52cae2b9811927de1b446498b2b1dd2249455c8a29123a061c37390028987130c7578c9f2451130e368811927de3abc3ea90651e9631340c48187006a130c55c8a29193e32bc75e8009204e13845e088ed04f20b0c6958cb783fa0822657c3ff184a255c5a28b97135a42ac5ad4c9f90663aba261c0350da20ffc08c93ef19263abc36e86df02ba28c4585889711f225440dd8421182e097c261871f1a71313662681190faa3d2c83286d107fe4fbc3298959113e0a4c6858957172e00d488581b9093609845ad4c4d82321f547a590650da20ffc9f7865312b2227c1498d0b12ae239c4a88c4317fe0d3464987ed124a411c3c982a3054a3f2407c8cdc9827169c36887d50012364c8134bc98dce392c8648c2492f304643688c930fda3f5c7dd9295157125be96791ec91fb15e473646d1823225ba1d7c4e115cd0abe4158e1b03fa205a100c0f501f232ba08cc7d504023af408c82c520ca3d2c1d787c50f6a26344c28c0b17860abc13083730ffa090c7ba42af8f6a26144c68c99055e1fb43688fd7104f0d446df47ed8dd21b9455c46d18f6a26144c78c3b131a326423f82af1da63f5a157cbc307f6311415743af8faa0b147a5906504023af436881191d5e1b7474b867d1eb60d343f6897906e209e44198e530f0a3edc12f84db234a4d2c1d788dd02ba22f43558ab88fdb1fb4757867d0da21ebc08c8419058a209c3058cd707665422413c67d0f5e10446ab86690cda209c0d182c3182600323f6ceaf0cfa1b4436e883322850b1610086d10232106475786dd0d02)) (q (ReplayFast.packedGroup 6 0x1e944988aaf05fe0d3456687270e5228d438f850d1e2a0fd427085ab1cce24745ff88eb260e2bca44bc60b0c1a01ba446c3f51ccd063e446818f035a226a446c89b005e31320c7cacd195e2a845b9889b12ea29ac00c82c304fa1e440d5867715761a0c54883cd0d0a1914017872913c628d45578a55006a0bdc52190d708de0bb42458c15112e23e42118909121a0134446818f2019305661f8bcf1836188a5b9cacd195e2a840d5867715761a0c342889b005e17bc4f18a35155e295454888ed16e600d41e688f90dc61b8481c84230aea41ea4baccaf03561a1433b8683182a2a8244dccb719d619dc44d8a7f12ea022244dcacd19762a4465b868514aa00d4675867715762b5ca298713000e28d42f78aa128460f346748eb12116252c59d827d17b62e5c4cf8a171a661f6c50d889a99d72b5c65b867700e22aec65d8685159a514c4f18a35152229545578ad90e521c9c675899d1be23414758815507822bba675ca3513c61f644f485790aee2c62662c7a505ee29aa65dc683196f06ac657c07115b1327e71b8f8e810f0bdc043497584ae25d40178ad7159a002456c84e7157624c453582f71f1e38dc0438ac484af139c3d4901d193e0a2458982570b1e4bbc06f8ad703de0cc4498835714d5327e2c28c9e96271ea414482571625327e68f91390a62139c3d4901d00122b648de846720aa01bc8d994289627139c3d4947d203a388c06f8ccb0ad6445c00692a51625325e4178dce991319dc7864c5181360cd40164c0d8e6a1b525cfc16715b12d861a9905f21b52c263d08518937b0b8413083730e5235c24b2c83922ba42b2286c29300e22b640d68ad70a1a2abc49889752851143629c8acd157617bc29882e300e20464693899d132e37c430f83bd12ca147c04d8ddb0a1a0b0a4b2c8e3178617bc26c89b915b228d44f184d921aa16ac8c8893f0e4e2bb4771850f889e2cba286c28905c60d34149807115b22abc3ea8a3513c6026c8078e1d06de0dec1bc900b198e00346f888c3123e09ec24b82ab0a1e15bc967850d19ba249c101947d134625944288acd03560e4c394860115da049455d83c51379143e171809b069a01c456c89e3146a1f54149900f051238741b7900b11860aac0a88531155e143c28c80e31b3616ac086819119461b7490881188a1f0b8c04d834d00e22b644f18a350faa0a4c80782891c3a0dbc80588c30556254c48f8df1155e0ef4287947d12ca2b344de8601205a2b140d58c8d152126f65668abb02323ac24b2c07115b2180c3048abb158a057452a91b309d924c61a68293011224c446185311a3e161489c8965201e29549d891b31aee26f24b2c08909ce0b8c1498d1f0b0a44e404d900f05564ec4a3e815d0c062aea498c08900122b641718293146a278c3ea900b06de0a24414d1391033403c70e47a580e20b0c56c82f91fd10e8e1fb83a32b591e562d48dba8ed31a1c62c46cda20602220a6c4e728761b3422f86f70b1a15ac0a680de8b2b071c93e8786805b0a0401643619c5e0d842ca475d99122fd2368c60716c1165671781790b2a21e2315c3e10c81165671781790b46301c28b864123922d82215c1fd192e0032156c5ab1139042e2bc885a80e320a41568595193e18ac085807108561a443478829173e1e945c180090da2312c53546d184f22abc270907d103118ae08580710f4a2e0c566459590521e94038810b173e2e0c562410b8da23034038882902161cf43a98751161207f400680770c55042e6068071105210ac3ae8ef304b6042c3a187690b2a0032085c82900e21b44606810b00ee1e523aec6d1181a07f43a288290f4a01c43e7842b05f21a82368cc0d12ca00243ae81fd0e8a1d4c688893105861b446284c9f92620b0a649c0971a791d7603888290f4a324c64f875d070213242f34c9f90521e940388d111e0226ec4b280090586312c6284c9390523bca63bc90b098931465358c13189b13845574c1394aa3be45624c0d90521e945f4c817218a07f25b3d38d19764314006496590521e944b2838303fa205c4b28383070a00340fe882900e21e524b2c8291de607f49c08aba926320a41be82090b762fa2368c82900e2312a0a3cb6713aa3f140499367244901c60388147105212ae1c1838503fa3144006437fa90632c2038c37f0586051c3fb853121e614d441487a500120ab41c181fd0da2001440b871f0956390c17c87cd00e227dc498856f12ca29ac9f7827926be2b124b2ca5f04f20cdc7e044ab828e0e0c0fe88290f4a1b4440b871f000a0e140068497055a0dfc16187f70a6243cc29a8009095624c46098965151e297c2fa90ca92cb11344b287910bea17dc51889df155a294c5348035066e3e342458fa31dfe11ec7e48c0c98271b440028ac492cb50049af4931953a2a1c54c942114c209e449846d1828e0e0c1c2800d03fa20a4156837f0a6214d43d286d1251e0b0c3fb90f300122a8456b8819179e30645628a91155e28d44b28acc903323e48398ac5155e2a4456684c314a91b4624b82c30fee43cc72188191826247436893f69827514c9f782c3187e497c8c08aa48da3002447c895115ae0cf46098a8d153a02a43684c138fee2a449f783ff15762a848398b2b182631da40cc7a5251d1b0e1e68cea86ff0df40a3c8290f4a051c361837f10322e4c7798d6717d3) (q (ReplayFast.packedGroup 6 0x2ffc13c8af306e2337436e8feb2856076c07580a90c2a046469c88ff06362a7403585ed16822a6218dc27917fe337457988cd06e202a469c8c43136650ac078847f200a0e5418d8539175e26fc7f24baf86e223345ff8af30152185408c831b04f2139c8ca8cdd0ade1b747f581db01d6310c1a18697175e14c43e8851d05be396a5d7c7970daa16dc918431b84f22ffc66e8af30dba23341b88feb03b603ac0548615023223fc2b7942b18860d0c18d8baf0f2e1e6436a86d90e7245ec6b3852086371854621827905260bfc18d8f5f0a7e3b925d7c0eb0d2e20cc5d748ff8c123032054c0eb17fe33744668371285603c4579847f0dba09e4802839518860d0c3ea82e31e5a2df4152885f02a2259c37686a902323d9447f84f309ee01ac77680a891ff2ffc5798279119a0dc48028cdd08fe0e54a1580f118860b8c796885f12ce1bb47f586b3009a24dc5ff8cdd119a0dc4a1580f115e611fc13c88ed0a7e15fa075cbff15e6337423f88cd06e250ac0788279200a0e541a18c431fd6356c00f885f111633dc1718b7d025e03ac5d48b0c872b23fc51c839500e229021cacd39144223fc51c80830102310c1a1827906e20e5446c8bc31a7a359e04d8d5b85c60a9269ed1f32272289247fcc43068609e447f809b22552d0629f88ec91ff0bac5ff8b41144a310c020803d00c6019401f88ff284a09e45be90330c3237025a0cd3914422ffc1a184e70fba15bc28e9179077a0bac3dc898d193214bc7e748ff85d634e45108d3d144a41b450e918700fe01940318041007a021401f8b410bd618043018f43284e0ffc39088fe9a7b138413c88ed0bd60bac5a0cd3914422d041de83e70f76263464c8fce9a73310c8884ba98c322ea2674c3e70a5e147c291879d0ade33a43204425884a33721d0c3a11f2934ae23e847b0fbd0afe2bc8dbe82e705cc14082bf1d4a01ba688ceb715b133ae62c87e303364a12628c3351b7d3136005800c98830bac56e4be185c629c25e4c2c714b60ba456e4bc185e6296a275c32509d63d642b54a098cea2822591c21313ca43a24adc0ad180d251e2f988c584fa22ea460c84510b622046b5883e82230c94088810d1dae119c04c4683802e184465744318dca2f220c7c18f0d062f020c7c09111822a84163806b155e2b5c2b9926105860a0c462818f00d61ea417b8431218d23161638ac515761fec4d58953188e0232460c2c700d6425245ad4a90e5a0dcc91a40b38dd2251c6d24091988223141638091031e02cc0448ad7189a29aa2b1cbe119c1155e2d5895a816750a416340918f523104462868f0c0623040358089001e02441b38eb512ee02cc192898b02de22d41f286d500c2158c2ab874b0226049c61548c19882231416388c1058652b4a768fe914c62c2e2b985ab24c1230646286030f523104347947d051221f45858f390dba035484d83bd07b6034c6658c2b06f60ccc19686c7066a042478a812107ea169c71f8b23118229bc53185730d99230671f88c096472a943ed8b23133923064608d069617180c31e8b0b0c7531063478bc18a6a201a585c98b07ca0f6c65748c58d1e44ba3e4c5950da9170e79b862c8b7f46e462891b6858f2b6441982c70a62312c3e48a9714b60b1c5388ad91ca62b2c1ff8f1d0d122b042f6815d000a2b7c52089ef006a0b9c1a6855d077a347c55a85c3054609ec58589510b7d170e1ff88c518862d142dfcb2b178115766208bb4858f2a9c56c800515be20cc3e48a9714b643cc1638acb00d62ad43d485730aba29c451782f70d1237f456080bf02a217b46fc455d95b2001456f857307fe00d45208cf3121e2f3c2df8b7b17821e4459542c78f922b6441987a70cfa3a5c2e1860115e218b40d082c70aba1e8a674c6dd0fbd304e3d4947d05123a9407181f7195e473c609414785ee0a046ac81468d43201c70586a08f93490c3e44cbb850618448af806f058132de141812d03ee2c7465147c98f921a5456c4caf8daa1b6425c846898f71664a774c139d322da25bbcdb70f921a3c34182c3155e2aec5358b77182531365508aaf069a306e2b982ac96e739440354b6986560dec521c379001925d603c80750b8125ae298882f189524c617d8e9e921301e4a41489b91de0f4a286c7a70a1a48e23d2c97f1c751b36818906f1239143629993a107ce038c09e8cb0879301bc15e436b85121b32138ccaf031f00b456b81ab0f4e063c6ce818f005a2b5c138882f145d09c6535802d15ae06ac0c787a700f620bc3e682f92852167c63d402d8a1a2a84016814b94d6028451a89e3174e0d3453f808907922aba016c50d005a1f54a29836b031e201c5178aa103561e9c38f8d5904e219a4336879d03363e3c04d9137155e02242ea814a84e306ac6ac850d284600b43ea945306d62b3455d85ef031e201c17b8281154214d4548803b08220f3403c827113aa026c674436b959a2aec2f7818f05ee0a0455081ab0f4e1c7c00b860b19ae102c4b594231522275404d8b68805b063c17b850d0faa06ac3d3871f1e2a180490990f702f20fd43d283a9173618ec8149225005a0cd41b587db01122674557891f1ccd1e96286818f2846201c29a81ab0e3e3c542088c11035618042868aa10fee063c1b7908701122abc2b98d4d23e514362868a6b031e14c4403450d8a62063c0d587a70fa2) (ReplayFast.packedGroup 6 0x6ce0428a391076021451c82f3036628544c88851131a302c520808300fe02040dc818505021eb467e8396836726346058a41010a28e4041807f05d20e8c0dc818513922862042cbb1010a28d20bfc34d1f4d02161768085142a05fc642902e82ff021446e8899142a020c03f8c47037102160d3829305c20d347d388dd1132342c0428a31069a0b847d388dd11320e1c0a88f9c810b0d341708fa711ba23ec44c8063007e019401e804102823d0c03f808517521b747e38db7143a3e740a88e15077a0ffc20e414180ca018c020803d007e06cca13839504ee0b9c3358a15028228e451a8005147a0d345d48fa70f4e23740a88e84828328d43358a1505ce05fc0a08c391eca28f436e834d168105063358a1505ce0e5413b8151028228f41a68c491f4d050633581a7072a05040bf86750f3e3ce431c88310d3905fe3358a15072a00fc032804100c600f40d99427034e509462a8a3d186605040bf466b85020e5227bc3d90a310b9e1ca82e7050228521caca3509ee28e40028e97147a28541ca8e97161913de179866b09ed143633c8de70a1a1d8c7f948738e3e2f1227bc03f00ca0104031803d0366509c27b8a1510e628e46208a3d18aa319c5144c5585d205745938c551f39319e51a8f650dba21cc51c84f7142a0ba462094091479310627b8a1510e628e461cca3518670ba401f80650082018c01e9021284a05745e4487390e62ec651e8005146921ce27b81b3142a00fc032804100c600f4a1387a717510e5603f80811ca6288405080c310e62f3c1ca91b7143202245124ba9869a0b845a0d1d71f4d1e9e0328063008200f436e8fc70c02416227bc7a709ee28e23d3c7a70136237e1798c6700fe020417980c290970cd47d347a785e627cc160466b82a22f220d9ca35168206cc27bce97146906ce51a866b03663d8c51441b3942a069c30a81b30f4e28e41748f071762342a0d9cba9147a13dc09d818503660d3460588df05c23e9a0d9c15d010601fc17381b28cd7069c4c58151175228f450a84f70c12020c03f8081069a0b8461983991472237446d87a71132230c47f81b3054628640c282770cd6212c3378b691c6243c2606c6090de63032619c2e917931ed45d88f9c97532ea451a4baf8f5e19aa5d4c005168328e417784f7010601fc3dd898d181606e40c287af027513de17684f6961b0b8450a4a09843e38b227bc4f7147219f451a44f789ee069c3dd898d1816342c29fcf9d02a20a044f9853f058127ce19a87bb18663e9a29fc09b00fe020463444f78cea28d223bcadf28e63aa2219c60308650e8e0859074837f06fc2bc857710bd06fe3ee87d906a21ba442f413380c24b3c61c4029906600a2085cc43026613dc0858bc91a12310c1a18279026613dc0858bc9054a026c47f8add14b627cc5608baf02a63d440108151072a23345ff81bf08ee217c42d88a7241a23b429f87df0ae62a9c6748a970f72263464c8a092b1e0e8c9d34a09804209e47a08fc88a7f2ea48dd447797920a9404d82931a5615dc3ef84790a7e296c6748a97068354ec41d41bf98860d0c13c813309ee042c5e482a5013623fc56e8a5b13e62b0456c8baf02a22ffc55a81bf1a560d043ef857b08ee2a9c6748a972a761ee21a0c6e506822b4a29fd501154d06fe09984f7188623fc56e810b14b627cc5608ad9156a28241a18279175e054c7a8802102a20e545ff8cf7037e1f7c36e863d0bd62c320dfcbaf0042310c09988ff09ee2b740858a5b1ea20e54422888110be229c1a1827917920a940a988cd1fca359c0df410b826623fc27b8add0526069c29f8e8b0215259e1de85228a7f310c684813309ee23fc62044f7975e2ffc6e083430fba11fc46683711fd608541ca8021285603c442f896709ee2114440827911c2032a27bc2150c321acc37643418de614fa085c279072a2ebc0108bff06861f746e0847f168223b410a8c43054a13dc7f28baf17fe370410a83430fba11fc01083950682042a6b3c01f0af613dc6b3885a9ad702ac04c4baf98863e125bed2310da914fe3018eb486832ffc1a187dd0af2370423f8395119a09e429f8d6a82672ffc1a1800902660d042a9caaf23722a821a0cc4304f22ffc6b882eb1e5a0d0c3ee8341072a370423f8b7d042a01344b4885b09e63f945d785530dd935c609988ff15a935ae5a088ec975f0e545ff83431b821f742bc8bae9acf41244764baf862e11fc1ca88cd068609e45d4853f11d904ce1718bff001223fc0998dc11ab6046456786dd188609e45be81511eca2eba6adc82b1a7b1cdc5f441339a7a2ffc1a187dd1b8211fc1ca8c4304f20b9468088ed1e5a0d045b091a90266216c82491ba9a9339f40fe4ba98bfa1b9c5d44d3d97fe0d0c3ee8dc108fe002447f8395119a310c13c8d3d1a920b946808f2d054a0d0410a84f71fca14fc42d4d3d89e6002447f8d3d17fe0d0c3ee8dc108fe0e54621827905ca34047968341042a13847f24d3d89c22ac269cc9e715dd2ebe5638baf15612fa63d68be89a2343cc4764baf89c241f25d4c8cd1e821acc5d4453f8a7e4834097927a97534e9c189455398860d0c13c82e51a0246a42a948ff80e223fa5a0c21526f22ea24bec97d01522ffc1a18071156a46e455349b3896e1b5a4bec00911ff02a4163cd11058d0c6e3be897c81d72f3c8e840a9919a)))) (q (q (ReplayFast.packedGroup 6 0x7bc0fa824923961a4633e87350f09041617b87a9020a14c443a87ce820b13945d8808705061ea408292c513a904162728bb1010e04143d482b71f8a32cc3048dfc820b0a0c0824087964e298c55687cd15660b1c0438690964f1f342729027155a2acc5d88a4d155236cc593408789ca021c5544bb1955e21d4914483d86a22162348caab1d2e2aba0eac03b03a9139643a84e4882f20cc048868f0a66105a17dd14d1c150b364c5908e83b3180c1668c1283ab05dc34882fb03aa07641259173107921d64198aae8f9b1ec40a644e58f6213940a68ab289cb2abc03882c71c8629343d489d30d121f3451782df14c636dc6c98a89153238fc01a8b0d058613944ce891310ea230c6838a171f6a1f1c1df8bb089cb01c41638e3f1532298c52689d315e6337459f847f09ca26f463389550b5e20e2272c6150f52274c5568c33070e080c272817a92ab26f46338a2912aa20e2711d05713e5386eab088989c2f180478c863c9c2b12a443c4e0d87fe208a385c70b0fe1382e06980989bf3212c49241b783be07740db4c4b8a6220cc625444385160b6220bc3e70886111c2578417220e4aea6f3c7a9050607dc57a4c6398c6114a6edc3e7205a1a3c88390850071374e07185209b9f01e43a189409b1f003c6c74dc1850a18343d14dbb80de14726acc6090db5327e64f8d5901c51b6e3a486da9b3b4e946ccc7af01c606840084cd187d233426c9c7a90a622e0a6b8c05b248e088c5b84d6787ea3bf2185c68d05ea0c2a220c3830881354e26984949a8b02b4368918900c134e63ce932f01c534ae05587a29a171a2c7e84d09a1f629c267bc1a105b113ae06f84ea99d31c7c0d58cdb8f5e484a1cac17705ea0e549104cd18e0e190a666d21f1395331e23d8a36996b084c51bc0fb11f5044665a811109ce28dc233860f202e4bbc0f79439045a451a65ac111002e037458dc07505120dec2e44b0182321f6215acadd15822ef4565411181ba044458d828906f643aa088c2b50512139c08f8b010222405a15ac4e7051201dc92d811f1602405c235805d01ba0ccc3658145276239e42908d9b056a0b4a642cadb1a4e2af2088c0dd065a43ac22f8b5502220182638d07f1b461b2a634c4e71b464ec20e4c1f70391319e37386e510f1318e442890498ab27a459f887889f313e45554c499cbe2a72623cabb000a2afa620c83910f106fe5318ae314bd00f601e81be987300f469c4c33807a46ea591c03d1645230601e88c08f2b00f43ca4c05807a4f22577c03d15dd10c601e8430898700f42614965807a259257fc03d15fd2fe601e8c70836f00f40db44a9807a12a25f1c03d17c5282e01e8a0a93a300f44e84bcb807a318a250c03d09412f2601e912c878b00f41e24bb1807a3f225d4c03d1aa52e9e01e91fa973b00f45e54b53807a2d4a5b9c03d25bd2dbe01e92d696b700f488e470f807a1c3a5a0c03d198d24be01e892e93ff00f44ff49fb807a27ea59cc03d16b52c9601e90e8862f00f418b4b0f807a2c3a58cc03d1e8d2c3601e8ba68ac300f42b04b09807a46fa576c03d281d290601e8fde947b00f49cd4a39807a334251ac03d274d28c601e900a945300f48ae4a25807a4b9a510c03d1dc5287601e921493cb00f44f24a19807a2c9250ac03d217d284601e90c293e700f488249b7807a43224d3c03d134d258e01e8f0a91f700f47f243c3807a0f0a477c03d1e51237e01e8aec913300f46dd4839807a20e2442c03d17f1217601e885c80cf00f40334845807a211242fc03d10bd013601e804c90b700f442d4859807a216243cc03d19ed212e01e8efe8f4f00f466647639b32333a335ca4511fe4d1a325c4bf0b8119262c2806a8a7f1e249c1826e8a574b3c59c92d0891f146424783ec896f1b6c25b91ae88572abc20ec573154103368a680cd02250f4e31f86430f3e181c3028715014e0b021cac7071cf50e2e1f080aa81ab20cc30180d519b61e0c266917b0da50b9e1de8308855f01ac298882f16e50a861cf88ef12060f4c36f8452837319fc65a824d180906ce0fb81ef01b2033c22e806082ff01dc5b4414d955e001455841418c7e0ea45b740418af63b9a00ec03d003a2c6201eca35008228e401e8eb7142102162f783ae80231e74008408386c214841f490d710f1020641582af1c361d0c215407fa10a3f32032c0d300c1010651a8041142a0bc43dc899110a23e9c19b8a1902fe482451e406382162fb2020c281007a284417a82f100fe02043dc898f1876030c04d82bd05e227ca01fc0ab07b22c2201ec08514720bcc51a82e7147a06cc031803f00ca00f402081411e86021451c87b5132221447d3833d143205fc50a82a10102020c1cb87f906de1c84518807f131a302c0dc864b130a21dc8498e671442053451242a180c600fc032803d008205047a18085147206cc51a82e7147a1ed44c68b4521ba378c041807f181606e40c38bc9136e237c2958b170c9a309444289630bda1bb40b282a113310b9e0428a39173a021451c82e70a7e2852173c1a7010601fc14982e7130e26344c28c0b10ee06e468581b300c600fc032803d008205047a1838b2412289450c84e11cce192477a42e7810a3f4a0d9c08514720bbc3dd82e7010a28e41778a41146a06cc51e81a7131a264460588511a161c144258d4485cf28d40d992ff1479) (ReplayFast.packedGroup 6 0x291401a85ab09164984249890f132e35bc3ec83bd077e1b74644863b14ce17ac5dd8df8892716ac5e188e3184203542a48c29019106b66a08086801f063c2798071058e1ea40358089001e19dc30082c3035a569c31681a11e6e36c41de83a91e2a1c7c335916b1386297c534837110ce56cc93b84db135626c42bd86e7123e21448ce89fe835b3adc27980890586063c0078071058e09c49a384f312fa29aa0c7c7a9035a1f5427980710a6a063c53587d509e601c429a818f0926569c1618071058e09e458682e3004643e2249c0710faa13cc6db8535031e0224043857306d7253c535418f8f5230c40c741ad906626ea065c91d2061003e03586010112003a03dc0ed019101b60658c2911bd00ae12881a4801f003c6c7949719110066015807100320b0c03d8053105e00145358a91102225ac5508005005e01b426e8acd04e20b1c1b885ab100a26a417b8a2f18a62aec1e685ef182900ae00c8053005601c416382c3105e00147218fe881c33e7c524402b80320b0c19b827900a601ec0028abb15220b8c0d6917515410066029801900f60014070836b005629aa1b5c005035a2a82070c005152100ae029882d188e01c441780e100da137469886dd192e20b401586c30bde4fbc2498a5285732d7c45d86b90d7609f4157c44f08960774587407b80a61ea429a8d5f0d36001452a853500a61c043d48d5f0d361a3c417807b055e001455d8ac514d60ae41618b7722ee1b7463d42b9800a1c04535853500f62b1403882b9159a1ea46af868f157609c49f7882f0f9e0b7c62b82af00da0b1c17f8d31035a1b745508da70142250c4a68b7b16be2324a0890570d721aec1a4823b089e210a15cc5350e021ea46af869b105e01ec1578c97035a2dda029cad71b6e014a158c0d9065908be1e385f10c3d06061e785711add035649f88de80a70dac55280710b8601b426e80d51e222a5455f8adf13d600ec0298a6f05620284280890f122a24645bd8b3b10a20604564850d281617b413b827b02a20a6c14b822f030a317c327872d175108be17c87a905aa073c1b782b88393064c0e441819b520a2c0c040538502014c1178da901aa18241b58146845f0bdc54a836b154a01c42e1806d09ba03547888abf15be2b242f68c15123a2b8a029c36b154a01c42e1806d09ba03547888a95157e2b7c3d48ad1063a08bc54182890c92157456482b105ee30546378dfd13520d5c02993e31ab91576324836b154a01c42e1806d09ba03542ae82b08c9308bc541828905f24d6406a831d00e2170c0368a9506d62a9456f8ac928e6235a117c0d5063a170c1b58aa5152a01c456f90a50c9215741178ac88c930dac55280710b86035418e806d09ba3c4453789b9121e559a2e1c0d506d610e4821836b00d6157674b8ad68a1b01c41b58aa501aa2afc564806b0bda01b426e909e86d7035455f836b159217b40388ad715be27ac3d48833189626ec9148a6f291e2a5452c803503fe15741de83c10796347c03690a509c228746c58dcd11ee09ec3958421165e31da275ca2910f10dae7298ad681ab211c56b850d01aa180433b807115be1ea474b84eb06de546c5d0836b0c5a01b40d08f371b620ef41d495671e2a19c448744eb81aa20cc57882df1d2e29bc55286010cee14343d484eb01120b0c19b827921f20ef472185c289d7035474b88330a1a01c4300867715be1ea40368e430c5a068479b8db1077a0ea4ab38f15121e1c7c5e1904481ab211c0388adf01aa546c2868ac9152a2a94035820b00d9035603884eb15be429406a44eb8f5201ac68f864909ce0f845898b4d09d503565ef89ab159201c456f8e4b15a2211c03587fb15ae1c7c34480d497bf143454a891f1bbe211e6c98ad68ce31c7c338450d97be02442868ad68123211c17c80711b6e0242423c7a9108d2f7e34780710f52211c29a82f92692105c3e54bb18a66376a5a5c13d03492c9e1be8b1093ab01d41c085c8875718141d5863a850b0a146c348759146237a3e6c0a3161d1ec63d0879d199e0ffc38f8c5f0daa06145a540e58b4238bc2c7930f01ca383a39dc2e902ba2f7a348c79d0a391a0e1b888e0899710342658444884b0d3415590db0136188c1de842487fb0d3c14e899884931ee44c2898717fe2cfc26d8c21186a3b245b98af306e62fe20a6c67f0e7a06e49bd408780e201b604382c3058e2ec452684e515521ec44e9814d15663db40368a6302ba09e417089d080db2abc0368c4b153101b65578e97155636dc544806d09ca2aa4279828105ee38fc637406d8f9a021c5d884e506ce0924114806c84932ec4557810585ee1ea474b8c4b1bf9021e5d88a4d09ca2aa43e68ab3010e04145318249155e20cc51d86dd07fa0dec1bc9231001a13348c5853e87fb1f3455984e5155204145318bb1149a2abc51d86dd10660a241248e99010e1ea443a869107fa01840f7816d0d061cec8e543fd8f9a2acc1638087176229342728aa9020a298c557883314761b7412488750d222aac45a86e90dd636dc544815d13a603a442c8035142a267466e88df11f60ff41e6855c90eb0a241128fcb06da040c6654249955e20cc5d88a4d09ca2aa40828a6302ba021c3e68ab313a636dc170834d151228ec36e824906de0dec1bc9231001a13343c4825f0722285446e4249851220cc3d48e490656)) (q (ReplayFast.packedGroup 6 0x386c41d8bb31671155682681fc891f17b462f8b2b1c35043e2bb848e80373374632834d15d2006c155879304f615242a3889d01da128c087450d85023792276c4411035139617a81a4896f1c14810867502f223a2247c929133a4aca21ccc430f8d0aa615488390462264442889851786261c5ff86e70ae6274c007842b0fae15bc5e58da1105607f420b8393046e0e6220bc12319c90aa615485730afa274c63342a9939e0aa454c42f98c02303439a859484ab0d44ad041ad85e63dd2002c00503b22b1a002c1a7052600146218254800b069c0028ac5156e0a4c7af81ad24122b220d6c47f05c21eec4c38c43187e05744ed834d0dd60a8c86d82ab04f6188c07c8b5b10b62a7441f83c1035a2a32002cac50ade2adc0ae82e1034e0a4c17c90df133a105c62189870fb641ac002441782ba0b8486d922314760016563800515910be655b8335069a2b240028ac724464f3c9f741d9804a00620d6c52f035a2adc0ae82eb0f76261c61f8bff188610920d6c1ad03b23f440ea8ac483b31a2c56241d58d160f9c29784d500fe111c0ba8038835b2b14384807f8d160f9c29784d5259e01fc2c9418f95c2264442889851786261c5ff8bcf05e231cc6b7883914821f5c49f87fd09520e420b6c44b0ae2151a087ccdd132e238c49f80d5113230a49068c8a812305d47e8402d8a6235dc03887a9133622949a48416804b043c0128db715890096087818f004a01c41638091005a021c0b682c32af207520b6c091021e14c40b68029158905b6048818f004a00b40878ab705261f545288a3b158a1b740b6879d1825043e012818f012214c403882c705261ea43ea81ad106636dc3e587cf005a076416182891d4a05b43ce80e3182607dc71387610ee612dc2cd86bd021d05b63d482891d4a00b4419853128fa123c2cb859b259e37a471381ef0a3e403c199833106f60894918816c83b3021c1b881d591fe072e4d491f2835b009403882c7035a3fa4161818f01220a4c3d487d503961e7427380e3182607dc38e923d1af1072e048802500e20b1c0d68fe905861ea41448ea50faa063c2988293203651f40e582f90b4e07640ea8a91005a14741ff80871c3a0dbc4bd87fe85f301c40488531058e06b47f482c3004a1ea41448ea5203651f40e582f917ca2a44043909507fe075452a8519077a399c81a901883970b1c06f909503950be614482930faa2f94665909503aa14748a68e1d06f60034094876a83b351f43d4901b05123a9403882c7069a14c414987d50b4e072c66581d50a3a1464589914d1c3a0f8c1b7837b00c20644006864b03de1b744d941d58ade4b3c66e90eb165a265a0e5c0c501be023c043869109c215bc3f48cdc835b02442988555012214c40148071058e00940c787a915220be43e8802d010e42540d68289039636248f941cb971e021a0d6c2c32aee23fc4d4402d8b0a347c89c84e716264042012c18f012214c43d4811915e6265c5e1802d004a1d6c03882c7212a538a016c02d00e20b1c0c7811915e626744a98df1035a36dc9cf8aba835b504c6d39128805b063c08c8af3133a2adc01690e314a100b60c78eb70eb6021c03882c702322bcc4cb8bc3005a46420c7c0910a6235dc04881ad00e20b1c6c98fe905861f54149818f03b2072c27289e314aa2b344de81d506d70d344ce89ab19ba1f6c0a582a98af2319a0eac91f176213b20e5c071058e364c0168fe90586063c272834d0ade0ab20d6c0911b262b120c7c5310f52161468f84e718d2371c83f80de8123003c0358a9d0122063c0078a4b153201c41638aa11b6e38fc7408a8717762b8c1ff80351242239c4d78c99100628f20c7ceb70855052e85c88388123003c54e806b153233744ce891f01221b74550818f02962a1a0c7c8330395052e0388ae3058d024603882c719ba267448f800f00d62a6454e814b153602445718a86829726746f8800f153a273c6d38aa1149620cc34b814b1c122a1a0a5c34d133a0b8c6f88da70bda268c428861f142a34d41e0815f02ae2c5c45692d510f1051e2d585ed16f6238c50e94a909a2151c2018c62820b24f4927400f820a06b455d818f001e052c0a3808709e602241618609035a041408c85eb168e37c4887861e828f01c41638105001e052c3048146829704140c784f300e20b1c035808709ba052c48e909527ed06b6279800f0c0201ac0438071058e04143018147805a06b48c8400f801e0bdc14087a923fa01c41638147010e47cc0d6c14b1351051e0d6800f09e601ac21c8146835b003c27981ad0552021c71f800f05ee19dc1408071058e1ea42b985ab1a9a358a0d6c00f05ee13cc9cc8281031e04140ea8d148297003c5e78bff0b7d04160a587a9001e20cc7108e97020a2d2c5c2414b80ea01e49f3800e80ab1b5493e8788801f003c02a81ac801f0154043857309ba052c4199229001e063c4e18a6514be29141e6803509fa24544898c99133a3da467091b908f21bac211883d121501560a588332452003c0c784f30f5201ac044867d1e060b0c16f836b2b4e046402a89f1133a37c44618e1114ca297c226c3cd1d61052e03882c709e6052a1b5c6090e6a04ec7aa865f1f4a49745b5400f86d61a24535800f03590dae0078087089a15cc721883306d5113600780870ae613740c78071058e11340d689c314be) (q (ReplayFast.packedGroup 6 0xe840ae81a914c6023433887f90c6d0e866218bff187e109431183d1000621841d0443f810e0b1454c82db15662ac42e78aab0bda1c0434b87bb130e30fc20c89d3066a0cf41a8834f069a29dc5318689004e1b743748879009a23cc21f862307a2000c43483a0887f0a24354808715620b1416d8ab30d2e1eec4c28bc3131a2d144c385ed09aa14bc4e98151057637641608039015a118c223843f1faa0fd455a8c6116563a8c5ce446387b20f8c65d84628e03021c55886970f76261c5ff8c3f0c2a274c5568b011a0a349c3f38cb48b9f2a64162808715620a3455782db15661a5c2e78e03204e36b4579937314c513e634b808715622aa43dd8987187e2ffc4f484f88b9f2abc1628a9905b62acc34b867f09aa021c3d7828d15522ac40a687bb156a261c61f8bff13d213e439a86090276068407185cf0dba1f222e7c08715621a5c3dd898717fe27c46598a7689f3021c5588aa913a62ab44bc8b011a4e331c758442d885a17820a6c4d510560532162c08715621a5c3dd85a70f9e2abc4088ab50e020b1427c8aab0b9e2aa433f84d5010e25d43f08987130a2ffc5e189e91dba24fc53b82890f5e20b454c852f20ee20bc25d800d13020b5c671811d107a038c6b5483d80de0bf2417c7af155219fc0438ab11eaa3b0c55689791f7d20b634b80871562274c26d8815967e14222e7c697010e2ac41468a9921260fd43d78efc89f30b145578811156a25d43f087cf0b4e19244c28bc31dba392c63f8a77127e2ab414484f9034e3f2c40a8aa90d161bcc2e748158b4e1c044088ab50c9226145e18c7f127e13e476e8a770f9e1f847258aad162220e43fd898718862ffc61f82c50d2e274c6c889e918aa2e7454c83510a5e1f742b7867114c60574212467181c613dc2b844f9910a24dc03388b309f2298c1628aaf149a1a643808697010e2ac44088ab50b4e274c3dd8987131a26144c88bff168a2f0c4288edd14ee0e5455489e904ca43845f144f9949a0b143808697010e2ac44088ab50b4e274c1a68249153214bc1698aa90c9219c44c28aad1786392a169c7bb1b7e261c4c88bff1b2221444f4857f04ca0952162c7010d2e021c5588811156a169c4e98a890f72261c4c6898518862d145e18877127e411c1698a63069a0b1455584f907fe31fc3c786531096473470d42c58e02021c558869715121ee44c38bff05a6298c5798aaf0f9e20545268e0319b60b12169c811156a169c0438ab10d2e2a243dc8985178621dc4c68b450fc20b4c71d8a4d102b021c5588811156a169c55787010d2e1ee44c28bc30f5e19143fd893f0ffe263464c8c0b130e2ffc3e78035200228f444c888507ea22444b98efd1e661cbc55483891a4d0b4e544904713a62aac27c83ff18fe1e3c329818510960b4c17a8a4c8e03021c55882f115661c044c28bc3155e204455a85a71dba482453b4811955e20ac2dd81fd0b721f843e785a7010e2ac402b87ad1f3634f45598a770d2e0cf40c78a63249629344088a991c7e1ee48498999130a0fd436e811910ee3bf40d984f890230cf434b808715622ab455787cf13a613cc3dd8dbf130e263c5ff8c3b13e21b7423f86e7023206cc47d8ed31511200e0fa860318f11fa640a8c1c8b9f1e142e787868fc31f841c187e88f171354345878a8fd31f8403c811f0b811f861b785a703fa1a5c0438ab118462ad23e7c7cf156a07f43a28aae8f9f1c7c2d387fb135630d432447738f5e33e23b5c20914ed118ea508cae83671354345878280cb07d40f781b3001a116423180648ec31eb45b344e3806a0ffc59c872d1ee61ff2117c69713a605940aa84e3045e2c8a3adc6e910b11d4e4d58c350e03021c3dd8ab08d87064c169469b8bda3a8c5f14697810e0bc4558468f9f52500a344c7e7146d19c634986031c81186641287ad16ba370c447881b0ea607f2036c33704f2237446d88c3119a0a94186949b047e03b4036418f955e0bfc0438ab105ca1eec53b898702162acc30c85a7031e197a335c8ad04c9197e0438ab105ca29dc13c8337130e310c152899110a226145e188cd156a3db41c88393293603cc7d691e28c3329dc4c3810b156626145e18edd1afe2ad20c7c7ad23e23e0c2204165810e2ac45578999042a274c42c890b10f2332436e87b9131a32643ea84db02ca197c30a86df0c32409c7878131164a2c5c3358aab0e6a1264544867f09aa1e0c415818f156919ae4c28877131a2d145c8840308aa22a20b2c21510be222c6198165026217f497b465f810e2ac44e98999042a187442f8c331116059409885fd1e1d193e2bd82e517de1ee423e87e1130d138e30e84e28c93021c5708ab08b272b2c0048aaa8a131ee44c28c2115fa31020f4c28f03d10a363d786010b26142414687a28b2719e430083e70b260a041458f388b271ebc30085090f45071e0e381fa8a131e8432785090cf2421432485930a660bf22c9c3e716f24b3c29145098f4219e43008c6b210a1e641f38b79196219246e892390a12164c327898b01c6366c807810d0662331417e459387ce1d942c9464fa5a60f9c5bc86791962066c0d08dd10c97038c6c2464987ce038c0b88cb08b871b6436a9345097248aa2dfc7350f0d165607185190a3a0f8c8a680608ae3038c6dd437780ce0dda2aec8771bd62dec03389710e660ffc32988bb026e) (ReplayFast.packedGroup 6 0x8415544f985862a0227bc2c715b9112e227844b161d138e7178226896f1b6436a84b916d1118e172914e887f35cc57d443d85020b645118e8e8107148404183e90c72450220bc611147d0fce23e8b188743063409a80031a25063e44c80a1031d08161b891e3071e30a442c82051ff50d16345878686831b4431894708673226c46f42db8f1e186c02c42c58c0a18aa154c6e7068a2662072c5a301c90a2e57c87e5262d092608180128487437458b422f8f5e05961458cf6814704744ea408d83de38b2043cecd014618745d34057810e2ac404684f3058a2abc02b869702ca2ad441587ad010234f453b8aad067a136c3248987131a26144c8899917fe2d1443b8851181e08bc1c9836f103a0aa439e8aab0bea2e42117caaf00ae021c0468649130e2ffc2798165156a1eb40408a77181e20ac2b782c5082d05960b28aad00ae02344e98649130e26145ff8bc3035b31cc5e5834f20b905960438ab119b22abc0d68aa90de6180c02b8697010e023455889d302ca2fdc1248a6282cb2abc02b8087011a2cfc0d68aa9045e2aac37986030d2e2ac44e98a4d0f6a261c4c6898513222f3c6058c99178621446ba84db04922bf46398509069e098c1fe84e302ca2a240dd868b01823d4c31d422f8de6180c3d787350cea380c77e82f909a6449a0d6caaf00ae1a5c0438ab1011a274c3dc8987131a26145e78bff18162d145e18b3f09b6010416d8ab513d231546398a4117c620b45e587ff0ffa2aac1218aad0952380c52681ad045d0b6e0438ab1155e015c34b87b9130e2ffc30a82c510561eb404081f314ee0b4e08c89f083e71eb40f9881a845f021c5588a4d1512015c5578697011a1ee44c38bcf09b601045ff8b3f130a2f0c4c68c0b187e0b4c0a68ab513d220b411781b485a7015c1a68697010e2ac404689d30f723b244cc89870afa15ec3758c3f188621e48d48d8d1e9a3c3c5ad86cf00b1015e559869700ad063e8cb850082c70f1c5774057810e2abc558883100ae1ee40b18a632412197a0b1d2ff155d0236162869702c62ad40468a63031e29dc557882b0411023655786490d2e058c55a882b058a1dac4c78c3b130e2ffc34b8163156a4bfc1698aa9156620ac0468a89058a274c19e8c0f13e20b6c36e847f06de207432d873717ee2ab452686e71da623ea169c08715622acc34b8163156a20ac16289d30c2a1eec4c38bff05a629dc19e8c0f13e20b6c813836f2af90b4e34b8163156a20ac1628208856f487c1f4864102e20adc6e941a98c02542433d8d9882c71d4c5578a9905a62aa40d48a4d0616298c0438ab1031e29dc9048ab3069a023454489d30f723b244cc8987131a264416d847f18863264428837302c624bc47d857f10720a7410a8933188a0aac47880c11cdd058e1a68047024a02747358a2b04f622bc443816283532abc1698aa9010e2ac40468a891532069c0d48a630f7a261c4c2898f17fe2f0c61d834115660ce41a88ed30fb90d0690484b71cfe3db45558f9915590ce60438ab1011a2a243da89851786263464c898717fe0b4c4e983390fba1f641a780350682216c02688f1121a434c737434188f211f41a04339810e2ac40468a890f6a261c5ff89d306721f6c1a78a37180a11ec1a043398f6a2634605847f11f6098c10a8ed48353021c558808d15120b4c55489d3031e1eec53b8987131a30d49048bff18162acc66e8af314621b7423f8373035223ec0ac82631da906a61a6808715621eec4c88851131a2d144c38c4313a6095407c83f30556146c3c8815103523d945558ba90ca50b4e21e808715620e845558697011a2a243da898d168a26145e18a1f0bda397419c8335107222b446f890705a6326460584e286730e845558aaf010e2ac434b808d15121ed44c68b45130a2f0c50f85ed1cba261c6c88bff13d22644428833914ee185427c82891532274c21f87dd0fb615bc16d88fb0dba0dbc07482551c920cb419588df1072097c0f78065120e22b403082d309a6069c24a86a307ba1e1c06c9230887f021c55886970f6a26345a28985178617b472e898717fe27a44e9835117c510f619c8a770742185427c8289153218243d78de501c607dc0d0843d066a2da473186da887b0ce453b808715620e8434b87b5130e2ffc14489d30fba33f416d43a1867229dc5599209155d0ce60468a89010e2ac454c89d30d2e1eec4c38985132230fc5e18851074210f419a833d06722acc21f887907962abc7b38e7f0dba3ac4556443f90ce28a45568e7f155d10f61b887bb130a2f0c6178867132221444c388cd187e0e448f18239107222b421e843f10f208346fa82052652188221fc2390096099221ec7bb130a2f0c617898d1932302c4c38c3f09c6098c51c88590bde34da1d0c69706e20cee19d812507250b6e4c3899105b62ffc4288df50fb50b6e4c3944f17fe483c47d408d811a2aba11bc27b1c35089e07184f70b2902463498090811b173c5558a99011a2aa434583e706122ab42fa84d50a5e10f41fa82c50d2e021c55887bb131a2d143268c250e3e2ad4415878b0366089c4b7408d858a2a6416d8ab30d2e021c55885cf155614bc20c89d30bda1eec4c3898d130a26445ff8b4517862144380843f0fb636fc37586e90ade23ec8f6944f01ea09544158237156a3a8c7b683711132019c47888b31456)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cf41288e71022207040d286011b7219041d680968383001c144837d0f5a0b740488e5715f6094473881fb00be016c10d825902220b5c16f81d903360bd40e08643036e2b5438f81e507ce0c7a12cc28906fa1eb416e82b10382460c3ce860518e200343a18b0509621e1a048c28906fa1eb416e8091028a094419085c881231eb4144837d05ae0b741488091045a1c6424882591302066c16382c319610966003800905120df43d68291066620840e28103002a023c04b8091045a1c642489419066a0b5c16f81d90a4209c2048c09104b20b1e3d6828906fa0b7432e81a3036d0966003829105120df43d6809103820ccc081833505ae0b7c16e81d90012208435281c5002a069404b807904b2414c58285c7144e0bda048c29105120df41998103066a1eb416b82df05ba076416383d703360bd41b681b70e3e0b34048831f800e2b5416887b8859b002417b42c7800e0a44144837d0666040c19a87ad05ae0b7c16e81d900120b1c1668821038a005491590530586023c58285c70b9618f4348827184e22b5217bc27104ad0b36144837d0f5a0b5c4c08601058618f2163c37d05121eb4004807700f207140d287510c021df458242c385660b32158c7ad034a1cf477e8675160a12ec96592f085231eb404042718f76261c5ff855284af001c56a42498c0a0eb432041e58f72261c5ff80090856367a0ecc7ad01022b5a0e2c32b04920cca0dfc2890561019636a80650da506de0fe881e82a707f472640db910a25ca05bc82b0bc902a60fa8379195501c639e8be880d713f427f809f16b500b648e8ce680532a445718ac4804b002402b401b8d7606dc35c40199792237a007c6e90dd626ac4d488fb123e23340788c4f19cd001e00c800f00e20b1c00d82c3000e0dc401680a914c2009400c800f00e20b1c0358a9d00ae00a429a813f150d00a600c800f00522a82054c02d03b2006400d82c300e20b1c05488db0d0a0cf41b882e30722097c06d83ef1ad100b600c800f000e006c1618a4b005a298403882c70152236c1b8833d05c20e4c13c89cf016e2d02016c019001e001c0a940259d2e2a82003c02d189614c43d4802d106626ec3e580191ca6009403882c700360b0cad38a6706e2001c4f88191133a169c48f81c5037d001e00d82c300e20b1c00c802d1ca600941b88a670f5220cc4dd8a5f0a621f2c36e800700ae04fe1ff862a805b00b4298801b0f5204fc74d893104ae006c1618071058e14c43d4802d027e2f3474d805706e218e209fc02d03ca1efc09f41e58c6600b603882c7003650a400d82c300e20b1c1b881e5005a14c43d48c7d0cee45f4793862b00ad095e273908d0b0a404468f41e5805a14c403882c700361a84a14402d8a62006c1618071058e1ea414889b50fa20dc401687ff0b4e071484a402d803201c4163802d052226d400d82c314aa2aec562945d116a17b44f1833d06e214c413889ab135226c44a98bff119a2144693946713e22ff412b8aaf08fe15bc01e867113fe229c095872b03ca1934188840114690a4617b827180e20b1c00d9428827f00640128a6a805b0a340164111827e4872029c87503c500be66b89e1097e12cc2f0401b8036014c0178585162500be029802f0512006c13882f7105209c417b8053003604441bc800d0522403c89c42918b0a445a138c053005e006c3d48271254214cc3e886950e26001a138c01b00a60a243d484e70f461ea42988d1f1e5e1f420f4c05b02063daa029c07100a600620e4c61103d1060e308818303d1022631b94e280a7015c00d80530112394c55d801b0faa394c29880db058e1ea414686770c02360c4038d99052209c431681a303420b2479b83e1039214742b7855714d50726807831f229a072431e431f9ce2156c19741c993160c7c1974089803614c43d4802501122e0c535801b0a6235dc3d48b8300ae0b1c17b8c7d0c5207245c281850b564fea0e4c01b05121ea431a8de715ea170c0ce4089803600940298a6518962aea029c6150036014c0448e5314aa327c5358a3b00361b743f681188113014c163861500ae07640448a6b14ce291421a8db7116a16ac52f81bf07fe3724490817b99322ce2044c7d500a60b1c00d828905ee312c562909501122b348b394e281130bdc30a82c700360a243d490c70f3a038c6f38443182206142e1813d06de4b3438e8f310575014e00d8531058e015c3d491b301b600a40ec909514d613848349119259e0a24752857102d2072200dc61d00a6003c00d817b011229820bdc01b0f52186c21e4089804a014a00dc61d00a61ea4044801b0c62003c30d8a4b0c12168c74b8735017219f453092730cd205ec13783871dee2a6c95c86d30dba28ea00dc61d00a6003c00d837d17262a8200dc61b0c3a014c007801b14c2054e3248aa08037022402b861b0c3a014c71f82c7001e3a0400d8a9f15421874029800f0f5220cc4dd8a870112015c02985790aee186c0078a4b139e2554579899d132e230c48f8bc31842411c51280d48037003c1638a9f1496273c3d48aa1106626ec54382ed0c9229844de8cdd133a265c48f8bc311c63084823801b02a62bba324c7a91d2e10f617b843c8c733c9c315463190fa4072315c97b23e5186e30d861d8faa006230dceb70b45173e85c80d48b47014c0078aa08b2b061499b451b803e) (ReplayFast.packedGroup 6 0x9ac33687870a8a18ea0c5c5f5109e13440c583a0907b181c70f4053847a014a41ac60507c218ea419c6010cf64ee21a0c68d068120be176830b07ad20b65dd88389053139ca844823864a3612410ca411f310d060bb8bf70682190a40fc0df00ad20460719313027b04f40b582fd05b1203600484f88de301344b486f090130b1403748078d4e0bda3f6c4490ac91f864718ff08fa301d4088817e8f9f0d6c9138c1d01620af416082f51ae51f3646f89030bde2d6468983a518490b5614491eb06f2068c17e82d48d9b28a43fe46838aca548402b46739eb2381cae08566839723ac0e5454b8e4e1ca4356854b018e3102330c2790d0513a647584e9089e151a32cc403078e1b32274c8eb11da429c13e8a34895f20ac79e44ab90a227fa04bc7ad012e12ac2208751271912ae04b82cd904a1552139d33d029d025e04b84ab0aa9025e13987bf012e203427483850706110400486dd0f5a00941668d85262a196425786730cc22b5a339c2530cea3ea46e746618dba0a0412b86610f66261c5ff8bfd0ae62a84071819d02e24cf4996466187660a0416481a10cc2038c0498b9b07d6510415e46599b0a0a043398669030a066c1648efd0cb23f140a886a504ae19763d985dd930e2ffc20e8bfc812f09cc04b84e98c020b364159452812f1efc139882b1af6068c0fe8d7b0342514c6c280e3030a38ec00486dd0f5a0a0440f87510cba199c9158b9b0c7a0eb40a88039012e0b5c09082df0bb6177422286a504ae0b343dd87d7120109ce3d687bf050209cc27447cb863e424c55244e98dba18243a386d509d21eb4140925703fa054c0068b05096a398c95f90b50ce6087c16482ba8f8b01c438447bf8e1229ac038c82b00e115563d5855510351c263848d5b14d51c263848a650f8a1efc6bf8a6a8f8b29ac90480088f7f29a41618a6f05e2569ca2d470994ce0b0c4e180250c2a29ac6ad8a690f7e29746bf8a6f05e2569c3e28a6100fe297c3dd8dbf130e26344c885770af22ffc64c8b4510a227c4373831710b223c448581d5098a39bc00e82358bea08d49db41d58bea1c8c5db407f83aa01fc3848d0a8f8b29bcad382c3004a33648dc47bf94d648245358d5b012107ce6a481f28f530d3c42c47a58f4a1eca349c63b0c821a4c4c547a58ae633d23c5c7b905851df626e911b23711dae13c90ce8ec307d4324417385ea05ca3a9c79325250be633a82f88c331e446a7442f80be10ba032c41700c9020e64080828b830df430c43df80b60f7a29cc5390b81169629c85a4802714e400940158a720052073c53901cd15ae29c887c88db14e423644698a7211a202bc56b00ad15962b280568acf159c02b4737aab6015a06fc0df00ad07b60f6805688c3118402b458d8b1a015a2c8c59100ad034606880568abf157c02b40d781ae015a06ec0dd00ad163e2c7805688b7116c02b45b78b6e015a2d9c5b300ad162e2c580568b13162402b45878b0e015a2c2c58500ad1196232805688af115c02b446788ce015a22fc45f00ad0c96192805689cf139c02b4719803e2302389c57319711c0628d892e85f31bcc17c46ff802e385a245c4dd09151b6e0118ba68d9f3a9c20946c98f5a4a1a0f4c1e909f11a9e2708e0c8cb31ebc32c46a58d920c7a351c4e110450b3e167831e8d43110482941338a5e04ca1b0c68d2305020e1b0808282db13740b6469f85e62c8234bc01f0f990e5634583948d2b02ac58142a188fa0a82348c00115dd1a263048c2a8d0b18348f243c580460f1233ec02316b519de0108b248a23017c288466580463bea30cd2090c31132e33f84ca8cbf1a1c3d240118f320042324c28916d118e639f8f3a8c6b1ebc93946338e7e2fc2318c68712fd18b633c8af68c5314bc72c428f8c0e36ba072c28f01c910ce37f84328c3b20943b0419d8c0e0672143c287070d094e30082528c370bc419745458752151208bc11726e915a62b480568adb15b402b42e594de0b9418f4007800e3f6a15ac0070569170e0038c848b47001c61c4571800e407a2adc007186d155e0038ce48aa7001c5d14095800e025229bc007212114d600389448a67001c3e24531800e503225dc007101112c600393e8887b001caee442b800e4c6a200c00714090bf600382fc87df001c41a43d7800e295a1c3c00713cd0cbe0038ace863f001c56d42f7800e2a4a163c00715450b0e0038a6c8563001c3524271800e2b1a12cc0071579094600386a683f7001c34f41e994f638a453c41c58806071486e41e581c601bc2b88eab0a3d07660038adb15062afc7828a58820b041433441c596561cc20e0c0c710f106de00385368103001c5498aa324b22af2004c09106fa0a243d68009010201d416e8e4504a2068c19583331926040c00a4149a7de1eec4c3895d0d76294c55c922314d1028e0038adb159e214c55e408181220df414487ad00120b74040819b032617241488821192607a400a40818f5a0a241be82dd01021e8c0a481a50cca06da040c7ad05120df416e8009014606940a281c50666020441040a38f5a0a241be82d705be024400489810b92038c04b81c103f60cac19a8103002a028c582873d28a6095c4cc8ad683830df44c087ad05120b5c16f80910012015c02d801501462c1439e945315ae2a8412b8573004d02461be82890f5a0b740488e5715f6)) (q (ReplayFast.packedGroup 6 0xea442b432783ce14cc2d286010cea1b7431c831f0f5e3bf439e84f7084e0b1c35786dd0032079c29986750b4a180431c80cd1f5205d418f84bd00ea044403b88571c0e109c16383d705860b840a886490aca0c9c27c44278c021ebc41a8d2a819b169436e81e70a66180433a8639097a006442b842700fe42c46cc80610752049c6aa80cc884f1b740f385330c0219d42d286390d5a1cf442b86b309ee01dc3d780190d6a1e842cb866723c2520c21384e9063617822cbc2c703ce14cc33a831f1aaa165c19246b58dba079c29986010cea169442b87af07521f8c3378d851ba10ea63d783a91a551ace36e81e70a66180433a85a50c72134c03081270d5a1db426a873d09ee12f418f87af00321bfc06682c70aae1abe2cb85b6819b20d406646ad8c0219d431c807500ee2154137878709aa227231ccd4710aa18d400684cd16621e1a2d2c1e710da14ca25ec1e70a661b7425e8f6489d31ebc8e244bd83ce14cc36e8229097a13a442b44bd8dba079c2998229097a0b1c18f80750222070c1498d8502e2025c19284f70b2f15cc2d241c380ee0d9c1b682890a62070a29fc2b305ad13a633a86010f5e351c42a8efd0c6a32b4a41840f26c112f633a86010f5e01fc41a8d991a55086e16e82d703360bf20f3c6dd003234b20e0d3750bc9006636e856f003213340f388310b32162471682c709ba070439f821b0c721e2412c857105ee09b41eb9131111d07060f385890b320b1c716832f038213dc2b78271000e16ac2fa8203070e089490484f8844b13741b88805135223ac0b684e883cf006426686dd0a66079c10dc0790e7e180433a8cdb0f0e35c413741e7838214cc27b8019065e09c4003821b0baa079c112853f0b0908961978019038214cc13884f7000e086c2ea81e7044a0bda1e9c5ab1dd108961c3832f0032125c0e084f7063e1b9c3728271058e171c4a980071919079e19782710bea070427b8007063e1b9437385330032133424b856f070e1b7403f868b058e156c2e3891303ce161c44586b50ade05e41ab83d31d2a0ef404d950483cf15bc2ad82c70d16125c03c81e709ba22f4112839504de1e1c25e936e844b0c7c27b95b3058612ec66e827b124e267c1b9896100a6168c22786c0843717d418f86e50dce13dc266849700f215bc1c386dd0b2e0b1c2ad82890b8e254c60b82f70d1606cc74684bd0436079c1569403072a12ea10dc68b0ade222c768821b044a3f2c0b0833106de0f6c06f89270c0e3ea425d45c7933a26ac41045c589ba17d44898953117a2d4c09b884e8b2f161403f853f85ee13b627091910b563fd20e0c019099a01e436e8025105635fc0fe87430a663cf43c48783036619d4346853f00be079c11182c5082611b426040198dba00642e385c503821664967853300fe0bdc2cb84ed251607f2276c5a709d9165e33a8f6f1ec913b627b832f04e209760038fec8383006427687af038235fc0fe873d0a66068c8c641c1865e00642d3825d09da0b1c26d85c50b8e15bc1c386dd09ee169471681c1040609642b886e10b2e482427c837104fa13a448e89a9100a1c7c39487270f06168c33f86aba08e0bda2d2c32f058e1ab418f425d8ade0972276c0190b8a171c2d3856f09da097601285891116097427b44ed865e09c42fa82c709b6169c1c386dd005a13dc29c800702861e0c46b82f70d1614cc12c86e10dc6482427c837109d249ba016c32f0bea0b1c26d85a7070e1b746bf800903fa14cc18f84f90e8a1b9c37281b309d200b417b4019803213dc41587ad09d9107e4628b1683cf017c02d85a48033107c00c81c1063e0b1c2b7832f0d5a161c44581e719ba303c161828109f205e42988e95016243aa0f3c32f063e1ab412e85af0fee136c4ce89971226079c27c855b0d56001c4dc86010cea3ea416141e7870e0a2429890eb01ba003411881e710721924633921f1efe0b0a12ec31f0fee498427c82890a6243ac06e800d03ce09a432483350aa61c7c12e80068d5b136c1c385ab24c207841a88c6710f6196c4d488eb1915196e49f896483c316ac15681e10fb9152e2d5834d19ba0ab40f0c7e1132d070630a82c709b615bc19783870faa35fc41885891c5a167c27b820309f216ac1b892ff05860cdc13c81e10b2e05b4359892d11a60c3200cc41f058e136c2b7832f070e14cc12c85711afe162437086e309ee16ac90484f906e213a44d488050d5e1ca4393854b125a234c00c8311145207022cbc8bd125215242a380c50d5a49c41b78371275613e220fc56f0dba16142cc859b0b2e4b3c299807f065e229417b831f083e13dc2d587fb135626a448f8bff15c6337413882c302f23d9220fc82b0412110427c889b0cb61cf41b0827107ae17d41ff80350986305c085895705862e5c0bc8f91083d229638f889d000e13dc220889a913b1ebc42b94831df9226e415881c911f4bfc161488b8b0e162c0304445888a12f4916408f802a023a443c4cd0b66179243ec0dd0b6e21d619687a10acd21862d985e08de3162460146b599e60b0a068c0d10ad10ec61d8902a8d63169c2b341e189ba1bc42ba80c703c2233c49483150d6a15320f0c4dd1f0e22f42fe86b30d6228d40f0476b858613e416384db0ed5214e1de8856908f15b42b3848517f5210e19285648e831ebc0cd8f22833319ec30087410332) (q (ReplayFast.packedGroup 6 0x16c137402d894a309200cc0cd023e044400c82c7005a13dc4158558822f1a341358784805b09c403f82f70b4e097419740198032045c27b401989e6044406686dd003234b418f8271004a20ac2b9802c822f136c36e8019019a34b418f81110b4e0cbc37286e704e20e1c0038f1b048e392c4d48bff167e0c5c1c3884f21ba3eba088c0cd065e1b7400c8111023e34b418f86e50dce09c408b882b09ee001c0a181df09f20a240de81e7058d06f627c807f05ee0ffc0de822283cf13dc18f86e50dce09c42fa8387048e079c121cc1705ed079e18f84f707ae077c27c86e50dce09c42fa838709aa1a2c12183f5080610140b085c7077a0f6c48981e71f3226a45ff8b3f062e20fc26d812b038615cc27e41e789f213dc18f86e50dce0e1c1b98a411072265c6338bc303ce464409581c284870e1c138831f0dce1b9427b82470cae061c12193da848f2d144a989ad2156171a121c4f706e6136c18f86e70bea0e1c0f3882d18cd079e27b831f0afa0d4459f82ad0aa6267c2d789610aca014c7dc41df84e217d41c38867135626a44a98bff182e0bdc03f82c71efa2cfc13e824318cd050e27b831f070e1b740ef807f058e136c0f384f90ab60dc40a1857d1dda100c5e38c6683cf1a341ca84bb1836159441e83ab0385077e18f82f707fe050c27c868d063e20f40ef84bb03ce20d41d582c7183615920f3c2f709da070a0efc68d107a439418589110c0a0b1c19a8c1b0385050e43389ab1352254c0858657058606146048bdc822f033419786dd0032044408f8d2d063e1b94373811703ce13e40a181e109ed06ce176803507fe13842fa81de82870cbc13885f50fee001c43389ab1352254c08582c31222305c17b84d50d1606cc2f294030286016c09441e7822e34b418f832f04e2002427b800703ce0bdc1ff8289044717d432693db0d4625441b7895d065614142b241e789ee001c03f84d50d1606cc16385e50f1a050c1278ca70252003402d84b9280615a41ca84bb1835045e6968271022e13e400484f7000e079c1ff82f709aa06cc2f2814326e9079e18f81bd065d070e06f8566837b13e42fa83870c9a4f6c4a88b4512a60dcc4ae89ad215646442e388df0aca159c16388a30892040c36081e30256037c22d88d50589045e696832f04e217d417f8367037a0b1c03f830b05ee0f5c1ff882f006a070c01284e1022e207438f81df982e372c4ab89590b522e5c44f8a3d03be3dcc12341178882045c26680b683c31eb440d8be90e8611020e1c4f706e24f6a0decd2d05fe0d9c19782710bea13cc26d81c30852069427b82f7000e0ffc0de935e83870a043cb86070aae4dd408b807523c2139478441bd84e210a427b800706e238d20d2cbf709aa1a2c347414595c60bda08fc0cd0a660064138832f023e4bfc36e88310fe20cd490485f505860b1c05082e30ed5047e29981158dba4432088c0190dba34b4299832f0dba0064696831f0dca1b9c066816f09ee001c08f8111034a0452088c6dd003205bc1978d2d063e1b9437380cd09ee001c3ce82710bea044431e868b05ee051427394d92321051617b8497070e0b1c19185c682231b7400c80cd065e34b418f86e70dca01e40b784f7000e13641388111028a038c19282c70ae6152c2ad82ad0b5646441618335135247644758daa828b05440b784f70bea0e1c0b5817107ae0b0c4de8145058e01fc27382f729ae0daa0a2c497070e171c46187c6823f1b7400c816f065e34b418f86e50dce033427b800704e2051408a84cd092e05bc696831f09ee1e742fa8387023e17940de82f700fe1a2c0d982c70c7612e465385c7077a15a44898eb2837b17d41c386a707fe305c27393db12a20b1c5ff8a40823f169c25f87fb036626aca6b82f6822b05bc27b87a10f320334138832f023e04520a2c16f09ee06f4138411f8b4e003408f859505b90456066816f09ee001c19787a10f3209c42fa8019070e1b7408a8831063e1b9c37281a5001a1d7c0f381c30d161a3417b83d71d7613e40f082c3137a051419982dd01ba0614654836a83c31e843ce832f03c2051608882492a62051436541e185ee13dc1c3817f06660cd415b80dd058e46e42e2899c83870c7c0b784f70f421e643ce832f0bea18f408881e109f21f44114853f038507863ce88671d7626a417b810b09aa078416141e782de13dc3ce836f0a621ff427c89a91d76042c17b82c309aa1a2c0f0cbf71f5225020d2c16f09ee09c42fa81a506f2093412d84f91d760bdc26a8344834b20c418f816f09ee09c42fa838703c2069417b41e18f421e6426a868b03c21e1c12582dc83c31e843cc9168822b03340b784f7000e09c400c832f0dba1fac18f86e70dca04540dec1bd05ee135434593ad036506f62fa8387034b305c5a28953135a464485584e70b8e0b1a08ac16f09ee001c19782710bea00343af81b305ee04541b792e4822b05bc3f5831f09ee001c3d087990f3a09c419781bd0d1a0b740c28b4b034a213c320814512a22d145ff89ad10ce13e40bf8333066a045406e91b90bc6141c16341bd8f421e643ce8d970c7a088c13781bd05b905be3cc882b216e49942208b34819b0cbc36e81e70a660c7c30086750b4a033402f8fa902ea05bc25d832709b2038c1928857058e0eb42b981e107d6053427b432783ce14cc36e83270c02) (ReplayFast.packedGroup 6 0x22658f859906c616ec81f401580621ecc4c288771786261c00a817f0b8900560188015091a139c044448d8f6626145e184ed08da2f82044c599006227dc2e584b90a95005601887b3130a21dc5e189870b32022400a87f306c605fe5358ad90b56464473384e1127e2aec5488deb07ee4334348408989ce038c53580e523e616ac1b78981011103960728ad2802b38e41448599006200541b187e5261e203c2468521201e366c58d92af0bca14e403c85c906de0a2a00ac289002a017c2488521201e366c8d140158512018411083310c9205fc80792d1002a093a307d0551bd21b62303c4d521b217a408490a2897b4c3c14484bd21de1fca271d00f0c0e04341ae8d9b09c5181e81f8ca300b6138a2e2c59909ce146493f900f04a112e62b2900f097116ee273824d01ae41542d2d38f0acd1686273810d0206163e12885208a97139c2b38251271d0d8e2738599261e120c5a8910120a2015a041d00f0acd00c6018836301051396098867686c71eb414090d70b420d8c412833f091a436488985e50b72163a041d2ff09ca020a282cd19107d1396018835b08b7280456c4083806214142a587bd130a2f0c145808287730fec2d48e64851747cc56c4083a1ae16841ad84e701060a2c341845b00de0ee4a26428ba1ae16841ad84e708be1a0c041c4e70b4214842728491267d00c62cc8083207e02b43f986f50dba39a468e80310a0a152c297927f0a460a2c1de81511576165e5dc86268b2b1af432484c91db217820f5ce631ab1020e6b08031010607aa128c0571eb2159a0f5c5990a5e0944338851d0a464c941f192ff1aa1020e01885050a961664297808303d64bfc276c7bd130a2f0c243c46d15b10946640926a83d7139c34186730a31020e01885990a5e19c414080ad1806482404184ed007207ac38b8491091a18a422381fb081a1f4a0f5c1eb1c1e05fc3248ca700261324430422b8f261532018c599006239a43f986f50dba40fc056850505020b0415e815105ea094411580170c2236745628a2d157500c66b08030823b1ef44c38c3f2a9500c697f8ad9006214142a587f301064bfc3de898517860da423684ed023a09446cc846088db16acabb411d8fe6020c97f8369050204748e0852100de0ee4230c1ab23210ee63d78dc0848f121c236411d802e439c00a80751ce205fa018c5050a961fcc04192ff0f7a26145e1898712ba0da436e87ef0502139c018811d238214849c7868300de159c2438bad00ee11aa08ec2470aca015c08e8ddc848f11241dc87a30f5e4fbc0d58e550d72545a018c4e70fe6020c97f83690fde13b41288031238214849c7806f0aca2d5c84092271aaa091a018c4e70fe6020c97f83690fde005c873824f0c92283411085650b9600c2127c461049d020e4ad80828b1f16ec35044ed85020bd47308dd902d20af41f5827f0fa2005427645599d4a37cc160455784a23c5c0be454b85e2141229fc79901c6110e0c984428a0b4bfc12b44ed815a139c2c7835b0e361bc43f783eb00c2121c1ee938f0ac906a60038ccf04e103961498be1158217bc27b84d90f76261c47682930b3a30fc4ae8bff0d52038c27480e50352296c276922283530a4c2ce80e301ca2b042f781a902a21884276c6dd0fd620c456c41a981c6064c56087570f421e643ce814f03b606a418c82dc89d33af45798ade835317bc27380e3025627bc07287f30dba1afc22580e9187a2b620b2c7af0352038c17e81648907139c272900f00ae159c241938e89cb139c28e85210b96120c2b244bf8c8205446a144bd8e2e0184717851d021a1fca157c6a900320e1c35c82af0d750b8616384dd0d5200641c388b9117a258449486bb003615d43d3422586e2201411289a903ba257420441298d5215bc2cc84bd04e20b84094867f090904a635482e109ca1aa41708571097e13e4716870d0406166416385890ade20c43c1871f070e04a2272c5990ade135424242e1897e13e425e82710b12166416384dd1c5a1c342b78387204220cc0a8817907ae0b0c13c82e106e20cdc2d582a3118623ba25fce2d0e1a20c469044bda4121c842fa85890b320b1c71682030ade0e1c09484f88203163c273903f1cd2040425cd0550a4112264228934845b1fac3f7822d0aca159c5a88b14890b006419782f704b20b1c04a919b0899109e242846c880b005c7658b6d00ba11a20e8c6bf0d761c9c22841cf839e074434c803a87d70a0499a806e87931e7c308860f07910eb622f86d88757035c1d48ecb01bd0ea6233860f0da50dae3068dd6868b12241f5432783ea1d3c36a416b82d606540e44323ab0a482c00683250b6e1592190c46507be482c12e426b8c121d2413542c58b4e1592156c2ad0da50ade36980b9055b117c030428f89ce20d441e81c284d71194369425d91160c9412dc465049f16cc2b2424d81ae015a125c58509ce289a111c2f10445091e1b78e5484470b8c16141e789c24c8a0efc0091505006600c8256837b0f9426784950892116c0de81db0d261b043ce860712c2070c4d68c1e837b0a2419980dd01be00341479552828718043f1867b290618ea094c5ab0449047e3d7860103424f5c00b80ab1cc654242b585890ad21fcc190930f029e131c85d41118b12210a066c56f22c2162205bc82b00ee01e42668743016e1e243c181290d1a)))) (q (q (ReplayFast.packedGroup 6 0x1ffc56285a70222119c8408d57038504465b6811084e7180c37d83210b12087c191845f261d099e55d8a9113c6320c7fe87e7041a2c6206dc0db0e5d00be0178acc843f16243f9402f805e087c128c45b15b2095c3d99115130a16ac5e187fd1caa1c7c3008cdb0f5e0944a1483251ac909463d78017034244d48438980843f00bc00a87d504ae2b645488aa115761ecc1e685ef130e261461f8bc304a2349437180ff9542278c12b846d284612c47668560805f095c56c8015005e087c13380ff0f6606ac16842678f6626144c38c43179e29ac5508b8b05e22f0c43b8a910516099c63991910b560dcc67480d5208e226452a81651e6a0b2208fcc070fca035c43a40ff843e00543d7880b064a034c37f811f0fa5034e4058325051216242cf8c070fca035c02ec32d1a0616cc7318568805f095c56c821f005e06ac3d9898517860d6c72a836f185a464402e86f0805f1ecc10f802f04e5033e1df8690805f261c5e780151542202c2b5802f1c5a03340bc91de805f202c3d7860105060d6c6018c0721ce034c06780ff20120ecc0db802e84e700543d9898517860d6c2c486f10e22301c06b827f183a0a141b791150ffa06dc2d3871f2592355c25a8568843f00543ea82570f66261c4c68bcf168a09cc1ad821f27de2a8456c9413056a05448e1809b019a300c1b481f8856b320c548427384ae1ecc4c38a6b05e22b644c28bc318862f3c55d827315422e2c26e82b50f2206042d58c7301aa118c164cf7910b10ad67878a9119060a7c8d5427394d60bc413985ef159909ce3d98987188630fc1288a911542320c1e68021042a12c426d847f010e1582128cffd1541087e00a87b3130e26145e78bc3043e15bc7168589096202fc55080cd01364aac5cc421f802a1ebc1b4835b0fe60a0c3e781f9057a470c21782f50592155a0fcc1070162439a0e1c3250385070638f83f5015d05fe06286b082cb09ec41f413d8f76261443b8ae2825742045b6412194421c9c35c411591d643342878a20821b43344f94101874a2882073c0d70659039612082b48113117c02b807987560374918403184a2146200ac0310b3200546bf8d610b824a0c6f6861d104a2d7471580610e2e04340848079192a038c3d0879d1c561eb45df8507027a18fc767842b04e501e629083e10c5e02ac59b403f8b56137a00ac01500f200fc382910c810b16ac7394079906216642978606807f00c400a92091cfe00fc273807909ee0b0c27c85710cc101e600a8e7f007e139c071812b09b200c4178807901ca29c203cc7b9130a21dc5e18c2101ce16ac81b893f0d2100fe0188015241239fc2cc803f09ee0b0c27c857104f20cdc1b8808911c2148482a8078807f00c400a92091cfe0bc401f83bd20aa01e40738ac10b3a021456940e78f7226145e18987187e00549048e7f0b561ffc9e39517022a3ac2041c5ab1a1101e690485990062015c851910d02061c341b2403f802a1664290859921463814886401584ae005403c803101c6139c3cc80e709d9005603c80e309ce166400a852f007e00c456c879901ce1eec4c28bc30b5618dc3cc80e70106408a073c2df08863b82041c7990f3a068416c82fd0d0e1d041bc898080f3166400a852f006249fc03c808309f213dc1618279066e0dc4044c2c30136403c17182a5117e2f0c8f986b10ffd020e018801500f214bc93f809b02fe039c93f8031201e16642b385a7193a55da03cc5990a5e49fc935851907c6138c80784bc802b095c03c84e7002a040427387a10f3200c40b288110df6020a03cc0790112040656c80e795c226145e1846c81132b844c28bc30202005407386030b3201e465e808908ce4e947348335006229c45f08a970b3a164c65293af07fe2e1c4c683bd2b5d040600a80e70c06166403c8cbd0062120c73486fb2aee169c2b3810300c2087c36a871f08b61ff2073c079002a00c40808ad901ce116c72a41018b3200c430093a507c2455c29085a1201e152c3f74079802a202c2cc803100f2020c37d8e6906ba4c3c1af83e920e2048429040838106039ea0f89aa8107118456c4079919616641b18e690fe6152c02ec0d7180d016e56c81ab005332748c840158f6626145e18029002a121c27340158052005401887b3130a2f0c2cc808300b638ac02e852125a2116400b8de920aa2684572899303f21f9403c807509ae14e40e0405d806200a402d8e2b021a26241f6810080b7005401480830f6626145e18599165240fc02e805b091a026c290851d25a2176c00b811301ce01d40fc84591341123600a8029010600c43d98985178611b40bfca7117c22772080c0290b3200c40bf8a7117c216740808a8482ff00a400a80830f66261443b8bc3130e47cc733817f2b560ffcabc417f9786379430493a504ee0e6c27091f30b56308447693c7127e17cc3484101866e4eba041c599006204040bf8e2b06ca2be410f87eb0c1e14849c7808282ff0434081852120aa015a080c5991652022482a81010b49022634185650b961472014c01500621ecc4c28bc3131a2d144c38c3f011200a43ce80e303ee05fc1af8b1d08b31c7c8c88ad882ff07dc724864906de07ac8f98a9715821ec456540298062005404487b3130a343456c88770051048658f85990bb617642e587f3261e403c28a8ccb27821164006837b0241) (ReplayFast.packedGroup 6 0x1ca4514889911be20fc5e483c707223b34758821110f100fe0148087011a4824322803f03363b8496d93c706e2045452e419b8f5e066c17892db06de545c9e385ef1e9e4bda01fc015007e29d20e9c3cd0931043653a89cd14950236904811f011a4bfc770858910621fac85186dd066a04349e3837103f22972086c1d303f2043453c41f983f217bc1f88a5283f3488c94092f683a7299453489c314ba136c0fc411f83361a042c488310fd6047c26a87650ef62154336860b03a5023697f8831002a2a6c53a8a61066e3c4c76e8f6124ce169c525871f0d02023208ac37309ba045421e85ab130a308406d8de2822b17bc08a815d0f76488c4c386e30dc230fc6218d8d0c460f1c34b86da822b0dcc26e89bf0b561ee44c38985178631cc08a80d485170a243b942878b6e2df213fc5ab07a6201417b871f09aa1a643c142738dea1cd430482730da9087e97f86f5106248243018b950fd609cc715821f1c5909ce418805114120ca2128ce2b0e15087e11491c70db2154423441bd9062162402840558c121cd437a8831001602e471687f1261e134c741868100a9063e38288310cea180434e8856826f2a7c2f78a9a823f20c42c487ef0fd630f408488870bca16dc6504111a41200a2069c0dd0b6e159a046c589045a1e641b58324810f4bfc014402f889e168a014c25705e2095c56c808d01a6023401480870df600bc00a8589043e03fc19a90d7154229fc22d8a6b021b1ee405dcf13130e1ffc4338c43119a269a046c029010e180c37d802f04e6023443980ba81a72e94236408780520944014802f0f7226145e18877010e16ac8c88e6729c61c7c1fa86791b89021e56680290b3e00bc2c480870eaa06ac56294e31caa17d42d3836f023e300c10f835d261e133c1f281bd08ae1252043c0d3010d03fe26783e501fd02ee30186fb24921b547168693100239a2043c21f100225da02dc39701760e4a014cad904ae00a40438abb0052016c08887b3130a2f0c00a8aa10f66261c4c282870d5255dc2d585af09b629fc56289470e5a17b446f890313e62cbc1e388b7021a281a088c029193a044422d91f28223016c01785890c12191438f86a914fe116c3d98edd147226442d3823910a203bc53582810f5e1da452a8de505de0c941cb8d570342048c5d78401085904362398454805300a412b40ff88be1252073c137031900a602d801513c62a8455d9423005229ac17887b9130e26145e180e72322044456285ed0d6e35d408640e795761ee44c288771bd62f0c4c38bcf13c6433407f8ac50e5a063a014c05b04fe00a41ad85890de2039c81f86c701ae476213fc01528462aec550827f00b5039e1ad82830b121bc481f870301ae039c4e58e790b66003213fc7b3130a21dc6f58bc3130e23ac5e78c3f06b6278c35480ff158a1cb42f688df120609fc36e8af90c3e2d3c07483cf14aa260c42c427f85fe09fc37840ff8d52191408880db06e60a2a02dc05b15b1021e48d8a7e80b7095c16f80151542016c3ea8acd1576116c37186e1159a2aec2f78a7f13c6136c3d991151e1e26142d7827d1786219c04380fe85bf016c00a89e3159a2a8455d942314fe116c0fcc5ef0f6644547878987130a16bc13e8c3f1786187c4338087878e1ca4577405b95b2016c3ea801503f2006453582f1154200643dc8987179e30644c28bc31886136c5668abb0dc61b848668aff010e0a6e43c8561047f16ac32d41f983f2095a10ec3c702ca22620fcc9e3159a2a8455d853514d617bc0d382f10f724bdc4c38991179e310c4288d0701420f1c36d834902ca0a6c50c88b125a9016e12b821d03f2016c37841f9843a005471c86dd06b62aec56281f91459087610e8c030de238b412b8ad9002a08fc1b78c1d01622e6211fc5ab2229087612b821d15b107e60a881f92385087600a9373043a0dbc9138d730fd1087636e801513c62b345508abb0bde4dcc52a87b31a7e0bbc4c389851322056c61f8bcf1786214469287fd22b613aa046c28306b6300c04684b6805f00bc12b4011864a068400841118c12162411f821d0b6e16cc9248111001a0d7c06b82d18512272a017c02f15b10b264a38b2e856b059497b421d8e961d2410e82ad8b6e003213fc18116dd099e0f68566847f1624304821d2492039a10ec74b0e92003406e856908be1b1498841bf86f606fa088caf90559039e2c4811108be119c98780610386035c651402f805e00540738a7f08b608fc37d86030f66261c4c28c431786219c38f86d50da6525c8038151043a34047168a6b22820a2c22f423f85e2005401780e714fe116c5488aa10f6626145e18c2f10ce26444288987119a2f3c61f8abb079a1aa43ea94230516456c5f791ab0b12099c04d87910bda036c11c823f072e0e4418a8123066a0314089903e81cf0054017827f06de0dcc14482f11cea1edc4c6898519322f0c43b82b501ce464413940e785122a445508abb079a2a843ea9423233a2fbc8c88ecd10ba24d42c0846f261e039c03042b586de0a2473a8e2d15421c7c3fc82b50df6180c7348c030da60cd45359497014212fa15aca910d522aec6768ee901b509fe00a802f05e209fc3db8273130a2f0c145427f85e22a843d9898517861ff438f899110a226145e18987179e30fc5488abb079a1aa43ea828b22b62fbc2c482670bda)) (q (ReplayFast.packedGroup 6 0x13c70182f10f72261c6218bff179e015432880e1158243cc1a6821081c30bc43dc898717fe2f3c6218e0300aa194417e86a9000230d40df80e1149e2bcc3e3864f02b230ca0dfc7350c121ebc761840b01560b5c1b78b7280ab005402a8abe809f005439a86091c060bc43dc8001132221444c38bff130a1ebc5378a6514e229849298a45009e27a459f8c7315fa142433f8ec3148208c409d840b13fe1a240d08335037e569a0b3c01505e2087c0b3821d03f72a941a6853682cf059c0fd421d85e21ee44c38bff0442005417887b9130e2ffc1128001132221444c28bc318862f3c568831d29ba35b4ab38c7311da02841a483cf043a0a6c1b9915a844b005455f822182322bca02ac015291e0154ab3421f802a0bc43dc8001130a2f0c4c38bff14de29945348a7114c206d64f4819b98e62f2a070c0152086300477087b3000226145e1898d1816261c5ff8bcf03360384868804102ba21e461081b51071013e00a87b3131a32644c38bff179e30fc8218a6514c2297c522804f17a63d241fa83f71f6227943b741fb802a2b7c5608a5b15a605745a441c195ce31d413d867c8337309c0ae847482db1c9c6f1411f89ba4c8a08ed3ef15cd04262978446820f0ec4126409385d62982047ca7914ea33c4539404f948a480452f40298b562a845e292db2126091425380da8037047455d40158036005412b401b9afe00a200ac0150052013c3df88250036167c68d827922ca1f0a00ac029009e1efc412801b0b3e2d7468d8279011e0bc43fb8015153a2a7c8799322811f04240144059853e0162035c69705b60a9a00dc029009e1efc012801500d60b1c2e0861d16ba13e438f8019065e15c413c84dd070e3df445d895f121e066c00d406b85e21ee4014804f0f7e2d742e08d1b04f204249f787f7002a34444c3404f850200a400a882525fe23440b681091e3e013c71692c7020e489430980930851013e014810925fe23440358015070e0b1c12c816d065e0cfc36e82710b8213e4012861d0e3e047c17b804f03f615c44128f1f0f5a137424f8491099e058404783f51d21013e01488d102da4bfc4128f1f0212187419f87ad037a384c3ac84c9011e38b40278e92837b1eb42dc81fd0882492a0b6c8250f8101ae01488d100d504a676381770492024a039c28105ea01ca088cd5b154101ae01488250f8201aa047c5df22261792035c029067e1b7497f8825002a3c7c0478d1b0c3a01ac55d41098c3a0b343a8844080d71c7c55087b3130e26140128bcf171613744a38acd0bde0ae4023857500d5023e19f8825004a0d6c14187ef1c5a0884762922723b20e04009808e80f713745e7807a81cb27cc61240cd8e3e359a043c5ef0dc6021a03dc8eb09fe01ec853408782b6188201fc6e3041a188200fc023003e00844d289c280530054014803f09ee0b1c043810904b209cc08892ff058613e413c837104e217b437a88311efa136c4d58ef51df224741eb827f0379021e01f84f700520054163811109f2021c1388007019a16ac072411f89ba17d41e68cd30c3e15d415c894281cb137419785f506e200641c3822524e220142ba827d1352257415740cd865e001c094801925fe0b0c13c82710bea0dc47be84db119e257c938949b0d72169c06284490ad1021e01f811109f20cbc06680e5007e0cdc13c8015058e137427b8371005204a441885ab010e0964382902110ae1fc411483bd0d5a1c7c17088050bfa17ec4d589a9122623344758501061a05b40ee8696810f09e427b83710bde021c8a9927103820f5a072c03f111e00a2066c03f09f200fc014883109ee0cbc09490af04b215c497f82c3002a0b1c08f84db27da0f5a043c5ef27d9015605086da807f00fc01492ff14e22f8400a8aa70f72261c6218111150a1674472405186ee0914072403f805200fc043920900aa042497f86a90f66261c4c28991188623345e18851037a087c6ba90b911be228c0288371010609e419b8f711a01014626e8bcf25fe20c453c8a5d00a243340c080cc843f55e453d8a6714721ff411c80ee842302843878d42810f00a4139803e80ab042497f86a9002a29841788a9b00aa31243dd8987130a264462188cd178621449048a7506e209e419b8d011dea3b74a4d820d010d015600a810915364bfc53080551c06422453a41098dea20c410f8108810f0c3415281570a8603b4119403f802a00fc553802910620844382810909ba48245428ad3010e1674538833705be2b2c2fa904e85bf00fc014821124122a140438a71066e16745f08015154e20c4382810909ba215c1de89168423005401f8aa700522b4c560811125fe0842128cef11a4a13742f7822d0c46140427e80f90bde27942258403115508b61e3867d107e28d42ba8795214d084654285ef13de2f842ce8a710f72261c61f8c4311da363469287571ef63d3443c418f8cfa2bac311408582ba13742f787b92512261c13d8c3f179e1d5c311819b0cf900fe0148831007e1c14084818f24120212084c5890fd500fe0888109007e021664e808483f34a5c8c8419b89ba15d499840cd8ade38b406684fd04060f1c34b4109822200fc3d980291062162497f8251130a2f0c73985a7045a0c9469690a3002e30f408181090ad2221c2354115806a4182046c7b9130a251c5e18c2f0ffa26444288987187e) (q (ReplayFast.packedGroup 6 0x4643548a4f13ae1eec4c3898d13222ffc6218c0b10a223f4a2c8cdd0aee30cc14e815904c606ec06082aa803f0054055804f003e2b7c52d8a3b002a2b7c52d87bb130e2ffc86889ef187e461447e885b188605741a6842523520a8c3118165078214bc54b401f8156007ca048015003e02ac52c948f059e1eec2cb878f0f2217bc2f985f1130e0ef439d88eb146603b402c80c881db11ec238829480b300543dd8985131a302c52c804f041e06ec019801515ae191408480591529032600a80f713d62c3a00fc0ab01da1ba437587bb130e30d461f8bff188623ac08588fd003e216443c887b14620dcc46f85ad1bc6128c06484e10a9d03b600a80ab009e13cc4f58ad714b2523c3dd81d9130e26344c882ff187e23ac6058851045603cc076422b809211f423f84730c461e3c2f985f110fe4a4a079c0150f5e296436e86e31bea4034568836f030a182439a8fb1245e24aa076c0150f7626145e1899110a2261c4758c43187e27ac1398299069646a46be82a30c4603b4079879304f608ac1c98549073e0dcc2d68aee853300544f58b19052f08fc43c4273802a27ac13f8272852b16ac2a341098cfe1354084427f81f203ec15542738912160a119c1db0c9102ae00a8a6b14e229944e18a6f0f76261c4c28c3f17fe25744f480ab034e380c5348cc102322c046828d270fce03ec43c86771992000c098812f1176074429e86be815700543dd898717fe30fc4c28a7114ca270c537804f09e602ac01387db2b4e08cc273821f0bd65422119c01501f629bc4f489c30aee21641194249978608fc02c4233978613842d58c2101a902ae00a8a6f14ca1eec4c28a6b009e1b7408c86df0e6a08cc27383a901563792119ca6b14e21914114805914bd08a639a86090f5e088626a867f0f91087e07d86210fce084c47d405990ee2f0c27091f32322467412280da809f01640278256842315c410488ba80b301640278aa080b3013c02c8aba81c315cc76440a1802a2b5a02cc0a101c20bc402c40e1802a013c56b40a1809e29aa035cd0d064a39240fb81eb1a0501663dc8987179e310c5ff90d100d630fc00f805880d71e4403540598f72261c6c6805880d71e3c2f985f1008201aa02ac015063e3f74312404f80aa096402782c70586038413885ed014200546ad8209004a137418f909d236d082600a827910190386027805504e20b1c161825901c2082426d8015063e0b1c2f688bb117e265c16180a1213e12ec82087da841309c400a829505320a5c13d87930bda0b1c18f8bd9041219f43758fdd1611082600a879305320c7c2be84ff1226267432840e180aa013c16382c301c20962059c57b0165063e1a9815f2245038600a84db09ee09c42f6831f070e2eec07089511352287c41c818f1efa22ec4ce894321a219446d28878831f17b41c3827b13e6168c24783c702ba2f546834183984a213c7cc824113e5038661f8bcf17fe363447690d10ca2063a049c7b3131a32644c390cd009a21e44868b17098a0f041fc841a80ab0154530804f1892024c54d8a9d03062a9c6ad80e0839b27cc2474183802a2a944e787b3130e26344c28bff168a2f0c8688ea303061e4c04e8be28307005455289cf010902761aa8fe31b7d02163d9898d168a26145e18a1f1d46261c5ff90d1188643344f98be3091e0574174809c80ab015404287bf004a13740c185731d41060e00a802509ba3c449ef408580aa0214012857309ba3a843df4085802a01540c18d5b15a2135402793ef004a137441587bf0f7202144c28d2f137207f41048a82830700541724055809e073402a8ac10306084210ec0d71c4e01e2108c015157e2a2c3d9898d168a261c55b89d709b60ffc5dd8fa10f66261c5e784db142e0ffc4c68b4518862ffc60082eb27be0efc58b869110f22d845954183809e073402a8ac1002a106455f8ab7030617dc2fc84db05d64f7c57e86648307005426d8abf1e1e09ec3d9898510ee261c0858a79131a2d145e78c01156e2eec17580a11d424f7c57e91b70ade19941cd839d206e437459586530b4e4f74a1281851c36070c10181a7030501560e6804f002a084456f89ef00a9084610887b3130e30fc293805585d61ecc4c38bff21a22f3c6008d8d00b21e3c3c8804100aa185a02cc7b3130e2ffc8688c3f1802369443c8f4d1e1e19f402c8d22842300544f594dd15920bac2f687b915ce261c4c68985179e2d145e1956709a20f1c0b28d75113107360278a6514e2073453341fb9a46493410a84e4839b005453789c324a61ecc5dd8987131a26145e78bff168a2f0c7a48be30dd6073451641bf84d60ea420880ab1aae06fa0e0c7af0e6a182433f8ec30276102c0d080ab037f0c946f24085802a2afc4f58a59291e1ee404291492512261c37086e304f630fc5e78c4315fe188c2b084fb01f635f2027c071009d059e4ca80de81c300540fd405590f21ee44c38c43179e02844e28f4d0a0218640e0404f802a013c1c3831f04b20b0c16384f7069a2c3417180a109f2015436e80191c061cd468683d7082e35f419288c717b646da02ac0a105c60d345798a03133a09ec48988c319e6341c1a4857d0cf9013e00a82f10f72261c61a8c3f17fe310c00081671c060bf4027805515362a9c5529079069a27a457981bf013a0a8c3748a8704f6141442d405582ce) (ReplayFast.packedGroup 6 0x5452c4113802a2a0a057ce4b266e26a411d9582803f1bac3ad4005800a2aec002801f1ab602ba00fc015003e001455b8a65157e013c5608113252e4fbc55c8119044a267c4cb896117861ae40fc8e4b0892139c2c282c48227044c5f6418b89ce16142b24113802a1aa40028abf1582007c55b8a65009e13cc3dc804797fe3374579847f021623ac4c28bc310ee42ac6ba88df1206241c49186ed008e2dbc2bf40c18f6a378c01389870a76352a054c8ed172207140b240858b1a1bdc044407988ca15b2002c01f009e001401287bf00f202143dd8987187e2ffc6218527015223f4868803d15e6224c374885b031a0d340ae8bb5084a0a8c297816507822a42054c0850141027600a8279150607cc0044085803e00143df80791ab6021408c87bf004a2fb42f68c3f17fe2dd46fb9032810b001400f87bf00f2356c2f6802509c201943da4079958a00545648d5b0225001600f8079000a29ac56c8ac50f76261c61f85270bda02a404e8793010902a63dd898717fe43444c28bc3131a2d1434d4005802a01e4002801f009e03043dd8987187e2ffc293818b14e2042c2748cdd150a15bc0e684e7043a034c2b392310b6602a400641cd8f76261c5ff8af30dd217b461f8093034e23f401e885b112606363dd898d168a261c2f684e1219a23b40b284031c522cac0c6418b834e05263dd8985178626345a289870bda30fc5ff80931322214407bc5ed1d46287c34d806706a222cc21b8dbe8183007c03c8acb17da007c533834d13b6013c2798bff0216349c8688af319ba29ec56186dd0dd215bc06084e711f6034c10e808901d248c42b382b700c216cc3cf8a4321d5030600f8a6717fe0d3469387bb01922612049c6eb0fb6084c310407d8f6a26145e1898d168a261c03e8347057d01f65ff8a1b0d3501e600a801f159217b456f8005034e1eec4c68985168a2f0c50f8079002a1aa43dd8987188630fc53789eb012617b43dd8985178626345a28ea3143e01f2049c0150bda27ac13d8157138a118c1518b750c4603dc1f9407d8f7626345a281cc80f300545648adf0f7626145e1898d168a261c4f5947315a211dc6f18a1112063a8c44c889112ba46440c589f2800b01e4060801f009e13cc3dd8987130a30fc5ff8c4310ee149c86880051596296c0ae9185069a337421282a304fe14bc3c988fb152e2e340494005818201e400f87bb130e2ffc61f8527132221444c28bc3131a2d1400285ed1d46287c5ff90d100fa05746f0869a80fb2ffc8688cdd17c620e43358254800b29440028cdc80f30524060801f009e29ac21a8a6700fa01e20a5c7b5130a2f0c0a58879041f0d4415f407994ba29c43da898d168a26145e18ea3148a261c61f8fff13862f8c0748351289e389c6df836f0ade15e414484e700f20224875806080fb0bfc060801f14ce291453887b5130e30fc7ff899110a226145e18d9117fe270c02784f32b52569c041837100fa23ea0efc3ff167105663c989f3110a237c7338905165e11541d341498182007c02784f302b205220ecc8790896228413a415982324fbc3dd9223130e26fc4fd8a528293046400f8a7114ce29a4522929f0f6a2ef46f18149130e26140c48187187e2ffc4ae8bc313061f6c5b287fd06061282060c015003e2b242f68adf14b21eec1678987131a26144c88c3f1886302c5a28bc310a2056400a86a915922964a478bb508fa17b47518a1f14de22144b486ef04c60a741a480c10375056600a8ac915be287c4f594731c4611da057c7bf17da2ffc11240ab84f22faa032c0150155007e057801f0f7e1eec4c38bff02162bcc36e81191ab618243a38a7f064e1b54032815306322cf2057c015003e1efc0128ad71ab60c7427087b9015726144dc81de803f005405789ef15822b6456f801f0156013c27985850f76261c61f8bff021627ec8688a8515a6056470186dd14b61f6c0ec8026815f02bc00a8ad701560d34027801f09ce16143dd898717fe042c3ed946714fe1b7406980ed84d63132057c0ed015602bc701811382325022057c0ab003e03b40d3804b0063013c273858501a6351c0578e030d0214bc26a907709ce16140698d470f5e0dac06f8030809700544f58a832a3609e419b8f1310ce3b74617806d01de0e4c11c84a9115a0994023804b23623f9c10240af8d021ebc42a80af06d6182c840881e81db005400f80ab009e03b455f8abb2812005455f81190dba293c2c28159074629e2076c015003e02ac02784f301da2b5c4f18a550f7605741a68a3b130e36fc37586e9188609fc47d40ed803e02ac0768113281107668c28a368227013c27386dd0232182439a83a90f5e34aa076c015009e161427380ab14b2523c3dd81d9130e03b41678a330b2e1e4418e8335077a1cec0ac809b1c4e148c06b80f3822617342b340ed8156005436e87bb130e30fca47804f0f5e03b407941598e6a09ac1d4800b082e0ab40e140f3802a07641448015152a523c52c82fd0eb903b600a87af01da0ef431185eb063a1cd411040ed8072042202cc735037d007e055801f00b22aec3dc898717fe380c1124059803e2e7c3dd80590156261c4c28bff15e61b7c06dc64501932f0c27085ab2322308449f80da80b3007c3dd8985002a2f0c8f9836f0516546a00fc0ab003e293c02c801526a62afa02cc015157e))))) (q (q (q (ReplayFast.packedGroup 6 0x16dc030836f09de070a016c0bb01ca00b44e18a6104d6299c92987b9130e26144c88bcf17fe2f0c4288f491aea1424101834f111626643738df514d20dbc10e8123047100b6072802f019e00b44ed822b15862a741a6822795fa1ee44cc8987130a30d43738bff18e629045b9402d805a0a2c13282750f7217d44c6898525ee2d145e18286805b185414c87b9130e26344c28c35179e2ffc6218b45178630643288af319ba11fc1138fbd1c9600b42e34299939e2a7c3dc828f869a261c4c6898517fe310c5a28bc315e633747de847f11f603e4152828784f6060a113cc33042308543e340cf817600bc30186f3043a0c84876800d019e276c11587b91d9230d42b78b7301a60dbc091cb550649033e01780bb01ca048c13282e10f722eec4c3898d130a2f3c64c8b45178635d4442890d0422084c0ff8fa121061314067841a842300bc37986030d1648cc14c41238de60c8430190ed001a16dc3548615044e0a1c3dc898713222f3c5ff8851183219440db82111d922bcc2b7857b1866405409183fc850f185435482270d1608443dc4227808e1ee2108c987179e0b9c68340bb817608065388a8509ee018c11240bb81ca02ec16182c709f207e61398387161902ee07281f904d6099408982950f720cdc05d41f9ab4e07e44e18a6114ce297492983710f72513c4cc898513222f0c42883751bea14220fcc0632b4e507453d89c714ea057e57e87b9177626644c38c3515da085421c40f39bea3e6461940e5805e01fc072827309ee09c417b84bb01e60c541978019000e17d43ed94d7133903ce139802f00fe0bdc13882c309f207e408588f91352219c00383ff01e60842072c02f00fe13cc0728acb044a27bc5388a97069a36fc3dd8987131a26445ff810b168a21445798a8508fe0c54569823503aa1b9c47d8377289d0396017807f02be1eec4c68b45062a045c0728a6714be4a7c6468a68822f08ac109829f191a09d2072c31500fe045c3dd898f1876261c5ff84f30c2a00040728a8d158629447de8cdd15e611fc10088fa81cb26345a29129044e06240c380e5008f011c4c34227931a2d144c3884f008d045e2c284e701a61ee44c28bc3062a045c38a80d70b42159c2d982d10019045e346858509ce034c1478227106a169c2d980df0ff600342a5871f022d057e017807f09e618543dd8987130a26445ff88cd178621440af89c304d62974ad395a90fb60dc48cf847f289e08de102839082bf264442889851786263464c898718860a1c0af86a9046d0a1e115821302260a5402581ff06ea03bc8558d01036228f211bc9870216011c53d40f38d1a161427386030de60c24113883507d20d848a681ed01e61472113c68d10790846379860307ae01fc17b858509ce40641de85210c82403c4c582870acd077e0318a84831f42ac0ef415f930e26340858b4514f629cc7d98c8d14f905767de824902af319c9208878824315cc26e8d9481b31ebc06e8b1b002e211a04ccc0d13163d8a018c59100c100be0178071000a00bc6ad8031009f002427c4031800a09cc161810b12a209640178d5b0ae20b14138803107ae12ec1978209004a013c04c82f703aa13841ff908b1a762cac1e081570b4502666ad82c510560094139869909aa14bc70c81fd0bbe13842b78211132e1f7a018cd5b041200940ae84e11a7500be002825701321914002838704e6096416184f702be13e4027802f07ae057451d86dd00321b7c3048735062a1b4c114908105ee3ec40c280c9112a3752017c005009e0e1c1398259058613dc25d815f09f202642798e0300320cbc2b88af3224627ec4cf899702ae26a44b088e3006216ac2709191127e1c9c01781208133001427b838704e6096416184bb02be063c13885ed09f2013c18a85ab09c2036404c83d702ba28ec45a945d0dd20aac2bc801f0b9e26ac4a9819189a2237a04cc005009e0e1c13982590586057c27c818f062a13842d582710bda069c18c809881b313e427b82730ade4b3c3ee82e30df207bc4cb871f0e561cb436b88e30892288204cc1a7000a013c1c3827304b20b0c25d815f09f2063c18a84e10b560a2413885ed01b2026411b40d995e606444ce836f1be20c144b3861e81330c5414486dd044e01dc1bd83050a460f641f184692416038c06c8098844f1a6426a86dd2462105c3c3826d044d0aae3ee8ae9133a265c13d88c323de238c50582aa863314bc11bcbbb05ee0ffc6e689251b161cb411b431589ce161411c418f800a09c413984bb058609641c3804f09e600641978007031e448c4fd8b630146055c46d8951135208d418a423981a6087412d8cfe82bf09e4085837111b626a43ff91a50ffa2744254823902ba057c33543158942392a00ac0150d490c3600a87ca8013005400440a3802a028a048c01501210c1600a88188607005438e42eb802a170a0ffc01503fd0ba600a847685cb00542ad42e3802a154a170c01529b90b7e00a831c85b7005476d42cf802a3a62166c01512750b1600a8532857f00545cd42b7802a35b2157c01525790a7e00a9472853b0054182429b802a514a14cc0152acd0a5600a951a851700544f5427f802a0fba13ac01515a109ce00a831e84d700545374265802a2a92115c0151591089600a8ade8427005454a41f9802a0d9a0f9c01506d9073600a8abe831b) (ReplayFast.packedGroup 6 0x8d464684e10ab900b6031802c80cb009413a822b09c217d4032408387fe03aa036c4e1252a1572008c12100da0044017808305fe0a2407782fd020a049c11284f703be29c2093c7af09c2049c13982c305ee0f5c16380351b6a15cc2458493132d049e8fe92da820b0a2433a87af0c0202a41bd82d681df0a243d786750c0233aa066d191019a399a054cd4701dd020e0908011010626ac61a87b90209020e1008083028602a40934143852a47ca093c4f905863fbc163412180da1ebc0908289024e0dec10d4127805e01b430087af02420b5433a828d1b320a248588d47001a2ebc77e84cd0342103c6b882fb00c10486017806d051a19d46cc87af21621804090836118b21f8c2cd871f0e7e351c0a19483024e1e8c36e89c10a4232c413b85a7013605440b289ab1a121fec727822482cb230c61a82a70f15048633a828d0c021ebc6cc8b4d0f460e2c79c41058586041427c40a980c60482036c011005e01b40548273058613dc13884bb02ca180c37985ab09c206541638573183636d438f89970da6238c2248546832b13dc0c4c4e10b561bcc30182ff00fe0bdc1ff8ae3177618ac48e891f06e623ac4d5919102d7288438f901282cb09c41c38273065e006400385f515e6267c4cb8961178610243cd86b91c963e6411e844f0a7622640b2854081b3158c3fd40ab8bea261c4c28bff12ba2f0c3ec86b90a76392a054c011005e185406c80e502d602a43dc8ec9130e15cc0558189154d05ae538816b14cd02a630a8195159627bc54b834d09c20ffc3d98dbf1332261c4c68985132215dc2bc8bff18862d1443b8851171a066444c88df00ce20e442c897118ce2d840544199869a08d45958b61186506561a6819513b62a343dc8ec9133226142bc80c90492319a0cac4f303290366008802f0c2a106403f84e1033229c41358a6714c215cc2d58afd25b62fbc849837301b1066603f8199044a077e0708aa6833301fc2708199051608ac13285ab25b62eec1868de306e6100c32382b51131066603f819901c22a720ccc0e1032b18540c4c7b9178a1c84023417588fa0d3c61940f3971a03ae59c80350312418432a40ab81d62a72036c06d09f209cc161810b123a09c427b8011028a13e413982c3068609e4017807f0b6a0b1a036c06d002205d4079828b04d608ac14a82790f76261c4c28c43119a3cfc5e18d0101560dd485c812f15dd03ce0ba8011005e18540ca89c314ce0dc43da8ff7130e26144c8944f0aee2ffc5e1885101e627c20cac06302eb0044025802f00fe00b20b5c13d14bd04860908a74820f0dc48f94105858e3fbc13940e58132089206ccbbb08060ce204cc22b027a084a025ca7b160e29ca016c1130ba229d2008c02f005a180433a804b020a026403b85b701ba0a24143853101b243ac008888b01c90416016804b04e60b0c27c810b09ee04143d7802f020e01dc4d48279070e19d4300837110ce274438f815106fe19a2083c4f9051a0b1c0fc84f6820b012c13982c309f213dc1c3802f005a041c0828585161a0b1a082c02d1a8e00bc33a86010c6a0044006802f0cea18042d987af020a1592083cd470cea1804077c7af26c9012e017802d0cea180402580990b6e0374077801101a615b42c28513111503be06e85b700ee00bc26a828d0f72261c5e78bff01ca15bc2c3858b11160adc3ee8715066a383c192856d01de00e4114862d08d503be33a826d02ea16fc703864281cb03742db86750c02034c2b48799064a0edc71e8bfb0de605ac11440998cea351c04c801101ca16142c5888b0e2a07cc134800c802319d400840e58132351c11386750c0213342d980ef0ace42c406b8d7100c102666a386750c02135407281df013103963cc863304c1026626a8d470cea180408380390c5a38f404c8d7100c2035c12680e50acd041e1468d47032a00340cc85bd0de61c543838106832b4bd42d9824f032a070a134c2690f0a175c3c342618f32265419242279a8e180433a8635001907ce33a8601099a16cc00880ef03bf35c444540ef8c02159c2b280d7292e283a072c5b308d5012e025806d844a077c538404b805e185402589c304d62974ad3837100da13cc3dc8999130e2644a278bff10a256a46fa80bb88fe23ea036c37104d6270c5308afd0f7226644c389851322513c5e78bff10a201b46fa8c3280db2f0c13582a9138629849298afd18e63d2428489631ead012e016864501760a2c089829500960cdc789886704f230bc03680ef04c2478c51c87b9130e310c90b8a131bf502ee016802f2b4e02ec3dc8999130e261461a86dd17fe310c08588772b522eac5398b731eca0dcc0a88de105461c043c9919d107102eead3802f051a1ee44c3810b0382271c53a822714f9014e0f68d6a805b00bc07280bb05fe00b413982c309ee09c41638289050e0cbc00c80070bea2bcc4ce899f132e3df44b08bc304f6102485587fd00a6076c1b7820306560ccc06b81f2850f0a2430186f3043a0c848768531001a43ac5aa888b064a034a067cbff12ba1f6435c856f0fd900b605d80e5005e00b45658aa7044a27bc538834d21e6193c3dc8ec91332261c4c68985132215bc2be8b4510ee21440678ad30bea0c5c633907d12720594091c40321262e442d840cf8dba1854354860306420c8c8768c3308be119c00682031bea)) (q (ReplayFast.packedGroup 6 0xbc30a86a918ba010c02287b906e20cf44c3899102ba2ffc42891b913e2303c4e78062808b029c4e38a750bfe15cc26e8985186a36fc5e1834f06a242e46ba814b10ba48140874043805e1aa405386150f6a261c4c28bff178642e46ba888512d2012c0cc89f100860114376404b8de6180c4a4804a814f029c56c80a7158a029c017861501761ed44c38bcf18b6066453f40bb805e029c13f84e70f6a26145e195770b4e057a053c02f0176029c542833d154e27bc565818b15a617d487987b9130e26344c2899917fe2d1443b8b8918ce24e4091841e8317001419e8aa713de18543548c5d005a296c54b87bb13323fdc4c6847f0afa302c6198263042a3b7a0b1c0050de6180c36982810f460c940b887810c7a1a2ca4b40ff9116099c03040a78176029c4ed8a7b2af22a7419e87b915fa467c4c38985132205744668bc310a208da053c005017600bc30a87b5130e2f3c62d80a718ba00b40c540a78f6a26145e1898d168a261c4ae8bff179e02ec017861502c642ac39085f5109e3e6493390dd048222143ba8f49120a10c422886b8805b001426a868b0c061bcc07f83090866069431e83db00c205c4053832504ba1a5400687790059058ea8b8a7d13be058a05dc005005e092c3dc898d130a302c64c8b4501762b2c54b83ff0616296c01a842101d6127424d906681770014017824b09e60c2c3dc8001132221444c38bff005e18540c58a7b2af22944a5889f102ba13c405d418b8f7200044c28bc3131a32640c5819986e2058a0c5ca4714e635d40c74159800a0fa402f86030dfa056469c81328307415c0c14159800a3fe43208177056100be017828b0456044c11281cd0bda1eec0508987131a261461f8bc310ee3b7443381430b4e1c7c14f803304ca0b840ac92f68067001427385850316119c22f852b25a21be46f98f8100dd00be0178acb13de2a1456085ed067a1eec7fb8987131a261461f8bff168a21dc3f389f11a4e024c01990f3154e251c2be8b91003e21e44b680f5838a2c5a019c02f15822b2c3dd8987187e17b45ff8093150a0cf469382d31fee1f9c4c28877131a2d144f78033007a13845c6857912e2251c0e28b0e806700142798a85130e2ffc4f886dd15b230fc56585ed01261f9c4c88851131e30ec4c68b450ade27bc27388fb04b603a4a2780f901ea09541b780c304be00cc09a8a9707fe00d462f8a5b030a2f9a09ac00501c2135429781330c220c0486c922d0ece0aba017c02f156e1ee49e389d714f2261c4c2899102ba2ffc5e18851026a53920b1c7b51fee261c4c2899102ba2ffc5e18851026b27c47cc80639bea011e23f8c32805f00bc4ed8a7b2af20cf402380631539011e19e89db09e61eec96d8dbf13320574375804680fb1ed47fb8065130e26140ae8bff1786286c4f891f3008f1ba447d402f8bda1ed44c3898d130a30fc5ff8b451786149c0498a1f005e011c0ae869a808f507440a8a74805f1ed44c28bc30bda26345a28ea3143e261c61f8bff0126149c6c888cd005e01f402386df11be1a6c45183471b7e03c40b187930a52563c189813518bd058e43b88cd0bda23b44a3926913e60c4432687f90a5905761b8944e805f13cc3da8985178617b44c68b451d46287c4c38c3f17fe024c293899110a2263c61d8d91005e226434d88f106a236fc07c825501ea030c34f81b1035e188c4ec81e882b3251c2f68b4509a233ec1ba818302c60562070c0050a5e19c2041c083152d019619e80638f763fdc4c389851322513c2bd8bff1786214450d8edd10ce38541c840478f76261c61f85ed17fe024c4c280270fb649341a38a37078e21e427a841e805f29ec4e38a85029229e2008c293000b004412b819900220284008806501c2011c178800500222b640178062808f0bc40028047051a019417880470c8a00444f18a910f723b244c389850af22ffc0ae80c880cb01940128011069a0bc46df87bb130e2ffc579847f1886146c4c28c3515b22a8463981de80cb011c17880050216079a023c1b9002202840328011008e009438480e181c22a82032c0470e120bc40028025005e07cc1158113194a0cdc13c84e1170e261c4c6806511da310c64c8603191e436c0a88641077a0f9c10981ff2b5907ce023870905e2001401781e78022018e0318a7e805f0a24004837d0f5a009475280ef01c62c9c7248b550e9a0b3c0818469005d011e02381b882bf161412585650ace4f641da404780222b6400880a105e2011c0cc8011158a278c5509423069a057a0efc21115d9011e00880a1002229ac27982f1000a18540088ac513c61eec02387211bc616ac14741b98022095a0ccc01114d506562c386030dfa117c190832281ff161c37e80fe82cb169c06741278aee2c3a090d17f0e25042e3008828820b034c12d800c81df1eb46d18008805f0f7c030401184460042016c6f324621e1a008c011005e02d40168273097600446ad8019065e1f14104802504e217d427088bb132e1f6a016c011005e00b405ac6010cea20ac39e87ab0aaa0c6c40b409d8e7a20ac0a684d50c6206e479e40918d9e02d4220402d802220ac3e28d5b004a00b413a809d03ce08aa016c0110f8a356c012802f01de024401640ef80221f14017807f1ab600943fb80092b4e1ee44c3898d130a26440858b4510a229ec53e8a730bea) (q (ReplayFast.packedGroup 6 0x2b0454b8ff713e21384375894701b617c41e083f7208e14ec1d340db8af2049a03ac0650f76261435480db005d019603a8025005e041c53f8ad90f76261c5e78c5b15762a8422d806480eb006c03a87bb130e2ffc0af86dd0fb630fc5e7815d1c4e03a419e8a7314ea29e40478a4717a63e2c2f889e482bf00bc39a801b037d0576017810789ce04ea03ace03005d006e017807500360a340838025021b17743dd4107805e006c14680750f76261c4c28bff17862ff4083802f003601d43dd8985178604344c38bff15b22ff40ae8edd0b4e15bc33c86010316057c2b487af0599062e03a807c82bf001436e82bf0c7a0f941ed817902e207b4030410d805e006c146815f09c21eec4c3898517fe2f0c08387d90dba25dc1de810c82e71ee408689851786041a0afc02f021e006a0aec07514fd043e00286790c021ebc09d8325034205c491c8e870339006e03a801b023201f693c87ba80370044017801b0e8e009404b87bb130e2ffc92b810f000a0a043a386090f5604b46ab840d0d91006e03a801b14fe1ee44c38bcf18b601d456c8abb08b601f200dc07509da01d401784e70f76261c5ff8bfd0ade04ec08c852f0a320ef400d413b8a1a0012091c005064a05a47e2402980522b6203ac005005e01d432f814c823f00143008fa8821b1ee44c38bcf17fe13f4a5241098ae643fa03ac00509aa00bc33f87af009603d401c87b9130e26145e78bff1786042430082f91f5238f431680a90c660184235807504de034427081070fb21b7442b8787077a1c7c27e9267154d041e2b98aa7020e29d2068c88b0b6e0342084c02f01ea1ee44c38bff021204644cc8e25021a27c4542410d8f72261c5e78c5b130a2ffc4f88bc314ea06d453c410981ea012c3d786090e6a070408487d90dba0882084c573021a2a9a07ac00500960a043d784d50cfe14bc01c8109106e132c07592cf0a16145c9958ec50f46198c3c340eb800a14bc14087af09aa19fc070860d034226548f085e106362602037c00509aa19fc297907705021ebc304813b0152068407080e300de1a549678e27265616fa05bc71f1df9012e9b98004805f012c01780a0814f001429782f5088614fc0b98fe1026500be02580a7005e197401240a7800a029c01787ad009603d43dd898510ee26345a28c991816261c5ff8025158a29fc54889f10dba0ffc5c680eb14aa05dc76380b7101103d600280a707ce012c53f87bb1fee261c2b78bff144e27c436e8d38814f012c3dd898d168a261c5ff8c3f130a00bc0128abb158a29fc05385ed04fa0eba05bc00505ea110a053c02517fa15e42bb852710ee1fdc55d8ac514fe17b4049833d1a4e00f443c8971171a03d2031c9ed0f75012e01780630456044c025818d014e047c10980350456356c13a802503fe06cc38f87250e4602dc47b8a3c816f001401284e1045607fc3d682811ab609d42fa8b7b10ee194c14e8185030e169c34882dd0736110420984cd0982109c12380b6823f06344158d5b04ea17d4145802509aa1a2c03f80bb0f7209dc13e898d0f5a2d1494a89f30ca619340c2871f05ba0e0c9bd40a780c608ac025818d005e356c13a8113014e084c41d898d181632645a281d503fe03aa053c1cd045606344158d5b04ea0a2c01284d509c204743dc827704fa261c4c68985131e1eb461f8bcf11d62d1443b9295014e27cc1328c5f1cca14bc0c285a705ba0e142f340bb823e0992031c02f0086018a036c5770af23102031c1230f7200044c28877131a2d1464c8c0b130e2ffc0178d5b00da185401280bb09e605740318ac314a22a34a5882a9006a15dc2bc885910b6242c47884991cde0f5426285a9208d018e3dc8001132221444c28877131a2d14605898717fe3fdc19e89f10aee15e40318a53151e30cc01a804482bb29ec5398a4701e70ffc0794123805e356c036807f008602ee3dc898717fe00bc01280bb02464a6454e412382ba15cc7fb40bb8f72261c5e78c5b130a21dc4c68b4517fe00bc01284e114f629f405d8a4714ea1b9c5c6929518ea048a031cc67046a018a0aec7b9130e2f3c62d899110a2261443b898d168a2ffc54f8ff7067a0aa411a8b8d0af2048e41c815680db00bc6ad811900da067c53d406d805e356c08c806d005e00943dc898717fe043e4f880bb8f4a29d2053d29504a101b63dd804b005e356c9f78119014e4e2c4c2898d168a356c01287f714fa291c66a806d14e5029e002816f105613542978fe119864362025c02f008700140de882b03c100be02180a1005e010c112829525b60892017c043044a0a54089802f044a08ac025818d107626344c28c9917863e641ba8c2f04ea00b410981ff1671012e0028c5d053e3bba021c04300962b62031cb8d1071012e0218ac5008600bc30a8a7f13c60662021c0a7005e010c5658a85067a012c5538dad2371012e002833d13de18541858a5b10763fdc4c3898d132215dc2bc8bff18162d1442889f100fe2a5c01a80451866216411a81d511bd011613182150375010e05380432af24b6a021c0a70086018c002802f014e012c53a80450ae63144488404b800a010c053802f0616012c031c7b506e2261c4c2899102ba2ffc5e1885113e2303c85c8f9906ea37d423f94268097029c4e38fb314fa17fc523898d01562d1437386e5252a052a021c005014e) (ReplayFast.packedGroup 6 0x522008c2f104c6046435487bb130a0044028c0c91595004613187bb131a2d144c28877130e30fc2938bff0232005c0e786a909e6069c17f813d1582138437586e90bda00f45c688bb12e201440e2944f003e216c00888df11e20f441ff8b2a827b04540d38149027a2a2c133d2cf00c9098e08c81a700ae09865628abb15b20bc44f1814880af015c00b425d8f5605a43048747082e04b212ac13103f107ee55d8ac50dd62f8a0a0c58d0b2206e40a0806081db1b74076829a825305a427387a2800b04a40024011802207ea129c781000909461a08004849f1564002424d87920012124c9110009091e1f5800483cb0794002412d825a0012122cc5d000909063388004847b326c0024239912e001211bcdc10009089e749800484470e5400242218616001210dc01110810856219800484231b44002420d996e0012104cfe10009029600880a4840b3fe40024201970200120fcc0110ced07ce995800483db3b1400241e98a2200120f3cfd90009077e636800483ab37fc00241cf909200120dfc71b000906f65cc800483733a5400241b5857600120d7ce3b000906b690f8004834b0044435419f802221a20cec0111105064e6c2800482f3302400240ad815a00120bbc281000905ce160800482e30af40024169850600120afc357000905761ac800482870acc002414182f2001209dc171000904de0bb8004823b05a4002411585ea0012089cbc3153a06b4561410f950e3caca108c16821b0014379860321da10cc4a0410991160272039c5730aee273c5258a9b00e62a74a2e88b5029501f63d9898717fe005c03e884d16020cd410e808f19960c9403c407d8f66261c61f8527130a2f0c4c68b4517fe30d400b856f013a04649f793e501f6025c2bd80b70126042434d807c816f4fbc55b8ab9069e02da084c01102324fbc3d98987187e149c5ff801705fe34fc27a861f023a0f1c0988840816f3a8c2e340b58dba08a408c409d811e0c9411c40979e8a2a6c09b821e80af00141418849043a023c445832500ae041422f8ccc811f001410e808e812300140b48888811f07dc6518611243e1bdc1d64079800a005c10e8c2d06de0dec88a800d0b4e01e2044c56f011101a600293e500d234fa046c2f314a9022e179818c80fb0bbc528407385de292a032c0050a7e14bc3388fe1032605a4099826d039d005e178801680a716cc156402f8d16391a00bc01701420194029802f00fa00143d5873d1dfa19d430080730c6a20ac04884ae80cb014c00b8065005d01f60298017022600bc0508011039a019410987bb130a00944c38c3f13222144270894710ee257404b87f7051619146ad827505be3ac41d7862107960f04597883f12da01f4106833b10b501f618386bb048a37ac3994065813a0282029c0170142005c1128053002e1ee44c28bc30285014e002802f00ca022c00b86750c02089408987af00e6014c3dd89851786219c38f8baf1dfa06140a081510029014e00287af00fa19d408f90b109ce018405685910a420f8402981a1050a32fc99e819c8117005c112829525b6005c032802f044a044c33a811f0c0238f403087af021e02a43dc89851786034443383b1016d019600b8113044a0a540e68065011609943dd8985178626346058987187e0a2c170808f04ea3494046408f802e0894089886704260a5401786450d52012c51c81150319022e00b822500ca1eec4c28bc30286005c08981cd04261eec4c28bc31dba169c433871f0066005c08987bb130a2f0c43382750e520a546178edd131a3264145802f11be012c0c68035167234cc29282c880cb005c112829525b6005c1128295022600bc032826505c21ee44c38c3f039a0a2c0e0827505be33ec046406581ea00ba00dc87912c61b3200bcdad002e006c7444017802200bc04b8016803700bc03280b5002f022c047810d011e1ee44c38bff1d12022c04787b9132221444c28bc3130e23345ff801717fa2b640af8a7f0fae2a845c4837107220e4c4f18204802f00bc00d80650116023c36e827f000a1ebc140813b037e0c947928685002e1e042db91e10689023e045808f0f72261c5ff815d02121f620aec02f00ca1b7442b83bd005e0194047808b0c0202fc26c8172811f0014032801b0116023c017408b81160574276419980e600120aec00500ca00bc33a811f21620184056815d1b5a00143ed8335050a192a0aec005005e019436e8f6502e2192a045cdad02ba022c744415d800a00bc032808b02ba1b7412987bb130e2ffc5fe87d714fe2b644c28bc31dba264442880010b5e057c5668a550dce116c4ff408b800a139c01780650cea047c8588061015a164429083e10f72261c5ff805302e20a140458f648317136c284415f8dca2b32018c00509ce326c6a280310a41049e002808f8cea2e04411407d8cea047c39a8c0d1ec60c247d290b5121219b2032c065023201f40178071011d02fe00287af1ac9023e032801b017e2fb408c8c3f17fe1f6c712833d14f217bc04740bf817e019408c87bb004e261c4c28579187e2ffc5e18f450fb638944f88a85047e0d3c0ab40bf80ca04643dc8999130e389461f8bff16023d1495884f30bde087a03ac0bf1d71019601780750f76261c5ff80650022025c74440759ab60196032801b0f76261c4c6898517fe21dc03a89ef150a)))) (q (q (ReplayFast.packedGroup 6 0x2dc9f287b3130e2ffc58080fb187e3d144c28bc3131a32644ae807d05e2025c2bd834f10b221e448588a1199203dc03a8109018203cc75891711a1e05b207bc023023202dc3d98987187e3d145ff8b0127ca025c2bd80fb002e0bfc03e834f10f20bc407b8ac115a643cc9448d050262067a07bc11927ca0d3c3d9898717fe2c042bd80fb187e3d144c88851130a2f0c4c68c0b12ba000c07b810983362ae207bd3e5069e21e46648039002e0cd407b85ef1d620ef41e38c9103a2103411940f79786294c82d818a81e7005c17f89f9018217bc35f8b65025e33ba060ca5303a62a3a05cd1710d7102de01181190006191403e82f10f76009c4c38985187e2ffc7a287db01f602dc2bb80b9069e21e40468a5b15822a5c5698eb91a0a02fe1e089e48173008c08c807d05e2009c2b78039000614bc26580ea816f005c00180230232029e17880270ade024e27387af017e08dc11c860b01be163a046cbc3047e032203ec04b0005008e00186450d5201f43d989850046000c00b86090e6a02e4084407d802e000c39a805700fa00e404681690c121ebc096812b1aad0236304873501724b3c29780e10996101203ece030005015e00b80570021008e01180c9154d008606e867f25ea1fd49e6840b01bd000e0108017001201f401080250d52000c042c0231541000e00b802100061ecc4c38bff010a1f6c19a843f02d20df43d68e4901c6093a042c07d1576000c01082f10f66261c61f8527130a21dc4c68b4518162ffc354807d002e00943fb82ff14aa1bac56285ed007a25c42708b8d1e1e071410d905702aa3e5c398407d804201366ad8009002d0086001804d02324fbc0108abb011a018c01387bb01f6261c4c68985187e2ffc4ae8b451786149c049861f0fce21e46648ad90356538c0428d0f16ca2b32010c07d009a4fbc08c8003002e0bfc17880a70f72009c4cc8d3f130e26344c285770af20d3c010895d168a2f0c43c808514b62b2c5698155252a0762042c69b047e2b0a03ec04d27de0464001808505e21ee401393e5069e261c4c6898501f630fc5a288770a4e01f45538a5b15962b4c879857b252a2e44620407d800601f4042c04d27de046427984e705e21ee401393e5130e261461f8bc30a4e087c9f78119156e2b0455c93dd00e70594725404d80e6013435482f10f76261c4c288eb15b2012643b84e11786005c17f91f30b56399c610837301aa0404510890308a601242bb849280e701340398aa105e22b643d98987187e149c56287b3130e2f3c5ff8f49130a2f0c6ba8abb13d2062a039c04d15b20134562804d0f6626145e1801709ce261c61f852717fe0bc42c2810503ea08c48558839157636444f48073104e21e2039c4e709e62644428898f187626145e1898d168a261c5ff801702d236444f488fb01ee03a4092944f01f20dbc34f832b1522057c099404d8d52000c026808509c202dc3d98023130e26144e78a9b153a292c6c88073028d02de0018aa714b62b044f78acb178215cc5f78d810f7a17b41e783c7013e261c4c6898513ca30fc6058b4510ee18844fe8b8d013b007c46f4085802e01de10e809d00ee222a039c0731d5901de0af81ef0eed013600b800300221aa417887bb130a01444c38c3f0a4e21dc5e1898d168a326460588eb007205a404280271b7e1b7410b833506a201dc02692cf03de19241988739018a1b5c22484e10a9901de5ff806900ee1a6c23e847925f9021600b800300221aa417887bb130a01444c38c3f0a4e21dc5e1898d168a32646058bff007215bc2bb80770a5e1354120804d03ee1bdc71381ad0d7a16543b885e880ef01a46ba814b13d22b8c545406994b603cc54b404d8a5e13541208417246248fc222401182d2139c042821d035a1ddc1968d73036a0b2c12740038006005c0048003004a1aa4008802389ba15cc00b82ff0f6621345e8898706a20d3c0118bff11d61f6423e804d108a24144409293073e0482008c0110222000e00193ef023200440d387b327ca261c4c68985186a30fc5ff895d168a2f0c2938b0100ee03ec2b9857b069e01344828069016e030430f83c71a7e186c0e8812f03f101a6879806915810306001811900224f940d387b3130e30fc293807717fe2c042bd8985178626345a28c35016e052408940699a7e095478740038022000c55080c10ae601a2060caa10f66261c5ff8bcf1e92136c61f8527130a2f0c4c68b450fb22b6461081fa80d3005c0488325022a15bc08283792721000e00887b3130e30fc29386a9034e01dc02b87b3130e30fc293898d168a23ac5ff8bcf130a005c17f84e10ae646dc8dc8051167e0d3c27e87d908fa1c64619804d108a000c7d08617120a220438984a500d101de5538a9b027a2a72034c4530ea50046008801702d204541be91f88023004400b816900ee4fbc08a80c100d22aea060c07727de004400b8169022a06fc13387b300d226344098ac080ef0044060827f05e2009c9f2856f066a005c0b481150a7e02441138171049a0384056824700c20f7422e83bb082a01dc76084c7255e1792060c017039e00440b48115259e4f9419a8171015a091c713806107ba11746a940a7a7de2b0455c93dd05e20302008c1190022356c55d87b3131a2d146ad8ac5002e045470087ad014e061489e4011834e0044130413d85e2) (ReplayFast.packedGroup 6 0x261c5e78c19002626145e18bff158a011485c8573237233848f9904b042e11f452040458f7626145e18d75130e2ffc59f8017179e30644c88851000605a40c5819504060d3c0d6806127ca035c87e8df4802b004c56c8013002a2a843dd89851786000ca7181ab0b4e464427385850496159c2b293d900d500560098ad900262a8400186a90f7626144c388eb002e012427381950b0a06b40464013809a004c3dd8987179e30644c88851131a2d145ff8003008a2b2c5698b3f16fe005494a823514b60cd412440458f76261c5e78c1909e626145ff8045022601463dd89851786008c4c38bff167e26345a285f51d460052022c7bb130e2ffc59f8bcf183226444288985178626346058003158635d426d8509069e0ff49f286dd1bea0dbc0288a53017a0112028c01702d204540bc82d6809b0134001824500261eec4c38bcf130a21dc4c68b451932302c00b8acb00ee01a42b9868b05ce412a026c6a900261eec4c38bcf183226145e18bff167e01342b991b919c2014485c904b042e35d441c847d10f1013600186f3002e180c876808f064a01e419a81ad0112213200ac83911be319c01389990af61ea2009c7bb130a2f0c4c68b450006005c0098015153a2a9c4e7942d153e043c42790ab21ba088c4258a4a802b005c001803f00261eec4c288771786016c026807f0002083c00a8a5115862a3401183b9006a017200ac985178626345a28d752252015c390801480b7005c001803f00261eec4c68b451932302c5658a5b15a62dfc03f8082809b139c00b8003007e004c3dd8985178601fc02d8a5115862a34011803500ba1c9c026405d8f76263c61d8001131a302c4c38bff00ce217441c889310e23ccc02e944f014a319c1c7899880bb0e241c687dd018603e4052405b802e1eec4c28bc3131a2d144c3895d05fe35d489480571c9617d44278c250e42169c75181871422033c45189030dce100c0f18d1280af26145e1898d1932063c547403f826e1a341288cd10e2a02b40dc4015930a2f0c4c68b451aea10c405540138f7626145e1898711d6000c00a86030de6005c54e8aa71aea42ac0098076802b000c30186f3048a1aa43dd898510ee2f0c4c68b451932302c4c388eb002e252403b805100d242e46ba8013802e0bfc5e284e10b5605aa005c1410a41000e00180a1002e0a4400180a100060734005826515c2261c61f801304ea3494145803f031a021c02b801510f1015e001822515c226145e1801304ea008c1788a29107201362d78de2802b00fc01c8003031a013400982df00160994570899110a2263c61d8987179e0bc40e6801702d23ed401a82130cfe1354170801522b63b3412f81b106de0ef469f87af19221b7489d82dc807f013400182250016099457089851786004c13a8023039a261c61f8d2505be264442882f10516069c03a8c2f007e20e44568879024a016a026c003044a002c1328ae1130a2f0c0098275004607344c38c3f1a4a0b7c4c68b4512ba0bc4145801705fe08ac174829f109e3a8c7258a11114601340439057136e08ec7d5809f0f9a2d6429d8cde809b000c0058ae1130a2f0c00982df131a2d14112822b1d4609d40118e4b00ce224c1748a111206213c14f898712ba0bc407380bb0741008e1b98f568027000c00980a0802b04948ac839880271aa40018ae1130a089400b80770192000c005826515c2261c5e781cd002e01dc0c08225130a2f0c3548877131a2d1447585ed143e3a8c4428905002e0bfc5b7400b8006028400b800b0012000c1788023002619140058275039a005c0b482ff044a1eec4c3898511d62f0c43b804d031a13842d592db1cca4a24610893f01aa0dbc44281010f5e0b740d288f5080e06140aa84190029013604b82248047004c00580170b0a024a009c00b002e004c004800305e2089414f8bc48027000c115800b05be09d40e6801705fe0094112829f05e21eec6f18bbd130e26344c28c3f12ba2d145e18a1f05d23a8c50880670f9a228c481889304763bc41d0400b816e015c0018d5b044a1aa40e6801705fe08ac2f682f10f76261c4c68985187e23ac5a28bc310ee287c75188df10ba240c005818d09c216ac787819d16de28840aa847105b5002e1788d5b00ae089400b81cf259e03942d5863701c1000e00b800b0012008c001800b004a1aa40424003802e002c001802300121eac01281690c1209743a3812d06062c4410683810025008e026800b8046018c3d9898717fe002c580841d00061ecc4c38bff00162c040119467066a01f400b856f0f5e09fc053879d064a068402e855f194e260403585e31a0612cc200405d82d20172053c0170f5e15bc0b480d3014e030402981a313e90306653827f0aca01ac2f193d9090212b421d915108d5029e0b489cb00a6159a035c27f0769002e01180630d52021401180170006002c9f2833500d5023612d87610209002e00b80030dba03b400580dd06f62ccc5aa8335064a21342b7810480c7029c06081190046000c32282f10f76009c03189850af215dc4f1834f10f2023456c40a78182005c08c80a70005030600180b7802e05a430487af025a07dc0d0822f03d607240a18648812f47cc03ac36f035d008e0118119016e1ecc9f28987130a30fc5ff8bc31e8a2c0407d80750aee15cc1a78aa7052e2a7a03ac0230232)) (q (ReplayFast.packedGroup 6 0xb1c2b980170d52138400782ff04e217b4395872d0cb221744428881120a01ec05989a908a647cc84c86eb0055009e0018015000213dc00885ab001e0bfc13882590bda009c1978019000e392c4d48bff13d200f445380ae804f000400184f709c20bfc12c85ed00520f5c01391911356254c45e905721ba086a013c00304b213dc2d584e10e3e009c2b792cf02be1be40f78777190e03141b781cb0a9100a600184f7039e4b3c01391911356254c66782f701220382013c015005227a4395872d00661f643ee8351004d00ce00a800100d900a600185ab133a265c48f8bc30c6e03840a24027802a000404e40118006005400782ff04e209642f684f700220b1c03b832f0032001c01383d728ba22d40598029002e16bc01988de80530054000857d006e217c4538029015d009e001801504e213dc12c8011001e01dc1978019000e0b1c26d81690bda2eec01988df04620dcc01380531f322fcc7908325135215bc224811d17fe15a43ed80b1066a05ca019c003002a0b1c26d8bbb00320cbc12c85ed120600cc01b8b01133a267c4898961017235ba01bc015000215ec2be8858806700540018019065e09642f689e9069e267c4cb80a312c22f0c10386b91c96343c02a4027802a08c41b98053004d004600a8003001e0bfc13882590bda13dc01983d70022517445a832f0032001c01d85a7006d00ee00a80030b0a001c00c832f09ce09c42f680cf0ace254465381a9253a0bda01bce4b015e26ac453895316fe019a019c003001e05a4138825909ee01dc2c2832f000e000c00a811500ca0bdc66781d512a100ae00080150ae6137452088df133a265c00f891311c6027c28185471f120a82013cf99019e26a2007c003002a000413882590bda13dc27c8371004e0f5ca2e88b5001e16ac8f9926324c226ac374857912a621640c8400f8006009c01c83d709f2008c12c84f704e200ac16384e70b0a003c12d84d50a5e48b41048e2721b21dfc09a402f802a56c44f8402b802a000400184db04e217b427b80b3116a13e401186a900560b94607872b133e265c4428947120a27cc2d18455078e0e9a015c003002a000413885ed09ee02cc45a945d0afa216401580298b5e237a013c003002a09c412c802700520b1c27c8023022a048c01585a70066025401d81b71eba045412d85650ace119c6539015005e075c00640338006135434c80330ade222c17286f904da345a019c69909aa0454091817704b615942b38467016200bc006819726ba0b64713810303bd00be08a811b0d861cda015c0150006000413885ed09ee3b74931926113561bac374857d123e3df443c90b3206100a600a8003058e13dc27c833d0bda1df42b984dd237209f4172899d0e561cb448985a3078e13f2013c001002a000c27c84f706e209c412c85ed004e16ac47091f324c6498413e89ab0dd615bc08a891f00ca1aac06d4027800613e401184f704e21614007811500c9003e00184f304b20bdc00785a700661c7c3b18866801f00540008371067a3b74931800f24c1008e001801509ee00640039276802f000c00a84f7065e001c9364015800609ca009c605005d002e273800a800b02b410887150409000e00980170012004c0018017000a0df43a381691006054a002c0170026002400a8013004a000c00b80ef0ad6001437e81ad049227240158afa800b03bc3d6837d0c0605a4002949c802b004c00b80090026000c00b86031ab600540b4837d0f5a39240964015835a05740ac40138046004c00a80030332022c3dc8985178621dc05087af044a005c06680488047004c0508013044a000c57089851786008c14f9191002608940018ae1130a2f0c115802304ea35d44c68b450bea3a8c03388931c9630945088903109e0a7c4c3895d0516060c1d04023844a2b844c28bc305e2005c12280772322026438f868b09aa043200ac0130142004c00a80b704ea000c0cc808b0f7a26145e1801702160894011896510de263c61d898d18160a34109818d006a13cc0b486752162047c0d6806101d202b4052817302a206ec1c691f2802b005400980a0802b009c009822b044a000c014827500fe0052014c0270026005c001803f031a08ac112828b0c06323c4a481ff15c216ac50e8984804f005c0018013044a01dc570898d168a01fc08b40158d4e084a009c2f10052011402b8051008a00a43dd8003002600044c28bc3130e2ffc5e78615041e00545538573004e412c36e8852802b00dc00a8a9e80a3011401487bb0006004c000898717fe2614028805795b2083c3dd8001130a2f0c4c38bff006e2b32028c28d0c02005c0b48675007e42c408f81ad00c21ebc056817302a2014452d8a9717ea06148c6866f1a8e38c45a140518cea047c858806101d219145e180c9006f08fc0ab8c67006d0116009802900060114028827f002e05a430087af03260c9409d81a110ca053c0f88f230cf206dc44580530bbe178c9ec8ca70ad101460018017009319d4300816903260c9409d81a1040235545b88021175e0574718832c808b042c00b40298006004c3548645008a0124014804d83321ebc30086750e6a0be418485450cd1012605b8012808b005c0c983250342079a00ac573237233840ba904a8027004c00a804515b21eec4c38bcf18322b140288acc808b004c56c80150f76) (q (ReplayFast.packedGroup 6 0x25400180150002096400486e9058e001c2b982ed006a412c2458915003e32645eb4007800600540048259058e001c1eb800b065e006400682f7012a121401a844d0af6252c59d8b97133e108c4f480371215003600180150002002c197800707ae0bb401284f700120b1c12c8011079e0034007899d132e268c4898bc310a2456c3fe84f109d5003e00180150012009427b8005000e0f5c176800b001e13e426a867f00220ef40b0840d0a62102c00c87af0fb62c0419a856f166621f40b3400d8006001c26a80050cfe00441de816107ea096400482c7078e002c2b88019065e136c01284f706e600344ce899f132e247c45e8961184214b43fc869102721aea008c003002a0004004802509ee0b1c26d800707ae0bb4005800f0ae2006419782590022004c00b899d1346244c428915b008213c443c4017802a00044f48b3f0eea21e2009ca290ffa26ac6f888bd0c4a05540cf40118006002c2b88019000e0f5c01284f700120b1c26d825906e600344ce89971be2244c61086251ade237c0ad8036801b000c00a800106de002401284f7000a0b1c00383d705da002c00784f900320cbc12c89e90fb62c043ba8a41066a15bc24b8649166621f46b9802103460032007c003002a000400c832f058e136c12c82d306e249dc4ce899f132e268c393891304322f0c428915b0082006a005c003002a001c1eb8009000a09641638077038213e417b8095067a002c36e8e2713e200bc43180e9133a17c46f8891317a62792005c0590009002600280090c021ebc33a828d1b3205dc3d14009801201c400240098006002c00484f7000a003c4c0800503421ebc1b7837b0c560fd49c2400f80120014071950900060054004800501c6343400c832f04b2003c27b800b009616ac0b482390c160794008856f259e17542e9926d03e607b46de40118006038c12c852125a20ef402f8eb102fa2cec0b9899f066a0baa007c003002a002c004816909ee0964002867f00961354297806f0072132c223832f0b5603ac2b792cf0a2e49b40f981ed1a2d002e00280090f5e139c0838129046e024c11c860b0b1a164406f81e900c100260018015000213dc27c8371067a001c1eb8259000a191407a82f700121aa408380c90b5618ac4cb88d924c20fec4f4857713fd00260018015000209641b8833d065e00642b882d324ee00bc4cf89a30e4e0f2c10c84aa800f012c002c00304e200140128d5b065e0064003804f002a000400182c70ae613842fa833d0fb634a44ce899f132e027c489891f117a258415c8b8d04fa1c941e185a303ba113c35f400780060014415800704420f5c6ad832f004a09c403f82f7001213e40d9871f17d1001e0018015000a20ac0038d5b003209c401282c70ae6020412c800b0d32135470c81fd03c1002e0018025058e09c4197801907ae013c00a80010ae6138419e87df133a267c4cb8df112a6086447189471d62349494a822c800f00540018259000a009427082711ab60cbc00c800902de13e419e800b0fbe26744cf899713462ffc6f8895312c2251c3cd800707ae08642618eb1252a0bdc1de88df0a5e147c1e2809b018e049407e400b800600540028d5b02de09640128019065e09c42b785790aee001c1eb800b05ee130c61f8d05017e3ac2005c00510561354297820921b1001e02180058006005413884f7001e00140058011058e16ac003800309ba09141eb801305ee0f4c1ff820b177624841b9817a8027005400082450c061aa42d5857309ba185434584d51c7a085408680610e3e03a460d919101b20d3c4d48c3311d611cc2a340078032001c06c40118006001400784f704e20044001800b001e001427b818904e10046008832e8017000c00a800509ee13e40058b0b058d002e00184f9001e13dc138800b06e2005a008c07f100d002e00184f9000a003c27b8271000e180c379894905ee0dc409f40058006005427b82710022001416384db00ee0cbc00c80070bea002c17b83ff1776305c9ed895112ae0dcc5e78bff172e28f450b8b3f0fb60d3c00e400b80060054007868b0022001403b832f003213dc00382710bea088c005801306de0de43fe8f2117e6014c4d484490ade033c2b4879d064a035c09d8b70802706b459980d7016206f4030400b89aa1a2c383858707ca004c12981611d7e070a002c003002a004400784f704e2139c0118027065e00642fa800505ee305c4a88b45135a01ca002c68b07ce0014005402780ee0042011c003002213dc18a80068023000400a8003001e185427b827109f20cf41b88011058e008c35480270e3e219c4939277135626a42bd857d12a62ffc4668c33200a00b43c88242804f000c27c80110046003c3798603058e13dc13881630da60ea43cc845f005a0bdca4b8e77047a094c2d380fe8023000c27b84f906e2003c1388011002f219c4d589a912a62ffc466802300060054000833d0c2a1aa430186f312920bdc60b8791181e27c4802830f01e2011a008c0150006000427384f709f20dc419e800f04e21c7c00386030de6091436a86d312920f5c0ed845f05ee00c41ff83bd0b0a406447c88f7119a28740bf8310801f00540008003004e096427b80110b560b1c2b9800f05fe005c60d919101b20d3c1a889a90dd2211447588811971005e001801504b213dc00885ab004e) (ReplayFast.packedGroup 3 0x10006095a000c00500e2000c00a8001000a19d408f860100120b1c27b84db000e15cc2d5926109f2002c1008d4d0ffe46441b7871f0f5e01340e38efd22960fd4065400b8006001c00680190015001e00480070002049c002400d8002001437982450451001e00080050cea047c3008e3d00c200240cc87af009a02a431980d10762381c01c8c90800300540018009058e001c2b98001001a02546f7904a801b0004003800b802a000c002804b0cfe002416385730fb22674489891f1ade0ef426a814d02c2223427b4001802a000c0048005058a380c1eb80b505ee))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h12 h32 h43 h44 h52 h56 h58 h59 h61 h64 h91 h112 h122 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u96 := (R u32 Z1587 32)
  have u107 := (R u43 Z2170 43)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3235 u61 61) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1056 u69 69),Z3962,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1758,(R u121 Z2516 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3446,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4087,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u70 Z1935 70),Z2680⟩,⟨⟨(R u70 Z664 70),Z3661,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1429,(R (R Z2141 u44 44) u58 58),Z2787⟩,⟨⟨Z896,Z3841,Z896,Z896⟩,Z1576,(R Z2353 u48 48),Z2904⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3291,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u70 Z1093 70),Z3993,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u12 Z437 12),Z3517,(R u12 Z437 12),(R u12 Z437 12)⟩,⟨Z1286,(R Z4119 u56 56),Z1286,Z1286⟩,(R u7 Z1973 7),Z2696⟩,⟨⟨(R Z735 u75 75),Z3721,(R Z735 u75 75),(R Z735 u75 75)⟩,Z1462,(R Z2168 u122 122),Z2817⟩,⟨⟨(R u91 Z939 91),Z3878,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u1 Z1649 1),Z2372,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3323,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u7 Z1127 7),Z4013,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1848,(R Z2592 u122 122)⟩,⟨⟨(R u12 Z538 12),Z3564,(R u12 Z538 12),(R u12 Z538 12)⟩,⟨(R Z1320 u122 122),Z4152,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2005,(R Z2726 u61 61)⟩,⟨⟨(R u65 Z826 65),Z3774,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1487,Z2287,Z2839⟩,⟨⟨Z986,Z3906,Z986,Z986⟩,Z1696,(R Z2434 u107 107),Z3086⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3380,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u32 Z1168 32),Z4052,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1889,Z2630⟩,⟨⟨(R Z627 u69 69),Z3619,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1386 32),(R u57 (R u43 Z2076 43) 57),Z2759⟩,⟨⟨Z866,Z3806,Z866,Z866⟩,Z1525,Z2317,Z2886⟩,⟨⟨Z1022,Z3930,Z1022,Z1022⟩,Z1727,(R u112 Z2483 112),(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3243,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u6 Z1065 6),(R Z3972 u56 56),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1773,(R u121 Z2525 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3491,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4104,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u70 Z1944 70),Z2684⟩,⟨⟨(R u70 Z673 70),Z3689,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1440,Z2147,Z2792⟩,⟨⟨Z905,Z3860,Z905,Z905⟩,(R u32 Z1589 32),(R u112 Z2358 112),Z2909⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u112 Z3296 112),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1100 70),Z4001,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1828,Z2568⟩,⟨⟨Z454,Z3531,Z454,Z454⟩,⟨(R Z1294 u58 58),Z4133,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1978 7),Z2700⟩,⟨⟨(R (R Z786 u76 76) u96 96),Z3737,(R (R Z786 u76 76) u96 96),(R (R Z786 u76 76) u96 96)⟩,Z1471,(R u43 (R u11 Z2185 11) 43),Z2821⟩,⟨⟨Z952,Z3882,Z952,Z952⟩,(R u65 Z1670 65),(R u43 Z2393 43),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3331,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u71 Z1139 71),Z4036,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1852,Z2610⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3570,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,⟨(R u91 Z1353 91),Z4156,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u112 Z2042 112),Z2733⟩,⟨⟨(R u65 Z834 65),Z3780,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1492 32),(R Z2299 u61 61),Z2844⟩,⟨⟨Z992,Z3912,Z992,Z992⟩,Z1704,(R u112 Z2466 112),Z3098⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3386,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1193,Z4058,Z1193,Z1193⟩,(R Z1900 u69 69),Z2641⟩,⟨⟨Z633,Z3625,Z633,Z633⟩,Z1390,(R u121 Z2098 121),Z2770⟩,⟨⟨Z873,Z3817,Z873,Z873⟩,(R Z1530 u96 96),(R Z2326 u125 125),Z2891⟩,⟨⟨Z1034,Z3934,Z1034,Z1034⟩,Z1736,(R u112 Z2487 112),Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3255,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u6 Z1073 6),Z3981,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1794 u107 107),(R u121 Z2532 121)⟩,⟨⟨(R u65 Z402 65),Z3501,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u121 Z1261 121),(R Z4109 u56 56),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1950 70),Z2688⟩,⟨⟨(R u70 Z679 70),Z3708,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1452 u61 61),Z2154,Z2797⟩,⟨⟨Z925,Z3864,Z925,Z925⟩,(R (R u32 Z1609 32) u64 64),Z2362,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u112 Z3304 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1110,Z4005,Z1110,Z1110⟩,Z1834,Z2577⟩,⟨⟨(R Z469 u76 76),Z3547,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1301,Z4137,Z1301,Z1301⟩,(R u71 Z1993 71),Z2706⟩,⟨⟨(R u1 Z800 1),Z3743,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1479 u125 125),(R u112 Z2261 112),(R Z2830 u56 56)⟩,⟨⟨Z963,Z3886,Z963,Z963⟩,(R u65 Z1679 65),(R (R Z2406 u15 15) u48 48),Z3052⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3339,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u71 Z1148 71),Z4042,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1874 u5 5),(R Z2617 u52 52)⟩,⟨⟨Z610,Z3595,Z610,Z610⟩,⟨(R u91 Z1366 91),Z4160,(R u91 Z1366 91),(R u91 Z1366 91)⟩,Z2049,Z2745⟩,⟨⟨Z845,Z3786,Z845,Z845⟩,(R u32 Z1497 32),Z2303,Z2849⟩,⟨⟨Z999,Z3918,Z999,Z999⟩,Z1715,(R u112 Z2471 112),(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3417,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1213 u96 96),Z4062,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u6 Z1912 6),Z2645⟩,⟨⟨(R u6 Z642 6),Z3635,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 (R u12 Z1394 12) 32),(R Z2112 u107 107),(R Z2779 u56 56)⟩,⟨⟨Z880,Z3824,Z880,Z880⟩,(R u32 Z1538 32),Z2334,Z2896⟩,⟨⟨Z1041,Z3938,Z1041,Z1041⟩,Z1744,(R u57 Z2496 57),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3259 u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1079,Z3987,Z1079,Z1079⟩,Z1799,Z2548⟩,⟨⟨(R Z417 u75 75),Z3510,(R Z417 u75 75),(R Z417 u75 75)⟩,⟨Z1272,Z4114,Z1272,Z1272⟩,(R u7 Z1965 7),Z2692⟩,⟨⟨(R u71 Z721 71),Z3715,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1456,(R Z2164 u122 122),Z2803⟩,⟨⟨Z931,Z3874,Z931,Z931⟩,(R (R u32 Z1613 32) u64 64),(R u112 Z2367 112),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3318,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u7 Z1120 7),Z4009,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1841,Z2586⟩,⟨⟨(R u12 (R u11 Z529 11) 12),Z3559,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,⟨Z1316,Z4148,Z1316,Z1316⟩,(R u71 Z2000 71),(R Z2721 u61 61)⟩,⟨⟨(R u1 Z809 1),Z3750,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1483 32),Z2276,Z2835⟩,⟨⟨(R Z976 u52 52),Z3900,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u65 Z1685 65),(R u112 Z2416 112),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3373,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u71 Z1155 71),Z4046,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1881,Z2624⟩,⟨⟨Z618,Z3614,Z618,Z618⟩,⟨(R u91 (R Z1372 u75 75) 91),(R Z4164 u56 56),(R u91 (R Z1372 u75 75) 91),(R u91 (R Z1372 u75 75) 91)⟩,Z2064,(R Z2751 u125 125)⟩,⟨⟨Z856,Z3792,Z856,Z856⟩,Z1513,Z2309,Z2855⟩,⟨⟨Z1003,Z3926,Z1003,Z1003⟩,Z1721,(R u112 Z2478 112),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3437,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u57 Z1223 57),Z4083,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1921 6),Z2676⟩,⟨⟨(R u6 Z651 6),Z3653,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1410 91),Z2126,Z2783⟩,⟨⟨Z889,Z3835,Z889,Z889⟩,(R u91 Z1571 91),Z2339,Z2900⟩,⟨⟨(R Z1051 u69 69),Z3948,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1749,(R u57 Z2503 57),Z3231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3236 u59 59) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1057,Z3966,Z1057,Z1057⟩,(R u43 Z1760 43),(R u121 Z2519 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3458,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u121 Z1249 121),Z4088,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1938 70),Z2681⟩,⟨⟨(R u70 Z667 70),Z3663,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1430,(R Z2142 u58 58),Z2788⟩,⟨⟨Z897,Z3854,Z897,Z897⟩,(R u91 Z1578 91),(R Z2355 u48 48),Z2906⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3292,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u70 Z1095 70),Z3994,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z440,Z3519,Z440,Z440⟩,⟨(R Z1291 u58 58),Z4120,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1974 7),Z2697⟩,⟨⟨Z739,Z3722,Z739,Z739⟩,Z1465,(R Z2169 u122 122),Z2818⟩,⟨⟨(R u91 Z942 91),Z3879,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u1 Z1650 1),Z2374,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3325,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u7 Z1129 7),Z4014,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1849,(R Z2593 u122 122)⟩,⟨⟨(R (R u12 Z553 12) u44 44),Z3566,(R (R u12 Z553 12) u44 44),(R (R u12 Z553 12) u44 44)⟩,⟨(R Z1321 u122 122),Z4153,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2011,Z2727⟩,⟨⟨(R u65 Z828 65),Z3775,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1488,Z2289,Z2840⟩,⟨⟨Z988,Z3907,Z988,Z988⟩,Z1698,(R u112 Z2462 112),Z3095⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3382,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u32 Z1174 32),Z4054,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1890,Z2632⟩,⟨⟨(R Z628 u69 69),Z3620,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 (R u12 Z1387 12) 32),(R u57 (R u43 Z2078 43) 57),Z2760⟩,⟨⟨Z868,Z3810,Z868,Z868⟩,Z1526,Z2320,Z2887⟩,⟨⟨(R Z1025 u5 5),(R Z3931 u56 56),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1730,(R u112 Z2484 112),Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3245,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u6 Z1067 6),Z3974,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1775,(R u121 Z2528 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3495,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4106,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u70 Z1946 70),Z2685⟩,⟨⟨(R u70 Z674 70),Z3690,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1449,Z2148,Z2793⟩,⟨⟨Z911,Z3861,Z911,Z911⟩,(R u32 Z1590 32),(R u112 Z2359 112),Z2910⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u112 Z3298 112),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1102 70),Z4002,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1829,Z2570⟩,⟨⟨Z457,Z3543,Z457,Z457⟩,⟨(R Z1295 u58 58),Z4134,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1979,Z2701⟩,⟨⟨Z792,Z3739,Z792,Z792⟩,(R Z1476 u125 125),(R u43 (R u11 Z2188 11) 43),Z2823⟩,⟨⟨Z953,Z3883,Z953,Z953⟩,(R u65 Z1673 65),(R u43 Z2394 43),(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3333,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u71 Z1142 71),Z4037,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1860,Z2613⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3589,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,⟨(R u91 Z1355 91),Z4157,(R u91 Z1355 91),(R u91 Z1355 91)⟩,Z2043,Z2736⟩,⟨⟨(R u65 Z835 65),Z3782,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1493 32),(R Z2300 u61 61),Z2845⟩,⟨⟨Z994,Z3915,Z994,Z994⟩,Z1705,(R u112 Z2467 112),(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3388,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1196,(R Z4059 u56 56),Z1196,Z1196⟩,(R Z1901 u69 69),Z2642⟩,⟨⟨(R u6 Z635 6),Z3627,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u12 Z1391 12),(R u121 Z2100 121),Z2771⟩,⟨⟨Z875,Z3818,Z875,Z875⟩,(R Z1531 u96 96),(R Z2327 u125 125),Z2892⟩,⟨⟨Z1035,Z3935,Z1035,Z1035⟩,Z1741,Z2488,(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3256,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1074 6),Z3982,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1796 u107 107),Z2537⟩,⟨⟨(R u65 Z403 65),Z3505,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1269,Z4110,Z1269,Z1269⟩,(R u70 Z1951 70),Z2689⟩,⟨⟨Z682,Z3710,Z682,Z682⟩,(R Z1453 u61 61),Z2156,Z2800⟩,⟨⟨(R u91 Z926 91),Z3866,(R u91 Z926 91),(R u91 Z926 91)⟩,(R (R u32 Z1610 32) u64 64),Z2363,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z141,(R u112 Z3307 112),Z141,Z141⟩,⟨(R u7 Z1113 7),Z4006,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1836,Z2579⟩,⟨⟨(R Z471 u76 76),Z3550,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨Z1306,Z4138,Z1306,Z1306⟩,(R u71 Z1994 71),Z2707⟩,⟨⟨(R u1 Z802 1),Z3745,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1480 u125 125),Z2263,(R Z2831 u56 56)⟩,⟨⟨Z972,Z3896,Z972,Z972⟩,(R u65 Z1681 65),(R u112 Z2410 112),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3341,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1150 71),Z4043,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1875 u5 5),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z612,Z3596,Z612,Z612⟩,⟨(R u91 (R Z1369 u75 75) 91),Z4161,(R u91 (R Z1369 u75 75) 91),(R u91 (R Z1369 u75 75) 91)⟩,(R u112 Z2051 112),(R Z2747 u125 125)⟩,⟨⟨Z847,Z3787,Z847,Z847⟩,Z1499,Z2304,Z2850⟩,⟨⟨Z1000,Z3921,Z1000,Z1000⟩,Z1716,(R u112 Z2472 112),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3433,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1214 u96 96),Z4078,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u6 Z1915 6),Z2646⟩,⟨⟨(R u6 Z644 6),Z3641,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u12 Z1395 12),Z2117,Z2780⟩,⟨⟨Z882,Z3825,Z882,Z882⟩,(R u32 Z1543 32),Z2335,Z2897⟩,⟨⟨Z1043,Z3941,Z1043,Z1043⟩,Z1745,(R u57 Z2497 57),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3260 u125 125),Z35,Z35⟩,⟨(R u70 Z1086 70),Z3988,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1820 u44 44) u52 52),Z2551⟩,⟨⟨Z421,Z3512,Z421,Z421⟩,⟨Z1274,Z4116,Z1274,Z1274⟩,(R u7 Z1967 7),Z2693⟩,⟨⟨(R u71 Z726 71),Z3716,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1457,Z2165,Z2804⟩,⟨⟨(R u91 Z933 91),Z3875,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1640,(R u112 Z2368 112),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3319,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1122 7),Z4010,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1842,(R Z2588 u122 122)⟩,⟨⟨(R u12 (R u11 Z530 11) 12),Z3560,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,⟨(R Z1317 u122 122),(R Z4149 u56 56),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z2002 71),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z811 1),Z3756,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1484 32),Z2278,Z2836⟩,⟨⟨(R Z977 u52 52),Z3901,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1687,(R u112 Z2418 112),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3375,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1156 71),Z4047,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1883,Z2625⟩,⟨⟨Z619,Z3615,Z619,Z619⟩,⟨(R u91 (R Z1373 u75 75) 91),Z4165,(R u91 (R Z1373 u75 75) 91),(R u91 (R Z1373 u75 75) 91)⟩,(R u57 (R u43 Z2067 43) 57),(R Z2752 u125 125)⟩,⟨⟨Z858,Z3801,Z858,Z858⟩,Z1514,Z2311,Z2856⟩,⟨⟨Z1004,Z3927,Z1004,Z1004⟩,Z1722,(R u112 Z2480 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3441,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u57 Z1225 57),Z4084,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1923 6),Z2677⟩,⟨⟨(R u6 Z653 6),Z3654,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1416,Z2135,Z2784⟩,⟨⟨Z892,Z3837,Z892,Z892⟩,(R u91 Z1572 91),Z2346,Z2901⟩,⟨⟨(R Z1053 u69 69),Z3952,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u43 Z1751 43),(R u57 Z2505 57),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R Z3237 u59 59) u61 61),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R u6 Z1060 6),Z3968,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u43 Z1763 43),(R u121 Z2522 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3488,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u121 Z1251 121),Z4089,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1940 70),Z2682⟩,⟨⟨(R u70 Z668 70),Z3670,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1434,(R (R Z2143 u44 44) u58 58),Z2790⟩,⟨⟨Z898,Z3858,Z898,Z898⟩,(R u91 Z1579 91),(R u112 Z2356 112),Z2907⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u112 Z3293 112),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1097 70),Z3997,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1826,(R Z2566 u58 58)⟩,⟨⟨(R Z446 u9 9),Z3522,(R Z446 u9 9),(R Z446 u9 9)⟩,⟨(R Z1292 u58 58),Z4121,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1976 7),Z2698⟩,⟨⟨(R u32 (R u12 Z751 12) 32),Z3733,(R u32 (R u12 Z751 12) 32),(R u32 (R u12 Z751 12) 32)⟩,Z1466,(R u43 Z2181 43),Z2819⟩,⟨⟨Z947,Z3880,Z947,Z947⟩,(R u1 Z1653 1),Z2380,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3327,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u7 Z1130 7),Z4032,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1850,Z2594⟩,⟨⟨Z580,Z3568,Z580,Z580⟩,⟨(R u91 Z1349 91),(R Z4154 u56 56),(R u91 Z1349 91),(R u91 Z1349 91)⟩,(R (R Z2035 u48 48) u56 56),Z2729⟩,⟨⟨(R u65 Z830 65),Z3776,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1490,Z2294,Z2841⟩,⟨⟨Z990,Z3908,Z990,Z990⟩,Z1699,(R u112 Z2463 112),Z3096⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3384,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1186 u56 56),Z4056,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1892,Z2633⟩,⟨⟨(R Z631 u69 69),Z3621,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1388 32),(R u57 Z2081 57),Z2761⟩,⟨⟨Z870,Z3811,Z870,Z870⟩,(R Z1528 u96 96),(R Z2323 u125 125),Z2888⟩,⟨⟨(R Z1027 u5 5),(R Z3932 u56 56),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1731,(R u112 Z2485 112),Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3246,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u6 Z1069 6),Z3976,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1778,(R u121 Z2529 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3498,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4107,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u70 Z1947 70),Z2686⟩,⟨⟨(R u70 Z676 70),Z3696,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1450 u61 61),Z2150,Z2794⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3862,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u32 Z1595 32),Z2360,Z2911⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3301,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1103 70),Z4003,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1831,Z2571⟩,⟨⟨Z466,Z3545,Z466,Z466⟩,⟨Z1296,Z4135,Z1296,Z1296⟩,(R u71 Z1988 71),Z2703⟩,⟨⟨(R u1 Z795 1),Z3741,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1477 u125 125),(R (R (R u43 Z2191 43) u44 44) u59 59),Z2824⟩,⟨⟨Z954,Z3884,Z954,Z954⟩,(R u65 Z1675 65),Z2396,(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3335,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z1144 71),Z4039,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1866,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z607,Z3591,Z607,Z607⟩,⟨(R u91 Z1357 91),(R Z4158 u56 56),(R u91 Z1357 91),(R u91 Z1357 91)⟩,(R u112 Z2045 112),Z2738⟩,⟨⟨(R u65 Z837 65),Z3783,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1494 32),(R Z2301 u61 61),Z2846⟩,⟨⟨Z995,Z3916,Z995,Z995⟩,Z1707,(R u112 Z2468 112),(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3390,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1202,Z4060,Z1202,Z1202⟩,(R Z1903 u69 69),Z2643⟩,⟨⟨(R u6 Z638 6),Z3629,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 (R u12 Z1392 12) 32),(R u121 Z2107 121),(R Z2776 u56 56)⟩,⟨⟨Z876,Z3820,Z876,Z876⟩,(R Z1533 u96 96),(R Z2328 u125 125),Z2893⟩,⟨⟨Z1037,Z3936,Z1037,Z1037⟩,Z1742,(R u57 Z2490 57),(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3257,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u6 Z1076 6),Z3983,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1797 u107 107),Z2541⟩,⟨⟨(R u65 Z411 65),Z3508,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1270,Z4111,Z1270,Z1270⟩,Z1952,Z2690⟩,⟨⟨(R u71 Z714 71),Z3712,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1454 u61 61),Z2158,Z2801⟩,⟨⟨Z928,Z3868,Z928,Z928⟩,(R (R u32 Z1611 32) u64 64),Z2365,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z3312 u96 96),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u7 Z1116 7),(R Z4007 u56 56),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1837,Z2580⟩,⟨⟨(R Z473 u76 76),Z3553,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨Z1307,Z4139,Z1307,Z1307⟩,(R u71 Z1997 71),Z2710⟩,⟨⟨(R u1 Z804 1),Z3746,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1481,(R u112 Z2266 112),Z2833⟩,⟨⟨(R Z973 u52 52),Z3898,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u65 Z1682 65),(R u112 Z2411 112),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3351,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u71 Z1152 71),(R Z4044 u56 56),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1876 u5 5),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z613,Z3611,Z613,Z613⟩,⟨(R u91 Z1370 91),(R Z4162 u56 56),(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u112 Z2054 112),(R Z2748 u125 125)⟩,⟨⟨Z849,Z3789,Z849,Z849⟩,Z1500,Z2306,Z2853⟩,⟨⟨Z1001,Z3922,Z1001,Z1001⟩,Z1718,(R u112 Z2473 112),Z3158⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3434,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1215 u96 96),Z4079,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u6 Z1918 6),Z2674⟩,⟨⟨(R u6 Z648 6),Z3651,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1403 91),Z2122,Z2781⟩,⟨⟨Z884,Z3830,Z884,Z884⟩,Z1549,Z2336,Z2898⟩,⟨⟨Z1045,Z3942,Z1045,Z1045⟩,Z1746,(R u57 Z2499 57),(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3261 u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u70 Z1089 70),Z3991,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1822 u52 52),Z2560⟩,⟨⟨(R u12 Z433 12),Z3514,(R u12 Z433 12),(R u12 Z433 12)⟩,⟨Z1275,Z4117,Z1275,Z1275⟩,(R u7 Z1968 7),Z2694⟩,⟨⟨(R u71 Z727 71),Z3718,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1459,(R Z2166 u122 122),Z2805⟩,⟨⟨(R u91 Z935 91),Z3876,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u1 Z1644 1),(R u112 Z2369 112),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3320,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u7 Z1124 7),Z4011,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1846,(R Z2589 u122 122)⟩,⟨⟨(R u12 (R u11 Z532 11) 12),Z3561,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,⟨(R Z1318 u122 122),Z4150,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z2003 71),(R Z2724 u61 61)⟩,⟨⟨(R u65 Z821 65),Z3757,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1485 32),Z2281,Z2837⟩,⟨⟨Z978,Z3902,Z978,Z978⟩,Z1693,Z2422,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3376,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1158,Z4049,Z1158,Z1158⟩,Z1884,Z2627⟩,⟨⟨Z622,Z3616,Z622,Z622⟩,⟨(R u91 (R Z1374 u75 75) 91),Z4166,(R u91 (R Z1374 u75 75) 91),(R u91 (R Z1374 u75 75) 91)⟩,(R u57 Z2070 57),Z2753⟩,⟨⟨Z860,Z3803,Z860,Z860⟩,Z1516,Z2313,Z2857⟩,⟨⟨Z1013,Z3928,Z1013,Z1013⟩,Z1724,(R u112 Z2481 112),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z315,Z3443,Z315,Z315⟩,⟨(R u57 Z1234 57),Z4085,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1924 6),Z2678⟩,⟨⟨Z656,Z3656,Z656,Z656⟩,(R (R Z1427 u76 76) u96 96),(R (R Z2138 u44 44) u58 58),Z2785⟩,⟨⟨Z894,Z3839,Z894,Z894⟩,(R u91 Z1573 91),Z2348,Z2902⟩,⟨⟨(R Z1054 u69 69),Z3956,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1752,(R u57 Z2506 57),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3242,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u6 Z1063 6),Z3970,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1769 u3 3),(R u121 Z2523 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3489,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u121 Z1252 121),Z4102,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1941 70),Z2683⟩,⟨⟨(R u70 Z670 70),Z3682,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1439,Z2145,Z2791⟩,⟨⟨Z902,Z3859,Z902,Z902⟩,(R Z1584 u96 96),(R u112 Z2357 112),Z2908⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3295,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1099 70),Z3998,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1827,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z453,Z3524,Z453,Z453⟩,⟨(R Z1293 u58 58),Z4122,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1977 7),Z2699⟩,⟨⟨(R u112 Z769 112),Z3735,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1468,(R u43 (R u11 Z2183 11) 43),Z2820⟩,⟨⟨Z951,Z3881,Z951,Z951⟩,Z1661,Z2382,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3328,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1132,Z4034,Z1132,Z1132⟩,Z1851,Z2606⟩,⟨⟨Z590,Z3569,Z590,Z590⟩,⟨(R u91 Z1350 91),Z4155,(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R u112 Z2039 112),Z2730⟩,⟨⟨(R u65 Z832 65),Z3778,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1491,(R Z2297 u61 61),Z2843⟩,⟨⟨Z991,Z3911,Z991,Z991⟩,Z1701,(R u112 Z2464 112),Z3097⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),Z3385,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,⟨Z1190,Z4057,Z1190,Z1190⟩,Z1895,Z2639⟩,⟨⟨(R Z632 u69 69),Z3623,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u12 Z1389 12),(R u121 Z2096 121),Z2762⟩,⟨⟨Z872,Z3816,Z872,Z872⟩,(R Z1529 u96 96),(R Z2325 u125 125),Z2890⟩,⟨⟨Z1032,Z3933,Z1032,Z1032⟩,Z1733,(R u112 Z2486 112),Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3247,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u6 Z1071 6),Z3978,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1784,(R u121 Z2531 121)⟩,⟨⟨(R u65 Z399 65),Z3500,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u121 Z1260 121),Z4108,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1949 70),Z2687⟩,⟨⟨(R u70 Z677 70),Z3707,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1451 u61 61),Z2152,Z2796⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3863,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R u32 Z1601 32),Z2361,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u112 Z3302 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,Z4004,Z1105,Z1105⟩,Z1833,Z2573⟩,⟨⟨(R Z468 u76 76),Z3546,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨Z1297,(R Z4136 u56 56),Z1297,Z1297⟩,(R u71 Z1991 71),Z2704⟩,⟨⟨(R u1 Z798 1),Z3742,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1478 u125 125),(R u112 Z2260 112),(R Z2829 u56 56)⟩,⟨⟨Z957,Z3885,Z957,Z957⟩,(R u65 Z1676 65),(R u43 Z2399 43),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3337,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u71 Z1146 71),Z4041,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1869,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z609,Z3593,Z609,Z609⟩,⟨(R u91 Z1359 91),Z4159,(R u91 Z1359 91),(R u91 Z1359 91)⟩,(R u112 Z2048 112),Z2742⟩,⟨⟨Z840,Z3784,Z840,Z840⟩,(R u32 Z1496 32),(R Z2302 u61 61),Z2847⟩,⟨⟨Z998,Z3917,Z998,Z998⟩,Z1710,(R u112 Z2469 112),(R Z3101 u122 122)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3412,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1210 u96 96),Z4061,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1905,Z2644⟩,⟨⟨(R u6 Z641 6),Z3633,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1393 32),(R u121 Z2109 121),(R Z2777 u56 56)⟩,⟨⟨Z878,Z3823,Z878,Z878⟩,Z1534,Z2329,Z2894⟩,⟨⟨Z1039,Z3937,Z1039,Z1039⟩,Z1743,(R u57 Z2493 57),(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3258 u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u6 Z1077 6),Z3984,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1798 u107 107),Z2547⟩,⟨⟨(R u65 Z412 65),Z3509,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1271,Z4112,Z1271,Z1271⟩,Z1958,Z2691⟩,⟨⟨(R u71 Z720 71),Z3713,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1455,Z2161,Z2802⟩,⟨⟨(R u91 Z929 91),Z3873,(R u91 Z929 91),(R u91 Z929 91)⟩,(R (R u32 Z1612 32) u64 64),(R u112 Z2366 112),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3317,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u7 Z1118 7),(R Z4008 u56 56),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1839,Z2583⟩,⟨⟨(R u12 (R u11 Z528 11) 12),Z3555,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,⟨Z1312,Z4147,Z1312,Z1312⟩,(R u71 Z1999 71),Z2712⟩,⟨⟨(R u1 Z806 1),Z3749,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1482 32),(R (R Z2273 u76 76) u107 107),Z2834⟩,⟨⟨(R Z975 u52 52),Z3899,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u65 Z1684 65),(R u112 Z2412 112),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3372,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u71 Z1153 71),Z4045,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1880,(R Z2620 u59 59)⟩,⟨⟨Z616,Z3613,Z616,Z616⟩,⟨(R u91 (R Z1371 u75 75) 91),(R Z4163 u56 56),(R u91 (R Z1371 u75 75) 91),(R u91 (R Z1371 u75 75) 91)⟩,Z2060,(R Z2750 u125 125)⟩,⟨⟨Z854,Z3791,Z854,Z854⟩,Z1512,Z2307,Z2854⟩,⟨⟨Z1002,Z3925,Z1002,Z1002⟩,Z1720,(R u112 Z2475 112),Z3178⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3436,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1216,Z4081,Z1216,Z1216⟩,(R u6 Z1920 6),Z2675⟩,⟨⟨(R u6 Z650 6),Z3652,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1405 91),Z2124,Z2782⟩,⟨⟨Z886,Z3833,Z886,Z886⟩,(R (R Z1560 u15 15) u27 27),Z2337,Z2899⟩,⟨⟨Z1048,Z3946,Z1048,Z1048⟩,(R u43 Z1748 43),(R u57 Z2502 57),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3263 u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u70 Z1091 70),Z3992,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u12 Z434 12),Z3515,(R u12 Z434 12),(R u12 Z434 12)⟩,⟨Z1277,Z4118,Z1277,Z1277⟩,(R u7 Z1971 7),Z2695⟩,⟨⟨(R u71 Z732 71),Z3719,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1460,(R Z2167 u122 122),Z2806⟩,⟨⟨Z937,Z3877,Z937,Z937⟩,(R u1 Z1647 1),(R u112 Z2371 112),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3321,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u7 Z1126 7),Z4012,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1847,(R Z2591 u122 122)⟩,⟨⟨(R u12 (R u11 Z535 11) 12),Z3563,(R u12 (R u11 Z535 11) 12),(R u12 (R u11 Z535 11) 12)⟩,⟨(R Z1319 u122 122),Z4151,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z2004 71),(R Z2725 u61 61)⟩,⟨⟨(R u65 Z824 65),Z3763,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1486,Z2283,Z2838⟩,⟨⟨Z981,Z3905,Z981,Z981⟩,Z1695,Z2424,Z3083⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3378,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1163,Z4051,Z1163,Z1163⟩,Z1886,Z2629⟩,⟨⟨Z625,Z3617,Z625,Z625⟩,⟨Z1375,Z4167,Z1375,Z1375⟩,(R u57 Z2072 57),Z2758⟩,⟨⟨Z863,Z3805,Z863,Z863⟩,Z1517,Z2315,Z2858⟩,⟨⟨Z1019,Z3929,Z1019,Z1019⟩,Z1725,(R u112 Z2482 112),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3445,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R (R Z1237 u9 9) u27 27),(R Z4086 u56 56),(R (R Z1237 u9 9) u27 27),(R (R Z1237 u9 9) u27 27)⟩,(R u6 Z1925 6),Z2679⟩,⟨⟨(R u70 Z661 70),Z3658,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1428,(R (R Z2140 u44 44) u58 58),Z2786⟩,⟨⟨Z895,Z3840,Z895,Z895⟩,Z1575,(R Z2351 u48 48),Z2903⟩,⟨⟨(R Z1055 u69 69),Z3958,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u43 Z1754 43),Z2511,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
