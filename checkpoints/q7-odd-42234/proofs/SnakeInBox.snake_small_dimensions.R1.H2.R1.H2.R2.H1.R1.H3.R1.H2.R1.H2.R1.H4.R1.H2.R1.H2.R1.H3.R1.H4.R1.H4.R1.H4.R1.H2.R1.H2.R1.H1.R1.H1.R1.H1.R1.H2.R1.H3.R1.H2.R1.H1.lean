import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2438090 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3178833) (lf 548883) (lf 548883)) (lf 129204361732267) (lf 14161584323) (lf 15772459235)) (node (node (lf 100066162565266) (lf 126456722931776) (lf 100066162565266) (lf 100066162565266)) (lf 105564995944616) (lf 58829979623499) (lf 7047274569)) (node (lf 8117414157133615939732) (lf 12416524441) (lf 123709085573321) (lf 69826438291535)) (node (lf 125905424130211) (lf 69823216705583) (lf 1008927827197264028) (lf 141304224555201))) (node (node (node (lf 147339658756124) (lf 3219847) (lf 147339658756124) (lf 147339658756124)) (lf 7315234859) (lf 125907571876035) (lf 486444291670442020)) (node (node (lf 119307280490633) (lf 139652607492186) (lf 119307280490633) (lf 119307280490633)) (lf 12685090995) (lf 981897982156300482) (lf 61030211084331)) (node (lf 12819095707) (lf 103916399648923) (lf 123709622395033) (lf 811059)) (node (lf 56628540137507) (lf 140200551866551) (lf 6376087583) (lf 3293449))) (node (node (node (lf 3422740499) (lf 109962437656616) (lf 3422740499) (lf 3422740499)) (lf 15906349229) (lf 113812943986883) (lf 61029942616135)) (node (node (lf 120407194837147) (lf 1917034) (lf 120407194837147) (lf 120407194837147)) (lf 252231819058266134) (lf 14832771277) (lf 1071986469458690218)) (node (lf 123705863954589) (lf 11658630518499585654812) (lf 120410684874907) (lf 8389492796)) (node (lf 1035927981128999074) (lf 292768064398032928) (lf 1144037465621381278) (lf 3227925))) (node (node (node (lf 85772108734610) (lf 138550679928886) (lf 85772108734610) (lf 85772108734610)) (lf 12819226795) (lf 128106595147973) (lf 128108608413863)) (node (lf 2214830101) (lf 31339772715033) (lf 14027448523) (lf 130307900350637)) (node (lf 6644097059) (lf 16980091053) (lf 6510321741) (lf 141304358953183)) (node (lf 101716168319113) (lf 141300197630113) (lf 8302034753247350751392) (lf 3309867)))) (node (node (node (node (lf 1597603) (lf 3342673) (lf 1597603) (lf 1597603)) (lf 102816082649251) (lf 15235342531) (lf 15504007363)) (node (node (lf 252215324504653832) (lf 139650862661696) (lf 252215324504653832) (lf 252215324504653832)) (lf 3691405331) (lf 12175328513094859710530) (lf 7047028777)) (node (lf 6375612447) (lf 34638710399027) (lf 123159329751240) (lf 140203773485287)) (node (lf 11611218085) (lf 96111964126363120197550110) (lf 1826911) (lf 141304157438144))) (node (node (node (lf 13691617436) (lf 105563317338136) (lf 13691617436) (lf 13691617436)) (lf 4094009381) (lf 1026932878649893058) (lf 128108474425509)) (node (node (lf 7969714099905612644488) (lf 1835104) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416491669) (lf 7315497035) (lf 495455339820105802)) (node (lf 14966841503) (lf 855787295844221082) (lf 1794139) (lf 2023603)) (node (lf 96218610196643) (lf 140200551833759) (lf 8523603999) (lf 3244301))) (node (node (node (lf 10403111059) (lf 1376296) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 113263121064130) (lf 61029808136231)) (node (node (lf 102815008776339) (lf 2080894) (lf 102815008776339) (lf 102815008776339)) (lf 105015642742935) (lf 15906611405) (lf 1941613)) (node (lf 123705863938201) (lf 106115557187741) (lf 990912328639266970) (lf 141304224653501)) (node (lf 57727112241161) (lf 106115691421857) (lf 53332622934096) (lf 3277079))) (node (node (node (lf 2080579607) (lf 119859250413626) (lf 2080579607) (lf 2080579607)) (lf 16040583343) (lf 119311039013061) (lf 135805726941351)) (node (lf 6241361941) (lf 4362543145) (lf 13893198023) (lf 139104127590573)) (node (lf 11476983971) (lf 35738356244535) (lf 68725987057693) (lf 141304358756543)) (node (lf 128105521160329) (lf 9445602264933595480224) (lf 9445746396616225063072) (lf 3277119)))) (node (node (node (node (lf 145140366901257) (lf 3318163) (lf 145140366901257) (lf 145140366901257)) (lf 837765199746654370) (lf 4899512387) (lf 8634112179769926238370)) (node (node (lf 84122774184073) (lf 128656283091016) (lf 84122774184073) (lf 84122774184073)) (lf 1532083) (lf 129206509478091) (lf 128108474212521)) (node (lf 4228112407) (lf 2287666513556575436826) (lf 6241689621) (lf 140203773485231)) (node (lf 1026915284316102818) (lf 140200686117051) (lf 53332690034719) (lf 3219847))) (node (node (node (lf 1695903) (lf 126454038577176) (lf 1695903) (lf 1695903)) (lf 11611234469) (lf 1630279) (lf 128108474179749)) (node (node (lf 7969822190145161560200) (lf 128658162139236) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101167016476820) (lf 6241755205) (lf 495454789460115498)) (node (lf 53328528793625) (lf 1548349) (lf 51683154018330) (lf 135255098540210)) (node (lf 127005338443943) (lf 9371810785588751483038) (lf 123710025195679) (lf 3162383))) (node (node (node (lf 7748434236364146507923) (lf 105565330604086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243495) (lf 1646665) (lf 495453140528185382)) (node (lf 837756402579759250) (lf 9076653869361651925142) (lf 6376005711) (lf 68726792478797)) (node (lf 1008911880453079196) (lf 16980091067) (lf 53332555817037) (lf 140754468700348)) (node (lf 97318121824421) (lf 106115691323553) (lf 123710025179297) (lf 3277083))) (node (node (node (lf 10256632915856673923090) (lf 128655343566906) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1369121227842879528) (lf 128107668971721) (lf 9076870068535266394278)) (node (lf 12684861595) (lf 12953526455) (lf 16040714439) (lf 1135037413930401964)) (node (lf 15235113123) (lf 35738356211759) (lf 123709890977997) (lf 1153061708850118878)) (node (lf 8560118009301034123400) (lf 4765294659) (lf 6778806339) (lf 3195205)))) (node (node (node (node (lf 13423018121) (lf 3285391) (lf 13423018121) (lf 13423018121)) (lf 1053944579064422562) (lf 6778593349) (lf 59930430971973)) (node (node (lf 88520954912905) (lf 123159932829786) (lf 88520954912905) (lf 88520954912905)) (lf 12282388643) (lf 120410416439491) (lf 128108407095464)) (node (lf 10805829783) (lf 270248416591036442) (lf 6174572564) (lf 1144045712696983726)) (node (lf 30239724216359) (lf 140200686117039) (lf 69825498701903) (lf 3350935))) (node (node (node (lf 1543675923) (lf 139648178307096) (lf 1543675923) (lf 1543675923)) (lf 12685025453) (lf 6912811079) (lf 1044961022799544484)) (node (node (lf 10404224882845128286226) (lf 128658296356966) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638307680279) (lf 13758980293) (lf 130307900137643)) (node (lf 10625612834976808796184) (lf 68723570860077) (lf 121510733439131) (lf 139654554501302)) (node (lf 127005875298467) (lf 35738356260897) (lf 140202699612319) (lf 3293455))) (node (node (node (lf 1243008891927830546) (lf 125356540198966) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 11879702695) (lf 468418346611163144) (lf 131407277777095)) (node (lf 1286173) (lf 1515577) (lf 7449731147) (lf 13429720636300764741676)) (node (lf 2885984291) (lf 12953559197) (lf 8389369947) (lf 8523726942)) (node (lf 128105521160359) (lf 106115557105825) (lf 141302345474257) (lf 3178789))) (node (node (node (lf 100615985488019) (lf 109964048269376) (lf 100615985488019) (lf 100615985488019)) (lf 106114751766697) (lf 8560262138234951729288) (lf 9076870067985174806694)) (node (lf 14832378013) (lf 106115288719513) (lf 53331750412365) (lf 69826438324327)) (node (lf 55528357437477) (lf 69823350956063) (lf 139103053766813) (lf 1148553160883421374)) (node (lf 58827831894059) (lf 6644392003) (lf 6913024035) (lf 3342663))))) (node (node (node (node (node (lf 141841429446674) (lf 3211601) (lf 141841429446674) (lf 141841429446674)) (lf 102815948431523) (lf 15235326147) (lf 15369789635)) (node (node (lf 1253401) (lf 128655746220096) (lf 1253401) (lf 1253401)) (lf 1466419) (lf 58829979639883) (lf 7047274537)) (node (lf 1302559) (lf 106115288604825) (lf 123709085556937) (lf 69826438291503)) (node (lf 11611185315) (lf 69823216705567) (lf 1135030266232520860) (lf 141304291885280))) (node (node (node (lf 1417373) (lf 92369177608216) (lf 1417373) (lf 1417373)) (lf 3288703013) (lf 125907840311491) (lf 486445941139210276)) (node (node (lf 119309428007061) (lf 125359358771296) (lf 119309428007061) (lf 119309428007061)) (lf 12013838485) (lf 1053955576194228418) (lf 59930565173323)) (node (lf 14966579355) (lf 103916399583387) (lf 15034163400) (lf 802866)) (node (lf 56628540203047) (lf 140200551866543) (lf 69825364451407) (lf 3326217))) (node (node (node (lf 10134659219) (lf 119858042454056) (lf 10134659219) (lf 10134659219)) (lf 8707709976289488486564) (lf 127007083520195) (lf 57731273252903)) (node (node (lf 102814874558611) (lf 138554169589866) (lf 102814874558611) (lf 102814874558611)) (lf 279253966913847318) (lf 15906513101) (lf 1071986469458493610)) (node (lf 106113677910169) (lf 11658900734477227884572) (lf 999920078253867210) (lf 8389361724)) (node (lf 1035927981531660455) (lf 292766964886405152) (lf 1144036915530023070) (lf 3277077))) (node (node (node (lf 1237015) (lf 139650191573046) (lf 1237015) (lf 1237015)) (lf 16040452267) (lf 128107132035271) (lf 131407143526599)) (node (lf 4093911069) (lf 3825655849) (lf 14027448519) (lf 139104127639757)) (node (lf 11208532131) (lf 16980091037) (lf 8389402717) (lf 141304358953151)) (node (lf 128105521160357) (lf 7121298999747529801888) (lf 9445746397716005191840) (lf 3309873)))) (node (node (node (node (lf 13020446866) (lf 3277149) (lf 13020446866) (lf 13020446866)) (lf 129204361715875) (lf 14161633475) (lf 15504007331)) (node (node (lf 252219172996694024) (lf 119860189937736) (lf 252219172996694024) (lf 252219172996694024)) (lf 3959840803) (lf 12175328519692063703115) (lf 128108608659657)) (node (lf 2080595991) (lf 33539064487963) (lf 14698569923) (lf 131407411994831)) (node (lf 125905692598437) (lf 106115691405495) (lf 6510338139) (lf 3162371))) (node (node (node (lf 647199) (lf 109961363914776) (lf 647199) (lf 647199)) (lf 7315365933) (lf 125357748953282) (lf 130307497681061)) (node (node (lf 7969822190145161576596) (lf 138553498501216) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12684927125) (lf 5436448837) (lf 495455339820105770)) (node (lf 8191210140627843104918) (lf 855787295844155546) (lf 51683221266506) (lf 1859795)) (node (lf 100616656707747) (lf 7084410014100092207262) (lf 105785658228184424664121374) (lf 3260685))) (node (node (node (lf 14161207443) (lf 138549740404776) (lf 14161207443) (lf 14161207443)) (lf 7449485359) (lf 126457260597442) (lf 495453140528414790)) (node (node (lf 120407194820755) (lf 139654889193596) (lf 120407194820755) (lf 120407194820755)) (lf 135801968320663) (lf 8707854109071898132676) (lf 68726792478821)) (node (lf 123708011454617) (lf 139101174472891) (lf 999919527894007962) (lf 141304224522429)) (node (lf 3837174995301750325284) (lf 141300197744829) (lf 53332622934048) (lf 3162395))) (node (node (node (lf 3691192343) (lf 123157785346106) (lf 3691192343) (lf 3691192343)) (lf 8781505959783715651750) (lf 128107132035269) (lf 131407143297191)) (node (lf 6241624093) (lf 4362543129) (lf 14966972619) (lf 1135037413930598604)) (node (lf 12013854883) (lf 35738356244527) (lf 8389369933) (lf 140204310388927)) (node (lf 6789194545579406164104) (lf 9445602264933327044768) (lf 1859683) (lf 3309887)))) (node (node (node (node (lf 145140367032329) (lf 3342687) (lf 145140367032329) (lf 145140367032329)) (lf 1053937981860438178) (lf 5167947843) (lf 1876069)) (node (node (lf 101715094462613) (lf 1638472) (lf 101715094462613) (lf 101715094462613)) (lf 1466531) (lf 120410282221763) (lf 128108541542600)) (node (lf 6375596055) (lf 279256166205636650) (lf 753732) (lf 140203773452495)) (node (lf 1368103) (lf 106115691372719) (lf 6510338127) (lf 3227907))) (node (node (node (lf 1695919) (lf 128653061865496) (lf 1695919) (lf 1695919)) (lf 12684992683) (lf 4899528771) (lf 130307497435301)) (node (node (lf 1269787) (lf 1867876) (lf 1269787) (lf 1269787)) (lf 103366039732372) (lf 7315497029) (lf 131407546245323)) (node (lf 53330676293663) (lf 35738222026797) (lf 122610379350219) (lf 17114783975)) (node (lf 127005875314855) (lf 9371810785588483047582) (lf 140202833862863) (lf 3211535))) (node (node (node (lf 1220629) (lf 109963377180726) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 44535120453701) (lf 495452590436827174)) (node (lf 981871590655615122) (lf 9076626847213796245654) (lf 7449747535) (lf 68726792478765)) (node (lf 1008911880453079192) (lf 139100906021037) (lf 68725987057755) (lf 139104060407996)) (node (lf 92919941079177) (lf 141300197744817) (lf 123710025113761) (lf 3178785))) (node (node (node (lf 87421443301523) (lf 1523770) (lf 87421443301523) (lf 87421443301523)) (lf 97318524526761) (lf 8560262142083443769540) (lf 8781695141208057757862)) (node (lf 14832345243) (lf 12416639145) (lf 16040845519) (lf 9298226494919463764140)) (node (lf 8338730055520019054755) (lf 35738356211743) (lf 139103322218715) (lf 1153061708850118846)) (node (lf 8560118009301034107016) (lf 5033730115) (lf 6778806307) (lf 3227973)))) (node (node (node (node (lf 13423149193) (lf 3309935) (lf 13423149193) (lf 13423149193)) (lf 1417261) (lf 6778626117) (lf 486445941139456068)) (node (node (lf 101715631349909) (lf 125358956118106) (lf 101715631349909) (lf 101715631349909)) (lf 12282388627) (lf 129206509461699) (lf 1925227)) (node (lf 12819112095) (lf 279255615845777434) (lf 770118) (lf 1076488969238724782)) (node (lf 56628003282983) (lf 140200686117023) (lf 69825498701855) (lf 3178761))) (node (node (node (lf 1812111379) (lf 100066832859176) (lf 1812111379) (lf 1812111379)) (lf 15906250925) (lf 6912794691) (lf 1062975421309026468)) (node (node (lf 10404368998033204142098) (lf 1884262) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 30239992635415) (lf 14832738507) (lf 131407411962059)) (node (lf 10625756950164884652056) (lf 68723570860061) (lf 122610245066955) (lf 2072701)) (node (lf 127005875364007) (lf 35738221944865) (lf 1144037465621479630) (lf 3326223))) (node (node (node (lf 10268876947) (lf 126456051843126) (lf 10268876947) (lf 10268876947)) (lf 12819243183) (lf 468418346611146760) (lf 131407277777063)) (node (lf 1946378261) (lf 35737953558569) (lf 6375989319) (lf 13429788191944845393964)) (node (lf 3422855203) (lf 16980123837) (lf 6241869853) (lf 8523726910)) (node (lf 128104447402121) (lf 141300197728433) (lf 141302345441441) (lf 3227941))) (node (node (node (lf 86871620378770) (lf 119859653066816) (lf 86871620378770) (lf 86871620378770)) (lf 97318457409704) (lf 8560262142083443769480) (lf 1908841)) (node (lf 12684861589) (lf 101717107875993) (lf 1513254010252525640) (lf 61030076833839)) (node (lf 1315075283132653602) (lf 34638576148527) (lf 139103322218701) (lf 141304359002337)) (node (lf 10994520702001000833058) (lf 441393450110713923) (lf 7181459523) (lf 3162443))))) (node (node (node (node (node (lf 1335443) (lf 3244369) (lf 1335443) (lf 1335443)) (lf 129204227498147) (lf 13624729795) (lf 15369789603)) (node (node (lf 18143619768341) (lf 1572928) (lf 18143619768341) (lf 18143619768341)) (lf 3959873587) (lf 58829979607107) (lf 7047258185)) (node (lf 2214846487) (lf 864792845495894168) (lf 114912791199944) (lf 13503516619794991923246)) (node (lf 125905692565667) (lf 69823216672815) (lf 1135028616763637916) (lf 141304291885248))) (node (node (node (lf 1679517) (lf 100065759117336) (lf 1679517) (lf 1679517)) (lf 4094042157) (lf 125907840344261) (lf 130307766132963)) (node (node (lf 119309428072601) (lf 126458870415456) (lf 119309428072601) (lf 119309428072601)) (lf 12685090981) (lf 1679437) (lf 59930565173291)) (node (lf 12819095703) (lf 105015911211163) (lf 15034163352) (lf 2023651)) (node (lf 10846928735012546469922) (lf 140200551866527) (lf 69825364451359) (lf 3178765))) (node (node (node (lf 10403094675) (lf 126455112319016) (lf 10403094675) (lf 10403094675)) (lf 1433647) (lf 127007486189767) (lf 61029808365639)) (node (node (lf 120407060603027) (lf 139653681234026) (lf 120407060603027) (lf 120407060603027)) (lf 105015777091751) (lf 14832738501) (lf 1062978719843958954)) (node (lf 123708011454623) (lf 12953559227) (lf 999920078253867162) (lf 68726725247036)) (node (lf 1035927981531652258) (lf 106115691421881) (lf 1843297) (lf 3162391))) (node (node (node (lf 1677910035) (lf 105565599039546) (lf 1677910035) (lf 1677910035)) (lf 12819226791) (lf 128107668906183) (lf 131407143526567)) (node (lf 6241394717) (lf 3825655833) (lf 14966989007) (lf 139104127639725)) (node (lf 11476967587) (lf 9298023808194401632412) (lf 6510321693) (lf 141304358887647)) (node (lf 128104447385737) (lf 9445602264933595545776) (lf 9445746397716005126304) (lf 3309881)))) (node (node (node (node (lf 40134926082057) (lf 3342685) (lf 40134926082057) (lf 40134926082057)) (lf 129205167055019) (lf 8338874188302428700867) (lf 15772442819)) (node (node (lf 252219172996677640) (lf 123158724870216) (lf 252219172996677640) (lf 252219172996677640)) (lf 3959840787) (lf 113813212455107) (lf 128108608659625)) (node (lf 4228112411) (lf 34638576115755) (lf 14698569875) (lf 131407411994799)) (node (lf 15369314469) (lf 106115691405487) (lf 53332690034767) (lf 3187075))) (node (node (node (lf 148439304618014) (lf 123155503644696) (lf 148439304618014) (lf 148439304618014)) (lf 3984766962290204688420) (lf 125358017388738) (lf 130307766132933)) (node (node (lf 7969822186296669536392) (lf 139653010145376) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366442500260) (lf 6241787981) (lf 495455339819909162)) (node (lf 1318945) (lf 846779546229620890) (lf 51683221266458) (lf 1859763)) (node (lf 127004935774371) (lf 9371810785588751548590) (lf 123710025195727) (lf 3293453))) (node (node (node (lf 12013756563) (lf 139649252048936) (lf 12013756563) (lf 12013756563)) (lf 4228243499) (lf 126457663258823) (lf 495453140528414758)) (node (lf 120409073901723) (lf 7010591510958326464662) (lf 1695823) (lf 59930565189709)) (node (lf 864779649745649816) (lf 12685107373) (lf 1810525) (lf 140754468831452)) (node (lf 3837174991453258285064) (lf 106115691389089) (lf 53332622835744) (lf 3195163))) (node (node (node (lf 3691175955) (lf 125356808634426) (lf 3691175955) (lf 3691175955)) (lf 35737416622121) (lf 128107668906181) (lf 135805189808295)) (node (lf 10805813403) (lf 3825541145) (lf 16040714443) (lf 1135037413930598572)) (node (lf 15235080355) (lf 35738356244511) (lf 8389369885) (lf 140204310257855)) (node (lf 8560118009301034123428) (lf 9445602263833815416992) (lf 6913040483) (lf 3350935)))) (node (node (node (node (lf 110512261243017) (lf 3342701) (lf 110512261243017) (lf 110512261243017)) (lf 1053944579064430763) (lf 6778560579) (lf 59930162520133)) (node (node (lf 119307280507029) (lf 138551887888456) (lf 119307280507029) (lf 119307280507029)) (lf 1466515) (lf 129206375243971) (lf 128108541542568)) (node (lf 6375858207) (lf 279256166205636634) (lf 753684) (lf 140203773452463)) (node (lf 30239321546787) (lf 106115691372703) (lf 8523620447) (lf 3260675))) (node (node (node (lf 13825851550) (lf 1245208) (lf 13825851550) (lf 13825851550)) (lf 15906218155) (lf 56629748359235) (lf 1062977070778040516)) (node (node (lf 50031738724379) (lf 138553766936676) (lf 50031738724379) (lf 50031738724379)) (lf 103366442385556) (lf 7315628109) (lf 131407546245291)) (node (lf 53330676293661) (lf 35738222026781) (lf 122610379350171) (lf 17114783927)) (node (lf 100617059360931) (lf 9371806279240076607646) (lf 140202833862815) (lf 3244303))) (node (node (node (lf 1677893651) (lf 119858981978166) (lf 1677893651) (lf 1677893651)) (lf 7449600047) (lf 468418346611163204) (lf 128108608643239)) (node (lf 981886983818403986) (lf 9076653869361651826838) (lf 5302214727) (lf 68726792429645)) (node (lf 1335331) (lf 139100906021021) (lf 53332555816989) (lf 2089087)) (node (lf 128104447402149) (lf 141300197744801) (lf 141302345490593) (lf 3211553))) (node (node (node (lf 100615582834835) (lf 138550948364346) (lf 100615582834835) (lf 100615582834835)) (lf 106114751783085) (lf 7969930299079227113608) (lf 9076843046387410583718)) (node (lf 10805813397) (lf 12416639129) (lf 8781650092566125297862) (lf 1135037413527748780)) (node (lf 1351717) (lf 69823350956087) (lf 123709890977949) (lf 1153061708849987774)) (node (lf 1400875) (lf 6644342851) (lf 7181492323) (lf 3342661)))) (node (node (node (node (lf 368669) (lf 3252619) (lf 368669) (lf 368669)) (lf 3288703019) (lf 11953940561512800755778) (lf 486445941139456036)) (node (node (lf 119307817394325) (lf 1785946) (lf 119307817394325) (lf 119307817394325)) (lf 12550824099) (lf 129207314800843) (lf 61030211084387)) (node (lf 14966595743) (lf 105016045559979) (lf 770070) (lf 1144045712696787118)) (node (lf 56628540153895) (lf 105015911309487) (lf 6376087631) (lf 3211529))) (node (node (node (lf 3422724115) (lf 102265856147496) (lf 3422724115) (lf 3422724115)) (lf 12684992677) (lf 6912860231) (lf 1062977070777794724)) (node (node (lf 87421711769747) (lf 138553901154406) (lf 87421711769747) (lf 87421711769747)) (lf 279253966913945638) (lf 15906480331) (lf 131407411765419)) (node (lf 10625756967207516225564) (lf 68723839311917) (lf 122610245066907) (lf 68726792364093)) (node (lf 819750800968704162) (lf 292768064666533936) (lf 1008928926708908190) (lf 3178773))) (node (node (node (lf 10537312403) (lf 128655075131446) (lf 10537312403) (lf 10537312403)) (lf 16040468655) (lf 114912455614661) (lf 135805324288199)) (node (lf 4093878299) (lf 35737953558553) (lf 7449731143) (lf 139104127639781)) (node (lf 2886000675) (lf 139101174472877) (lf 68725718605901) (lf 8523595838)) (node (lf 97318121808009) (lf 141300197728417) (lf 141302345375905) (lf 3309863))) (node (node (node (lf 100065759912082) (lf 123158187999296) (lf 100065759912082) (lf 100065759912082)) (lf 105564995961004) (lf 8560262142083443753096) (lf 7047274597)) (node (lf 14832345237) (lf 12953526441) (lf 1513262256791076940) (lf 69826438324303)) (node (lf 95119098552483) (lf 34638576148511) (lf 139103322218653) (lf 141304359002305)) (node (lf 10994736874783114616866) (lf 13356277955) (lf 7181459491) (lf 3195211))))) (node (node (node (node (node (lf 1597587) (lf 3260753) (lf 1597587) (lf 1597587)) (lf 129205167038635) (lf 14161600707) (lf 15772475619)) (node (node (lf 252219172996694036) (lf 138551351017536) (lf 252219172996694036) (lf 252219172996694036)) (lf 3691405347) (lf 12175256455500821782594) (lf 7047258153)) (node (lf 4228128799) (lf 1531963) (lf 123159329751244) (lf 13503584176538181550126)) (node (lf 15369281699) (lf 69823216672799) (lf 1135030266232406172) (lf 141304291655872))) (node (node (node (lf 1679533) (lf 102264782405656) (lf 1679533) (lf 1679533)) (lf 7315267629) (lf 112163609419970) (lf 128108474425541)) (node (node (lf 6789122479188201341064) (lf 128657893703776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12685090965) (lf 5167996997) (lf 61030076801067)) (node (lf 14966579351) (lf 855787295844221098) (lf 14564262040) (lf 2023635)) (node (lf 10847144907794660253730) (lf 140200551833775) (lf 8523604047) (lf 3195149))) (node (node (node (lf 14161191059) (lf 128654135607336) (lf 14161191059) (lf 14161191059)) (lf 3288719399) (lf 127007486173379) (lf 56631493189671)) (node (node (lf 120409073885339) (lf 2064508) (lf 120409073885339) (lf 120409073885339)) (lf 135802505339063) (lf 15906480325) (lf 1071985919098699946)) (node (lf 106113677893785) (lf 106115557187757) (lf 999920078253801626) (lf 141304224653533)) (node (lf 1384489) (lf 106115691421873) (lf 53332690051105) (lf 3211543))) (node (node (node (lf 30238650343447) (lf 109963645616186) (lf 30238650343447) (lf 30238650343447)) (lf 16040452263) (lf 128106595147913) (lf 135805726941383)) (node (lf 4093878293) (lf 35737953443865) (lf 16040730831) (lf 139104127590605)) (node (lf 15235063971) (lf 1564735) (lf 68725987057741) (lf 141304358887615)) (node (lf 128105521225897) (lf 9445602264933595545760) (lf 9445746397715736690848) (lf 3277117)))) (node (node (node (node (lf 145138219417609) (lf 3162463) (lf 145138219417609) (lf 145138219417609)) (lf 129205167022243) (lf 1613893) (lf 15772442787)) (node (node (lf 88520954929301) (lf 125357748158536) (lf 88520954929301) (lf 88520954929301)) (lf 1499315) (lf 120410416455883) (lf 128108608430249)) (node (lf 6375596059) (lf 32439015923739) (lf 119860928987282) (lf 140203773485263)) (node (lf 15369347237) (lf 106115691405471) (lf 69825498701915) (lf 3195139))) (node (node (node (lf 1433759) (lf 125354526933016) (lf 1433759) (lf 1433759)) (lf 11879686315) (lf 125358017413317) (lf 130307766132901)) (node (node (lf 7969822190145161576584) (lf 126459138850916) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103366442500244) (lf 7315529805) (lf 486447590205374506)) (node (lf 35736342749209) (lf 855786745484361882) (lf 50583642390554) (lf 1728691)) (node (lf 100617059377319) (lf 9371810785588751548574) (lf 140202833862875) (lf 3326221))) (node (node (node (lf 14161240211) (lf 102266795671606) (lf 14161240211) (lf 14161240211)) (lf 7449468971) (lf 126457663250626) (lf 468430992672604198)) (node (lf 120409073868947) (lf 9076653869361651925158) (lf 5436465223) (lf 59930565189677)) (node (lf 1008894837821505688) (lf 12685107357) (lf 6510321755) (lf 140754468831420)) (node (lf 3837174995301750308872) (lf 141300197744825) (lf 53332488618016) (lf 3244315))) (node (node (node (lf 3691241495) (lf 126456320278586) (lf 3691241495) (lf 3691241495)) (lf 35737416605737) (lf 128106595131529) (lf 9076870068535266394310)) (node (lf 10537361557) (lf 11511056563710617518104) (lf 14966972615) (lf 1067481769849749676)) (node (lf 12013887651) (lf 69823350956091) (lf 105181121531399715726917660) (lf 140203773386943)) (node (lf 8560118005452542083208) (lf 1597507) (lf 7181475939) (lf 3178821)))) (node (node (node (node (lf 11275534473) (lf 3244399) (lf 11275534473) (lf 11275534473)) (lf 1053944578930204834) (lf 5167980613) (lf 55531981545509)) (node (node (lf 119307817394327) (lf 139651399532616) (lf 119307817394327) (lf 119307817394327)) (lf 12550856883) (lf 129207314784459) (lf 128108541313192)) (node (lf 10805829787) (lf 279256166205571098) (lf 557076) (lf 1144045712696983758)) (node (lf 56627600613411) (lf 140200686117047) (lf 6510338079) (lf 3326211))) (node (node (node (lf 1204243) (lf 138548666662936) (lf 1204243) (lf 1204243)) (lf 11879686309) (lf 5302198343) (lf 1062977070778040484)) (node (node (lf 50031738707987) (lf 139653278580836) (lf 50031738707987) (lf 50031738707987)) (lf 1499191) (lf 14027432139) (lf 130307900334283)) (node (lf 53330676293657) (lf 68723839311931) (lf 121510733439179) (lf 16577781943)) (node (lf 127005338427555) (lf 1581121) (lf 140202699612367) (lf 3260687))) (node (node (node (lf 1946361877) (lf 123157516910646) (lf 1946361877) (lf 1946361877)) (lf 11879702699) (lf 468414498119122952) (lf 135805726957799)) (node (lf 981886983952621714) (lf 9076653868811560468630) (lf 6375989323) (lf 68726792429613)) (node (lf 2617548835) (lf 12953559213) (lf 6241869901) (lf 69826438225983)) (node (lf 128104984289447) (lf 141300197728441) (lf 141302345474265) (lf 3277089))) (node (node (node (lf 100615985504407) (lf 139650460008506) (lf 100615985504407) (lf 100615985504407)) (lf 106114751783081) (lf 8560226109437932765320) (lf 9076870068535266164902)) (node (lf 12684894365) (lf 106115288719529) (lf 1712209) (lf 1957999)) (node (lf 55528088969251) (lf 69823350956079) (lf 139103053766861) (lf 1153061708313116862)) (node (lf 58827831877675) (lf 5033746499) (lf 6913024067) (lf 3162439)))) (node (node (node (node (lf 630813) (lf 3187075) (lf 630813) (lf 630813)) (lf 4094009387) (lf 112713432342723) (lf 468429893160960036)) (node (node (lf 101715094446217) (lf 138553095848026) (lf 101715094446217) (lf 101715094446217)) (lf 12550824083) (lf 129207314768067) (lf 61030211084363)) (node (lf 10671579287) (lf 105016045559963) (lf 573462) (lf 1144045712428351662)) (node (lf 56628003266595) (lf 105015911309471) (lf 8523604059) (lf 3227913))) (node (node (node (lf 1812127763) (lf 105564391079976) (lf 1812127763) (lf 1812127763)) (lf 15906218149) (lf 12027736546106405347394) (lf 1892455)) (node (node (lf 102815008792731) (lf 139653412798566) (lf 102815008792731) (lf 102815008792731)) (lf 279253966913945622) (lf 14027432133) (lf 1071986469458690250)) (node (lf 106113677910173) (lf 68723839311901) (lf 122610245001371) (lf 8389492828)) (node (lf 1035923583082487970) (lf 292768064666533920) (lf 1144037465621479582) (lf 3195157))) (node (node (node (lf 10537345173) (lf 1490998) (lf 10537345173) (lf 10537345173)) (lf 11745452199) (lf 119310502125765) (lf 135805324288167)) (node (lf 6241361947) (lf 4362543159) (lf 7449862223) (lf 130307900350669)) (node (lf 3422871587) (lf 139101174472861) (lf 68725718605853) (lf 141304358953199)) (node (lf 128104984289445) (lf 141300197695649) (lf 9445746397716005191888) (lf 3195179))) (node (node (node (lf 100066162573463) (lf 125357211287616) (lf 100066162573463) (lf 100066162573463)) (lf 105564995961000) (lf 1663051) (lf 57731273498665)) (node (lf 14832607389) (lf 12953526425) (lf 114912858317001) (lf 69826438324271)) (node (lf 11342749859) (lf 69823216705591) (lf 1135030266232520908) (lf 141304358772929)) (node (lf 102816082665643) (lf 13624713411) (lf 15504023779) (lf 3342667))))))
set_option maxRecDepth 524288 in
private def p2438090 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2abe212863c955b1b7c35f84b90c692aae09183289553081c19347b18f6200b2553c2350425285e21c8a16954b095412982bc95470e1c550c59b0eb91eb601088110f592a7e2cf851a953b1cbc194478f8f1e000a3f9c81d0fe52a6e10683268fe320843f84a99802a029a0b5c16b02d20c9a54bc9970ce12a563848778952717541f148eb89f623ac0164a91841e0c9a547c18d0f75291e14f8a46951b045c076814e9517103c27b847495130cc43a04a1380c60b32376c32f064e03c447846eb8dd6009c376481f809e284a3fbc81f0fed2a1e0d982ce950b0a141bf83149507238c3ad8a8186de214253fc1b905ad0ebe01280230ddd0eb62a1824101e2242401442d5875e00bc1d642cd85aa1ca4166496f8e6e25ba071c5690e86038c2e54a7d870e29ee2d4875c93e3182c39b89f094f315ec2be802883c3078c0f0847c94ef164c2e684cf0a3529d633e864e94e70ac415680fb00c129c61ca807705a129be4388337110529b61428a6b86d20af2534c4191115299e0c0863694cb0ea43ba4a638a8a151c20584a294c317b42f788b88f63207c3d84a5f87fe128a52ec7790ee20e443c44a5b8862296a3e4c02d00e21edc40c87c894b7018c28f4a59851e0aba52bc7090ee129562fa86f91419294e300863493d7001c02489ea94a3063431d4a4f831a07aa526c04d01a1115620c845494970c0c1f14a4986ce1d6a523c0490651291600681cc948717fc39b866e948318a43984a3f886228f62c5851a94770a543984a398b1e1d6251bc5ff031a1a3431c4a3586de1d6a287c0050012143a519c2bf120a0af23dac7b5005928c621c851e945f17f43914a2d8b1627ea515c6f90eb128a61bf875c944f1df44d04a258b161472511c2910e6128861488326943f0abc159818d060928762078512943705d430e4a198c0224fa50bc5f50c95244e3078912942b0a5c19343b98772172a509c6110e6128462078474941f1b2430d4a0d833a1932505c6070d7d184600280070c212826204840308ed281e14785ff0e61281609b85ca940710c423a4a0180c6162428e49ff8a2a27f602982ae93f701ac28e49f98832144a48ec685123927de207851693eb0cc43a94131826217324f9c1b90cf127c60dc867493df153c28a49ed8ae61d424f5c4a30a9527a62a6851493cf184439849e58df2192a4f1c5630a29278614282be93bf1be432649d980d627624eec28d0e45276e365874093b30da415f49d78bde1b3420d861a93ab014c158478f90421e3a3d3c7a70059274e218851e93a301ac28f49cf8452088c1e149cd8df2262a4e5c6f7032619324e4c5950eb11e963d28020938f0cc43a1481b8ac61cfa3c6c68510351e2e3c6878a938b10e428d49c38d961cfa4e0c6c90e7d26fe1cb83ea9037106430d4705805a1c143dc881110351fee40f87fa937b0ffc25c842c93770bdc4dcc1b303e124de1af8936936f130c25f8634936b0bdc16749b1936226ce2bd86e70e9926c64a2874d0e9e15f449b46f3899200a42be86f2935f131421349ad898a10b24d4c9a50dce1ba44d449ab8bfe18e24d4c8f50052269e1af8750934b1d343a7835d11e90236006808c9347046409283e891eb15e447a49a1872e1dd24cfc303029602ba4cec35b055d266e222866e93331b2431a49978dee1d624cac5eb032619e24c9c58b0b9526462188678931f0dfc4ad498d84960f024c5c3750eb526260c98670930f064c169498586ea1d723f4c02d07121edc40c87e893070dbc3ae49818c021cc23e2c7c5103e1f4a4b2c4d112c9203e40f880e92ff09dc1f147bb85220d141564799805a1e643dd497d8b1614b24bdc0cf0a9525e6067832e92ef0d2c3a849758e021d624b9c6c90e8125c639a83971275252e1c5894a92df06cc338496d852e0e84194496b8e261dc24b4c7030eb5259e132803492cb134c3ac4963850a0af23e5c81f0f952586148832892bf04a41d9495d8eba137c3ad47cd90421f324adc5950eb92566246840c92af1cdc49d495586ce1d724a9c35b0ea1254628d84dd0eb1253e2cf875c929b0d44194494b852e0b424a4c5f50c99251e19b8742928b1ba401449438b121d624a0c39111c924fe1478730927b163c3ae493b851e0bc41684939893e152a49bc35d005124d614782f305a524ce141872292631df43a6492f8dba1d3a496c43d0a36137c325492b8862146a494c5f50e45249e37c875a8b3b167421e851a924b1df4491c35b0e9d24862fb8722923f1314014491d8832187a48dc5ed0c39242625d8908923318e431b84c7084d245e278890e922b1c5427880349227083c36349118bde1b2c354490f84d200d2486c5ef0d61242e104832e921312f43a6490783fe0caa482c06f00da2372481c0530a292406067854491ff0e3c19448fd80d60afa47dc19d057923e626486be91ef1ccc303873091eb15dc01448f386aa23a2478c6c10d8e09043d9c4bd00511e9e3d9879180421e443d3478b8f16000a477c60d093e1b12476c00300421e2c40f87a491d71ec440f880091d31b94371802891cf12742db854291cb0a441a2832891ab1cb439488d491c70dfc3ad488d88322232470c44111bf126420648dd8342068c46dc003005a1e3c41087b291b31ecc01648d7850a1c8a46ac1b30ce9234e0c6863891a32144467c2e910752336459867d1175) (ReplayFast.packedGroup 6 0xcba21bc5a7086e146a615c0b102320202614c6fd0f61309e2748678984b0e1c15f81130eb9308e258873e984300ec05c47e78f2e1f9a1e2c2b1078a0aca60fc4d9183b0fcc2434c1b8bf21c8a60cc7270ee1305e037851c86831e5c3f38340982b16e42a14c13938e0aca608c345064d303e12e827a95430e0c5504c0d8f0227b2605c77b0ee112b625584ad0a25302660383bf01ca038428a4c0781d6039c28a4c058b161722601c41511b5300609a85650b95021e035808697ff1ca41c8877f0b5e1dd25fec7810ea12fee0d7839305992fe61c28aa50eb52fde10686c097eb16245754bf386ea0af25f8c6170a2d2fbe39f87230c2a144a5f6c5870a852fae09280a697d317d446b44e388f2138c23e4be7883610544764afd8e162bf25f2c12107552f8e37086df00512f860ce85f705822f7e036879297bb10ec21e88da97b70d841b18028923f1d3c3a6836106c6247a5ecc36706512f5e2c4851a97ab0ff42274bd3865208cc1974bd1822e17825e7c961065a09845534bcd831a18da5e5c2bf176e0dcc3d84bc9823a05325e3c3a1064d2f160c68bc38dc21b7c15682b101f600a25e0c6d70e812efe17f87ba977b1c4c3bc4bbb8c12182c0054bb989b6045446c4bb7857e094416044338866147a5dac62f0c62132a57ec72d15f9168e2d189749767168c3ac4bb1887e147a5d4cba911b12ebe20284e908912e9e2be875097172e2c360435f86be15f45d34bad881e2eae0298516928b1b9c4a24ba996c21c8a4f2c5f513c92e9e1af8b4106ba29e25d2c0211011155e2ab8512974715a45d0c33b0e852e7e3698740973b0b9c09b83c0832f17e40cb864c97370ffc25c842897331e7c3d44b978866146a5cac0ad015e03d40a84b938d7e2e463a3854289c7138c2834b8f95e615225c3cb870a852e36286829b0e612e262aa8b88971707d41894b89816a14b24c8c19313212e1e0918548970b04e43d587d69707173425685ca970306ec33c4b7f833a258a5bec6dd0ea52dee36e863a96f307d43604b7786721d04110831296eb0e0c1c088d8965b0a145964b738eba0e041c187430e7e17244b28339095e1e9a085c313062e0a3405d403f821600fc05d4b718bda19fc30f4b6f807214725b6c03f0a3907f635381fc92a3169c4a84b6b8b4e25d24b2c59912c9104e3d8841311b12da63a8874f0dd223d25b3c41908ad2d963d888d9167a145402b805508271e94209878e96c7137428d4b618be617c43c74b5f8c0218da5aec7b111b21ed43c987a5167a104a5adc16904212d662a68a1c96af22241b4886296ab165428e4b538832145a5a8c24b04a6072a5a7c3f50e45104e209851292cb25942e44b4d8832188a4d3c579134d2d2e30782050d812d2609983be968f04741f44b458c021b8431d4b43801a116a1d6c7510e9a0eb42a24b2186be15dc2bc8b20968323a43a74b3f8dfe1d6a59ec5650ac21e4259dc1650c751b6e36d8b398042205259bc3830eb9114e22985c8966b17ec3914b338fee1fba598c26d0f4d2cbe1bf88fa965b0dfc15f4b2b89e21122594c9fb10bd2c9e1c183810f4d2c6e0bc833304de07dc58d4b25816e23b2591c7bf0f512c8647489370e9d2c7e2f685ef10de1c244384b1d9146162c44d4b11962202e258dc6cf04592c662f685f300050d7e3a6875106be23a258bc299037d2c56484840d098e13143a647c5820a02d405b81390f8a01c2001c4d5087e000c3fc4b138ac2106c2894b118f9a2362587cb0f0b2a167c44c4b0f915a162c4504b0d84021b0a585c4e509de11ea584c20f0dd920ee584883b05da2092584c2e505c6208a583c85d0d962162582c11d029d2c0e131826702e52c060db867895ff00cc2758afd8d8e20441084afb824e01fa284c4e50a112be6277844e93bf17d44ef4aeb95022baa57bc36f06fe2142540c75d14522a02578caf1118a1b2c45b4af59452217a579c12301a12bc64628ae9116d2bbe5308aed8d96186a575c865130a213a574c5ef0c352b9e46086cb11652b96279871f15c700bc2e04ae18c1e16fe14987308b7716fc01885ba95bf049c03d4add8c1219ba56dc2af056a0a4c0c84ad984f608ec11786c095af19c433c84650d3129fe01280d0936317b439148218d7e204437a481d85620abc11e81909033127c20648118d7e08d43634807850a0da416d88fa8ffb05e448d47ed8f0226c23efc73714fd00863f6802080071fb400147a38fda1e8a016c81100591e8640887a08f5720643d5479790321e5a3cac8190f291f6e40c88068f2720743c947c1903a1f6a3dfc81d0f811e7e40e879e8f7320843fe47b790421f7a3d7c8210f7d00b63dc802c8f571edc01640218f5e00823d4c7a900411e5e3d5802080071e5c00147958f2a000a3c9c79300052b4e1728ad295ab17bc391481f809a207a4f5c50d13d529d62f68a74955b18045564a7f853229fa566c73715992a1e39b8a8694e30be4538494d85222532503c737140d289e39a8a2694bf12e452f4ad380d60b0c0c989d30ced2b460bf818904252b3e390828702f61872566c297150d2b2e30086df0c6d2b2600a80ae958f12742a14ac5893a1b12561c4ff08e92b0624e86be957f1274303870b0d7d2af624e84f4951f0bf45474abb870a1d6a55cc01501612ade35a8636956b167c3ac4ab38d721522558c7330ee5)) (q (ReplayFast.packedGroup 6 0x4a45554da98e521cb433a8add04ce06f26d3c6c50d7e098c1084da38d7e368c3614da586d21f1e16f8a3280e301c402c87af0f8d368e3078da184c208426cfc5770af236765ed8b40995b32b43a64d9b8012126c1094d99892e00a42ba80c10a89365e003807a9b2b1c543bc410d8a9e04326bdc11f1af5364e07a814c9b1704a46c54d9186ce253a22ac68508a9363e34586709b1b031c1964d8b824215126c4c06f0a3d179e0a585e698430054292410f8a5e14ac0878c209b0f06bc4da4d85835a07ba26cc75d0eb214ac12a84d90e092bb62f78aec9b0712ec2514d81824a0eaa6bfc54b0a8603cc0684d7d8046161a6bdc04901a122662b18559113135e626085869aef138425b85069aeb26f42a5854301e613142c34d73835e0b3a6b7c3a71add35c638787709adf1c443b94d6d84d21c6a6b5c44f1ad311e423d84bf0859359e36486bf15cd33460928916963300540f94aef84ce00d238cc60d16311c5e34d8aee8cef03bc01446738cee19ca2c1c71700661c622bfc57f004a160a64dc72119352c662468cd08ffb19fc3fe400387ee000a1fcc3f916312bfe2798afe9603182c5804cc38c1e330a641c70919052fee17b8bfa978f0a5c5e34b5b84be2d6a645c1651915266e4cd8034989301246244d65881e18f26b1c5f70876192a6b0c37f12c52eb65d6863a99b7336c2894d5f800a061c5394d5d80a614626adc29d0e61356639a829707420b3a353c6a70e45355e2cc89749aab0c041584d538b1614aa6a8c18d05fa0ab26a7c7330e61089611482250395353614b89809a97018c5124a039406147a6a4c16503211f9e1a8875286871f9c1a14d4783220aca681cd030a31351610786c09a8706ac16743c38bde1e32138c3bf078609241384d418cfa246a69fc52508e9019e033808a9a7b101422441578be6055a69dc39705e20b3a69cc05306620aba69bc7030eb609446964bc186722f02620cc410a35089e113822b078534d625a84af0b9d34ce11282709a63166c697c3790eb934b62f6864c9a571b2c2f789db0c3a0cc40ba82ac82af055c30e4d2981ca0efa693c00501a134963ae81110a39348e19f856d0e85348619e8741044e0f0a20bc56b082e144a58bc2d1162e0b3268fc6c914a1347631a863b03c61a5a68dcbef0839346628587309a2f1e6440985aa9a2b0bcc1d082d09a2710743c9803d0a2d344617b8a8696c7137c5b149018a1a2402687c187056534361bb896882bf057c3914d0b866e1d02684c0610565341e19e83bc9a0b127c2a14d0380a60ad2150c2a5054218e448c8d0188021cc267fc6790cde076434c4cfd86a22df267dc2b1008629ca67cc0490a891026204844e99ef089c1de4cf585ae07641684cf38efa254a678ca1d08ed33be067832c99db014c6194ceb8aba1cfa674c6cb0c392e96396872505ee0b42070c0e1174a13ea673c5590e7d3396201842c99c7033c2a44ce197560aca66fc33113fb0a3c17889fc99bb0c0c0574cdb881e18d266cc0b1015e010c0404999881e266439f46778e4a19da044c2ed001a022266bc7370e6133562a6851297ab11ec5ea847c99a7113c20484050d7d334636f84230d7e13c42064ccf8716333407788e4999b0bc41574ccb86a22882638c73318e13326427887714aa21c2626c2d3189a0b42663c0fd135e331600380609987083c3624cbb85620ab407d8cba99830a441568cbf869a0d3c0144cbd8526181415882ad0c6e18e407d84c7197709040144cb9853a0a7c0054cb78e520ca419780ff046600a265ac269076a00c438e4cb38c0a18ea658c50d195f142c0054b11899203fc0144a3981da034a475c28b0e4504362c78a390a26106c20c852d0eba25942e4810d04aa23aa06fc5310a56043406f8b10995b23a41b18750995706c43384ca9888619d2653c39b0ee932963be871507321dca651c6030c0a002a650c7430b8e0efa64fc75b12ba041c12588d8993b1cdc338866f088606e40054c9b988a0a1c3c94c998042205436c4adf80962b7a64bc72f0e4e0b3c169812500f53256158804714e527d6175813713ea0efa649c3f10a350cae07f80f30655324625c84a0991f08e413e4c8d81e20342645c2310421322607e8060990f0a1456a4a4f85fa293a642c30d0e45320e30387330cf132062ca85c898ff1dec3a64c7d925a31ee21d8c7989160fea63bc51f09b614720bbc91b0ffa05da1afc78106bd31d60bc817782ee23b2566c2f707162b32639c39705ee0b325fbc6070e1a2fda638c7090ee52d0e0068b431886115a637c6d718db0cf43a04c6b8a3e064c03182d68b4301a42d0851c8abf0cfc2af874298d32c3c3ac4c2f837e099c6174c678ab2144a632c78307cd318e1ca807a89ef13dc23b498780c6261a630c59f0a391e6e3cd800e98bf0e843b94c5d86f21e9a4d0c7351341316e278877698b3158c2894c57866230fa62ac54318a713cc35f41098e1e16dc3bc4107820e04243ae4c5184b609f2627c3a10ef1313613281be9897296c16b4c49823e01ea623c1450bc1091e128824707792dee3008b7a988b0a243914c43899e13f2268c5cf09a213ea208c41111d9310621c84fa987f158c3a14c3d86a20aca61dc4150a2530e620d861b186f12d42894c358ab21d0a619c5590a2930c61d183268447088c1de4c2f84be1b02616c20d0746) (ReplayFast.packedGroup 6 0x3a4c45b4eb9800a03442a3803504d21db4580817f0d293ade004842b084e1814318802509723ac67588eb5825204842a34eb1800a00d44b380d104c2152439781729d4703bc0684df382fe05ca1e5c73102e61cd40e1431d863a00cc0188009081e0f2c30286311d46123c24e84ed09c213ac213846d08de1a2c3488df3076a0ec414c8eac9be73ac42ef85e10efe0eac14c8df31b270ab415982f51b2537ce1d582991be603dc0b9814d05920b145d580ac9d633ac4759cbdb0ea53ac675481c305260eac0028173042a008c11980d10a8a30641e782ac9d531cd41cb8e129d470c741e5803100663a8c1da8299076218c43028ea909e61afc6ed84251d593abe49b87529d5b380c752c2f10559376e14c8009084e376c7524eab842a05ca754c2990c6200c40028ea78a8e3a8675080d09d4b05cc01382149d470f2c318831d006200142db8e9d0a8603443978ea181de3a7e07882b287970c740198031137a0014004842d004a034474e83b1081e151c2d68e8b0ea60f2c3a64e9d8b6e151a74dc5891d331d745784e97916222bc4478e9588722792578caf111953a4e530875b0c3e3a4645886f9115d3a3674688ca9d1f187c45a4e89919616544554e738b2a2292737c8c90b2a22a2736c8bb0872224a735c1c302e5298653088b10bea22ba18ec31d081e39ac2d68e831d1539ae736831d081e39bc739846d08c211ac3458e891cd63a2e74588c69d1b31644564e8b98b222a2744ccc30b0613d2739c6310c0a0c7414e8009084e39cc25c8cc30a8e160c192865b02e539ae2ef85e107aa39aa743c8a90b2a39ea736c31d137a330c73685ad1cee3a0e3a9874d06961e1a736c40f063a26f40048e830e56330c14e867b0a8e39b419285831cf3196c0b981751cf13a162ca88a29d07330c2a185ad0fce39de73b88c69d031ce43984e7f8ac6228a73ec2ad05660c040304e7b8eba232273cc8c1116617bc30f4e7795ce39c640d88a8863b16dc18e8e6f9cde123c6e94e6f8a8e0c7c3a9431d9cde18c430285b707420a74019831d12d639c434881c302e60c942a3854509da3062738c6310c0a0a7400484270d2e12e42a38325063e39c218ec6310c0a16dc1c883a1053a00cc3b387891ce611b4235868b0d2210942f081c302e60c74101802901ea0aca739c6310c0a0a740048427097212fc2a384f5064a112c33081729cdf16dc737831f137a151a737c5b71cde25ac34a869308d611b42ef8e729ceb158c43e4e7382fe0a744de8d750a8e1cac1928e71855a07640b9496b8e6625aa737c5b700121d9c4de8e6d885a10ac25f846109e939ae2478dd30f0939a61aa80289ccf16c408d85e088d311a425f84269ccb250c2a14e63818e03ec1964e6184561e9a6c6ccbf1b19397e092811f065d397608f80490101396e33e8d2c9a0b142c6824ba7831a0bf415a47ed8f022e9c3f6419b83361bec3264c3d852230f272cc41f08ee12dc2064e098052380c7044d8582fe361272bce0d0e61395614a800a9ca71cb41584e378bfe06b471b4e518bfe19bc33c868d0379393e2ff868d03022462726c1890569392e33c86730bfe1a62592c5ff0d1a19c205ac0b516493926685884e9c8f26f423b4dd58bfe3752722c3a90b6a1de2721c1af05ad39061d38e3f875200d271ec1af05992356347844311a9302e2d98c0a9c7709dc0f54e39875201e416b4dc38e26370a71bc68d0ce938d617b8e069c670e2c1944e3199a23442717c60b03720a3c4f8867909e6243c3ef8127006a2c0c0c38698921f13cc094890e839f088c13781ce9c5b0e541c980349c571c3438580349c531f043d44e27893e369a712c28f05e62a1a711c54f1409310e14782f31c0d116e22b8c4308b509f60f881ef046e09f2710c70f0ef1387e14782f31ae5387601280f50a0a178270dc8990e8529161768a449c3308dc13d4e17830e0ac270ac7130e2a00d2709c7890ee138460c78cbb0c75383e00d80ad014e176c2914d998b623662706c2950526002a705c6c30d7e05c41084c298dfe30a2704c05f055d381e0d9873705a50ee62ca85630e860ee44ad4e058ab214ba701c35906ae00a2700c5450a86031c24b80289bff14340054dfd86a62aa26fdc2f3051e32ea6fccdf910520b7c4124df985d60b944284df790660bac4414bc98bd22f242ef4c73992e06ac005491583661cdc1cb8c73136a01dc39688d5122a25ba6fac173055a37ce11982149be3254c11f84c90ddd37be0c086389bdb05fc1564b2b8ce22cac33a4deb830e18ea6f4c01708e9379e1058034927b0dbc49e4de586c20aca6f1c169042a00cc5818de18cf219c434584489bbf1c9c6eec7150ee5376e0dc81ab0d2d3766196812101a50d261a483470051375e3eb813a9bab1a2c4cd4dd38ea637461aa835300512ef639385b3177933de3ad895d0e092fce1158cf6844708a411142db85b60a1c0ca8bf29b9f1bdc51a4dcd8ee61dd41318dcb89e600d26e4c3251b41371e16c82b09b8b08ac1a04dc3888a19ca6e0c89f129e232a6dfc5ed0cfa186a674c5ef19d136f611f82b29b771dcc57782d69b7306345e68639098e32ea6dbc8c906ea22126dac241047e0ad256dc05f05fe2b6a6d9c563138536c647486c09b5f142c01488f50926150a668c73705a619d466886709b5b03cc6bd4dab87460c9c13187789557))) (q (q (ReplayFast.packedGroup 6 0x3d2630782050d893d0606080cb1e8200a27a3c11f01960b5c0b4800a9e8b22244e4887c9e87150c79c85489e832d2c0054f3f9d460aca79ec9bd006a1b0c2a4825f1af60b5a792c72f0e4e0b5c79282ce9e770b3c00581b500693ce60918ea29e6f1cdc398865505ad3a660dd82d695db2bc474c8aed160f21d41bf886095db2c1c1bf8aec9e6b21d44308837050a0dfc41d88fc9e6711b423585de95db2bb44364b07960e2162798c28506fe2a144718c2516ee257419d8aa50f4d2bb65768870960f21745838ae89e5f26b4796c9bd0a852e6e436836f10fd10a65cd8429098a150a795ce7312b6249c4534f299af633d2793c87106de220a792c2f515bd3c8e2db8f218b7200d25bfc8751096218444382e306d22dfa78fc36910fd3bc67788743138629ba78ec8bb0df2230278dc5ad09e925ee4bd800a9e33098412d82429e2f0a5c66b4f158b2a229a55ec5b70e1e2af26d1c2911b453c4e75d82071e231b04362849d0e3d3c3e192854a9e1b0ab415a8f0b852a018218ec50b06393c2617188fa9cab1cc45708e549e0f1cd449f431d800e127c18e4f058aea00a2781c2b3055a0bd403043c5878a380c03082ff05593c0607e80ff05653bb60188eec9dff0bcc7694efd80d6209a77dce03174d3ab61478eac9df305cc00549a98efa26a22f3c77f0bcd3bde39482ac9deb0bd47694ac5840a00d43078ac49da30a3c7684ef380a2002a5bfc87510c222f45bf884a9de321b44a3887e9ddf380c1574a5985e22962666ce0319993bb601983b49dd717ac33c8a609dbf0a6414d800a85ab2d6416a431d863a152a672cb8f0e7d243e5c7876f8e7e231a18ec0f30242034216ac2d5121e189c75d876f063a3b7c0948ce319ca3ba6210800a99cb3b7c094876f05aa243c3138ebb1dce339276fc76f05aa0c746e5cd051202002a6d1ccbf056533966e58da2921f1dbc16a89bd19ca243c6d1c6bf0d861cac192854899cb150c2a3872b064a1b123b7c2d50ede189c75d831d19ca04a457f803499cb0b543b786271d760c746828caf00162b1e2868ac7006932be090800b0a1a151253fcee714fe109a3b7c2d5063a26f475a876f006a32c42a18aff09e633940138da294ff009c6d3476f84d22c346d142d5863a29fc31882d506ce1dbc73d8901195e240476b85429d7f002c671c03509d6293e2868ce28edf3b7c1d1876f081e240476b85430a8e1cbc18f8ce08edb014c15942d58eda3b7c77483b50066297c18e8cb105aa29fc3188a4f0e52152475183c4949f0c7453f82d50eda3ba47758edf076a00cc52f8cb104ca09a43188eed149e11b423584251c06170475f8eee949f32c412d82650c621a5c17e8a4f1dde0064701842300160a5402d83c49ddf0ad475185489ddb189c3458ec70cf13bae65886271db133264378cc910793ba616a8a7f0c62103c1788bab1da53b9e25c83ff084d3b8675682f109723b4c75185468edb0b5453f831d07323b7c318862719623b84394876d0a86151425c8ea31dcb380c1594ee19dbe3b643b7c5b700690b5676f876f076200cc52f831d19620b5453f86311dc20b1c2a48ea31da53b863b7831d14fe189c658893f05a93b6e02e80508edf3b6c3b68a7f0c4e1dbc76f85b712ce3b3c33c8a5f0ed21d342c4831d19621cc42a4804d01663a8c57980f10c4e1cc4141863106ce24fc0058421056a1a5c18088c710be3b84771c9fb104d3b8618a833711093b7e0188a5f1d693b6e18e8edb196215142a1812114be3b7601983aa9db729fc3188627063a0ea439a8ed90e5e143476b8ea69db31cc42a28543009a3b5e1ff800a9dab00cc2e04ed3851e0ac2768c2f110393b3e2308ec69d9b0cc475e4ec787fa1122761c04900f53a6e18082ae94ff29fc3f38ec314fe0c7476389bd06ce103c33d8e9b120232bc2a14ec394fe26f418e8367074632c42a18e7b8b1239ea53fc9bd063a29fc7638cb11d86150a765c28f13393b1e4de8eb51d8d3b2665885489d8f00d4762c5b71962150a53fc9bd063a32c453f85431d861da43a64a7f937a0c7465885490a8629fc761c58906ce39ea75fc3cf1d7d3a8e0228ea294ff099413483990b5e1db4207867b14fe3b065308d47918e2b9c30d881b114529fe0178a7f1cce19e4347872d0c12339400580271d6e01146a34ebf879a17a275ecae70e8129fe215842f000e29fa75cc46b097e10ba75bc025004e0d92733c46107fa10aa5c7cae7118d0c7618e8009171e399c30286311d5e3adc01a80cd0252151c52f8497041e109c360868b0e3d3ade14e82651d6308240b94eaf87463a4e1d280349ccf2e3c18e8009081e26f421584611cce04a401a83a30fce19ec1b38cc31d35399e661829d06ce151c2a180cd064a1cac393803512ce09a41d18173160205d47494b8f80120014733872b0c4e10b44de8025171e150a733c31d1d6e11ac236840f1d7218c43458691084a3ac452f8ebb006a399c0948ebb006a04841b385451d7a3b0416a8eaf1d7d3b061b383950f0e1d3475fce871d193af63978ebb006a39041cd81c302e61af460c8eb30f113aee13482610d813ac67588ebb025200d44b38261052605ca75dc547018200d44b3826102e61cbc2a14eb9863a3adc2308009081e10b44de8eb5004a3ac4002803501a209a435f8eb90a921c9c580817506ce3a4e33d8a610c3e) (ReplayFast.packedGroup 6 0x2ce27bec2a70c62109c34b80251d6e39f260ac02f054e18c43138789182a1a442128f4102e63ab40e14f418d7a08142a380c1005130561538631081e1a5c5d58f7c87970b547c785b9054e378c54a802f0c62189c60a85450972032c7a0800b0d7a3e5c39483cb0d22109a7cbcf8f05aa0a9c6f186271ca9378e2dc802f006218c43138a5f0a861c9c397850d0ef2002c38d868b0cb6109c0b980271bc53e5607683e89f27214c4e2885a9f1f0a9c318862705aa3e342d78f8f0e4e14343bc8f891f22151c27680349f23034401280ed084e11b423585e09f1f3e342d782a70c62103c2a1854509723b9c751846d08d63ccc2f0877f01da053401480d1149a020c10d8037118e0acc19887430ad615b428b8b2300b13e362078e8a9f171cbc39381b505ad3e263978b0319613e1e7a58f8500523ddc01a4f85818a002a7c1c71100693cbe7738e799efe00d232ac3e507d20c0c546446f866210a64638c3f11510a9e21489ad0caa14343a68753085a10ac75c89bd004a11b41538f2f132e0a9c21486550e5626f423786c503ea26b43a983310e5e1c9c16a85b90a8e02cc7a3887306330c64714c28510bd3376714817a926322142eac36910bd03a628b80e90a2511be21489ad0caa143475c89bd085a0094215846d054e3cbc005872f0e4e1cac66e802f004e085401882d5081e19ec2dc87791cf21c6a153c655085a009c01289bd0a1a1cac4d682a70d7e1b1455e8da6854f10a432a89bd135a1434216802501a2151c2c4842b08de11b43a68e670ea61cbc39382d5054e16bc2ea87810b5a24c434a8f551e7b0bcc79d49318b12143439787270e5635d401a8aef19622c0c79282a519b22a02153c429135a1d343a98997085219544de89ad0a1a10b401280d10a8e1624215846f08da1d4c3a68e670e5e1c9c16a85b712621d940a88d751e7a01841538f3b19b13cf634a851d00c602a467a8e3d1e6f2984796c8d710bd35d601a8b010015195621489ad0caa2e1c0188a5f092e3aca6a3c06d17b92d9624b8bda8cab19545b28d75085226b416a842d085626f46a38025004e11b423785430a923d0c34a8a4d01a235ec2c485ad000a369c392874d06be3dbc2ea80a9150338f45408ee390c627ec41c4e3d9dc6213a5b2c65508520b5433d8e3d0d2611b42378b649b9b010c0054b65935a103c21689bd004a009c2a185491e8629340688d7b0b12373405980050b6e00d46d382450e2217ac39286c31e7a1d4c49881f506620544054885f1dc637e418c8317050a0a2c42b885b10b221444128dbf125a0db409b822716c938f66a38655885226b416a8f2d0caa16bc2d68a5f0a923d0c21680351e6e009434a80d11af6207c39c82f31c793cde216842b004a11b4237868f149a03446bd80050e9a3cdc3c085d501523dc6182881c8cab10a44d68f2d0b12195421689bd004a15247b080d10e9a1d8440f46558caa10a44d68cdd8e9a1d4c4cbc35b0f0d195621489ad1e5a0b542db8a5f0a923b3c399842d085600d401280270d1e329438a8a4d05022c0410b826b0caa1cc2214c2d5081e265c214872b0a1a26b4216842b1d7226f4012802708da11bc35f86c51efe369c55e8cdd1e5f16c47b84cdd8062322c286872f0e4e3cbc34a871f0b721dd42a38789022e047c7be8cdd00c13e062b188a49efb0bf41584f2f8dee1c245e8ce8d1cde1d6255ec0d11bce13cc2a34429957a26b479785b108521514236846b17a13cbe4cb8abd1aea26b416a8f2f0b5a3df434a80351f021c943968589137a15247618f549f0300d44de8f7f8d7e098c3624f7d9a8e265a6bac9ad0b5e3cb255ec9971a8e35d455e8dcc9eab3d5c4644ed5945221ca6e6c9ad085a26f401280270a922e1c579800515ca3b5255ec9971eaa351c34984611aea11ac55e82d50cf63732586c71116193a3e0d481729b9b16e420789ad085a26f401280270a923d0c5798a4d006a00143888da70d8617ac3928dcd0f120bf415782b1066205d430f8e8f1cfe1d0a7bdc02f0e3e3d027bcc02f0e3d3dde38882010d813dd601a8f738196002a7aac9971a8e1a5254ac7331529351e3038abf135a10b44de80270d8a2e1c6f38da6932f103c33d8f550a1a26b4216842b1d7226f4733802508da265c3478a611a8e3dc42c485af1ec13dc62a385e1022e03424cbc50d0e4e19ec34a8f710b123d742d785b10b5a00d46588b01132e23227aecb8f1eb93dc65c7854701a2045c2f08f5c9edf00d4761c1af059e0b5c17d8ec29edb2e3c20789bd0a8616bc7aec513118e39fc5748f5998b2229a7aac2d51eaa3d747ac4f6b9ebe2bc27b4c18905593d9e3c285e5022e05327accf59085a10ac75c89bd004a11b434785430a922e1c5798d7b103e39dc2d680350e722fec0d7878517920bec1664f65921e3d8e2b188a89ec323247afcf1d0eb13d762a6890e9eb32e3c207867b135a10ac4de868f0a8629842d7890f118e186c73f4f5585aa3d547ac4f5b89da297a7acc695081e19ec4d6842d137a00942a18549170e16246bd8a4d1e6e2bb27abcaf510e53d5616a86950e661a6423089ad085a26f401280270a8615247a18b870b5e3c8c526871516021cc43b98217032219543c4826b07b60aca7a9c8771112218c142836906213d464328f4f86ea213a7a6c5b11e653b563618ed504213d2e3078de70d81)) (q (ReplayFast.packedGroup 6 0x2212623c06b1659024e167809305ad26d62a38e4b01a10f5e3ac83d70df222f462c88a487af3d64461429b8eb21d7479386f918ad047608e83d707960a9c14d89b495d72bac2c485471e7e1ca41498ed8936b311c6648427094a009477389b50c6223247328f570b12151c0598ea3149a0acc1588dc70662395a732c8c91cca3a2e2c48f569ccb332477385471f22392e2868542936b332431889b4988f1a3462349b59dce109c01284bf136a23243c28bf50bbe17942a38527013a029452682b099931a2c34888c91e3a19ec664846b91c6217a14dc2a705aa0f2c1eb811d08d60a6c3468ee7084e12fc01288c91e3a112c2c187590b12151c27a8d7b1cca38be2868f8a85370f2c15382d50c4e18c408e846b0535255e024800a85371a5c39b829b12ae0a3c178893b1dc23b4c2e084ef1c5e37324abc427004a3b9c34b87371c96255a14dc40f0f0a3a2c21384bf004a3b9c34b87370536392e6bd85470b5a3b3c01a81bb1c963e242a4429b8e6e0a6c01a85ad1dbe177c2f282d1014a149a14dc7df0e6e06ec005829b05ad11ae1e583d7054e18c4207846d08d61a2c2128ead0f0a3d6c2ef85891ec12d5e5ab88769c1f1c9c5c34ddb90ea158c4354c5790de0dbc440411d87ae0f2c15382d50239311e4648b079e3a2bd642f88e310e529fe0938a7e957b0dd4432411d8062297c01786310c4e103c55e811d0d22109c01384bf042a376c74585b1028a311c2a380cb023e002c5c3872f02e6149c0ec81db1756029a53fc11f0a8d047655e803114be103c53f8427097e376c70788c90f0600bc013827b1e62151c2c4811d0eba2bd41f48b0718ae21aa798c783005e009c13d84a50166045c1f483eb06620b6472bc2ff1e6a30fc7984e0f8b62311c56c8547023e149c28b82ff00a6383a6edc78515b226d673789b494ff103c236846b0d1629fc6238d939d1a319678e89c9939222a253fc46b0062297c2078a7e957b00c452f802f0c62189c55e86911bb6002c2868b86957b00bc3188627157a319434b8ddb0e6e002c03c893a98cb18c42128eac957b00c452f802f0c62189c2078abd1bb6002c06585470b1216c44648de318ab260c4394abd8f0a103c7a68f5a94ff1e1456c8f5a8a773d1451a89c910d50f5e1e582a70c4e0b541eb853b157a1a2c3468abf081e3b9c2138a7f1e5e1afc7a484bf0dee303c62a8c650f060fa408e81170a8d319662381450a4e0bfc1f14c558f0a2b647468de3146a3d3c3ad4ad98b62151c08b85e4957b0f2c1538627157a3e82562cc6503ce0fa255ec3d707960a9c318862705aa1a442128d931cae1e0c56c8abd158a2cbe24e8c54958b0b5415386270c620f2c1eb853b0d22364c72b8783084a2b6455e85c1158909d6100827504852b8614282e3165d2b1615383cb0c4e151439c8731009b0134570800a957b1cbc2868dff1f2e00cc24e8c53158a1afc3628abd0a8e09ec7ca4ad9806200bc7bd871f15b20fa409f811d005215145a58dfe9caf0a9c1e5853b0c4e3e8c39c8e569f47364c235846d188e0a9c31886270e5e14346ff8f97093a16b47c885469b270f2c2078d931eb53e5e6f38f969b270f2c29d87851e6616244da453b9b2614ec153862705aa3df639b8abf1dce29fc79786c505321f7c7a381270a8d314e24e8c529b2714ec1eb82a70c621a5c5e8c28f05e60ab229dc3d707960a9c318840f08da11ac2128ead1eb61e142f485df0b620a3c6c943d787960a9c313853b1efa1a2c34683d7081e3b9c35f86f717a10f5e55f840f1dce109c7978025097e16c40a28c470a8e17942938d7b07ae2eac7074f7d87960a9c3138f7d1f413cc64358f3110ad3e86773842714fe1afc3628f7f004a001455e80310e3d3df67d0853a982b03c4526453b854e3adc7be853a936b2bac464453b9d6e109c1e58785136a103c7ad82a708d611b41e586271e6617a407b873906ca08cc362853b1ca926d6153862705aa30544da87371c060a3c17884b9059e196c35f49b5982a0a9c318862705aa3e8c34b8e0306ae0a3c77f84b91e861b146d3872702d226d27d1cc151f430a9c7cfc4251c053e7624e85ad0a853e6e50080509f2f1b045778ef8988f16c46234f7d8d16109a60ac3cb182a103c7adce8d1d0e378c1b78875077221aa6f1c88718b221f260aceb707961e1415384270c62189c16a846d08d63ccc2f485b10b5a03dc1b28bc904663bd417a86c1011e2bbc16643cb854e189c16a83cb0e9a1d4c60a8f5b1bc63e5c0788a4d0e621d847be4f99917624a44604f978a8a15242db8a5e9eb70a9c1e587530e9a189c7cb87651eb61afa7cbcc1507961d4c7bec5431eb712e45ed4c15854e0f2c3a687530c620b5420787270e5e143460a8f7d191a3d6c2c485b70eca3b3c6ba8b390d2e3cf428b885f00a6355471e82851f2e1c8c2fa883193f620c27cbc9fb10653e3e419892910613e2e01a8f8b00153d6e3bc8f5b0a8d3df639382a70c4e0b540848b391e5d305615383cb0e5e1c9c318862705aa103c2dc8de3152a305434b8ee70d8a151c7a389d11e832eac6aa49d1906a217c73689d0982b1d4c59cc42517b50f2e15386310c260b542078f8f005e16e46f1869b152a0f2c393872f0a1a1dd43bc800b182a1dfc7be846d08d61a4421285e104fe3d040a080290436090c19888c70e821d0c25a86d901d2) (ReplayFast.packedGroup 6 0x2a7a6cf051cde3d7a7a0cca314923cc279ec50b0a8a150c063849300513cce2a6847f0a853cc6067890117a60ca42a58f0501fe3cbe25d8586977316247af47b78f6e2ee2470c8e100153c862f284710bc5382617f8e089e3f049407e80509e373c147004a9b9d762a6a782c5711e093b3e36988ec9d83063c6d14eb98932002a758c499006935f60138d7c9d1b25841968261042539ee19e8b9e9cf3240c1594e67831e18ea6eec50b006a03342a54bbd97b63c0a57bcaf716ad2e6e438887710de21944e6884e8a731cbc29c8bd2970308e41354a939b460a441188a92965f21ac4a3887c920f0d4c4834af3851e3c0a578c759119502965ac80a495db16b42d880348cab158c42b42d58ac6229a139c32704ae0f92052c0a507fe142c2a180a507fe142c003827305aa15245c38c8d0ea50b5632a82d4958b1ccc6ee49dd93ba1e2a1ebcf1f10d90b5605283ff0a1615241398403165e3d0c5c3858905aa103c33d83d7158a231c5c78af10e821d745378ae917352b160038af301da008c64685890012103c562819111923d5c17882b4958b19ec576878315892bb62c485ad006a09dc1f182f715d92bae39b8b8087af002400383ff0a1615245798023042e03b45c38c8d0b12100c207863108420f5c5de88c9170e281c5754bbd9e862ef450382b505fe3b8a5deca071ead0f5e2c1869707ae00d45de8589053623225dec27707c6076413542738fce09cc32ac5af1f19189e198824284e702941ff8403165e142c2a480c7170e162416a82730c4e19545de841f0d3238942144bbd8cf6103c3138bbd006a0b5401481ff05222a4e65f83268cab0d1433d840f018e189c5de803505aa399c014841f0d3209dc32a82fd1525399e0ff8a2095272a4c1f246558f061952313c5890806142c00386311e2e2f24214c8c906432b643ae4273814a0ffc2018b2f0b12103c33d8f6b014a0ffc2018b2f0b06142c2a480c7170e0b54207842108461a5c1eb8029006a09cc21481ff04d60c840d787390c4d378e43f898510b1377e4fd8828911f22bc4e2888e885307fc214824291a32344684c2df05c620fa597c50b170e2cbc73c46278c4e1cc2548c29d1521047614e811c908b211437c8846977b16b47ae43d78b1216b41eb8e8c8cc33b34193465789de13cc33c4469840605ca214c1d504d50c8e005872f0e56198208ec20f065d029608e82d5014a13144d689af197e25840678f30814b0b5408e8f2f05221f9c527832308da11a421584270c4e18c40128027179210a434685230a4e0a045588bbd0f0a002c14880a50bca16b432b40a5813a029470b4bbd977a353a214c11d064611b42158631081e10a2216c2b301460ab2214c52705223d0434b43238646047416a8f2f149e1f9c214800b198639da214c323085610a42168027004a04743f382d51e5e293c33d8ab11a12377c6f1800b05220d141938a4f02ca2f226f1c68f05021e1479985ad0016195e148860b006a06dc104826b065e195c29e87309bbf2ef47b64d09823a0b547978a4f1e89338601a81b51b2510a62148323023a1f9c16a8f2f149e103c33d800b19863b02214c11d05aa3cbc5588323085a00947338eb9149e0a4420786950852002c661817f0b063c6c33087250e562f2479e85431cf62b666db885e956303342d885468cc3364c0d4803488530a442d785430a8e17842ef80cd0efe05347a0817f19610c8e3188627023a0b547978a4f0fce0a44214868b084e009425f8bc915622b6420782911e5e189c3458427149e18c40128bc915622324191858919c23c5c3304ce18b120a44658853d065e05a479286619bc6261442f43238d16293c3188427097e189c148840f0a86151c65880cd1a12338427a866106453386148865b064705cc1918ce09a1318c43138ecf1a112b6631887850c4e047452785df15b216b47678d090e62197c0058d939d6200d2684c7271aea3e2401a4ab18e66353c5de878915621dd46ef87131e412ef639985af177a151c6ca80cd00692f261488345177e3422214c11d0fce18c416a8f2f149e0a442078f310d2e109c5478025097e10a45e48f451b252f263c28f4117913cd635f8f7f0e3d10a608e82d51e5e293c3f38f310d2e18c41488427004a39f419884bf1e6a10a27a2ccc300153cd616a8f2f0d2e18c41488a8f081e16bc2a385e1019a3d040a64f318c620a442128cbf1b460c9c4b086770406002a797c291097226f465f8631064e25846d180cf0cee080c76b4ee194fe01ea571c03315c53b660dd82ce9ccb37346264e579106217445c8807108d22fe43b88bf109a222440388629b8f3d8c4634bf59f0222f259cc72f0a922e1c52642a786c20a9a582c2f9160a268208ecb5902392a1603b8034932f3cfc2a543cb90e6251c44242a78e6a0a3c49f850d1e0504761e5811d0e9a1d4c4cb82a71b8e0f2c08e874d0ea62ce416a878106623b9c213802510e623245428a0717ea150a542c8c9110a14344c185890016151c0598d7b0fbe2a1442f4dc78796371c153811d0ea60b5459c8ee7084e00944648f1d0d2e2c1c3ac85890a86151c393872f1e51371e6e382a7079604743a687531672189c16a89970ea60cc43a68781157e3b9c7be8f2f0d7e1b142d886f703ea151c0598f531c972a0c4394dc7854e0f2c08e87531672189c7d04cc99306)))) (q (q (q (ReplayFast.packedGroup 6 0x1e943fd8fa90f161c5c63e4fa9882a3e9e391828d05161e2a7d2c9031b4511a614e84689f470a741964b4782522d1a7d0c26106513e5e0ff83268ba317440a58de89f2b07d43584f91800a01827c6c2fd031207aa7c5c611053e1cc27c0c17504e3014c61e40e581ca09c27bec6d70c3a350e114874089a70a646a1445589ba134c22a479d897a150a22dc79d1006003c22d4f7b81fa3c040f182ae9c4f00243068e2682fb05f410282429edb0c0c0a583ec9ed7183424f88109ecf21bc4a388809ec3363424b86c49b1b0a446c680289613183c14e8b089e630a7c7984bc586ee2f12098c0210f2220240984f338e0210f4325413191b213ec0984f27984631bc69b856881c3153447a85150b96172410d80e09cd320646fe8e689e071ec42e6880109f52e862b68ba096a332fc148881986520c9c0638e108493308c5e241cb96a21d6c12482510395166630688188ad316642cd88d90f2215a419f87429d7f12d430d4e5b9c060a3c1c58ccf064e384610380289a530cfc694874298471b546118dbe89b717b437c8d370eae192c26d8b9a9c0323d47004d49892e132a683c26f1a0d31762b5851309661cfa507c67b081e283c05247eb8f220d0c5a488d8871308c46a440418a3a1c8c08880410a360ae40168bdd0fd60a2c1c44bc59a4631725cdc5a911b21e444e6c56d180e1d0a37cc41b0daa186a0d2c4d71839057e37c8e5b13ca249c4e684db06ee045401687dd02be0692583c4c70149053608b80ed02992a764e18f331221208e71682d08f6f009c708432b9bf63adc5e8432385d20bac411429b90e628d4442415d82ba2322126c24d0f6d0576316832302ba1b74300863b06560a6c1ad87b7831e23d45be429b8dba2e6c126c23d0dba18040c38bdb092e369a0aecb0706560c8c316828f049a0574179818d05622f441b18bdb128a15dc31d87250e56180c3028f431b9a123c67a89351b16259a126c28f05e20d6c156862f0443063c47a875282bb2c1c1478f1d06560c8c14d8f4f0b12315c79385f502ba1b244a2862f0af20d8c15980ef153a151a0aec32b1e9e3c9c14d86971e3a0c8c3168b9b17b615dc3a687870a06132c23f8c570cf617d435486b113ca277c110824d02ba1c8c18687b703f52e9646086a90bea22ea5cdc75316d215cc3c34b0786562c1a541ca8317352d9601885b114c52a7623f86a886570c8c195894506aa15e406386dd1e3a1d647a7858906ce2a742a244fd8c76063c0c388f51b4e2d945be432386462322235c54b01e62f8a191c32308d60a3c31684fd05e62e940c68601178a18ea5d2c18d17a20cc477f862d1e3a3d3c51a8367118e22143a086c90c76180c3028dcd174913f619184fd08d5399603a800a999b0a3c31d82b10e4a180c3028e6489fb3d844638601051e18b427e86f71ece3afc31d86bf031e061c24b80291e06002c664805d19993c0e37b85890eae3c0c7434f678d9218bc36f8d0b1d5a2212781c6011d7e18ec35f818f030e125c782800b19623c0a27ec75b146a1d641b38589051e18b44428e6f05e22f0c300828f1d7e13f431d82cf059a063c0c387271e0a33e40054f619e9e0e0c1c08f1d0cf6212445d88c1032e27945ee828d12510c8e19188729e073a54014446b86463c0c348846b10e52f0e3178bc29e13017c15a446b88d63d5c3ab885f050a212478488ba9eb7217c17188489e233c742354f03864618b434b8b0710e6231c0c68b450c0218ec36f86c90e7e342c2a68f030e5e2f1417e88849e073d5c44285891e063bea27ecc2f09fa06d47884f5980c628c251dc50d14753a56062854488af1e64404845689fb05a461744598f6a17e45f0445788ae116425584fc908f211c74a88409e0719dc2a249c9907a0b8c427462d8c5a0292191c32b0c5e0c8c36f8be3018e0a4465f8f01065a1ae452785490e5e142c196820f00150f1670085470e5e1ae41964323865618bc36483c50646272401284bd0992130c527829117923c0c19888c91eb22ee47a6cf4d0a8d3d663a08e891ebd27263788cbf1b463304011823505ea3d62191c5830d2e23246fd84bd0992130c5dc8322878b0cac3178f5b13920f143788025097a13245278bc8878b0d141488027004608d42258cef078927267b386f1004a12f426484c311923d844648f1d0a8e3d344e44f6785220d3411a832706ce3d3c4644f5b865618bc31686250d2e2a3c7ad86f1097a132426188c90b060c8c7b0c58906413d6e1488027004638441a682351b460c047acccef00c13d4e16b82cf05f23b82225c347046a0c9a191ca4f0a8e150c066850b089613d41914f4f9e3a1d6a7a6c7850bbe14847b34e33852e38ca671cce312013ae675c8ec49e8b0d4c47a4f2b873e0e7401a432b86563cac31487e7187a3d062a689029e570cac0528f130c753c7e1b38f2b0eb933be14f8cee9e271f9c0c788f49d7f142c7a04a49997e0ca2195ca490c020294148863b031a061c6178cb11e820cac6298f35092e14cc65f8a9b15563afa195c6011e823c4c7a2800b092e127414e820f02e606143608e0100521c7c75d832a9e270a7c0678f311202152c7898ebb092e12740148f1f00693d0624f840d0d7e13c479a4a49919229245dc82911e3a1cac7a04a499772029431d8f1d1492061c658818705223cc40c78f4d0a8a150c06380290926) (ReplayFast.packedGroup 6 0x1af635e88c69cff1cd43ba82691c7d1af602086bd1c731cd45074da584820aca67ac49d10411af60f180410eea1dc413486bd0e1e38fc507cfbd11751af645d8b8f1cd21cfc4d08ddb05aa2fa432a41e383c6231a269c2851b49078e0208e7f0efe22ec0f18b8f1e51078e0208e7f09a61a547d987670ebe078a102c03500ee0a3c67a41e39f7a22cc38886f70cf617b46968a0f0c96064c2188599006a3b7c1678cf51c72078c005860f02e61af41028f0514fd3ece0208fb30e6a3ef645985ed1f753ece02084d31f653ede08d8125015d3ece3bc88b30bda3ecc01a83a71f753ece2f683a91f7539fe4638f65118e010473f875f0ece1bdc3c4869511763edc68288730cf63eca7dbcd7d0a9a1bdc33d88730e7e1b247138fb3916617b46968f2d03263eda7bdc2fd02fe0ad26f9c2931be539fe3c484d3008239fc45e88b51f6217b43bc873513b53bbe17e8eee9cff1e24269869500823ecc39287270e521cd47bd85450a86125c45d8e7f0cee0bf41ab8f689cff3eec2f68e7f0e860cc417e82ae9f773cb44394f7b8a9a1d0c19888f91ef6161a47cc49711f13ece7d980409f731c6c3bc4fb39f661de27dbc2f71dbe0b3a7dac27907c53ece3c48fb18732265e1cd803489a70104269877f132e2e3c79488c69f5f140401884f51d3a26d423280ed0bc13ca64398a1b9a162212269c997171e298434a80410cf614a43c48faf09a6276c39f87411bb60ce450d44d380621cd417b877909a613b4658854b1d8a03cc5268f289f5f29845c787671d52276c7d6cdc70e7d265e01880410e1e12744cb8fab10421bd439588e71f5a1dfc6be4fad808212743878031132e3eac41087250ef21bd411f824100661a545e883aa9f57009426489b4932f1274020870f006600c435f86c30e561cb43078c8b042208cc4cb4f67874a002c798c50d1e612fd65fa8f669e5f045c01a4a8d87d20f9417f8a8d0a8a152c07c8f2e9adf22f443a88c30bea35ba7d4c1131a2d3cfe39586291e7e15127a6c1211d453aee3028218983f180475d8b798d82322c31d4a0d866e342c18986c916f1276e6b78874938726843bb88610dee28324bac4b1045203ac4ba83408d97270c38b89db0d9633a4258833101d608a419387a503ea1fec3558c1f0d5d3c5600384a285ab0b544614c4f8e6a313a786c3a70ee53bc618082b49cd33bc46ed8e7f05aa1b2c6858db310f935be46b886099df03cc2a5849d006931f61d18b090015315e39a8d6e981b1ca41574ab386022acc0564b078e52017c74d4ab383ca0ad2540c39b0b721dda2ccc50b0b31286e73f8bf518fa376a0aec78112a50106464815d008222ca479c8e90af223cc3a8437385be0dcc519415f840e33ba0a4c0cf00150106020815d0d261a5433d814906b60bf4606815f14c23c74540817d0ea61b241d78a1b0f762f441568b3908fe1aa478a8f56950329841ad8c0d05fa00545408753075e286c5df8bd1055a0ad414a8b390526002c6bb89bd097a1014377847504f23e3404e81c504ca0f8a540c2fd06b615dc47a818904f23e3475682ad05260714132825f07ca1d1c121415f808205241ad815d0d2a0bf4349867b02be05f43a986c9150205d4156872f07892a0648d88ba878b0d6c15682b505260f1250dc6c914350f161ad87530dc623a4372827500ba3d0c24f800a84eb031c5598d8c82fb0bf41ad88f50af20624786415f85fa0d6c00a815f0ea638ec474828f00be051c0808e5d1531057e5cd835b0aee23d43a3818904f23e3413a8ead02fa07120a4c04102ba1a540e3867b02921e1c5cd815e8293057434a81c70cf605240afca6102bd05260ae867b0d2a1a4c02081490ae63d340128eb30d920f14540817502fe246c62b8cb10eba16246828f850a892a061b18bd1150216246828e0d150734140128eb306c60ab415981d900ba03bc00585470c1e1ae40b943c58ae60094759836300460a440638e691b1a0f141308aec829319ec18081491e9a29845418bdb160e2f6c281835102920054290857308ea3eac26586c90e92286c7d48af90a162ce47a18d549f57123c249844e950715cc3a986c914363c745e882ad05222a0a7a6c57311d202947a6875282931484180805f02922ae27a6c573195a2f6c3a485031a9138ee3a98e9b1b3f017c4744c7386ce332a0afcf1d11762214460815f0eb12e6e6cf8cac8083010446449758e82348c391833d02b71ea40ad87c102f501060ae88b3008222ea406c1a91c75010602088c689b70084406856e8493142c2868c728083092426d83b70cf634dc3ae89750bda010226dc67b184634dc5cd85ed0eb63df426d4b9b8bda1c047be8b9a8edb083c0b945678ace1cfa124c76d02ba22ec459867b0492231a793c60f02e5092644288a91e4e09223b6c15d0cf61db42c488bb116609262f68f330bda1d643ae88850e06231c7be82488edb22ec0ae88b30eda19ec4638c231a6e21cc4428cc9178228d43808b9a81ef03d407b82ae9cc7209c4148947106d1db60ae88b30bda057433d86950d261db47318331197e0d3c2818f4d08fe125c5c78f1d1d7a1aa44614e6392020a447318b8f1e9e18741b3817512c2031c73e4e6392020a44682800b02fe083c73e8e6305651db6148854d0ae23c1428a8cbf03121db27d4c5710a06177a63ec5ed0e460a2c14686f90ada)) (q (ReplayFast.packedGroup 6 0x1a5c316812f0efe1ddc3b88a810e4a07e42a68fbf1e0907e62a28f211d460f241e68c0c825f01040268873025e1cd4677412f809a21cc677804103c6032c02680fb0ef20d9c439862d0cf639141478f070bd618943148ccd05b20bd41e5854d0a8a3cfc0598ea106620c5418b80370e820a2c46086a103f222ec44288350c960efc0978bdc81f7078c026862d01f62b041b287250e4e1ca410c88c686cb231c02680fb1582078c31683650e561cbc286818d0c4e11367508f890a8e13b438d436583c618b402680fb15821a441b28731031a0a4c14a863b17c21134005840d09261bc40118a4d16fd2f8627884ed081a002a560c031005e1c6a1b2c04d03c6010407d86030e5a032c47d84ed1ada128c3ba8025004e15c43bf83651e7d286e3bf89a081f7231c0f1862d01f61c94393872910e60634313863b0a861b2425e8cbb05fa286a10cc18d0c76189c2a184bd0a8a086478a8ea08433063431d86270a8615142478ea31b4a1bc207dc1e3009a032c31680410ee21de43bf80fb04322b040908be10e5e142c286800b030218ec6098eb5097a298a609cf050aea090473e4be18242078c3168b7f8c4e1512560c1e3019601043bf80fb0432259c560872f006a0984658818102e52b060f18691019601043bf80fb043218b40268731089a063414982950c76002c20684930de2008c5268a630c4f153468f421983c6032c026872b0c06181410c8121195e152c2b884a28433180c39688fb094615c475b8f3e81f701040f1862d01961dfc026803100660eac07d82190e5e32c40c081ab0c7605cc11a8214843300c40198f07075503ee0198031019601043bf81e3009a18b439586050c5208645e88eff1d6e323c75180fb0a8a00a42a6862683b31dfc653404d8082013438880cb03c618040ec8697158218b401a8b7f0a1614340058deb13d72f8c359857513d52dfe7e78200809b010406581e303b20134300862d005e2de43178be30dc215d406082011a0a151c393872f0a1a1ae47228e6b0015013602080cb03c618040ec8697158218b402687270e522dfc3178be30aea15147518e9e96ff180431d86bf0d82125c24f82311f0e3c142a2404d8082032c0f1860103b21a5c560862d0ef2307c75489670c5e15d4682804d0e5e143475085470d723be2026cd050e6201342a24ac18e1e127475d8f051f5d2a362a58f491ee519463878ac084033c146cc854283b3010406581e30c0218b47d88f051a0a0804328850d03b21c4401a800b030218ec5f186b313d703042a341d98ca2143439787270082032c0f186010c5a3ec47828d0504023f1c3bc8c1f0c5e27ac75a800b0d7205cc0ec8bc293d7307c36f860112ce37ec1d582611df1194602080cb03c618b47d886911e0a341410085430a8a125c6cc8ea30a0a00a406280ed01e2178429386511f061de460f862f1de119463008729006a002c0c08de71d1d0806316803100661c3c7ce849d16f22b1c39785470c5e3a82065c0cb0402078c31680410ca235b438d8267118e27ac5bf8cb11ec62a325bfcf071e9927ae392872b0e5a328c4d182d71e99268e02489eb0a9612ec2a246518ca208040f18041118e13b401980310c5a23ec4d18cb11b8e2a3639f89c38d9237aa4d1c54b0a8603cc2a68d7d149a0f2c3a1827b0e620cc43af876b151923ee395872d0c52152c2a18ea30a9a304a328c1e30c5a231c6e383cb0e86347c19882fd1f91189e0c58d1f0e861894313446b8a4a37a2065c1e31f9a1a4410080410e221c3c37b867b019622f443a80351096040c0cb846b0e6a1d7c3b5886116fe270c14282e3033a23ec5f0865106f610f43da446b84021bdc06588bd03c63f34348884b0cf6065c020870f0e2200d408188750c5a11ac430828505c6067447d82c10ca20dec6a340cb83c63f34348820100821c4438786010c5a3d4c39387290e6a1d7c01a8fc10c76322c70c88ef0d8a125c0c3818f001600a4065805d0a8a014407f807313460c146064f5383c6080402087110e1e180431680351f8218ec64588ef1caa14347e1446b8c020ea43ba878908d61cbc285850d14e2113c0058525002e11d46bb85070dbe130431d81631ea511ae30087311dbe34146be846a9fa308c44774fcf831e2d127e6c1e30402231c31680410e1e1c4434b8601006a29447e0c6c917c61acc39f80c10a9a151a235c49f1a0a11ac7134fb183162d12100c8c7008238e41008f4d90e633be7e088ba840301040f18e3919de18043168f4d1f621de43938729040215342a185451a0a125c7e6802f1d463e1c3178ee49f9b2de43178be301de3b92100c6010e7e1d0c36483310d7e1b045bc8497093e0804105802f1f0e00a4005805d055e014417f807e9e9b078c020862d0f1230643bb8771183e1ca4364862f0e7e1d042a683310a8a3d341594cef8c0200c4019849d0d8e1afc0fa86c917c63f341b387790e4e33bc4734fcd8e7e15346ed86550a8e0a147e5c0b306353f2639686290559347e68f873e96f318045bc4fc79f621de27e2c6c91ce13f0e0c3800a9f8323045f4885e9f7f1cfc3648e669d7712744084ea997c6307a71cc7351d521de235ecb450c763aec12141e3918e010434981e30d7a38e47df8e7f141d3efe018870f09da2e3c39f854d1e423a744dac0ed136938e602081e31c721dc27d9c2851361) (ReplayFast.packedGroup 6 0xa3c6674af7860e2bda0f4c5af03d1069625381a4994f1cac7c44ca585e23b2a64bc2931c2d32460198d9a983b129c60e4a398e66329208bc11714712d261ff8c90962309045884b1986062c621b6c36d16912d7e36e8b5e826704cc2e54c8587f6146c2c9848a8c8b1d643228722983f1bec0d189489833180436e824d0c6d305660a85431dce18e431e872d0dce32ea60ac72b0a16246227bc43109ed2abe3a48aaf17b52ca641a8e6f165120c6418885a982712f43774ba5969606340f981ef04ee07125bfc4bd0c692d560c68bd09697061c65e4b1f8c7210847064a839efe322c36249d989fa1de216ec28505ba2762539c28f0a1a142c64b846b14e52a0602280ef00c127fe14189fe94a30d6407e8c0c889b001c286844d0a9529065b4824917b5278e02f89449387352475948fb847e36d478582ac912f2d54453483384ca0712403c0311ef11af626486f48b7f18142df46b189c212dc28246a78526357a349c419112d18964f188a88bab05d40298ed288d7058c00543d7846e08f41f442498dce15dc3a641e795822a020c2c5431b5a152a097c8f50a6e1b947a440cb9a0a3dcc2a2404d809a04bc065862d03ce1cac1248ac11962061447a81f9030e3e2438d41858dd2061431d424983ce1cbc395804d008204bc06880cb0c5a306412483d70d2e17544a2862f0dce1d2431382b30a8e298c02f8d7709d211aa2eac50d0a161cac7e1863a87af1cac60c82490e4e1de4286850b0e5e26a41eb818d09fa18ec37387490c4e298a124c8f50e8e399a0f3c04d008204bc06589a903ce1bdc56085d50c4a0eb42a285430ece1d7c2768aef0492189c1478f4c8493150c23f80b3182a03c43988d7b0bd60b5c43982491cae32143584625809a04bc065862d03ce2b0447a85770dd2063c31245d58082013409780cb0c5a079c56086f713521a9c1d685450a861d9c3af80b31d4611fc2768807031a175439686bd0c75175634988850baa21ca403cf6f182a1d4c35ec6c917491a9e026812f019618b40f38ac111ea15dc374818b0c4b18ec3968603089a152c7518de4889b13b425141e7809a0104065844d03ce1892313c753128a18bc35e4625935221cc45d888510be201c42442498e62189c79f41e7809a079c02080cb0a861cd412483191d623b7c39886250ea600d42478bda889b01040f3854308fe01342a2812f01a2032c1d6862d089a063435387790e4a1ca431d89450e921af607782b28d4f1a443168041135202cc291818d1cba0d9c6c58ea30d261cb41418c150c762acc3648df910e61a9c350885c8d4f0c6c3538ba48d4323f441946938566189e19888731c520c52226c2491d4608160c68efe83cf013402080cb135218b447a86e903ce08141b0818f0c761cb430186051f920acc182827f80b6002a102c8f50dd215e44d4873504920c643b8803504fe1d2c10286bd1dbe29020f3c8f50dd218b40c5863b0e4a1dc43bc874b1e321af40f38fc881a31dec2b981e915820344393850d13da1dd464686931ad903462b9877b0759032e34a812f009a0104065850d0e5e1cac0688627158232c40bf844c8d2713b42a346278a1a142c5308fbb07af0c6400582f30e5e1cac0bf81ab1be9034647a857903120d8473e40cb825e18a409780d115821a5402680410e6a032c2a2854309da35b438d8ec3182a189c52640cb8d2a013447a836101950346097804d00820f5c2a280d10c533cdc43943d78d2a013447a8361031215340978a6107ae1c8a068c7350492207c64680d10c4f0ebc3a944fd80623b7218cc735074e1de2124c73507521de2102c031000e1264068854a825f013409786950dba180431684fc825f0134097862d0dba1804528412f809a0104349812f0ef615cc79081e90e1e1c4479785470d6631fa0f4c5730ef630641d6412f809a01041e68041025e1c44387804d0cf607a4395872f0a1614343138b9b0ece0814124800b02fe2a0c4748e7d1d660cc424b85470d8a02cc0fa831884931bdc436886f163e00d4005884f1a5a192c0818155034631145ee42058e4e0bcc10282488c4f1434397872b11ea15e429b86e50d8a322c1198e7c83d304bc02681e90a86125c3598eb283d3010409787110e1e01342a688f50dca2e6c07d836103121d7c43981e907af0a0c73c41e983d20f5c24f88ef0a9607d47e543d7806a395435d8a8c825f0134020812f079b1df4590412f809a04bc395872f0a16143418b83cd11d2002c0bf8a82879b3acc24b86be86cb12c475f43178e5623d429b8810825f01040268693025e2e6c39a80fb0ef2239c72041e983c607a41b483d7136222020f4c85b136221620f1c86d136221ba097c12f0a8a34144738543092e3acc47486b70d720304062800b006a06a46f9412f9736010447a85770e8e1d2c0c480a5169604bc018850719a61664005829505660ab402d81e91a7d04be0c4812f0ef21c947bb8ebb006904be78c83aa81f723d43a580cb83122f42026c8c7008203ec06581e3009a04bc50d8f4c825f21cc0978cef0a1a142c397872715820f2c2a681f91ada3cec717821985ea01ea0fcc50d0e5e13b46588547030e3a82097c87319de2b041478f070c060f2c47d854d09da3cfc75b84a281f7078c065804101f61cac285850d18321dfc439862d110a002c4e18d0a81f701040f180cb01f6))) (q (q (ReplayFast.packedGroup 6 0x28e42c486ca814b01a451c87150e660e642c4851b08622c0436580a51e160a7c33940a58b12146c218868b0dd60294580829111ca033c07046cb9152231c2b18fd918b1174e0828085170909be43e886b11562cbc6be828b1a4615ac767422d8e6a3c32113c67d0d9508962188bd68263114c28940e199622eec0058679081a097c29f832e80d301a44ca82450b12038433d88bb1ec61a0c424818d026222ec42f851d0a3627ec037806d106a2f74180801502aa2c32098c7351b15038646080690c26265412285b90b6e16244548885117617d4496851d0a3627146008063087610ac42f8735051e0e9c16880e105ae390c16c82f510e6064c4248835026e04c40fb8225044e09bc4e7822c885727ec037806d11b21ebc3f880590a2e3e8420e406980d22302070c73507460a442e982d70f12097c6654069932a23342c4851d00c6146c21882451cda114453088a9117622cc6d9892d13ae231c070842b10e61c8c7968283051a0a2c39a83a705a22f7417a8069106910ae4598a610b7216dc1d1829106a225343f38f531cea1d4406786c91bea1d84005861d083e05d41d1842b052216dc1a8894d0a6a30f47c582ad0ea6031c03080a3013e19fc23a4e6d9cda146a4cacf730e2a1ccc2c4888510e6146c28e843100c63a6442f89311e5a0b7c142899505793a66399828f1d313dce38a873307460a443b9842b0f1225340678f729fb3224c229c4530a35242e449878d1165241e7b188ba8a6b23d429a890688571cbc29e890b1961100e201842a9faf0fa404d83e49fab06cc6e14fd38e6a0e9c0da829905ad3f3634388489b7b2c446de4fcb8e6a2e327e4c031093a35fa6f7c6911bdd390e1d38e429f8f0a541574fc19dbe0b5a461c8c31f1a1aaa7cbcac102421de2564c303159132ce0c38cb29ceb0e8c7cb4c319cea30c27dfc3a5019a2f4a7d8c5ff1a9d3e763998f9c9f5f3acc5ed8dbc9f4312c425585c89f3b1a3c0d88f0b0c1619c27c6c8c30bde22d27c4c44308193de600b84769ee72eec6a74f6f87321c443bb4f6785ea0b427b1c681112535960c78d649ea70a7401a82091d5e0c9a7a4c3011b711ece2ff8eb714be18d470b87b29e8f1ccc38a8cbb0ee20e643c44eb1897a1d4a46fc60911be00d2613ceb10e66002c78981ad0e26309a778c7330c123bc2525c14314953d160d88b2493b31c4c4ec4e99874e3a6279fc3a715893cf662482d69e7716dc4b54f3787322b12655c70d19553cbe75b84051d7d3c863648635171d3c5638686c69e27002401a84490e2a2c02785c7150016110c56e415181ee054277cc3a319753bc638984470cdd0a7e12f829e9dbb13bc279866e9bcf379c197489199d2224276cc4ed09d224da76bc20306593b4e223840c922f3afc4b389170ce1237e22388de91232d344484ecb806600c42858eb10a853b2633a866f04ce1c72677c44319dd3b0e45b8e850a353afe33a8aef0cdd3ade27684e90cdd3aa633884f10ce93a7e2ff8d1f031632c448085450a86031c76b87b29d1f12e406389450c6a1d4c5bfc4251ba112e62a38a6309722dfa6adc4ed1ab6152c0678ca317c1377e45d88c114cf17d435549799bbe2142470ca671dd2238214fc29f12f13a367828f3c996f1c9c65b85449ceb240410481ff1e7a002a733c601040e2f8c36247b39cce1ecc31a4e6b820e0efa733c639047e18d26ddc81f019a3cc408e800a903f00bc0188dba86bb1d441ae8c13103d395e01280230de9393e13386c69c8b06bc0f84bf597ea22f26adc6051ab538be7d0832c9bcb11ec23c84bf0a0d2af615f8b2d1579360e2a58d830a8935a623c84031ad135ce14b839d1ae5062e2bc88f5128a062c31b442f898e10ba479c8f31bc9293e3a58dd1092e293a714cad10711387e24e8ec88c4b18944634e1d985a31f401a4e17804a008c3784dfb8c020a440c3876c9beb32fc01480c7160937ce1488cbf19820abc0c7805f0051363636f8d8c9bd7180436e8f131bd318ec05286369bbb30b40848ddd0069379e5e9821296d316e41d2877484932da41248dd0826304dc5c181308c2318445c64de58e9a3d143a74c7d874a3772616cc7d053e033c6164ddd819a047401785b91ece36ee24f8ddc98fb1c441068c7d0c1a127c3634d198c1a34626a3c06f1a8d26662b1899918b136b60c68b4b1619306636e824d183236a6316863a9b4b23d42a24b0d83e607bc12c81c48a6714cc47a87471619366e30684091ad1365609b813500b1364e0c78e089b1f0a1442b4d8b874e387a4e3c723138e27fa6becd0b1cea1cfa657c18d19f5323636e8b5f19161b0240fc549103e323233fc4c30a0d05de33f8176977b1d547434adb851e2ef2522cedf1af927ce3448a4493670d6456d49378e6e27ca1a7c34f195d1fb63c087ed136624da153c023054d07e601881f884eb09d401443218eaa0c8229dc7550a75174e39a8dba8ba3174c2e84273871a09ca582c2911d190f7e1ef8b049afb04847a34d6d81fa387256dc02315b5357e33e8d36979f0a445e749eb8b6227aa470ccb111c12a4e0138a929a93142c7174ce18532338269fc29d1b25347e0048e4e833717d40cd4cef801236a2602c54f180931f63888c7c83b316d40ec4cd384f23e32667c7371db10c7618e8d04999b1cd472249f38c1627ca65ec5ff1b1d32ee3998d94995f) (ReplayFast.packedGroup 6 0xea404841058b2e147408285cc842b0b742ff8fcb0492069c503850b00160a3c2ff81b9030e05cc1538214914706cc5924091812200d23e7c0771ecd0c4614589dc81233cec62180fb01223b2c0bf800b196233e2048c28f188606cc77f8bd105e633ec0488c8f03d50b761248529115221cc44288c11262217c14282df0e4617ec2fe82dd057e302403687930f161f3c3de803f062201643d485610a291fae3d8878b00da31da209c5930a350d0e180827c849301440d38249189e0e84451424980a21ccc0d389a5074a0d0c12485ff0ece3754209829106a2288c2858cb1030e246461e82ad0c5a0c144f1863a88271a3474f4343934a0e940d389a7034e26941b383a513b60c1c39d897b1152221446088b310923a4c20985ef0d0e13344eb8c0906861b3c111861c86871fac1a1826d077907ee0fd86ae92f71ccc0d380510d1e00d44cd8ef1088a273c39589a312f5276e46088b3112617bc20c891d1f02145a4e7c60b035a3aa24e1cfcd1165228e45189a78e2600d24d2c73300a21de438981a7006a228e066894c8d0b22cc3428892911b2234451490f8ac6243a4d1c9bd1aee12ac61084728d6f1adc5c8490590d6215c1b4887c8fe32a7445945d397d22142237c03f0621069e02881a70ba611bc3f8804d120a18044638995933222a2482c0510ba611bc3d748cf9252363c43547f18ba6014423781a7117639dc38883191f791f7643588a31f66215a237c1a7185a11bc4608307118e371c3a1873f180e1b446e2446f834e01441d183b70f121dd43bb872904c611bc193479f9182231c6d988b28c9f2f7428f82bb0c9d1b2e2cb8c168ba7069c0288f4688270b7c46741a7834e104c02885d3110a21cc1e686ca8ba7069c0288413009a174c3cf87af90e61b2e46088bb0bea00bc01986cb1e591e7e01780330e22180436e8aad1e963ddc7138f8719623692365c73506320e9c1478aef0d951d8614786cb84320b5c28689a28ba7069c209824500a21d5429488cd0ba61c4418c829f117621cc42f82df050a29ac269825d0a35134e2c9836909a6000405d41e390da213c2f68b1303c631141438c9b17ba1054642429f914a21ac451829f0bda146c28f892d1f51174e0d38413005e00cc0288a6110e63cb439a83190c222bbc1d38219851e0b3c10c82d6866722ec7b1868306662122209c3a30826098c6654413874601443bc872906a2104a2dbcd6309a514d63bb87790e4a1c9c5c944ab9aee391a209cc311cea23d2199c69103163a3a12ec43b087a241428e41a7848a00bc01980510e6632ec77c871514720e9c132842b06ba069c43f887d10ca2144142825d0862146c28f85970b2601b45d4425d8e6609720d3c7330e2a014465d8265005e3be421588a9034e14d20e7c50d0955069e2c98597074e0d9c1228529034e00dc42f80bb8b26165c16f8c090f561ec43e880bb10e60a1418882dd039e1e92188c333077a087418841cf8f561f0c2b080590a29069e01987330e2a09941ae83a706ce18fc122802f1776002c33c891702aa3c4c218867b08a23e7428f885f05be01b40358c09005a23643da87dd0f3e00442db8963034e073c59e84128b6f21b441e8b13039e1e42215c0070c1210ac33c453580a232ec1d382650e2a3be439980330a6a001c1ae87150e66146c2188c831dd63eea29accbb04ca1c543998bbb0a6724ac33c44ab8c0e1b046d887471d2910ae28584051afd0d762ff8de084bb320c7758722814b180460c405180a23c8a034ca050a2a038c62c874316de172402c84ab067a2c8a028c58900a201a40a9851c80d301a461680a500a20f342c4835d076e091412e84038ac6038c28a851b0a3a17242e584cf0ba5097645e887504ba21821aec069185a02941228589114a215c435825d850a1c8c2fc851b1a8e14720a9c06312e101462c48069185a029402882450f12315c45d851b0a3a271421e843b02a621f44328851110e0a142b18ba317de10aa0a9c87309a603864308655128d014603480a501c21804307860d00161cac3968051074e315c29985890b6e1c942dc851d00c60b44721869505ea14940a980171b36142420189c311d21d24062805d020101464428bd70b1209140348c2d04ba1c4428e8063173614cc028843d0876134c42f40518b12216c4188369050a016c02880b30a7e031447487530d860cc40fa831081c301a405280e106b90f7e36e8da916bd0d762c48069185a091412e8bd706ba2144440851d050a01b40378c1b17b90d765eb8589048a01a4616825d1176217c498843d08760b7c1428a32853f229442b843d0876134a12ec86f109e146c28e806d00de2f742fc82870e4503861d38735051e03845c68d19036a002a070cf251e0d029603486070e661c442dc85b70b12146c2188b01190632c412f86c7093e1cc414a8d7480d3029403483b7048a162407088a91182371c46388bb0bea09744668683109214543a1805306622e9a12ec0e30a2a24b428e85d30b9503862c48069014a26a4530851d00c603847dd80e113521df41cc85b90b6e1cd41168d4915de097416689a5134e0f7c1ae8b1107d103863be8399069614d43a840a5814a03840348a390e2a1ccc2dc85b70b12147428d806308620a7c3398ebf037617ac2ff8f6513b50a7e51c873307321a2c5c78fad1f1a24ec4ed40e180d2)) (q (ReplayFast.packedGroup 6 0x21bc432886d061a358c696815f11ba0a243e340a9812201a40d38051049202a402681950c0232320cac85f00d20f3444285290eaa024403483cd119a02ec0d383ab02061a6c439810583c622ea05dc105114902a60488069034e181c05486dd191a18b45bc40a980d2014412483cd034e02441d58be504de125c08d8d81063a0d9c42f86070e66040c1e680bb10fa21fc432819512c602a44c441959bf234245ed8e550e5e0c5c71d40a9850a258c15f88fd032601b441486790862112423284670a361a3c0548593107e014c0ca81991806145a05dc6070e660b7c05d867115a6064c4b182bd104e0a0c5ed829e81770b7c30387330a5222a4439828514d60afc0c9806d0cf210c4224851b0d1e02ec0cc8848853f3954286831708d61d4c6cf82b284df3ad418b854a8493217c03483cd110a14a43aa809100d201441e68a95009a1de439281a7006a040c64688cd1176041434d887303c70b7c186815f12c616dc0d1864909a6146a0afc36906e223643da87b903c50416435887d120a0a7c14282df03460af207dc735074204240af409180d2014408280910e4a1c9c3b580fb093a3c3c3634091812201a402880fb0e1e297207dc105074a03ea082c069020a1c94393872904921c3c32888e7162223e440c4249812201440348dbb01f5057e6dd8034820b02446ee8068812301a4048870f034e3a4c0288105034e1dd401a881f019a0474658800b1c02293c0af409180a201a404881058e4e1ca44798e010ec637f2048c05100d2069c048877081f7069c01a4091849200d424e891319623b147008747040e1b0a034c069012203ec08288bb118e09bc45382d5187e337c28a426f8bea371c17889c6820b03ec028826f009a024408242dd9632058c0e2410590e635bc42f86291b8e22a4460834b0e7e144c36481051eb50a9e16e88a684df0144048806907223cc40d388c71152158c1c883450522239419380c719ca2f240c3818f042503ee0348091034e014439980fb072e38e438988a905e200d42e68a73140e1e7a07dc2a700a21ccc04880fb10be371c45488c110e6243c2ff834b05c60b94424826f10690d2e14287230bf617f43a1873f17461b2c19c86d103f109be3468a371e922f343d9872f1c2e131c5f640fb80a201a43998091034e29743898345052203ec01a41f98f521e943c987eb00da2eda0cdcf8d0e45062e2a284b90a8e298c397862d097a379c59d832e80d30a9c0c58051033601340488069051e2fd4734826f079615340fc8e3884df1cd40d3805106960b542b18ddb125217d401a828d075209bc3bc843b0dee31ac329434b9cd2069c0288b2f13321cac30186051eea360a153c091118d09f6305881c8337024403480510f1238e44b58e7e831701a439a809100a20e84067c7890ee901a604880cf00d10416207818d0c7903ee06683a5065101a645488851182217c45d88c71b8e17d416f80690e46164c2cb8289050e30fc691873f067a2d7436887a903460dc437d8332819f024406788a9110a217c4638dc710e60da416f8337194201a2067c0910f120144399896b034e2da401a409180a2024406789a9144e18a43be839106961dd43a78729089623d44bb40cf91822214048818b117601440d385f50c8622a4067804d089a03ec34188cd0a72212207dc367009a03ec21e8105000a14347628545091e03144a28eb2820b0a3c6518eb9030e2d2c15382c51d5503ee39a8873009a133401888b30c22041442482f301f61dc437b84ed142e25246bf8893032609f4539410593ae17d4391828b051a0ba458d8c0900422024082819b16b904162cb8c41020903ee17980fb1d7205fc0d58bd1191e07b2226c18b0e6a014404887790c821134466464180a2062c39a87790062024422686110c81190e02881a70e6a38fc7dc4539948203ec52082f30a7109f600a827c8c831cd43bc89cb043114e60c6853918291136520828f03f223d42bc85770e96063c56d82b3008a113229cc18d155e2f421f8c3f10a2d10f6520854d11ea1d1c6b2851283f313b40fc8542819f069c0c58735074202440288c4f15820d44665894d018e033c10c8af302d2104e11882128687063418082ac83172304048818b117617d47dd418b90be062c16f88848317024445d85f51152104c34186811126212429c818b06860d9c0d1843d05850d0e0d388bb0d021a0c33d830d0d96224c42487b503160d9c19981930c86147c0358835002a0d0a199c653057a10ec64d418b919a19ec0d3805103161c6c19945398d021a0c320851f087b01ac33d88931092233441a8015060236b2199c8cd0cf6062c3bc87250665104e60f86cb0bea24a414482870c9d0c3621e841285bb233c452418b83161de427682dd0a9a23d42898539081e356a16ec9010a8e328c16e418b8e4e1c94348818b1202151416ec8e1018e2512124c0cd074a1de43938cb70aee1512048c1a700a21ccc048877d042b1dd44b589968123014439981a70a52092416e88a910e622144608215012222cc42485ef05d21a1c3918b13051a0a2c58d830d0e261de41b38c090f4a1e5c3c587c3082a144c57485170a9a1b244fa8058861b2c6c58982e90bde1c8c71f87790dee00d408185cd106a04dc53b830d18122cc45ce430d86d60c3446c890d0f721e4460e80e88b9b0a3c3e740919c4a) (ReplayFast.packedGroup 6 0x1dfc05d888481c320fc176882881770294070809100a221cc19b873b0efe17143aa85290e821b245c786d10da6251c691854d0f4a203c0bb81a7099a08f405d88bb0bea24a421d8310817701443bf80ba834f1cd402885af1c7e1de438d85ff140e00d47e5850b0b9a002c3ef81871dc2297c31d417790e6217c7dd8931050a05563528312817700c402885af0e6617fc4ec8f07051e3f2c65881871db202ea070c8c100a21dfc44280e100a222ec2fa85c5014a03442668031012216bc3aa85290e460a0c69181a719c63ae40bb815503c6217c2b583a1189e089c37b81ff0da61ea43d287f3101e08f421c843b1a2508f628d851f022616aa0ffc7411bbe0cc40fa8bc682ef014445d85f50b8a02942668723188a348c1418031060e02443aa852919c63ae40f1856b02ee328c0c381ff0e821b246f441ff85060cc419e82b30f521e940298c9b101e145c21d8c931b1216aa0bbc56b11761cec5c788cd11663af46df891b082a05dc4ba41e38e76078c67240e181c223020f4c73b19c90386052805101c2069e2a685711e0a1cec28a80530e7e3b045c740e180a216bc0688713189e1dfc07088d1012200c46718eb90c160a7438980510b5e1ccc3bc89cf035a05fc3478173184e0c9474e40e1812203440188ce31d72182c0aa80a50e2601442d787330ef20d9c62784cd0efe17143aa852910be22140708d2900de01ac03681a71baa224c20b8e7b0f521e943c9880f0b562e5a0f1c5150e86014c1988d0e834f1cec5c78ebd11661cfc19e856b03471ea43df879300b2105428b418b82760f02070c51f13220b0a068c051012216bc068871b006a0e9406680e10ef103460528091006a230402883a50e7616bc7988bbb0e661de437b805101a23c141488fbe81a303341d280510b5e2ac40c5847f122222ca052c0a501a2231a084c0510b5e0e940668b6901c332dc39385710a89034602885af02120344084805103d2024438d80510b5e03843ba857303d213b474e831f13d90426084809103373cec01a410980a216bc07087750ae6048475a890916c9024602885af012204240d187ae8213024402885af07461ddc13187750e520c9c19886f70e4e042439d8f3111821d041a687f10d923a347e181a0821301442d78091034604240cd8d6f006639fc18c41a38e661c543b8419b80a216bc0f4871501a1042604880510b5e0e8c3ba88c701c31c9c02885af0ae60eb2048c09100a216bc18c8267074e1cd401780330ec102460488f4d01c21d7c028877b0b5e0e8c79880910212328c5118cb1030e329a084ca61118e24cc7668daa81c304241d180510b5e1de439487270ef63cc4070825f064e066c0d08b1104821e7437841a18e4a37a20cdc0510b5e11ac0cd8e8c81c30e8c02885af0ef21ca43bd8f3101c2066c7468fc2833708f473a415f8e4617dc2fc81f900560dca084c0a500a21dec04885af07463cc45c788cd116629841d180510b5e1de4394861d02ea038412f866081c30e8c02885af0ef21ca4392802f006634fc0058e8d1cea07fc5c040a580a21dec463409180a21dec3bf802f006616bc3998ef90e2a32ec18c826508560d745c7809110c23924428409181220294067c28510e5029675e80a5066e29bc56a887e814b21c456a886c812321d4142819a80d31cd42dc8a6480a3024403481a700a20294067870f033204243b880e1072e1e22070c05100d2024405280cf01c21c3c0d381990ee204241e7815f009a12740d086011d761b1c5a58da0834301a404880a5019e0144070815f034e1c3c0cc81090ee20f3c463849d11761f742b1873f1ace17ac4e34199893a1c943938ebb0d8e3f24002821082bf01440348091014a033c070849d0e1e00c43998a950c0e2afc79d8ebb0d8e3eac1e78b5b1b4233d4338816f1785038638784fd0f121dda067c069034e057c0708735019e0e5c0cc8034833f0be403b814301562c5c54c85228333286417885cd14e5033e02881a7019e03860348091014a057c07088c700a2069c4548601033201344cc4199932e2a52070c06902be1804052809100a214a40cc804d17ea2654455888710ea218416f80e0833301a405280510e661c24709415f814a024403481a700a2057c39a80a903320e5c3bc86f7119a22ec6b1887311520c34463856318b22e8c3a1873f067200d4259879100421e9408188d90fea067c20e8f591275067e2f68d2d033e27720ccc051034e057c067c735014a38fc067415f82be02445074195916617b479640e181c20c34365828506d229ac60482bf0346068446c806d0f9a11bc5ae415f814a01a40d380510e662a5438480350ee20e6c3c4412f850a2832065c1690379029602881a700d20244052870f079a127429a84fd0e6a1dc418e8edf0062032c39586b711ce152c361874b1d46322c15940cb893a1c3c0188ebb0d8e3f2c47a8c8b01773a8474e40a580d2029405d80cb0ece2e6a065c069014a02ec02887350eea069c01a815f025e1cac30786bb0d6e032c54688f4825f1cd409784970d663c1c29b8eb2825f06542a58547025e32c20cac0c1148a23a4362415f8a16183478340bb80a2069c39a8e3f0ef102a671f8a94814b01a404880a500d20f3403480a90e12233404886f70d361d5429480bb10bd04166828b590b3102ee44280bb02be1b2c082415f8d96))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19d43968eee8693380c34789bb01020a544ce878307d901260ca868f002a01241864333836209dc0f8432580c601cc0058bbb088639642858316863b02540ca868f030a0c0c00a8d85012e0ad414f803500e604940058bbb07c6110c18cc1d10ce90c36222822789fe11da024c095032a08643478303002a3614290841f098a002c14a804b0092267415789bd0662018c2a483168433086477d419f812a14840318303009a067c18c82b48433109451b419f8a42067c198835b009a386c463419f832a1a3c48a8095030a0c0c00a8d85012e0a7c0cf81d107c60e6c192419f9b8600d4039800b177632a20cac097012a0c0c186831d056a30340ca839112c20f8c5238e5d023e074410c4195861a0c0c2908095012e0054188831d06661df415a8c0d009a089c1f181df04ee057c44c8873069200d40cf819511750d266728e2109ca13bc678415f9156227c2a7858b02bd089e026831106661df42bf82b503123dec3b4876707320e6c1cb83d3006a3974158810108e2119401484f50922089a199c3e707360e5c192cfc701010c76186804d0a42018c18cc33106b60c5e70d88ab144a227a188c2050d222e92186c52100c60b2e737851c857722642a7889e85630a7c0f883e30592071214fc033005e09dc0f8896707c509be1818015157211ec23c8147097e09267018e4d0051091e0e28033005e091a11ecb0f0a3507fe00581a7810205fc0d581ee830b0c0c00a87250e4e1ca460682b11dde05fc11e81f104ee0f640538185034e00d40ff873900ea002c2208e5883ff00541818c0d047a07c41ec80a704ee1ca43928eef056205fc1e383db030a069c01a87271e0e020400381ff15f2316a0d3c0630e4e1c94039800b13a639620c2c303181a005411e81f107b22ae429080a704ee1ca4158817f068a3bbc3928db90e4e1ccc4648185006a01cc0d3800a830b111425586730dee13cc0c28c68847b0c0c39482b102fe30341a28eef133a1c946dc8727002a074412480a715720b2c290823d0e6606c43368e590016079c1da878307d508f61818729056205fc11e424986061ca4158817f181a0d641ab83451dde26743928db9002a052c0a183c907ba09241378033035e099c39c804d0b7a1dda137cb5b0e4a00d427f826f08ee13c44788e7684df103c4de84c71b4e23347ae424986061ca4777814b028630343928db9068a1ccc39b81b10cd219b44648035134613fc74584f4848f113c0038080847b0c0c6068357068a2d6c1ac8729133a1c9400a80a715720b2c2908739038a013413388f1044f35bc100c89919c907fe18181e7181a0d5c1a28729133a1c946dc801504ee0f6401a80a7157213fc03a852108ee268c39c840f098e01346d38513113235ba0f3c07303c7050c54c41a7888639620d0c26d06d62e720ccc5ff0d1618d20afc513147a172420784f682ab15ec5ed412f8c022f8c31d818f030e369c25d802881a33f447134091825e024446387ed1152013446488c110be162451587590eba2a8c37e86ff0f321ed43fc851b01a205542fd843e82ab034428e8b970bfa2f7a097c8b3118217bc02688c910be16243ae80d18a3a0ae439140a5990e21da048c589009a10a2034cf571189014634988b6809b024402885af009a01a4019870f014a06643b840698122013406880510b5e2e6c7b7806901f622ec42f803518fa07641cd814510e61c9c1428201025e0f5c0d089b111650346048804d00d203440af406998ae01a2068c0510b5e03ec0aa8885117621cc068885e82bf02440268b9b118d05565cd8e1c825f08ec12083e8820b063c31b40fb8e66295a026c09100a21dfc3bd804d014a21cc46388851a16251c364854d0ca21cac47340a5893a1c3c02885af122632c478d854b1ed60522026c0510ef61dfc04885af014a1cd407d80a9009a042443988c71176221471f83370ef21bdc01a815f0e8205543648721025e233432682470209057e17585cd1069055619b87410e461b242f688b3025f1804097410580a2333437b83a902061cd42d785c50eaa14a4496864d0c96345c0c984310a3a04140318fc0825f2864285850d1f8618da084c711063102a654a83a7015103ee02885af185a03ea052c0510ef61dfc0488e1d014a21cc46388bb10be2214068c931050a0b7c694894716ee15ac0af40bb896630da052c09100a21dfc3bd8e1d0b5e2a54384860706ce21cc463885f025e2212048c8c10176034404880a51e7622ec2fa80510b5e286c7dd40a581a201442d780bb01223cec0528f4d0e6a1dc4084854d0795042627384ed006201442d78e9d136a1792048c8c101a2055404880bb021201a401a81e702ef21942e9888082ab04240aa406980d200d20aac05101221ccc44281d90069042606880bb0122042402885af0e363d3439a87708213024405280bb01a201442d787330eea0d9c71f885f10e63cb419b828502aa342a068c8c10212029405d80510b5e0344442839117fe1dd43bb87270dee13b43f885430ae23c141a4844b064e08c40d041098122029405d817700a216bc0cd81090b8a1d542948035099a22ec42f89290bea0b7c0f18c9b087608f428f881300de0ae43cc86fb034d078e69181e30e821cfc19e856b0f51078e36886d30f51069e64d833308760aec28f419b8e6a0e843ba41778212066a05dc8c100a2) (ReplayFast.packedGroup 6 0xaba056c1ff013a00a40208303002a1a3c6c283330092002c11381e300a601cc0c2808183fe02740148041060600543478d8506660654040805b0016110c20f8476813b0104347826e808307fc039852100920c0c00a815f06b60104348846d08ca02b4124802900b602740c48cd3034e025c5e88832815b0d6c18180ad133a3dec14a800b053e12ec75840ad86b60c0c02d809d034e002c056827717f60f8c1348261071a18a43068db0815b016c0d3800b013a067c1ad8303015a0714123823d0b760aec3dd82ad03d60354396872f02560f4c58a42bb847a00c438f802703be0f8c1c7862911d21254705424780b6069c005809d004e0d6c181803501a6123414f842d03be091c1f1429f8e5a1cbc206424780a60d6c18181df05460fb43be83b5160a27a471d40ad95e6077c0ea83e3126a0e54392872712b200d2020c15f06b607fc039804906060054020827904ee00a4040805b013a069c0058195083e28241138477080e02b421681d1047a3a041ca82cc847b1df41cd83e6815b0a3c1518b0c81030d6c0248303002a267454c8f7b052a050c165404182be0d6c0ff80730a420124181801503e22c640c4817f005202b4652899d15323034040872d0e5e0a540a182bb00162b8c72c8431008208f2056c1ff16320624014817f060600540f8815f06b601cc02d809d08d60a7c0568226832b0d6c26084c30ea5057e0ca8053060601240398521002a0c4454c812d062e091c0ba88cd05ba22f445a88ab02be17b4026861f1d1214442e542dd8606065402980730a42012454c812d05ba013445485631cde172a16ec303032a014c039852100922a6409682dd11510c5e0cf88a905ba227c2a7899285bb22642e5858b11390b2e0058227883e00d42208226857701cc290804912e20204019826704ca090c3bc42ab9152217c439898f1191091e024830315320ad41ec8b18815b074405681c483ff0124181805f028e2a620cac073030b148431240ad872a292a040c303002a0b740f8407380920c0c00a80ad133e014c04081ff00e60614123819f1bc906160ff80491592050c00a83030d1e0ccc01a407380922b2400a8303015a016c4cf8073010206540ff8143030a002c2218407080a0aac158c053048d0aae0cf85431af22f520ffc2ab002a0c0c02480ad00a601cc0ff819f056209e401484ff13ee11f2158c2ab0092005418180ad033e016c03981f11632058c005818d031232c42208d691cb200a2155c073002a1a3c222847b09fe00a4137c18904f22c620ffc0810092005418180ad00a6267c12341958102012400a8303015a014c4cf819516161a3c0ff419580922b240a18015133e090a0c2c17f101a00d2040c0491592050c00a8303015a016c039899f06b6069c005819504de0614014818904f22c6456d868f0102090a137c441048716f402685c0832b00541818049015a016c03981a700162b240a181950886110401a8bfb048601060268daf0082062458642438092005418180ad00b601cc0d3800b1592050c22080350862267c12183990479090e00a8303009202b402d8073034e002c4cf8ac90286110401a827706b63f5c3be8b0f1255065600a8303009202b402d8073034e002c1ad899f030a00a40c48cd304f23ab458c868f038a097c1218015038a00cc33f8a111755061620f847509fe19fc2608752810300cc27281c508ea334c20f802880ef13242c040738606017c0a38ab8809306540248303002a01cc03b80750102014c02f808f04de061415889f705550ac62808503006a0e4c04b42ab802a01240318a0284df0d6c0d38af31b9a06240ef802907c6107c7168441158506160408053030a06540ffc19f048d02060398185032a067c02480630606005455c8ca5025a052c0ff4073830a06540cf804900c60c0c00a807319b20204096814b011e0a544ce81ff9152147c5128431113e226462c8a8b0b9d067e026804080e70654348818500920c0c00a803100e6050c55c805300be067c2308463089e10144f48125012e049c2f08a7f0996091c1ad88e907c629840ef89331cf9067e092809700a6067c6e6841f08ea140c26084c3096e29fc123835b0ea5067e0928097024e1a4400481a703fe067c23a8d77098229fc123c8a904030aec28a419f834e002403189bd135a29fc0cf817f052639f20ffc50308ea26b42f041a782fe0a4c1ad8e7c833f0cc418b4195830a01241818015033e00c403b8ba5032a00246b5419580920c0c0cf81431572017c0c28077002a2e940188bd5023e04946e68195161a11e415181890556102420280290a0613042618a7f06522a0c3a9820102bd067e0c2804900c60c0c00a819f157209bc0a581a7006a2c2c22084f103fe001403a81c503e20f841e887770595069e024826f030a0c0c00a8277163207c40bf81af048d067e0c280490606005402d805f011e069c6e6819508f2110401a808104ee39120cacdcd083e380c0148279056106160248303002a1a3c6c28333030a00d4222826f08f611e402d8dcd09ce10846b4896f010106163478303002a36140248073024a050c0058ab90886017c23d8479097e025e7018fb50051012618180150a4206543478d85009200c418e833106b60c947014049802a0c0c0ca868f0666067c04a8185012e148401a84450092380c1a482b503a2)) (q (ReplayFast.packedGroup 6 0x251402d81a700e6002c04780bd0e5e142c1568b0f03be0f8c08b83291ea902f6021804100be2514217805b034e002c17e806906b602f41568731047e1974609840c817b010c02080610f02017c4a2842f0efa0bf4034805b034e002c0478291017a00c401988df066502f6151835b00860bf403480610efa1e043a3805f128a016c0d38073012a02f401a827701330f8c04c81ea817b0d6c02182fd00d201843be87810e8e017c4a2805b034e01cc04a82910e52023c0a18fb501ea0cca04ac1b103ae292c01a407380b6002c047805f00820bf41b383d5012a1eec1568cb51dda1ca429180730cf2076c7db896680e70a0c2028b39161e01ca04ac04105fa079404a8523015d025617e8095024a3362047c28f18861cdc712873100c60d9c6588b0f113a1d74204406185fa010c034835b017a018414781b3188638946528bd1011e33440ef83ec817b0d6c0268cf3099202f407e8ba7075d02f6014858104f23db2030c04306b60bf4030868d075e02f4148895309920924014827907da0f9404c81431dda259c66940bd80c21a3417e835b1be20ab2034c72d0c12182c13f899c80c3010c034823f031a0184377406986b60bf415a805f12a61324014827903e602641f6404386b60bf402180bd00d103063388ea90e3901a6021835b05fa03046da82b5174e0abc6068f7b194a0a444a9800b099205f453c824901f20fb41f383af04ee077c1b38465047a2c3c03440c1808632244a940bd852a2674156805d047e00a4030c4c912a5010e0308c431c4a32940218c6280c31df4030878106b60bf405e813f01822c3c15a82af03aa1cb477187590dee14ca060c0531502030209fc0bd00c21d1c3c0877d06b61cec17e813f056a0ab4540872f0a8a0f14048413f8d1a08fc0bf81d501eb32c43a3873b01ea150c609849f0d721acc0e7800a81eb2b8c04886070e62195c14a80350016127c5c340bd8efa018434780190d1a1d1c3c0835b05fa1c9c394865f181a19741568cd300a62a040bf80c10a92151425e89bd18262b8c2758afb0052166405e40618e8e1e043be835b05fa018439387290e6e303418e82ad00a62a0411f817f018215242a284bd18262b8c2758afb0052127c05ec035017a002a060cb0f1dc61d741b3894d1c7a0dfc28a88550a9e215a03ec85f05ca20d2030c7470f021df41ad82fd00c2181c4748cab00fa0ad41578f7b194a0a4414a800b08ca04fc080812101820f8c58781d1152e3b8a03ec0610c0e32ac474877d0e8e1e0417e80ef00ba03d410b872f05260a4414782a3001601f41e285bb161e3b8c23289550255119630380351e5e2bf210bc06111d203d402e86070f021df41ad82fd055a1cc40bf8cb100162c3c2038675036607441f1836700d31d74771406180c21e043be835b05fa01a410b84618bfe36e210bca370e5a0a4414782951c1a085c2108ec71d91085e397872d00623adc76e8d7f161e3d5c7714069875e23ec3774061898e12f403480610e5a1cbc7698e0c80c301a437189cf0dce130c26380250f0214943be835b05fa1b244ce82ad150201845e780431c6a118423681dd08f901a637386e3098612f42638027004a1e04292877d0e8e0d6c17e86c908ce01a423e8473088638344ce82ad150201840bf81d303ba011c2378bcf0e62152410b8663161e09ac1b3875d08c911be01a8ad1065a2e1c199cb0f1ea901a623382fd00320ccc01a846d0e5e0a0c1488b87161e1c8c03485ef116511b61ad899d055a01840ba80470e6217ac342861d1165119e7168e2488cb20e4569886288c300c477683e307ca1e040a744598e7e3702226c02517b62c1a220c05118cd10f667388a0885b1564450442b8efe3cda214c22f04f5102651288ac87e3058c0de43e99112013443d43e187e21e3a1eec3a707523f5401a43db86020054348818d1e922d2c6d689ab052a3ba21ecc75904aa1d721ebc0350b6635c21e9c0d5128a15f41aa875087a313f43b984f30ee90f3e01983b2879b106441543c99a0218d21e3c29106a2376466543ad85220d443a78751125e251437480f31e02061c58243ab8ad61b4439f43a39f42144a1bec77b18fe05543a7437b85c606744b1837b06fa0a142ce845911ad0dce2cf80df0a360fdc244437191d21d4a1b5c965170a172a1b4c023040e36c21a6c4bf098a17921a5c28f1b710d2602b8514864b0cc461a431d8e521c9417e8db8862f1314780858086231ca4524430d809a227201ecc350e7e144c11580e709661e5c01087c30fea20541868059000200f468d430d8a2612cc20c86d900b200f401d87230d463812181c0010076381429682dd89ae1222165c5950b16218c0268854857713ac040426f8e56142c286800b035a2caa123c65510c1089e446851284332d5c57b8f5083ff145c0f3c895083222d205ec295017a3b6a0f1c29d1dad07167b48028832b063c014415f9132227c2a788aa81ab1d3c3a6835314f102b62ea8516813b2d6c7274081824e090a039c75d116e2b5446240498886108423b404180e602040ff809d00520124020801506061a3c1998521015a0a5402d81e7006a086454c8445061a12ac26380d503e2057c198834516b606543618184832b057c198801500821a3c1818333015a016c0f380350432020438581859d7a231a0afc303015a016c7e340d587b2) (ReplayFast.packedGroup 6 0x117422f85e0818b1a2c28285e50bc21e147048526813b017400286e11e0a05f4300809d018a1b1c6458b5b02de082c01885ad1d4d082e00480351c1e0d72062c70b13d600d204ec20b1e2901763708f0502fa180402e800b1a0a127c5768589013a1c3449585990c5a19ca02ec6e117c618040628f050a1a151451d872900ba3e6a0becbe3018e1b8436f8cbf058e057c35c82750a9605f46ff42758dc20b1c35a8be3018e1b7c65f815f052238bc0268aab006a32c413a8e1f09de26045478e5b1e020fc431786730e710b1e3008d8d1ec109d63008291009a32c462989810dbe2f8c65f8b5104ea03f460682c703c911be0a585210bc111b601a870b133504be1ad846d17fa11b467988c905060d6c1568175133a014c39088a90a2a153c44e87530d9208fc097861d1166061c5be89450dce37d4077805d10e6002c142850b10be15145038bb8825f04bc45988cd0d0e010c424412f8cf6061c0c689451092017c02e86830d12005c00588bb025e224a236c2831e82267212cc735059e09641c7446b89920f9c1f280f9047600a2232c5c50b160c3473744619c6e394222cccf309921d3a226cb851e0504e628d85130b9617246498139099e1f4c3fb843e84b7096c70c440387b2100a225c39107cd080644e88c71152154c01e8200888304a448b42cb8596215a217c025075e3aca132c265038510463878f828813181c1308aeb1a7a3c521e8c60718e21c2407d812904860f4457f84ef126d0f7e3048f2e87ab1dcc094877080f301e400543c785220d4461e832d008a03bc1e341b189922c440d843cf852e0f8c1e7822f064d0f3e14b827b0793095c193438f8e6a26840ec838e878b052c29085e8876b181c66b43178dba18045bd83df062d0ece1808f0880ef1d4403b874e839f0d8c0e7438f8b6600d203ac07519460f2400543818a1e16fa1b0c74f0ea225143178f0085470a8c1b08363128a0e02151c77b05450cce02f8332870329e463f433385ea0aba18bc3170ea50c66026877b0b0104be21084430a4a11e207fc3ad0dba32b4497891f01fe04ba151c74f0ea21ba453c429f80ba002a11ec5b304790a56279824284ef0654156426f87ce0fb412d827a847b16d401a421789de049c01a41ff8012182c59541f380120014235865b0c6d07b600289f1193a13c438e41eb8236046416b41e580620f3a0efc2910659077636084ed0d89076e36086c7097a12820ebc2f7129507560188033076107462a788a082430cb419381210765073e1d7874e83630ca422580f30051053e07b814e834f30cc289841700ae0154208417d8a1624e20afc20f1f4504fe38183810eb5045e42b8a2910d503d630581b7160619c205ec74f0bb21d4a04cc035037a195a04ac23f0321023e346846080e71cbc64a406995ea232202dc2fd011e016c034800b052637b2034c069011e014c020804300c22f8c2178607080e1014039823f05461af404c86c7012a2e1c7a1820d11bd02860938cd88133181c333873080e701a42238405080e023c021806117c6010417e80990dee1c2438686590cd600d40f781ed0286028413c86f50d7a130c5c380730b121784587409985fa01a42238405080e00240478053008601845f180410c0e045c41086c71022132405e809904ee03d401a411780d2111c0d88035080a101c0478053008601845f180410c0e208426480f5970e02560ff85171866045a034c08f00b60104021806117c610bc30382fd00d21c2c07a8ef70cf206b4005849b053e0ab2034c08f00b6014c020804300c22f8c217860705fa1b2403480f51dee19bc33c81b1035a002c04a80350b320d9c1cd81ff0a2e11642ac811794d2226a07ac23f02fe03d437a800b0e4e12f42064069811e016c020804300c22f8c217860705fa1bdc35987090e1a00d403487270e521034156817f001501a630382fd00d20ab4397829f1ca901a60a1805b0082181c17e817f0546002c68c811707c60d9c034411783be0c6206bc38f064d023e30382fd056a3034047814301ae38ac07a40d7811e050c0a582fd0086018412484bd17c636d435e8f7b0d92035c019844709de002c563815f0edd035e7bd82fd006a035c13b83e50f06090c54a408f85fa010c0308249097a0ad45f18db50d7a3034303808f03be07440ee867514b6029a07ac66f03aa19e206bc607017a3c5401a408f85fa0f8c7bd8041011e0aba05ecda104c202461c78034811f0d9c30382911672368436386f70e1201a60398069113e167c46540698eb601a2039caf10eb201a622088a080c30094011835900be2e9c37a404385fa0d6c021806900c21b8c47486e5028e113402f8e09056a3dec6528291052a002c039877d0e8e040404783e31b9204841da80d7093e3c52047c27703be0774232811f014d01ce1f683e704ee077c0ee8beb08c9018617e804300d201041ad80610efa1e043a38073056a2e9c1578c0d1ef632941d7842f0e5e0a5405e81e50a4630ac559407380c21d1c3c0877d05fa010c034804106b6017c02d81a70016023c03980910e4e09bc2038b0f0cea06c455383c71ea902464a2842f0e7602f439482ad047e304c07a8bcf022e02442a14117878e034c0178e2881eb3d0c19940bd80161cc414880bd080a2ce419940bd8cde2f84764407386b6010c17e806900c21df43c0874700be))) (q (q (ReplayFast.packedGroup 6 0xfc05588c900820bfc28a8053133a0a0c14887231eae17bc2fa8e851ce6067c2e740dd87b2038c1b540ab807e217c020845102720d5c17f8083076e0374055822f046e0ad41e382b0827300fc42f804101060edc22880dd01560d14148827b071a0f22055cb0f05fe020c1db80ab06b603741488bbf133a014c02f813913d21d4c4a2875d071231ca09cc8ad03a2240a06ecb0f1daa213445688a103a221dc5c486cb06f604e2055c783119228a43ae836707ca0cc41a28038807f217c11380410296148401f81470156009c28181fd08de16242df827b05fe0edc06e8307068a231c1f1816106ce1d7421643138ab222720fec147007e14840a5885f044e0bfc2a680dd060e0edc46381618e7e0f343a141478f02051a055c521007e052c42f822705fe03746f988c9113a29f42cf8c61039a018c45a8ced0155037646480dd00c602ac029816110d230cc43a41619452167c44e40dd965a3184434403f8a42052c22e83b110be089c06e803f14fa232206ec14b08ba148406e8041044e217c1d88e0302c200d428085e10a9a0bfc6f9890305220ad405583891cba0cb20b0ce03020600fc14885f8807f21cc29482ff050a23245968bf906fe358401f88e281bb117442f8227029614841d888c905fe380c20482450a5221cc1428b2d1ac20dfc4718c25007f018c4ae80ab0f5600b402f87d10fc21c8c0148161043607f4189831b01ba00fa236c345071a0834510445d85fe16b42d880350296162442f88c9145211741a2887288bb21cc204c38d07db288412b83e2879b3174236414786b6010417f814b047501de3be80770e9e051c1164221928a08821d8c5030ae21782113c22704d30b8c42f423b8e9e08b61f6823b04dd089e0208848813b383404e41e18efe08b20e6c51d00da25443ae83d905722ea208fc1d5076209a420440c9851e06cc71282f31886334422e82ae807321d461a886880230e941938207065202fc01484a51522032430683ef0ca6047c5558a95009a23a435f874f0dee1dec3be875f0cb2153426084c511762a441938207065202cc289851500a630f415780110a4a07341828039031a078411341cd85ae0bcc61740398a4a0c140c681e10a6610641e685b51115004602982af05b205d432a80830c9e3a6c0c886131a3a114420e87ef0fea1e8c00888a90cba065c0e6878b033a00e451288548cbb25f44214659817e23a43f346558cf618d44664653841e081c06480bf092a00a2328c02f00621704090464f85ae0b4417d8c2e8c9b18e41fe89188c97009c5ad40139732004a324c691031a0ab43968b1e8c8f002c0144645851e0d6c75245c38e6a0a3c69d424d96be093436e86351506170c773424d9bd60932321c6071c5619e2320ce651de50416300810489a313442e5462d814e02ac290801a8c5330d444e459b8efe1ccc38485858ee61dc41cc823c89ab1cd42cd44419dba1102253c027004616121fcc3f50a56146c25383f909aa1074599843e8c4b0524196461f881e3572308c9c119b517ee5fb80348bf3033447f45f780a2144a2f4c28f1d49067e345819e8267164409945d98be623aa2eac737199e2a1416845d3839e01da154c60105520a7c5f186368b8718045af86dd150618d45a48425084200cc64585c28b9f0a3c6778e0c85cf04dc173808a8b871b0436284ed0941170679583268b7f00cc01785c28b7b00cc01782431df116ee1ee8e248b7317fc5e645b79296312471940ad815a187a2daca2d10a516ce14f8ef2899f253c46442398d1e26e2116c39705f2052c26783e7047209ec607822c8b5f0ddc59f45ab89e21ec46148bb287d3162c2ca83e88aa31a3c4b740898112261c4f940858b16289404285ca89f316342a884f90b91169602789e68b371dc4116823c8b33302c1ea822d0069069e2ac81a6807b156401e459786f239aa2c9c41918cd14e637b8ab48a6f0a1c51745358b523492299cb1d111d143614788228a17289445544ff9a9625c227ec4fd023e001227ec957023e001a27bc77f137d13d666882ce827b041c09e44f18b4a34ba26fc5590795135e638839707a1134e0b782b480f7049403d42c18e42191c16044cf82960be41f5430389be092c3d8402b8a5a14ac18180b90056122225fc39705ee0f921a4c56d069112e669183ab0f4a2f14255cc290eb512366118d5f0f4d11f61bc8a7a88f3166c08385ca807b00f4619446d980e371222fc98d0eb51176304860b1b990f163bf83c487e3063c2128e0887af191428d412382463e5a1c7c68314a90506149814086670a3c19940d38e12282a061c8d51dbd002e061800a81930324005404f809e002a023c04700150116022800a8097012c0054037806e002a003c00701a5001600280d280f7001403d42c7909627cc44a41338a9e04ca084c033005e090c08442758efe315c1c7425b999221ca105c8311f2614744e2806b105506de62b83a907ad05be1f6825b07cd017636e88c70d921b7402e8fac818b32ac236405d809a017436e817d17c6036436488c7119222ec43987410e7e0ce42b587a5027e25445938a7b0f6102765a5829f055d0176300805d013a127435c86b3018a00d40db800906ba1ca40a0c18702e5031604e86b3093a017400486e11e0a01345f186df0dba18040a085b11b321c9c397835d02c6031448c89ab0cde) (ReplayFast.packedGroup 6 0xa5c1d0853104c6313c2c488c7113a0c4c29645678c06100431d45319bce084c01184fc89f3397c2604381809a1cd41c044c1864e130419742a58e6a0a5c00483a51e0e1734200863b031a30bc6ac82a5057110fe360843f0d7d0af63b982bd0ef113ce63882bd152913b639a8c5e80af144c28a805717cd02d605a853083871cb40e1441382ca104a1f4cc9b0f510eee56e8ebf09e6139c2f0433582d20dec0b5430b8c1e0fa2184c28d16360cd4184830b090213b41e0826d07751206242848111d913b629885c70a5d0eee2f784ed077506862f78b1b026e06841df833507761c8c185828d09db1e4c24285310a5e16442c683650f4d0eee2f788170f5213e436684810e0e1aa2173ca9b0d8a1b0409084ed0b8108763078d4481c734843d8821d01c62e0c3d2421d8ad234d42b341c5851e2f6c19981c482170dbc64f83bb0f9a1e4410e810a84ef0bd41478bdb066609da110c6050bfe1c941108e6505ea0b9a2c2c2910e6a0bd41d0833312da13f416842c18582147a2b2c391152908563be8a390e6608522abc2510fd10e161c289688a671b4c6a142cf85e20a3c167451780c61f7a260c0f1000912c61038a78895f39ec25c41b78e6a06dc3ba44ad8872115e3d8879b08ad118e23185e0894f0d44064445d841a1804376445b85ea25345408c3c889b181c78b444b852e17041bdc37b065d10fe10682070ca600d42488c910c8d0e3639a859881230e34048443d8daa1e42215ca811c650766399877f085607644d3858487c30bf41f0442d8f020d7c491815d047e1bca214c9fd0a290466178828f1c5a0f8c0a78119005e1434166873702c510763c8845a881317b4799848c87b71a440c6827d06960f6a15ec23d0f11055e0ab828705790ffe073834087fb0dec19342bf882a185c64d872280df01bc15f81150a390fd64a887b118ba1e921f4c29d0ed9006617e801883ef1c8c14681f6879f2b1411e432381c6172439f874316e612bc6e2431d851e0ed201dc7cd0075038619180e081a31a342dc404382960bd41a2838b079d0066547818d063a2f341a58db90c721b24263872f1c1a3bec2108cc507fe0ff45408019198e2e942a4804315ba385c37b870901a2218443a88e31195034621e8ce701a2215213ec2211ca5099675b8d3c8387182c304827f04f902e62cf8951078e14b43e680b8838307040e1826504ce2c221f3c0590f2a1f0a06dca8102bd00ee01d80db01710f863248f9f146d0f5e12f81be86770cec59343cd8a9e27e20fbc7230d521aac1458485090207dc47643c98836155a1e3c4f107b223620e8c1ab03a10f1661487a485cf081462640cb84be032a0b1c163037d003600682e68763002422387331ca10a4e1498d0e870f1194454437b81e213f21b5cd971b990d5e4908a3285ef221416f885e80870d6c0218752846f0bdc06181b31c6107c63d687e283df07bc11b81f0865b1804511431585223042181c033005e090a170c0fd06c60aba0aaccad02aa2d0214cc3030f4901ee14c807a848b091424442d5812a0aca161c2930c161cc215cc3a11e7a25b2158c6070e161b1a12bc6091f1109163dc88d884771cdc3384195832a3ab2117c601150618ea116c60f0d89089e26386331d590886301860504fd080639b88a283fb00cc17b8e2d12fd07461078f26839b1b4c36887a4833f061c5df417d80d60b84161416f87d221f20b3c5211ef101ee169807b059d0586026835b0efa174a062c68f0c0e03120a3ccc51b9904e617e864881a3238c43440b78d0622ea055ce0d016d01de0b3827f0c06064201fc35b047500e602082ff007e013401c835b028e01da01cc85f007e020c01c80aa816f09fc15740ab809a080202ec257085100e6026804105fe11440a585210efe017405583311c06140c01c85e7078a0a142c4854d0e461d0c44f884b06f614b428980b707f102ae026826f02de08b41f384a71e3208f42f1405d868a112a01fc0ab007e217c113804105fe1144464813900ba034416a8161166a2fe453e872312a217f42fa87990f6a1fe40fe879282c325440be8161115505f62ca895b057214720b0c289050e29f4041856d1d0e0e1415c87b111b2147c3de805907c103460b08285039a0cc41a2874310e90176228805d0662380c1a2849701a21d0c0b0828510e903462a68ddb050a0dfc51483150b1202cc2a3405d88a207440e6817d00a60abc15a829105263834068805d012905f64a88a7d08a2145c20784b104420a0c1428ddb0bf20914117819f02fa294a122c245070a0f6401a875b0b12127437b89131b9508be14482870f6a236464d83e1082a3b0a110c95114fa2fe43918b4f0f621e6446c87ef0ff210745b085ed03fb01b45d841d18a9a07364ff8161984a2fe40b088ab12a231743a1873f139a39820b0cbf9184a25943d887ef0e463204289859507ea12b40e6841c81bb165406e4139844e217c01f80ab11920104228835b02722c840b0854d0e8e23d40e8835b05fe27fc6128bf903fa0dfc5de41fd90d6254428985950f32324c28d83d70ff210fa0e8c291177e081c0c188ef0c4905861ad837116fa26ca09cc0ab007e0d6c42f88c905fe04e444b88a7131e01bc2ca887105222efc4ce805f044207344584139807e217c4648083076e114409c8e87070a0e1c4548e6f12a215842b2844c8273)) (q (ReplayFast.packedGroup 6 0x77c717841281f700bc20980d6816b0d44665894d15020abc15982f3071102c60c28f390939029e17a828f0a2a147402980631dea0b4c05381d302c502063648b8f124a22141be88a9001a233439a828f061a23041c388bb11661b34367808105ea28f4512843b00c60b4c168819307422524439869f0bb202d2040c835070e388c454401b90921a24449400d81f618fc39a82b7061a1d54040800d06ce0e5c72083a707520e842668713181623044548885070e21cc00d88b30bde1b3c36680b1112609244e188490e460ba4146828b061206841b68a250a620ef2058c5ef0e4617641468b89172e120405a401b9baa224c2a78130801b0204006877b079d00360068e250e6a02c4161801b061902c6712830d0942006e00d80758a9e22a200dc28f0a2a014c40e82f51152021441a400d851e389404086c90e6a0c3450382a3094204ac3be800d04ee0bd42e68ccf05a2054470a8e6500ea1de46ea840b0ace142400d8523176a3d04058400d81021b240068199084a103c66a8eb2801b0204364812b0efa0a8c1868735001a1de42c488a9106a388c442400d8e6a1b240408a070bfe0a3c18684a1047a04ac3be82a31c4a196c16b80630542224c424800d11090a86512882c801b0034454423d851e18d420089af00961d4c15082d0825717fc5038735123e1dd43b986350cb63c92040c0fb0d921cd4077812b047a0f3c3ba87731c4a2e3c3898295140e17fc04085cd1e4a25c400b81930cb619ac31b852502ea379418c423d9e7e03bc3648735061a0e5c72083a90e2625ac27784d5171e03442ff8dd50cae08f400d8523058a0b245ca412b81f604ac1cb80ef061a137c46342bb80f6012c169423d940e19e40c981b3058a01cc0ba84df058d08ce3058609051e0bd47328e07038504ae07d812b0bfe2e3a095c0fb057606e40dd86c9051e0c345c78a07025608f43b28789046613044b8804b01022b7c778856709ca2ed46c9412b857606e45c78a070326389407786c90e6a1de4389865b0cd62bbc79086370b9a10040ba801700f2013c4b8812b0f12176c2ee847b06330b1c1c0873d07950b1e16388368577231c39a82cf01de087626f830c81f71cd414786070e1203ec0dd83a718962baa07dc6c901a61c2430380fb015213b41d0821d129a08ca054c6070e121b040698735051e0c3426b82330e62102c15d8e410152127c3258f248577181c38486c101a61cd42758e2109223b646d08eb300460c62119c7891c720aec4b840fb8d92181c38486c101a61cd414781d901f6333411e84f3006a313c2748ed91b42322c33c8233058a0ab20fac73303ea13ca1e7c733079e1dd207dc7090e661dec60580fb18e106f606581bd0d821b1c00486e309d6127a187c7210d5e0c3c297453184da1f220dbc1b718ae08f2294c6910c79141e19e8790809317fc1898049136e141a036c06d0f1d143e5b783f8838717fc0e1450d8e6e182c0dc84f4854b1804152425985e20962201c59508050ae639a82b889af1ccc26b433580460cd221fc0271f5d087610e843e86271c4c18942019e8a0802110c603044109863be826089fb008c73344f98a521602002c5290009001e2948006898314a42bf44a18a52143a24fc529094112762a4889c8933151444e41498292227224bcf851139124e24c889c891f15e444e44738a7e2272235c53d1139031e063889c819b033444e44618a82227222cc4931139112e2bb889c880b16c444e43fd8b5a22721eec57511390f6e2b9889c87a315c444e43b1893a22721c9c48f11390e3624f889c86f7125c44e435799622272091c721024500ae2ac802a84b30a3c12c41ed8c1607b219dc33906750ae614b82b886971cdc3214335848223ea026c04d0b090236176808c862700cc1d840d781ae19420b3c16708e50806100846083e7182c0f9409785fa025a14ec3931b0d071617a81c48443383411041d1853a0742132c68f0b7508de3478236849b1804126426385e21432130c35b08b1097e588846a84931a3c1ee423985e60d2a109c2fd04910126345804883f318146f741f58c0e32aa0f7c6071e29076e18083da820b1b8408241bf8ef60e320a0c605028105ae00a816a830b150c44e41718a8e22720b5c68f02d505b62a5889c82d706cc061823903de3144543416996da14b20b2c2650cdd04a639983d0824717c42f981f881f7013430380fb025208f44b3826119063c5420281da81e316741ab40ef82d60e8414b8735009a03bc017812305ae3f4c12f81bb064e0cbc2d280f1000d048e077804d00660e8422582631402313a077c297009a0e840918169066a3564077832906621cd427c81710e6207d40b582f515be313c37b8b8f02d903be14b804d0742048c0b484f902ca13f401280ef1b4505b63a088c282d3379c29883fc82470dec39a829707420b5c0b581230e6205b46f381bf0c1219940228ed10579048e39a829707420b5c0268185037e05a42608123065d061614b83a102d61f7c6f3804f0626084c1938331030911de281847686270e8439a829705a2008c17a8cc5152505ae1d082970e6a0c4c16b856902d62f1c4b6825f154e104c2c681bf0bfe353c31d8401009d1636189837b8e6a0a5c68a431387420a5c026831306f60c9a189c29707420c4c19485698662231c1c0c04d0c510c4e1c0804d0166) (ReplayFast.packedGroup 6 0x1b241a88291116622ec4c5885f1a8205d461e82c50559027e1a882910016035c3f382d301aa02f42a68a790bae07fc4648351052205ec4a78367199625345498389150201141568443013e287423a417b8312240c61e40d7919222141a882910016088c0bd836719960e24156845b15b100be1a8829114f20f6c6de80d7005e09fc101417b8d9205ec0054223875e0d44148868f094e088c1018c3d0a7a04ac0bf8029182614240a484c706ae095a111c68f05220c0474d8015055a3614095823f04fe19dc221841f08ed05ee46088b30bde05ec4e188490eba187417485a902f2275c3ad8c09078905ee2f781c70d1e129c17b885f0e4629f4143828912a21d6c37f8c2911b21f643c784150c42088c0bd411f85220d443f384b105cd02ce30383db0462047c20283fd06d202cc01a8355018e083471786c7071a32e2005c00b11910a5e16f8a6c8017002c442411f8e1a1c2c08f824f880a00d2118c3db0c0e047c1b480ac823f1c343858035019a05c41bd86b31ba504067128c43024a047a074c05316a502ce474847a815b0f6c164837b071a374401483a7018e057a005c00b01d221cc2a280ad0dba180451a86f70d821afc7738b7b046229e475984cf06f502b6074854510e6224c005869b0e761a144598419146a1bdc14b80b305b20ba41758849106a071426786e306f602b42f586be8167002c07488730a8a224c4ae8a35116610643ae869b0e76133c60485130b522d4c1ed83a900a61c842f687050496093c1e083bd063604b419880b302020dc214bc2f70776217a074c00b07ee0d9c1bc8ad906ee0a5c6fe840701d22ad421740e9852e224c2e288b308321cec21b8513156a03a43d5880b0ade12946e885690051101e1b382971bfa29e43ab8cfd11261a6c4598455138a1c121fbc00b07ee101c267842e880f10fc203875a887f0a5c17482eb109220d41a881c50af638ea203c6f7112622cc20c869b0e76133c604851307b60ea42f6875d11761624164838d175e24dc1d342c992260b221fbc2f710be0fdc3ad86f7080d10be30086dd065e0f6c1ae848106f63742203c6010dba0da453c87e687ef1a6c39d83bb912622cc20c84371812144c1d487210bda01bc3ad43a991661a14449891d12160d9411186da80df01bc55287048017002c460435d87b61d4a184c5ff0d1a08e2005c00b03aa0c22036c06d07510756442854511921d742cf85a90b4e1d6c7a786f70dfe17fc46c806d0e6e07541ab893e83ab1cdc00481b9126e0d7421881d50a2e147a036c87305ee217c1428abd0a6e2cd403643098d0a002c2e2873b1192224c45984190bde242c4eb86cf04e314bc28980e909b507fe3a98a790afa035a076c8931182285c45d40bf928a1d2406383088147152c1ab829707b60f4c4a28749018e01461948f2b07fa3b640b8400b919201440058f1d06a23d3c1b38961156a026e2a482d28017014404d85090a9612840058a7913d2063c138400b8a961cdc2ff829106a21f9c4a28bcf001602fc07683330c4e101c29383ba81370a441a883db05a61ba44a280c7160a25340958d1f05260d9c156805f0eba1d6c05183050b121bdc6b6893709d205c2028c68506a20a440288a6111923a5c0ff8175055a30f402989e90fce10bc04d82c585ea080a0ffc91d112501460ff854d14f20f6c289805113d2014c6c88a9283ff0a441a88753085e026c0ff82f504660fdc1578f17005e128402341ff8e6e10bc1a88753052202d410182af187a10fc17982c503fd0fde14882f504660ab478b83570a1a05fc34c42039f222a045e7409b9166026c2f788c081371a1445983510ea61b24148861b0c3a01440ba8509055a30f40518547085e0d443a9829107ee026c2f084c30a0a138437780330592080c09043f7998a3e441d3c357074d028e051852681e3215c452890501e104d609a85551325000600083f701bd15a60638328892b183424a86be85f70bec0b5454b8bfe3c5a2a4c0c71289151e2c4832084cb270c13288cc82b7056c391454591920dbc4394543906a0e1c502454185220044208836883c73b6415840d78406078c06b80048a7f02cc4be40a5814a218a29ec2b303060acc0c48f708a63235c439452f910a167c62a45239e3a2ad2017c009179e001c0178aa701ad124e24980ae8a13167c19041ff8d3207fc0c844fd8f0e1d420d5c16f0a3901ee0d5807a89df06e403d425d8b160972272c3b10309121e35786ab0dfa121a26bc37b0d8913561a2826b17ee024401a80cd12c113061c6860d0d7d127e1d88090869b0d34213430b841a1c443604181830206b418544819efe330c01a8357080a0612197c3b109fa330c197426b8c0e1c2c135447b8d7e0f3e1bd80288753254453e88d884f3186c31185f304523372120c27904823db2197c32306ae0a061d880af87fa0612050c0af0142178a135c3b10d7d06d62128503099611fc22c8f95052e0cbc0668149006a07e40da828104d50b261ed82c8874f052424c438185ea37ca1b6c3d90b550c8e1e883dd00510c66003804486130ca4397849885a70f6c3f342d18b121262164c3570309027621284211c0602740ca42c7978a249a0a8c48f02a10b0e1a882a1855e0ab4124ca81025508f627d85c883a7163c19141a19f220a4a0c9c6030e61054622580288263001c002827e8257)))) (q (q (q (ReplayFast.packedGroup 6 0x12c360876705ad01361a8804d057101d6102818d0ace011a038c28f0e1202a40698c4f06a213ac555824280b3002c00e801100b20adc151830d0146153c28a807102522192038c00b061a004415b80a30a9e1454099858b144a04d40428b6f00e10166147800b0e6a0a8c1a883a1009a2f1c161845b08260c0c6d5401180160c3400e80750dba0204151801100b2153c289840f045e11fc6a9405990fa215c43582df050a03c2008c00b061a007403a86dd05461804183835105221f9c185854100220c5c2a68411006a061c28a86bf0936124401b805308fe00a450f80d9010601643de87cb021d020630087330e12034c06886c10196320c65e8bae80eb020405a807502ee220a03ac0b50146002c1868075003a0a8c42f80a7019e21c451e825d052d033e0678928816b028c03a800b02d20c32040c00b003a0a8c051808100ea0c3431f885f014f1454289838708a6047a040c00b061a020402989ee8147002c051801c810317fc1518351052216f46a78c3d052604ac209804f0102332a03ac01d00160a8c03a40a3854622a2040c3131d5d00760bd800b0146020407a801d0e6a042405a80a6825305bc0d585cb0a5a02143e240a7910a0e1c2a185cb025a029a05ac0b5001604a40058109016a0a3c18687090c0e0c7405484a10e921b9447482110d8e102c025829f18860b5207ac8b301ea0074005830d014627e40da887d10a22194142851313de1c8c2f6816f0a1d06d645485130a2a10540da884f0bb20b2c5028c0116de0f9a0dac00b061a06d42f68530836b144c28a89f9023f21cc1c3828516de0fe439140f5916622140058081061a028c148835102f614540298c3d055e05d408f885f119a144c28a83c913f206d430a88bb0b1628b46028135125a2dbc02c80f50f8506d66a088ba823f002c1a882910022104418687330c0e047c51f8cfe82f70074454411f86a2002c1488011061a1ccc30388f7018a150425081908147002c00e807580ea0c32040c01d0016047c05a88b311820c342f787230792020443988a90a9e0c3c24284831f4e200423280a2816b0a3c00583510742013405a411f823e22ca0b4c51500a60d441488c3d0a7e04aa08fc01d00160c3445488851182217c2a785ef13de27e429b8c450e460f24289811f082a20143ca84d10f86365200ec00b0ef600740aac1550afa32b200ec00b06fa1b243bd81cf000a21cc0b481bf11661bdc18685d9118217bc0fb8723121600742ad828d04ca145402b861d00a620d40ba8ef482d322cc005877b039e001443988c1190e217a002c37d0ef60c341a882910ea229e411a8dbd1996077c1d28005063104562c7847909b20454289852b07b2168c1f98244823f30ec64d41158ac20e8a086c44b0ea503d63ed84fa8147153c1e6823c807714341ab400b8146002c3c380ff0146002c3c388c9007621f443f810d022900ee051800b0f0e232407a8cad0a9a259465681150a9a34c449e858f13de14b401d83c6822b32b4247844b1b3903d600588a88147002c05188c9070e096a051c00b0f0e0eb400587870146035e1a8874e8147028c1d784c901461534014823f1ba20a4473c40a380160d4427e409f97f233da04dc0cd080a1262005c8c9014614bc04f809b0dba002c1ed835d01662f6a051c09f01ae026e04f809b014502fe0c380f503d9028e0ea88c08137026c04f800b0146167c55a8a9f1ebe1bdc218868b1485028e460809f07a6026c00583db0146160c78e88bb1ebe3d3c2fa858906ce02fc1ae83531ba2140c21281b50726132a051c0a30229026e04f800b013637e40ed88d08167140c21280b28137027c005809b023e05a4126868b0d2222fa0b4c11f0432027c04d8e4b0dee253c30086dd0d7e0d741bd8bda823f027c04d80d78c021b7408f409b81362324036c8c110be21cc1428bf900d9026e464809f0a120f6c148835101360b4c1948e2f01ae2f3a08ac35d16fe066206bc6e712be079400484a302e1035608a855681870f0469983be813f027c46440ad8c0e1cdc34781b3018613d204fc0ad053622cc44280ad013e035c34d847d04b6167c2d388731176176438185ed11b21c8c3dc828d17ba1e3c20a83fb01aa36fa06bc0ad01ae15144a740d78016027c1ed847d0c0e18fc37b869b10e615144c18cf70b12092c129829710be0a3c39b855110920ed41748357078224dc0dc812d04762b5c23140d58952122a056c0ad110902ce1bd84ca815b027c0598ab506a20f6c16980ad06e21ad406381de816722cc04f86f7015a02cc33d88cd1386129c56c894e815b0d4414883db05a60dc437280c7015a38bc55583fd006902ce5b183510d3611f405988bb0e0617b446c87b50f72035c36488e90c36035406c841b10921ff43c840d7860e1f9c169854d0b3e133c1e4816906e5035630e861b02ea0afc5e8885e81671a6c31f80b30e0a0ddc267409f9192027c06a8f1d0535035606b8885013e171439d88c11166151436786cd118222cc2f788730eba1c8c2d485a705160a3451a80d504e1035e04f8885118222cc43985450bde035c33d89c31b9e21cc391828510be25bc0648c430eba14bc39583631af616241ed849881af17bc3ae87230b52169c145828d0c3628d406ac4150dfe236a05ec59f06d9027e04f80bd05a6148c46440bd9192027c4428f1d075e) (ReplayFast.packedGroup 6 0x12f44a1817108de2a045448a588153140c21280b307a232cc265839308b2113c11d81670cf600dc78e8f4f070622ec42488c1032e02a211dc18d0a51074e43983b7177a0dfc11e823b03a622a211ec2cb1ead08ee0b0805705e203dc0ca8c650c022f8c097837b0d7e32cc64b880715ca13147518170816f02dc42440f785e20a3c011835901ee2d54137412f804e18045f1837b1b4d03ee4a380fb1a16249c5f984b5193103ee1b78d2880af015c08b81350bda04bc08487230bb219f42f68f33051a14d461c813f0152300c07d410786721d1202bc8b31176041c2f6867d1efa176439186f917420a343d28be7125a068c3fd8fa70e2e015c63d410790de21dc2f6867d1efa357c0834235986a0ffc6194231866e251c694856b1782260c51a859705320ef2117c08d0a222d0a02bc5591866176402a8056845b0d5c1054223868e2aa210bc3d10c021b7c1bd832f090102ce1e886df016508561fe850108dd08461f783a681e720d4079885e820f27340534067820e019a015c2dd0055082e04d8281006907fe2d48b3683ef1cd46a6800483eb156462e894f16d60cec3a140d590f2035444141f183e2211a06ac6810bea3ccc06a41f18d0221020f6c1cd19d61e920e9c55303a503564938a2b01aa277a0f3c38b142903be6148abb0f61001600280ee83c7001415e41df800a13ca0eec0050a1507560028e5680c3001403041cf800a079a0e2c005048d06fe0028f8c837b00143d941b5800a3c820d5c0051c2d06460028e6283070014195417b800a371a0bbc0051bb505be0028b8e82d300143c24161800a1e0a0aec00510c10556002878882a3001441b4145800a231a09ac005117904ce00288aa825f00144654129800a225208fc0050b0d046600286f4822f001445a4115800a1baa086c00510950426002887481cb1b5c21e40c3893e1272016c67d1a6e308c2f68f7d005a041c1bc8d2903e2030a016c67d0bda3ccc69b8409005a0cfc3f180e50e8503ee146853517ba1e6446c8a9f0ffe31e43c740f9800a1ccc34780c5074a07d2079c59f13f503c604d80e984d617ea04fc37f184a027a06cc44d06ae2a4410781e31e5502a64f289df124e09445ee40a78a6a0fd2051c26b0982112476f893706ae0ed204cc185071a0e9a01fc47d12a212e200ecbd30645002e0a2839507d50016005801d0efa33cc2a680e9007e07643f6842d02aa001453c8a610c8a21cc10d80a30e460a14146828b10b2015c412403f81d2002c00e826119e61df418684f901fa03e4652803f014e0264054809900160074053816101d21df46798261061a13e407c803f0a4a005c1ad80f3128203f4652892505060d84780863309c60a9c2c5820a815302a406c8a2d1f1d026600e800b19e62494130830d09f2029c0b080f101fa0d6c1498ca5004603a43be8a39042a1ccc13d8b470131029e074800b003a1df46798261061a13e407c803f002e03f465289250a9a1b7405386950a4a144c20784e30416162c44640f18e5a18ac78040e980160074130892519e61df418682fd01d213e40148241066903a6005801d19e61df449282fd04be0e641cd803507220d6c52882e101fa1cb45d38f7b075e2bfc208877081b3229449488a681532174494885a814f1ccc005821514721df418687090c0e0f540de865700690076464801d001603a406c835b014e329413b80530dce03c408640a781d2036400e81090152029c00582ff1be61b9c2258e828153002c17f835b0152067c1488bbf1be604ac4ce80fb004a0c62084c0d900160bfc1ad80e9003a1a6c5be854d021205447e7818f081e340a084c1150a2a014c15782910b3e045a07fca4d02d90366074800b01b20d6c32282f1030e063c09780ff06ae05445038b7d1f3103fe00580d9194a014c00e80f193de22a2074c00b01d222cc07882f9025e042407f40f1916603a400582f1025e03c407fcad5118103c6074800b0c8a03c4178812f06b6007445980ff023103c6074800b0c8a05fc178812f194a22cc0788119936222ea084c0e900161914652828f06b6007419988e906e204241c48119030608b425d8e0882330e2413f81910c1a009c36284f9071903d607a81119c5a1752084c00b06b603a4199837111d2191465281c502fe112c13f8539092903fe178828f01ea38b408c8ccf1c3103d6303838903ba078c04a40f19c4a310c1ca836a81d303c445980d9001600e417f8291112603a44ce40f1803a029a06cc85f106a0074454846513f5035e42f8835145a22a2069c9fb1059033e1c6816c8197139424c80cd006902d6436878d10cd02a67ab858f1151029e42f83871da900fe00582ff007d028e17f814b007d007600587ed003901c642f88c111760e3c42440598b3e2ad44a7851b0a3a095426e81110e0900be39b81b31c6a344414e834b1c5a085c272401d8016029c051800b06be00e402c83db005e007403888c510c6321c45b40a38016028c053c42d0c89028e02c854d07b600bc2fb80718b3e3d5a017c57d00160d7c3c0802f01ad01660ae800a809b270c4598ae91181007643b884f1dfa3182002c77b039e0012008c291060a0a82005c00b061a007415180110e6a0a3c02c86dd0c0203fc4c084a1021201c403a8c2f009a093434b80a30c6210945ed831681470a3c39a89810c0208bc7e7840b0422)) (q (ReplayFast.packedGroup 6 0x224005863f119221cc42f8f5711c60a1453e88d70b4e2a9434e8704811b035c044c031005e002c06880b50e6e0a3c17880a900da02343a0873f0662153452c82ad00a605d4055828f11262124044883481570bc414782ad030e0d5c0c785ff022202bc70480ab0c620e4c769408d806202d42e283b70016232404a88731126230442480f70da62e843a18797039a1e4419887d701ea296409e883500a6023207bc095003617141db8893118221243698ba10f4a1e443ea8803027a03d4117883481eb0bc41478111099a07fc5ba84aa815330d419880a8816b002c0178031016a03ce1868ce70d920034439808101bb217c01e8893020e230205acfc50169035e34d8078816b02d415540cf8e8605dc0e288e306fe0a1437b8b8a816b00bc0058e7102c203dc0ca802705e20a3c39b80d1016a22a43538c3f066229641378cc5029e046c6e6893a816b020c46483b7115221cc61f8aa10e7a0372058c0f31191025636888c0809b1d0c1ff8518805f00bc01880a5005e00c43428ebd076e025419c8ae70e7e03ac058804c815f0bc4147850d06ae1cdc0e181111d6e02ba058c1c7015b1a1457388b31126105c06740a595ce1d0453780a5066e21e41e1887e814b21b42f780b4812b2b9c0f4874101d621c443685ef06ca03ea017c03103ea00ba03cc00b0c7e01e2017c30d005e0294439402f861a00c434d800b0c7e02b436487410e7e0cc42a6802f0d3201e43038737051e0bc42868357012a0ad405886b302c900be18680ad0d921cfc2a6874106621a6c005863f05fa016c093802f00f1033e20c8278805f0a3c7128395005d02b6186869b001618fc036807990e6232403c885e813f2a04109407f881a08940c24079850a027a036c2f1051e01e41358110806300c410e80310796156400580ad006201fc46483cb10e633242c4854d0d1617fc06780c902e206f439b806c81931b240da8637084a10840c78187092e00a203fc00b015a03242ac873f0d9201fa064c00b015a1a2c08280310192086407a85cf10be035c00580ad0d1617fc0cc8637084a10840c3802906ae0a7c24b8ef310e6018c4f0411591922cb442f40f58062002c05680d101af1b2479440c98d1617fc39b831d06ae06e40c38cbd156e0502056c0ad01920c32067c0311e51032601884de815b21cc01880a5919222cc44285450461027617980ac80772b9c6734031801600c401d8039061a076406b403b861a0034673403180760904018403b8062002c04e80a5022a0f8434585cf00750276018800b013a1a2c1f086e10dbe173c704824700770bc401d8a06813b0274052c039048d027601881d50016181c364873705e208dc39f854d0e820cc404e8243012a0d5c15a8cc5016237341d88262813b0bc414780f5055900c600580cf006215640f4807f8a26103c0cc4031819e0854005809d014a17fc34583e1033218dc2e784250842063c0c3802906ae0a7c24b8ef315f601fc0188a5f02d902964598873048a0294462409d80160bc404e800b019e0bc41478ae703d23af407583310192064419c804d916623040268ad50bb20a345f340c98d1e0322067c215019e091e43988c9048b20d4623885e824f0d5c0bf8072819f002c10a80cf00f10276345809d0331033e34d800b0c7e016602c88c880f30bc4147873704d638b413182cf199e31240dc803506ae01e409380ce84871cdc2774215801600e417f828f04660444121824515ce339c10a42458d1606641f88636842b00e400582ff051e0444573873f0a9a08540bd42438016020c01e826a82f305e41a042418d92339a0c8c871107a21b43438d2a80e3206c416400b828a002c10e807082a7020c01e40858ab230d469c8514801701c4120800b1176224c4e881531461002e03880850322090400588bb10e620d442f806b0582235a005c77f051e0bc41cb85c312e203dc12c8cfb032a13dc005818d02c610946cb803304ce113c2e88776848301c4042877f03220c3417f814b0ab2145461a805306622e9c269419180e20c340c884de847f0c340fac8b30b26224a0e9c14b05fe1dfc1cb825909ed064604280710322283a0dbc2f300f506463bf82f1072e06dc12c8ecd07c902160a28071061a22a40fa81d30aa60644042851483eb22a403881f500e20c340e980d6847b25c403188a9144a0c320e9c1d3028907d627f830c83a7020c03881a7807a0c32083c5590a6e069c3698106832f2b9c673830c81f721b47be834080e3051446488bb00e2015c309887301f622120b3c14d0bc904be1fa87ab1bae348207dc36f01f501c60388144815315642144071919201c443981f5117501c60e9887300ae02a403880ed1e2103fe2128973047503b61e8802501d901c643981d30152015c09782fd031a380c03880ff07ba354477d83b300e6059c706412f9176217c570884880e3015c05480b3027201c207fc0570052063c70180a90e7218045f18105168a3d5c2c4812f0d2e3b9c2138d511e6a159c01880fe825f00a40c78b450c0200e42108e0d1dca1cc47c883568153074c02b82f101520094011835907ba0ccc52c86a70cee0a7c1ab812f02cf0e34058412f85a23d7a054c05710e6074c0ca83d1015202cc076c601025e0dec0768be31e6903b601883fd1a4e05c2059c9071e3a03b2054c3d10166140c78e80a90d92) (ReplayFast.packedGroup 6 0x1902031c0610d9200241488301031a09f45d68d5480c3054c003830d119222144a88d2300bf11f402ec8b311761b5c246405b8fae062a02bc90703b602da026c6c901d205ba020c083007a0104003830d1192217c044837517790106003800902aa01041d08735033613b42e682948083001c46488a90772221201fc0070b8a020c00482b70702085c020803f0eb6211469182e91a0e0134021c5350085013638180a6807f0de402181f105d200fa021c8b912a212ba01fc37906ee348c01f404180120c1c06a8880807f25440974039807e217201bc851005e220a005ca6110fe22bc458833d001500be2f7873f01d600241838ae906ca3df401087ad06821ffc3f08375130a262c0d281570dfe07ea012c39f0b9900662b5874101d609e44488419082a14445f8822910a60fa4391400f82fe0742005cf33058d001e0048291068a0bfc0058df3033e0d0c157802504fe003c18689410722001c18a814300ba0f8a007c14505fe00241488345055e014c61982ff00120a441a2800b055e067c13f8df306ae003c0a583d10136124c04883ed0069003e17f800905220d1400582af033e09fc6f984590686009c156807708460d5c20688c902c209bc13981431c3200d41f284470e323c7a005c009001e0064005814480330bfc1a2830d12820e4418a838900ba0ad41f1805f028604c2005c083007a22cc00780090032010c01c88931386105c20c83b700120c1c005856d005e2b9c75e889102f209e2017c417076e0024183884910be00bc45d84d50d921d040bc8b4c805f10640ce85ed16e229d4622843518e90066007800902c2006401c889311660edc45485630015006617f834507160f9402e81e6801f051404181a7010600f4020868500120edc183800f15ce07a475e856d0ad60d0411488911165003e0208009015e052c2e28685038e020c00788931192254429a88bb087228c4031801910be0e1422b40199cb60f441a281fd03ae1c9c105400f868a016c26a400b8e861cfc1158009060e1b5420c804c80130024005830d09be0512004c009001e0064007800b061a002401b809512e20784017403781060182007c009006e003c03e4037828a002c1868559006e1d0c1988ced174d00de020800f00160c3434280570212045c0ae81cf02520a1401b89b1026a166c0b781bf0c3501860d3800a80af010411f800a806f0f34099400f8016002416c828f12e2003c657814500160e5c11e877f04ea09640b78a89097d003e005897100c60c3404181d3007a0772005c0090016003c019c88505d22122007c0090016003c011c88505d620d2007c00900160bdc005800f05f6051400482d9051e023c00581010149003e0058057031a081411081831759002e004800f0032003c0048f5b028a002c0118025051e003c00482d9006e1cdc0888a710066052c03080a900db0f441fe839302e101867518d7b0c5900de464800b004600cc059828f00120b64042850301da0f4478e894308dd008e147819500463822019c3b71192100c454400b801e00240058018801b01e424c400b815e171400780090106002c4e48095007209a401b400b91920514041803d015e015c00482d9051e04442668033001e270c439889311662e8420b8bc10a6a002c00688c0806700cc0a585210a020182034c70b07622042030c0790bc215340f4873f0d9201b2022c0a31191006641a82ed1091003e004800f00fa003c00c80af0b8a071c041804102960184022814480c301042ff80310d1a034451b818d0c9a1ca40558061098e080465a8096808b21cc01bc685112622cc20c841717822e8420e400f828a003c00482d900321cdc022830900f638941ca828f1c6a365c01b887300c6224c4598bc1082e17645d0843311d90116712836708ce06cc34784450ce61bdc3ad88c8801f0064712836703660c2439b82b7038e0edc0048083008208cc17787e50f42003c464875b0dee19e4218868511262d9c4594019801202d403e8083001202bc05a8057003217140e388c91176241c439813f112601a43808535095900660c682d900721a4409c808d0d4e01cc00c8e030c06394c212804500a608ec25e8b111866127205ac14500ae2d547018331015e03fc059c0a901da02cc464409f85020ec41ee83d1013e05b2057c8c9076e028e45484030289025608682e302b902360ae82e502a10226201887c80f30ff4127403185fa023a017c06303b900260048144801b0a3c178806d0d922d345a9817513a9002e3d28b27095500260178031001603cc0048559001a0f2a004c00d1e52003400483cb11920254439873d174222141b783bd0b2e042c1df4009801600c401786c9001a05a434d808900f21cdc147831d01460d5c71581f3001232cc20281eb06990226017800b0d9200c400685ff1192022410c80cf0e7a256c597408981461bdc29d400d816a00c40058089061a166c673830d001a0374439408981121b2439f8559015e21cc04486c90e820ce439f80eb011a03d2057c089011a035a055cbe306b217fc346805b0031023636480b5001600bc2ff8737051e0bc418482270f6e0c8c3a0833114b202ac1568a810d4e18bc1ab831d035606f466281711b9a110449d4089811202bc3a0873f01d60234439833901eb23244608069022a217c7ab856b0dfa044c07787a4815f))) (q (q (ReplayFast.packedGroup 6 0x242000c14500020c3401d80210003003c0f48559000e000400781e91d7a0cc40058009005a00441db800f03d23af40758009060e00aa016c0090a9a001c39b801302d200bc3958357037205ec0198c4908d605343ef802d0bc63cac2738ad680670a44028402f8012004c39b854d000e0a440bd809b001a3124017807903760e7416b402f829a05a40c2802d0bc61ac425b84e108e20f7c251400d852238bc006402d82d2059a007c69b001e002c003800100120a44016802f060a00cc3a0873f066200dc1ab80db055d00de2a68009000e0a4401b85890082082c1068e2f08e607ba01bc009000e1264065818515022fdc1bd8db5023100ce005802d000e00bc18280010c0e002414886c9009a2fdc13580cd00661d0c19881211556057c103835701320abc0b680fd079d00ce364854d02f600e4240835706f632fc0af402f80120004017874106620362017c00900021b240268bf7019a0e7c4b0811d06620d5c01c8742805b00240008013004a00661a28357041e057c548846105620242009c009068a001c39b82f10b6d002e01f803b000200fc01780331166071c46481e915ce0064228856b1d7a03ac0038df9005a00dc009800a807f1a6c0078009000200d4303800700660a441ab803f0e821cfc198854d013216245558e2b0082082c1068e2f08e61b1a020c1c513f601c201fc009000200d41ab802f00660a44364804d17ee033401c8743066204845558329040e02640b6812506460dec1c685b3023d00e62a6820b02f500d6303829102fe06b43b64033800e002414882f30e6e310c71281b718920e7c6cb8dcd00663af4198812b056900ce0d9800905221cdc00382f3188638941cf8d97057635cc01a8c490c0e02741a58e2b0cae2ebc6b38ce702d900be003800100120c1c1db82fd159a007409380251d7a07a4075802b8ad60d04114802b116500b675e8229005733a446040258012001c23684d50d921cfc2a685630196082c2c480d30389007e065849d12be0dec188400b95ce1d040f480eb0ad60cf43d487c10f4a001c01c837512ba002c41788b100ce03ba005c007005e2b3c350400180020c3401d802100030024183800115ce29844598ebd0e7e03ac7be861b06ca0d043d287fb11923c747af800b034a2444460400b805602f445c4001805a001c41a869b0016221446485a100120c1c4a78c610b3e2a7c4a8837700ca0f1c00080df0f72122400f855d0171002e01680070012002c01280b0805b00b444288c91176273468688b318de029a016c8c9076e0114004846d068a00fc2a6820b06ae2a440af836708c21d6c37b8912805713c42044025868a079c1c485e88017002c0cb800b00430c3434d800f8ab20024183801d0e86144c19f833d18661cfc25980210f2e1ffc3e8810f07e600aa005c00f14c22b9c01981c7000e1d040f480eb004a15642b5833d00421ffc020800b005a186c20a861d1bee121c0ac8cdc8083010445b402d8066003c5738741038e00940f4856b001600b4021404182b61872007c033038e001c41a8023139a00fc2ac856b001e217c035851f18ee22140208741067a1ea43d287c11796326c567843b115d010602f88c8807f273400483070e7e1d0c46480bb1b8a11f44a8805c801f0024007835705e615342b1809911521624105851d073a06bc5094033876e0094004846d000e0bf41db8291003a049c022820b00f20c8c04f8091044500762ac801d0e7d00965308ae700120c1c39f856d0ad61d041a08f7d043e22bc45b88b11d22299a00ec55900120c1c3a18513045612cc11a4007800e051200ac59f1bc5001e0a980330c26001c00a802511a20c34464888510be36dc00e8c5d17e6348c53e895d09723262019c007002a0094468830d01062324442884910be36dc459801d18ba14d45f98d2305b6048c62281a2804b002401f804105220bd41198737004a00cc503838106ae061c64b81b919c20ab4049831f00d900ce004803f0e6e0094026801d802a010418685c5000e020c4648885109200cc39f8c5d0e8215b419e8951014e1e5c5e2847d04da016a00ac03f00120a44180808f00c21a1400a8007061a05a402080570a420bdc33d8d8506ae007439f854d014204b42b6874110be23244428db7067a0f043ad824b014d007614886c902de013407880cd1f6e0072030c06100ae00fc00482910602023c0e3830d0c7e001c464888510be36dc17b88b314fa1d746948c5d0e82169c19e87a904f212e43ad806f082a326a030c009007e0a44180808f009a040c18688c90082015c2e280070106221442f8db705ee22cc69486d701ca0fd43ea813b08bd015e01f800905220c0404781c70082001c0b58e25073a0e7c02687410e7e153407580ad001e08b201fc06300ae0c34030800900e600fc020829105ea08841c083d10e820cc415682af030e09fc1ab842308b201fa039c063061a00fc0038741180e232444288bb1166254429a833d0919015e01f8ce700ad018e01f8ce680af0c34004829100ae00fc00388c9110a22ec3a08331067a0cfc1a1847d081222ca02bc057119900fe0a98063007e0c34030c00711a2232444288491176217c6db8d2308fa343468383f4807f054c00480610702018c3648041000e0a4418683d102d2232401f8521084a140c65984cb0bbe0d5c22c847304fe) (ReplayFast.packedGroup 5 0x8ea007c001000a002454780b6800b2334000c145001e00040048291003a3ec4003830d0046001400c84a1186a0cc450f801115022f3c0684023801e00040048291003a3ec418680070942006401183a11d5e020418986df008e32fc50f40238e120a4422e81de803b0514004800f061a007400c8005000e30d41988001052200a200ec0190012003c1868001000e0a4400e8023005333b450f4023801e0c94186401d8032003c1868001000e00240fb84a1003a1b7c65f8b5505720f5c5e3401d83ee1cd41d0860105220c2c03a8c2f03c60b5c20882a500950066007830d076e0072007c145001e00040038023000e0024547802b1075003e00c800f119200742af88c1017a07b40e68c6c802700241a280070e6e0bc41a78a590d4e051c4a5400f9192004c0008019001e00ec19085c5004e11f42d388c10b5e2b646948032801f004c0078019000205a400482910bfe001c39b8a0706ae061c0dc846902e60824060868b0a4e00a419180790bbe178c358814d02e100a600c8013110a348c1dc88a708fa25442d78032804f001c004829110a2220c4148951139a29f407781cd0fa61d0409e8331005e021a009c8c9001e00240008291002600c41a283b7003200ec2e2800700020024460885f109220d41d58a7d12a227344fd853701de07343d285890fa61cfc299813d0a9a072c04387b500a6015414982110f250066000800f0d3618fc00c8059003f001c0048039003e0c14353802706ae00ec10b8323197e00a4063800c8077001c594401f80720a440c680d103021b7c5f18357197e031c780832d1c5e007a01cca0706ae06e46fd4019801e001c00980b10012000400c84d50d921b7c5f1873f005a031c2a680c2801f000400380090522003c01c88c91e9e3d7c1b38ad90e720d142cf88e5018e06841ab8193029100e60048001001e0a4439c8981006e001c058403785220d5c6fd820f038206a401b8a8f197e048201bc6010dbe135a007c00f119200ac44288bb006e2302007c00f119100b665f82910071003e000800f00120c1c45d802d0b46156461a8ce71866253c289822b01ce12cc5e28340805b22146868d2300120004148802d014e085c10d833d197e00a43a080c717b22fca01cc961064e031c708402d800e20d401688a8801f0024547800e806f16bc69185f5124e3ccc1bc80338f6223640e6873f0e8215ac283402f80a6287a013c027031e3302016cd0d1aae04dc69880e2805700241a2800708562962010c559186a00f439f8513069212cc6e2400f801211b41a280070bd20bc41c58e3302c63124166400b8c0e11b4148801909aa082c0d8832300d2)) (q (ReplayFast.packedGroup 4 0xd145558564801b0014000867b000e002400785ff151e0c240c680d1146e1b242638cbf1b46014c39f854d1502006448c84011866003200cc00f0012063400280d1146e131c6d18007197e108400ac0150356080a00ac009031a00140688a37098e368c148808f000219ec0c082a8801f0054573800f0e8207a407588c91182221419e85af014d003e00a82fd001d00560008685000a002401a809d10be0064464801d19ce15642898619002900760038005013a002401a829106ae00ec00e8589013215341e883230e7e32fc016820703121b2478c8120803b26144bc401980120c1c1db8021000a0d5c012400f80120d1400382910f760924157400d852238bc4b0895f093100160a28001016e0034186800500120a440c68559186a0cc473c400d828a0014000800f016e06340068559003230d419888c916aa2b647a74019800219ec0048acb1f4900360028001016e0634483800f000e002400e8023001a15341e883dd197e368c1018018801b00240c680010cf6001c1488029197e368c5aa8a811c5e2584006807903ca1cac0b88a5f0c7100a600480010cf6109446981f904761cac3018149097a1272011c005000219ec0048601047200dc39c832c803b001400080b7031a241c00482911152158c3a1881b06621b2415980198c3e) (q (ReplayFast.packedGroup 3 0x6c0078007002e001433d800905220d1400980031f6225040ec804915020a4c0274003876e00241838021000a00241a28015001600644648c5d0e820edc0048307139a0d0410f8007000a003c0068013107614d44a889cd0bfe000433d8999076e006c228863f106a212442f88c100d627ec29b80ef0a3e1f4c09e8087011601540e4800302fa1d5c356401980120004006801b000a003c2ff867b05221b24064812b0c6d00560008005001e17fc33d8994801f00344e18000801b0014003800905220034007818d01a228dc7d884c7080232fc00a8da2801f003418680010d0a15640f480050e66002414880f9018a) (ReplayFast.packedGroup 2 0x28a0014000867b001e17fc003830d0005001e2ac86108007001c006800301c2001400785ff000219ec00488c912a2007c4cc85350016009c460801109720cc45cf400b801e000c0068005003e0024000801b0cf60a4439b8a07017e0d5a001c001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438090 : (runProg 6 (evenMask 217) (s2438090,get4 s2438090 0) p2438090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h43 h56 h58 h59 h60 h61 h64 h90 h106 h107 h120 h122 h125 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u44 := (R u60 (R u43 (R u42 Z2226 42) 43) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438090 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3689,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1034,(R u65 Z1675 65),(R u121 Z2519 121)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4096,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R (R Z1215 u72 72) u120 120),Z1860,(R u60 Z2655 60)⟩,⟨Z682,(R u90 Z1415 90),Z2042,Z2823⟩,⟨Z875,Z1549,(R Z2377 u106 106),Z3306⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3868,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1067 6),Z1722,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z568,Z4139,Z568,Z568⟩,(R u90 Z1296 90),(R Z1900 u69 69),Z2704⟩,⟨(R u71 Z726 71),Z1460,Z2267,(R u57 Z2927 57)⟩,⟨Z913,Z1573,(R u43 Z2395 43),Z3357⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4036,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1103 70),Z1773,Z2600⟩,⟨⟨Z610,(R (R Z4158 u56 56) u120 120),Z610,Z610⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1946 70),(R Z2748 u125 125)⟩,⟨Z769,(R Z1502 u26 26),Z2320,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z948 u67 67),(R (R Z1612 u64 64) u160 160),(R Z2433 u107 107),Z3415⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z4075,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,(R u71 Z1150 71),Z1828,Z2630⟩,⟨(R u6 Z644 6),Z1383,(R u71 Z1988 71),Z2786⟩,⟨(R u1 Z808 1),(R u90 Z1525 90),(R u42 Z2340 42),Z3243⟩,⟨Z991,Z1633,Z2483,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3696,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1041,(R u65 Z1682 65),(R u121 Z2528 121)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4101,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 Z1232 57),(R Z1875 u5 5),(R u60 Z2667 60)⟩,⟨(R u7 Z695 7),Z1429,(R (R Z2062 u72 72) u120 120),Z2843⟩,⟨(R u90 Z882 90),Z1555,Z2382,(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4019,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1074 6),(R Z1742 u66 66),Z2571⟩,⟨⟨Z575,(R (R Z4143 u56 56) u120 120),Z575,Z575⟩,(R u90 Z1309 90),(R u6 Z1915 6),(R (R Z2721 u61 61) u181 181)⟩,⟨(R u71 Z732 71),(R Z1477 u125 125),Z2276,(R u121 Z2938 121)⟩,⟨Z925,Z1579,(R u43 Z2401 43),Z3375⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4044 u56 56) u120 120),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1118 7),(R (R Z1794 u67 67) u107 107),Z2613⟩,⟨⟨Z618,(R (R Z4164 u56 56) u120 120),Z618,Z618⟩,Z1365,(R u70 Z1951 70),Z2753⟩,⟨Z778,Z1510,(R Z2327 u125 125),Z3199⟩,⟨Z961,Z1616,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3427⟩⟩,⟨⟨⟨(R u43 Z481 43),Z4081,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u71 Z1156 71),Z1836,Z2638⟩,⟨(R u6 Z651 6),(R u60 Z1393 60),(R u71 Z1997 71),Z2797⟩,⟨(R u65 Z830 65),Z1535,Z2345,Z3247⟩,⟨Z997,Z1637,Z2487,Z3610⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3756,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R Z1051 u69 69),(R u42 Z1695 42),Z2537⟩,⟨⟨Z555,Z4108,Z555,Z555⟩,(R u121 (R u90 Z1249 90) 121),Z1881,Z2689⟩,⟨(R u7 Z703 7),(R Z1449 u157 157),(R u42 Z2135 42),Z2847⟩,⟨(R Z894 u66 66),Z1564,Z2386,Z3320⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4026,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1089 70),Z1746,Z2583⟩,⟨⟨Z579,Z4148,Z579,Z579⟩,(R (R u90 Z1319 90) u122 122),(R u6 Z1923 6),(R (R Z2726 u61 61) u181 181)⟩,⟨Z746,Z1481,(R (R (R Z2302 u41 41) u61 61) u173 173),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨Z931,Z1584,Z2412,Z3382⟩⟩,⟨⟨⟨Z417,Z4064,Z417,Z417⟩,(R u7 Z1127 7),Z1799,(R (R Z2619 u59 59) u179 179)⟩,⟨(R Z627 u69 69),Z1371,(R u7 Z1967 7),Z2761⟩,⟨(R Z789 u72 72),(R u90 Z1514 90),Z2331,(R (R Z3207 u122 122) u125 125)⟩,⟨Z978,Z1621,Z2468,Z3446⟩⟩,⟨⟨⟨(R Z495 u3 3),Z4085,(R Z495 u3 3),(R Z495 u3 3)⟩,(R (R Z1186 u8 8) u56 56),Z1842,Z2642⟩,⟨(R u70 Z667 70),(R u90 Z1402 90),(R u71 Z2003 71),(R Z2803 u120 120)⟩,⟨(R u65 Z837 65),Z1539,Z2357,(R Z3258 u125 125)⟩,⟨Z1002,(R u1 Z1644 1),(R u57 Z2496 57),Z3633⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3823,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1056 u69 69),(R u42 Z1707 42),Z2553⟩,⟨⟨Z564,Z4132,Z564,Z564⟩,(R u121 Z1257 121),Z1889,(R (R Z2699 u120 120) u124 124)⟩,⟨(R u71 Z717 71),(R (R Z1453 u61 61) u157 157),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R Z2854 u120 120)⟩,⟨Z903,Z1569,Z2390,Z3328⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4031,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1097 70),(R u43 Z1754 43),(R Z2591 u122 122)⟩,⟨⟨(R Z601 u5 5),Z4153,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1334,(R u70 Z1938 70),Z2736⟩,⟨(R Z760 u8 8),Z1490,Z2309,(R (R Z3050 u107 107) u124 124)⟩,⟨Z939,Z1590,Z2424,Z3388⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),Z4070,(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,(R u71 Z1142 71),(R (R Z1824 u44 44) u164 164),Z2626⟩,⟨Z633,Z1375,(R u7 Z1974 7),(R Z2776 u56 56)⟩,⟨(R u1 Z798 1),(R u90 Z1519 90),(R u42 Z2335 42),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z986,Z1627,Z2475,Z3488⟩⟩,⟨⟨⟨Z512,Z4090,Z512,Z512⟩,Z1200,Z1849,Z2646⟩,⟨(R u70 Z674 70),Z1407,Z2013,Z2817⟩,⟨Z858,Z1544,Z2365,(R Z3263 u125 125)⟩,⟨Z1019,(R u1 Z1659 1),(R u57 Z2503 57),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3690,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1035,(R u65 Z1676 65),(R u121 Z2522 121)⟩,⟨⟨Z527,Z4097,Z527,Z527⟩,Z1216,Z1866,(R u60 Z2656 60)⟩,⟨Z686,Z1418,Z2048,Z2824⟩,⟨(R u90 Z876 90),Z1550,(R Z2378 u106 106),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4015,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1069 6),Z1725,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z569,Z4140,Z569,Z569⟩,(R u90 Z1303 90),(R Z1901 u69 69),Z2706⟩,⟨(R u71 Z727 71),Z1462,(R (R (R Z2270 u106 106) u107 107) u124 124),(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z916,Z1575,Z2396,Z3359⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4039,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1105,Z1775,Z2604⟩,⟨⟨Z612,Z4160,Z612,Z612⟩,(R (R Z1347 u59 59) u155 155),(R u70 Z1947 70),(R Z2750 u125 125)⟩,⟨Z771,(R Z1506 u26 26),(R Z2323 u125 125),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z949 u67 67),(R (R Z1613 u64 64) u160 160),(R Z2434 u107 107),Z3417⟩⟩,⟨⟨⟨Z474,Z4076,Z474,Z474⟩,(R u71 Z1152 71),Z1831,Z2632⟩,⟨(R u6 Z647 6),(R u60 Z1384 60),(R u71 Z1991 71),Z2787⟩,⟨(R u65 Z821 65),(R u90 Z1526 90),(R u42 Z2341 42),Z3244⟩,⟨Z992,Z1634,Z2484,Z3550⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3746,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1043,(R u65 Z1684 65),(R u121 Z2529 121)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4104,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 Z1234 57),(R Z1876 u5 5),Z2676⟩,⟨(R u7 Z697 7),Z1434,(R u121 Z2107 121),Z2844⟩,⟨Z884,Z1561,(R u43 Z2383 43),Z3317⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4020,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1077 6),(R (R Z1743 u66 66) u106 106),Z2574⟩,⟨⟨Z576,Z4145,Z576,Z576⟩,(R u90 Z1312 90),(R u6 Z1918 6),(R (R Z2722 u61 61) u181 181)⟩,⟨Z735,(R Z1478 u125 125),(R (R (R Z2297 u41 41) u61 61) u173 173),(R u121 Z2942 121)⟩,⟨Z926,Z1581,Z2406,Z3376⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4046,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u7 Z1120 7),(R (R Z1796 u67 67) u107 107),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z619,Z4167,Z619,Z619⟩,Z1368,Z1952,Z2758⟩,⟨Z784,Z1511,(R Z2328 u125 125),Z3200⟩,⟨(R Z973 u148 148),Z1617,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3441⟩⟩,⟨⟨⟨(R u43 Z484 43),Z4082,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1158,Z1837,Z2639⟩,⟨(R u6 Z653 6),(R u60 Z1394 60),(R u71 Z1999 71),(R Z2800 u120 120)⟩,⟨(R u65 Z832 65),Z1536,(R u42 Z2346 42),Z3255⟩,⟨Z998,Z1638,Z2488,Z3611⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3757,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R Z1053 u69 69),(R u42 Z1698 42),Z2541⟩,⟨⟨Z556,(R (R Z4109 u56 56) u120 120),Z556,Z556⟩,(R u121 (R u90 Z1251 90) 121),Z1883,(R (R Z2694 u120 120) u124 124)⟩,⟨(R u7 Z704 7),(R (R Z1450 u61 61) u157 157),(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58) u170 170),Z2849⟩,⟨Z898,Z1565,(R u43 Z2387 43),Z3321⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4027,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1091 70),(R u43 Z1748 43),Z2586⟩,⟨⟨Z580,(R (R Z4149 u56 56) u120 120),Z580,Z580⟩,(R (R u90 Z1320 90) u122 122),(R u6 Z1924 6),Z2729⟩,⟨Z749,Z1483,Z2304,(R u121 Z3036 121)⟩,⟨Z933,Z1585,Z2416,Z3384⟩⟩,⟨⟨⟨Z421,Z4065,Z421,Z421⟩,(R u7 Z1129 7),Z1800,(R (R Z2620 u59 59) u179 179)⟩,⟨(R Z628 u69 69),Z1372,(R u7 Z1968 7),Z2762⟩,⟨(R Z790 u72 72),Z1516,Z2332,(R (R Z3209 u122 122) u125 125)⟩,⟨Z980,Z1622,Z2470,Z3469⟩⟩,⟨⟨⟨Z501,(R (R Z4086 u56 56) u120 120),Z501,Z501⟩,Z1190,Z1846,Z2643⟩,⟨(R u70 Z668 70),(R u90 Z1403 90),(R u71 Z2004 71),Z2804⟩,⟨Z840,Z1540,Z2358,(R Z3259 u125 125)⟩,⟨Z1003,(R u1 Z1647 1),(R u57 Z2497 57),Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3824,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1057,(R u42 Z1710 42),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z565,Z4133,Z565,Z565⟩,(R u121 Z1258 121),Z1890,Z2700⟩,⟨(R u71 Z720 71),(R (R Z1454 u61 61) u157 157),(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59) u171 171),(R Z2855 u120 120)⟩,⟨Z905,Z1570,Z2392,Z3351⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4033,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1099 70),(R u43 Z1760 43),(R Z2592 u122 122)⟩,⟨⟨(R Z602 u5 5),(R (R Z4154 u56 56) u120 120),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1336,(R u70 Z1940 70),Z2738⟩,⟨(R Z761 u8 8),Z1491,Z2313,Z3158⟩,⟨Z942,Z1601,(R Z2429 u107 107),Z3390⟩⟩,⟨⟨⟨(R u90 Z450 90),Z4071,(R u90 Z450 90),(R u90 Z450 90)⟩,(R u71 Z1144 71),(R (R Z1825 u44 44) u164 164),Z2627⟩,⟨(R u6 Z638 6),Z1380,(R u7 Z1976 7),(R Z2777 u56 56)⟩,⟨(R u1 Z800 1),(R u90 Z1520 90),(R u42 Z2336 42),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z987,Z1628,Z2480,Z3491⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u107 107),Z4093,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R (R Z1212 u72 72) u120 120),Z1850,Z2647⟩,⟨(R u70 Z676 70),Z1409,(R (R Z2034 u8 8) u56 56),Z2819⟩,⟨(R (R Z866 u2 2) u26 26),Z1545,Z2369,Z3293⟩,⟨(R Z1025 u5 5),(R (R Z1661 u41 41) u161 161),(R u57 Z2505 57),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3691,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1037,(R u65 Z1679 65),(R u121 Z2523 121)⟩,⟨⟨Z528,(R (R Z4098 u56 56) u120 120),Z528,Z528⟩,(R u57 Z1229 57),Z1869,(R u60 Z2661 60)⟩,⟨(R u7 Z691 7),(R Z1426 u124 124),(R (R Z2060 u72 72) u120 120),(R Z2829 u56 56)⟩,⟨Z878,Z1552,(R Z2380 u106 106),(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4017,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1071 6),Z1731,Z2568⟩,⟨⟨Z572,Z4141,Z572,Z572⟩,(R u90 Z1306 90),Z1905,Z2707⟩,⟨(R u71 Z729 71),Z1468,(R (R (R Z2272 u106 106) u107 107) u124 124),(R u121 Z2936 121)⟩,⟨(R Z919 u3 3),Z1576,Z2398,Z3372⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4042,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1110,Z1778,Z2606⟩,⟨⟨Z613,Z4161,Z613,Z613⟩,Z1353,(R u70 Z1949 70),(R Z2751 u125 125)⟩,⟨Z775,(R u90 Z1508 90),(R Z2325 u125 125),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨(R Z950 u67 67),Z1614,Z2435,Z3422⟩⟩,⟨⟨⟨(R u43 Z478 43),Z4077,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u71 Z1153 71),Z1833,Z2633⟩,⟨(R u6 Z648 6),(R u60 Z1385 60),(R u71 Z1993 71),Z2788⟩,⟨(R u65 Z824 65),Z1531,(R u42 Z2342 42),Z3245⟩,⟨Z993,Z1635,Z2485,Z3586⟩⟩⟩,⟨⟨⟨⟨Z161,Z3749,Z161,Z161⟩,Z1045,Z1687,(R u121 Z2531 121)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4105,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u57 Z1235 57),Z1879,Z2677⟩,⟨(R u7 Z700 7),Z1439,(R u121 Z2109 121),Z2845⟩,⟨(R u90 Z886 90),Z1562,Z2384,Z3318⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4024,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1079 u150 150),(R (R Z1744 u66 66) u106 106),Z2579⟩,⟨⟨Z577,Z4146,Z577,Z577⟩,(R (R u90 Z1317 90) u122 122),(R u6 Z1920 6),(R (R Z2724 u61 61) u181 181)⟩,⟨Z739,(R Z1479 u125 125),(R (R (R Z2299 u41 41) u61 61) u173 173),(R u121 Z2943 121)⟩,⟨Z928,Z1582,Z2410,Z3378⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4047,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1124 7),(R (R Z1797 u67 67) u107 107),(R (R Z2616 u59 59) u179 179)⟩,⟨Z622,Z1369,Z1958,Z2759⟩,⟨(R Z786 u72 72),(R u90 Z1512 90),Z2329,(R (R Z3205 u122 122) u125 125)⟩,⟨(R Z975 u148 148),Z1619,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3443⟩⟩,⟨⟨⟨(R u43 Z490 43),Z4083,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1168,Z1839,Z2640⟩,⟨(R u70 Z661 70),(R u60 Z1395 60),(R u71 Z2000 71),(R Z2801 u120 120)⟩,⟨(R u65 Z834 65),Z1537,(R u42 Z2348 42),Z3256⟩,⟨Z999,Z1639,(R u57 Z2490 57),Z3613⟩⟩⟩,⟨⟨⟨⟨Z187,Z3817,Z187,Z187⟩,(R Z1054 u69 69),(R u42 Z1701 42),Z2547⟩,⟨⟨Z557,Z4111,Z557,Z557⟩,(R u121 (R u90 Z1252 90) 121),Z1884,(R (R Z2695 u120 120) u124 124)⟩,⟨(R u7 Z706 7),(R (R Z1451 u61 61) u157 157),(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58) u170 170),Z2850⟩,⟨Z900,Z1566,(R u43 Z2388 43),Z3323⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4028 u56 56) u120 120),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1093 70),Z1749,(R Z2588 u122 122)⟩,⟨⟨Z590,Z4151,Z590,Z590⟩,(R (R u90 Z1321 90) u122 122),(R u6 Z1925 6),Z2730⟩,⟨Z755,Z1484,Z2306,(R u121 Z3038 121)⟩,⟨Z935,Z1586,Z2418,Z3385⟩⟩,⟨⟨⟨(R u42 Z425 42),Z4068,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u7 Z1130 7),(R (R Z1820 u44 44) u164 164),Z2624⟩,⟨(R Z631 u69 69),Z1373,(R u7 Z1971 7),Z2770⟩,⟨Z792,Z1517,Z2333,Z3211⟩,⟨Z981,Z1623,Z2471,Z3470⟩⟩,⟨⟨⟨Z503,Z4088,Z503,Z503⟩,Z1191,Z1847,Z2644⟩,⟨(R u70 Z670 70),(R u90 Z1404 90),Z2005,(R Z2805 u120 120)⟩,⟨Z845,Z1541,Z2359,(R Z3260 u125 125)⟩,⟨Z1004,(R u1 Z1650 1),(R u57 Z2499 57),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3854,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1060 6),(R Z1716 u2 2),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z566,(R (R Z4136 u56 56) u120 120),Z566,Z566⟩,(R u121 Z1260 121),Z1892,Z2701⟩,⟨(R u71 Z721 71),Z1456,(R (R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59) u171 171),(R Z2856 u120 120)⟩,⟨Z907,Z1571,(R u43 Z2393 43),Z3352⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4034,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1100 70),(R u43 Z1763 43),(R Z2593 u122 122)⟩,⟨⟨Z607,Z4156,Z607,Z607⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1941 70),Z2742⟩,⟨(R Z763 u8 8),Z1496,Z2315,Z3178⟩,⟨(R Z945 u67 67),(R (R Z1609 u64 64) u160 160),(R Z2430 u107 107),Z3412⟩⟩,⟨⟨⟨(R u90 Z453 90),Z4072,(R u90 Z453 90),(R u90 Z453 90)⟩,(R u71 Z1146 71),Z1826,Z2628⟩,⟨(R u6 Z641 6),Z1381,(R u7 Z1977 7),Z2784⟩,⟨(R u1 Z804 1),Z1522,Z2337,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z989,Z1629,Z2481,Z3505⟩⟩,⟨⟨⟨(R (R Z524 u67 67) u107 107),Z4094,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R (R Z1213 u72 72) u120 120),Z1851,(R u60 Z2649 60)⟩,⟨(R u70 Z677 70),(R u90 Z1412 90),(R (R Z2035 u8 8) u56 56),Z2820⟩,⟨Z872,Z1546,Z2371,Z3294⟩,⟨(R Z1027 u5 5),(R u65 Z1670 65),(R u57 Z2506 57),Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3692,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1039,(R u65 Z1681 65),(R u121 Z2525 121)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4100,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u57 Z1231 57),(R Z1874 u5 5),(R u60 Z2662 60)⟩,⟨(R u7 Z694 7),Z1428,(R (R Z2061 u72 72) u120 120),(R Z2831 u56 56)⟩,⟨(R u90 Z880 90),Z1553,(R Z2381 u106 106),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4018,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1073 6),(R (R Z1741 u66 66) u106 106),Z2570⟩,⟨⟨Z574,Z4142,Z574,Z574⟩,(R u90 Z1307 90),(R u6 Z1912 6),Z2713⟩,⟨(R u71 Z730 71),(R Z1476 u125 125),(R (R (R Z2273 u106 106) u107 107) u124 124),(R u121 Z2937 121)⟩,⟨(R Z921 u3 3),Z1578,(R u43 Z2399 43),Z3373⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4043,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1116 7),Z1784,Z2610⟩,⟨⟨Z616,(R (R Z4163 u56 56) u120 120),Z616,Z616⟩,Z1355,(R u70 Z1950 70),(R Z2752 u125 125)⟩,⟨Z777,Z1509,(R Z2326 u125 125),Z3198⟩,⟨Z951,Z1615,Z2439,Z3424⟩⟩,⟨⟨⟨Z480,Z4078,Z480,Z480⟩,(R u71 Z1155 71),Z1835,Z2637⟩,⟨(R u6 Z650 6),Z1392,(R u71 Z1994 71),Z2796⟩,⟨(R u65 Z828 65),Z1534,Z2343,Z3246⟩,⟨Z995,Z1636,Z2486,Z3602⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3750,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1048,Z1693,(R u121 Z2532 121)⟩,⟨⟨Z554,Z4106,Z554,Z554⟩,(R u121 (R u90 Z1246 90) 121),Z1880,Z2683⟩,⟨(R u7 Z701 7),Z1445,(R (R Z2112 u106 106) u107 107),Z2846⟩,⟨(R u90 Z889 90),Z1563,Z2385,Z3319⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4025,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1086 70),(R (R Z1745 u66 66) u106 106),Z2580⟩,⟨⟨Z578,Z4147,Z578,Z578⟩,(R (R u90 Z1318 90) u122 122),(R u6 Z1921 6),(R (R Z2725 u61 61) u181 181)⟩,⟨Z745,(R Z1480 u125 125),(R (R (R Z2301 u41 41) u61 61) u173 173),(R u121 Z2944 121)⟩,⟨Z929,Z1583,Z2411,Z3380⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4063,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1126 7),(R (R Z1798 u67 67) u107 107),(R (R Z2618 u59 59) u179 179)⟩,⟨Z625,Z1370,(R u7 Z1965 7),Z2760⟩,⟨(R Z787 u72 72),(R u90 Z1513 90),(R u42 Z2330 42),(R (R Z3206 u122 122) u125 125)⟩,⟨(R Z977 u148 148),Z1620,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3445⟩⟩,⟨⟨⟨(R u43 Z493 43),Z4084,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1174,Z1841,Z2641⟩,⟨(R u70 Z664 70),(R Z1396 u26 26),(R u71 Z2002 71),(R Z2802 u120 120)⟩,⟨(R u65 Z835 65),Z1538,Z2353,Z3257⟩,⟨Z1001,Z1640,(R u57 Z2493 57),Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3821,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1055 u69 69),(R u42 Z1704 42),Z2551⟩,⟨⟨Z560,Z4112,Z560,Z560⟩,(R u121 Z1255 121),Z1886,(R (R Z2698 u120 120) u124 124)⟩,⟨(R u71 Z714 71),(R (R Z1452 u61 61) u157 157),(R (R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58) u170 170),(R Z2853 u120 120)⟩,⟨Z902,Z1567,(R u43 Z2389 43),Z3327⟩⟩,⟨⟨⟨Z368,Z4030,Z368,Z368⟩,(R u70 Z1095 70),(R u43 Z1751 43),(R Z2589 u122 122)⟩,⟨⟨Z599,Z4152,Z599,Z599⟩,Z1322,(R u70 Z1935 70),Z2732⟩,⟨Z758,Z1485,Z2307,(R u121 Z3040 121)⟩,⟨Z937,Z1587,Z2422,Z3386⟩⟩,⟨⟨⟨(R u42 Z434 42),Z4069,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u71 Z1139 71),(R (R Z1823 u44 44) u164 164),Z2625⟩,⟨(R Z632 u69 69),Z1374,(R u7 Z1973 7),Z2771⟩,⟨(R u1 Z795 1),(R u90 Z1518 90),(R u42 Z2334 42),Z3231⟩,⟨Z984,Z1626,Z2473,Z3472⟩⟩,⟨⟨⟨Z506,Z4089,Z506,Z506⟩,Z1194,Z1848,Z2645⟩,⟨(R u70 Z673 70),Z1406,Z2011,Z2806⟩,⟨Z849,Z1543,Z2363,(R Z3261 u125 125)⟩,⟨Z1013,(R u1 Z1653 1),(R u57 Z2502 57),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3866,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1065 6),Z1720,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z567,Z4138,Z567,Z567⟩,(R u121 Z1261 121),Z1895,Z2703⟩,⟨(R u71 Z723 71),Z1457,(R (R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59) u171 171),(R Z2857 u120 120)⟩,⟨Z911,Z1572,(R u43 Z2394 43),Z3353⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4035,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1102 70),(R Z1769 u3 3),Z2594⟩,⟨⟨Z609,Z4157,Z609,Z609⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1944 70),(R Z2747 u125 125)⟩,⟨Z768,Z1497,Z2317,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z947 u67 67),(R (R Z1610 u64 64) u160 160),(R Z2431 u107 107),Z3413⟩⟩,⟨⟨⟨(R u90 Z459 90),(R (R Z4073 u56 56) u120 120),(R u90 Z459 90),(R u90 Z459 90)⟩,(R u71 Z1148 71),Z1827,Z2629⟩,⟨(R u6 Z642 6),(R u60 Z1382 60),(R u7 Z1978 7),Z2785⟩,⟨(R u1 Z806 1),Z1523,Z2339,Z3242⟩,⟨Z990,Z1632,Z2482,Z3519⟩⟩,⟨⟨⟨(R (R Z525 u67 67) u107 107),Z4095,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R (R Z1214 u72 72) u120 120),Z1852,Z2651⟩,⟨(R u70 Z679 70),(R u90 Z1413 90),Z2038,Z2821⟩,⟨(R u90 Z873 90),Z1547,(R Z2376 u106 106),Z3300⟩,⟨Z1032,(R u65 Z1673 65),(R u121 Z2516 121),Z3670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438090 ok2438090)
