import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2448014 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 13355938164705535475754) (lf 155655) (lf 155655)) (node (lf 55528894341157) (lf 3342661) (lf 55528894341157) (lf 55528894341157)) (node (lf 139101174472891) (lf 117661166649416) (lf 139101174472891) (lf 139101174472891)) (lf 12544200349672429731908)) (node (node (lf 1433745) (lf 140753462198448) (lf 1433745) (lf 1433745)) (node (lf 129204227498147) (lf 3391859) (lf 129204227498147) (lf 129204227498147)) (lf 141300197728433) (lf 14564368585)) (node (node (lf 14429708439) (lf 140203773386943) (lf 14429708439) (lf 14429708439)) (node (lf 3691421747) (lf 16912523388) (lf 3691421747) (lf 3691421747)) (lf 118211393167559) (lf 8265136760400524181660)) (node (node (lf 14832378013) (lf 3211543) (lf 14832378013) (lf 14832378013)) (node (lf 1515577) (lf 16912621692) (lf 1515577) (lf 1515577)) (lf 15906611405) (lf 9445746397715736690848))) (node (node (node (lf 873787397950718084) (lf 59930565189709) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113556504708) (lf 3342675) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9298023808194401632412) (lf 119861129461846) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 52232775720983)) (node (node (lf 1450129) (lf 17114800375) (lf 1450129) (lf 1450129)) (node (lf 7315234853) (lf 3391869) (lf 7315234853) (lf 7315234853)) (lf 5570617411) (lf 12765561280206010400794)) (node (node (lf 10805747849) (lf 17249050873) (lf 10805747849) (lf 10805747849)) (node (lf 12550824099) (lf 1572999) (lf 12550824099) (lf 12550824099)) (lf 110514274869385) (lf 69825364451407)) (node (node (lf 10805829787) (lf 3178789) (lf 10805829787) (lf 10805829787)) (node (lf 106115288703145) (lf 139649252048936) (lf 106115288703145) (lf 106115288703145)) (lf 13893198023) (lf 15772442787))) (node (node (node (lf 1237127) (lf 16980484325) (lf 1237127) (lf 1237127)) (node (lf 783718705347707014) (lf 3440987) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 106115691405471) (lf 138553498501216) (lf 106115691405471) (lf 106115691405471)) (lf 9076798002144061571270)) (node (node (lf 14161191059) (lf 136905708208312) (lf 14161191059) (lf 14161191059)) (node (lf 3154468903) (lf 1106053) (lf 3154468903) (lf 3154468903)) (lf 46734143692867) (lf 68725987057755)) (node (node (lf 50031738740763) (lf 3260675) (lf 50031738740763) (lf 50031738740763)) (node (lf 103915996995733) (lf 16644104312) (lf 103915996995733) (lf 103915996995733)) (lf 12175328513094859710530) (lf 122610245099679)) (node (node (lf 15100813471) (lf 3309873) (lf 15100813471) (lf 15100813471)) (node (lf 34638576115739) (lf 109963377180726) (lf 34638576115739) (lf 34638576115739)) (lf 123709085556937) (lf 129757741858980))) (node (node (node (lf 1286277) (lf 16040943823) (lf 1286277) (lf 1286277)) (node (lf 828755251310133384) (lf 3457383) (lf 828755251310133384) (lf 828755251310133384)) (lf 9371810785588751548574) (lf 66526963769417)) (node (node (lf 117108525670547) (lf 139104060407996) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040583343) (lf 13422862408) (lf 16040583343) (lf 16040583343)) (lf 125908377215173) (lf 123709890977997)) (node (node (lf 1286173) (lf 3260685) (lf 1286173) (lf 1286173)) (node (lf 11437260579666835947542) (lf 13422960712) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5436448837) (lf 12986944728738600452128)) (node (node (lf 11476967587) (lf 3277113) (lf 11476967587) (lf 11476967587)) (node (lf 855787295844221082) (lf 125356808634426) (lf 855787295844221082) (lf 855787295844221082)) (lf 14430150867) (lf 991305)))) (node (node (node (node (lf 548883) (lf 130307900334251) (lf 548883) (lf 548883)) (node (lf 99517145063587) (lf 3162443) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100906021037) (lf 128656283091016) (lf 139100906021037) (lf 139100906021037)) (lf 12544200349672429617172)) (node (node (lf 1695879) (lf 140753327751344) (lf 1695879) (lf 1695879)) (node (lf 129205167055019) (lf 3539315) (lf 129205167055019) (lf 129205167055019)) (lf 7121298999747529801888) (lf 16711950553)) (node (node (lf 118209782145171) (lf 1153061708313116862) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959873587) (lf 1187847) (lf 3959873587) (lf 3959873587)) (lf 963883583378350214) (lf 9298167940976408625308)) (node (node (lf 8117414157133615939732) (lf 3162395) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279119913) (lf 100066832859176) (lf 66524279119913) (lf 66524279119913)) (lf 5436465223) (lf 7181475939))) (node (node (node (lf 303109) (lf 68726792429645) (lf 303109) (lf 303109)) (node (lf 30239321546787) (lf 3473749) (lf 30239321546787) (lf 30239321546787)) (node (lf 34638576148527) (lf 136353804124246) (lf 34638576148527) (lf 34638576148527)) (lf 12617996333166656897094)) (node (node (lf 1812111379) (lf 17114783927) (lf 1812111379) (lf 1812111379)) (node (lf 11611234469) (lf 3506557) (lf 11611234469) (lf 11611234469)) (lf 13356277955) (lf 122610379350171)) (node (node (lf 14563844233) (lf 17249050817) (lf 14563844233) (lf 14563844233)) (node (lf 33538930286643) (lf 14228185172) (lf 33538930286643) (lf 33538930286643)) (lf 972891882211819716) (lf 105784551419033653416149022)) (node (node (lf 10671579287) (lf 3309863) (lf 10671579287) (lf 10671579287)) (node (lf 136901614280873) (lf 109963242962996) (lf 136901614280873) (lf 136901614280873)) (lf 16040714439) (lf 6778806341))) (node (node (node (lf 13490266249) (lf 16980484269) (lf 13490266249) (lf 13490266249)) (node (lf 1384489) (lf 3342687) (lf 1384489) (lf 1384489)) (node (lf 140200686117047) (lf 138553766936676) (lf 140200686117047) (lf 140200686117047)) (lf 9076798002144061472918)) (node (node (lf 12013756563) (lf 68726792364093) (lf 12013756563) (lf 12013756563)) (node (lf 7449468967) (lf 1187973) (lf 7449468967) (lf 7449468967)) (lf 55531042054213) (lf 51133398294557)) (node (node (lf 87421711769747) (lf 3350935) (lf 87421711769747) (lf 87421711769747)) (node (lf 846777897163571348) (lf 17046757502) (lf 846777897163571348) (lf 846777897163571348)) (lf 129206375243971) (lf 140202699579551)) (node (node (lf 123708011454621) (lf 3473717) (lf 123708011454621) (lf 123708011454621)) (node (lf 11584834534455804051482) (lf 123157516910646) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 8265082710607389065360) (lf 909411))) (node (node (node (lf 1679517) (lf 140203773485263) (lf 1679517) (lf 1679517)) (node (lf 32438747504683) (lf 3359083) (lf 32438747504683) (lf 32438747504683)) (lf 106115691421881) (lf 136903762043093)) (node (node (lf 14295670933) (lf 210015244632158) (lf 14295670933) (lf 14295670933)) (node (lf 1369121227842879504) (lf 14362386518) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 8412670172895966150788) (lf 139103053766869)) (node (node (lf 6241361947) (lf 3211535) (lf 6241361947) (lf 6241361947)) (node (lf 105015777091735) (lf 14362484822) (lf 105015777091735) (lf 105015777091735)) (lf 7315497029) (lf 123710025212113)) (node (node (lf 12013854883) (lf 3506491) (lf 12013854883) (lf 12013854883)) (node (lf 1548349) (lf 139650460008506) (lf 1548349) (lf 1548349)) (lf 14698602707) (lf 8120999977)))) (node (node (node (node (lf 1335429) (lf 129207851638955) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 3342667) (lf 125906229436579) (lf 125906229436579)) (node (lf 139101174472885) (lf 117661971955796) (lf 139101174472885) (lf 139101174472885)) (lf 119311307415701)) (node (node (lf 927837191354318982) (lf 203416228479026) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064430763) (lf 3424633) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602264933327044768) (lf 52233044189259)) (node (node (lf 10134659209) (lf 141304359002337) (lf 10134659209) (lf 10134659209)) (node (lf 3959840787) (lf 11275395112) (lf 3959840787) (lf 3959840787)) (lf 48933166964805) (lf 53332690034719)) (node (node (lf 4228128799) (lf 3178785) (lf 4228128799) (lf 4228128799)) (node (lf 12416639157) (lf 116559507521576) (lf 12416639157) (lf 12416639157)) (lf 7449731147) (lf 811075))) (node (node (node (lf 1351813) (lf 16980484331) (lf 1351813) (lf 1351813)) (node (lf 3691323431) (lf 3424599) (lf 3691323431) (lf 3691323431)) (node (lf 69823216705567) (lf 125358956118106) (lf 69823216705567) (lf 69823216705567)) (lf 12617996333166656798742)) (node (node (lf 3422740499) (lf 206716306915384) (lf 3422740499) (lf 3422740499)) (node (lf 12685025453) (lf 3408255) (lf 12685025453) (lf 12685025453)) (lf 13624729795) (lf 999920078253867210)) (node (node (lf 828750302433935496) (lf 141303956119745) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 33538930286629) (lf 14630838362) (lf 33538930286629) (lf 33538930286629)) (lf 972891882211819656) (lf 123710025195679)) (node (node (lf 14966579351) (lf 3195179) (lf 14966579351) (lf 14966579351)) (node (lf 16711688377) (lf 123157382692916) (lf 16711688377) (lf 16711688377)) (lf 53331750412361) (lf 7315693637))) (node (node (node (lf 630801) (lf 1957999) (lf 630801) (lf 630801)) (node (lf 97318121824421) (lf 3490145) (lf 97318121824421) (lf 97318121824421)) (node (lf 105015911309471) (lf 139653681234026) (lf 105015911309471) (lf 105015911309471)) (lf 48934106603593)) (node (node (lf 46732801122323) (lf 1711436585126035516) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702695) (lf 12080685108) (lf 11879702695) (lf 11879702695)) (lf 112713432342723) (lf 68725987057749)) (node (node (lf 120407060603027) (lf 3514795) (lf 120407060603027) (lf 120407060603027)) (node (lf 1499191) (lf 12080783412) (lf 1499191) (lf 1499191)) (lf 129207314800843) (lf 9371954918371161129118)) (node (node (lf 2885984291) (lf 3408183) (lf 2885984291) (lf 2885984291)) (node (lf 105016045559979) (lf 138550679928886) (lf 105016045559979) (lf 105016045559979)) (lf 5704933443) (lf 909351))) (node (node (node (lf 385041) (lf 16040960209) (lf 385041) (lf 385041)) (node (lf 58827831861283) (lf 3539307) (lf 58827831861283) (lf 58827831861283)) (lf 106115691389105) (lf 15101272279)) (node (node (lf 47832446984211) (lf 1720444884026638398) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879702697) (lf 15033475168) (lf 11879702697) (lf 11879702697)) (lf 4899528771) (lf 123709890928845)) (node (node (lf 6241361941) (lf 3326223) (lf 6241361941) (lf 6241361941)) (node (lf 105015642742935) (lf 15033573472) (lf 105015642742935) (lf 105015642742935)) (lf 13758980293) (lf 123709890961617)) (node (node (lf 8338730055520019054755) (lf 3309885) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723570860077) (lf 14631305306) (lf 68723570860077) (lf 68723570860077)) (lf 14698569875) (lf 1925227)))) (node (node (node (node (lf 1597575) (lf 1062978719843958954) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 3260753) (lf 125906229502117) (lf 125906229502117)) (node (lf 139100905971869) (lf 128657088397396) (lf 139100905971869) (lf 139100905971869)) (lf 972894631594852500)) (node (node (lf 401425) (lf 1859795) (lf 401425) (lf 401425)) (node (lf 4094009387) (lf 3539321) (lf 4094009387) (lf 4094009387)) (lf 5033730115) (lf 52232909905995)) (node (node (lf 14563942551) (lf 141304358969537) (lf 14563942551) (lf 14563942551)) (node (lf 12148170899) (lf 12214919222) (lf 12148170899) (lf 12148170899)) (lf 5436416069) (lf 69825498701903)) (node (node (lf 6375596059) (lf 3359011) (lf 6375596059) (lf 6375596059)) (node (lf 136902151184567) (lf 125355600674856) (lf 136902151184567) (lf 136902151184567)) (lf 14027448523) (lf 15772459235))) (node (node (node (lf 188423) (lf 130307900350669) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 3227993) (lf 96218610196643) (lf 96218610196643)) (node (lf 11732696719070832476190) (lf 139652607492186) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 122609976631447)) (node (node (lf 82814444134824463330082835) (lf 141303956054201) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906349229) (lf 3539327) (lf 15906349229) (lf 15906349229)) (lf 15235375299) (lf 999919527894007962)) (node (node (lf 972878685320429704) (lf 3187075) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 11363464596172608782356) (lf 15301927012) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 58829979623499) (lf 140202833862863)) (node (node (lf 1297054836638056464) (lf 3457325) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 34638710399019) (lf 138550545711156) (lf 34638710399019) (lf 34638710399019)) (lf 14027448525) (lf 130307497681061))) (node (node (node (lf 9887797121271134814212) (lf 69826438324271) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121808009) (lf 3424613) (lf 97318121808009) (lf 97318121808009)) (lf 140200551833775) (lf 66526426882121)) (node (node (lf 10537312403) (lf 141304224522429) (lf 10537312403) (lf 10537312403)) (node (lf 12819226795) (lf 12483338298) (lf 12819226795) (lf 12819226795)) (lf 125907840311491) (lf 68725718556749)) (node (node (lf 120409073901723) (lf 3227913) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772698647) (lf 12483436602) (lf 31339772698647) (lf 31339772698647)) (lf 1679437) (lf 53332690051161)) (node (node (lf 6644097059) (lf 3522871) (lf 6644097059) (lf 6644097059)) (node (lf 105015911276699) (lf 116560715481146) (lf 105015911276699) (lf 105015911276699)) (lf 5839151123) (lf 1612349146315407398))) (node (node (node (lf 385055) (lf 17248919761) (lf 385055) (lf 385055)) (node (lf 96218878664867) (lf 3342701) (lf 96218878664867) (lf 96218878664867)) (lf 141300197744801) (lf 123709622493385)) (node (node (lf 10671546515) (lf 141304358756543) (lf 10671546515) (lf 10671546515)) (node (lf 12953460909) (lf 15704563818) (lf 12953460909) (lf 12953460909)) (lf 5839118407) (lf 139103322218653)) (node (node (lf 12684861595) (lf 3227925) (lf 12684861595) (lf 12684861595)) (node (lf 9076653869361651925142) (lf 15704662122) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14832771277) (lf 9445746397716005191888)) (node (node (lf 55528894275619) (lf 3350935) (lf 55528894275619) (lf 55528894275619)) (node (lf 11658617006051033448476) (lf 16644571256) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 51132995624981) (lf 59930565173291))))) (node (node (node (node (node (lf 286727) (lf 13355938164155175485482) (lf 286727) (lf 286727)) (node (lf 88253503491431971867082756) (lf 3162439) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103916399665325) (lf 119860189937736) (lf 103916399665325) (lf 103916399665325)) (lf 12544200349672429731860)) (node (node (lf 1695889) (lf 130857723101360) (lf 1695889) (lf 1695889)) (node (lf 129205167038635) (lf 3424627) (lf 129205167038635) (lf 129205167038635)) (lf 141300197728417) (lf 16711885013)) (node (node (lf 14429905047) (lf 1153061708850118878) (lf 14429905047) (lf 14429905047)) (node (lf 3959857203) (lf 17046683653) (lf 3959857203) (lf 3959857203)) (lf 118211393151171) (lf 9298167940976811344028)) (node (node (lf 12684861589) (lf 3227927) (lf 12684861589) (lf 12684861589)) (node (lf 31339772813353) (lf 17046683665) (lf 31339772813353) (lf 31339772813353)) (lf 8707854109071898132676) (lf 9445746396616225063072))) (node (node (node (lf 1089541) (lf 59930565189677) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855876) (lf 3375445) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9298010295745849426076) (lf 123159664394326) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 52232641470535)) (node (node (lf 1712273) (lf 16712130775) (lf 1712273) (lf 1712273)) (node (lf 7315365933) (lf 3416479) (lf 7315365933) (lf 7315365933)) (lf 6644359235) (lf 12765570287405265141786)) (node (node (lf 12416458901) (lf 141304224751841) (lf 12416458901) (lf 12416458901)) (node (lf 12550824083) (lf 13422362631) (lf 12550824083) (lf 12550824083)) (lf 119311039013063) (lf 69825364451359)) (node (node (lf 10805829783) (lf 3195173) (lf 10805829783) (lf 10805829783)) (node (lf 12953526453) (lf 100067638165556) (lf 12953526453) (lf 12953526453)) (lf 14966972619) (lf 1053967672365564066))) (node (node (node (lf 1368199) (lf 15906676941) (lf 1368199) (lf 1368199)) (node (lf 819747502366670982) (lf 3490139) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 140200686117051) (lf 139653010145376) (lf 140200686117051) (lf 140200686117051)) (lf 8191327264458147414166)) (node (node (lf 10403111059) (lf 1153058410315055288) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 139269) (lf 4228243499) (lf 4228243499)) (lf 46734412128323) (lf 53332555816989)) (node (node (lf 50031738707987) (lf 3285391) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916265447589) (lf 16912449543) (lf 103916265447589) (lf 103916265447589)) (lf 120410416455883) (lf 140202699612367)) (node (node (lf 123708011454623) (lf 3375413) (lf 123708011454623) (lf 123708011454623)) (node (lf 34638576050203) (lf 116560447045686) (lf 34638576050203) (lf 34638576050203)) (lf 14027432137) (lf 125909249589412))) (node (node (node (lf 1417349) (lf 16040943791) (lf 1417349) (lf 1417349)) (node (lf 828759099802173576) (lf 3211625) (lf 828759099802173576) (lf 828759099802173576)) (lf 9371810785588751483038) (lf 12691792317210438565960)) (node (node (lf 117110136283283) (lf 1153060608667254972) (lf 117110136283283) (lf 117110136283283)) (node (lf 8781505959783715651750) (lf 14227767301) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 125908377247941) (lf 139103322218715)) (node (node (lf 2214830107) (lf 3293453) (lf 2214830107) (lf 2214830107)) (node (lf 11437233557518980268054) (lf 14227767313) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6241787981) (lf 12986944728738332016672)) (node (node (lf 12013838499) (lf 3359035) (lf 12013838499) (lf 12013838499)) (node (lf 855787295844155546) (lf 128655343566906) (lf 855787295844155546) (lf 855787295844155546)) (lf 14698586323) (lf 991273)))) (node (node (node (node (lf 548899) (lf 130307900137643) (lf 548899) (lf 548899)) (node (lf 125905424130211) (lf 3195211) (lf 125905424130211) (lf 125905424130211)) (node (lf 139100906021021) (lf 136352864600136) (lf 139100906021021) (lf 139100906021021)) (lf 121510599237843)) (node (node (lf 1433759) (lf 811091) (lf 1433759) (lf 1433759)) (node (lf 129205167022243) (lf 3252619) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933595545776) (lf 16711885001)) (node (node (lf 118209782210711) (lf 1148553160883421374) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691405347) (lf 1105937) (lf 3691405347) (lf 3691405347)) (lf 963883583311200390) (lf 1826911)) (node (node (lf 1302559) (lf 3195163) (lf 1302559) (lf 1302559)) (node (lf 1405189058262908968) (lf 102265856147496) (lf 1405189058262908968) (lf 1405189058262908968)) (lf 6376005711) (lf 6778806339))) (node (node (node (lf 565253) (lf 68726792429613) (lf 565253) (lf 565253)) (node (lf 2751782947) (lf 3490133) (lf 2751782947) (lf 2751782947)) (node (lf 34638576148511) (lf 138552827412566) (lf 34638576148511) (lf 34638576148511)) (lf 103366625961301253300994070)) (node (node (lf 3422724115) (lf 16577650871) (lf 3422724115) (lf 3422724115)) (node (lf 12684992683) (lf 3539325) (lf 12684992683) (lf 12684992683)) (lf 13624713411) (lf 121510733439131)) (node (node (lf 14564139157) (lf 141304224555201) (lf 14564139157) (lf 14564139157)) (node (lf 31339638579221) (lf 14362001415) (lf 31339638579221) (lf 31339638579221)) (lf 7969930299079227113608) (lf 123710025195735)) (node (node (lf 12819095707) (lf 3424553) (lf 12819095707) (lf 12819095707)) (node (lf 16711622837) (lf 116560312827956) (lf 16711622837) (lf 16711622837)) (lf 16040845519) (lf 6778806309))) (node (node (node (lf 7379454313395251101828) (lf 139104127590605) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 2751782949) (lf 3375457) (lf 2751782949) (lf 2751782949)) (node (lf 140200686117039) (lf 139653278580836) (lf 140200686117039) (lf 140200686117039)) (lf 9076798001593970114710)) (node (node (lf 14161240211) (lf 208915598770268) (lf 14161240211) (lf 14161240211)) (node (lf 7449600047) (lf 11274616837) (lf 7449600047) (lf 7449600047)) (lf 55531042086981) (lf 68725718605901)) (node (node (lf 102815008792731) (lf 3416479) (lf 102815008792731) (lf 102815008792731)) (node (lf 828761849185206420) (lf 11274616849) (lf 828761849185206420) (lf 828761849185206420)) (lf 129207314784459) (lf 9371954918371161194702)) (node (node (lf 15101075617) (lf 3506485) (lf 15101075617) (lf 15101075617)) (node (lf 11584825526706189451290) (lf 125356540198966) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1728595) (lf 811079))) (node (node (node (lf 1679533) (lf 140203773485231) (lf 1679533) (lf 1679533)) (node (lf 58827831877675) (lf 3391851) (lf 58827831877675) (lf 58827831877675)) (lf 106115691421873) (lf 14564384981)) (node (node (lf 117110136348821) (lf 210015244632126) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783085) (lf 14630469637) (lf 106114751783085) (lf 106114751783085)) (lf 8412670172896167501956) (lf 121510733455517)) (node (node (lf 2214830101) (lf 3244303) (lf 2214830101) (lf 2214830101)) (node (lf 135802505339063) (lf 14630469649) (lf 135802505339063) (lf 135802505339063)) (lf 7315628109) (lf 141302345490653)) (node (node (lf 15235080355) (lf 3522875) (lf 15235080355) (lf 15235080355)) (node (lf 33539064504365) (lf 13423345736) (lf 33539064504365) (lf 33539064504365)) (lf 14430134467) (lf 6778593321)))) (node (node (node (node (lf 1597573) (lf 1071986469458690250) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 3457357) (lf 99517413531813) (lf 99517413531813)) (node (lf 139101174472877) (lf 119860995244116) (lf 139101174472877) (lf 139101174472877)) (lf 121510330671253)) (node (node (lf 1187857) (lf 2023651) (lf 1187857) (lf 1187857)) (node (lf 1053944579064422562) (lf 3449251) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602263833815416992) (lf 52233044189211)) (node (node (lf 12416376981) (lf 141304359002305) (lf 12416376981) (lf 12416376981)) (node (lf 12282405043) (lf 12080021511) (lf 12282405043) (lf 12282405043)) (lf 4899528773) (lf 53332690001999)) (node (node (lf 6375612447) (lf 3211553) (lf 6375612447) (lf 6375612447)) (node (lf 136901614297269) (lf 117659019165736) (lf 136901614297269) (lf 136901614297269)) (lf 6375989319) (lf 811043))) (node (node (node (lf 1613957) (lf 15906726093) (lf 1613957) (lf 1613957)) (node (lf 3691307043) (lf 3473751) (lf 3691307043) (lf 3691307043)) (node (lf 69823216672815) (lf 128657491050586) (lf 69823216672815) (lf 69823216672815)) (lf 12617996332616565440534)) (node (node (lf 5570224147) (lf 141303956299993) (lf 5570224147) (lf 5570224147)) (node (lf 15906250925) (lf 3441023) (lf 15906250925) (lf 15906250925)) (lf 14161600707) (lf 999920078253867162)) (node (node (lf 972865490509791368) (lf 17248821441) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 33538930286613) (lf 15033171975) (lf 33538930286613) (lf 33538930286613)) (lf 972891882211803272) (lf 123710025162959)) (node (node (lf 14966841503) (lf 3244331) (lf 14966841503) (lf 14966841503)) (node (lf 16711622825) (lf 125356405981236) (lf 16711622825) (lf 16711622825)) (lf 53331750395977) (lf 7315693605))) (node (node (node (lf 368669) (lf 8523735147) (lf 368669) (lf 368669)) (node (lf 92919941079177) (lf 3514795) (lf 92919941079177) (lf 92919941079177)) (node (lf 140200551866551) (lf 138555109113976) (lf 140200551866551) (lf 140200551866551)) (lf 66526426882133)) (node (node (lf 46732801187861) (lf 1711436585126035516) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819243183) (lf 12214255621) (lf 12819243183) (lf 12819243183)) (lf 117111478853827) (lf 53332555767837)) (node (node (lf 120409073885339) (lf 3547567) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339772796951) (lf 12214255633) (lf 31339772796951) (lf 31339772796951)) (lf 129207314768067) (lf 9371954918370892693662)) (node (node (lf 6644080675) (lf 3424567) (lf 6644080675) (lf 6644080675)) (node (lf 103916399648923) (lf 139650191573046) (lf 103916399648923) (lf 103916399648923)) (lf 5704933395) (lf 581671))) (node (node (node (lf 647185) (lf 16040960177) (lf 647185) (lf 647185)) (node (lf 10994520702001000833058) (lf 3178861) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691389089) (lf 136903762043081)) (node (node (lf 47832447049751) (lf 141304358953183) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953460911) (lf 15301640197) (lf 12953460911) (lf 12953460911)) (lf 47834058006599) (lf 139103322218709)) (node (node (lf 6241624093) (lf 3490067) (lf 6241624093) (lf 6241624093)) (node (lf 135801968320663) (lf 15301640209) (lf 135801968320663) (lf 135801968320663)) (lf 14832738507) (lf 141302345474265)) (node (node (lf 1351717) (lf 3162431) (lf 1351717) (lf 1351717)) (node (lf 68723570860061) (lf 15033958496) (lf 68723570860061) (lf 68723570860061)) (lf 8043744303020015894674) (lf 61030211084363)))) (node (node (node (node (lf 1335443) (lf 1071985919098699946) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 3342673) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7084401006900703232156) (lf 136353669906516) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 990909030104334484)) (node (node (lf 663569) (lf 1859763) (lf 663569) (lf 663569)) (node (lf 7315234859) (lf 3187075) (lf 7315234859) (lf 7315234859)) (lf 5570601027) (lf 12765570287955625001034)) (node (node (lf 12416376969) (lf 17249067233) (lf 12416376969) (lf 12416376969)) (node (lf 12550856883) (lf 12482723847) (lf 12550856883) (lf 12550856883)) (lf 5973286921) (lf 69825498701855)) (node (node (lf 4228112407) (lf 3391779) (lf 4228112407) (lf 4228112407)) (node (lf 12416639145) (lf 128654135607336) (lf 12416639145) (lf 12416639145)) (lf 14027448519) (lf 15369789635))) (node (node (node (lf 319495) (lf 130307900350637) (lf 319495) (lf 319495)) (node (lf 100616656707747) (lf 3277145) (lf 100616656707747) (lf 100616656707747)) (node (lf 11732696719070564040734) (lf 125359358771296) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 118211661586583)) (node (node (lf 10134659219) (lf 140754200477912) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 57349) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8338874188302428700867) (lf 1810525)) (node (node (lf 972878685320413320) (lf 3195139) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 11363446580124630417428) (lf 15704342535) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 58829979639883) (lf 140202833862815)) (node (node (lf 10805829789) (lf 3522861) (lf 10805829789) (lf 10805829789)) (node (lf 34638710399003) (lf 139650057355316) (lf 34638710399003) (lf 34638710399003)) (lf 123709085573321) (lf 125909316706469))) (node (node (node (lf 1286289) (lf 8523735119) (lf 1286289) (lf 1286289)) (node (lf 6789194545579406164104) (lf 3457381) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551833759) (lf 53332287332425)) (node (node (lf 12147925139) (lf 140754468831452) (lf 12147925139) (lf 12147925139)) (node (lf 16040452267) (lf 1572869) (lf 16040452267) (lf 16040452267)) (lf 125908377182403) (lf 68725718556701)) (node (node (lf 120409073868947) (lf 3178765) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638307680295) (lf 1572881) (lf 34638307680295) (lf 34638307680295)) (lf 5436448843) (lf 12986944728738600517712)) (node (node (lf 6644129827) (lf 3178809) (lf 6644129827) (lf 6644129827)) (node (lf 105015911211163) (lf 117660227125306) (lf 105015911211163) (lf 105015911211163)) (lf 6107586627) (lf 991333))) (node (node (node (lf 647215) (lf 17248919729) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 3285391) (lf 102816082665643) (lf 102816082665643)) (lf 106115557171377) (lf 136904298930389)) (node (node (lf 12282159251) (lf 140204310388959) (lf 12282159251) (lf 12282159251)) (node (lf 12953460905) (lf 16643981317) (lf 12953460905) (lf 12953460905)) (lf 98530627489893313900199942) (lf 139103053717709)) (node (node (lf 14832345243) (lf 3277077) (lf 14832345243) (lf 14832345243)) (node (lf 9076626847213796245654) (lf 16643981329) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15906513101) (lf 8302034753247350751392)) (node (node (lf 29140078370853) (lf 3547567) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557187765) (lf 16913006716) (lf 106115557187765) (lf 106115557187765)) (lf 51133264076821) (lf 61030076801099))))) (node (node (node (node (node (lf 548871) (lf 131407546245323) (lf 548871) (lf 548871)) (node (lf 88255274378863047984037892) (lf 3227975) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 103916399665309) (lf 123158724870216) (lf 103916399665309) (lf 103916399665309)) (lf 12544182333624451366932)) (node (node (lf 1302663) (lf 1153052362329948336) (lf 1302663) (lf 1302663)) (node (lf 102816082649251) (lf 3473779) (lf 102816082649251) (lf 102816082649251)) (lf 106115288670369) (lf 136904298930377)) (node (node (lf 100615985488019) (lf 1153061708850118846) (lf 100615985488019) (lf 100615985488019)) (node (lf 3557187619) (lf 17046741118) (lf 3557187619) (lf 3557187619)) (lf 927851487757353094) (lf 9298167940976811278492)) (node (node (lf 14832345237) (lf 3277079) (lf 14832345237) (lf 14832345237)) (node (lf 66524279136309) (lf 17046839422) (lf 66524279136309) (lf 66524279136309)) (lf 1695823) (lf 1859683))) (node (node (node (lf 73733) (lf 68726792478797) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 3391829) (lf 1368103) (lf 1368103)) (node (lf 9298023808193998979228) (lf 125358687682646) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 52232641470487)) (node (node (lf 1204243) (lf 16712130743) (lf 1204243) (lf 1204243)) (node (lf 90673421238059478307651620) (lf 3441021) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5570650179) (lf 122610379350227)) (node (node (lf 14563942549) (lf 141304224751809) (lf 14563942549) (lf 14563942549)) (node (lf 6863008549520194945170) (lf 13422878792) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 119311039013061) (lf 69825364418639)) (node (node (lf 12819112095) (lf 3227941) (lf 12819112095) (lf 12819112095)) (node (lf 136902151184565) (lf 102266661453876) (lf 136902151184565) (lf 136902151184565)) (lf 16040714443) (lf 1876069))) (node (node (node (lf 1630343) (lf 15906676909) (lf 1630343) (lf 1630343)) (node (lf 819750800968704134) (lf 3277149) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 106115691372719) (lf 128658162139236) (lf 106115691372719) (lf 106115691372719)) (lf 9076798002144061571222)) (node (node (lf 12013723795) (lf 140754200232120) (lf 12013723795) (lf 12013723795)) (node (lf 7449468971) (lf 1187845) (lf 7449468971) (lf 7449468971)) (lf 55531042021443) (lf 51133398294605)) (node (node (lf 10404224882845128286226) (lf 3293443) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103915996881045) (lf 16912539772) (lf 103915996881045) (lf 103915996881045)) (lf 129206509478091) (lf 140202699612319)) (node (node (lf 12953329821) (lf 3391797) (lf 12953329821) (lf 12953329821)) (node (lf 32439015923739) (lf 117659958689846) (lf 32439015923739) (lf 32439015923739)) (lf 15101206733) (lf 1062975421309026468))) (node (node (node (lf 1679493) (lf 17114718415) (lf 1679493) (lf 1679493)) (node (lf 828759099802157192) (lf 3228009) (lf 828759099802157192) (lf 828759099802157192)) (lf 9371810785588483047582) (lf 123709622509781)) (node (node (lf 12147990677) (lf 2089087) (lf 12147990677) (lf 12147990677)) (node (lf 1450033) (lf 14228168788) (lf 1450033) (lf 1450033)) (lf 7822338331541218279556) (lf 123709890977949)) (node (node (lf 1946378261) (lf 3326221) (lf 1946378261) (lf 1946378261)) (node (lf 11437260579666835849238) (lf 14228267092) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7315529805) (lf 12986944727638820388896)) (node (node (lf 15235063971) (lf 3391803) (lf 15235063971) (lf 15235063971)) (node (lf 846779546229620890) (lf 136351925076026) (lf 846779546229620890) (lf 846779546229620890)) (lf 14295916739) (lf 598057)))) (node (node (node (node (lf 9518817198302440767492) (lf 131407411962027) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413499043) (lf 3244363) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557138605) (lf 138551887888456) (lf 106115557138605) (lf 106115557138605)) (lf 121510599237829)) (node (node (lf 1695903) (lf 811059) (lf 1695903) (lf 1695903)) (node (lf 837765199746654370) (lf 3375481) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933595545760) (lf 9150593986187843240136)) (node (node (lf 7896026205551422750854) (lf 141304359002361) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691405331) (lf 1187975) (lf 3691405331) (lf 3691405331)) (lf 1646665) (lf 53332690034775)) (node (node (lf 2214846491) (lf 3244315) (lf 2214846491) (lf 2214846491)) (node (lf 106115288719541) (lf 12886278184) (lf 106115288719541) (lf 106115288719541)) (lf 7449747535) (lf 6778806307))) (node (node (node (lf 1122437) (lf 13429720636300764741676) (lf 1122437) (lf 1122437)) (node (lf 30239724216359) (lf 3359063) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823216705591) (lf 139652339056726) (lf 69823216705591) (lf 69823216705591)) (lf 12617996333166656897046)) (node (node (lf 5570207763) (lf 1144050661371592886) (lf 5570207763) (lf 5570207763)) (node (lf 15906218155) (lf 3359103) (lf 15906218155) (lf 15906218155)) (lf 14161584323) (lf 121510733373595)) (node (node (lf 12416458889) (lf 17249018081) (lf 12416458889) (lf 12416458889)) (node (lf 33538661834789) (lf 14362402902) (lf 33538661834789) (lf 33538661834789)) (lf 936859236700815496) (lf 123710025195727)) (node (node (lf 14966579355) (lf 3457321) (lf 14966579355) (lf 14966579355)) (node (lf 12953526441) (lf 117659824472116) (lf 12953526441) (lf 12953526441)) (lf 8781650092566125297862) (lf 59930162520133))) (node (node (node (lf 237585) (lf 139104127590573) (lf 237585) (lf 237585)) (node (lf 3825541157) (lf 3408225) (lf 3825541157) (lf 3825541157)) (node (lf 140200686117023) (lf 136355146301546) (lf 140200686117023) (lf 140200686117023)) (lf 1777753)) (node (node (lf 7748434236364146507923) (lf 208915598770236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91277957943850287122169894) (lf 11275378728) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 97926090784102505085681668) (lf 68725718605853)) (node (node (lf 120407194837147) (lf 3449251) (lf 120407194837147) (lf 120407194837147)) (node (lf 846776247694688404) (lf 11275477032) (lf 846776247694688404) (lf 846776247694688404)) (lf 120410416439491) (lf 8265145767599913156766)) (node (node (lf 8265006124671624773776) (lf 3522869) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 11584834533905444192282) (lf 128655075131446) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 5839167571) (lf 811047))) (node (node (node (lf 918828892453732484) (lf 1144045712696787118) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827026554915) (lf 3441003) (lf 58827026554915) (lf 58827026554915)) (lf 106115691421857) (lf 123709622509769)) (node (node (lf 7822230220957683957892) (lf 210015244501054) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702701) (lf 14630821978) (lf 11879702701) (lf 11879702701)) (lf 1630279) (lf 139103053766861)) (node (node (lf 4093911069) (lf 3260687) (lf 4093911069) (lf 4093911069)) (node (lf 135802102669479) (lf 14630920282) (lf 135802102669479) (lf 135802102669479)) (lf 100344827939109294114947140) (lf 123710025113761)) (node (node (lf 12013887651) (lf 3195197) (lf 12013887651) (lf 12013887651)) (node (lf 33539064504349) (lf 14228652116) (lf 33539064504349) (lf 33539064504349)) (lf 14430134419) (lf 8120770601)))) (node (node (node (node (lf 1204359) (lf 1071986469458690218) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 3178833) (lf 125905692598437) (lf 125905692598437)) (node (lf 139101174472861) (lf 123159530176596) (lf 139101174472861) (lf 139101174472861)) (lf 990910679573217476)) (node (node (lf 139273) (lf 2023635) (lf 139273) (lf 139273)) (node (lf 1417261) (lf 3473785) (lf 1417261) (lf 1417261)) (lf 1597507) (lf 51133398278219)) (node (node (lf 14563860629) (lf 17249067257) (lf 14563860629) (lf 14563860629)) (node (lf 12550840499) (lf 12080701492) (lf 12550840499) (lf 12550840499)) (lf 5436416071) (lf 69825498701911)) (node (node (lf 2080595991) (lf 3277089) (lf 2080595991) (lf 2080595991)) (node (lf 106115288719529) (lf 119858042454056) (lf 106115288719529) (lf 106115288719529)) (lf 7449731143) (lf 7181459523))) (node (node (node (lf 1105927) (lf 15906726061) (lf 1105927) (lf 1105927)) (node (lf 3691372583) (lf 3490135) (lf 3691372583) (lf 3691372583)) (node (lf 69823216672799) (lf 136354072559706) (lf 69823216672799) (lf 69823216672799)) (lf 122610110881991)) (node (node (lf 3422773267) (lf 141303956299961) (lf 3422773267) (lf 3422773267)) (node (lf 12684992677) (lf 3473791) (lf 12684992677) (lf 12684992677)) (lf 15235342531) (lf 999920078253801626)) (node (node (lf 972878685320429716) (lf 9482770506747171569856) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 33538661720085) (lf 15033491552) (lf 33538661720085) (lf 33538661720085)) (lf 1663051) (lf 140202833862871)) (node (node (lf 8191210140627843104918) (lf 3260715) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9150449853405433594024) (lf 128654940913716) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 12396576851988690042896) (lf 13134568224772871192612))) (node (node (node (lf 630813) (lf 7449960495) (lf 630813) (lf 630813)) (node (lf 101716705222823) (lf 3375461) (lf 101716705222823) (lf 101716705222823)) (node (lf 140200551866543) (lf 139654620758136) (lf 140200551866543) (lf 140200551866543)) (lf 53332287348809)) (node (node (lf 10182836931262867980292) (lf 141304224653533) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16040468655) (lf 12214902838) (lf 16040468655) (lf 16040468655)) (lf 125907571876035) (lf 68725987057741)) (node (node (lf 102815008776339) (lf 3383707) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638441930791) (lf 12215001142) (lf 34638441930791) (lf 34638441930791)) (lf 981897982156300482) (lf 9371950412022486253726)) (node (node (lf 2886000675) (lf 3473719) (lf 2886000675) (lf 2886000675)) (node (lf 103916399583387) (lf 12886425658) (lf 103916399583387) (lf 103916399583387)) (lf 6107619411) (lf 7449894983))) (node (node (node (lf 253959) (lf 17248936145) (lf 253959) (lf 253959)) (node (lf 10994736874783114616866) (lf 3195245) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197744825) (lf 14564384969)) (node (node (lf 10256632915856606773254) (lf 141304358953151) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106114751766697) (lf 15301910628) (lf 106114751766697) (lf 106114751766697)) (lf 5839069255) (lf 123709890928797)) (node (node (lf 10805813403) (lf 3178773) (lf 10805813403) (lf 10805813403)) (node (lf 7010591510958326464662) (lf 15302008932) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15906480331) (lf 123709890896033)) (node (node (lf 29139809902627) (lf 3277119) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723570810925) (lf 15302393956) (lf 68723570810925) (lf 68723570810925)) (lf 1744981) (lf 61030211084331)))) (node (node (node (node (lf 1597587) (lf 1941613) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 3162451) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9298023808194401697964) (lf 138552693194836) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 990910679573102740)) (node (node (lf 1187977) (lf 1728691) (lf 1187977) (lf 1187977)) (node (lf 7315267629) (lf 3219847) (lf 7315267629) (lf 7315267629)) (lf 6644342851) (lf 12765570287955625000986)) (node (node (lf 14563860617) (lf 17249067201) (lf 14563860617) (lf 14563860617)) (node (lf 12282388643) (lf 12483354682) (lf 12282388643) (lf 12282388643)) (lf 114912455614661) (lf 52232909938767)) (node (node (lf 6375596055) (lf 3457315) (lf 6375596055) (lf 6375596055)) (node (lf 136901614297257) (lf 136350717116456) (lf 136901614297257) (lf 136901614297257)) (lf 14966989007) (lf 15369789603))) (node (node (node (lf 581639) (lf 139104127639757) (lf 581639) (lf 581639)) (node (lf 100617059377319) (lf 3359067) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115691405495) (lf 128657893703776) (lf 106115691405495) (lf 106115691405495)) (lf 122609976533143)) (node (node (lf 10403094675) (lf 140754200477880) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 1105925) (lf 1433647) (lf 1433647)) (lf 1613893) (lf 53332555817045)) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (node (lf 11363464594523139899412) (lf 15704580202) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 58829979607107) (lf 122610245099727)) (node (node (lf 106113677910173) (lf 3440943) (lf 106113677910173) (lf 106113677910173)) (node (lf 33539064487963) (lf 102266795671606) (lf 33539064487963) (lf 33539064487963)) (lf 14027448521) (lf 130307497435301))) (node (node (node (lf 1417361) (lf 8523735087) (lf 1417361) (lf 1417361)) (node (lf 828759099802173604) (lf 3408231) (lf 828759099802173604) (lf 828759099802173604)) (lf 7084410014100092207262) (lf 66526963769429)) (node (node (lf 14295408787) (lf 140754468831420) (lf 14295408787) (lf 14295408787)) (node (lf 12819226791) (lf 1572997) (lf 12819226791) (lf 12819226791)) (lf 117111747322053) (lf 105180088500219139439820828)) (node (node (lf 837756402579759250) (lf 3195149) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638307680279) (lf 1573009) (lf 34638307680279) (lf 34638307680279)) (lf 5167996997) (lf 106389051217826615441096736)) (node (node (lf 87650737709102135901454371) (lf 3211577) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 102816351084699) (lf 119859250413626) (lf 102816351084699) (lf 102816351084699)) (lf 6107586579) (lf 827465))) (node (node (node (lf 9961593105864873607174) (lf 17248690353) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361732267) (lf 3482023) (lf 129204361732267) (lf 129204361732267)) (lf 141300197728441) (lf 15101272277)) (node (node (lf 14429642899) (lf 140204310388927) (lf 14429642899) (lf 14429642899)) (node (lf 7084346957107568115856) (lf 16644087928) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 113812943986883) (lf 139103053717661)) (node (node (lf 10805813397) (lf 3326229) (lf 10805813397) (lf 10805813397)) (node (lf 9076653869361651826838) (lf 16644186232) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14832738501) (lf 9445746397716005191840)) (node (node (lf 55528357437477) (lf 3178821) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557187757) (lf 17047224446) (lf 106115557187757) (lf 106115557187757)) (lf 48933972254741) (lf 61030076801067))))) (node (node (node (node (node (lf 286739) (lf 131407546245291) (lf 286739) (lf 286739)) (node (lf 95119098552483) (lf 3342663) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100906021045) (lf 125357748158536) (lf 139100906021045) (lf 139100906021045)) (lf 12544200348022960848916)) (node (node (lf 1433735) (lf 140753461969072) (lf 1433735) (lf 1433735)) (node (lf 129204361715875) (lf 3506547) (lf 129204361715875) (lf 129204361715875)) (lf 141300197630113) (lf 15101272265)) (node (node (lf 118208171532435) (lf 1153061708849987774) (lf 118208171532435) (lf 118208171532435)) (node (lf 3557187603) (lf 139271) (lf 3557187603) (lf 3557187603)) (lf 963880284776317062) (lf 9298154428528259072156)) (node (node (lf 14832607389) (lf 3293463) (lf 14832607389) (lf 14832607389)) (node (lf 66524279136297) (lf 98967321215016) (lf 66524279136297) (lf 66524279136297)) (lf 5436465227) (lf 827491))) (node (node (node (lf 172037) (lf 68726792478765) (lf 172037) (lf 172037)) (node (lf 25841275035683) (lf 3424597) (lf 25841275035683) (lf 25841275035683)) (node (lf 1564735) (lf 128657222615126) (lf 1564735) (lf 1564735)) (lf 47834326425623)) (node (node (lf 1543675923) (lf 17114783959) (lf 1543675923) (lf 1543675923)) (node (lf 11879686315) (lf 3473789) (lf 11879686315) (lf 11879686315)) (lf 6644392003) (lf 122610379350219)) (node (node (lf 12416360585) (lf 17249050849) (lf 12416360585) (lf 12416360585)) (node (lf 1482805) (lf 14227767303) (lf 1482805) (lf 1482805)) (lf 114912455598217) (lf 69825364418591)) (node (node (lf 14966595743) (lf 3309861) (lf 14966595743) (lf 14966595743)) (node (lf 12416622761) (lf 12886376500) (lf 12416622761) (lf 12416622761)) (lf 14966972615) (lf 7315693667))) (node (node (node (lf 9740205138888510980100) (lf 16980484301) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 819750800901554310) (lf 3318163) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 106115691372703) (lf 136354743648356) (lf 106115691372703) (lf 106115691372703)) (lf 9076770979996205891734)) (node (node (lf 14161207443) (lf 2072701) (lf 14161207443) (lf 14161207443)) (node (lf 4228243495) (lf 1089553) (lf 4228243495) (lf 4228243495)) (lf 46734412161093) (lf 68725718605909)) (node (node (lf 10404368998033204142098) (lf 3326211) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 846777897163571364) (lf 17046683655) (lf 846777897163571364) (lf 846777897163571364)) (lf 120410282221763) (lf 140202699579599)) (node (node (lf 15100813469) (lf 3424565) (lf 15100813469) (lf 15100813469)) (node (lf 11584834534455804051498) (lf 119858981978166) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 15101206729) (lf 129757741613220))) (node (node (node (lf 1417373) (lf 17114718383) (lf 1417373) (lf 1417373)) (node (lf 1400875) (lf 3260777) (lf 1400875) (lf 1400875)) (lf 9371806279240076607646) (lf 119311441764553)) (node (node (lf 14295474325) (lf 69826438225983) (lf 14295474325) (lf 14295474325)) (node (lf 26941189365801) (lf 14362001413) (lf 26941189365801) (lf 26941189365801)) (lf 8412634141899923931268) (lf 121510733455565)) (node (node (lf 4093878299) (lf 3162383) (lf 4093878299) (lf 4093878299)) (node (lf 11437260579116744491030) (lf 14362001425) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6241755205) (lf 123710025212121)) (node (node (lf 11476983971) (lf 3440955) (lf 11476983971) (lf 11476983971)) (node (lf 855786745484361882) (lf 138550948364346) (lf 855786745484361882) (lf 855786745484361882)) (lf 14295916691) (lf 8121000009)))) (node (node (node (node (lf 1204357) (lf 131407411765419) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 3260747) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115557138589) (lf 139651399532616) (lf 106115557138589) (lf 106115557138589)) (lf 121510599237781)) (node (node (lf 1695919) (lf 679987) (lf 1695919) (lf 1695919)) (node (lf 1053937981860438178) (lf 3408249) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933595480224) (lf 1794139)) (node (node (lf 10805764245) (lf 17249067261) (lf 10805764245) (lf 10805764245)) (node (lf 3959840803) (lf 11274616839) (lf 3959840803) (lf 3959840803)) (lf 44535120453701) (lf 69825498701915)) (node (node (lf 2214846487) (lf 3277083) (lf 2214846487) (lf 2214846487)) (node (lf 101717107974313) (lf 109962437656616) (lf 101717107974313) (lf 101717107974313)) (lf 5302214727) (lf 876643))) (node (node (node (lf 1220741) (lf 15906726117) (lf 1220741) (lf 1220741)) (node (lf 3154452519) (lf 3408215) (lf 3154452519) (lf 3154452519)) (node (lf 69823216705583) (lf 123159932829786) (lf 69823216705583) (lf 69823216705583)) (lf 12617969311018801217558)) (node (node (lf 1812127763) (lf 2039929) (lf 1812127763) (lf 1812127763)) (node (lf 11879686309) (lf 3383707) (lf 11879686309) (lf 11879686309)) (lf 15235326147) (lf 122610245001371)) (node (node (lf 14564139169) (lf 17249018049) (lf 14564139169) (lf 14564139169)) (node (lf 33538661834773) (lf 14630469639) (lf 33538661834773) (lf 33538661834773)) (lf 972888033719779464) (lf 140202833862875)) (node (node (lf 12819095703) (lf 3162411) (lf 12819095703) (lf 12819095703)) (node (lf 136902151184553) (lf 119858847760436) (lf 136902151184553) (lf 136902151184553)) (lf 1712209) (lf 59930162520101))) (node (node (node (lf 368657) (lf 9298226494919463764140) (lf 368657) (lf 368657)) (node (lf 89462576903014139050622984) (lf 3440993) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 105015911309487) (lf 138554169589866) (lf 105015911309487) (lf 105015911309487)) (lf 53332287348821)) (node (node (lf 1220629) (lf 208915598639164) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 12080021509) (lf 11879702699) (lf 11879702699)) (lf 97926681079912863791333380) (lf 53332555767885)) (node (node (lf 102814874558611) (lf 3482023) (lf 102814874558611) (lf 102814874558611)) (node (lf 846777897163456660) (lf 12080021521) (lf 846777897163456660) (lf 846777897163456660)) (lf 129206509461699) (lf 9371954918371161194654)) (node (node (lf 1335331) (lf 3359031) (lf 1335331) (lf 1335331)) (node (lf 105016045559987) (lf 136351656640566) (lf 105016045559987) (lf 105016045559987)) (lf 6107603027) (lf 909383))) (node (node (node (lf 253969) (lf 17248936173) (lf 253969) (lf 253969)) (node (lf 58827831894059) (lf 3457387) (lf 58827831894059) (lf 58827831894059)) (lf 141300197744829) (lf 136904298930391)) (node (node (lf 1237015) (lf 1720444884026638398) (lf 1237015) (lf 1237015)) (node (lf 106114751783081) (lf 15033171973) (lf 106114751783081) (lf 106114751783081)) (lf 47833655337027) (lf 139103053766813)) (node (node (lf 4093878293) (lf 3293455) (lf 4093878293) (lf 4093878293)) (node (lf 105015642841239) (lf 15033171985) (lf 105015642841239) (lf 105015642841239)) (lf 14027432139) (lf 141302345490593)) (node (node (lf 15235113123) (lf 3277117) (lf 15235113123) (lf 15235113123)) (node (lf 68723570860085) (lf 14362869846) (lf 68723570860085) (lf 68723570860085)) (lf 14698569923) (lf 1621361843262521384)))) (node (node (node (node (lf 1335431) (lf 1071986469458493610) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 3211601) (lf 125906229469349) (lf 125906229469349)) (node (lf 139100905971885) (lf 125358553464916) (lf 139100905971885) (lf 139100905971885)) (lf 990910679573217428)) (node (node (lf 270353) (lf 2023603) (lf 270353) (lf 270353)) (node (lf 3020251173) (lf 3506553) (lf 3020251173) (lf 3020251173)) (lf 4765294659) (lf 51133398278171)) (node (node (lf 12416458903) (lf 141304358969569) (lf 12416458903) (lf 12416458903)) (node (lf 12148170915) (lf 12214255623) (lf 12148170915) (lf 12148170915)) (lf 5973286983) (lf 53332690001951)) (node (node (lf 4228112411) (lf 3293473) (lf 4228112411) (lf 4228112411)) (node (lf 12953526455) (lf 123156577386536) (lf 12953526455) (lf 12953526455)) (lf 7449862223) (lf 7181459491))) (node (node (node (lf 73735) (lf 139104127639781) (lf 73735) (lf 73735)) (node (lf 88858040197222780681601030) (lf 3539287) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11732412989545260630046) (lf 138553095848026) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 135804250415255)) (node (node (lf 5570256915) (lf 136905775325369) (lf 5570256915) (lf 5570256915)) (node (lf 15906218149) (lf 3506559) (lf 15906218149) (lf 15906218149)) (lf 14161633475) (lf 990912328639266970)) (node (node (lf 972878684649324680) (lf 3162371) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11363464596172608782372) (lf 15301640199) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 58829040083011) (lf 123710025162911)) (node (node (lf 1318945) (lf 3309867) (lf 1318945) (lf 1318945)) (node (lf 1531963) (lf 136351522422836) (lf 1531963) (lf 1531963)) (lf 114912858317001) (lf 130307497681093))) (node (node (node (lf 630829) (lf 69826438324303) (lf 630829) (lf 630829)) (node (lf 101716705222821) (lf 3391845) (lf 101716705222821) (lf 101716705222821)) (node (lf 140200551866527) (lf 139654889193596) (lf 140200551866527) (lf 140200551866527)) (lf 66526963769431)) (node (node (lf 10182981046450943836164) (lf 141304224653501) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11745452199) (lf 12482723845) (lf 11745452199) (lf 11745452199)) (lf 117111747289283) (lf 68725987057693)) (node (node (lf 120407194820755) (lf 3178761) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638441930775) (lf 12482723857) (lf 34638441930775) (lf 34638441930775)) (lf 1053955576194228418) (lf 1843297)) (node (node (lf 3422871587) (lf 3506487) (lf 3422871587) (lf 3422871587)) (node (lf 105015911276715) (lf 109963645616186) (lf 105015911276715) (lf 105015911276715)) (lf 5839151171) (lf 7449894951))) (node (node (node (lf 647175) (lf 16040730801) (lf 647175) (lf 647175)) (node (lf 10994736881380318609451) (lf 3309933) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115691323553) (lf 16711885015)) (node (node (lf 10256777031044682629126) (lf 141304358887647) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11879686313) (lf 15704342533) (lf 11879686313) (lf 11879686313)) (lf 5839052867) (lf 139103322218701)) (node (node (lf 10537361557) (lf 3195157) (lf 10537361557) (lf 10537361557)) (node (lf 9076653869361651925158) (lf 15704342545) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14027432133) (lf 141302345441441)) (node (node (lf 55528088969251) (lf 3309887) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723570810909) (lf 15705047146) (lf 68723570810909) (lf 68723570810909)) (lf 48933972369429) (lf 59930565173323)))) (node (node (node (node (lf 1597603) (lf 68726792478821) (lf 1597603) (lf 1597603)) (node (lf 8412526037914533249156) (lf 3277139) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9298023808194401697948) (lf 139652204838996) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1761367)) (node (node (lf 1319057) (lf 135255098540210) (lf 1319057) (lf 1319057)) (node (lf 4094009381) (lf 3375485) (lf 4094009381) (lf 4094009381)) (lf 5033746499) (lf 12765570287955624935450)) (node (node (lf 14564139159) (lf 141304358772929) (lf 14564139159) (lf 14564139159)) (node (lf 12282388627) (lf 1572871) (lf 12282388627) (lf 12282388627)) (lf 119310502125765) (lf 69825364451415)) (node (node (lf 6375858207) (lf 3522851) (lf 6375858207) (lf 6375858207)) (node (lf 16711622839) (lf 138549740404776) (lf 16711622839) (lf 16711622839)) (lf 16040730831) (lf 15772442819))) (node (node (node (lf 1122439) (lf 139104127639725) (lf 1122439) (lf 1122439)) (node (lf 100617059360931) (lf 3391835) (lf 100617059360931) (lf 100617059360931)) (node (lf 106115691405487) (lf 136354475212896) (lf 106115691405487) (lf 106115691405487)) (lf 135804116066455)) (node (node (lf 12013707411) (lf 1153058410315055288) (lf 12013707411) (lf 12013707411)) (node (lf 7449485359) (lf 1089543) (lf 7449485359) (lf 7449485359)) (lf 42336097181763) (lf 53332555817037)) (node (node (lf 50031738724379) (lf 3227907) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608667668) (lf 16643981319) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 12175256455500821782594) (lf 140202699612375)) (node (node (lf 12953329823) (lf 3178801) (lf 12953329823) (lf 12953329823)) (node (lf 34638576115755) (lf 12886392886) (lf 34638576115755) (lf 34638576115755)) (lf 15101206735) (lf 129757741859012))) (node (node (node (lf 1679505) (lf 17114718443) (lf 1679505) (lf 1679505)) (node (lf 792726454291169416) (lf 3424615) (lf 792726454291169416) (lf 792726454291169416)) (lf 9371810785588751548590) (lf 66526426865737)) (node (node (lf 99516339626131) (lf 140754468700348) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452263) (lf 13422362629) (lf 16040452263) (lf 16040452263)) (lf 125907840344261) (lf 123709890978005)) (node (node (lf 981871590655615122) (lf 3244301) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11437260579666835947558) (lf 13422362641) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7315497035) (lf 12986944728738600517664)) (node (node (lf 11208532131) (lf 3227961) (lf 11208532131) (lf 11208532131)) (node (lf 855787295844221098) (lf 123157785346106) (lf 855787295844221098) (lf 855787295844221098)) (lf 102157552558725185994768402) (lf 827433))) (node (node (node (lf 1302673) (lf 140753462198480) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 3359091) (lf 102815948431523) (lf 102815948431523)) (lf 106115557105825) (lf 136903762026697)) (node (node (lf 12282224791) (lf 140204310257855) (lf 12282224791) (lf 12282224791)) (node (lf 1466419) (lf 16912449541) (lf 1466419) (lf 1466419)) (lf 118210990497987) (lf 9298167940976811344076)) (node (node (lf 12684894365) (lf 3162391) (lf 12684894365) (lf 12684894365)) (node (lf 9076653868811560468630) (lf 16912449553) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15906480325) (lf 9445746397716005126304)) (node (node (lf 55528894308389) (lf 3195205) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557187741) (lf 116561655005256) (lf 106115557187741) (lf 106115557187741)) (lf 51132995510293) (lf 13355938164705535475786))))))
set_option maxRecDepth 524288 in
private def p2448014 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1de26c3c1810b02361a711c2fb0915388626a87c29c3f194c6ae4e1d91120b5443f4e1b85ea099270cc2091c2f08e41304e1584760dea709c89d06f1384640e87be9c1f10b46d14e0d95ee207c5794e0b9a262a3a6fdc2b500d937761d588be9b530eac45e494f95f6253c6fd83811bba228c45088c515ce2c0c32686830d161a246d48ae315be2bbc51185cd09ea1c54701c955145a18a2515c8cb1397342c54f494f95f637ec4a78acf0052009c7038ae71c06382c4528ad306020cec4e58951145636a44624e0b9c0622f26d4c64d0d0636a2704c85f1995381e4518677117537ee6fd8afa9c0b25545568da29bdf228c6f74e0387622b6a700c7151b4637e667986289be72a4c518494f9be60eac56d8dfb1bf222f446288a10d061a2c3448b0315c62b7c57784f50b9a253c38a8dff994a18a26fecaaf145937ee4978ada9bf319346fbc3ab118937d615a834a9be72b9c6f8c8a3075637be33b88c09bdb01f421b896d14f627d24f6ca9d13d937ae3cc889e9a4700a401383011a4537a610b8de78f3220bc3e04de592fe2a6c4c84d918b1636426f1c3a11ad537861d08d309aa700ac0138d529bbf0c541fd834694930e8417d848892e329244a4c07d129225c26eec3811179376e2138da29bb30fbc1e44dd7914a23026eac3991b55374e1cc88be9ba3226c40a4d8d8bd236326e7c8a3117d296e45188c0929f2b140158029004e008c30486bb0da22bfc46f88db07d2104420a8413103a2b3c036833f109618144e48af31116253c52d87b49b9b12a42824dcb880e23826e4c15b07cd371e421806c9b8b255455688e910a2221a6e1c41111bd370642d88e893572a4c4d54dbf873a23026dec64d118136ee63988ce9b7321046dbc4e10f7d36d642388889b67210c4444db1908e361a6d7c8a9089234da639cc73138d36b66398a269b57229445e4da99aba2b8a6d3c43d1acd369618d845307c1368e38a88ec9b43229445d4d9f91d236766858a4a9b370b740484d999456233c4a88aa89937326c5564d97872622fa6cac7191b271d8c6c8c58d11d1363e55189c49b1b1cac3224d8b914634fa6c4c8a31179295e5518a569b0f21240364d8589c21f0a6c1c8530fb136064a68a9093132a6c4c44d7f914622ea6bec64d117535ee0d984648b2f23b42cb88ea9af301f40a3896913172a744c54d77863610041f04d758cfe23026b9cd6d138534064528d009ae31c544588d0d11d935be314859511d135b64aa8aad11d935ae17d84909ad3101c1f04d6786360de26aec02b004e35726b2c8a5072622f26b1c8650b7e22126b0c2170f81357e271806c9abb17343024d5b914a0c4c1c98378935b253c4d64d599122270c5578a7e9aaf1cf42a886b89aab21340364d35914e34d26a9c6d10c1135461d788bc9a9f1bec46d4d4d951e352e5518aa09a93252c55088ce9a8f19a445f4ceb8056009c6754d45923222f26a1c3a5117935062f086469a7f19cc45d4d3d888631fa69dc70f11d934e638586449a6f0c4c1c683789a6b178433287350c8934ce3a0864a9a630bec2494d2d8bc634b2697c955155a23aa696c6df0d65254e4a989cc9a570ebc694c2fb04c5349e68f8a249a4b21044444d23867634864e28d1f9296347654788b09a37104c0364d199a1a22c268bc951145534565158a531395344e5518a249a230e84687c21704b934365468d0b955e2ab2684c73f0c95341e36088ce9a0b19ec45d4d03957a008c18f831d004134064928399117933fe1e389e392aa278a67ec91311b533ee1818cf98052009c19d4cf789c214ca67ac83711b933ce5188a93156533c61d28cef925e22f2502ca8b140933b63c788908e3b175438e84f90c5133ae2e78604997b32f44e24ce98822124a673c313114a0e4c1bd4ce5925a22ea671c91319c3104446e49b594f626d266fc30307de0cda66ec57d00d9336e206806c999315cc6644cd98bc219a43224cd78f861f042bf884500d933563e187c10afe1392666c5a91999334e145881a99a31e2440f87fe999f2abc5344ccd85c20242665c8a1122a240a664c57511b5331e44e83d30d65331613d83e29987180427684bd097533063ce889e997f21944878902997b2a8c5474cbb81e603c411a4a6194fa298265cc0cf0c0532de0f987c4996b12f43df4cb3914e115c3a4890a996303e40664caf87c206cc3594cad82b61aca655c94f14b532a6118835e994f18b43018ca5993628b2651c4f5180932861f088971209327e4a589c5067132764498812993725545114c998dda01b264bc40b1905325619083230041324e40a881b057215d40364c9192d224f602c893d12b9323e49b800c991b1e7c2a988189917206c644c79f0f420082643c00d00b224dc54d895a939f2abc4e74c8592ce2a6c50a4c83907e20f40364c818aa21d0c3584c7f862a0fec1f04c7d885a23aa63dc7db187508d6119823518f3003403e893b153a25a263bc96900f931d64658c73929a2a92638c4af0956204a637c39b027131b62f585ed004131ae081864698d303a430c4c6198be2efc6308387042e2e32633c64d18b618542708c6598c6308c3308c0098c7195c32c8c0498c30e041a38c5f977e0e145d34c5d984a195c61d4c5b98b6317460886571829317632e86531845316e60d8c290c9e30fa62cc02f017a05dc0ae807f00d9) (ReplayFast.packedGroup 6 0x2adc68b8600945b1f8c5a64a259a4a2dd24a6cd270c0524e604f809d126f040c1cb81388ecf040c09c46a58182017c02d87090e561c1a060c08300fe030435287528183017c02d80c10e121cbc38340c181822d945b485cd0e161aec041807f161a2b243528b710e9a3adc32786a70d52347c4498897114223cc45488ff16fa1a343b38939151a2a3c6618955129628b4512862d1d4603bc0678937019a073c01049398142027c743849116b924de193864f0b9a2c245628a8d151e2a444aa894b129a28b45128a4f0c5a18a43008ea3014e125c0068937127225d406a816b0ebd1d9e5be876716a9347e03f80830d4a1d343538b6516d22dc43278eb701821c2c35d8b0d1592347c44d8ebb16fa1a347618e5f06260c64010810d198622c4050809f013a0e040988b5d0682244c2494e5f96fa226c327870b0d762c345648b511d8a2d5418f8021198622c45ae83811226397a661c5cd151a2a3c4aa894b145a289466186289d8b2df43b3cb51070a193c38586bb0ecd3b0e3528eb716ca2df43468b6916e2193c38586bb062e0c745a88b55070a1d9e3b388b09d771aec4868ebb121a22f275dc89b16ca2da45b8864f0d1636a41d98b611cfa32945ba88410f8139f602e8ac903c6086a68fc0c1113e1e1403f80830d4a1d343548b6516d22dc43278eb70b9a028404f8b0d15922d744898ebb0f361e740108ec316fa3b1424884930892110c2088b5516b22d4473e8e5f1a3e2a02762c12b023e0332761c3b1122622f275dcb6516d21a945b8864f0e161aec75d4ec1803600743d14ebf945e2a8c5404ebb96ea329475d8b60994b173427a84c90c5232943004ebb8146027474984b5095e14b2749c0a3013a020c586805f15923a4a75ac90d1cdb1f7c45e83b316991d9e32785cd014602745468a8f12aa252c5168a250c5239b430046a596ca2da42e6870b0d76028c04e87670d4a3ad45be86531d7622c45468a8f12aa252c5168a250c52180427684bd1d7b14ac27a8b609d77027c04e838102713ae644488411cdd3ade5b28b691d6a2df432986a50d76027c04e813902660e040678eb89d6b0274352809f194e04e2759c3e9119d37fe1fd8466994f0ec45ae49d79bfe3a8a4a8ca2d12aa292c3af46a596ca1c2c35d808300fe017c02d89d716e21d4c38486a516fa24344a846a596d2193c07785cd0146027c04e86a50c5a033c51689551446180425e8b5d02760eb475949d781de2d945b485cd0e161aec051809d13ae2df4329862d145a25545118601097a14cc73449d796ca1aec385876b12a3329c5a8809f013a016c564895101f60e7c076813a92a303bc5b28b690b9a028c04f809d00fe2c345aa810d060202ec09d838107662d3473f89d712a228d431686330ca213b475b4ca7813e02746538eb516fa0eac09d4eb581de2da42e680a3013e0274329862d145a25545118601097a04ec1d38eb3969a1fb46cbc53316c1329e0778b6900fe2c3406780bb021a329c5be86530d49329e4528d968d4b173465340c196ca2da42e6870b0d76028c04f809d010601fc586805f00b62b2435287070eaa1c0475989110ece030407780c7021a008425984ad0a562d843288eb5072204ec0678ca69d6b027c04e8eb502760e6c1cf8b4d0fda2df26eecdfd1519030644a8ebb0146027c04e8b0d159204cc0608eb5004237741d384b3095a2df45a6852b0fda2d8275dc09f013a04e275ccd271d453ade2988b609d6b016c56480c101d93ace00f801b0d4a017c02d87010e6a17ca758c4c90c013abe42888829d5b17343004eab8e1a1d6a754c5f102b93a9e1cc8b549d4b0ea445e4ea38b9a180a750c6e311bd3a7e2ab86b89d3b243c46e4d09914e342274dc90f11b53a6649088889d2f1e8c44f4e958aae1ada749c4e90a1614b2748c67f1d153a3e38a88e89d1b028404f808100fe22f424888a51142119a745c7dd16c13a26213842d091e10045ac4e87870222c2742c5d7191d3a0e2e885d3190d3a0640f88cc9cff08c41b14e7d8612224249dca9d12753246648807c9cf7200c400855f0a7d39e61d482649cbf028404f83851cbe2d7273bc70b0d65256e4ad80589ceb1f6c5be4e738142027c1c08385091210f45aa4c7598ea2a42738c7e116f939be3ed8b749cdb13b425e852c9cd71a1c734c7e116c1323e49c8c8e9ccf109c1f4848e9ccb13d43144e63903e232a72fce5f16a939865548d170c05397e22484909cbb14b45b04d578bd2355a72dc0b7028d396613582710d3a1a6c09f81430a7a14e46434a099536282220fc4ab0ae213a220ec41f00ce107272bc5e30d65353e4948e551a36211c6a74e5591be237437e8db09ca7233c54f8955155a31f26d9c5c51b65346e20a8d1a9ca315ec2bb87be9c9b3934727c6f71096236a726cd5511b6237437c8d1a9c9733242aa4e499206241c2268ccc9c8f160403686f9109d39162be84e49c8715f42744e3d80ba017c051884f111138e671c884b109a38f2720c7e515c138fe71c8849108e38f664c806d1c77105446f4e3991b623742098c989c6f1f743ef8b8e9c6b1c3c61a4e338c8a148c3254c998dde3262534c5a50b32221a34cc8d1153e25545348a7f0ffe1a644484e3190ca16f44434e2f8892241a716c3ad039604e2715c6870f0138a620883489c4f0fa444d83489a8319ac6a04e258e66)) (q (ReplayFast.packedGroup 6 0x16c02f8f1d0e1127d65b4877316fa27d43378edc93eb2da43b98b7d00b6017c38486691db91dce5b4805b00be3b1c4fa8f350182028c04f8f391d4e22ac2f480c10ee63b5a79bcb710dbe2d9276bc1030c8927d679b8b8517020304051809f00b6017c35d8f3d13ea3b5c4588f170c9a1e043844ed78146028404f8a8f15222a8c5498aa11566232c467881d07d2221442888eb084e3b5a4facf3d16aa0304051809f00b6017c4fa87090ce21e0279ecb5d00b6017c4998f349d8f3b1c5b449d993f62762763cf371d8e39b279dc7990f7d3cde77f8f370182028c04f891b1e731e043368e689e6f016c02f8f359e2e1c22799c01d01863a7a78bc7db0fc22dd45b086671e2d3cc610b825a9e5f03240ae4f2d872a124a795c313113d3ca61d684889e4f030c1f04f0b84622d32753cea71e153c8e051809d161a020c298853309a6142a75cc325113d3a9e75c8f231d4e2e14790c8a111753a9e4728f209d13028404f84271d123a9c2484f219e463c84736c0a3014222240408083106221b47364f258146028442888851062214c5bc4e898142027c7444f2392423c8606080a31d72027c02d805f0e0a1e044968f0b96fa3c2c7374f1f9e2e2df278ec92d0f013c6e42888ea9e33109c1bb4f15862a37aa785c0c101463ae404f805b00be3c2c38287811e2a1c1a78bccf71cd13c5667b8b610fc224b45be4f0b9e1639b2789c36f113d33de051809d19ed3bee05180a11df53c4625587be9c17382c3004f0f914e1902786c55510313c2e75c80c10146027c02d805f10823c2c3cc8e9916fa3c3c78687009e1f249c3c04e999082028c0508e989e1b1f843df84e116c13c2e42080a301420204041886d121e2222784c5e10c813be645389029d733ae45be86891df133a6050809f074a33a2783c01b003e17ca75ccef90ee6016c02f8f071d721c1a65dc36119760d7a4b5c96b00f93c1e77c86791cd13c1627a862e9e0703bc0984ef980b6017c38086810d063be2780c8411d393bfe4878eb98146028475c4efd90a222126cecd9d0ebd3bee42088849df339c45b04ef7922638ba528ca5314a13bd600e815b1d3d3bce0f987c29de3136c3df43dd913a154c64683dd0d713bbe1cf88c09ddb027c04e83ab0d06250a6bec8a11af93bae1d884909dd320743e04edb9232028404f8449073212426a3c3ef119d03066a380c11db324745ae4ec39026226c1f0494b8fca2d323b5c4531209030635d876b16d2351c060894b16b925566fe8a4a9297028c050894b1202221a4a5ced916aa2e04050809f0922123c1f488cf12960ec45be494b87021c2c54f8aa112aa252c7618a8f16da22c4397865716e13b66050809f08923b261cb84909d8717547618a3d14fe1a74448813d06020c245a88d3d16b13b0e761885f0f1e2de2761c0a30142221a060c76b0182020c03f86e90de61d326a3c76b0182020c03f87530dbe1d52556c8a31a8d1dae3b58ec91db62e045c2870b0d76028c0508ee8944b228c512476b8ed62df44978b5c92730c541f0476b9d92020c03f876b0ea21aa43538b7112722d5476d8b81170a030438586bb115e24d44fa8ec308ea11f455688b10c9a19845b083ad1db22d32556c08100ba2a34547895512962ab455088e911da232c428842d103a2d641f083e311360c84409828e9db3028c04e87e90a6613845ba4ec3818224e45aa89f51d923b6c5c08b850e161aec76188b10cc23b645b04ec38142027c5468a8f12aa252c5568aa111da233c21383e9091127d604f809d07020e145a8866b128703a409d49399d922e1476d8b810182178438586bb0146028404f808301022c3456488ab1d860e045ae8eeb0ed624e45b88943119e232c1f4881d0912220c21e8b5907de2d441898349113e038c644886c92872d7445583511612028c050809f01262c3402f805d00b62b2454f8aa112aa252c5568a4d11d223b43ad875f10a20b2c2138d910322220c244807d12da250c4fa8437076e108c1898d37113e0ddc08481eb191200843cd884e9dd7028404f84910926109c1f488ed1dc7272c4674ec39d863b2476d8b811dc62df45c2870b0d76028c05088b112723ba64448887103a2144773c8cb1dcb272c47449398c9a3b8c7648edb0ed624e449a4ec39d923b6c5c08ee3170a1c2c35d80a30142027c041807f151a2a3c4aa894b155a2a8447488ed119e232c428842707d22074442876b126a1d4424486a9071a2d441f78ec316b1365e051809d0fce365a771c8ab018219a4460839916b93b863af88cf1dbf352c5264edd813e0274081839f02713b6e060808300fe1ba437987509db3030433380a3013e027409c813b0c7a184c2954ed7891e2d7276ac13d0d393b4e18d83de9da3109c4824ecf81c60d32764c05b00be1cd439f8705014602844878ec911113b360818d409d93016c02f87350e7e1c144208b751cea016c02f87350e7e1c1448780c1114e289633488ba8d4b3b0444f40c180be016c06086a50e6a1cfc38046a58d4a03047648a249d9720341f34ec99062028c05088891d8f24a45ae4ec5842e0992761c31b07c139b605180a1110e23544414a25814602847618b7d124228944518e6c9d8739bc05180a10106020475dc8411d6f21b44414e5f914619cc4604d7f9afe2df2693c35f1a4b2acc68fca9313a5297e5498a5e9987) (ReplayFast.packedGroup 6 0x3f3a7facf9909160ebc60d848f0fb622048078c169f330bec7fa4c958f7e1f0426a820b192a3e640104ff5925e306c7fa8fa49fc30e041c28fe09feb24bc60d8b6515ca3fd41ff83fd202201b2809ca93138d40465b28ae50fb6170c60b8dc711053fd64978c1b075a1f6c60b848916ca2b9480788830b863fd2807cb6515ca07146e34a6b954629aa7fac48911063fd410a81c500d93fd613285270f8d25a617d89689f1f05d4246496992d221447c783ff16ca2b941fe857b00d93ece45089049f1f25a44e2c3ad091525a64288f9517862d9457282fb123a24bc4998c1f183630544b483e907f60ffc24183fd17563e3c03683011f662ffc3f38661182e22c46e38a8f11062a8c2bb89c51f693ece4288b6515ca170c4419001201d25a64978c1b0fc23eca4aecff910ae01f44b48a9d12ba3fd4413882500b13ece7d98bfea01f214c60c4fb3923a307c4978c1b05f61f6c7d98c16a01b137c3e3500b9072204c804c5710f7d3ef67de8a8ea00f06b41f050058baa3042801c5c50efd361e46e8d8711bd4006419883500d93ffe14183de92cf259c03e4ffd855a0a3a7fdc8a70e6a241a7fcc6d71fef0fdc4674ff5919a232c1fb83f50daa01627f9c2cb05920d7a7f8c4351fdf1c6c4764fed886632427dacfb50f8d3fae0b883389fd31ac4609496380b2291c4b14fe7830a1dea7f2c6c118253f8e3588575111115ee440857b110d3f867d78baa9fbf069c2484fdd9a9628ba7edc0ef06c53f660e4848e927724ec0064fb390a22ca45b28ae510a630643cc882f102a0a0c44182890b8616f4036809102963ecc1f04dd19ba20f7a7ebc28907bd3f5606783389fa7285c4ffca9d13fd3f4620088dc9f9f1a2c46248c38d16230a7e6c0bd02ee03b27e5c1e104413f2602481309f8f07a40f383de9f8b226c3cc879d051e0f7a7e1c0490d1604e27e0c6c111953efe34588c09f7b2a8c55088cc890f19d402481370272033c243833b03e609927ddc70f1f73214c4744c85990a01f27dbc28b07bd190e44a86429f6b07cc19b4fb3992a3ec626a87be9f5f085c6ef4f2786463c9a7d6c70b0c813e7e27f86409f2f1cfc4854f9596ca2b941ca8f9f1126229460d87db0fc23e5c60b8bff05f601240e282651b8e08547ca4fab8092098a7cfc3951f3e33bc60d4fa99262230a7d3c1031b4d3e963f08bfe9f4717546094fa19266171c4434f9f872a0c6c1bb823b047a369c5948b6515ca1f6c3f08c1717fe03ec0248f750042024427e84d50b7a14b27cecdc711113e6e27e84d50a5d3e660a783e09f2f2d9457287db0fc61f8460b8b9117fe0bec24483ff07fa371c7cac06d1f27137c3df4f9187ce0f7c0bc8c929f1f0e041c28bab07f612227c6c8371029371e4228dc68d4b032c3524a039536280a7c5c309085a0f227c4cc7d177d33662f186e911be395c230c6b1057205e4664806c88bf06bc0d98cd886fb1184045845e86eb0df444b83749f0f22c46ee86309f0b2a9452786d7119e05b43af4f83886a1c9c4764f8185b60a3a7bfc6fd0df601b27bec6f70df201b223ec7130ec61624314446f88fa11bc1bb4f7b80d201ac20d4f798366118a7bbc64f1d593dd622380ff06f1335666a8f7380661f0a636c8990f7e1f04019820b18d93dc62bd85c89edf2a0444845118a22143c3ad4f6d8992300a7b5c20b0f813da671b8f67980e1f945cc4d9b8086366a7b2c86708aa24127b1c2f110ce221a7b0c02f006618627afcbd917ae2f7c5ee8eb18cb6173c7584f5d88b6241a7adc3b311793d66158841a9eaf24547034f5586060c045de4f538bc219a430b4f5188b61d244834f4f968202427a6c8a1114e30a225bc6b30d6a12dc2ab4f4b82f21ada4b3ca9b12cd3d2625585569e8f30d433f8c029e8b00bc0c18db09d7f224475f86289e8700bc019861a9e7b13b479e4f4180fa03d44b68a7b13093cfe18183369e7b03bc3174f3988a60dfa736c90d1142240a518ca311d322dd47368eb591423ad2736ca31124239b2763caa511a128c6763868314622e1476cc8a1122a22ea518c6bb1d4e1dcc76386df16e23b6430f8f2316c213d432a8b810146028404f809d0102020c47287151e72220c428886d1d1e1e6455987bf1526184c518863101de04ca79cc81d105e2de44298a2b1d1d3cd64278eb69db3187c76c8b749e3b398c5bc4eed903a232a76cc7dd1e462d8275ec0a3013a13b475e4ec78182028c04f805b00be1c2449686890f0135fe33f8cf6991336b43004a279526289a52cc31b113d27d65498a588ee72da43b98b7d0cee1dcc5be89f512422da43b98d7e93eb27d43b98b7d16d2016c02f86690cde1c224fac9f516aa2e045b4877316fa228c75385e90182017402d86bb0c8a03bc7638eed16a2322476c8b590846351c5528a9313a63c745c28f35084e241c48c8b5c9e6b0c041b08b5d0702246445f4f1d96b2351c5528a9313a62d5418080a1013e020403f88e5085a119c1b08b5d0702122276ccea70ee62df40608b69114617a432286410142027c5648b0d192a12c425486b90c320f4c1ec811309122d72644cea70ee62df40608b69114617a43228ec70c82028c050808100ba2b24586808300be03f444f8c89096a141467b884f1d6e2da43b98b7d11463b6445d4eed9d8e1dcc7768b7c9023204435c4ec781821dcc5be80a3013e))) (q (q (ReplayFast.packedGroup 6 0x2a4a545cadd15152a2656a8a88950f2c045434a8595e22a12541cafd150529fe5828a7e94fb2be453e4a7b95c229ea53acad114e9299e57a8a6694cb2b345324a5395b2294a523caed148d290e21e8d7681232b240484a3f9592290a4fccac7147d00fe016803e806b2afc01a4095804627e2025c0311f9500de016804a804b025401b802481232b0404840198032024200bc0170121005600a809080432cb40104a9396520082545cb2100412a2658c8020950f2d140104a85966a0082541cb41004129fe5a4802094fb2cf40104a7b964a008253acb150041299e59c802094cb2c440104a53963a0082523cb310041290e5868020947f2c2c0104087810e0082042c0850041011602280208087010c010403f807e008201ac035004127e655e80208113022401040418082008202cc9f900b100364fc800c92fb27e44be407d948e01f24a2ca471289265e5238996930f291c4c3496194f625824a3ca7b128d250653d8940947b29ec5334a1994f62862507ca7b141d24fe545893e94732a2c5324a35951628e24efca8b13bd269654589a493072a2c4c14979951625e24acca8b12b1288654e8a7494172a7450549b1953a26c24d1ca9d134525de54e897693372a6c4cd49f3953627ca4d7ca9b135d25fe54d897e93732a4c4dc4a1f95463dba4b7caa312dd28765518a3e93cb2a8c4f2499f955e267a4b2caaf12c927ee5578a3c854b27ec152496d93f625b24f5c9fb13d502e652980b89427294c52149bd94a628d22b6ca7d0ad925ce53e897283bb29f40ee4891951222424ddca87112126e65418890933f29fc448499d950a22422efca1f0bbd266e50e85de933328842ef456d942615b2166c9bd05990a964dd82a492e726e415241dd933a07724b7c99b03b925b64cf81dc92cb26640ee40b992e602e203ec96f00f925864b6807c80b3259402c495f92be01624a3c96100b100364a3800c928b251400649419282003249fc93f0019334e3d08cd2846b00ec11a46a5813e361a064c0c90d493cce2f88f329deb17c477a4e49808a392271fc9291c7d319e4578c669f9b1e648054fc38cfe3c8a71ec0a11c79360e3c78d829eeb0ecc7e74d6987663f0a691c3971ee913ee18a8d6885d30e1469140f7807203da04cc09905d106e604b81b881af009c06b42038052080a102c029040903d601c80f4846f00ec11b44cf807a13ea266c02b099d011e01584cc804b009402345b5813616d206ac02701a93f2e1548fca88bf228c22f4faf924a3f427cec3a51bbd3dc61d08fae99d324946744f4981463dc276ec6771db937360228dcc9c8b00cc7224ef791523bda721c0331c85142e022850a8a0f01142834509808a1422282c0450a09012e01f804a8b93028c2e440ed805e03b217ec0a105f933360228ccc848b010c122410d80820432272c03309c9088e0188222839b027c0e642438086090a123c043048d0906021824089d300cc27444e78066139a275c03309d508860188220843b00c410e421f8062087a10dc0310435322e0178fcc952315c47a4441f8066107a4e9c20904260a3a4e3c1870e1225a60358424890f0eb44b48443183e271c60d82fb087a2f0c5948b65087e11040488427090e407c60a8c8b15662a4c4e98a911f3a305c7d78fe1175622c4180864d0cc240841b08bff01de07147f4c0490271121e24389689917109c475885110a6322c60c4aa18aa21ac24e3c9c7112a25a42218c1f16522d9421f84410122109c57283af1146304417d892f14d23fd4462881d202a406c60e8aa10d123052550cda315622a8c55088cb0d761b047f450258d122312811c1cb0f0533b60e5877e95032a8c5408ceca03f2ca45b28969087e110404882fb203e40865b28ae50fb63fd46e38c16a03f0ffc0e48492938f0eb44e3501d9062237280dc4011b0e124a80bc5511025271e17d89c712d22ca45b2843f0882024457290171f3a305c7fa8dc707fe40660e284929917109c5948ae51b4623b4608870f1915405e4e388bca02b16ac2ce88869feb22042cf8888938f25a423a8487887a2f0c2218c1f16522d9421f84410122109c4978c1b202a305c7d78fe117563e944998c150602306c2de8ff515662a4c4e389d315220d8445880ef090e316a80ac92f1f39322e60985511aae0f6c0ad8c8aa01f01242984ff591d6368c476885110a63044385870f183214046098fbd8aa216b27cec7db183525a64b48bff16ca2b943f087dd1836305c17d83af125e22f4245889307fe0ff40368dc71ca22222537ca7d14dd3e667de88b09f2b06043804f279526193454888b0992b36044584c6d809204ea4b4cb6515ca25a463683ff07fa01b48078c1b0fb60bec2e18f9d182d31b64b489cd85f627124b4cf9517863e644b48b6515ca24bc60d87db123a24a4499886f182e307c60e8c151fc231b41f483fb07fe0ff45d5806d0602137c3e381f3066e27344fd8aab15322ae446788b10eb223a2636c92f18361f6c60b8f9910de2ca45b28ae518da224c64a4c6d92d224bc60d8933123a307c7ca8bc30fb6305c7f090151f3221bc5948b6515ca31b464a889b0f3a1e643cd83df00420b6c793886d0b5616a43254c958f7e1f0464a84df042a01b27ccc2fb1fea0ff45b28ae507fe01b47cc857aa02b305460d8c1118b6404668c8e8e9feb0bec7fa500f875e) (ReplayFast.packedGroup 6 0x173c5178a4d156218b43af902d01de06dc5c48b8d114a0e64248837506f20b4485fc31d048142be2e7830320e642bc32690bd185a2fbc1d888bf114a42ec5e250bd8c9a0c0c3278c4317e60ec445f88a5179242ee3c390b9a05a42d650f8ab0a15f173c83988af215e42c46218c4115e22dc45f990ab145e2ac4314862d205a13b40778bc91f2b22941cc83791136227418e831f166a42d468d88df1f2a123285accc9097615fc2be88daa11f0c0c19d8f3f01a603441f483eb127e237c4af86bb211d42c62e783030d7a42c45178a4d0c5a1d6c3af894f031e42d41c18de50d3a290485bc787137137960c7813f028606e46f280f4a16b1e1c04d81ff0b9e0c0c4dc88911482254c34e869b1e7e04fc2ad83eb216706e44a38994a163173c8554a0f837215045078994a15f173c6168b671656308c8558a4d156223b421890ad885e4242855c30320ed42a68398c39185e2e5461090a907020e0c6d58bc6a1532fc42e681ff0c9e2dac5978aeb214a2ac48168dd5178d42961818d131b1e287c19d8f3f0f161e3406980d107d6323c4ad90a38d9e423e2658600a0eb41d4841cb9d21031f7c6235075a0ea316c840908f2106305c5c88c1318222eac850c3890baa427618190a2a10742748418b86a13b0c0c84e85cf214242945cb8c3b0712428a852c5cf06061af48528af317322cdc1c488b1151e2a3454b8d13143a287c6fe8a510f261e3c3c88ea30c021a6c38e875b01a21584853c541127e2832852c303120e22a483c90a3916241dc54750a1984a427e3f48b92a10341d4849908117be2f743868bdaa103420484d509d98621fa45ca509b976242665d7870d175942061819081151e418c83c907b07123bdc5cf5093982a304c3868c10a10342042e78a1f0f0e30ec3868c24a10330c461085cd20ef1e1c50f507598b641cc8289093211e41448398c5b20ea41dc1cb9080a10b1e2c8425051a0a23152840cc5b2102424e60d8afb187e2cfc5bd8c47186a2f946148bb70d7a173c1819093212f2acc5588ab7144e26e450e8a510c061e2c3c6869d0ebe02a40b28c8f028242564c881b8a1270c0c2e786bd11da23a4218842f2122293c5268a271be626e450e86030c521e2c3c6869d0152165463c50918b9e1af43ad875f1b2225844ca81b902c605ac34e8603144e2902840d081211f2e2c3f48be0a11b262c63b5081a0ea42048438b97173e2e645c88b8717262e5418185d50d7a422c8468ab2a1171af45668b4d11d221448458a4f211b289c4dc87a90c01422e3ad875f0b5e06dc43f848d082a36c2844c6bd151e2a5c6898a1d143e2944301869d0d361e2c3c6875b0152161c63c50878712420e3f48bb2a10322c45478a8d152e344c6c78a1d1bfa342c52888ed11d210c42179083060633ec8408b9717322e445a58b0f17262e542ea86290d7a1a6c3168a1f0b2a18043018499014e42163c68c78a1072eac5d88b13169e2ebc5d686bd0b9e18a4301875f0d3a16540b580a918ee25dc06a508191622a3468588ed085e10c44748a9714a237f45478a1d06061fa460b8b3716e630ec6128c310baa18a435e8a1f0d3616543ad84a70ff6156c63b8a0b0a8141fe2ea862ca0fb1d7c6ca86cf192141d683a907b971a0e245d3507591622a3c5468d8f143a342c4768bed171a2e9c5f98bf517de2fc42e6830303fe0cdc35e9074a0ef41dc5598d8120c641e683c838707122e8a83ccb87070a2e2283bd02d11da2f0c5e28bc917122e8c5e58bc70b9a0e2418181ff0d7a22c45478d8f143a0cdc83ac3bb0d3941ce8399075185e1c7c61150758e1e1c546105073988630b43868c38a0e30c241af506f84fa205a836c6190952191a835cc3f0d8230d2834c59d0b4e14c2833d041096a191a832c28b1f21418e4588c5d0fd22e5c830c6571725417e2928882a0bb03ac2078348a0b7225430984ab0d6d41665e6881f1795415e5cb8661171d41565e0902d17ad414e62186c118714146625904f8fd22e82826cdc700da138c3e2504b979e2f948168c54a0930a2c8008814a08f40044095045811e168c821c81b16020a32820c0450082191a81fc5a70a1540f661e86c1186540ee81b8bd4a07310b45df5037a05a2efa81acc51103e312a819c1ad02b940c6041807f0ea53dce0188f72a05f004c3cc8b191f9540b621688eca057022c3a95029806200bc1a5474f8f420c5c44f474b8e9e02343a55027811202143a950218bca1e7c44f452b89ba14aa80fc1b10219406e1a4834f062e0872805c09d006d3f8657e8b7d00d93f2e2f1879909b6154c30d881316021adc41c8c589edf30ec3608c3096932f2c58e8ba2955f2abc5a488ca9c9b00cc26d8b349b0f18640c286149aef0c642f3889e963303043738b18994b04241bc4b49919a0fbc5d886c1175d2d16153881496832a1432b8020967b291c3608a84962b006c18c8b1496732ec45d68657176d2cd6192804100860dd2598c031005e0d3a596c62706c52ca65e78a8303ce0dda560c1e115812c961cf8ba296431e6440a87c103da2b0258ec1ff19bd2c6635386eb160201b258ac0e316230d2c1a482b504392abe55788ca961b07fc19b4b0b8aa612ea580c813055a206a560c2a904352af6638879909c615544094aaf97be1b045ee4aa39252406a54ec92b1c992a6e3288ca480432ba40104a9395ca)) (q (ReplayFast.packedGroup 6 0x346c46e422d9f2a109c7b6822d17162f845d283c50fd22f922ffc381117d0f163c388a117be2f645ee85cf0d7a0f146898a1f1ebe3d541cf88c2878b1e1c4508bdd17be2f6c3868bd90c9e173c35e8a2f149a18a4316875b0ebe0f148548f54878b16245ec8bdd0b9e2f7c35e899f1376288c5098f5f0c021a7428684cb218a263c50c85b4845b08b484989730bfe316c1e24a0da18e2e521e2d09b078a30bc61085cd214d0f162e783c50e1a30a45c98ae716ce2cac84e4973987630943868c308bff228484d8303084e35f42ff8b931842308c2e78a0c8bff0c0c21385cd0bfe1c345758b2f16d62e5461b81ff12e517fe1818427166631045778b6f172e42ac0ff89d10f0e267c52a8a23138617fc5f986010892131482850c78fd230d2251cb6d0032005400b8a46845b08b462d84a3182e311c5798b99166e30ec5d98c25186242861c483030b9a1af44588a8f151a2a5c6898a1f1bfa423e528862920ea1d6a251cc5b09462e446098c111756428460d44a3894630a45c98ae716ce2cac6108bad18460e240ff85cf211d128e2e683c5094642c65c387e9176d128e2e684a3214f2bac5978b6b172a30d484ec1ff0712423e45890a5151d128e18185cd0d7a128c5ce8787133e26ec5258a8d137a284c3af90630c5a1a741c28de489471fa485843c5972e30fc5d88389213908b66be83c5182e2bcc5cc8b3718762ecc6128c310d7a0c0c2e6822d1a26287450f86030c021a6c25380d10aba128c3148dfd14961d6c2c3908e8b1f13340068a0089471af4300855d0c0603442538b3715e6163c847422d8b9a0c0c35e8b73166e2bcc5178a4d0c5218b43ad875f0b12063c251899f137626745118a130c06180434d80d1092e143c2b084cd13fa25fc5048967191e03d42a0822d03ea09b40ee44a38d7a1d6c2c48b3715e6128c83a8a2313f61a7434d81430ab6423e3c9878f214d41d625186030c020344287856121910f1621383c51722304c6088bab0baa0c0c3c38a1f13a22fb42248bc319570e0c65443c59142109c1e28b9318422eb461185cf0606283635e90ab13a228345118a298f0e267a506c6010992300434588bf07020e7c6548bc4878b109c2e683c515d62cbc5b58b95175e30dc0ff830312e71e1c4cf889114aa288c4e185ff17e2180422484c5178e0e0c847822913b20d7a1e2c5cd1142109c65586bd20ea2e1c5678b130f0e0f146898a1d143e180c300869d061e0c44262813f191e25d406a43c5969e2c4c56786bd0b9a28bc52686290c5a1d6c3af8589031e431c5118a291a2e27ec34e869b027e050c24f855b13760c3c1de83c5127624fc63b8a0d12be150417381fd12e5431e30084c91752421e34588baa0eb1af42e688a1115e0c0c8588787143e26ec75f89d1149a345c3ad8589161e2b2c5a585cd0c0213242628b8f0d1622fc1c0839f19762e22655c5cd084e2ccc6208aef16de2e5c5d881ff060642ac4e88a2f0c521e1c4dd899d1122345c5098cab12a617fc5f9869b0892127c828cbc907060d7c114908e8bff1aec46d88df103a0fa43da85ff06793db683990751eda41444768ab31562360486390d1210e175486750879852421c5c950d1988e421c5cc50cf8fbe1e1c5c390cb8606287a863cb95186a421e8439062a0eb41cc5ef8bd917d22b5c58d8be1174a2f745ed86bd0c9e23b486385cf1566344c50e8df31eee3a8c34e84c501a603448654f6da0e63db460f8c17182630445d588ed0baa41d2866d0b715653db68398f6d184a30b46108bad11da173c83a50bd876222fa7b6c5cd217a30e46178c3115d62cbc5b58aed172a2db45d78c3711da193c0ff830315662ac48528bf1144e26e41c083830f122f1c61988a5215e22fc35d868b1eda180285ec5cd217a2bcc59b8c3b1766312c35e864f060623b45598ab1156e289c6f989b9143a29443008ea30c52128c34d875b0aba143c06890c8a17b1734866864f217a2ec2866d0cd0fbe2e1a866c8af219a23b462190b1174143362e69075a1562ac27cad0751f2a42364508906999f27ec6678e5910013e568398f9517be2f645f48ad716362d5c5f08ba517ba2f6c35e85cf0c9e431c6898a1d0c023a8c34e869b098a034c06890cb137a37f455b8a4b11da23a43af81910b220b2c8468144a19718b43c38195143e0514182893f1319431e5ec8bdf0c9e2f742e786bd16ae2c6c5178a4d156218a4316875b0ebe23b44748589031e0b2c4a489611436263c862869d1482289c7af86010a1a132c2da50c5831e02bc0b181448c5704fc0a08a2f149a1d6c3af81b70ab6161c0dc8de51322264c315848d092228244b3893d093e0fa4172854104de25ce4118972a1530e7c45e4f959f2a2e1c83bc7df17653e5618190732152307c60b8c13182230742ea8bed1f2a19341d888bf114a42ec5e14f959826175483b8f94a15f236c46f841519053e5660985d515ca2d945178ab10c5218b481684ed01de3e545e150a9860641cc8548af3166e2dcc61d8c4b184a30c435e85d50c9e42bc6898a1d143e1804751869d0d36127406881410aba431c86290c9899a27f43c98c8ea18f26f46fe8ab7149642b447650c58c5218b42c7850f0eb6292c68588ed205a430e2178f40a183260c4b550af956240b45e58dd517e942a618190732152173c8578ba120ee2e5c5c9864f0d7a) (ReplayFast.packedGroup 6 0xc0c87690fd0b9a193c5b650fd982630642ea90c8a1db43c483990ed21ed43ee81690f9979237545f950f78606304c61990f58b9a4322879c3b117e143b618190f120e6175486490ed1736302486f8bcd114a421a878c799106e236c46e87bf0afa43be0c38700a1db175418184f50c523afc4de8ab70f9223a2875d0eb182a194460250eb8c9e19545ff42cd99e623a2116c22720e608b41668bb9173e315c874d0a721cf2f4486fd02d085a0e0c11890dea1cb347c83842cd859a438e7b68bfca1c322ec44a86189edb1a0c6be42cda0e60b345d78f6d1759437e69290709edb17545d38b5115a21bf45da8dd5174632ae18490c8859b41cc18182cd185e308c2ea8bf316e22bc437e8b6da19230f2166d073059a2db2631c42d19510b363268d7d060636841668ab31a3e2e3481c8cab177d2db68398b6d1726318c5598f6d17dd43766d08bc49edb347c1818dd5178a10b46554b6d9eda2db45f84f47828e035c4bc898c96db2db457686fd18663ee45598a5f1e8d436621683609e8f2e5445790d91b0608c43f28bc71e8e436e1cc88c4a1b322bc27a8f471af93db618185d51eda2e345668b4d0dfa435e5cd90c98f1e214c50f8f95956223a27b6cf6d0f0a3e543c78f6c9f2b1f947ca50c790a221fa7cacf9517d62fdc27088370f7d3e567ca867f1af93e566048ae116c21bf27b6c5d5060622bc2fa8ebf143e267c4dd8a2f149a2ac44e18a130c5a23b4474894f1f2a07cc42988410f8e1f0427a84e10f323022116c22720e608b461b8c411772314c6158b9f18ae175418183890cae22c45478a8d143e342c863422d845a2e9c5688b511a9d08b61168c55185a3db461c50b189c2303a7b6c5d506062e841c48c430cae22c45478a1f0f1e3db2116c22d185236e63f18b9298c72da457488e917de1bf44298c26845b41cc858822d159a2d345c686fd0f1e2e6a116d07321621e141168ab31b02432461f8389116236e463150c99566360486483890cae22c286ac9af191e1e5413a50c997f21e3c84d50638bca136c25d422da0c628746c7822d21922bb45b68bf10dfa1e3c61950c9871233ec476842f086223a444590c716662dbc5788b7117e61bf461e87950f2e1fec42b86a312d6050c49f50c7871223a4445865711622a346fe90bb8faa18a2858c30321622e5c5ce8b950cae175475f8a1f15621f3c47450b18606418c50f85d5185e2bb45b68c350cae0e244588a8d1a1623a45f886fd10a630ca831cab10fc608b686388e8844f41cc3a583b7045a089c6248bb31896309461883030baa418c55989b917ea2bd45ba86fd213f1e3c622506395ea2dd44748bf50dfa28364298c44844f1d2c1db822d0bea41cc1138a0d186e31045dc8c5315fe30ac5cf8c570baa195c83181ff21752836506909f1851283685890730f0e432450650d3886243462178c90a1930c0c2ea899f151a432462a90631741432686490cf8fb62e72866c89b06f1432618185d5143e2ac4474899f151a418c863cbf910a6426a831c38920c543167028a8ca1772a3c5468a971b1e28746fe8d0b14a218a43168f9511d9426e57e8b7d0dfa3132113c5f520e6089c5748c2d18562e4c5738b69165630845d681ff06062fbc37e8c270f123ee455990131a3e26e42ee85db2176426c5e250bb9baa2fba113c5f5044e30e45758b2f15da2e545b68baf186e07fc1818bf10dfa30cc3c48fb91566404c68f89b90bae17644618bc7213710b41c1835f1e7e0cec11483ed01ae25044bd48c39baa2fc2113c5d5044e19344618bb918ae0c0c6d090bb17a1230e32685d511861e1c6d08bbb17460b3418490b4918719342ea88c317fa35f61d888c491870c0c6d090cd059b23b447488531af9089e2ea88c3044e109c84d8bb918ae0c0c166509b884e17548628bbb1b46426c55989b906122e8c7af8ba6a18b109c2ea83030f0e287c55888ed21571f7c5d050a7914a1a0c1cf88be844f17541138bbb1772426c8538da3156637cc4dc862d05fe0c240778ba3114a2c941bc50a796a22b442168ba3174e22941cc86fd176a3ee45598df3137218b417f80ef06f1426e5a88ad10f122ed437e8ba6893f050c64343bb9062236a113c227173e2d345668d4f1719089e18185d50776426c1138c57059b43346d14227860617544578787133e26ec50f89b91d7e292c4de8a1313a22ac44f3803d14321d6c3af862d0d3a1a6c47685890ab606dc0c78bfd129e04fc0a1849f1eda39641e383e907d61234247895b07020e641728967191e2f4c7f982270599426e18185d50bea1e1c4cf89bb143e292c4e189bd1562286431688ed2135427649d898101e918ae34190bc877707fc18185d5115e17d43c3899f1376287c4ce8ebf1496270c4de8a13156200f450c862d129e3e545fe909b143207fc2ea869d0d360eec79f8381070618aa84dcbfd115e253c0ff83030d861afc6ea8bd3070603c479f833b01ae0fac828c97912bd3e560cd8a19007a10bc474859512c2259c4bd89951f2a1a743af813f03713e5618186c30d7e256c1f5833d014e035a7b6cb05170a314437e8bfc9ebf22941cc8683117d35f62169039179a2b545aa86fc9433026c04b87629187310c6208af116e22ec41818bf30dfa30f43c48a1f1d7e2ac4461902d1791230e4528399117e19fc65146fda15e1bf437d83c59906)))) (q (q (q (ReplayFast.packedGroup 6 0x375487342a5876e0a945c2850f183d0a961528c589cef0b146bc4d739a362fb2230c8df11b611843594cd981523d1a62ccae516ca38fc5f643c5a15e1bb437783c496db320c46e42a586060edc2f186e911be236c15c850f00be2db47a982a518b239da287c6e911be236c15c85e31e8633642878837109601b40bc81830d6e186c67bc5a315212db637488df11b60ae41f483b700b62da4818841b1cae3a2409e8da316da0f22287c6e911be236c15c85e31e863364287818300da332435b8b25817a40ca287c2b90bc61ba47a186170c3619fc2bf84e700da12ac7a542a585720fa47a188a30cd23d4c30a88bf019e060c2bf8381083601b419c8e891ae5089e113850f054a2eec5c38bb919ee425c4518bab17622ebc35e85cf1d0e2ecc88090d106122c9445e510197622ebc3878fb9220223a2868cab3144e26e43008785097a21043df50979146193445f83b1174d3a1e45186bd0b9e1c3c5898acf1d0e0c245d1909711da0f045d3869d0732290445f8a270ce618042648ba8a12f0c4418786bd0b9e2acc5588ab7144e287452886010d361d6c26284cb0992161c647904b942a16d2743c8a30e1e2c4c5678e87205a2e8c8258ba69d0f1af42e79096854b0a94743911ca14b1f8c5cb4ef38b9e22c45478a8d1a26287468586010d3a1a6c47688e9028215742c890d09d0f381c1134b6d93d62ae2388c4bd0c090a96181850f044e0a945818b4717062e8462b8c1f1872173c35e8e0718aa0e2432e88b1151e2a5c6898d8f143a287c52886030c0242443c280d301a212745b687111d0e312c7798f3f07d233d462887971282323c4ca895b037215843b24ef3897a3bca743c1ff21492db624e869b0eb615742c3895b1412323c3cb8540854b143c1138e8716da0a92856c6d30d9e24f2848c38921130c0c8564b6d8fc63a1a152c2a51c0e314a152c2a516da1c3c7038c349d0707d40fd8e8296db40b45b68c35178e2fc4451904b873242225b6c8e910a223b42178431084e0c0c1db912b18362bf459f8b7b20962fe42e786bd1156040c1cb837906ea227418e831f008644bc32686752122302c5278a4d144e26e450e86010d3613243fd8c4716da3132897c6470c8a140c3a8808b048144ae451912a87d72fb4173cdd517850a9655b8a51156228745598303076e381c60d8afb167e2dec61a85cf0d7a1c3c4dc869d0d361e1409f8143028214d48978c47054a31345b6883711ba236c40c818705560b6c380828d0afa07843e242a5894e2ac450e8ab91cb21e5c29c853b0fee24ec647895b18ee0fac0fd82e7054944be25387890f1a24ec0068993142206e43b0855b0b0e1502896c5d10ba6323a895c677219f22fc6d083b12117437c5df50898cee22fa743c303173e2e445ca85cf0d7a1c3c8678b9d225623a44288e8717322db486b4e878e1e23b45c6842f0862109c32e85cf161e2b2c5a590891d0e422a895c65d15662adc5138d8114a2180c30088b10eb61d7c0678519070241e40db8b8f0cea44a60818134a19f2e3485ec8a30cee42f257cc5dd127d143e287822715f22e6451290ce98d722ac6354af98a1e089c3f18a252101143e2878af9223944962f0866b1dad2be657c850f224a1c3c5ca91278fc630d2892c50f2241448e3ca822f8bb6287a115c22f045631e257cc50f15f2448662a911f8fc62e8288ecb9722371f8c61f4af98a1e089c57c9119973e445e3f18c52a2232e1c67bc7e3176d2be657c8ab31b0233dc5ce8bf916fa2bf488891158fca302a888c5e109c2199c30a86fb1efe346c77dc84d11b91afe35f911299ef178477d864d1ec244142708cf70c2a3dfc42687c7056a2372882c7e320ad3bee45887e31e2e41ec5668d4e95f323a4428885310823bec43f888122220be457c8f732209444e2d9875a95f31e6457c8d4ea2232b741168bf6a21f06dc247510d83e61f02885c7c30f7e0adc10d5109908221fa883ce510b9144167bf8e511a36238a87bc10306f142b61f581fb066d143e5128226845b20dc1168f7f11b508b6426879911ba0ad415587c5102a206426d85a51c95089e83982270f4a08b42878c1d186e31045dc8b4316fe2bfc6158b9f18ae1af43278303211e23b48168431085e2f445fd8dd518a60e244588a9714a24242847c64f0b9a2acc55b8a271be6423c4dc50a197a237545fd450f8f4a41cc2878c5b215a31546218b03168e2e846168c1f187242845dd50ad8a1e316c83990f7182230a45c98b67165630845d68c230b9e1af41c488b1151e2a3454b8a1d1a16294434e88ed028242b287bc50f18b641cc87890f717562e1c5d88bb7175e2ed42e686bd1f722acc5588ab71be6360450e8a510c5a22c434e875f070e379287bd0730a1e43c487b83030baa43245cd87e31899440e1c488b09c07380c5465101976a21445b6c799106e204c46d88dd199243ba287d0730a1e310c6168c1f18722eec32786bd0b9a0c0c8788c510f1e3afc50f899f09da13d45268a23181e1d6c30085af097a1a2c294497d93ce290472c83c68a1f41cc2878c1118422eb42e7830321e24324613450f8f4a41cc8788b6d176a2eac5d88baf0b9a193c35e90ff15662ac455b8a271be6287452886030c0218a4316869b0d3a1d6c05384970a7204fc28784cd01aa25f450050ffa05a43f65d190ed9baa2e9a5b6d0f120e6) (ReplayFast.packedGroup 6 0x363c19d80d121123d2c67c8a9714a22a346858a95135a279447588ed0e361c6415f908b12ce31dc4ab8991137e256c4c590ad0372051c3b283cd0b6607540128099049d0afe15f82c50592093c1e681470fda26344ac8024a2c70de43239161863a0c7c27f8b34a2bf0b1464851558fbe45528aec68f005207fc0fa81fb22aa19744588a8f151a2a5c6c78d0b14a23d2c8ac915b21be45344738431085e41f2845c65d11622a3c689908aa2b72afc5848e39166d453632e88b1151a342c47687190e3623ac5478d8f1e96279468981f500520c0c8a681fb005242b442e8c76a2b32b1c0498e3916e545368a1914d0ba218048abc49d143d45364a0893f131e25ac0a3914ca2ab2bf45be8e39188d454e5a68acd173a454671c914f8fb62e628a6c2c50799437e32e88b1151e363c7a58a8d1a16344c47488eb0e361c64217908b92ce25ac63b895b215a130c8a1893e9d1334fc3478b8d1d12422c385871b0e321c545fc8b5d16b62c7c5f7865d0bd2453447387e921be22c45478d8f1e96279418188dd11b60fa435d83c9078e450c73b514d8cba22c45478d8f21123d2c54b8a5115b62c7c5ad88eb1f1210bc455896718ee26444ad90ad0372040c3b286450b6619d45f551438ba603444a644c38ba2130c30050c186c23fcc86080f6a2832f3c89ec8ab1dad43564298274a1173a244768431085e2fe45ad8b1f15b619744588a8f152e363c5288f4b211241f683e81b91322264c4b390ad1e4b36443ad4e89956636045fc8e878cba22c269fce871a7e0e041c18e8907020edc74683031d0e422c1c18f2511ba236c209914d1931422e1c1908b0e2a3b743ef90d49dbb2d5476e8b68a1ab45048a18da0a1170e0c1c088e91566404c6f9908b11be0fa4126833d019e455404e809f16aa04c409d8edd01de193489b8b68a11723a45598df3144e0e0c35d8a310fbe45046d0864d228617346ae908a9d1336ac5df4d3f9d0e34fc74490d5227a1c548ac8f258fbe3c9289ed14f227a3c928a7c8dd11b60fa42098a311e7e32644e18d0b205a45366ea8ad4a1ab3a1c69f83b7229e43543858715229a1f7c86f50d59d0e3a2486a913d10822fd289ec7df1d0d43561db88dd07d23cfc4e18d0b21a93a260f981ff1d123c948a84e899d1207fc1db913d0e161c548a790df2299453e02d805d1462106c46f50df9082437c61285e908c21bbc6d8514d90a20edc46e88db0dde106c1588880a27b0edc86ad0a920753a260ff80290606435474484310e36453a86acf2522b21c5486a4f25a1be3c9471f50df90822bd286acab31be6236c8ac86bb0c9e1734845c629007a423a744ce890e161c6438a90de9d1307fc5fa884103fe0c0c8a6908a9a7f3a1c86a87151d1234fc4758c7d22ae457269fcab320263cfc1f488df11ba28c489e8d3f1c7d3a2686a87151d0e07fc8ad88eb18fa45747449152a287450c71c867715d145768a58f88a2b73a1c86a87150e321c6c38583031562279486f8d3f1c7e28c45b488df0bd20fa4359813d1d120f2269fcae9114634fc720515991ba236c2098a31193244ae85e8ae8a1bf2acc8098f4b156227940fd81f500520c0c34790df085e2b745ae8b5b163e2fbc4b58c770bd2118489e88dd07d20ce406890e7227624fa86fd0df15ba2d745f7913d0bd2118286fcab320263d2c55889e51a3e0c0c34788dd07d20ce41e480d1028e26344c180f706c22fbc8a28bbea1ab3a1c18188e91566404c67c908921be01d486a8f3f07d2237c46e86bb146244f43ef908f228638e48958ae8a28742f461250d5886223a403c807500de2acc80990891e960c0c67c8ab714a22ac44f28d1f03fe07d48a7914311be0fa419c83c9078e03440c6819506c243543af864d1b422d548a050d58d9e17e44ad90d51371450e0ff88e91566347c5189142a2a3236c5189150a29f07fc5fa8841156227945598d1f060623748a683e9177e0f240ca8360a1bf3a1c86f842d229e455e74491558fbe454e6ea9140a2a3237446d8413193200cc3e38af4a29f23a4559901306062d7481c914f1e7e0fa446f913d11b9453e0ff8bf51082453658f8ab3202633e446d86bb211e452e5f791458cee368286fc68f1d0e23a45598ab113ca404c7a5830319f2437c1f48f3f06720f240ff81f501a2051c4c6898f131226440dc914b228a2c245188b75127e236c89d883716f1452e55b8a5106062d6c58f89470d9e1d7c847864d17de228c86750df9d0e237c46e8a310dde44f46ea8db121be2b528a4c3b11f9d451e50c90b30ebd45165598d1f03fe450e1258dd520e245065e58ad51c7144fe3398532a27b1bbc56e8db0a1532294854513b8ba21e544dc51398f420a0440a51378b9a18b2743cacd1d0d44d62e689b89e970c0c1f680d306710a9611382a51e964462899c1a7091d44c600c80150085440619c8165079143a6400855f1005439e4c589b104ea0f2c0548146a1a31e6441d87c49e973d2c8188c1aa12f06e43b050318fc62e427a5cf4b0dd2236c1db9031212e1fa442085e30dd23d0c5ba8e3ea12f178c3748f4316fa38fa818c6e911be236c15c85e31e862d7420d846102f2060c35b861b0b4620c45484b25882a346c664857f0d6e2c9430d4f4b8dd2178c7a18e87969a38fc5c642a5844e0a9460e8c571d0e1c545128c2a9d0f2e7c8748c1c98b3)) (q (ReplayFast.packedGroup 6 0x42f461185cd10ba23ac5598ab11372352c4f287851a8e23341e483c70db21b6c40e87f904ce09a44a38c3d191a263c40a8147103202942d28a85063a348c00b516396de2bbc18183ef10ba458c4755169a23a2e5c3479168a2d72acc55889b91a9627946a388cd078e1b6436d87f903b60a6c4b189b704e945a65998aef16de45ac5f9838322d145d61818aa5153e404c4dc89e307920f1c0ed87fd04ea014c0fd814701a20cf28b5c30307de26d42cb916395662ac48098d4b13ca3d2c8448d4707921b648bd898912b526d618183ef12c2259c4c789b51a8e233436c86db12b633fe844829b19fe270a4dac303154a2a7c80989e322f60f222ffc68f06060fbc3688d47154a2a7c80989e31a160f241e388eb11da368c162870b0e361c6483e91630c9a26d45a58b0f17262584451898f0bfe45ea4dacaa50d1e0fbc4da838322d62efc8b3ced717dd26d6162901306063cfc844833922f607d42fb898f137226d43fe8274a2c71b446a38a9f1a1623b438c871b11d60fbc18189e3078e0b141e48aa914a22a948098a271a961a3c6a9916522c62d2c587896118ee263c0a380d3067a180c0e88964a2c7289c47687190e361c2c47582c51b46404c1819167070645d48b18bbea2fb034c19e5175a2ca1a3c8be8ed716ce258463b898f22e93b5e45285e90cee3b5a8becb1f217a2caa8b3ca2722ca23b438d870b11d60b146d190130d1e0c0c79f8f4b211245ec0fa898d131e459c4da85e9114619dc13a82bf0c8a44ec0818b17127d41f638c871b0e161b446a38aa51b02404c513868f06060fbc8a08b4b161e2e744b38c770cba3a1c4d0898b22ca41e40a3907d00a6034c3d2833d22ef074410251418da2351c55290130bea1a3c1f791770c9a316c32e85e9167e2dec63b898b22f60e0c8a0517b86063d2c19c917981a2051a8bbc6d11a8e2a948098a2706060fbc6a990f907122cfc5bd8c77131645948bac14701a645ce19e860322e307d44b251658ba6034430150f98da2351c5528a271aa62aa45288a9f1a163604809830307de3a1c79f8f4b21120ce459f8b7b03ea034483b49bf83b210b44df916521f145a66ea8bc89adf1c946b74df98e4a37e46e05165885e10b421883ef0da2351c5528a9f1552289c8098df31a1629448b48b8922ca45b45878b4b115e3c948b7c96713b60e2a8b2cb8d085a2e245878acb169610bc21883031e7e3d2c19c80d122ca45b63268da0a2cb342c8b281f9040241da8b4d169215240e28b4c42d22d2193c8b5c64d21b945a63688d47154a289c1f78d53153e342c5548a511e4a2a946f99013144e10b4181916503fe1fac19e80d122d21c542e6862d143200e41645169a17a43743458c00a2cb459438a85cd0c5a1d6c314899f007241d28a5d0dd229640e286ed0bd21b9459e5958b6720ed45966ea9163a17a2f124dfc42f085a10c421388c7076e26fc5cb8b4b161e2e745c48b8d0da219746a38aa5153e2aa46c08d0b14a222c41c0858d22bb1c2c38a8b930bd222ac08186450cea456e3f08b8e937f26fc88d515987120c0c1f78a8f151a352c6c789e51a8e23348488f3f1e960ce42b581f501a217e44ad895f127e267c4c489af0f2a051c8aac275079526fe217842d0862109c46383b70da2351c54f8aa91a16294487e838107122cfc5bd8bf9179e26fc8a6858d8ebe23a43ad81b70b1a12342488967056226442118161037145363858715185217a445581030c8a19d488a50fd8da2351c5548a51153e342c5528d812026289c217842d0862109c18183ef076e3cfc7a5908919f20ce40fa80d11d0e2cfc5bd8bcf20ee422e5fc8397137d41de1138f258e323c92113c967211631da0ecc22703b241da592c6e911b6237c2f18b2508c141de5dc8b8720ee2d445688e39174d437e46f88dd109a3262861c42d21f9422e4ad84c312750a9638a913683b3089c0ec8c41054a2fca62cc7990b67214c61e42a596e22bc471f41d9844e0a942d981d918ad25962e885d31275255e3c283b9897a1f0a172c1e705190b2621890c283b32e7c0ec838918a60e0c85041d997f61a3c5cf81d918a642f4615871518b10afe4e88ab106c223b40778d3883b32fec32e88b1151e363c57f8b7f1686259479f8aff16fe19744588a8f1b1e42245a18965057e10bc2188a8d1a162a5c5288f4b05921c6463b90ad12ce256c4ab908b085a2f441cb8427152a26b4689830307d20ee450f848b03b20b941278601098e00924b2c65d11622a3c6c790891e962a5c5288a8d1a1607d48a690df086210bc47382c887731734615888b0cba22c45478d8f21123d2c54b8a51151a342c57f8b7f16860c0c15f8427086210b421783b905922f4438c83970206422c1ba822512c916ce15285b3044d454e41b8e898f321f022d9c5b31d1145462e68c2c9d132ff45c28b051c7d34fe3f68c0e8b6734fc2d98e89169a2b345ce915120f541f65cc870b0e2a2e4c2f488ab0206191433a87e7171d3a262d98d3f071245545fc49bf95fa17d43268c5b0cb617a4455810322c6302a2d9cd3f06061a3c744915322ba455432e88b1151e2a545468a971b1e26b46858a5119f23d2c844833b01a21fa48ac915b057e10c421782c90e32422c4b38c770016255c4c889bf12b642b40dc87650b66009404c822b049d0b2632e907c857f0c0c32e88b1151e) (ReplayFast.packedGroup 6 0xa743eb864d1ab22d6c86d8b529ab30a743eb8d5907de0c0c8098339019e1934216868f076e46146c990e7153e342c8a585e30c32368481c8b4921ba138432a9054a29736845e150e787de404c79f81f506060ce48448cf9085e10c46a38ff9119a1b54817894712b625ec4d7896701ae02b44dc918d079627ac55c8dc09b2710b438a914a9ab31a3c4f38aa5156635646a389c30eb210b46c9918915c5364e216918511d21a3c6e091868faf10b43eb8b5b1baa2d4a3ebcd930fad14de217843106060fbc38c88e712d631dc49f893d21ce14dc41287950ffd364e80983ef06060ce4216868f1b262aa4528918523221b5c0b5875f0e161c548c18683229546466c98aa914a22a7c68589e3202642241818cf9085e10c48c891938e323c946c886d521661d8a8c8c3ef20263cfc0fa8303067242244b08c7712f6439c06b80ad231f1e3c4dc4d9387de404c79f81f506060ce48448cf9085e10c46a38ff9119a1b54817895b127a251c4d7899312f606e406b8001015a259c4dc8719231a0f2c4f489eb14a22ae46c9518d8ff209d28c5c54b0b91461e217843112c231dc4c791868faf10b43eb9185963e2c9c7af8b168faf1a3c6ac89c3154a351c36a86bb07de23347fc8ab313ce10bc216843112ae461424e88e90fae461c8c4cadb1ebe2b4a8c3cd470daa0fbc4668ff908620c0c49e829b0796051c05b87c9133d1f5e3478ae317da1f5c85e8c10a30b10bc216843106060fbc38587190e2a31dc8c19185127a0a6c1e5813d1cad461656d90bd15cd460e5e18ed7182135665528d470daa1aec1f788cd1ff22acc4f3842f08620c0c67c8f3f21120ce46ac902f03ea256c0678b27079626bc7a9827516561fd4747429d853a3f563f18b7a853b0fbc181829d154a404c19c80cf163a2aa45288a9f1a16278c6c08df3085a3f543f1917ea30313843e3517f8c9a306c5e78bf9188e178c30c84e12016302c32a83971852040c09b517b92c231dc4bd90e701ae02b405489b90ffa0f2a7eac3ef06060ce421688b1179e3f5436b816b229a1d7a7eac8b118360fbc79f81f506060ce4844868f22f61aec36a8fd4a2f710b45e78b3f085e10c418183ef1e4a31dc8738fb922d31c2c38a8c29224b22ac892429d86060fbc6a38ff90d761b5472d829d202637cc6c08339019e3f5432687e322c7306c2f186169fab396c1818cf92112251c4bd83ef0672033c49e842f086222c460d8b3f0bc631dc38c86171f0f306c06b80ad014e19ac3168c289cb70c0c1f78b7b16c61fa42f18b731cb619343308c6716bd396e4588a8f1b1e0ce4067861b09c21fb45af4e4d8f32205456087c09ab32acc4f38d470daa3fe4217843106060fbc79f9089205e07d449e8963079631dc4db871904ea2574474429d853a0c0c38a8e4d1ab22bec67c86571a41393601e8039167e195c7c34d5995661c5430f8d470daa1aec1f788cd1ff210bc218868f0fae193462d86570caa178c6058c67188e20ac681c93d1b8231da633c4e10c2926b679f908903ea321a3ebc71513ce10bc218830312ae127449e90890536270c1e58dfd028e1e9e2ec80af0c590a766a386d50d763fe42178431053a30446148ae71656178c3f48c2518ce22c45478d8f211224f463b871909390a766a386bb085a109c1db85e90f4e0a7459f8b1f164e2c5c3f483970cd622ac0818b3706f20c7418f8e4d0c291e9e57d8ae315b62b4c3f4866b072e22ac0818af306f2340c28dc4db0c290a762f48ab313ce351c36a83ef119a3fe421784310d1e0c0c72d8fd50eb223a44ae829d07960a6c4b189b714ee09d441681db1ab22c7214ec8e9085e10c418183ef205e27244e189ad133e1e9c0fd829d1b8225ac4ac87d70a351e9e4b18a770f4e20b2817c30321120ce44a380a9131e051a7eac5e91a8e1aec216830307de3f54218842f1ff2255c2f48ab313ce0fbc466881d1a8e1b54213868f06060edc455810322c623a424e885112ba24f4844829b1056270c4a983cb133e2a640a387851162029460d8afd17f23134623866b224a0e5c40a902f2082079c1ba4e5b9a8e1b5435d83ef119a3fe4216830322d2396c7eacbcf178622c43358a8f1b1e3f5430b51699566279c6a386d507de23347fc842f08620c0c3ac88e912ba45a41e5829b12c6251c4db827522d7001c00585dea2d310bc21880b7028e263c6e089608a37093c28d80249cb7279c21784310606255c8b1849d127a0a6c72d83ca893b2acc5278993093a31da8b1c8ab085e10c43858719224a31dc60d893d2123348484849579566293c4c7898912c2264438c849d9b2206e43b142698d1e0c0c0ec83ef04d2310c5818b4717062e843688d47154a2a7c5548a271be6278c52885ff07060e2462a8bfd217a30b432785cd1eee3a8c8b289b9093a034c4ab83c9078e076c49f898d028e1c5c0c6875e92af193c4ab819f137f06443af49578c9e3a8c0698f77093a45942e6830312ae0b0c1e58147131a26244c1893f132203d43c681b90c5e41d43b24957887627dc4cb807d037211f22ffc6d11a8e2a946c09013144e0c0c1f78e871e7e2c7462a81f31896381c61685cd1eee255c4dc4269860607641f789bf0bfe2bbc5b7911d04d201e45f990bd18461734393916b11d909a688e8b9716e22dbc577868f06060fbc8b482bd22c60e0c5e48bf3114a))) (q (q (ReplayFast.packedGroup 6 0x251c4bc898f232630a4817864d0caa302c6338c4703fe0cf405480d6a3272df457e85e3224a364c3a0873d088a3d3a8c4c017150545a638a91010d06444e45f8da111462f12880d169179d327e6e985e30d1e0c0c1f78e5b0fae464c53bce5b06060fbc6a388cd0d761b5467f8a7711da2acc5588ab7202627945288cf906720f2406780a90c2e193450c917e94ef351c35d88af06060fbc38a9101129e29dc5a98b67114619a47a982bf019e327a53bc71b07de233467f8d470daa396c1818a77128e000401c8b17131e0d840a389d113ca0f22880c7150e16444c8809183a24a2d9a880c7150e16396c53b91251655396e18183ef22011f5e347830307de460c8c9868f06060fbc6a388cd0d761b5467f8e5b2312351c3eb875915f60ba61748ad2a3071a3c18183ef2306464e5528a9f2026278c6858339079223b4054871b1e8d46464bc80d6a3071a3c18183ef1a8e233435d86d519fe396c8c1918991da2acc558901313ca33e419c83c9128e02a44bd80d6a3071c2c38a87d72227449457347d79a8e1d643eb8a7711622cfa6e9ce4d1ba60e0c1f5502f8f4e035c0a3833d032a07d4318862d094224fa6e9c30307de374c5e1902f22033fe45528a9f2026278c880502f96c62b8c347830307de444c4768ab31562404c68f8d4b13ca0d846a383c9032a1b548175113964e2d8c571868f06061c5453b8c111a9617a44518677057d374e889864d114a374c5f64a778e321c6c18183ef1a8e233436a8cff127a258c63b8a77230623ac5598ab12026279481783c8a3070c0c1f78859058a0f1c41689e720262c7267fc30319fd444e5b18ae306060fbc88987151b462acc55890131be6352c84483391a8e3fe487386d522ff414406b5113982242f45f64e4d8fc6306a3ebc30307de2a3c5468d4b1b1e27946858d471ff20f2447686d50e3640ba02bc26903b210b402b8b89171a1f5c6ea8b9c9b2b2aa4528875e9ab31b5488947d7885a2e245668b91084e0edc6a083810fae2e442168b8921ba178c5c68b0f159a2d2c2178431084e231c1db847d154a2a7c5548df31a162944474858d0d761b5436b8d931726264e4c98d950b2a06e43188629132217644bf80f4932710bc216843112c225244ca8a1b03721d8c2da85150c6218a405982c888fb2e445c490dd0bc62c3c5668acb16960c0c1f78d471ff2233435d86d51ab223a45598ab7202637cc5288d93172611f44bb893d054245fa23ec981132631dc0dc847c9b2719ac6c94d59903a3fe45c490dd161e2b345658b4d169621444ae8b9b1ab22e4c24e893d105639345cc449d9302127463b8df30b2a45863188629016603d286ec70b0e2a44945c94d41885a2e242178431084e0b9e5c68b0f159a2b2c5a583b7072e0b9c3ebd0570cae2e4c45581031a8245841bc42e787de22c45478a8d152e352c6c78d0b14a2351c7fc88cd1e7e1b5415090dc80af09a40ec87d700ae460c17351878c9a23128c1c3810d0623128bfc33d01ae439e05385d90c59437649e919318ed0b9e5f6842d05cd11f63b1847d0b12176407a863080af076413487d707120e04217842d0862109c18183ef18362bf45be8b3f16f62f3c8b490dd21ce2a9454f8aa92026278c6858a5111d23f2c35d86e70dd6455402b806d1852015432a8c0b1b82252450d8d0303fe0cf48bdc16b0b6a1d82681cc1b188e45fc27080cf067a07cc868914a80af0e242168bcf183610bc21880571a053f2e32685e3179e2bf46c98c290caa302c6338c4703fe0cf406786169a0745a45bd8b3f16fa2bf457d86e70dd601b414a8d0280af015c1c48c1b085a2f3c8b488e920262dec59f842f08621a3c1818dc122c60cf40ff8fcaa2c725848bd897b000e035a7e5c3891f9645fa8aac85115fa4494455810306f2226c58c914b90a63132873c64d183610b45e791690bc62dec59f8afd15f610bc218842706060fbc6a38ff9119a1aec36a8d93185219546058c67188e07fc740882b127a251c4ad8c7712f626bc6e08ab31562404c4f2833d01ae001c0549154a1bb07641db82690fae0e2460d842d179e45a45fc8b7b167e2bec1c0842f0862109c18183ef118e255c8098df30c222a7c5548d0b14a2163435d86d50dae4372308c3810712306c4ab8df3202610b45e79169085e10c418183ef1a8e3fe435d86d521ce293452589e51a16184447450e787122dec59f8afb1836437682a8681181643744bb893d1f0e07ec19e50dd932631dc0dc85b10ec541561c491631f97033c126833c9b2722ac08183791a820dd418e831f0c2a12a40214611876e0fbc466881d1a8e1b5435d8ff91836255c6f99013085a2f3c8b48bf916f62cfc5be8afd15f610bc2188427060621444ae8c4d1ab230a47e58c471b261e6434088151026402c1338ac10aa20f2c3e2813d0c22395c3a981b1037e04c27e5c1ff10560cf449e894718ee25ec2ca80d7014e18c26c9cc1b0bc62df457e8c4722c61e647e580e701ba185440a8a8309c60a040364d59a24a22ac08187410e7a0de41ba889b063a205416b913092af10b45e791690bc62dec59f8b7d15f610bc21884270d1e0c0c1f783b713ce2a945598f85093a351c46688e912ae1aec36a881d10a2257449e8c4d053620ac1e58c47027a051c3cc8fcb1cae1adc05288150b462a0c0f3828706ea03fc00b47d7885a) (ReplayFast.packedGroup 6 0x2b345a583810b1a193432b8b2917252cd638788e90702173c34d858d0b2219748b74a4584d2015c0ec8383071229145a48c2f179230fc8538693182a23b43638b349b57352c6a34b499c9a2f1c61a90e30d26156c71a4b359396351a522c26907120e0c02b81d9148a30bc5e48c3f214e1a4c60a86c71a8e2a7c68590fa948b09a41c483830702015c0ec8a450bea45a459a918521c61b048c38d471552294454f8d0b085e10c421388c7076e28646d5858d20712cd6134838107060e240ec8057148a45a42178431084e0c0c1db88c7186a41ac57d8afd167e2dec5e78bf91a8e2a9454f8aa913f6342c52888e90b1a19345948c290baa26e434d869d0b22129c0a18c770f2624ea594c5e11156040c1ba8379063a0c7c8978b34948b10bc2188427076e231c1f5855b1a8e2a9454f8aa913f6342c5288b290e1e23a45a48b63164e2f0c5228bec96931c3c51384310606173c4dc869b0d3a16443fd84a7027e283c326864f2225283e300875f0eb615845074b29965e2dac5e38bf10d2629168b6858c8d274514839455b8da23f921f5c42f08620c0c60d8c3520d62cfc5bd85cf0e1e351c5528a9f155226e44fd8d0b14a21a6c34e88e90b221fec253813f1292258450889950a8206e42ad876084d3015c18181d907de0fac5cb8b4b15962c3c5ca86c10e1e39346a38427086210b42178aa5153e2e248098d8113f6342c79f833911d20b9c5ce8269214e2e42134c5cf01a226e434d81d304d10b9e5cb8e8705ce2e421f5c057060607641f783eb185e291459489c312a6278c6858aab079223b43498d469653291488d8b29182a0c0c1f78f3f21120ce40fa80cf16922a7c68588ed144a41ca5a4cc2f16de2bbc599830307de0edc5578d470ad61aec366895f1ea641cc61188ed0baa2acc55889b913ca0f240a18791127d2ca661786c71a8e2a7c68588ed1c0e41ca461ca8f151a279468583c90d2623b21f5c05703b2230c72687e3186a0fac7268b29153e342c6d18e0718412ca63418e4d0bea29dc44a90f3117d230e2168b291692254c5558d470d82230c5e34b4987d62ca4217842d08620c0c1f7833921f21b043878d471552294454f8d0b019e17d446383b7230a05ac3268da1219e40ec5a48895076241da0b5ca191e4a1d7c4b3816b212943e621690e3a14e2f1a594c42f085a10c421383eb06060fbc46383b7224e1b046a38aa5153e2aa480989fb1a16294419c8b1d019e1f8c5948c46a163178430c4b2997f22f3c5bd8b3f0e1e23a442883970b1a193483b88990b96225444e85e70bca1a6c4dc8b290a6a1fec40d8c4ca0ef185c30c857d09c21c1480581810275416e1cb89b5820622ac1bc43eb86060fbc1f58e4d15d62cbc5b58c130da2351c54f89e31a160f1c47588ed0b2e0b1438d89b49c9b1b043878e359a8e272c47645378da2351c5528a9f1b02342c7438e3511d90fae2168d3f07d610bc216843106060fbc3688d47154a2a7c5548a27202627ec6858a5119f23cfc7a59089067207d406885370e1e173c474869b137216443fd84a71c9a00362a08a1100b22c1c0064e4d80a2156c2ae875b0ec23ddc32d81b91322259c58b8b2b16460e7c72f453781a21b446a38aa914a22a7c68589e3154e29bc5528a27085e10b42188b2f16d62f1c29b9077114a19348674d3f9c9a10bc218830307de1b4487c8d470cba2a9454f8c3515f62cfc5bd901313f6342c38785cf1e7e0ce4474869b137207d406882698b22129c63c405784d2015c5d08c1f1a7e3d7e1c1838917a6429c62a4e7f832a02bc0a34d3f84d2015c6218d3f03b135e65d086830c3236842708bd320162ff41d8813701de39fa69fcc1f1742178c5568c5521c6307a67fc7e5181d327e3418616955b307c18183ef0fd2312c5568aa52026360419c88b1019e193433090b10c312ab63f48c4b183e351c35d8aad12a62a64458864d0cc2319c6074aad87de307c3f48c4b06060ce4067861b09c234fa02bc2690d1e076402b8b97182a2914556838307122f2461f8f5f17e52ab65b78aef16660c0c1f78aad154a2a7c80989e31a160ce41e488eb11da165c0b280a910ba06646bc4aad86060fbc6a388cd0ad633fc36e816902e20f2419c901313cd29165f9842d17921f8c6ea8c3e8dbb1b744a38a4480af09a4347830303b20fbc02b8c9f17222d2c565905b155a23b45598ab12026352c4f28d471ff223341e483c70daa0a6c8afc95f12f226948af5195802e29928afc29b232a035c19e81d122bd465600380a9067a457e3d98204955b0e0438a8b9321ba2ab45ce50dda1ba41e282dcacb16960c0c1f78e5b20b623b45598ab12026352c4f28f3f0672351c1e483c7052e074405486d512be258c4a389a5136e263c10281471d0201e413a505b9cb62c3c5a5830307de1c6c38c905b154a2a7c80989e31a160ce41e483c711d602a473b505b8e2a2e4c38c871b1cb62c3c5658b4b07de351c46686d50eb2374c4588a251739374e1818a8f151a363c4f28d0b1e7e0f1c47582a122bd327e18183ef1ba6327c1c08383071245a44768ab31562404c6f989e507920f1c6a58267027a178c18183ef1a8e3fe446686bb0daa0a6c8178683117e368430b86151126225c451905b019e037472b86b7067a2a242d181f30ea607c40458244a05f178c3478bcf15f62cfc5bd8bf912be)) (q (ReplayFast.packedGroup 6 0x352c6a386bb232630a461f86d507de23347fc8ab32026178c2fa8b7b15f60c0c308864d0caa302c6338c4703fe1e1c415833d143e257c056919088fb1a3c0298b9d04d2015c4638935053a0e0c61f91010bea2f3c1c08b7b167e0fbc18188ed11d2109c218842f08fa351c5528a9f1552404c4f18a5103f63f2c37386eb22aa3f8461482950caa302c68181ff067a37044b39163142a01548bd41fb91da10bc21888e916f62cfc181816b1e4a1d7c19e8b2112ce07d40fd89b1132206e40b190d5079511f60298b9d04d2015c4638935053a0e0c61f910111da109c5e7838107de0c0c35d86d50dae464c614847d0c9a1954605849d154a404c7e5449d8bc6319c6238b7b167e2bec466882b127a3704590447d80a6015c13488c7126a2e7414e8383179e0e0435d9193185230fc36b86d5220223b4217843111d217d45bd8b3f15f60fbc1818957093a404c6f98977127a07ec19e8f8720a90a7661f8b9d07de0c0c23e829d183614dc3688d47153e278c68583c9078e23ac3ac88ec88fb2dec59f8afb187e2e741f788c706061f5c61a906b0e1e39346a38431085a10bc5528a9f15522f3c80989fb1a16294466f8339163a23a40fa80cf188e05ac1cb864d20ee172c4cf869b0d3a129c2c8814305cf24ec5904053a23a09a41f7830305ce0e245a58b0f08fa2e44368865d1a8e2a9454f8aa92026278c6858a5100a61c3c5ca8f6d11d60f241e38759858a41f223ec2e707122c3c5668b4b20f20e0413483ef076e437423e8b950d8239346a38427154a2a7c5548b292026278c6858a511726195c029447d8bea0e245658b4b070a41e41c083ef06061d645598ab12026352c4f28d471ff2233436a847d166a0f248af83c688fb351c35d85e30bea2b342138431085e364c830847c8eb3178c1c490dd161e2b345a68b4b070a41e41c083ef11da23a421388510eb2351c5528a9f1552404c4f18a5100a6195c5c988ab020644946c983790dd61a9c429889b208e2e6a029c8ed085e10c41818f250eb61d7c0b58b2112ce0cf44d18991142a06e4029805502c616d41e587e722ed1d66476842f0862109c47485e30bea2c3c5668b4b0d761b5436b8d931726195c23e8aa5155237cc528899285cf09a41f78d3f05ce2acc55890131b02352c66f88b1119a07cc3d9881d0fc62e4482b918117310b9e13487e30eb22e54360870f1c9a351c8168427086210bc5528b891b020b9a3accd3f17222c3c5658b4b0bc635046d188eb11da165c5c9870b0e36374c458864d0eb244f46a38b89154a1f448724dd39cb60fbc5478d4b1a8e233436a8dd29a7f1b447438d4d1a8d0a7669f90fd05391f5e2fa829d1cb617d414e87d6a1db1f14871cac110313b362f8831f113d373e4558ecc8d871b0c6e750d9989a1e2462350cf863a430e3d0889e9b9f04fc34e426980ae09a484b80570fc6373a856c1ad0d6d2ca63358b28a14f06e44b08994a10b421445850978fc62e7a84acbef224a40e27f2c3031fc9424642488e0a1172efc8928bee9c2722ac0818e13227939de181833907920f1c06881991ced421654b8a5114313fae41b88e09fcb0fb47f54299879a0f2414c82c5215a31da7b6c42d22ba2e227afc4b10b42141271ac8370f89373e4948b8c9af31fb45ff4cbd8bd244f25a4c65d21152abe1c488b1197a3d2a522c389212109a6629892917f107664948b1e80af015c0ec8bbb04d22eac5578a44966b0fc4466829b078d2c86218842f18ed2abe7b68ba6955b0c2486c4a4580ae4442507c8ed085e10c446788cb0eb63c941f885651921161e3f08ba884d32d3c5678bb1170e0edc3688269175e1c3c2e787e3176e283c5598ab1156e352c50e8a51155e233c34e869b0546157c1f98141077a01644a389b91422265425387f70a82161c84b4a0f975e2ec438790fe8b1b2a9454f89fb0d3a1a6c0a183c10b2242144dc42698d262edc134838117621b445a78acf141e2e8c2c68ab315622adc5138df31a96294446788cb07e20fcc6c48bad0e2a193c2e68f770c5a1d7c2b480f3216516365c38bb10d26283c5d1842d06122edc3688da311d623b45d6870b0bd2228c33b864501de16345528d1f04620d9a2c6c8cf11960fc41f9858c941f43b45db46938fc62e1a15fc56f0b9109a65d88b870fc62edc8618269153e352c6858da311da2eb438588a30bd23b5c33b8ba306120afa134cbb1170e1f8c1348bb68bff2d4400a8019002e29d22c6cbb10e2a2eb445185e90e321c6c40e8b4f16262b3c428885d18ee24f4414882517662ed43cc8b21113d09a65d383b104d219343278dcf175909a636888cf07e60fc446590c3169e2b3c1348bad0e2a17346d18ab3156e289c6f98a511eee18b43af8569128e26540c781b884d342f45d3405783b2015c1348ba10b1a307c7af8ba10b1a307c8298d47154a360468f901318860c0c1f78339163a033c62585ff18aa35e444a862b17f917fe60f8aad1162178432b8c2c8b1b414c6a38aa914a22a7c4fd8aa5144e30e45a38b0318860c0c2ff85cf07060e244dc8bd318aa1a4c34d869d027e050c0a0916d094e1d7c3ad81b90b0e26445078797191d09a602b83b703b2231c1348a45172e2d2c5878b950d8239346a38427086210b42178a9f15522e245c689fb1a16294459a8b910b1a429c5ce458d971a2e5c5ca870f161e) (ReplayFast.packedGroup 6 0x1aec811411189c2319c30e8895113a049c08883788787207443f42e7a2822f3a164c02f00661872113c5bf1c4907d6216805703ea24b485082e7044e24b41818d73078619ec3378b6515ca2fb46088e3f215e0b221e1c92d085a44bc8b883c3125a03046a74227885a0c0c11382e78d1224b417383c39b4240e2173c92d018210b418190db15aa2c5c5698b531c7e44447d48bcd0b9e1e3c42990c9133e26e4390871f138629045368b21222642247a5893d0d8a14e487483c30d41089e49682270cf619bc5b28ae517da304471f91110593304c4bf8c18844f24b4060912f1caa45c20fac42d0606015c8c3864d222e0fa41138b4316fe2bfc5e88bfb18a60e248818a8f151a363c6fe8337067207d40679185183a0344343867103960e5c8058c0d185604c42e680ef226e18bc39284ef05cd089e181822717f229148408c1b16fa2bf44938e3921f230d462685cf0ce20b246144a4596fa2bf44938303076e199484d8b25185230d44bfc5d505931c7c8644227924e0fa4326842d08620c0c1c49103148a1fa45478a8d1b1e37f467c8337067207d48cd8aaf01a2089c5fa8b3715ea2dcc5ba84131a361a1c33881cb1efa15642e28c07184a1dfc4ad870b12fd089e1c4830307d219348818a8f1b1e0ce48cd80d1151a37f4216822716b62c7c343867117d62fbc2e684f51bf20b24317422790820e2418183e922062a3c6c7833901a22abc19b81f519f2344c5228927085e10c420988db0d761b8c7538f7d157e2b1c5768ef30e42089a8cdc7e9233619f460b519b9ae6249c8ccc84111b5464e39088e89ae71bcc37b86e31d4e2b946b95117a326445a8c2c6792309464e21684270fc6464c5fc51978e3e30928c3c42d084e015c3f18afd16fa314c5fc89272326346c37b9186a3272f3c4939140806f072c1cb84910562108c0c381830f0604ec2e38036a32317143c1518d8b9e1a728c3c5c5204546163f68c0ca2fb0be4442517b8ca644da8bcc1d1052e09d28bbc33d22f20f2a8bac1d3040945ce32985cd0c5a37744584ee983e63ba27d4cbf11f522f1a8b8cbed1f522f0a8b7c79113713ea645283991f5144a60e59128a2db1aec6a350958b9a03442fd9094a2d32a7c4fd869a955727ac5555129872e44a28b3cd171375458e3c489b8a2bf072c3be515d8b9a2e42889c3810706444a4b8c5e30dbe185a394c9710e51455685a88eaa29b1be446f5111a15e1be488851458e6e1ccc8984d55909635528a0c1cb21ff0e5c24650f9a1f21e6441b803100661f12060c0c121fd44be017803315ca1bcc30e40c1813e028c0608782a23b178430b511b839619c449b5111a15e2db42098f7c8173173c18180d1028602e287fc09f01461e0287ec03d007218ba87dc05914350fb618183ed22f943e667a8415153943ce1f4848ca0ef19e436f85e318cd015e02b905520ee24bc5d350e58fca2ea286ec6d721ab0fcc46750ad8542233284ac0f50c590a6632e830906c243042e980a7015e0a644a6508b895641f62b884e6a0ef444482ac05700a6415276fcedf0ec141863ce820f0f81415e1d88bfca0ab2e8482a8bfc9b2b36546a350558fc624bc62a502f8b9a39927f0c7850f813f2e1818dd29f0f04f41e54f6d8f2a24fa76bc4ef1a0525fe4bf8c8f09de458272dc5e10cce18526e9c78f133d336605380f68eb319ac30b405380ae014c1f5892f17e5076e0ed918c87d70fac0298057125e2e321f5c3eb07de014c18180570eb23364726892f17da1b446a38aa5153e347c4f18d0b079223b46d1859711d606643858e5b16b6374a72dc03900762cbc59583671dae2c5a6e9c303153e278c1e382c507922a948098b2900fa258463b89b7131e45d42e98965028e07d48be4c7398e6351a66cc3ef060610c4217892f17da40e456d8b5b163e1b446a38aa5153e2aa451390131a16294466c8f25164245cc0b5870b0e1e1c548b38bf099b30e7c4528dbc94ef31cc19c475987d60fbc02983030bea1d646e9870b0e1e1c6c38a90951bae3db472d8a77154a2a7c80989e3067233641e44f6d8706422a6ebc5e10bc641ca6e9c5f51ba639344768ab11a962fc434185e314ee0e041c18dd7177d374e2c690389a83138430c4d038bae18a25a4c3b111812ca60138029067928566a38edf0eb5268e09b813902fa07324c9c0ef226d255e2e686288ff70e7c3ebc8a51f7d1d66029892f00ad18464fd8a4a8b1b1a0c23ec8a51ddd0fae02b8053124224bc5fd429d8cfe319a134c5a10aad07ee85686b080a7015c13488c7126a014c5ce8c3f053a0e0c5e781fb183611f461a83eb1c9911f661f86d11a8e2aa45288a9f1a16278c5529013144e0fbc181847d11da23ac1e483c70b2e1c2c38d82c5228111f65bd8b3f15f630fc18183b7084e10c4217914d169205ac792833d0c0645c459041fb80a62e741348057118e24d414e8383179e0e045bd8b3f15fa2bec61f83ef06060edc880847d186a41ac7268d47084e10c42178aa5153e2aa4594901313c627ec6858a51185223a40fd85d50caa267c34d858d18161e143fd8c47189a14de270849d905e1efa23ec053173a09a402b88c7126a0a741c18c3f220217d41c083ef060611f45598ab1202637cc6a589e51a8e3fe435d86d5093a2cd481783c8893b014c02b8269118e24d45ce829d07062f3c1c0847d1562))))) (q (q (q (q (ReplayFast.packedGroup 6 0x109c221844b089a0a34048897d15a20d2c234834c92fb003c00980110e86291c3a38ae90baa1ce459e85a315b20c2438583ef12fa29f482288170f0a20744dc8ec692fb0c245638abf0046463c4be4f73870a34fa5a0c4990a7d182e48e800f0022004c3c6860b16822a0a3e9c3a30695182e4508919120917ce0db8d9488e71e3456a891308e640a457e8fb323aa003c3c68f73203e2b54239902915fa00448e791c7159a0e0401680310896091c23b825a88e71e348ea8f73001e407c489801300223fb454187d3112a2414225844d01221d0c2f9802f005a475c46f860b026e11cc09951d7805e00b4236846902613fb6489806100ca2284482844b089a02443a187390c56473c380846d11bd3dce48988a71fd91f4e56a891323aa1e343e9842716833dcc48247d38022003c00991c914ea0c04489870b064a3dcc44f89050f0a112c22680910e8e1d0c39c8ae9148e2d042ea88911d7e27643e9835ea3ab1e34008800f002647544508f731505475648e8902a39b22544814f438c9e44aa793c7570026004400791cd1e862a4c5528f271ec126fe38b89bea3a303cc3164f4395e2004c008800f1a7e351c54986bb167a178c7a149ef928e27bc1fc478d80260044007878d23a22a0c045802d0062091c3f18acd05f6097a7b9c8931ee5474e39d8906a3a311344508919120e06c40d391cf805e00b41d88130a39b0c94017803120523a1c69f8a8f15a2352c759834ca397267c54651c9864a00bc0188411069940a61928381070a40a28e3c32507020e0c814d02915a13fbe2188feea38b00bc01681cb0d0e04ca8e1c6531d45158e2b085631d5947060b9816f1d4546fe44b889d236d46f633a8644a3770fbc7cc51b9847a11141ba51b78ce219128dac4331fe623aa8d9c289102946c60098011001e1aec3688f43152546be3268132864b004c008800f064a2a0c44d8f739ee61f6c57a47ad9a96232c6898a1f0f5a18028d0c02d006246828d6c5c70a65469e0d981ad07c5469639c8cbea3430bec132478d90ce2194048478b8f161e346474d5f912e227439a8d5e9fdb24143a4874708960242192c89b1ee62bd419288970026004400791a10ce63fb446051a1864a225c0098011001e19dc8d288c0864b0c9444b8689117624b41924fed87661f7c5324e958d0a22ea680c689117522fe09d813703460732192c8bf001e00440098325150e225c49088bc917f003c0088013064a2a1c4908897117d0f4e54d8af4864b0c940308065118e22743848f610cfe2b841e987dd15e92cc65268d4b11950c960098011001e0c945458399112e33ba4c9c4cb098a321a45fc8bb023e04bc8d34325864a2b721e9c89b1ee50c964978897064a350c56843cf933e2a7a192caf1113a3d0c572800f0022004c6808a8716620fa456a8ae9064e0c941e983cf117e2c141d88e94917f1b443278715119e2a946f98993117d3a5644e8897005e00b40098065001e241c482901f0b5604c40df80910e9a21ac74a4b31912e00bc01680130022003c5988a75064a3fb45828443120e241480f85ab076204c424581bf05aa0242598c3a516613fb65748ad50022003c1938325076222fc08681a30882123245fc7150da2193c2e68897158e2afc017802d00460ec445f81310d1606dc570875f149e29345258a271be6352c68586010c52233c4658ff91b463fc426384f305463fb2680cd0115ba24948d088de9a03340456e51ab836e1d7a8d4c5a30d6d469e017802d00260044007813302621a2c8d2c3b32347390453251a18022003c20884010649467e282864aa33b069c0e6519b8e2a40ea88ec665223920e641d883900d9461e118879106c603c449f5185875645c60748348a2b301a4033884ea28312cc2cd850aa22f13dc27c8c78a227105c20c806c99bb237446d8417083233726fdc8dd11b61f040c38dfaa22326e455288cca1f320bc43f50e98b8e14c286dc4a90a15431e2e38782a15f17544dc50a1912e0f841f382ab0849426e1f082ab07cd422616081d504e5420649c83e505b23ff2821c88d066d3ea622983de9de715740234e4996e2005c00a8a849c4b0fd441588cc9af31e341828a1e9ae70e4c1bb4b25807a24f45924d5f9c92190268ac3391a2a180a66dc3a31bbd2ca648f8ffa964b164c0cf8c7695db24bc6ea47ed8c2e18640c38d5e89df417466d42e7809214ba0fac89b208500de0fa805705ce00dc32683b7118e1074499842d084e13bc57e8b7d179e1a1c338867d03960e5c8058c1b09220ac41798423030e060c09880ef01fe03ec3f68a9f1a8e1b1c61a8a450b7e1cb46764a45802e006402047ed983630a42e68c0b1bfa3c12277c64d07de10bc218830322062a3c6a58d8f1a8e2ca427786c70d0e1fb45af8b2322b113be343867d1af100de02b83b703ea231c173841d126610b421380c1006e1fa4522403789de015c1db81f5118e0b9c20e8933018210b42138037179513be02b83b703ea231c173841d12660304216842709de291601b8bce89df015c1db81f5118e0b9c20e8933085a109c277900b0fda29145e044ef80ae0edc463841d1266171c2778a9f1a16072c3c18781030e1c2c21188e9108a431a557c1cb027529161cb81cb092204ec1588183084525fe3908dc085cf10b421380570fc62fe449982e689df015c49985c71a8e) (ReplayFast.packedGroup 6 0x35643ad875f0b6205b464851d5889a241a8e7c44b120947265aa8017002a006454451c79252471617d888894e327ac53851b18b8e24cc3c151a980b229e441651418bc646a472b47d386021f4a681c533228214ba66ec4971a05003e0078cdc89df003c2775113801e444a8a2c00f228929160078a449aab003c6aa4839801e20e25b6c00f16d91bf600786fc9bf7003c6fd47ed801e1fb2230c00f08c1437e00790de9b27003c6c943c5801e0f12898c00f22614136007904c845b003c1165049801e4122832c00f20c9021e0078086a04f003c8135047801e411a58cc00f1631021600780848083003c0204089801e0222021c00f008541060079040808b003c0225067801e419a352c00f0d492a8e0078aa29eff003c7bf4dc7801e371a7bec00f1ef93e460078f90a003003c8004e55801e3952723c00f1c8d36c60078db09a9f003c6a74e39801e38e254ec00f1539346e0078d1a9c7f003c71f4c99801e326266bc00f19ad01b6007806c9927003c6494c83801e320a64bc00f192d46b60c3817b07c5468e2bf84e6a3431c7c474512f8d021852895c6810265438632a8e64a18b15c42aa50c182f20572858c6f320ab249c46d505185520a32814c4110302237a7f6c7e914cd3cc61d08f309ec31f6c5334f438e2a1d6a0fec91111b507de0fe81f7190d3c9e007804300820bfc18083031512294c4548f389e430e541ba4ec780220de2594c449165131ce6398cde9cef243c4824e4190e21dfa71ac4f50baa1c3431447258e4a3702164c2c90481388e0e1849085930b7c1644afd8baa2bf2582c85311d52bf638f862c95e3214440a4ae9836e3f22572c71f11d92b862ea870d0c592b763688eac95ab17343174ad18f221e4c49f4acd8d6216ac40948c390d21d0c48541938322064c4764023872e3e9a009c1030ce23632008c2dd0481003e0078afd00462bb456e400f8026004400788c314c92afe48e8abe9187004c008800f11862a2a55fc4491209296e3cc8e348b171d942c585b4922f1b1c4674729a0a20352305c5cf0d8e180a011c02315b913ce3688d4688e719ac85843d385120f9a192c90f120d0b2616b881482d70a2440d40a785c21192048c28908aa0f9a032c689122e3c82031c72509e618a2030c1a3021900ce262893e806323b42cb8728805f0b6c1f3402395a22bf41928091001e00440098023150e2b4457e892500c62c143058af1124a00440078013005e00844518673006100be200892507621a0c3458ae507a62b82011c011001e004c5688afd118e008c54980a70d060184019802f00ca186416485e30e09029e019802f0cf624c4870402395a22bf40118013001e00440538b3d14f5029e326865b014e2bc2018cd51234500b644988ba80472b34008800f002600c40488ad115fa3e7453a8063160a2b541808abf00460c9457886d1005a1a2c33b8ae115d2173438a908f1fe2368c21984731446292c0b58602805b2b4457e83b1001e00bc0168137027606fc52d810c967b0ec43458af5925e2312566cad1159a2bf256cca7711992b363ef8acd075e4682568c0130022003c4618a658fc62992564c6bb119d2b1e42b8966955f10d41b0819d11d9291e4588ddd0c5d188616f82468a1f178c30d43eb8e1e23b434e8427027a0f8214cc9291c45024656a806315b202442878b05002600440078a83150e472453a838507d60a6457881cb005e00b431089d9153225f4010867102760eb45328033005a46b4720497d8ca622c2461c3ad234118860e58011001e004c8e48a75070a10b4184802f005a0d840778131238a0eb48d14299885a2b1c55f80230cba22c45478a8d13ca342c4e78da31fde23ac2cb829887d700440078013239229d41c28b05085a0c24017802d1526188457883eb075a230c1b080ef026e193433588b1218a2ba2461cb051a3e27645598a99116240b43268dd71ec11886007801300222a4c33e912e8a1f018c5828ad5001e00440098091150e0c94578850f0e1e249456c830922560ec430585d50c9a1a2c461450f801e00440098091150e249456a8063160a0c945788ac9148e143c5728f4315b20c24310912b07621a2c38a85cd11872b8445e80330062224c3e18af509ea1f4e3c38ebe87a71c54019803111be1aec45e88930f860f4a310c011001e004c0488a87124a182e017802d001e0ec485e813b026e06fc08644739bfa3992192c689014f0ec4305409195b20c9456a8063014e024456840a78eae2c142168309158e2afc00980110046003c1f784730f1a2a0c3e980a70672270c8098d0b139e278c55288eb205a165c1b08ff307922cd46a388cd033a259c2b5816912b5029e1f7842d06122b1c55f88c31a8e394c5528a9f1a3e342c4f18361205a165c1e480a7032a188486048c38c9a004c008800f0d7617ec1648a928fa70fbc2168309158e2afc0118f9911622a3c5468d4b1b1e27946858d47166a23ac816859711863f942b58e770db91e3634489311af9182e017802d155d11ce017802d07020e1457e8689155d0c960318b0515b22b5421680130022003c578809114ea393482a8a47064a351c54f8d0b1b4600842f4847315fa0ebc6f74473a0523c9a192c0130022003c36891b10bc62a4a048c325005e00c43e9406395aa0c94031802f0026004400780310f1a47542398a870c16)) (q (ReplayFast.packedGroup 6 0x2dd43f187e516fa35fc5b04d7d925e35f2315c8a1123218aa90fc3b31181487633b810ca4370ec445e521983c2087290bc1031b5d48563408616a4230a2c40a4d098bd23422906c0a1013e017402d92110925482611d83769d6b006c0764e8b874e1a040748c6c9ceb217c48e8443120938f671e8e751d163ad45c24e3d9d162e1473a89151d162e143d280a30142221c42f8e3ca1f70c041b14fc3943a1a6a745ce8b1ce93cd6050809f072a10f42444dff8142027c040807f092237fc2494e8b9d163cd45b28b5d125e362c7e14f3596ba43ec5c089250142027c79a8e8d8926100474650fba1f62d740608b710da224bc9048f35875e3cd2904c0a1013e1244249842707d247ee77188eaa1f72d7405180a110a224bc44350bf8da2232a7eec7150b9a1b443148fdd11953eb62b585650ec935ce1898d72854b193c1524f37956637cc89b4f358fbe2d32798c2631e62091a51fc5f10bde28fa798c0a1013a09940ef82629e3f099413181df04413aee75d88c094b322ac52c4f1d8baa1c7c7324eff80360572735c8ed033618b2060ce6b16ba24cc0604ec58db6233a75ec6d9098e180275dc8a3114a483275bc3ab11813a9e04f809d00b604ec09c80bb01d93a4e1bc90bf06e9359e2298d669d231a6c4658e6f8a6a20744094e6b8d1239ac5be4e2f915238ba3d6c7ad099939760f383e69c2317bc44f4dc3886623aa6d6c45306f135be6fe8d0b1add32b62f88cac9b2f08441a64d4390ba23aa63acab311d12de65598ab1144e352c3008b51919612f4708494d9b5a182a3dccc7511611dce2a986b0895b12b444f4729820604c202fc05f1d2512d625a8504818f24a46e14093896a142a02fc79900be2e043dc8b7d0146028404080831dfe3aea02fc7b916fa028c04e808301261aec3b9861f018e1ca45b28e930f36142c02f8aa5144e3ab425e87e11cb9017e049805f00b6231c39487090d76028c05088cb103a2d7449988888e531ee45be8e6901261dcc30f80831d222dd43cd850b01460274270852c8c6b056c1f240c79d4e1dcc32b86531e6d024e04987b916fa031c5b28e6f0f723c7a063c0c7012618d43dc8b7d1132224c394879b0f3a28fc05d864524111ca604985f50f722df402f8b75242a365a063c635013e028c049877b16e2226430b8b650da21ee45be865d1126027409d8133070203bc06388b1151e352c3948b690c8212d451f879d0f423c745ba47298f722df44588a8f1a2617345238ebd1d59031e31a809f0146024c3bd8b710f722df407e80fb16d2031c6ee897c812718d444c808100fe020c02f864d1d261e643cd879d0aae28fc35884a31a862da40498b6501ba3adc30d40938baa1e6c3ce8a3f014a1e645bc87b916fa024c56286c71d8a2d44458894d151e344c6a58a811d5a245c465856923820cbc413872896a3028404f809d01020e0409880fb16aa091c1c38385169a2d747988b509d8b1b1c3dc8b7d0f0a020403f8083019e036c305894d0bfe288c8fd8329133d3ade3dc8b7d09c239a26a1c0830c6a3a4c3cd879d1a8628fa74ccec51699350e44c88930cea03f48cf48f79136224c1ca83788c6b1ee45be8e691a8623dc05180a10102020c7488b750c6a3ada749cb751d231ee473a4d438f722df43cc8e6e91ef1ee45be88f71a862d847378635814602743cd87b70a5a14cc31a903e9a871ee47384a31a1f616d24a5ca170b6923de05180a1110623dc44447b98f722d843458a308f733a445ba87991d261ee451880a3014202746a18887117209944a54d439d222dd43cc8e931d322e04040808310da21bc6a18b5c9d27028c05080810106220c444891510d93a465188e910f4a28c4051809d00be48543ee8b610ce63a4c25a852c946322645188fad16ca185401680a30142020404189151e6a2dd43cc87b71d6d3cd602f889914623eb45b28615095e1e9401689151242185c05180a10102017404180dd147e1e8479a4fad8146027402f85f51f5a2dd490a85331d15485625784e89f5b1e645bc879b005a226444980a3014202740408083124224544968b81170a21b44418b7110a620743db86d10a66232c2828a9f1a163a3c4748fad16d1484e0ad86b69d6b3a6475a8b749dd712bc8d14d4391263bac6a18b50a423124422184229dd7028404f8eeb064e231c050809f00ba016c22184230762124a907c5d5216a2b92063c6570c3e48341c0809f013a020403f80830b9a1b444a680cf026603bc086862d15c2031c061870b0d66128a906c09f013a01fc905c13b027202ec08652098146027404187e1240a2d82903c0e90c2d481629890db0a653af625e8ebca40710f4901817718fd480e1c68348a4030bec440439d914a0e7445e51ff880e47f618a83de965b223c596507d98e241f28fdc8cf154a289c6c089b90c060cac4584ec79d8e0dea8fcc28b103147c61a58347030647c28fbc315068e47d6201840500d947ce18b879d06960d1c3e087c3030615fc8f8c2b900d947be1908323151147b64498814a3d7225c1f083e7030e0aac03651e994262ada8f3c5e10cd218528f2c581030e01b257cc5db15f1478e18a9170a3c3477c37c8f7d1b62102446e51df91be236c2058db0a3bb320c20c88dea3b7171c33c8778837b24bc8ed848d037a01b28edc92f05f2122a8ecc3ef07ea10dc4f9895aa3af) (ReplayFast.packedGroup 6 0xda0fbc02903ed2dd601e911696e300a4741405391ca014a115c03b04550446340811096d3025c8534b658bca41b25b0c5e11b252d762d5904496ab22648334b4d91563292584c7a123f1004e4558012958b0e548dc4a2d89323bca3ebc31b1f511ede450905683b70a6c0ed47298f36418a172c2d705c918fe3db8eea8a23078482840c1897a14a205fc52f0b3614ca051c05b002e005400c8a8a81430374066409f80b6366a04ec0172261020e60e8c57054a30aa03fc01f0435017610d87c480b7016c5be8b5d0762017202fc40111bd017603f805b16fa2d74050809f010601745c089251d1901765168e3d16ea39c45b08d7f00be017405f881d0f82086c00d920c8107016c5be8e710fae2d8203fc05b16fa2d74576807e81031b44288407f80b62df45ae83af1611016e02d8e6916c9016e5ae805b169a01fc3948b8080ff03045b88e7116c2020c040807f145a17fc050809f013a1b440518a8f151a352c6c789cf0c7e2b145aa8301075a099413181f3044a0cec0678fdb1f912d6625e87c69613028404e80811e612b16041808100fe28b42ff8d4716b23acc79a463f81822dc43688083010201fc51685ff01462a3c6a58d4716b23acc73940a3817e20740608b710da219742fa8e3d1ce22d84041808100fe28b42ff8b090146028456288b107023a9c33a8b690b9a2224441891d10a22e1474787151566423c513832b0c05016e72f8b8101822dc405f881d1db62d94368865d145a09247388b611c7a2dd402f80a3013e027402e805b0f821efc73e821b097a006c0769103151e344c8cd860116d2172c33a8531026618fc44f51038106020403f8a2d220617fa76dce7116c238f45ba805f1b6d397e5ae8729814602843948eda99d31c4c3144a2d9c7a2dd47388b61145a2d741d28e5f19d22e0402f80bf103a1efc051809d0106436c3458530a45b0e342248376945b2df471e8b7500be1ca46b08a2ca4470c245405221885a41c290ec6d11eed466e05f881d1ce22d8471e8b7500be1efc8cd84e116c9466e71e8b7501822dc402f80bf0da2207465a8f769e7b1b442e68b789ce339c45ae4f0b8642227a738c7291ce2028c050892f11113b7638786c10eb53b6e49488889d772b041ef4e7991520c6c22983769bff0c4c455810307220dea653c8ab02060e5c74947299c7a2dd440e8841017e2e021dcc1df0f8502fe05f8b6907722df40608b7124422d9432785cd0da2028c04f809d11962a945138df31b023ddc3018e790fc212f40678381194e2d821dccb5d07720e94576892f19e222846ff451196f23a3a05fcb5d077202fc5be88a319e102fe1dc80bf24422d940608b710da2028c04e865d0a222a945138d811cf21ca40678609097a1f845b08e998cea14ca394c3811c7a2dd404f809d0696085c5a683870e522d5273cc0c11d0e2dc251fc3ab068d14460608b71244242fc5b243b987722d749108b6501822dc436888cb155229445528a27147e0e04041808100fe17fc9108b6501822dc436888c715da2d541c18b4d1d4e1a2c33b8e790c9a2d845b48b851eee1c542888fdc947f0e04041808100fe17fc9108b6501822dc436880a3013e02745be865d1d4e28fc5528a271be61f845b0867516d217347518f77019e12f4653c1311e7a14b251fcb5d01822dc49108b650da2351c4698b5907d239ca1dcce9916fa28fc91083b90c9a3aea51fd22116ca03045b886d1144e28fa1dcd22116ca03045b886d1077228fe55288ca87730ee45ac8e9916fa020c040807f0bfe02fc9108b6501822dc43688e3d00be2c245628df31dba2da42e68ea31eee033c25e8f0b147e227c45288a116aa2e1418087151fba26e484787d51d1d28fe5b48b65118e03045b8809f013a017402d8895147e17c4653920d026203bc1528b851db6114c2128fc706ed3c2e5b48e3d16ea03045b8805f013e0274040807f0106128c57080ef026204cc1d988b722163c1c44f4edd9d322df491086771d77329c75343b99d322df4041808100fe17fc05f922116ca03045b886d100be0fbc18188d1154a289c8098d1f0672033c75d83b90b9617345b488a3113d3aee0608b71013e0274326864f026604ec76e80ef07663c2c1b143b999be07cc0608b710da238f45ba805f0772180274cd22116ca03045b887b98cba1b443dc40bfa4422d940608b710da2020403f8083017e2df432e8e990bfe3aec5ac831b16aa0e143dc4ebb8106020403f80bf16fa3a642ff922116ca03045b8865d118e017402d83b7084646ec041808100fe17fc050809f013a016c1c0838516aa2d7418f848901da0dbc0984e99a4422d940608b710cba1b4471e8b75014202741898b5511962a946c088b107020e1c74c40bfa4423aec00d801d017e031418c8e3d16ea017c04f809d00ba04c409983b30d16086c66a4ebba43a03045b8922116ca1b4418a88cb153e342c189889719e236a41d58ebb122a19dc5c2919b16d1487691088c716ba016c07680a1013e027402e83b1026248341b7831b08461222906c05b01da027c04e807f243939e673c8919075e483290ecea7243a04c2910d2211cd2488c5be522b89b6186a73cce3d16ea028404e8e78a4531c646e04f2381d23c5e1d3834a9cd33c5c73486811e4539e610b8e78a44f0fbc466522587420d1a911c68307663aea910cb4d1c7a))) (q (q (ReplayFast.packedGroup 6 0x175438686570c514c6e44d834aa633082c66a531784260d3a21dc07d13ee10ea239c0e908e5127e09f849ea62b1d243a3809ca62706b418d83e7200e0aac147531187de489c987caab07914c3618e8084a617040c33886431ff63be422d8ccca61326240a25305a60a0f9a67eccfd11be10546aa530782060e5c1ba530585ae0dfa73bc8671ced49263339248a60708f41bf530188b2116c00c52ff847a0dd297ec61b022a185297dc2ef04b54be607f8374a5ef0e6c8058132a5eb10f41f052f385a62212978c015003229fa977c1090bda192a976c447013e0c4c1c68445148a0dea975c88710fe0acc17e52e98b5e221a973c9a512bd4b962a99268a5c7006400a801700414b86434890aa5bf0c4c1c78ef2a5bb01b42718614a5b7352c7e052d98cfa49b430b52d784220d2a96ad00b0d1a04da969d00b02714b4628086428eef04dc0988175039a1ddc48152cf88a6242a928c73124a14b3643182f111054b2e1d681cb0269367e6cf8760a593173475f52c7902e204c0f7828c958f21645634da7872e369a962c0e5069119262038dcb069203946d846438c861922961c6c70d411036207840d00d94b06073806ca57b4af435952bf8bc6395c95ec6b102a6152c03652bb9132206c58082e48cd3228c3348f089fff10247ff491192223fea95cc67f1db14ade1558290a56b22642f285e709c2008410587c2a567237c46d92b1908e444a957c2110f894aae10887c0a3a7247444a92ab10ce219400b844d23a54ab61438016a55722548e6890503661ce42258016a5530f940d5815ea54f0ffc1fe806ca54b102c204806ca547237c46d840b1aa94a8629c8c90a53f243c8ef529d873639e28f0c92723c14a6e2f085e70bca008444c87e10fc61f6c6008b93184a36161058d84a53310f41bb529790c2218c00a529581ba48523f4c7db0fc62e620decc490fd22e7a02dc05b0379479602d91e4a3d7016c8f551f180b647c28fbc05b23ed478602d91e0a3bf016c8ef51f380b647ca007c05b001d444e02d9112a28b016c8a24d5580b6355241cc05b10712db602d8b6c8dfb016c37e4d5f80b6357a6fdc05b1bf51fb602d87ec88c3016c23050df80b6437a1e2c05b0789413602d904c845b016c116504980b64122832c05b20c9411e02d9046802f016c00b401580b6005200cc05b00312a8e02d8aa29eff016c7bf4dc780b6371a7bec05b1ef93e4602d8f90a003016c8004f4580b63d1272ac05b1ca9391e02d8e469b63016c6d84d4f80b6353a71cc05b1c712a7602d8a9c9a37016c68d4e3f80b638fa64cc05b1931335e02d8cd6999b016c666406d80b601b2649c05b1925320e02d8c82992f016c64b5293854627ba8e5c5cd239625f2948c5d10ba608d23b3c39b0ecd4a3e4188816a51b016c37586e700d94a2e074817f030245c444e86169e0b19647825289872213be07484eea50f0ad411050f7873643da942c79b0f3a2a0a941c2b70699462602d801923113d3e02d87430e8a3d3a940c05b042e35843e1857f23e149fe449889524ad49f64968d8aa3eb016c8fa44ef80b645c41a584ef056a49ee0c38420a4f30ae415b834ea03703941d1901aa4ef1b44731527580b6320c40a52738cea1902720c86f1c81465602d8019232949c62d285e90d723424358926f82f63ea2803c1b3200d49b602d86f10dea01b2935c6e70d6d49a640c881305b60a32933c7e31715499602d8017002a0064529525f9026497c40b5263912623f4409526180b6217c8238817120a497e3d082d90519477602d91dd11b549760c28348a4b7016c49283c48ac72acc52787151d1e1b447f8872510ba1d6c7c288cf119631dc2b182a31279496602d88411f2637ea79ec64f1e79495e02d84e118ce1efc3e18d870b020adc0365255875e2bd2929c01f0a9e0a3a928c05b0a9601b4372814d0d653ea60d48fa8a49f1df443c877aa49b1b1c465524b82a60f92924c5010c81491e17d8fa0a48b24cc90052438fb62eca920c45b08b217fa91fc1cb0f0148f64328902a477113422585fea4730be4249523780b6220443f82f90b8a3df468d88e2820f041c0424a31835e0332265c6d10e2a2a6c32785cd15662ac455b8a271be6352c5288ead1d4618a446588cf1e86132c0b784f9105628c2598c887110216bc40e8b310eb548d61d98c6c857f166415f5233956231f2918c42d06120d9a917c0f90109483602b8ba4a3f3016c3b681c9200222128ecc0b5028946e62e685cf175a1cfc5d7519b885a44c650f8ab111e13b967728e62a22f169c04f5103856a0f7a853cbbb20eb214c5da506d974a0c245d150678ae6155a755c64f1d55418e2e69057879e232a828c1af08b9411635c86b102f605727edc0670e113ea6061815c948b016c00a8a449e6b156c60a86c7185d107e20f86b90d6205ec798c57d0e113bce11e83769dd707340be8049026d3b6e0c18424997717343278ebf112213e427b89d919753a9e22c8e7c9d1b1d1c741c869120539f643589049ce71a142944e718fba3032734c05b002e006400a8a869cbf1f7c5cf4e3d8a16366e29785310aee13a26c9c4bd0a5d35fe0248264994b0b7c04e4b858216191204ec05b01392e064459074806f0c9c01b4053864e014a5aac89316a92d3618f8b4c8e07016c0bb806c8dff1bfc034870296fb0fdc8ec40378492) (ReplayFast.packedGroup 6 0x2b362a88acca8c30bac15d4f218082010c790545f97be1c545ed545d86260e3c1a3545b8562108aa2ccbed17f62fcc56e8beea8af1acc35b8743152151561e583c7032e051aa29c3cb07920b0c13a545197b650f46a3544f802a0544a26d42b00d9512e397891b2876512642f89089f1f05e47c754479cca2f02a22c4f50f1e510e1848ebea883304460a90e117fd50fe50c8b6ea87b308c3688c10a8772a44a1087431211080e9738202a8730c245e7543781e22dd205dc0bb008150d647980c8a867204c16d8818a8632f8463e8bcaa85f489c5db4f61802a005c7b0542da25604dc1d681cca85721ac13e8814a853055c042530d863e4c32a13c7db1891509648594210d61508e1098346a8431694548541f85560d32a0ec1c32361506e1f783caa55b1e84956881486db0c5c10681f106960db41225411829a055ca08806ca83303ec020541797fa50565f78e8f17e5504e35894050d6d504689c8084a81f4dac1a6540d98563994606506d9eaa41b2a05c39106ed50261bc8377008208fc5225407885a2f0aa02c1ad26d5191e4558646a8072f5c3308bde962b2f9c2168bd080c304ec58a8061026d500684584e70afa1ac29ffc6e91c854ff61798884a7f700540ae53f98dbe390a9fbcbf51cc62fda9fac3a506914f4618d88a5113d12be25784ab0bde20649b98c7107b61ae40d993d0a7e72f2c1c28bb2a7e30a0c40c53ef984e1c5461e53c183664f029f6c32306424102993ca45264e154440b4ccd8e7e4d746668ef89f7b1d0c4348fbca6bb1cfc9ae53b9862a4ee29f5c3db0d714fa60d78a44a79f4f349e78d46a7cf2f946a38bb6a78717bc9e153e591523caa9e1c01d0aa64f0a9f1c9251c714f86372806ca7bf30742e68c2aa7bb225c18b831920814f6e5d1907518f94f660c2818706994f2604693c8a7af0e3c9d0535b86264d6a9eac9131c714f4e1c893a0a7a316ac00c53cf95560f1a9e6c3ef174d4f2e2068348a5e70b8497953c9811e119a9e3c31d063e02229e2cc410cae30aa9e1d3bd0d714f0604681ab15221ae29dfd1131d714ef60bd81ab02b94eee7f5840908160f44036857110314ee68fa834c954317c45508014a74732b49d186b0a76f00542d192138be2484a9dac7e1181d3b3e18c8ecea6230c0c98853b38cb2194c5ff53b18ae212ac27253af881a0d329d6cbd70fca2e2a85ac78f216a2c129d5c13306d204ea67dccfb15ad4ea65828bf6a74f023c22e53a590a623c29d1ca91095602229d0c3130695349669288f0a73f2f4c1c28bba9bb30c0c4f18dd8a73b214c627539b874e0d229cccab111d94e5e32d8c22a72b0104763539398be2fe29c8c3131c514e3e3a186b1271b17bc2f88088a71713d4964536b817a4daa9c4cc4b0fba303a9c3cc090cbe30629c2c06900d610829c1d0ab18954e063f08c0ca6ff06cc0d58e56a6fb0c8416e937b850a07c29bcc45508ae005a9bbcc1726eb1f7c5c8537385c20b6440a5371926622129b7c1b303561ad29b6c45b08b2005a9b5c17702b94da66328c0b1852195461f5367860637629b2c89f03e222a41225363826e04e40be80eca6c317346118c29178a3dcc5d6535f8f1e30629aec5e91e1d4d6e2069359871a0d1a9abcbdb0b9a2f629a0d341182d4d563a186b4a6a70e8c8b8535192361de29a7c3a9068d4d3672f8c48a697315c615871518814d0e9a18c24a13f1e1c84f534998521c5461f534785ea0aea62ecc5d188d4d1611d81f0a6871c5461d53418da230ea99fc3a7068d4cf6180835ea35f232c5f68a758da22fca529c40b00d927b6292857709c9130e94d8c6686d701a400c8015007e06040bd8185235e27b45478d4b06d6130c8f58a5293db291445883810261130e26186bb002a006404e8a4506d6351c1ba8a8b071a29d2261c181030a46bc0c386bb002a006444b91c909864cfc52988b1151e352c6a389ed15150dae0c381850d76005400c8897267a0dac1a485ff1a8e294c21e8a8aa67b06040c291af030e1aec261933ca35f006400a803f148a46ba99ec019002a225c529845d1a8e27b653a83490fc60e848ca44c3803200548e48185030e4cfc458817b00d247ac26192f10886028a261c067112e061c0bd83e5051e01a48f58427151a342c5478d4b0d76005400c8893119623ac476881d10a21c2c409855509861b9454244c3a392019c0b080690032005401a89f9012a22541db81530d661aec64c86eb23d606140c38e691526109c32e933d0e321c6c99f8e87151a2a5c6c08d0b139e23ac68b87b9154a233c151885d18ee27b449e83f909860c048b2823506bd4cfe44b8381070a0d2453a533d91da2acc5588ab71b02352c52886d10cba3a1c85f88cf0eb60e142b29292a6771604409533980da152c8235337862a20544199001249747d49255335835e06a41f3533385ba1192998c1a90186043291fc06900d6108a3b9c933247d10ae2f78772885310a42158c76a29b085c1d0834e953b24ac8a68a9ca65f226432386450b4e12d2978c01725e146464999190a65b0bbc995c44509214ca664c8413087a0e5c2454417882e212446e51418bc6450454886b69a43186c30a80cf0c9a348419c532790c2218c522507d9126411c800907ca64b3ab430085cf18414c8e268852d0ade12ea990c06d081a4b1298fc57d081938ae2e38e2aa63b)) (q (ReplayFast.packedGroup 6 0x56fe226874512112c2e2f78b0aab7b115c9bc8019002a2a4aaddc0fd00814986449854b24c148560739214ab6f0a0cadb8c8d14fd56e6a09850e992f320c3778c9711bd56de1418634ab6b0b5c0f382469f2b432c7ca55b382b6022290ac5e3242956c60738970ab5f084c03653dd96024afa98fc67508e64c7c26993dca63f11ccad1931f26a54bee11c92fa84b7012c12d55ad82fa05fc1a44f9f912e3e7c9ee55ab880210fc4e255a9872a10f41ba55a7815a035aad2c92911c6124c0e28db0ab471a049035579906655e2a49c321292556868009586a5e3561c9788a7f051218d2acfc32107c956762ce8582a26706cc899556baad60f82acdc2d907c15666181899ea3f30bcc43191f89d531ac475486b49cab1ba472a83bb11b636c47a281792282143aacbc8490826238a724c0191c9141be800886320dd5656953843f091d563e7dc8c089e43109c2168bf92b1e2f3a5a6c8ab072a48245a68f20ab272f7c1818bb0ab23026c04b8764ab1f346c1ca8298a4130c749044fa791563e9aac6c9b526d15626953955caabf5624aaf558b8daa20a44655573906a55caac4c82b07e22332ac3c7a129ea561c00b52e5803e1e7c972558790c64ab2ac2c9331bc1560e5ef8d47176156061038281057555fe1d681cb092555f63cf8553160155ee0bf877eaaf3152c5845577830a01b2a81ca930da22a12518c3232a0628c400a557582a61ae2925c315249601b2ab9c40305ee0a0c10982baa653326417c9328aae353fc0ac956fa136548a6abc5e902b60c8ca818d5707ce1d041448014a0cb1e841909064aadb0c8ca81556b887e1104a7f52bfa51a4afaa86c79f0aa65432011c8ab004555a618a91f52ab9559e419854b0b8613743738582aacb015c5f05563802a4652529d55d1ffe294aab0d11311c1557e86e90d2a87f50fc5b1865d16dd55761f083df02a65562585c79f1615556e0098bbeaab30a0c03655578dc2160aaaacc9925793b161fb8ec4a4330aa490c55538db6470446746238b26188c25084ceaaa324ccaa7c1cb1c55553620088e2aa97249c47155498b8e19b43bc55478602287aaa2d0891005541636f91da9cc729ac6a58e632a0a3342aa1c4ff008955065eb865f17b154fe4298be2aa7b54f410c8c991fd554f615a88370f320844889854b24d154ee0468731096d54e65378ab4a0ab21043719054aa6f1ae40bd883898d31a042f18c68aa6b05ec35c4cb79b1e352c9138cdf103a32daa99cba9070a2f02a98cbab070a2f0aa97c9e715660f1c4758af184ce2bc2a96c3ef06060f1a8c3c793230d54ae39388f0aa532e2c1c38bbcaa4f4a9c97a552587fa0ab41ef52f586364bd2a91d28d1cad5476a8e8c0ca313115c22a8015231154862ab9212aa3f054c212551d97fe1b44602551b90ce0bcc171518988aa115c8c454eba9d64e3a8c4d1890fc6465291ec7432479546660684f51855545e4328884a7df102464c4d6d9a1635b458293eeaa2b0c841f382e302b2005a31ac3230c69544e6e58219193154468fa83e0aa1f28ac47554e7862a056ca738cacaa1b13fc25d550b81761862a84d5050ffd541e2f786b30d62054c2a3806caa0b1aec29a86b0aa07056c656909b07c21ae494693e1030e15cc38454e19582538410d550187464c82a7fc015231153f644e83e6a3df0c6c8f754fb90c646ca7ebd3731fad4f8637093e0a9f319c43b954f7a206086a8cfc019148a467aa7ac55110c2204aa79c43f297953c61fa88cea9d303a430d52ef91564bbca7454efa1364a32a76c2b5251953ae2a68088a96b153400c4fdb80d63f6aa58d4b50cba52c2a74c89329be192aa73c6b90ae647d4a72c93907ca0b6414754e3856a1092532ca651505538615a83e2a9bf1e6c3ce8040a9bb0e9458854db8bde00640ac86b8a9b3219c48454d79146192a81cd03917f953563ba848ea9a72e441188bc298e3217c63854d1808a010432154cf85f24a9c15d54cda54e0f8a662c4091989532e4558f2aa9934e5c5f38c0d185631045e88c1d09ea1c5418492c8a98f1cf43a080189ae722946b954c58e5a1cc400c54c397921b445e15485a90a30f2a60c31507f60e94a5fc3df059e122aa5ec2f3091d52ee3a194a1003152e66038c1727163092a07c2fb072a1222860d0c1281d52de60d85cd185152d65ff8661182952cea3688e8a8c30ff413d9460a963197c60254af8da23b9aa56cbbf29570e1c5c654a98cb22fbaa53c59d0b562212a52c5ef03f62b34a198018a9470bbca4c54a1914224547b24fb786423edaa4fc1830199527635b949b87aa2062a47c321291d526611c82e2a7fb219c48e93fca92f1ac43598571292b054c0364a898082010c1c0838506ea2a22a49c27f03e133fe67f8ba0a88f511c5e2549184fe01b2a47c28b07cd523618a83fb26a5522e5fa9489903e2fdaa43c4e3277152163688c18a907056439886b4a6f74dec00b53518e5e4d42a40c85f267151fe5f0947d8fbe2e2a815c08f205551ee2f1941322822a44046936aa7430c4c1c993a1113e07945885397a1d630049cb8c10a8f350f461554779a263ab2a3ac8cf28e74f345ea547186322a0aa37c0ff148951b64298bf6a8d7169c2825225881a4892a34c0c3008134ce2f48d32a8cf22540fd546597ce2f7c3688bd8a6934d2462a5151a2a2307aa31c0e725b1) (ReplayFast.packedGroup 6 0x225445286b30be61a2cb528dd88be704f449788c50c9a3f3c2f98dd998925a4462b45f3a0da17ccb4496952cae596c2168dd91a8d595e5d69657176517ce5ec8c1f18222eacb4287150be55a96a8e87dd26815a1660e8bd9183e3044b4283ef0e2a0bec4678b3109222a7c42884271a5d5a864978cf1074a225446286b30d624524206854b0aea15bc2a1887f11120b54436530f827a228c45283a50d165a24184842d22920fa498788cea293546c092936b0356123223ed149125e2fcc23e88a3229224bcb5288c12d422f84b5183a928f95a8623e88a32d4a2304b50847d11465a9475b56a797422ab45c456a58cee11f265cc2ff111e32e41a4569d8fba2faa23ed149125e5a6c5f6969d15ae2d5c5ed8be917ce2f8438a84cb08fa40eab4ed69d229224bc7ed88c1112a107cb5280572d1e0124299852f0b7a21f42858265003e0882b52c897112a224c7ed927b2a360d1c0c287090b0215cc2bc926f0d724dac046808b0342144409c881910da220c12c82fcacaf595c5d456a397aa5a861d98056ad172a6c6065149a2925a2cb4fcbd52d3b0ecc1d58056ad371a2cb47568b918a5a2cb4ccf752d1d5a5e5f78adb16b6132c707569598964544b49cc0f0f0e13248b356918f0e5322b47cbeb2d1b1f745fa568b8d165a2ab2dd65b17c15a2e71b8bf4ad132f4c5e08bc52cae2f2a8a4c3b122920becb41d4dd2d121c22a6ec5812d05452645e88a3118a19348a4909f1baa53748368fcf1c6e312c9a194b8a9bb22f444b889522925a0438485810ae615e435c887f11120b54436808d26d6057400d94dca293452417d83af2d0e5a260c3818109255a1e80087092d0715e44445149a2925a0ab42c05717b15a0eb41900b076237547ed88bd11262254b4287092bf24ce42b988630d7249bcb048c8b02615a160e28187030a1234249813127920bcc9f45683874a23143458f68ad03103c0c2951aacff5964602567da6965032064c0c92cf700742f896330d7159e686f963d2225459e8b38600acef30ec3ef8b96aceb248420b8c9925654ac695888deace7005453356718fba2f5ab37ca9f11a159b616e8246a9af3d7ca6b527984324c6c93c87c4acd7021404480871d3d50c6a188c4aacd3178c36f867b0c29599e20695ad091959960208ce6acc70abc158834c9d5301a4035854b0dc2494475455e7802a579ab30c9191c5d018607483ab0d060182b2fc8a5274159764de89ba9c0313d4700565b97b62f645eb8bdf28ca595ab2cc7e5172d45768ae8b92a8130c4c9769408aca717a4b298644a7430e4c3a783132742227c763879f0175505e5fb8853282d595e38a8a9aacab1f945cd5407a80e2f62b29c6411ebe49bab28cbcb06122f82b27c5a124dd59366048853181d592e5068c4aac9330644298c1eac8f3034b22c7e5173d590e15782b5091d59069f0960aac7f178c3748460ac7b212c37688da9ac758448e695bf1ac55876b0e8908ac77116c05156398b8a1b84676563787062eda937c6b124de1ae21e2c913078958d6225844d29fd418e3689062a26b44d461456338b4a155ab18cf2f278e01a42ab53d7842e4f5ab17c01f0f363ae2b16d1cb17dd4e9e04693a6ac5722a422c890aac53023400e854d02ba1ae2b13c17900d958963c38bb29bb3376454f5623923e38bab10c4b50c95587e3f08bd6ac3b1b7cb005537923e475280bc869202d49469f092510d6149c60e3877a9e6716a493840c381863ccc35c85730d654b962158fdb0aa610aca9b92e4a89f4ab4a278086a1a31bac946883921a20aa440a561b8aa22c02a84d50911955756170844d1453499400c801725c600548e48a9314ce0c242e68a28992722a448382e12ba9108664982ab084158660d281af02714f2e1d093caa677152c99d561788961134734561585ea1222b09cbe7183a30ac5e885cd0612267a924c8a724915846433844b1211583e22b80852adb17c4ab6560d908a371c0a99522a4c31e64a7a518b90be20bc930918b10fd582e359877f2c1306840ba93faabb3086494694e89ac7358c67686b10b8a16fcaec4d63a7c21b94370884505f2358c74f56078a8601b2b02c5730d71580e42f882f2bfd4a261899288ac03395c28781ab26d557fe3cc9373102a14443e255358aa257e4a9a8c80a7bb15449ee55c190625702afec2d9251e1a9c1dd55fb921e217c41895c1120557e680094f4abef22a422d8459247a53fa7cbc8a71f2d57d61848a1eabe7219c52255f1884e242255fc8a9157d57be1c48b1cabdb30743298c2aabd730446119277185557a6185830d01e62dd2af3c0170032299aaf2c3011a41577eaef8c06a9df1aa4a7755e3a90a313a967c8a9259d578665f88a92bb5577e60b902f184957765ed8bd726ae3992aedc08d011e219422e89089d3f4fec00c8e9eabb352d42ab55d788b22412aeac45b1cd1574e9fb9341290a2fb493b8bf2aba31cbc37295cf83921dfaae6c3ad09210dae00b836aab97115483280869d4f22a475355c9951e352c5ea95c7a79a23327f6c0151fda4652ae2c5e30d664dac30d55c3802a0064545518ba3161d0c2e4526180d201ac930518b90be240c484889324c653d48c555c1ab82326474d54a58f3e154ca5248119132056c4088634ab83019c42f889324ea0aac74e551b912e0d22a40c44b2a354986a40926100d9)))) (q (q (q (ReplayFast.packedGroup 6 0x235e46b900d22254efe327967688fb168429840c988fa24840648ea12152362a750c79924b9362e418892111ba0eec64c82ab191a1b8c9df8d8b05623fd4285888110c60ad49ff8f750d16091445d88c50a5e224c44a88970236049c40c81f10d5a033401f40c988fa38fcb3a892101921b8c75088db1ef636c40bf81790efe16fc25b569b9242437c420925d11b61e6c64c82b505621f1c4f68888819311f471f967512420324b4d93bf275b4eb45ea569b9c7e248446d846111be36c442388950bde05e445e86b5096e0eccb19808f0b324baa9dfc6ed0dde32646d888dd056239b29d6cf7500ad39b64448ff50b91032623e890d215211f471f96751142243445d8e6d211a0b8422e81ab01922264b4d925dac7a21046fd40c9a47a57ec23086b924ba1bb437780c90aae36c400f84b9277e3a7223ec47d11464eb4337c66f19c94eb623e88a32d462d24b6396a308fa5b2c1d783a50ce6015c9d656cb914624648cfd19f11755a8eb5183ab2d8d5a8eb63847d11465a8cb6588b92ca55b2e703847ca33f228c77c908d247a219c8cf56a388fa228c33988bb122a5a8cb6356c9a3e6085c132826105de091ab63cdef08f95af61388e7a95bb3294131447d95ba1e3423e56a18aea1efab40c21728b93a162ec8e84a3e708448f940c189da030223ec47d15ba5af41d28d4519e25a8444996811b8e1c24b62c57d0f7d5af656e8aed15ba1e34b5e56c3885a42d2a64cb3d299148d63459234ad7b2b7423e96bd2d832cf4b5556bf925e495417d852511115af656e906d2d725af45ef8bdb26ae2fa45f1871521915af623e8add2d7224bc1d88d7d0d1622f444988952d760bec02b56bbad061ac435993b114d21efc8838dc7110e3e3c170886cad7324bc450921aad575aac87152e58d124e1256ecadd2d6a4b92b5bc4f71b055ad64969660ad67085c1d496b1a3e65abe132826105e2091ab56c7e5171159863448df69ddf22943448eeea5cb2b7423e892d21524b92a0bcbeb0fca2e32871c799105e1efc3e093b121c54b9684e92e4a70b0ecc46252e59a02224c44a927919164cc44968689118a0ecc8058133038e07046e3815d0f7e00749d88e450d6149e644a88930d661ae49f093b1232b21143df4d01925a340284ec92d0d0a171c45d87810ef2224c0e393e11f97335c6e382af11112b765fd8fcb213a4b949cb847d2d0a2b745ef8bdb17d21c54a0b8cf32bb92b7623e92e51f965a1484e966107260c4c5f68bf317de1b449cb96ad11321e6c3ce919515ba233cb578a8a95bb1b44552918f144e32e456e8ea3270a05e425e80cf24f201b2b56c5cd0da24e5c9408b79282e33fab30d685272e2fb4b308c231792173418496acad0b1e6441787bf0f824ec410c821124d15986b4286d111361e643cd879d2cc2233c54583ab2d5f0fa406d83489f974b9484e96af1f9611f2b57d39717be51945ed8be928ea1c545528df32bb93f2e9cb8bed1f962fcab56cc43282e30f45408ab09f971b44a3a8a9f1a163f2c3c28799282e4544acc8bba9f972fbc3689475153e342c5528a270b9a2b7425e87bf105e505c6288fcb17755aae3cc882f0f7e1f049d88215041649a29e6d3b10f7d4276b5593cc833b13d42e690131be626e419e902f0c5e1e443c980d1033a4272b55c91521514f369e696a9914224546d453cda79a2f52b52c78f079d4f36972847d279a41b44508e09199624544338865211a22f422e83b30356497444c85cb0be217bc883808519aa083c17e8889103a210c25b86bb11a22a944dc878f17ed5a7e9d89697a866144440c5695922a3d6a972cbd508fa4fe49728bed0d160eac4608893114a2fcc5f796918c9e5a128cad1950d655a163688bef177e2ff42e68b791c1d598654f918f1a160c24a0b8bd2a5cb4fe4972965b97be51945ed8be928ea1c5454f8d0b0ff640ea972d3f908fa015c34583b300923dd44608893112a22945f6965b105e4b9493087c10a160854298887510fa20541728faaacb741b48c78a7528e9463e5528a9f1a16505c8a8918f18a1595e1d58fbe99133224a3a562f913e078c3e055d587663efa9fcc68b1db1497635986b90ae6155cb3d962ea04b24b434293f911893d9e27685af0a5111f681283b108fa409492e868907664fe47b3525d88fa409492e969d27f324b42e38e2b0ef204b4299853109524fe2a6bc889110e20d4436525d8d1211f2812c47d125a40926a2c8a11a89465635c8fdb0ae649ec92e870888fb11f445089151996423491e8867117a3b641c0919f29ae59841d283af2c2e113491d95d5002a006493280171386465458e8a66a9af2fec23e8915114222f41d5847d122a4234450923d1996219c76c919f117a2144704909f2cae574a8cfc8a10bd219cc8cf81ab035e535c35c5657873e2a94836845d2cae26e40d585350b961ae2b2bcaa5154e26e453796570b9a30946688c26acaf305c6688c189b132fd43ef8b8c88fb362423e969eab27015c5ea4d899b1211f45f955838fba30126c4cdef1b1154767388c489f9f0ad40364d8988fa2fec23e8d892d3623026c4cbed114a2ff45ea8bf52d2e2efa2f9c6d117d911f61d8847d2d4224bc4628d890be6310461d8c151846564c3c385cd13722a94ac187dd0d1654722f9cd890be537664288e8e9b1324bc6c445f3925e231423e96a119de) (ReplayFast.packedGroup 6 0x2f9460d96dd28a14bfe1cd92fea8a32b245fc4d8babfa39da564c4291592362c3c683270f0e1e3ca288bf52d562fdaa28c72d0e621e3c3c2832724b64e2c4178bf6a7171a1449688c50b8e328c44487c1002e0abc12b821aa4b71e1c5fa4d8b9592362c3c68bd49b1710a4564870b1b1638fc92d4e1d9c3a22ea92dc9230dc6237c19388db0572106c0bf8303005a2fb4863925b26c730043ee8c24a4b717344dd89bd205e2faa863c685218d362e2148ac90e621cb4385878d17da362c5f74e1d8f6e23126c5c5cd06060c9c5fd89bb133e26f454f902f2b8e028c40e8beb194724b42e38e1c959310a465183270f0e1e3c6c58ac917c25b045f14ac99592362c193918f80ae45de49783af2de5362e564878f0f0e0c9c6c58be117c600b4b55965b17cd362e564878f0f0e22341939177005a248484f9565073a362a8bbc32717da015cb74968f2d56463c62784f3187932269f1925b213d2e0644583270c9e1b44a3a8c89142a2a940158a271be62e043144ac98e8a1d0c48a88a10f1e1e1c56488672dda0b4c8438f49910e3d244404ac9922a228400a8019002e29f45648a669cfb2284b4c96ec994710a465191769b8b112c73e4ca38e16328c5ed935717b22f7c3278b3d2bba28bc5768f55143d328e1938e3f125e1c2c181945126c62cf49cb8dc50606328c9c58c0ca6c751441d8870b0e861d14b778015148a006472492e3002e00fc32785cd26c63afc34584f52dcd51461d8892f28a2015cb79c2fb202a1d4c0d996dea8a31d0c3a296ef275937166168c23185651e4a288a1500ae2a7c2d782fb1b895bc64e5902caddf228422596eca75b005400c93acaddb2454b75c86712095ba6345804920d21d4c0d881a71ad15b9e00a8019002e29eaa97c7df17114eb600b8a92a2ef45dc193952f17ce24840168be12dce4eb4b3856e797ce22848c5947eadaf1e64b4cc82f26e554be8bb83272a5e015c5fd8921005a5a62b4dcbc12bc31f745e5552fa2ee228448a952f005a3b6445e868b0766591aa97d17711424fe4a8e918b1ed122161588884805b2484b4d802d24b9462e4908f5aa2ef2f545f68bef0b9a5b6c5f94ca386061734b6d8ca31d7d2b26843918a8b63175c27b8ebe8853032421495e10b621e1c623878f189a24cc193954f2d5516c6af0842901925b5c6238a19019216c4629472585ea0854b6c45b18192306c5f283031852173444889eb133e270c54f89b92dae311c21485b10f3220bcafb8c5515662f941f78303167e2dec57d83270d1e23349f38ec50e4a54bc36c90d3164210c4150829b131645da2d8c0c918362f941818c290b9a26e4559899f153e2cfc5bd8afb189a16c45648c549ac70ad43e34ac987de23347628b050e4a209c41290d28b6310a4af080c918362f941818c290b9a267c54f83ef2dae311c56481cb126616c43bf8c0b1ac6167c43b963509221f941d68b9cadaf578421480c92dad5b96537899cadc711fc44456d792661f74aa78c0aabff137c036500f8d0e171c80755f7905e246c42f890910fe204caff85c7276127f645495f7120d16c62e3868726a110a60648c1b17ca30a462d96e32bc238fc3c38c470f1e31344178c3f167e2dec57d868f18a6067636883ef0f261e443c383030b9a233c5528a9f1552289c6f989e314a24874b709165097a323c49f893b0f8e26444fe898d03e65b5c2b08b81099a18bc0ce85b11cfe10a49b356e38192306c5f296dd2bc136d62e18db4adc3034c3698602adbf06fc24856dd987e30a42e696db2c6338fc62955e181922fe20cec6510339158e327856292bb21644ae542d809250b29e7c327279d4eee41b93baa61b1d5c02951f9836647e280dc40f20354b0e98695e0a407173c9614e8d914e3a32727c40524052a7649384171efa4aca50cc92b153a393c68d4a0f9432283a8ebca1923ad158e6a98562abb300647b055ab8bc65762518c15b146150b6340942c86db224c1b64b81807a2e028a4c3a32291539617795aa9c03195470053cf86064f3a01bc8e5006d37e627c8df8a8130e34a0454bf887e52fa989c31529c947e604593128c930c54324501b80ce406a840c31521011dbe3b791f8abc30c6cb1850d18f324342a9ac7432a69533e48795e0a98310fca60547b80d6533a9bdc61328f54bde190937aa56b178495a5237a5ee04d2755c6bd1d5543c64999236845b08b48784f9f913a3e7aad8c67d2b61574648f95d0a42b1bac90a506f80ce41ba98fc5e1263d40be328902eab9721acae555378e7654daa86c5ef2a194bbe44c92eea8370c0ca0d53b7a76e32b29e1d3c308554a562f39294a65f224c997532d872a4cb2894c67122514c2e39a930aa1ef22ac87b4e358caa38d2050c5e7014149ae2f1926a9ce7171c73952038626480a814c4792051357e48f8d5ea0931e8482455979252565ab08c91d2c214e461939392a5af0e349c85253862e4b5a5a0c08f24a515762ae8b40a18b12ac86251e585724792b6dc3030da20f3c6a356d9875a35fab6bc75b0eca1c5c0dc56d591d21f548e556d38fb62fd2b68c7151f715b3e3e489b8a4c320bc93056cd8152514ab65c3cf28e91dde29684ed0b4218bc07781310eee07340c086b4a8df22a4485837910ce2194a37562dac5a2fe2b63c799106e5a7e3df969f0f815a8e3cc88372a7a1f029ffd09f143d)) (q (ReplayFast.packedGroup 6 0x35a4930802d1fc63baaa3cc0fb29bd51c6b2a8c08a8a32284b4a54378e8a46e622b8906a1bf0c044dc490d921a437cb1e92a4a11b2284a508915247a46e49d6874521194fbe46d93ef11b9490622b930e81234904191815b01214c3e0ac948f261d4dd622a937908ae0064b39530f81161d14958960ea5bf115422b80a2a563154ca6d524190d60a24ae5879f0aa6206a8dcc4552b79299e457805b14ce44564908eb3a3be1bb437792a51b622372533cba717f62fbc5338bfd17da2fd4457805b076e3acc5f950bb8aa221846fb8cd301113ace32786d121762b6c5ad84cb1b4626fc0cd8eb3149d38162138e04a17717343278df915b62c7c5ad84cb1b463a3c1658e111bd942e647688e9084e21448324e118e2a173432787cf0fa537de3cf8e1094cf22bc02d88a12942245491e8df70e161d14a5d8e69002a4eb400b92e314ce540c54d93f92dcd37de48a94a1211a115c2ff8df71cd1428e2a895752bf1376e7348015275a02745228019002e3924971837f14ce02544fc84cb1bb53f8e04581590d661ae42b989c71fb61c241f2818514623c9c2ab801f051d3c9e2a9828b010937de48a94a1211a38249bc8457213e00549d6801925c63c9c5338a7d2a06173440f9056991303cca1b42c98f1a0b22313c92d0d0a37da164d6b5174d016e0ce805b183630a45db8c3f18b617346448c5526920b243c287870f1e311c62696a318a61b445a88b79145e42ec47442c980b6322462a8c2917ca316c0ce8bb70c4e4d2461f8fe31c7e306c2e68c531c6e1b445e7838d23e632e45178ab1054a40bc47696d101de302c2138c4d06ea1e64417911505913f8e60d8c5b188e58c461485cd1bf230fc59f8b7b15f6132c47488ed1fc628bc3e786289fc7344c6a590a32abd38de18490b89913189c02d8c5b033a2edc6148be5191238dc3c78fe318992d463688d131a962d4490e5115842e1f0c8f9928109aa51c27f1c91d10be4984adf95fd29fd38de7f18c1b187e2f9464493d518a61b442e6830922ce12f473e8893112e1f0c3df82191c6d32266448fe3979e22a473e4c899c7e0c2462387871836173461f8c530da2459c2648c0b123a39f444a889719123e863ef8b9c9913306c61f8c530da21734184899f1446180c06783a105f64f2c64496830b861c2c7f14e7d923a39f491e8f4f2c6a5baa73ec91d120e48f4b1a4c898b9a0c244cf8a230c06033c8b384bd143e29345178ebf226e13b407780491f9214b40db85af0eb9189e02d8bf8893b085cb584429921e105c64c92b11d350d9e88a8b9c81931e6424e405b8852067473e836719121e1406487870f1e3e843138c49189e0e9402d4e61902a14443e04627833a10a41b38e7d1f421e1c644888b01921c2c49786271baa3982313cbdb17be51945f4862717c139860ce842906ce39f4730892f1f421e3c3c383a51912222c3c280c90e1646e4462864d248230b4a3c8bc516f240b2920cb3d2d0a2f346048c51187a10b470051b9984a2f2c6258c3b085a380459e8c069cc33e843c383a50f0a03249af8c1700b720bc93087bf0ea65a1426f81b3081a016a1b3ce7d1f4259d4064870b06ce2f6c9ab8bdf17ce51945f48e610c4f2f64327892f074a33c4462889316f25b4474788ed17c62144213882f2d0a189c8c7c5250f7d39865f0917728f90d9e4978dd52cea3e841b38e608c4f24bc1d28cf110fe225c42196671b8d0d9e31380c91f421d4c2d5859d125e0d9c678901510fe225c17c8e37908654021b3c3670c4e03247d087530b4616ac2ce892f074a33c48bb88c5202a21fc44a889705f22cf4a80967f0b021b4435b8e37261e312a313c367125e3e84b3a83a501921c2c0d981b1034e356c246849107d2189c6168c2b28f22f14b7888ce8c4f189c730d4c918ad189e17d892f118a19342e68b3d2cfe402c3688131119e033c7304367925e3e84064918f0ea6375460f80c90e16501c4768ab31be60d9c59e944086cf03243858c1f280e23b45598a5f1a3e2f0c1848c112372305c93091771832534c6c1862706cd46e68bb9374a31f24bc1d281b3034e124417d909597222cf481bc7e517fd3e861d28d449cfb03245d2918f0e861d14b7785fe88532f54214819d0f0e1e140648e7d20563de45d3967517da2fd45f78fa107260c4c6b991f3250209027d0c78717ea1e145f9969117f539f63c780c90e861d14b5487852c4a2ed473e85fe88532f540ce842917d93ace6f982a49973344c6a58a1f1d6632e2214c0c9085240ac7bc8ba71f42356c6b988a507263efc460968f23e604549eb82409f431c2c5f785cd17fa40dc55989b906122efa214c4292cea2e9a214c0c90e8a1d0cb548428935329d4465442991422ec48dc85ff17725bb4368924120da5b2a11bd2df2cbd06762148ac918362f940ce87310e5a53fca2882370f0e1e3c6238c4d049724cc179882f10c6220211bc303185244d45368aa51c7e1cbc62a87310e5a53fc3858c5307de17348658a2f205e302c181899f13862ac452e82bd167e2dec57d893305e6171c7d0888910a2218c40e88f1189a2344400842d08621b6436d826b04e2258c4af90d31352260c27c90950fb20cf41258236833b2b245f28c2918361a3c62d956528a238fc3c78c4d0f0e311c61f8b3f16f62bec629882f033957f6435891d05e620bc44055659592) (ReplayFast.packedGroup 6 0x1c5426588ee94ff312459e8e7093db132c7088e8e81bf00b4457805b27c62cb47ce83fb074a084410c8cf1125e351444994c101be4c4c27d815b108639443df887f09b2022443640df918a084493080c9105e12f406f89ed10fe21445438a7f150a3a3c5598a27243a2a4ca4f93ac950b2a14a4f8e4894ff29fca4f92f0950f2a1ca4f8e6896f31b4438a88ed19363a8a596c02d2d7200b457693e31ab637dc5bc8c15175630645c88c1f1786534c18096d107061c5455990c91a3e297c5968d8296f32de45cb87e51ae72cf46024b7995da193c6b9892f167a376c368864f0b9a2d445bc8a2f1e6e1c5467f4f37a1c2563c6074df7805a24bc9f182fb075e35448bb8893112a2cf4b5d4ddb9126486a6b9c5cd1772313c5e883010f1e26ec4de8b3d2cf9356e3cc9261019220bc6738b3d21c5339e49782fb2d7e441c4444cb19e6e3ee2585c3b11f7d202635884af8d72054c384402d805a2fba019ca2713721804186830b0065047697180df293e008206fc4d9095e55a2016c0df16164ddc58580df115e016c01688a12942245491e94372bce1f7cab1402d9616037c0169675023a59dc1d58808961700b45888b0b17d928b651687b49623228448a8ea4961700b4b3a811d0752037c5f988098b9a427c327880917f61b4465c8ab116162ff2404c64f10112c2e7ee87cf1d1d2026404948917f520262e6909f1876312c624964b0da2409c747450988a6482208ec0df115e016c01683152cea08dc08e88a10122423448a8e0910be37dc91e8fb30e161d149ba80151cd2540c54d93f914f508de18a87a105164e5499b8861002e05641f2957923e9047601688af00b60c54284889323ee08dc81588af00b600b418a80df0a12224c44c811d274247dc4049297046e056c2328015276e426c1f0859d23ca204617e88829013056c44c9478846f056c44c881121021ae208ec5091132224c01688af00b60c54ab991f702b6047481582890d72152c925411d915e016c016831501be59d42848893046e47dc0ad83a9118219343cf889910124a5c2328015276e55a4ab683e10d76390c8f285b90e1640fc4418bed16160474b574b0b91321e141a28259019a14b407785cd226e28bc65c968b18912026457805b005a0c54284889323ee056c44c8cb0846f1e7c44c88932cea22bc02d831516162024227823690132c4494b83a90f3e0c5400a93b70aa220249a7931b23ca02ec40b83d11ab52026588801502b622642a886b90b3a4a5c1d4879f062a35cc31a8349101202ec441825119cd35ce588801502b6154435c859d276e4a5c18a834523ca0334993888307a209446b94b1188a204146ad4b0ba17629fc04380851bb5142601688af00b60c547c9939529761424457805b005a4e5418a8f932cea037c8fb8a8b112a154c98781fb011a1aec7ed94db043a0bf4385900727b247d42be8b0b09da5a1c45a8b11019e4ddc9df89d78b9a275a284c8af00b600b49ca83151f261424a5dc5f102b632c40ad8465002a4edc1f091e529e9527e0ad85f128f30c54658c0db19611426457805b005a4e5418a8f9323ee2a2c44a8508a8a30fa4771539590c60a2499b45098aa600b4457805b062a4c3c04681fb29b6401c8fa857d16165ba4284530f80321194afc80692ad147de6fb90bb010e021405151ef8122005c9bc930ea103152c8fa411d81b604740664f93914a3b346fb80432cc9037e01696a901bd3c9e3a2960e96b320745ac4d6990863e4a518c0670432335a27dd1f500da054c98940df915e016c0168d6910860eac8f980df09f60c5451888931182595c7939416a04f32e45584fe38fca2f02793c2172d6604a478b4a318f7e15c479344fb915e13ec02d490d9086403227dc39323e613ec3cd8899114a0c54486821728f23b1a486cd6910860e4c8f993d30f8e036c2be9027274513ee4528393062a31649e88ecd1d8e17bc02040df915e016c01684fb062a1e644869261019220bca7d87c1042208647f1956923ea01b42578465200e02142f880df14613f8e2a58f2789b215f49098a8a9ad30eac51f4c5987524a0251fc31523ea47dc1a4821901ca01b2486c799072622947668df7105e47cc6b0939489f70c54b3c8407121a299c62c84fb11aa544c51f44fb880e372c6aa884b109a054c92584fb21020a1423281b3011a12da62cca67080e0c541c991f3068e544c6aa81532101299e3cc88372a261f023eac8a12942245491e943725c500b60168bee854b1ab41f1402d94ce22bc02d82a510a200b43ea8c5918862284a508915199648f43a28e4898b321444298c59187a20bc93087c129f6204c40a8e490552056479393390be20c8c7f190070362527a3eac8af00b6299c152802d17da2fec5d38d6916b62b6c32788510b9a2ff438a885d10a62fdc3cc882f24c20324a7d8813102a2d4405184bd145e062c793921d0c52029451187d516ea0c144cf50dfa47a39a279cc09d003229148e491ef1e710a96457805b054a2acc5f98e8f17fa35a645094a1122a48f496f80a30e8a241a3fdd09b051d0a965f685cd14ce22bc02d8a271be62e9c5f9864f054a2e343f28beb005a516425e80c917ee1fec3c790df177d0a965f982a5205e1c54a288bfc854b2fcc5d385cd17d61fecaea868b07662efc44a889711420c045fe96e90e2a0a9486480ef17ee))) (q (q (ReplayFast.packedGroup 6 0x4bca9bac5e328ae143a793c6b90d6205ecb144d2782b2115c3a2808b011a3c9c3fd85ef062a1acc25b8fdb1a4d4d3ead681cc938f25a44e39520a69b32644e353378116021419187fa9dc73b8c47444eb8afa13aa993c5470d6d1fee3fd83e6a6270a0c41a88149deb056c77a8cac896f271c25b896980d225a277ad6051de9331e3ff953911d5320e00c80171c21294e5d98301179500b637692a519321bbc6418283005920f6663889d14a620f42a588e129361ad2663c89f2aaa331c41f88e0a61f305c6128c4b2686255a337c4e90a51008601080650cdd427635c815b07b2492c44f47d389ea1f4a812d2a709193bbe42891fa9d771684294466f80420b24451866e8c4f0c84a8a83df07ce0ac4a8f42c9804222bc16480210f1a008475d8685125a171c45d88a51dde189c8124eef9dde1cc40d28780a04b008475d8685125a22ec44b8893118a171c812892d213a1cb4398938b108a371c9f08153218e05fc1f04eef814e3bbc2325025a04a1cb4902812d218e1b8435491eaa5e31f043df82110432137c27d52b18f1e200294bc5470b0549e63cd879d010d492e3cd879d011137261918dc89d7700844578ebb0591486e2df872d110e0be423b93e10efd45de7ec8dc69d773aec3c680209d773aec8bb8f68a43323b44e588cca3ef225c44982891f21461e17e82a705620f7a88ac2b70441438e8cf94fd0d65428644a91eb0d65409e1568a8707c93bbe16988869d7745dc01090270e621cb4777892d0d12598445d90e31126225488a8ebb014e0b4c4438db311021da46e381530d6e4ec42ab801f22153aee44b889323c242840a98cd729c63aea850c897112a224c85083e70dca0a1435b93b12215409e01090271dde45dc8c3519f995a0a1413d9507010d461e80591e1125a1a24b3088bb1126225444b927902a64cc46458dc719ae04cc3df94e315824ec41ef86b1014e11941698775110d45de010913f925a4b92813c02123c224b4046808b02b249e445d913f204e21b437287711b8e21fa89fc0c920ce42049d88e4526dd3bbe7778020a22b5b9c564c7e52ac50b2656482c885d70bacaca50c38f320a0c41c8818a1474ec484ad1950f7e15d4036508da7c24af2840d06702b255b4a478084a0cf022c04692b0a04f0564a4186b32a764ec444c96a08043008445190270e7e24548cf50418886241a813c02102d63e7649790bc99232bdc59d8b7719213cde5798b3716e63242708c0450082192a6ecc0492db2098c02581df250e0f7a4f6c3af19dd202617885f3847a098a0b5c0211be200840b5811d2b25107e3ef8bf482d73cdc0108673114623041d58f37004244544f6816b0be64d34b3b9383083e1c2ca598ab11a9638449bb441f8ce6228c46091150bd2107c32286410236140427f913f0b86155c40445f3a22a19cc45185e90be61cf43a08dd91e1641043cd84d522153c2e3ce8f0a9bb317a4191815b01fa005406680d91b8e355c4e394e324262a443e34d57ab360f922f9c6450c8203f427f94df1e1641020b5c0211e6e19cc45189ed222a17a46ec8e051f3a1c2c39e874102d641049c1934d17e617cc6ab416b8f3e154ca63886302d5355e6ab8015084e0a2447694510c693ece1f48d489f3b17a420f86452a1a56ea7c9c88910fe0b5417e4f3793da505a779c6ef1b6139c640f8bb49c2b233c46695e3103e4d02708cbf724ee2fd2702c321218537de11096ae9bb724841ce4dd98ce6228c0648deb09aa4fb26b9cdc70f7d356e5568bd49a4f0a3c1f14ce78d72419c3594c9b884e2c1264bc1eb06fd2c4618d844f1de5088e15a8222952717a43208f5f0d612a1e15c842494ff040c70a49ed823a00823eacc9727dd0a96020804306f504761d98dee81bf228c7ad402d854a4fc2010c8af00b6037c3ea80df005a008461287dd14fd008606f802d115e016c4f68f9d07f6084410c892f19e25304449811d262613ec0ad884300422a1626c87be823b084493080c9105e04724f6c0df005a22bc02d89ed1bee2e4c3f28a7f967a300253bcd2711d527e653b88ce93db1e6493080c9105e339ca7d87c121c64b8c5608d6908820564a6642378c46360a06fc02d115e016c06f89ed062a3e741fd823708862c4490c83de846f00b4457805b046e121c84a4237805a037c53f89ed005a0e94457805b062a0fec1a480cf125e53047ce80df1c7e193c11b89d307be109c59e951d0da23a8c5118d0b13f21f745bc8c0e93f3592c7478c4a93a7274c90c42378c9e0e9418a83fb0692033c7ce8e3f046e2cf4a8e86d113f23a8c90c821d14460f7c41a8e052b6d27b60168e3f125e037c457805b13da2284221908d2dde48f448394371cd21c2caf38e490da22a6c59e96e693db00b471f80df115e016c5498a8713da29fe61d87dd1ae527b653f8a8513da1f7459e8c0e93db1b4438a8a9b13d92a165428bb2965b560c61d4a9395da00b2542c6d10c9e24bc5798b371796312c54283010e2a0bec8478dd916612a1e243937693db2cf436896891752303c5af8adf13d92a16368864f0b9a2bcc59b8b7317662f2c6258b9906021c541c18df9211e3a3c7c1885d12d62cf4aef94b9146e27648c349f99c7e24bc17d83af22ee22f4b418cad0856224c44a889721464af4359806b106a0ff40ac955d2b0e2204a7d92f12bce109c4fc809510a2) (ReplayFast.packedGroup 6 0x1bf28a4c26728a93d2644783c89e733ae410387430e5e217c3de8f391e9d13be84584e7102e15dc2774f3998161f943ee8b9d188e0bc43cc882f220e220a757d2850fc21f8c3cc882f1ac22e3a56ecf3911524722534c81711f30a9c44144ef859e220a255c39106f1088e33e915e840f12ac2f188f9040e1b7c3588d2d1236088c2df8a912c3a219cb04867d0ef912ae47c82071a5a05642f186df0d62246c11185c50b7e155ca5a83c388aa5362111c6df0cfa4d42103ceb9040e302c47c84ef1cfa247444b8df704460f0c94686e705f239b415b922514d10f0e2f186b10d6653a49bd85712292185a111c2071d7213bc48e8c0b176e088c375928d0dce0be456e8e6c84473ae410388f9044613bc6fb8be5123a584462985e30d621acc255813d2876508454884270b320f0c9884df79d7239f444b891d2c22110c48488652ae129a63f28b9c89df081c75c8bf8844723e4487963e840f081c45388f9044619acb294207840e1b9c277928d0dd6247417c8e6d1b8e4a12277ca6911f2088c75c9369040e1ba4373928d1bee3abc5528d8109dd3ba617b821304c913be458838109de226c51892849d5f1b9c94686eb0d76178c9fb88cf146208643ce879b07d23b3cb354df7840e1ba49c04a938b5e3aba534c2070dd223e475c93690dce4a3437586bb0f7a247417c8e2f270239b440e8dc711962a946c094b88f7b1f845f5422391f2081c94686e70446110c48e82f91212241c43288970b9254944444223840e088c373928d11f2178c942960d09b64184545847782b63bd4b3d86b90b32220c15382b10c69088e10386e9251a1bac47c8223250a5834ad587c684473ae447c92852c1a46543e3879b29c6085415486350f3a2992103c8f915263d242f188f90d661ac41038223123a38bc99884ab26f62a44a1d8a6908e20bec23b863fa01604c2255c5e311f21acca7483d987b206acae243d9923a526c2f186b312122194b0495c50a1e18540a6812b28b5088e1038f490bc623e435986b104464dec8459421152215c4046859907b212aca1293a727ca1eec9e944ab9126225c51894c900da0bf40a888830f7a43021ecceb9040e088c2f188f90d62422c54885990ae212aca10949b26d21acc09e83d9284a109c9d392c32a26227ca75863f02a2220c03682f720f622c45478bfb174e27949b38bd487b3224c4548c5f11622a3c5fd858718be363c6a5961f2b8e3ba466f4223840e504c94242078bc623e435986b102a605641118207123a110c48489071bee224c84a42238bc6422c9d194971b8e4182103c5e311f21ac47a486b302b2054c6568207212a492ca6042078bc653a447c86b11e921acc0ac8153195a37dc11183d90146150c2cc94eb00da3da417b8207110e23d42f1850f0c2a227c0f5812904bd37de4328df68447178c47c86b10d6605640a98cad1216224c44b850f0c2a04ac09494c10a861664a75806d04fe536c1ef822326c93d2647c96111e912a4e453866b15253d26a4d85e311f21ac40478a9101161acca7495c510ce023c22a8153233e242c44b83df150e10944b488fb85da522247cc72f0e8623ec37385c9251a1bac75c874511f253fc605886705da220c56ecdc715b923e639787430e8a543475c872f0e8623ec37385c9251a1bac35d949b0e7e4da4a63886705da3d2444188f923ca371c15682b705c6528445887e9070208f4a5c951581d20d3a47dc72f0e8a1d0c75c88fb29fe4bf45fc55139152514247dc72f0e8a1d0c47d950da5fa530247dceb911f6526c39f872f26d2178c942941326f6450426d84e30e8a1d0ca60872f0e861724a86881d1b8e1ef40a880872a2605e418b834caa274e04ae488b1070241ec11c82f104b95436433887f110623cc176806d02a249e4b178086a827178c287941301ce037484a879b0f3a2a2aa7ec7db18894a163ed8a7b8fc2301a47dceb914f64dd43a28eb90e8629eca7f85e311f63c2c9428cf709b6484c04352858a1e039c06e8dc7250a1efa9bacadd18154bf6433891d05e63d226b3c7dd18152b763ee8c4694f729ec56e88fb91f623cc44b88930e5e1d0c2f1910710fe210c6e381531ace4dd256ec7430e5e29ec47988fb1e921d147b482f1298129ee3a2874314f624747b294c094f7178c56e8cf724265b4c26d8f0b14f52b762f18add1e16143c07380dd1b8e1efc3cd8a7b8fc229ea6fbc8672bb1359e3a1815303061adc6ab93ef0aad2b7639785e329d2526c3a287430a1e185497e80e7025604a46b38df70b9201b43f482f715ba536e17b8265056e220a6fbc06b12d2534c6fb8f68a9a70c8400b828526f20f7a8a4c40d229153261d39280a8b71234a2d8490a98f1d143a194c18fc25b9aa5dc15719cd52e645895330fce4fcaa50ca8f1a96527e9fb8bfaa937243c72a545788aa515c04347eb9816311c3f58b9c9e5306fc79454898b92220aa41cc4d188e207c6295479a4de155c67380691f51515e19194ee88070c549dc840305520f929dfd3bf2415514618e8cc0a7df1d0c3a28018a7db1a0c90f53dd8bc61d0c434855127ba1ae43cf95b2a7c7005400c803ea77f07340be81810c2d4ede3cc9256a72b178c9ca53a181ba186275bc6831d6d4e56a0986169db3422c40b908b0c7e206a75cc6831db1240622e890103561ae4673801d003e12e475c538b903a)) (q (ReplayFast.packedGroup 6 0x504c3cd966a82bb07d434093d30dce1bac09780c302463ae42f1815d1152449411f8e9f08b6242c48388752856530211fc5bd0a66081e02494c082bb07d4340812f0186048c75c85e302ba2194a608279009214cc43a82071202241a103d3d3251a3ae4a4d86bb025e530417b906d0186178c453820682bb07d434093d30dce1bac09780c302463ae42f1815d011a530413c8049047e06ac4b4d3810d7108fe9e9928d1d72526c35d812f29820bdc83680c30bc63e5c103c50b003e186412380cf04c6097c5fc838103e62fec9fb8aa52026360419d8b39116105760fa86810bc63a7c0ae9413208904be061812303ea3aec11f891d088625a4484890710ca225c103928d05f20ff4897848f29a6122c00c93e3008a04bc2974ebb9d7207d42f1960d040e1f1c6db928d0dce0854107879b08ee29924b4c1f50bc64b0c4b4452b851e1f5a11fc0c3024607d42f18681047e1b9c295815908ae23cc35c91eb120e4e0443a852892d33bd40ad815d0d7114ae0fa8eb9018614aa479c15908ae47ac485452b8d02028c2de853309730124204c7e917f108fe2f186b10d6632b40ac94b502ba005c2ab804527c6170c295415d8b7a3aea061ceb9024607d42f1808f0116219cb0893d30dd608fcb15815d003a030c673936b05cf0734340945482bb08fc9e986e70dd6022c04781230bc641142ab84b9212a3ae40fa93d30116048c2f1823f208a1bac0ae9381298209e634082e6847f4f4c94681232c22219c75c84551216224c8ca94888247048c11f80e3063207d413c84e10e861d1400a88670bc6568c94682ed250622044798ec11aed08fe13c87430e8a048c00a88670bc608fc94686a90c260bb4204891d0896220448291e5112e123c24581170199102611f86eb233a526c091801b0e861d1400a801d28ae4a3417682790c26183435d81f509c2219c39f870b1d72178c3d18ecd12d2031444f88f3110e16bc293920b07022fe42048c5d8fb63172204c40911614e56024825e92d31384a1694c0847f1d0c3a28123002a07d413c84dd2282054403682ed047e138467b8867272a1494a1a88868c4f41ec4584409951e2a5c6a58a5128ea102213cc12303ea178ca09423f803a526c0fa815b24260c8c22a83e10aae170c2ba93fd12d1048e3a2874303ea3ae431384e1294207d431384dd09a6048c3a287430e7e219c04383171e724deca6386eb251a0bb4106827925064ebc11f8883233a407c293912aa98f07d42f195a2a94708643e34627824631a40fa41238e8a1d0c0fa8eb90246138431394a1abb23d3a313c1f50246134c2708eb90e7e219c04386270dd64a3430982ed04f208fca50844b29465302a50d19d294108fe22c823f05c5189e433812319ee07d426e84e12936189c48e82f30896221c48288810a4a225c4279525272940ce4548459047e0c741bf4627824645040fa84d3010e138475c873f0c4e4dec819817529422024a60c7e921055286340901f150f04d489580490769189e0fa868110ce1d143a1873f29363ae422a94d302a60a145438425233a189c176823f0472220c1da85272415048e3a2874303ea048c9f78017292f01149f186810a5d048e0fa85e3024649e434092568247219c2f193d3251a0bb4a4b891d089622048f2848b091e04bc0918618a92f3ae4a44d6d317f120261cd804910115156a1683b50269513e5db8c5329062b62a15c049240950963a287430f42005c4358b18a50747949414ecd91523b32a0fc83f24820052a09c68127414f76046855120894f4e10381f4a607116498153cf842a09729c0c5a10962339a7f4c3ad1fd14bf60348547010a0572961c68103e944be22b815921353ce68fa94d29cc312c481f45678ace15843ad4d2d97ce56645dc44098eb63102103c5e3225d07d60fa820710be10247308f391d72178c36f8d2d1d52246c640842b26a2240cb0e94ff11265004417944e83eb081c42f840903ea1e644179261220e20543e08883059e14420faceb91cc2081c79c885f0bc607d404693510dd61b9c80085c910fe23ee48e8bf883eb3ae473082071e7257ec629885f08122f942f192c30d761bac94686e7200223ec2a8953503ea205c4498bb704ce39f44618427279d23ee47d94fea587081c79c840925854896225886b121110267308f39040e3ae495f8091107e1024793d24129fd398679c82070bc63c9c36f8d2d190210ac358854b10be246c9a889031126467c961882f289e39828cfd313257d3c9e79c820710be467c97e92251e4e1e644179261019228c47e687c1102a31c4a91944f0a2148962f1808d26a21bac94686e7200244e42e48883054e0ac41578c8d1d9e0212793d2fd233e081c42f8f3925861bac9469001244a07d689c85e3011e15447938089102e07d40718511283d48961038f39233e4b0c3759001251a4894aec535188561ac4359854b029a4004a0852fd840e217c8cf92850f3220bc93091070f822054441851105e22b02912c20710be3ce4912890b112650aa961c5e308565004ae252258bc64f0c16994012c021bac37390012911467e75c82071e72217c95f883f00d620d498985c91106224c17b91891215457e3cc9194907f21a42a88cd327b91026374883f0812238279ccf390e5e1d0c75c915f25fa3d3a2d8c7910b61457e79c872f0e8a1d0ca8646fd9226) (q (ReplayFast.packedGroup 6 0x305a10fc21f0e8a1d0c93c8d6914623ce427d40f98142031439f8c5b17da03e413ec62712fa202462f40f981421c2c39f8c5b17da1734062850d057a2a3c5468a971a2637f4528895722f643f4a1f8bf301f21b4490e875b0ebe159c2c485b5031e321207cc0f917f50316050873f018a0bb20d0c7e1180903165fc873f081209f40d0831508aa0edc0508429064e1cfc62d87450e861c2c942836d12fa0e048f980c51b920f7c1f39279010e47d435491071086136494b40c588aa0b5c1678e791a1e03121b6c5cd151e2a3454b8d811a26352c6fe8a511aba030ca06943f0da248747c288cf1196159c949427d814209f20d0c73f01420684176c7bd00b506865fc873f0812028439f827d18b60684313897d05da317a0d0c74306da068405080f90e161cfc13e8c5b151e2a346fe83d90185068644981a124f110263f08c0087b31cfc38585cd16a250321b6d28526e90bb611e929c81f3115407c929e84fb3e9460d423f951a37f44ab8bee843f219c22a815b1b9224e416791f50b86220c8f28575242507d66a695ea83430074050845502b60c8c73b89c71aad0316805868d241607340ba817d02fe4b5406283e082bb085c1d380492d610316062901e825f1e24acc40f999321aa466240c3982a30148178c22814307d4050872f12365412050c0c310be087c375928d2002028448e81a08143087c94680c310be1bac80091392afa057409781f52ace526c2f180a101f20bb404294110632038c06681af1216224c21088150a223b3a07cc0a103ea030c42f821f251a1bac800827d227255f40ae956729364904a0f83d927c60114309860f0a5d028610f928d0186217c3759001227255f40ae812f1d7207d4ab3823f05da0214a0880a11216069422d90510d02037454340a1912e03e405042ed818607d40ae821f10be4a343759001014609f62de855114d108fe946885f0dd6400489c949b1d7220fc8cf92410506224c44d809d27c6205c48586ad23120f9417b94e304bd087e0fa85e32b46178c0618c811d720574097885f26a2526c73480170d6604f4550842b0bfe087c48e8909084e110c532926524022074988421f8bc6030c640815d025e217c9a880a282bb04bc75c81f50186559c42f949b0bc6022c04896112c56057435d86eb251a40040e6823f2afa41bc13e82ed2b0e224c44d87990d5a220c043890b084e12e41b6841d057607cc204821e8973199c78786450a3a542a204c68101ba028463680ef0702102423b8bb717ca31cc629447798ba22c2204d06d151e2a346a589cf06c22f445d18d47177905760fa812f018610ac0ae42e78fb62f820aec08b02b9068617c8880825f030c09781a1251a1a9c837412f83ea04bc26984e11d721d143a18f611e9d08fe800944c840f21ec1678814834307d409784d30e8a030c0aed295242a5684043412f8e8a1d0c75c80c310be04bc9e986eb251a509486886a7200255f483788171e9e02749f18511054e097c7f6412f8e8a1d0c0fa80c3293602448f7941f27de525a091c339170d030ea4d81f50bc6048c061812f2c22247417384e109a613740ae840d040e1ac435c86eb251a0be4718823f2c124ef4247412f8186048c0fa85e3025e1bac94686e705ce1384269861307b20684454831327ca4a0cb318409284221943d1926f26da325a204c8a903ea178cb15890b11064f042de8e9e8343048c061812f0dd64a3437381f505ce134c30983d91d7213842f181a12842219c43286b92c120db674584088343048c061812f0dd64a3437381f505ce134c30983d9034216f49d3890b112e4a0cb3188828343048c061812f0dd64a3437381f505ce134c30983d90bc6339c23b808b2782055c0d0808512163a2c18b820d06da4adc1a644778bc6134ca3c8ce70c261b9c94686eb039a3cbc74f912b25060bb4293888287b307d418a93b9080644bc106815b039a00fc020912a85cf07d463480c2825f531c061c12303ea526c2f180c309c2134c26e812f2c2224740ae82070d621ae4375928d05f238c49fd9609047e4f040428491120e123c4498897256e0ad41d69364840f2474a108a910b7a38c443f82f9109d057648e961103ea13842f18df708862424a1d88650d720564aec412f83ea030c27081231d72178c097937b02ba508443388650d7249bcb0494c1009244aa0aec0c302ba1834375812f26f607d426984e102463ae42f183d912164f040e682e7040e4eaa173c5e3274e51e417343d981861834375812f26f607d426984e102463ae42f188a9298201241ec808d0b7a0b9cb27853087b3178c673947905ce0684895415d83ea048c2f180c30d622a442de85a109c23ae434082070a6104be06181230bc604bca10886710ca1ae40ac80a2825f07d406184dd1d72048c967812f0dd64a3430988f305ce4b3ca4d81f50bc6057422a8a4524924cc40868323204e11da0aed2cf2ada3e5c086412f824607d406184e11d72178c3588a910b4216f434084b90a61030e0918eb903ea526c2f180c3025e057448e8e2f1d7621941ec86eb251a1b9c17c8e9f089a241c44991950bc641b434081bf0c32124424780cf07020eb41f487e9289d0f662f183d90d653aee48e81f50bc656fcae286eb251a1b9c17c8e311d3d08fea5d8e9e82bb4f4c373928d0dd604bc09181f50bc605746e39061232a) (ReplayFast.packedGroup 6 0x2efc5ea86d1095e0c2440e962d22ce5b2ca5584bd1a5b085c3e3460f8c1e2fba480c15908ae0f82307cbbf0142316c21489a92da60edc04a803517e62fec5fb878f0da2183c1c08c5f295647cc24e83152992349c9f18a3f112622642a189008c1f2d6c56d897d2c5a2a3c1808d131a96233c46591c10c1d343e0a99606885338fc2148095006a22a41928cbf2c7531a65468dfd0e2e31a481785b49203227c48086b8998b0aa41474429814210a4662805a9203056c9254429812a00d42148cc5120253f2214c095006a10a46628901043d10a64d48cc5085133a662f8d0e885333a43c784291a1f41b48e54901a99e10a4487925d112622641928901120533a62148c5e998b243c7594c5d89f2317265ac78f1701325e10b933e99130c048e54c8582b2115c485889521421bb43594221813a0882255c313095531a654b8a51151a37f438b917b031e1d8a255c0ff09552b5601e803915aa2caa62ec71312ad2e066118bdf17921734afa412fa5c6005400c801724ca579c2ff85cd025e29f25bacc0b0992311a04ac0a100420252257cbfb177e0c248318bee812b12bc04a8f4d1cfa02545fc4aa1a8f246f2543cbd90cba2f7a04ac09510d612bc01a961117de3e5cb6b96d2935302845f64095950e12bc047803517022a8443396112c565b4c3d18a87006a219c05084af012a2e047cb82d32c22023c5f68a8f1a960b74b698bfb1352207444187e317e62e343689475042e35843e3825f24f2149c5ba4b81ac222fba5bac4b501fa3422550c8a70bd2028432694b126ba191427f9478950f12bc01a845510ce58447cb8bee94cb13fc93944af806a12bc4e3d61117f11b4e6298c4d0f1e17343688b7b167e2bec623948324ee418c552830d061637cc019823f12d62dd467444af8c3e028404a8c5b006a12bc369883f0b9a219cb08962b17f62fcc4e387a3151e344c532921d14d320bc3cc8cb48f471e9445887e10fc6317c45883810f462faa532cbf724462efa4e3d61117a923ce2e68b5117be30f49118bc8907f58445f6473fa6d61aca257c0a1012a023c01a809108aa219c4858893112a1b4c39f87430f7e2a442be84ae8e87371c421815321411cfe04790e30d62054c54890948da700d4b0896d28c1f209494943c599ae0854036423f8e2e474204ac03501290886189940a812b219c4878095239a0b4c4408ef308c103160f28220812b219c4878908806b028401087450e86031400b93ef002a392439f92e301424eb43858f4f047e39a4a81803523922b7445492650146502422485ff151234fa01ac0a1275a193c00b8015013a028c48e87db2bce00d445887e3070a558c2ff82fb1a2100d63278095006a2a3c5468a971a26294490e8ea30eb616bc2798dfd19ba439c53e902f078913ce42f90f888ef22c43f183852ac63dc42ff43c58c9e17345478a971a262a04528921d0616159c2c7423f818a3d3c3a1874501464f54aec40c58142008406240f980723d02062c0c510d603e455f80c501221cfc050805b01f208fcafe821e847f08fc06280910e7e028402d80f9078a112c62d886b057a1c2c2e684f3123a0bccafe857b1102221c42785af070211dc5468a971bfa29444ab917b21fa1d6c36886d28b131b442e68a8d152e36046fe8a511f0a255c8bd90fd0eb61d7c2c4860e89e70314048873f0142016c07c87db2bfa30ea13ec5cd151e2a3450f8dfd0f26255c644917a847f0284062809101f21cfc02d95fd05d903e6050873f18b6031404882bd0e16016c13e84f317e62fbc5ea8bfb0b9a03e43ed883f174e2e04b6d40f997f62fcc3688b1f17de2a3454b8d81047e37f45288f8509f203e2279c0a10e161cfc062809100b623cc3f087e309e62ffa479cbed17de17345f98bd5177e2fec1848f73174e20fc547823f0f96287a41fc7db11621f8c75783810f4509f606295c104f913ee0c78f4084fb21ac4878d8a818b028401080c508961d0c39f80a104fa016c433891d05e639f42bd8881112e4a9ca9294952ad509f6050873f18b60314225870b09f6308c71f8867123a0bcc615857b1102221c40e884f0b5e0e0413e88b089f71cfc0508c5b018a112c15e870b1c7e219c48e82f3157e15ec4408905110e207444988970b5e13ec427838111622a5c41f8a51187a578c3ad484f89161244953840d057205fc211483f8b9a2a3c5468a971a2637f45288d5d22f643f44ab943f0da609f45e495e915011b4e6208bd109f21d6c3b180f30da62da227dcc15183a2f0c13e88b10fb60e041c39531182e10869408b9084fb2a3c54b8d4b14a223343b183e9221d03e68bd860f0ebd031605080210e7e2fbc39f80a101f2016c0628c5b0e16108413e8bed09f625f41c087db0fc61e8e5fa8b8d05e2085c6bf44fb951e2a3454b8d81047e37f4528917b17ee13e401e85cd057a1e3c50f8bf309f61b443af8f850c1f063c5b444fb85fe03bcb0988a908b212aa279c809172109f605084210e7e03e402d80c518b62fb42e6827d06db2a3c5468d4b06da30f45f18bb509e6313a1b6c78f1a5a0db425cc6d128e9108639f80a101f2016c62d8867121e10a42158c5f116210845fb442b9152575a210c0a101f210a45f685cd151a0f663c78bd52b322e9a1b6cbb12b322f7a07ccbf90e7e03e45f7421f8fb6309207cc0c501f2087cb6942ed8fb6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x157679993a71f2d12de097802d114e00d465f412f805a229c01a85e9012a07d4097855d096e06bc92093c31a12141c282455d806a57ec0974507820246f2097c02d006a02542f488a703ea04bc25ac1011a6504be01a802d012a17a445381f5071e241c7cb891d025e21bc25a84ff154112d6b698429896a37343df438f8bd206bc0d589691a1107d600a8c82825f00b445385e9012a00d40508ef503ea241c097891d19060564693801f19cd07d6453845726f20064708412f805a229c01a8324805b0284016805b005a04bc0508c5b012a00d41c7842910d2154430788c312064f0c2ae8449278e498440688992576405c0fa881d10f621e47de8507107a22c45478d4b235e509a41ec3811f5641ea406c55110d202849ee8c810d723f6c0a8900124bd07d62a88869011a206ca9a95f90a2217c49ec81f48abb10a40978035012a00b4434860f120624742ae460f8aa2224c44a961b10364f7400d828c8abb4e9c4618893112a54d2214c12f006a10a4307855c8fab051c0e883ca8abb00d404a812f085222a4b1d84b68853028401a8095025e00b41c787d50aba203441e8429089a499400b8e4923924f8c7b987e32476558c1d0849c885304bc21487d4907b00d4b0b836a901b4eb4226836a8fab04bc2ae879901420e3c0168bed17f62fcc5ea8bbf1ee61f8c5d38b8d105e3582307c44906d5157604a96d30aba1134aec455d825e5b4c214c03506d72474a2441f5a1824d52016c12f012a00d4050836b005a3c9c434855119a64e349c786b91fb6054c0ad806d0aba2a0a016c42903ea53fc8338457005a32122aec79f26750dae097803506d6183c449889511fa15742a893eb1035183e09780350aba21a42a88cd3271a54d435c889b02b642ea2aec36b08864b7a1b5c12f0aba224c44a889706d621a480b8c8123ca4cecaae436b8aba0e3c01a812f0142025442f90811cd2225c44a88931f220a0c95e836b26761c222aec035025e12de42f890a83eb10a443481f5120500b60ac948f005a02144068dc8805b00b441e4429912a225c3ea955511ea3ffa1c7c0352bf604ba0fac55119a64e349c7955511aa0a0c40b412f814207d402d81f5025e025401a84431cfa247444a890910ca0e3ca7f41f5825e00d40fa83d9923a38ba0fac12f014210a462d809507b212dc6088c2318562f146138bdb1ee62eb40fa84af1b7107d661281f50e7d12de1ec8429025e028462d80950d1e12dc2e685430c1e157461e8bcd17c60c247b98bb5095e2e6c1c388b123962a3c3c288f28abb17342ae88b10f1e1f8c3f0890117922e245de84af2db62e8a480c78f0702173448084af2a522e5c18486d1133e418c8b38a23153e207425e91c3119e1efc0678e2692030e0483c953305f61dde7d596d90e87077c123455d8b9a2a3c5468a971a26352c5358cb51bfa29446ae921d0da2564456a91c31196233c412882702de24f402c8a1714221e3c5408c5d18d23d542ae8c77252609bc42a88028c1f427c39f8a8f143e183c5e6830917c51cfe48e88b107021fa417d87db250a38c4af3844d2dbd183e6a58b81143e49dcb284543989e2f445f3878f0612472c1c383850fb62e7c5dc84af189112de01a8095014230749af8bd90fb6305c2559031095f0bec1d08d1123e6091a255c0a117860c2448e8bab2a620fbc45891bb151e1f8c40e8d4b1b1e287c5c89201119e337c2e586bb03e61ac4a1087c687b304bc04a803508860f6448e890712122254432838f25c50f66050803518b610a4097836d088602541ec84ab123a241c4848893112a219425b84af0e861efa257c443123a24244288907112e225425783fb07be274c66d44b781422a4435c86b102a63cc2257c6d10b9a427c25b8a8f1a26470c6a58a1f095e233c1978bb4896f22c4a5c838120f20bec6ec44af943e398c52944ab8886025401a891d120e242444a8865071e39221ecc443012a00d448e8907121222544328e69071f05648508ce70a8e1ae21b6c48720610a965e28385175908861c28c8882af051c1e5412f97f22fbc30784b7006a26a425780a10852316c04a85cd02ae22c41c0812f054a1f6c189808d006a22a411091f3271a4f94925836d01f63b1a1b6c0a1071e085c7ed927b28b9088604685cd006a028484f95d30fd24a149a08cb910ca2a942de8049145e289c110436981ea18ba152c5cd06d108868e18ead019e12f43bb412f98b622c41c088a9025e0da418991f3054a12ac11042a59152116c980801505490da653a9475153e0f645fb412f98b622c41c0909f2ba62a9454f89b905fe0da4097845b28dd0da645487db2bce116c25541579352173430784b7006a10a425780a118b62a3c1b68d4b2ba6055c04683690d761b441c790a486d302846a595d30626344c4548095006a470c75688cf11962fcc43280cf097a0fa440e8b5112164f5c2a183491132492c1b48fdb019a0bf40a888830b721c220abc0a11a96574c04a803517e62d4444c879b0f3a339c54581572b85183e2148bfa8a87183c44c924b0d661ac40a885431b8e528c036460fa7ca1f0c108938c871f0c4c1c7928127ae226439f44b7895e0d440508429012a00d496784530636219456e8d2702b224041f384b7080a07840f381ef19ae39e41c787e8895f0284214860f17ee2fbc62d8bed0b9a5b4c5fd878f17e6) (ReplayFast.packedGroup 6 0x4040208e1914891b4e1b983ad00920bec13196d903be1b4c2858d2301f608f452284fd0bfd142e123808f0116142a369c3190626091c045810c8bff01040868209047609821b9c049075a34a43698049075a04c41b98897069608242ff808b048d1b4e1d6889706960944104951b279601240e581bf08da120c7ba86d3026e19d439f808f047a0b7c456802d0e9a242239fc09d0b6e1cbc29685a90af51cbe2bf88888da70dcc123863785be15ea285c50b0c1f007408645ff875a012491a813118da18dc1b98687115a091c016808f0e9a58422a1cc1b179e30a43698c3e896f167c2d58780895f0e9482e44778cfe49fa230c0eb07561a0c945813a88bb0bf416782d307bd0d86208892511b907d695a93b6833b17d401041918322063c1b0412f97de194c5f640a196ea306a048c3e92bc900b60508021005a1cbc0978091011e21a423b860f1236240a048c54308ba00b4397812f0e8a07d405084b708c202440ce8bb7112a3aa4b1a9225095e53fa2a1c45d17f112de3a2802d0e5e12dc097409188ba04bc0488f2688bb04bc016872f0e8a1174047886908ee183c481445d825e1d142a1802d0e5e07d4050845d244a217c1b589032b7e110c44993ad25c657dc329873f14522a3222ec12f0e8a11742a1c02d0e5e22a425bc85f12051176016872f096e028442f8903239a242444995f70a86494422e82d3110e171c9424543906a2d1444044b7805a1cbc42f8903239a224c989908c895f00b40e1840d07461232255c2190f8107d6016872f0bd2229c7fd87a303ea06bc0d58d8d1a121ae43368f5e88ef1544434802d0e5e334c9c6908d0d7255f4ad943c3828e514a1c7ca8f12f904be016872f025e0e3c3a2886513fa24241e1921b274d0f0e3a2802d0e5e0e3c43289090b7e0f0c22192eb0e8a0e3c91e8865005a16fc44a85ff05ee221a1c7c12f078600b439794ff0e8a11dc1c78ffa88ef04bc1e194ff0e8a230c050802d033a2edc5fc8e7d2c6a070c4498de3173a1f943ef8c0b188e171c6b48a312ba201b2097c02d0e5e1d14097847710ca486c484447788ee00b43978745025e576c454923c825f1d141e1802d0e5e04bc2f488a71ff60e3c0fa412f8e8a0f0c0978bf709561f8c5cd44ab92021134257412f88ee1d141e1802d025e2fbc53a88951b724b8c01681c3089a1cbc17d848f0fc212ac600412f88ee0f0c3a2812f0a8512ae2e3883e8843085466b412f814200b439784b711e622540978897112629f4210844d038656fc42884ab0f1e21e41c0849110ee0be4b204879805a1cbc4be91cb151e41b41848d4b14d6398c4e38bcb103a28c43df93e111a912be17d862e895712ac1c08d6b2a5112ae3c78bbd005a1cbc4be91cb151e21e48368e630b8e2f84b058a3127c104be016872f0032005c0974421805a1cbc0508bd9275a56fc42884210cb2553c5ff4421814212ac458873f0fc60e042109530895702849af802d0e5e2a3c3f18e631722305c25784aa94fb2f545f68bbf06121e3c8e58ce9070252ac94096d291e723cc4838a7d2a6e499404e801723920c249f1878f23961f8c1c08d292ac529f605181a51c561ef225bc02d0e5e588c25b80a294eb4b8ca9b8bee91e74eb4a9b8bec91ab512c35844778e8a00b4461847711e63fea23bc4770e8a0f0c4618a75120117fe016872f11a911de3a28a75078602843a288c325c64eb456e80a30ca617fc54784770e7d17fe3a2802d0e5e0f0c46180a3088624244288907112a224c2a180a100324eb497185cd0f1e2b746a58a6b15021f6c4e383012bce20742ff92f10f7e58e42724a75805a1cbc2df923d10ca21fc443889505664f843bf86b10d6605d4b0349d3904a209c4af49c7805a1cbca8449a99152114c48349018032005400b8a7c91fb30643298c268a8700b439787450a863fec1c788f38ce2333241fd60b23ca22222a1c3c30e8a20fc05088f30a8622a425b90de8a8730ac60e854317f523ce1e18745107e00b439788c31cd216fc91e8865110e21fc44a82b311ab4f843588d0f0d65230e016872f08ae0564a1b90a1112a1b84359483f907e11841e1802d234a4154aec483f805a1cbc23089070dc606ac9b78cc92a750f0e016872f0e8a20fc3d183c3138d20fe4548459120d1e8e7fd82e11df10f0e016872f078658445fb43c3814200b43978745078620fcb08886712120b4c44385c70f46197c3298c008f472fbc3d18879177d1e8e3d1928490f317345478a810612587a1e1c745005a1cbc1e14461912a00b439786e308c1203633886408e8b246c016463591261f02317c1bf2b99157613883c6896f22a43a28f5c8857219c215402d81420084016412f802a339c822801525fa155a01ac9bd0c5d00b601a802d114e39f45fc409582b2339a01ac02d114e17a401a812f096e18d47998f970aba203404a8d0925de3c4a41ec8451105025601a8f331f2e11242f4808d114e025405085010b42140c2cd90450d621ae493793c71fb639140a88dc711061f1c17e825704a20dea2aec035005a04bc31a8f331df224742ae4635825e2034930802d025e18d4221883c8c6b00b440684b7025e18d441ec8651f2d18d645385e9006a4274785854d0c69203601680350bd2229c406927325092036097802d0a024a1231ac095006a02840448cad1fb60a3ca73934d0c69)) (q (ReplayFast.packedGroup 6 0x195c3af4e49807e1ce47414e3f8f3220dc71ec8db0f7e38b62be8dfa9c4f2d2c5bd8f7516bd386622d803e96db237c37c8b6c9c2f496c4dc4e11a74e37de48285ab120d378e04784649bb3185430b857f0e0512b625687be9b370c5420383ab23c60d1c1a4802101ca036c6cd82a900da248446e858111bd366e18a8407255247fa6c9ca1d1a160faa6c6c82707ea23326c5c6d91aff209446545678ace180269bcd3700ad00fe01f956315921f8ca7f4d75906e1e648764d5d8d42157c465403f802a028a00ccf25002f2da43af401585f6006400b8015007e02741d68262859b2bf438f82cc9a9b1c2c8164ac981462cf456496e69a572d445174ac9813a006400b8015007e34ac5644b498cfe2d22699c68521d134a623b8d748bfb17f419d4d2790823a6a691cfc11cde1a6a43ec92920391d0e3418049243e3dd41d98895277e0234045920510fa3eac3a182649a23061c3834d0f8aee15f43bf4d09983e1b4462b4ce986264a02673c411108224a446e4cd3956623c2666c8972a2132d68f2879f0f8132b62f284db0c3647943e247ad805a2f1c5f88c3310be2afa2a1cb6b005a2e0a004cd4b1a26173c48b88cb0c020a8c0b7856912b6251c02c897b140229e465a800901aa0cbc6568543143d002600480ab0f5932d668985cf0c0215a450e84c9098220b465680d5015602a450f87f7240532b668986010ad245942858c8e99131c543868bd3005a2f1a642c8a31d6d320e2be8704990319ec4b84c6980ce1c1262ed05318ad2e066118c2b0d8230825bad4c317a12d563608bf0968b308c2e68c1495bb1c546d18cf312ad2a8638f8956951745440168900814f0f941ef81ab014d2a0e21383df14f92406480810f182129f681c8bd494eb41645e84a29a06a315a4fecc31186e207c61949c7981a13246244901821e3e8a479cbfb0d8e2fb246ad03920e1230e39a877890f3426c76d83e08f17232c467855f02ce4a4a3bbcf8917a91d36a11806c8e8b1a0c2f393a08e7f42bc61c472f843201b224bc497099d18f679a8c3718821af460e46378e664b422a1c78b0f2a20b2285cd79060a20b41b9c797143d0d162768d9284a306c42ff42138e4a57fa08cc4d50a59011602184110eee084c3408687075a0bec71f8db12b4a471c2bc870080870eb402280cf00860c6417d8fab0c6e0d22021c3ad008a033c02483450412010c69440fd89a2094400c404381fa0eb402280cf1f9206fc3bb873f0092010c2688119013e094627e88788233010c109868b0d0e03f41d68045019e3f240df8373068a094431e81b70eee1cfc02481190d0219d43268d370c760af416f902b0a16170c44184b30962207441985810d62150c83986d31e6a232c5548a510ebe31ea31ec2130cea1a1c07e8daf0c76023c16f82dd0bfe242a31bc045019e0d14128837301fa0eb47e487770e7e11b42418d370c6e18ea1a2c0fd075a3f241a7847f2db10bbe17d8faa808b084c33a86810d0e1a2c32680fd075a012417784ed0a46011408c82fb068a36bc48e8f630c750d161a2821f18510d161a28c1b18a630fc9a486d113ad0d161768c7b0b9a0d145178d130c061b44a1343458fb64c3a022c21305de0eb402480db024a18f423c8209068a011427e80191a5209443a2824688f30becb6c42ef85de036c3bb83ad00920bec13196d903be142a177c7770e9a0bbc04780fd075a012439f8fc905f616dc1b9863b0a5a34dc23c872e8eef03f41d680e5038a3f223a6c0fd00920eb40df813101160becb6c863b068a1d162238f288c770eb43bb42ef875a012431d80db002a1cfc1778263194a170c441857f0a5918f607e8049075a04c417787a3068a5b6231dc049075a1d14285c3ad00923ba403683ad00920bec2e18fab0a5a1344021421381fa0eb402481370a163fa406d81bf0c7618f43a2874d0426481429785771dd201b2109c0fd1fd201241d6813701b6142c31d863d037e1d143a6804500322b1490296af042620fe2e1806c8e9b190c27f94d08c7b03f402483ad026e036c1d6804905f616f413196d90a62077c27e80428c77012483480fd1fd206fc02483ad026e036c71685ff0e8a550c02483ad01fa3fa40df87451c5a17fc09b80db0a1618ec31e474584124bec00b463d80920eb407e813701b603a40218dff2d92366a31dc5ff003e00642f58b55158a5abc99195ae8bff1d3401687528be71604380450b875a039408ac1c518d9043e2e785cd184103f608a83ad009203f4046810101fe06fcb648e8b021e007c71e410f822a0eb407e81bf18da03fc02481af2d5e0d1452440fd822a0eb4024810f0e8a03f4522850109fa17fc00d80fb048e34a207ec1150e8a0dcc1d6804905de5b641318209047a142c07e84ff0c7618f4708410f822a0eb402480e901b6039408788c3017620fc29784fd09fe291408682ef0be5230e00f820923e6385c00b85ff0a02366a41fc0bb09a2103403682f5107d21e62db852c8da73124310c7db18a504669eb96c8822b04641d6804905f63eacb6c81df107e103410481150c42010426880490b861b4c2964621822a0eb402480fb0b861b4c104852d0afe0bec441862104c520fe3d1826309120dc412347a3811e022c1778263013e12223a2c3ad009231b4298852f038a15dc39fc40d262e01b2369c3ad00921b4c07e850109fe) (ReplayFast.packedGroup 6 0x2c3c0c5844701fe44542468491173e0fa40c382b108464f8418d8da7172a26d44548b9315422e82289c1cb221e2e1c77a8513007e111c07f848d06ea2df4343867d201604c40c180ed003609025bec1cb23624b4a550c71f0baa194c3638917154a2a7c5138df31a1635bc8b291371cde3d02289cb9f03962b2c5a585bf21de1e0c3bf8b8f0c9a19c433e870b0e5a1ce45c9915d17222e545d086c70a2629045528ab30d3a1a6c46788cb15ca39bc2af819716f9144e5138df30c02144c5504ef58396443c88a9139007e16fc3c1877f0ce219f438587390b4616ac8ae8ba1225e123477a8401108e2e2c963830321ad44be3858427087a44bc4768b8b108220c45598303173245468b18b9aa273104c91c512f91c611aca5351158396111c77a86f7108e236a887c2f32655438e4548e2f2a6e438a87ccabf10ca094474950ef83961a1c3c150ed8de6552a4f4c3cd13d21a82874c23114ed439e49588e28be7237c2f988dca1c71ce401f4f519d1a3a9c7a8803ea1332eb484c8715005a2eea491c92325c9437e8f4869c895b03eca6f84ad010943460d985fea183236c87788dca1771e7410d50ab862e0c6404250a181ca42820fecf7d03f942861c88348909b21342554e5f8e72397a84ec5ab0bfd42563978346a09f0eac9624d75999215f46ba4e5f8e7600fa4f4ca1313d10c8e19180849bc7169c0d8803e806b00d44dd4d6587364be2697d2871e51272e33d892d1c39201e3cc87bf0f825a5c56090c50b4a2052402c28b0f321efc84a90c516111cfe3cc8e051bd61886885832309b6021222fc86110c600fa202c4ff18d50ed60468de2875f20bc800883110c6201c430886f10e6201442f803f03560694202845f076a312439f83af06fa405c12391150fbe2e7c12e83b30c410ebe62481a509261f7c5cf9427075e314a39fc46906fa378472f4469862a0f921dac85f10624004417880510c6218401f840508be06940d5887310de201c428881d076a312c234873f06fa272c6f090aa93972fa41be8c4b084e2eec3ef8ba1075e42ec913473f906220bc431880710e6217c430803f03564004402840508be312c80b83e5048e0c5488a87df17424e549c444699896124c1be901707ca091c44b8315117a445462a825d209d0ed642f8831200220bc402886310c200fc202845f034a06cc0d5887310de201c428881d084e11a41be901707ca091c44e8897062a1ae488a83b5117a543c35d8e412da641aa1dac897076a22ec344868302561bfc0c443b5876a543c12f86bb024e0622234c1a510e621bc42884270882124c39f89cb08d220746979227176534be40e87db1a5e0ebca174d2f8fbe20749138b8693972f843ed8be5075e51f239fc851103a109ca8781a5036606ac35d818926de3904075863c88d334bc54f445f90de117c4e584690e7e312a4e5c451088e2f5239fc86f08be11a43ef8ba1073a1d32234c44710a22074213846911d6272cae34469834a06cc0d58851103a109ca8786bb03124dbc72080eb1e69117e62486210fbe0e745cf4405834a06cc4378851103a109c1f491e526de3904202844708a210746b2909c880b0fa421390a12182101422f8469118a1a0c39f445f884e117c39fc63d0e7d1016202840f06f9430662b8c37188231245e8870f11e21e1c55890c1143e0c241808be7080a2ee2860c5d50b9e30ac5128c1ca1772a7c68588eb0e9a50c2850c3e9084e427636988cd153e342c47588d398961d363ed8c548e7f47ec6258bbb17a630e460f878706023aea22fc42708be41cc5f98bfb16aa47ec469874d18962eec5e98aa50f0e0c0439f50959132423640a85a51031420640a881b0aea15522f6c5ed0bd6021282cc1b3007d0f4e22783d2a0ab039c0c38616a0a71a0c1d580e9026d414660f90458d0635f26edc6bd187134c60109072924b24847ba40df80421bfc49080de88cb0f941ef81ab08c9037e82280210d761bfc6cd89251a62037c4808ddb1eea462c9cb88a117de2fac5d38bf1177e2ff478e8301153628bc5408bf51c7e2fda822c92517d934c669888a11eb534c601080df20e5249601086ff075e10047d789250b021c040c08d309dcf1c3c77350398dd6008281ac3e12a4a40ae0bd806ca04f19ec7c486170a3603860708084a03f10041ef501d991621e24a6c94d249936f66de8602a02f0a2cacf4fff90ba10bc4754ffb8d8245a47e04fed979240b45ef4fbd9266573a117c791045d3e8e226844b007d3e5e2f385e5010a22646c24f89a4da4b727b9c7c10f7e0864271806c9ec303ac7aec6f50c2d3d3e2a2803e9e9b232c62b4f39980a1c3c607474d985a3b8c61545f188820f7a2f7c441007d021e2f885ef010b0214043408987424174206874c810f0224043803e9e67053435b4f2fa54e11042474f2783961a1c7f44f1398361b1c61a4f0f964254ac63b4ef59256346c2464ef398a63b8c62a4eeb9a3240b2774cbdb06122f1276dc39113693b3e3878ff11cde475a766c91b0e6a2422760c7e317193aee2e790569d732b946798afc9d674a34ad14ea997fa00b45f84767809244f40818767034e3baa74fc6c11116352c50e88cb1d171fdc34d47498e921d1c01f4e83a51a56e273ec039007643ec58b4e6f91d20b2c4764e698d8e109c0cb848d0d3a0fa45098aa9122d35ae1d68d6a9cc7))) (q (q (ReplayFast.packedGroup 6 0x15f40368d1b254a0aac15a82b120da29f444488811fea21440928e550c1a1bcc3099073218a05ac4628e6d10320e043db852710da23c412f808b156607348098d1f22561d4c0778d5a824b15f427582c90b8e1c02091c5251146229445088970e96248446d88dd0d76095c091806b0ab23324a6e86f70dda1bec2bc890110fe0b5423f83611b363e4c1d488c50c9a1dc4262934f011a0494436969706951dc65f489251896307c5e983092d25131645288a11146225c6cd892111b61bb437b907306c229f442888f115661bec4808257098a3ba485b8c24898b37cc51383a911b61bec37689010dee41cc35d862d1cca03bc26280cf1d463dd45ff44c586960964098447f924221fc42888a31202228483983e90d76095c3b88faf08f60bec23f88c5270622942628bb317322f845e58383046210b46929070898b1934452906d11461e1c4dd899f143e345c4de89c3156223c4a0391670c062b5401584c5019e265c5d68b9316ce2f6c5e283831e9645944d649978c9a18b40778b3d0c7d1dc60c38f9301be106a091c52511462294450892111b623740c383e904ae01b48898d1b254a0ac453e88891102214409186f30dc61dc42e38901118a1edc4ca8ab311e25a748cb8c30932b41b470b416b8b2a091c436801f1e19048e490888110a222944508a7d1146225412b8e6d02d61c04839867f118a18641c087b7019e23c455990131a3e1d0c83687531952048a3a9cba317962c345c4416b9142248472a816a8a4b248446d88dd030e14923a5c92111b623740c388930a4b22ec292806d1a360ac444487711cda19fc860802d02d5149649088bd030e01aca6e86f70df615e423d8f9301be3a9420d425792422104292874b112622f446d88dd030e0ac423d806d0afa15e43e382571f251d2e42089211c7916b671688da8a4b210449088890a4a39446fd45259082248444488931176236c46e877129ba061c736806d0a4a358a2cac2df05a222022c1c1cb1266124a289c42b21c513ee179844b0921135e67382cda03636c207dc513170e0e1483d90790702135c5ca80fb1716015c48e8449059a2e4c2158ca6859b22a42248b970c3e195c1668b9f1dee39dc87c42cd8baa1c343608d951a8e2a9454f8df313f62b846f2869c81f7135c5ca8513172e2e1c1c2907b20f20e045a58b0f076e0c6c21e89b51726195c38685d501f6407c5cf86c1059a28bc5268ab115c21d7c077859506f222a45d042cd9a962874467869d07d204f41f140fb870241e418d907b087a03ec2898b97136a2e4c32b84d7172a160c27d828b03ce0b3227dd07b20f210f426b8513170e0e0427d8a888b070b5c14482cd86ea39e45cd80ef1742214c16644fb972e2e5418d89b51726195c12083751cf203bc07f8ba10e961f8401f8b8f0b7a13f4166885110a616b42a78b9a81f7006c07d84fa89af144c83d9079070200b402b8b8b087a135c00d80fb1b9213ee550837489af144c016907920f6015c5c5843d07020c6c26b92f507be054c56084fb06361fa43f087c70c6a2e3c26a83771f8e021227dcdc7229d135e6d38513172e00b45d0907920f62e1c02b8b8b087a0e0418d89b517261c5432b838507d20ffc9538401173e13ec26b8583119a2a7c5548d0b14a23a3c3b188510b5e12046e387e88903220c240887e8b0720742c1854b0ae2151c5cd8085103e2e643ce87be8b0720742f1802d0d621adc0fd87530b3a16ac1ea8583102e138c5cd881f1731135e5c383850a262e5c0168ba120f241ec02b8b8b087a0e0418d89b51726195c1f48401173e13ec2f192a70ab20ff46d3871515962d2c587859515662ac46f98d4b119a3fe440e899712b6251c4ca81b90316063c3168e85039e2a242a3950709ae56743a9499787d2233440e8d8d1c4a2e6c5cc854b0f3252722cac7151d1e368c7378193086e27dc4c3899700fa06e42ca8f851be6458227dcb930e2a2d2c5878b9122ba1b444678aa5153e13ec5544da78a262e5c0168ba120f241ec5c38057171610f41c0831b136a2e4c38a8657070a2d2c58786bb1b4e2e7c75c83e9254e233c3738aa5153e2aa45c8915d09f7289c6f98d0b1ade29448b291371cde13ec3af4eb9a0f6144c0168057171641e418d843d1cd20f7c5608eb90afa1f1c3f44eb9a0f641e4289802d00ae2e2c21e831b25ea054c35d8b9717420e044da8b930e2a195c036958905f22e6c24481b70ebe292c68596d09cd316048f290349b4f24a49944b7da13a2412289cb8720f60e0483c83851266144a550c2d70481144e0e5910f0a262a8433e926d05f2124c24891e5088e00fc2df94a70f012a860e585131b4e2e7c35d910f17222df401f85bf154203bc0818b931cd201ac03382f90e0e124c248802d07d247942138ba11dde45f2734c6531b4e2e7c9f08b951cd212341f48187122e108c5528df315fa45ec5d0870b10ca4b3a734c42708923ae45d04da7a2723df2550c1cb221e2df401f85bf0a261aec5c38b9f154212342498427089210f417c8ba117164f846a38b95153e342c57288ed17261c2ca7c4aa1973e072c8878b7d007e16fc28986bb07d247945508427089211ac5d08eef26e12a860c383e9173e072c5c38b4b161e124415893e108462e5418d8da70b9e245c4da88a9153e2e4c5d08d0b15421c7c7348ae496fb144c0e58b871696) (ReplayFast.packedGroup 6 0x2aba686cd0d15c93b6e0e589331ad534ae3e08f7304320844275405b97aa1e34695805b17bd3b263cd80849bdf1b044a8c70d12a238d2695cbd517c22cf4b38405b87621d5c45780df125e2cf45f38d7d1a8a37bc45e8bd70d062f6c02d907311262f64695902e9d732f5c71a8bda9d670ea40104e8383963b2273bc4cd1fa616d272ac449072a122a00ac2fb0b8e491c4448831108221246d88e471f7a07242d59133091e0b8400a41239152048a724c97d151e352c36c83230ad2232a71ec92d118938b60c981b89c2f1c6c708c1930ebd002668980090c15382e1cd86750ecd380e18380d106752aae9138aab2a5937ee3339256829301040a480cc9bcb17545404ddb8cfa185c18f80dc9b9319c489e4dc581da227a550c027154109f6329827c8e872cf43a14add8c9e2b726ddd13f0e8513be43184ee9b53178c7414ccb915e00da46ac35111a9299606f8f2089d703b466542d5803e13aa103c2d5040d17ae2f58a6494ff0c7453f4da782aa4cda6cdc73124a135de04393a29ac7193c7ee44618bc611822f3c5e31d650b2601682c88bcb178492443dd87ba0c821e9c31b07a5146e1898eda863f179428d40ed8bca0c7a071c31d01d902160718084829f053c0424149829202120aac15501090426084808481b3036404240dd81ba021206dc0db0109056e0ad80848197032c042431f8bce021205ec0bd010903b618f8084814b0294042401d803a03b20afc01d02bd006e00d815e821b006c0864d5b972a1b1c5c84d2591e62fc268bc5010cea190a673c0e70dea138430e4c6f809231ba564cc3718821c346154919864237aa171c28905c521a648c88a11b8a240c4838869089a2b2222dcea708b63922665c6f5204d329e6bb9021010932666848c4282a305440424c8986264282643c5cd0ca6380c4be4c85907256c40104b0d8302123a4a1c5cd0ca635ba191c6530b9a382c4be432186420c8a31bc66d0c6d1d16447865d0c050ace2c0848d09160604159806c8b13224c44d837b03d63b1a0b9c657151a16246858e6e82db05b40b98e6288c3039c3758616863303a41d58683201611844a1905303461d14642810d00c20c6427191711f9e0d2a3a2d05307561a0c4a181a30e8a11cc08647d38baa1f4a565c6c11dcd2a8634e869b02ca126464340178e2a288c6898a271a1635bc5268f851f0639bc00b4a8988861232541cdbb066d26b62f1928d0c2a185c8a084dd0e05265e010867b125a4e122d9c5b318852496341925487530ea42f18eb70d0603a49038897273653b41a5447da1162a442cc804908f9248e5e48c89178924861f28d57051d237e16e824491771cd477c477193da015a3a9c42d1c991d2e17c82ab226518fe3a388651df114960a583e689d71e7498c44c5819e4f5a238c53b2541117637b8d1a86c31a942494291807e03fc2238e9284bf2e542e78b9084af01ac03387012b2d04965e285d5178d037e49080df11761a2c09241cd811a022c4364125839a1492091d1a5024a10ac70c40df839a048c6d8892101be237c0bf8f45082a4acc8ef883104ae225412f86170cfe3da212fc8a520da427c4508a7d11460b2448089b915662ff412f90c71ed1073649281231062248406f91df23162284959839d20da095c46f8f45039a427c45182c9120226ec4de89b9156636c420a8a7d270a248c326907304be51040618ddb0ee1073644a8c9e819b033404241259cee397c19240df8246212441882571242391c7bf829110e604944508f57120a240c37988bd08e20b4c2ff82fd01be0e7470841258522048c6d8818510923dfc64c82571062391c8f284eb039a0bec8c58921073a037c53e89010d76095c44b8125213e41b47ba89b9272e2acc12f8770839b095c09188311092391c64c84eb1efe0a446d88185030205ec8f28847124213140e68361112e413a0e6d07312021aec3a5863f117611740e68f688c7f427c8398901143e28bc326863f0d16577a31fd3770c9a459c26487df0d162e3a22ec89723d611746ab863e8e970bfc836845d1aae0f8431fc3e508e2110414788c500360434345863e89d7248470342918522462c27546f3920a06cc481466f807e17fc4338cca8a4f1134247452584ae3da20f6c17b235a0f840f6828e89d7095c1488f691242421a262c921215111fe3ee8c02820b2fa41818bba808304140204361924236a2148c1231b62479444b904f12420a444438851024621247bf8c991146240412b88311c8e228483988a5112e36c40c0817b23ca211c40e847f1ed20d840e6808f0b520f841f283b5051e124c00f88b70cdd11fe480907304ae427c35d892101be3dd48369397137226ec3b88ab3137a23c4a23842d2bb90a4609188491efe3264451890104ae20c472388a1213e229444b8db10302479435d8847124211fc9cb85c9011e413c7b480df0ee241b49e482911372123c5418ab304bd11fe09188491efe326412b88311c8e225c6d8817b23ca207449085bd1eea413c1b0c8a31202228483988a5112e07341f083e51aae109c133803f08824e0c84f88a51142097c5598ab1137229ac5298361060254ba1b0cbb5214e200212fc8a1114641cca3688f0839b427c83689b915662cf453e88ed17f905ae21693a4824b0ea41a4412384ae248446d88dd07d2061c3a58525114222944518123001e)) (q (ReplayFast.packedGroup 6 0x39ce2e08df589be14ca288c511011e4312699c7c10f7e2b0426f84d50afd34467bb864f097a1d6c7b3895699ff1e648a988372d2e1efc86284df09aa023c288857e994733fc59e8bfc944b0c8444f4995875600842f380e91bea45c23f6cc4301be315c60f8c2d0caa2e0c5818b47004230e471a81d7145d1ede07487ec8d0b037430b457f902a20642d2855489d30f7c228844f007d04b649685c70f6e04b4035857f1f2504b63db8a250d0a24b446285c7132a431c3bc812d0382071c8348d33007e12a46518dc709d126563db8a250d0a24b4462839f2cc2171c06f806524fa3a540108893112e34443838067038e3e4c3c08995105e436c97584b710d926560338f9309d245644ca801f16ba023c80a83b5230d265638589010eaa022c80392eb17fa21444ca4cd380d616047c947b79ce624b42e38685118a14cc09687810b4e1c2c3c18a25073e5984032927d1d2a008481f8093112e1edc4808755003e022c0d981ad22164bac428886d132a408441991ea932b29f44ca8cd2944b1a1449688c50b8e3a5444a8a250c32049c2994a25925a3a5444a8893144a1a1446285c700ca134c26e90271a66049c0968c8125b21e0483890db811e022c3aa5071a5d612dc2aa94d710da21cc1538818a04f436c04785a925d540862e3892d1946461c444501f860243224ffc9ff099915b64ab9477145d12fe25f856ca037173c5404fdd944637f457e4fb397e21b045fd4caf995e355c35986b70b4600fa657c159195d3d0e047823925ed3b261fa90ad20853aa644e86149d2f040c0559125158a1ccc01f4e718f3a1e6c44c8e1581ba18623f6cc1904321fb430c834909b642aa60cc34b18320d3a706c70d0e2a3aa2697c0d7000e5b32656c4f517d5306644d8cad2155305e3ce8ec8970b136c3e2484b8d8253c202ec06b1096017253dce5f237200fa53ac7c30f8e1e743cd8dc7108a0ffc0a7892094531b344af40cb81963a5a50bc2e127d127f63f28b928b6b2a945598ff112b916362c685b5167a2efa2dac58d2d35132645387490bca141c01f416daa8a360a021c043291502ae45587371709027e33f8af48087231c021948301562cf43ee8fdc80874a1453d901b118e132451487db188a027c5468d0b1f721c6c91489cf151e352c3f4816d1832409c021855d1ce24fcc5298a751ff246d4810409f89921f6cb2587e905f605b460c88c7145229ec80d85b514ea438c31d86752db2010c02483ad1d0e023c045804b14a6098c60b809f194a5264112928714ee10b483883e304f251a449bc0dd026d09e627f84d304f116d63f4816d183215761ca88ab0cea012453f8809126e17b40df913d20d200fa1adc35b143d05b653d88c7099228a480f901b0cae143470690270fd21f6c17d8c4516e6592c4138fb920222adc1c08a5121c615741f488c902da3d0c731893d036e285c24485b50b0a3eba2aec8c714f61fa43ed84c91452406cb259011203e31147dc90e31562352c17d861f103a233c70a86bb0d8227f42f1855d1106073484e880910da1694358455d9c1a1f6c6228827204e2dcc53d901b0992231c514901f1f722ac46a588cf0dae24f44ad86c113fa1fa4b2590111566438c55b8a5113ca37cc1c08b370cae20742d785bd0b861d8c0db8fb310ea34bc7d7940f01de4a9c316863120e2223c74284f916421572871c04327e53ece17d92011f9e0b8424844c994f6406c84f8e0d204e2074463802d123a27f436090e31832195c386818f11621fa4264838105f616bc2de875b1f4629347d9848a831f1c34360818ea1c7247440e84c9114e438c48e85bd1f46241a871ca7b2036231c01689fd0d82247440e90e30b5e16747d190f3183243043a450f38e16187c32b85ff0eb6069c5278a4d1b02352c45888cf070243ca871c91d21c5063e5478a8d152e352c6fe8a51119e0a8c50e86570baa18b40b68e632b22287c34e818f0162256c1de9308a22b24cc17d90eea1f349b48ed50ef8b8e22227fbc6cd1fed438e40e84c894f724cc40e84c90b8e29ea86bce5f21830bcc86050cda4da088a860c867110142de2df8faaa153246c7b28e5f120521de0e1893310ee171479750a182b231fa838cbe3103e2f82813c829104a3112169c2d3007d404632b90109f572474a8b4d2f903a0bec562904f1106231ca418395204e3f74b6c8fab0b7a08ec7d7803f008a34ba827c92500413f4e3a0873d007d29ee53d8fdc9f9f22047fa886c954333cc74744c9a38a1fa2055cbf5015649547e741d78d8e0022055d09f188a20944138b73166e231c32686890cee1a0c345901b2682306460b80211fba413c2e684f513fa3f4c26489d7145e28cc0558d13143a298490e869b15421fcc0eb87d8a0a71fcc34d504f8e2a25cc0168a2886e70be4936430b86160dca81ac5790b91409e2868a7b8fce29ea80dd01b18754086413881f1e6d407e30f87152686406e40f8c3c9cd71a1c8d847278e4e39aa60ccc27103e3092264d3971202459c4dd84c9137a3f4a60bcc19103e305a7eecc09103e301a7e9c9732bbd3f3e59e8f689f5f1114223803e9eeb22ac976851a9ce339c45d94f4592661034246848b03920be40364f419cbe2422790c70f1dd53c3678681a900353c36a3481a902bd3bd644990cc8a4f070c2934eef8ee64ff472f4ee98ce231aa773c3850602) (ReplayFast.packedGroup 6 0x47b44814cb78946246c2738d8f07de0c9c67281f31e7e32dc6eac91b039637526f2c79910be20526eac327189a0e241c280fb179a11246b54ce58946246c672844d089600fc2df886510fd3396251891b19ca36ae3e08da19126241a672c4a31236435a65bc79910be20549008ac093973794614455b8b4643143e244ef85f60e5413244a3805a139c0098d8f1a960fbc4638303244e233c40e863d20d6156c4e58aeb185e3fe427789d312f2128c19c8a810bea569a251c02d064e0e241c280fb178e3ecc17d844924023fd43178867094513be6a5802d139630bc7fc84e707de233c83584ef1ede231c31e8c331b4233943cc8aeb1a960fbc46792270ad6207400989e51b1e0c0c66f8339196e0a8405684e309b6256c2bf898922913686277802d1a960fbc46789cb185e3fe457584e720d6489c2b580131b1e0c0c50f8ce51d9246a2672c3850f59272e2ad802d09ce352c1f788cf20d613bc7b788c70c7a1aec913881d13ca0c0c6838ce507020e145e48bf3089222a45b08b810baa2a0481e885f139533961f78d4b1a0e2bbc59988cf0d9a489c2b5881d002627946c7830319be07cc150895f16aa3f8450f466f93ca448c3fc866e96ab1a5c57c81d12835156e1f78d4b0ab6341c48e8bf28ab700b448e8d4b185e0fbc5aa88ce89df00b46a583ef118e13bc61788cf0ab624747d9455b805a1e946a584e709de30d461792270086217c1f788cf0ab61aec40e89e50606317467284272a5a099c40a88931132272c7468f511f464314690d3911a41339601689051212225445485a3178e43141c28d2098bb205c409826711263b441e3466f893e0f2a277c02d0f4a139c6c78d4b07de489c4678d07008641ac42f95ef172e2fcc48e881d2401139e27384ef1a96489c02189e522da20741f788cf0d7619ba58ec2a125ce455a4e5cb1d120519be4508065122a4ae4704885f120a109c0d9952d04ce205c76c85a323ce19ba273d16d1262139c6a583ef118e272c62e4b1d920a109c0d9952d0bfe099c2d188169263139c016905089df13bc8958930934f138c736493187de139c277893100ca231c6d586830c7924c66a588c70d123172460c26703ce3c641e344ef89ce363c6a583ef118e0c0c2778e1d11820e0491388cf19be0ce440e86bb03e6033c3e088990c2e0084496863c89df139c6c78d4b07de231c1818893112a228470e9227119e207435d87c103e60cf40678bfd0c2e24c464c44e7a2da139c33d8d8f07de0c0c49684ef163a2fd4462838119be0ce40f980cf134d2c76273916d09de24b433d8d8f227e2e3458e83831b422efa4d3c67b19ca224c44a8f5d19ad139e2738bf309df41148b644e7a2da004c4f28d4b07de231c1818ff9244e233c40e856b0d76139c3d284ef03e600a415087c71bce258c4d38053049224941028fb303a23e1c8a044ef9a960fbc46786bb1a0e45b46c78303067a033c277904517e113be2f18c9e89cf352c1f788cf244e15ac7fc801313ca0c0c02187f109ce2fd4579892f23522cd42168dd51795139e6a5922700861fc41f788cf0ad63fe4683916d002638942738aeb17e2258c4a389b712f613bc0ff8925172913be2fa89e51b1e0fbc1818d2f0679139e6a5922700860fbc46786bb103a45b46c78303076e178ca5290cf067a033c30d8f530c2e19fc273908b09de5004034806b20e249ac0fd85ab1dfe0a3476c50cf9a96489c40e83ef119e1aeca52916d0bc638943f8856b1ff2341c00989e5060600a40ff81f90f5e258c4a389b7131e514c09e86b30e1646248c588a5219e02940a38079086209d4a965189885a38dca9680b72311462e5df8925171146268bc917580f2051a8b6c0211a9645b48ba8bf0a2db352c1f7918917da231c8b688cea313352c1f78916a2eb351c463916d8f1a18f2682c6830c291c464968d0480272d6c0098b630e2241145bd51698fce2d7a388c051009a01c4039804f00de1c44886c7db1e6d1c460098b631b1e352c1f78303076e1c445b585e3244e233c40e86bb160e186c2708ac2960f033c19e81f30f821f1c3cc937a95871f845af47119a960fbc6838b6f16b61c442ea8b6700262d8c6c78d4b07de0c0c56180cf22da4472568cdcd1e112b0e33285cb06720e241c28b4b1d2e2d4a388cd4b244e0c0c50f8785103a36ac3608b6f0e220e241c28b4b16a62d6c17d89331d063fd47d747119b1e443466f40139a96351c2fa86c716d6004c0108b7a80271b1c5b586d116de363c1f783030e2217342fc8b670672004c1c28b528e230c0c1f786c71a96489c40e8b6b0da22dbc6c78d13143e2b0c0688339067a0e140f987af16a62dcc0098b670f8e194c3884ac38606287c6a5922700e201bc02689e5158626344d9814703b6506a561c303143e2c1c5618ad0a2af1ebc8ba449b8936455a8b1c2f31266072c2c1849123ca4bca8acc06b00ce1c1a782c3131bfe00444da4f038a1a3c148058f02a273056c1f24421a51a1bac210512f86420f92828cbfd033a4142895c683004143ce3cd879d01b535de0438d7719ee1ada871c32f0e89436eadd80cca18f352c7624e958f323a543e0507183f617fc3584c5d98ba233c62b4f33810e061c0c18f330aa60332813c6df02b21cc472b5021803e1e842bf4f67856a060c0364e958416085403681512a4534ce41787991a65)))) (q (q (q (ReplayFast.packedGroup 6 0x1e400387d48a17352c1f788cf015a2794a96936703a21a5c03c43cb89ce07fc5fc43c38cfa19c4a5b42018e6e00fa0ffc4e700ea2cfc0568029002627946a583ef244e233c150856b07860f2ca9681d10a1609240ff91a90ff202b40148d4b244e0fbc467856b0542004c4ad81a306060c9c1008a1f00ae44b4461450b9a96489c1f788cf0ad602b415080290026257c2738b3f06062c742858079143d0f2e05680291a96489c1f788cf0ad60a8400980750786251c4f0897b09ce363c181842d006e2c741c58339143e17e4ad343c389ce27946c783ef118e0c0c19383b702c21b5c0b48fe5187e0f241c089330396109ca2d4075815a07cc4f28d8f1a960fbc1818327119e01d436b81691fca05c41e480fb084e0bec4bb8b552db2068203acd4b244e0fbc467856b015a0a84014801313ca0c0c4a3895f12c6263c4d289b70bf6014c1248b1d143e01d44c58079000e07441e383cb0862051a03cc0ad1a96489c15083ef119e15ac009802912c626dc4af89a5128e263c4f28303040a3a04a2980b7028e01e40cb866e80eb000403a8003166608146838e81078517ee05680291a96489c1f788cf0ad60a840098947131e256c4f28303064e1d5c49981cb02e22c742fd8a1f01f635ac213952d26ce074405b86970dba051c03a912c928b2c1c4b847af854200a44f28d4b1d021ebca298a1f136e17642eb8944931b3f942fdc303002602b40148d4b07de233c913856b163a287c2e582a10eae363c19c85f90dba262c4e58b2682e302b46a5922705420fbc467856b0052004c4f28d8f060657bc665838926ce0ce47f291a90bf617e40b8498b815a352c91382a107de233c2b580290026142c51448c1826204d4343900a83b7072c0ab858282e31a5c36e41578b7e3fd4443901523ca3902056cd8f06060fbc19e8027002627946a59227119e15ac0b881570f4a02b40ed89472352263c4bd8a1f0ff20f1c1e58197015229e40a345fb9a96489c27389e50606287c01b87f92a59076e6c7830307de0cf46a588cf02e2489c79f81a309ce279414d8b350796065c05488c10d8e051c4c689df0bf6315421681da8bf7363c18183ef067a352c467817113ca489c14d83cb01522cd40cb88c10d8e051c4c585fb0da2109c41380ad103a3cfc0d18013064e0e241c280fb12ee17d421388c719f231745fe8d25163e556c5908df917dd33e636885f5084e1aec4638c430c7a30f459994a51642038c87b8df9287925de193838901f60e1467c48c19b1e0c0c1f7833d13ca352c913829b079602a409e8b35032e109c0568157119e05c440e80cf1e7e0e04463832712ee0e241c28a1f01f6035c3c289751312051c3478d07118233e65e48edb177d23064608bed0c7a317617d8b5592663a0a460c8c10f821efc10584db01c6506406649779b1e0c0c1f7833d13ca352c913829b079602a459a88cf02e23cfc0d184e718aa10b406b897713ba076e01b838a815b363c18183ef067a352c4678171244e004c4f285f9015a076c14d8b350796065c34b8f4683b702b42fc81710ad6009c8bf41579b1e0c0c1f7833d1a96233c0b8802702ae17e405680d71a960fbc46792270ad6068c00989e5060625d44bd8989128e389414d8b3518960f2c2188697028d055e1818a1f1a96489c02187f11b1e0fbc19e88cf02e215ac01381a3002627940ed8b37189646a414d8b35079602a43c98791128225144c7897b136e055c53cc91701ad076e6a583ef119e05c4913856b004e004c4f283031c4a35e44a38963131e25ec4db8d2f28a61b1c0ed48c19132225444e80ed041623049a248c38eae1b720edcd4b1d8a0fbc467922713ca0c0c2fc80d1143e051c0cb88c282af10bc21881db02ad230ea96936722ea076a285cd4b07de233c36692270ad6004c4f2830316aa142a337d1792a59142e58e8a1e8403004c6a583ef244e233c366866f13a5068e251802d0026363c6a583ef0606489c467881d0ad6068c10088271186317467c8cdf06723f944e9805914f234842858d35165e245c5934d35860619bc60985f901a23db450f450b904e15ac001850b0cde17e46094d218946352c913881d0346230c62e8dab1395317648d832707020e2407d82fb216e2204433803f089a388a4e5cd4b07de233c35d8d8f06060ce4067867d0c2d19be2b5801313ca0fbc181866f16aa287a461cd4b244e20740d1820107de233c35d84a3005a139c6c783031e26230c48d83810396088c27d8e5e91870ce4067911d1395068e0d18d4b07de233c913856b103a128c48d802d002627941818adb163e2fc450f8785118619bc5fb881504ce3174af883c698bb0c0c1f789e50946246c6a59227103a068c2738bf91186004c467856b15b62c7c0168bf1143e19bc5fb8c5d118e349435d87391cbe1cec9568ea7218a03b4690466f8f2e209c33748c390be2a045fb41a39a960fbc46786bb0946246c01689e5118e0c0c6928bf10baa1a5c5f783c90e6a199469a842711861df476685bf034657ca6d5d1d301d9339648d88671cbe36aa65bc5d517dd31e659f8afb18f1311648289030896397a4e5c9cb18690806251802d09ce004c4f28d8f1a960fbc1818cb719ca010c6198b3b15ee31146ea88d119be1b2c366820112be2d549ff4ce58946246c4f2885f19ca43047a04ce5884e112ca968e5f04ce) (ReplayFast.packedGroup 6 0x1c2c3268d1911d11ca649988c316960bec21b822500262d4c11692011fea22244288ca510ee2d5c184842d14ed150e4208d1b21d902ee04488c3169610dc009822d017622c432f8b5f16b60bec923836f85be18ea05dc08911862d2c21b822500262d4c1168a8d139e2d6c17d89331b6602ec9108b57254e55fa05dc08911862d2c5ad893305f62a3c6a5854314322dfc48b83e92afd02265ad8b6f11862d2c039807100de014404b804d0136013c044891d12522e0c5bf898b06de2d8c5b3929b0fc22d7c33381f509c237ec93f8c670c3232443ce879b0d7602ec4298d391b3d02264618b4b05f62dbc1168a7b16fe0dbc5b38b07158620746e3898b16c62c745af866111623e645478a8d07d2352c6858fc111962dac2a186bb0112221c42888eb084e2712044c8c316960bec2e482bf202a166c3948089169e02b45ab81531cad2c7633384e11f2e361a4c5c22d0cba1b444c58e8695872dbc4618b4b05f629ec5bf8b0706de2d9c21b80131fea48042ca8e6d194a2c745aa850711262b0c3e04b55913217b4594c1df0f812c7698a8fd322662e0c5b583e916a92c1e4618b4b086e004c4218595111215dc3e38ac38416091a53dc8c3169621048e38a7b0af2236a53dcd1b11b928a69e790cc93ef1bc48c8436f8cae0dba293c5c71ec6397c923911505f6219401f81c30a4e47943bf49df84f2495c270879d1c29263648d90a91eca219453d49879f2e319a320c217068e226c71090aa886f2d6c3f08b5f11860bbc5a54015a22a0054202c8471a350dde200889700be39a446e42ef875a0bba18ec14f00d901d644a867d25b2039c7c4401396b6004c5b38075063a2dbc1b7c98d045a421218ec8c316962c1c561839506de2dfc17d89331b664454202884e80eb004c5b38b0711862d2c3268ccb0ca619645b78b6316be339c7cb87251f11004e03a8b6f1996230c5a5839513ee2d3c18e8b7f00263e9c5ab431d80ea2dbc11688b1130e2a5a009c22d0026347203ac8c316960e544fb8b4f045a0dbc5bf8405063a0ddc18d8b2916ae2e0c03a8d1c86ef230c5a588ab241217b41bc83770212042c11e9145007e140c21b8640863b0dbc5bf8405063a2c72202cb0713ee2d3c4618b4b084e10f42248faf16ae2e0c03a8ab1160a0bec4998ff5105e2dda1b7cb0711862d2c3f08b5f1082445218ec0e3113a193418e8b6f0cae19845b3840516bd0c7644e864d11862d2c18e836f1e4e2d7c32c865f16ce3a5c5b1431d8c9a0c744618b4b13be2d9c1ca81031c264c1c562914493bf1934071889d11862d2c1ca86530cb22d8c5af81cb0092134c5148c6d1b0e49b437889df2c292c7646190f716952c1e027805100de01c4039804d2219299e2d38fae930f294404b809b1252261c665876293ef230c5a58b0716b5263638687150a8510de3368ac2845b2d6c5338b1d169e0e145a9843716fe24a44618b4b05f61f845af88090fb62dcc116884111123f3c2e18d1b1ca908b6750822c930f01cc038806f00a20134027870b1dee2e0c38a870f16ce2dac65e8e390cea45a479b4437963a2d3c1c28b5314ce2dbc1c08c83170610dc38a8ca316ce2d8c7d386d116ae0fbc4c6443794ce2dbc58e8b4f070a2d4c6418b831996025c04d876314ce2dbc1c28b53070201c40378a4f149a292c6f980751a162d5c47688e91f4e10dc5b389f70cae261c3e791609997230c5a586570cc22d9c2ae8b5e99471c2c38a9182931b025c04d88cf155229443b287610cae1974385898c96ab025c04d870f16a9320e4618b4b05f6025c04d88e5123a38bc72a85430e160fa45aac6c11dbe233a58ec8c316962c1e0228ac294cf0e044618b4b14ce2d4c1c28b4f16b6072c17d89331db619bc21383e9081a10441fd85c516fe29e45c18b070efe1c2c0d992192716119a583c6bb0b023bf48fd4a798b8a24cc27d844d1cbe00fc3bf85811f55299e1c08b5b11862d2c0b8c2fb126605c2514c0e309a63aa24efc8c3169601b47b38e1a93970c6c94c49a5862610449ac498da3062d8a461c8c31fa9262e54b8a512b2125de1c68e2f1cbe072c887497191520c4c91649458e164492461cb5b167a1f945af484d89a618523f6d64304351f568a987d5109a20dc3df969719fe15c49d88f7f2ac11f56533953c8f5f0aac7be474d89a6186236ec65f0cb24a6c5b14697965e46845954679a8521cc435944ab8f3212aa044d0ab0111162e2c5875e8cef070c3ba845f26e119be1d185828bf7310c32e8c1e8ad715ac62545378f3214da2b5c74d08f311e44968ca325ca11e2275c7bf0f82138c105821509d601b223ccca308f249545fe450b876603a48b892070752186482a8c82883b495406f83a908c2037420e900100da0bdcac044798d061a2c33b87ed181d0f2e6e3884528c502b60d18079015a139c89040ad834601e40568bfc82e331740ed8fae815b068c03c80ad03e6139c62a8479276905a633c91b080f3352c0b8824902d23b1403c41718796352c1f781ff119e363c193930d20f6014c0b8898c82d3352c1f784e703fe233c35d9227103a02b44f28d8f06060edc12480790dae05a47f286cd0792506c1c0939117e2109c0e88bed163e2fcc33e8b6117de1ebc4a28bf480f3352c0ff922707de233c2b580ad054200a400989e50606251c58e898f143e142c2188b1f1316)) (q (ReplayFast.packedGroup 6 0xe44ea8a610fb221443f087db2402221c2bd8b23166e21042de8fa3109d00e658b800300022cac01d80391cfa0d8c589830903fe2c6a1b2ce2f068b10ac3a441d980022cac0ec8b0f070e0e2458b9217162507660008b2b00060d1458b838503b22c4a1a2c103068a38ba116c8a710be08b21a2cac50e9108b67468fa3120907fe45383fb062a4104a5f874880a307fc58b822d166601441c2838716262c7c58781d9808a01dc942405180a200ec3ed8b3703fe2c5c01c834521f607645894345807a00ec3ed8b3713aa27645308a991b0622c459d87e10cba20bc3cc8b231b6e2c9a116c1ff162e000c01d8039007a08b43f087e30fb62c8c5878b3700920d141ce836513aa347c5308ab31b062cec4178f1b10fd0e762138edb163d0d1658b8381070a1274589422d8b8e10da0ffc43700022cac0818675045a18dc3f18b0f18de07040ff803e845b0004595822d0bda0144169c8ab073629fa116c001165619d463584ff0a02038c3f18b0f073643dc7d7876683ff1f8c4048b0e83b301dc58f4121854646a203bc2170742003617d91f304ca0974006914d28ba59b40908a48801b0e8410b91f3081e335c3cd80db2635000e58f800d1626000c59f87e10fc61f6c5918b0f166e085c1d08641121a1032007c79b1e550036007800d168d003e0018b3f00022cac58f800f070a0e2458b8b0f0fc21574591400f963e000c59f8001165600ec01e87db166e24cc4948b33168601dc5478a95151a07fc5308d0b139e2c6c6c18e7d06362cec455800f1bd501de0018b3f0fb62cdc0008b2b11623a1c32686610fc62c9c5918b0f2536277a028c7e3161d003e2f685e921721c3c5974003925e2c7a000c001168e000c48a822d165e175401c803d00060d143198a3713b200045a388a1001e2c3c3f293f91645003e45e8381073a3a9473e8b12800700045a3822d165e175401c803d167e1f843ed8b23166e00340018845001e43f4319931d0ca61c2c59990f9164d003e59f87db166e08b45978001168e1f8c587800d000620bc59d878f108617545178a8105fe01445898301162e22a40074051842e0e9c8f8400d923a2c7a001c00316861f6c59b87e3161e1f845918001168e08b4597800d164e36dc8c084e11f2e1e144498217042a2c4c00785d5007a43f498e864d1666361c7c4400f845a2cbc0018b4300022d1c2ea803b007a28bc5198a1f015a29841808b1b0fb22c5c428876a801b187c3298ad50d8e28bc6898ead097a1f1c10b8b13015a2c7c58d920105f6110c17788650c5e3292001c7db166e1f8c58787e1164600045a3861f007600f4487884111b649643c2889300062c9c3298ad5146629843ec88511206442448288810de616741694005842e003c3e34003a30208547bf4001845a2cbc2ea803b007200f438f8633145e28cc6898d4b14c2360c59d8001167e1f843f187db16462c3c59b8799105e35846db8b13164e000c5a181d900a1000e32985d5007200f43638a470c160ccc4674001807a00ec1168b2f0baa00e438f8633146629846c18a2f143a352c03b80050006000455d85951666037c5a186c10d361a7434b8fc1119e20ac414816700191a5e1168b2f0baa00e401e871f0c6628cc53085951666037c5a1803b1b0628bc50e8d4b157613ba2cac03d045a2cbc2ea80390e3e18cc6f98ab30c3e1a5c01e803b045a2cbc2ea80390e3e18cc5198a611b062cec4288595166e1f7c89f8b0e8b2b24b43cc882f019221fc2df90c5102513be00986c11f82233c34d869d0546157c0b391a8868b1c7c386847900ca2cca116c22d167e0d145998657005a2d1c01e80390e2a18c44de8a970fb62cdc01d8a3314c2360c59d882f0f3249843f087e316462c3c6b08b1311620e041c28b1f162e012417d8faf09de202401f81bf01fe3ca47e48d691ecd10de3f08b22868b08b459f802d168e187c01d803d0fc22c8c1a28b270ca62b543f187db14662c3c59b8a611b062cec4179115163d0d161168b3f0fc22c8c83b87db166d08b601086831afa2c7a0b4c79d0f3638520a5cbc30ca62f1208ec08702a2033205dd3b31802197c608409ba1322ec204bc28b050605540a5854900d901ce045808d09d21192038c8311252025c039807111b9025e49480df1c7e311a039c0df1acd01c668d89291062037c2e18051188e1f7c8e38b9c80a31e6492c404fa2ca03c47ee404da72e18f46158ac9183a271c2b6401380262dec4618b4b009a44fc5b7404d809a2d9c0098b7b00a200845b5807117061c7c5b1804f16fe1b1c4618b4b012e026c3278eab12a2293c5af8a271be61a2c024921d068a255a038c05116c6013c5bf801316f600845b586c7118601345b3809700ca2dbc3278951122a389a037c6551bdd01460098b7b0d06230c5a5925516b5013e00980df16f501360098b7b118604745a5401380e601c40378051009a013c009910c8113100443e401396b602244618b4b086e004c17d893302d22e0c05d90b724021654652844d048e077c67240bb811205a45c180bb16c636ac1e54169811202ec5b188c3169624cc17d8db30a862dfc21b822500262d4c1168729103a21146e3926d039205a45af86dd11623e6454683e9139e56142478b4f084e4cf236ec0bb16c6022436e83ca93172a3c5468d4b1a16233473388ea90ef21444388e410f06) (ReplayFast.packedGroup 6 0xb2445088a51126080c0928861076601ac41a85c907524fc440c805b2d2e56d4153841d2016018402b441d911222d412e43a98406049422f885101be228423c8897112a203c1d4815907ce0f9421381b307d21acc35d91fb2a390ea61018125101e422c2a98861076601ac2e4883510c6228c16488a1112a016c21086190752107402b43a991460b2445288971126021410681f107520912210c8a1112e22cc45b888905ee0abc158834700ad0ece101812508be228c164928d28ce152c9608420824b080c45182c9112a224c14f83b3251a11f483886b1102636a40928b5c88fb224c10183b32672228c164928d01ce10821d9c893106a2c0440a82bf11f10a7e45182c9112e2254449919f26262c6499c81530d6e32bc0c1842084070a7c1018b2c853f228c9b1420381be54740098001114211e438a909f11460b2409088a5112e22540218f690492413ca598ab3156227d46a586831d660eccae388cb119a016c35d86d70daa0fa45fa8615097a11f43da907103e600a414f808f12b61194ada825d05ee0a3c0e782031d0a551a090c8a50242037c5e843af912e224c40c881b20020ebc292845e8843225428786170cfe422a092c01f23450486090858d114a228c3948923179204844508479178a224c23b8bc10caa1d9c5e6882f084253d44308bc7024a204c78e86c10a6a3f0c5174421914a1d9c5e6882f0192048423b8bc10e522f244518bc5114211e444b88951126441c320842118b21bcc25580eb0dd612bc7c988b30c2d190632a8bc7157a3c744288aa0884322940908767179a032426d882f1bce2284394889711261904210928d00ae2b0483082b52272016a320c8a502421d9c5e680c909b6138c4178de70e52228c44a90710c821abe44b88951d2a085410582510d5e01b407080cc8ecf004c45287291792228c5e2812108ee2f0432a84f5114211e44918ad3112e2254449878f10a65b445598ab1156e1f946f98a5f1a9629ac5288b891c6a3b5c3ec8d5918b22f1c5d1842112623fe46c6896300b226dc5089089100639ec29a858520e11ca609088950e520f2c2c681208e53131c452812111262f0439484eb2d591d3645088a5112e0ad415780a707be10fc7e7467991462254449857f102a179c22f867920c2366a394c8a517822294af045c1914a170422f46f39b8e3dca36ec8a1114a225c449846526fa47f234bc72712aa26fa263d13f167a04b2090c8a5177e22940908b3d1781048645288a3178a228423c8021178e1c7c5e186c712022b4c27a8651153640bc337856d145e37cc2638d4b143a2acc34e816500261c7c46788cb1f720482337c4f50ca2275a320c8a5171211dc7f1407f88f241b453e805b171a43a45d184e715621dda032c92d0b82228c0328641096e1d5403f464191261dd40c08cd31f9601b203fc92d0b82231406f8893096e1e0401f887105b61efc3e0864122b201fc722464183e6019435d8beb112e49b415a80a700b6591431bc38118e62e9a2e0c6890f1a24b445180df00ca224c04681cd03825ad42e087810efa21c42f3968f1bce1efc56090c51031179e36f82c88b8322b4344900b0f1a070444b8731036606c40d6813310f22facb46882f100d116e454885f1d4e116c7a04595a4da447227dd43917c908060e58675040246c226bc91d09f50d2e855834a893b06fc08081348007247431f8002886f56ec09a440f87f652fa0f2c1e501b61e6c10e4341923a00b41d183fb062a34f422183411f1e06fc0af801b0697036c1a4434187f62a2200cc0011cde3e1400c425f8b5621fa116c3c7079a059c73f40518fc62e2201cc7e3008a2e2401c8315171601445cb822d0d0219d45c88b9322ba097c5cf8341174210b438a8add0f9638da12fc2ff0da2127440e87e9081e415a116c045007201445cb8b8906962e441168ba1005a2e5412f8341173e10dc24ed0ab11363ec43f444378d7a197417f881d1f82415c5528a270c021ea45cc840f8f1e20bc5cd43418822244c26b88dc845b01141a58b912156226c1168ab11a961fa426a87bf103a135c85f8b9e845b0c545c58e0f205a2e4c3858f9e80a342ac18a889d008a2e241d181cb0d0e0d2c5c8805107d21034207841106822e7c09a8fa9086e2e841168b950dc24c9a116c3151716245c54f8d0b045a40b221bc8971abe54dc30740518b8e0c541d180510d0e072c49991b10ee6458c24682011cbe4f241cec1b30ea90d2e855889d01d21d32116c70b0e3e3e7c5c9405180a242aa100c5c70ee6458c0ffc7330401076657e835715c90146343866f0b8e1dcc17994c4807301148a7803907460d1c1a482110432036c0289500825314a4094852c80a31e6c6b44039808a2e2401c8051081a01142088b9f07f62e2c20783e9171207645528a9f1a16371c26f83090f7e1e144dc825f0b8600b42408ba110a231f20ecc4df17222334467881d0d761b446ad8b970396170434395570ef614a43958e6080a301143f4403d839639aa01cc04507464c7c34080e9291a4d4c5c98e2906962e2c1f482b5081a2e7c18485e709ba2e5430c861d0baa226407686bb0b0215cc10888cf2d2e2e648a88aa48007584401f400180022cac01c80031c0d00ee4828ef926e61d2201ccb3f00060004595803b007a01445a38b1f045a2cec3c781d906ca1f8c58783ad05f6))) (q (q (ReplayFast.packedGroup 6 0x2cf44508061114601948398479081e02f44748ab31be6411406140bd925e0e944508061114601948398479114a225c44988510b66183c6f98ab31fda23b41fd93132172109c9fa8939091a05f438180bd0a92411a307c0c3124a0c62207c5d51142018406f88a300ca41cc23c840f11d22acc5588df321c2303456f904517fe4e5c000440f925e0e942ea88a100c2037c451806520e6048423c8851081e3034b2686c10c1e29345588e0f1b46016c213948d07f612349cb91aa8c1f1b0445080611146019483988931a962874691440f925e0e942ea88a100c2228c0329073024211e444b889321c238045178427085a287402d8c7f081e377c1fd813d1f1e0f7c35181e105520a3c29a904687d71754450806101be228c0329073024211e444b889317722ec43608b3d175243847008a2f1be610b450e8ab300b61a6c7dd8e8f07d614d45da885107fe411a2e0ce6518051396292898e898f1bec7bf8d1b1df50ed64fe8c0080cb1e34032439d94822a94559869d0d3640b43c54065898e0192086c47d0419019689f868900ca0eac71e407f883a0832032cf6901be402c03288a1114a224c03f8cd519ae379c3e0839d14fa0434b23439d838e037c344806500c2228445188a5112e13940998185203a493c1da839c89cb007c45188a5112e183c0458ffd266904365d3847900b645b455893a880ff1a2449688c50702037c03288a5112e2b0403f881d108604347b380cf19160f94836964728e62b645d3407f925a019444987bf00fe0abc7c9821b0b8a007c272410d958207cc344892d118a037c80588a3114a225c6e38845038e086c099810d03624cd43be805b0d7618dcb23407f925a36cc5608689118a0e0406f80651142229444987bf1102139442885c1003e086c3a6807f2c8d019603088a5112a224c33d892d127611dc49e878d227e0f2c03a87bf0f82418426d82af01ba22040328616927b24ec33d889511263d84379493ba27e131c7b44013802631e2498c0132351075e00990b28003000400981d68063000400980308b6b000400985b488e3004c0008470922b00040098dec802f000400b40098002004c004490d80023b3a47cc01300023c3a46fc0010026264a3c5c0130f1509f6009827c9187004c4e940f9802603e245ec0011d09163e000858e8067000401948b7802627ba21dc013000210ea24fc0010026127a45ac00100262b1a459c013000232ea265c013099521e60099292901f004c94845638002004c2b147a98002004c667477380022be23b3c00123ad07de000801303ed1d0e0098b248e5300044b246dd800244b2357c00100262c8233cc00100262dc2320c0130002434a2f3c00116d116360008a0e8a4b00044a0450f800224ea275c001127d11f60008c8e88c300040098c7688430004009896a883b004c0008966875f0004009894887530004009896080fb0004009807c8593004c4a342458026258a02cc01300b108d6009895e8457004c49e420d8026256a101c001211d07c6009822a824b004c000895c823b00040098e58814f004c11a406191460b2445088a5112e225444980610bce3204b34867b014e45049bd8159023a376415c82b7055a0f7c092831f0f1a02f499981f0824b59a44cb88df2926056c2698f68823b228c16480612cd2179c05391410cf632043c6811d132e04b47b4411d82ee225418f8f8920c202f2053c06111460b2433d96690bce224c0538c85063e138c6f384eb1a562b0433c40a7a27e228c164867b2cd2118426385c120f90186030811d114a228c16480610e86228c164820d251a049445086e900ae016c14190390406229444b88951126400498983af29f6323422f80a70d5a091499a94e329260a7e06e80cc841b225445182c900c219fc30b8203024a11dc450889701be015c02d829f08be05649bf88788407228c82282c8824b228c16480610cfe0ea409280610752228c16484770406228423c820d0d76010c51583b3841e52ca106c8a3059219fc4d6806b112a185430b914109a64dec05e91f504fe083436e43a991460b240308477040619fc4d688a108f2229444a8743167a015ca3f83a9083a1aec1d98614883b010c4658bef153e342ca5987152ced0ea645182c90cfe228445288971126023c2de83b5048a461c84d83a90a52134c0ad827f2206524a1d4c5bd09fa16a40ad8883056e524a107cbf31c1a2fba101c06101be228c1648477114a31243ef8743173d04961d28af4823b225c4ca406180c20ea4422806111261efc08e83a900c2224c3e082152016083c157806b11460b2444b889509b618343098125019a39b445a88a3114a22549179045277d049645182c900c2136c1d488930f82085410782191142056c092411d8752018444987c1041e047445182c9112a080c8a084db017a327a1d4c11d00c2228c1648895251a0ea4101914109c61c0c64f43a9823a228c164928d112a0ea48a086831bb10ece54890708753228c164928d112a3412101c8930f7d047603088a30592225c44a8893105e3a24101928d294a2b34838854b00da0ea40758211023a054412895228753228c1648061112a20bc4498203251a2b34838854b294a3a24357806d1142086c09292bf02a64344a47420380c220bc74488a1112e085410c82a9041e0ad46469139024b015c02d40619146) (ReplayFast.packedGroup 6 0x61420c83488c6f2874517460f9a36439a306cd1b268d11c6137826b08e1182e0d991168a5f038c0848ec68127138429785330b36024c6819256890312042a0429d98061c34602412789c234a414e8d03024e18722f2c0ed0c3516263a385e48aeb17843ac45638f3650642c44549811e2194408452380d631a2285c0e90f6e494c07644b587e2075a257c61b09c61032240ca0b08c106be27181ae88ff005c3884477802e4fb222cc7991025103e6068c410cc21a3c564940c88071cbc9ad43ab88b23862156c899255e03b214fc7e3171d07ee0738188837b0c6c0de803e835f210c3e34113870a0c0442d885d154a2a7c68f8d811a1622c477387d10f92195c21090fb1372260c05980f680c3022c0ac8061003e0a7c08983150ff606cc72b95230dce03a42014113853e018400f81590bc6044c37481fb1cae35dc2a3840f254a4242089c29f0226018400f83ab02b2178c0d782ad0e1611fc23b8ab11a9612046bb861489031aeca4f447f8d0606ba156c08b02b20a7c0d782ad0226409c1d58e570d762fec04a8a9f1a16083c23bc02d296611e2156c5e31fa625a433441af805a0a7c089902700c2007c0ac808b0bc624d40d78fd32a4625a425a8897039a0ab41f28ffd054e2202156c29f035e044c016902702b2022c7e981cd2a4624d415882b911010a7e03085e320ce154c3cf81fb251a0a0c9f882b9234d06be030801f02b2022c0d7831b037b11443fd41af805a409c1d5811300c2178c1078bfb17f24e4c0d794b317f906be5598ab11b02352c45880950c9a4da435d884c822706fc089412b989a2ed41c28bcc822711040ac812b1cae1b9ca669523054e06bc04685e30d722a441fe81b50912047c0898618825706bc22090a100c2007c0ac85e3034e06f40fd8d770a8e186c30a840f254e5334153812b091106f60168061003e06bc0d3844102b2022c3fd889b0756409c2f186e9251a1b9c35383fd299a0ab41538f2f09120a7c35d860d117212ec0de8523039a220a0dec64d07020eb43f588b1151e352c04a81bc853f069c24481b1011a00b40e683b1110617247f494c0835f110403081590bc6154c0fd926b251a0a0ca6640958086232a030c15908ee395c37483ab2a4600b4190909b08820254141807323ca0fa421386bb00c206bc449881510a2234c8fd86d2835f056423b83212a46426c04a81af0bc60a7a030c15908ee548c190909b012a06bc2f18061053f381414f4477812a0c842f181b3036253bc23f81fa812b0c840ac808d0bc602540d983e71b4e07bc23b8061113d11de2f18321011a02540d994ef02b20f9c6d381ef03ce227c01685e302b2450430a861b0e8206c40d9812b06ea22b21f5cc531d02311a1d5c159011a178c1d5847706420fac84d83e711264a34a9181fb036211fc2ab8da70aea07843e0447f82b20f8484d854b291e3ccc036447788ee20bc64694a505064a3223bc4db0f36007c1d5815901161fec18a91952a46103e00f808b0bc64a3414781fb0c36469c2a392a503064a9c21243eb9e1624646d343ab82b206cca9185e307d60eac0ac81b32a4606bc2f193c109b620bc190906101990fae0ac81b31cae548c2f18613075702348ca915f0f3602521d2c79b0f3a44e21cec08702b61ada1bbc20311d90d5e27d899e820f041c0664319904e20941064121987e30a49a4870d005a30d2061c6c308e1027e83c8b9d2c6e2f3a032d5bb0c89013e1088cda809b244c2218376802f037c0268bfb009a01945f9809f00ca228406f804d00c2228c839812108f22b6c5f88fb30baa030c5f6864f002e013c3058ba7073a033c1d58df32a3638d41f48beb119e1a2c55481d394a23442061c061009a2fc456d809f00ca22844519073024211e445285f501862e9c0e98beb08ee36ec6c440c38d06037c0328061114a225c44a9207230a03a428581870c320c6426e8704813f228c5f7804d813e228c06f804d185601940308b8118422cf48228ae718224e5c004409f8762228c02688a108f2019403090730242224c558902d11da3ee4474805b084e309c428892f167a027c95383ff1066411c15f8480813f225c4498f91050647dc1f0848d1f1e06fc8238f4f00d90136450806101be228c03290730242027c18080c306ae1934341868b0c7a3074a8c856d2592013425e878f0192313a1abc0df01860d5c59e8c0c86af143492a96468187411406141d38d8219540e98a2f1be6352c5278ab3119e212c48641d386021b0432a83eb0baa3b5c0318ae1047e074c5588ab71a9629447fc884b0d7e451a0e9c0f10602368c737801906ae1084809897909d6074c821833b07ee035a061c09f074a0484450806101be228c032863d167a030a00cca4f0031030e839847921d617546fc80c3182a51045ff8df31bde38045598f85032610cc2f340c3a1d6013c57780c3001228ba027c04f0baa37e418085b107d6005c6a987930f0e080c2758f831cde10821f5c5d5241e287c4dc8435149a2ac400c43a58242027c18088a100c2037c451806520e611e46178c37208a240431e8c132192193c61980171d5a12f459e8c03153602f60648c30813f018444b8893017a2ebc1d283eb095e1bcc618809f08fd0fae06f8061017a30dc0328c2f1142228c839812108f22404609864f167a17045178df31a26352c2b140bd87d6)) (q (ReplayFast.packedGroup 6 0x48020c4c2152301049e00b81892baa00845f681890cfe049c5f784d31b1104b636a8d7e824f04b40108bed031219fc95c847917e60f740ce805b002e0c9c3448b8d024e52cc85c80ed0e7e107a093c61f00422fb433f8ab11a961f7c5fa81270de61aec776419d88f20c9c00b83b700ae139c6df8ab120750626a0b802108ee2fb2096c47f227e00845c8812d206d05960e080ff0271035601f85bf0e6653e2030c01d2b75008601080171a0100ce06a852512f500860108f57004200ccb5c8bee806722940308021005a19ec36881650cde009c019416580424fe4b5c8bea8067193c71a8001145d00860108aed0bea228c56d88a508f21b442e7870f00660edc0b28d0b13f623b44748e6f1fde1a6c34e859102860f04230899f094e1e4c287416580422294368801714462a7c467947507d20c4c0c44033914a11e438785cf00420d44368801700b600cc18d8a23153e233c1f48165174e06261c98349019e36f20b2c8a50da211e454f88cb119e0a8c5258a230e1e173c56d8021002e3fe41cf8fbf17d6196c75e80090ebe2ac40c981d68067342c4fd88ed006623a20a2c70f1a1627ec4768e6f24521a740cb8914806739bc34d869d032e164448a40218bea228c0b28ab3144e2ac42e780330042229436885f50312051430041898da211e46a588cb0e1e173c50e869b0abe233c151869d02ce1e94015849900b22804266865b0001059645284790e1e173c01980210da206240b28601097a0324a59818d876222e20b2c5f5028b196c9cb8f9d17d502a605481650289062623c870f0b9e1b445118a2713f62a9446588cf05461a740b3881d0d36157c29a88ed11d239bc0cb88510fe6164422c8c90806700840c6819d0cf65a6c45284790e1e173c368803315662ac45138d4b143a232c04a88cf0d361a742af87f102ce0a8c0c48eb115be09143c389f1137238dc18083f88067229423c870f0b9e1b4447688e9205a109c428805b0066288c51389fb154a1a6c34e88cb07060252019c479114a1c3c816805b11d2214447684270b9e1b440e9803314822a9434d869d11960e0e4678535027a20741f48ec28067229436884790e1e23a40e987f11fe239bc2e7892f0066301c32d8ebd2452180423084c1141628842a0869b1ff6284c4168aa90546233a019cff10e1e39bc2e785f51d622b7c3c39229084200cc85e939683a759347588a0c831b008445285f51146074c23c86d10b9e1c3c5fa8beb0cb63ac45118d13144e27ec5268aa50d3a1d7c46588cf031a0a8c7378adb0ecd074e0ce867b0da211e45588d4b012a1fc446788cb054628745598a270b9e1c3c34d869d0abe059c0c48eb117d50626579893080432cf401086891b11008645284790bea008433d88c70dfe005c0e98d7d19e224bc1c188b90c9a016c0c48ab31562289c67580008313193438785cf0da223a44768851084e2cc417c82f3090a11ec7e28d6900da19cc40e8fc1129a2a7c06789fb1daa0622339d18f10fd074e33988a50d1211e42fa80210cf61c3c36880170d16595c5f781d311a519ce452868908f217d4010867b0e1e19cc45f87a51afa37c446288d39a6652ca462c70f0b9e2ac46a58a1d177e2b6c5d3901f09dd22fe3448b3d1b1122964528b3d17e522e600b8cee915f005c67848a597e624bc60280171aa25962451c0210cf522861f98640910b1c3c6ce902c90d313ac4d941d39566074c55b415582aa0f82408cd91083a412a3b8c14f01991d665fd80170eb227b4b234759802e2c2c5fd41278cfe049a269c5e109a51d369eb8ec68e8f077c120462b8116115c3fd46218f363c421ccc3171b2d07ae42196c480c30184698820f076207aa1c1c92f002e354402b4061841e005c678820f00c218ac83941eb9a8a083a030c20f002e27b43a6809b005a015c02d81eb12460e0c18080610bc611e43a380170e16214c1188a77084e1f7c9a18f0b073218846e2439991361d620f5c5e3041e005c3858399087a4f4418d89cb03d6090416b83e707be056c1fe928d2a0d0186107870b10d211e4030805b11ca083c00b8cf10ee101864729073041e005c3858021125e2d2403047eb936211823dbc1791e191e3606880d302191e2e15f88168eb31e6c0ad956e8e9b2e5c1ee8b928e8f30f461383dd8e2a1c3423c802d0cf5018603085e3257e381422f8835050655f41ee881722720afc442472f920e240c4328fa28e231134317470390be0dac93189028df70e8ca8a413781ba56ec09b411581ce0452379c4e11ce236da140c6fb1efe1ba414090208da71f8c2db46bf8b8614ca08ac3ad022905d60ba80cc8c27091cada8863102916de2db8657172e193463288af18b6184c4c38c7a8c2716dc32b8613075a2fca309c8af18ca012462d864d0d7e184c03684dd0da5184e2db86570c2631943928c7a8c27193463288af18b61afc02485b70cae22fc30986f30e06085463d470385ee0992379cc650c9a01b4369c5790a651afe073818118d916de4578c5b18ca193410f929b09a713840b49256855f03fc637426380920e6c2db806d017e134c131823b283224da131c261055e098a2dbc4dd0b6e14ca353d1f71e81074e5138df303a519ee33d892f17e1158e3ce85628d472b04a7b4689802e575233dc0170cf6300c3f28f5b172919ee00b90868cd3023c04585fe8833) (q (ReplayFast.packedGroup 6 0xa0437d8a8d1a1623ac4288815105e22e237dc00d017a30bc33d8c351162193433087db1806495c6184209801a02f4617867b186a082461042818bc24a6c104c6d31ae102460fa828b0ece1e8400f867b186a1e0c51287b714b22f1c45c82090ece1e8433d8c35106e1bec14088e1175e4eec04847b78cf630d445687db08a230c422f8f8c8f0719ec61a87db186220dc40241f58cf630d45ee81f511711d9e33d8c350ece22e237dc8370df51d9e3d0801f03ea2f747db948f02f220e425384e301911bee14082112ac2138c52d41f583ea30dc6a78bf083eb0edc05e8c2f0cf630d40068767151e22c43f086fb0c9a195c41781f5100d1d9e0568baf0df719ec61a88a50fb63abc5ca8767186107d60fa8c028df305e400d43879e462e52104c67b186a0e1c1c28bf1172a2ebc20882090df518ae0d6862a833f066c0cf917a817b02f45f843dd87ba372226ec0ed109a137231fcd0b1f7115fe18d84e90a8b1edc1f344b794d6200a253d5590afd02f605e8933094e21c42f78c37096e1aec31f85450efd18fe05e863f1872219c72f463f817a129c2f78c37096e1aec00689330cf630d42a288768bdf21c44398933108e36c468d86f90392123c3bf82e1036616ac01f44b7801a02f4253887110e62074499867b186a232c5528d81116219342a28783096e1e048f29133091e0b8401f4545894e19ec61a81c9118d129e33d8c3511a6300c88a887a880b24cc801860e863b0bec6d9419d860246d205ec0bd063a10140ce863e8897171c43f4405880a30c218ec31d0b8e05c218ec4a7186e0034499867b186a23245d7831d103a47942028c311b8e07241ff878317ba19348dd4405817a1f7c76d8b94863b24cc43f409785120a0c04b803f0a8a2d0418e40bd8cf630d44648baf089602f41c28389186e2f1c5ca8faf12560bec2df9371080a0e4a225c42711922ebc3ab867b186a112c61c84a7186e17bc2df85c71f5e11346018bc717ba3d5405689d1151e2ac477391b51162196401845ef9266240c44344a7920624ac443867b186a171c60184a721e1113621f85ee8897240c226844b007e247c2df8886920f02b49cc490385f618fa469c67b0fc230d2464c67b186a21ec33d8c3500ee22e2463cdc71171231617d83a10915162e414822a801b18fc05e838110f230c410b800d17e10abe50d858a817b19ec61a8baf07120e145ca80bd178e2fc40b881158d020454157847f8d0211fa157c1bf055d05c633d88a3186902f633d8c35070a2f1c1c48b9517e202f433d8c350fc2157460140bd817a0e0433d8c3517e20e245ca838502e22f1a45fc2fb0b0502f64808c21182619ec61a8385178e0e245ca8bf1118e30bc31e80bd18661e3c2428aa51566233cb6883e918720bec48e8e54817b19ec6178c35184222fc513921d0fb612f405e48bf8fe219ec61a8385154a2acc46783330652470c511899f0f921eb47478c38890b289c4dc832b2385057610b848519d2057231fc8a5172917e63db83de899b159411544c391520c94a6783aa8937114c454831b10ca427412881ad0c7d043e54780ad17ba17d41f48bf1087a043c79a8397039624cc246410f97e22a3c0568bdd0cf630d48a1810e867f2f1c2618a8f015a2f746c78e03067e2324087c0230cf630d45478d4b1d8a344c5468aeb1842043c9928e491d4608d4197899f09360da63c984ea867f2a3c6c78e03178e130c61c8d4b1d8a2a346fe8d0b0bea2bac467833f066e3cd436c84cd019e17e4182898122521e3461084f70e4e0da2261ca8f015a2f7433d8c351a962a346fe8d8f0bea0fd446688cf05421aec79a833f019e17e489484c3007a072c1cb8c211e06300a2c9ca8f1b1e352c18088bf0b260fd485683368b272fc42c982250cf630d43f18b9517e21f841778c028b272bac33d8c3518721f8c5ca8a8d1a16273c18091b51dce2a3c6a58ec5152a298487d88c51b8248a42c987db0fc230bc6c18c31180624cc61982fb105e43ba462c5f5083a11841d4820d099a2614724914301ed22fe33d8c3517e221ec5468d0b0cf630d461c89cf1dce0c048da86530cba00c42138edb185d22e63ed8c30914b19ec89348a38fc2300a43dc7e3172921e633d87db18691fce4588a8d1ade392403f4131875a036409847678f3a361226ec0ed0c2a185c26e80e100d91cfe54b8a5107823c9448a46838d061f845e7418f951e28746a586c11f823a2c0c747338d061f6c5e746ffa156329a273c6cb09cd1bce4fc80cf1a811a0e06f8bd100422f0c3418d7d177d16365278aa515663e143ad88cb119e16342b288788d8b222c3c2868b9a96287474846898d021bca33fc8a916fa38ba339d4a7299d115622b8455007e2194418867f197e168c33988168cff20c444988150ce70f4446e463fa3f239741bf4525914e18fc7b2803f0e9246e2291d01b1835139e5208aa51ab9133626686cb0d8e2b8c11544cd95d6304c36c822a898710f462e44c1a02a00fa253c8410fce30c2242d0f326350196449879d0f360192235c44b089a00fc23591e51f550e963ce889b1582086c1d2852288ff098c404803e88ef14e4362869a883f0eb480c43f99c160f7616985ec87832a5c5288a8d1a16385a1d8c38d0b8a16fc7d78f44873f24a4670439385f655fa1c1c48910f612320e9c6670985067649982fb22ee) (ReplayFast.packedGroup 6 0x17345f9837106f20c6c06487bf17aa2fdc420878f2db62fea1b8cbf3115203243df8bfd17ee21047dc8f3d17f502fe02483f9101202fc2da823b06e2268c09c8ef5011a06ec90285c307890dc607f83708b6b012413083751aca082c1b8c0a31f36506205fc8090092586405189a30b7a02fc1b885310952098410594188a131a0404944dd802e0e049c887e117d61f6c5fa802d17e612b45fd8fb309b912b6454802d1082243c3448e9b1d3a49640c3889b0f3a1c042568dad1ef5137600b9391115200b40068bf320f60e043ed87e117ea2fac1fc804910122fbc10784dd07d251cc2298da506361424a3781ad06f217fc6f1859d0232506226ec5d50fc22fac1c088cf1dc22a940db8df3263a2b843e580ef090a04e43408bec83231f6c3f08bb303222ea20c6c8991126285cb104017831a005a238c4f50baa3afa093c02d0019037e40084710ffd008655985b51d1d005e00b812709b9005e06f87590042005c2f989ed115e2eac5c38b4921c917ce06f87590042005c5d38eb717d907860f08cc48bb31fac13945c1ab764cba2d2cbed0d7a2fca2cfc5ab0b3e1dea2c9c3211d9628922c4c5d52cba18b2295c7fb1e1a019c0bc852a8a73061c21244e983ce15147e344dd81be1d62266cfc117e5035e06b833c80b7016c5f2447988f23152086c53d0a720432264c6132cda226c1ef44659fae206440a84650b4a13a215dc2f70575131e115894a88ab20bc3cc8db7067f204c15f887e864b1e84908428187220c4c8898c892129095e60b87bb290d06463408d4082e31e7444990f328320e443a6411393fe1182087c79b170902f64828cc91939024642f890f10623a7422a8905254a102c4498cc9208d022618384ea801b00345f8405f951e2a346a58d0b024a23a2006c67b186a23245d780bd185e003461b810f0122304c32e805f084e110c21e8c39178e0e144588a8d1a162c140448c3280bf003461b8091021e02f412b8929080217cc02f887d0d4a53cc0f6404d92521004221804d064a241484e913310e63f42087c67b186a22e40b8810f001a30dc489867b186a1f8c5ca884105f63a746da8d1a821f02440068c3711922f7405e805711a6300c67f892910820bec12b92011f9e36d41708d1b00da2c3447140a79226131c0d14091801a353c61b400d91922ebc05e8c2f0cf630d4006809117ba0c0c05683ef1a7e2a3c60982810226193433086d30fb61aec60185e10de630c2048c67b186a22e4048867b021e304c0538113151a342c61a819111450cd616389148413204c15f8882832330e405e84e10192396c61990731f71044e33d80bd185e30d414086610da6195c3ed8c0303a630c2053c091021e304c33d80bd185e30d435d80a70e1641cc6eb811305021bec32686610fb6224c3228c0318623c2c0b4c5eb2b75044e0488c39017a30bc35d80a70e321c6c0878c130cf630d44648baf15d62a3c5468d4b1a163fe4465881d0fb630c40898bc7069a107418c8c330f3236dc4514113821e304c05e80910d76029c4a29072814f024461c810f18260edc05e88c9175e30bc0538bc7087a0c6c0898a8d1a1623b40b48e6f0e7d05a605e867b186a008c36941138cf602f461a828120b61b4a053cc390cf602f46178c35014e17840898ff115661f843ed8d81180630c437d866702d1044e33d80bd001a30bc61a8aeb022619343308c0303221bec3ed8c3102d313840b441918cf630d45478d4b1196207434488b8822722c45478a8d152e36046a58d0b14a23e1446588cf245239bc3ad83f5099a1182053cc390cf602f40068c35185e2bac61086d30412404445884350866044c42d8a9708c23fe446588cf14a20fd4266875a812319ec05e800d186a23245d78c2f15d6000c61086d311622a3c5468a971a96273c528833f060202447fc80a7066a1aec46588cf1cc61d6c1fa81910aca075a053c5d90bae1c4c38b8625014e43ea19ac0910b9619ec61a810f18261f8433d8c3518061a0463388b8812323245d7833f060219ec05e8c35001a000c36988b1151a37f45478c210886043c60983350d762a04619809106d639d442f870b11261704989868109b90cfe001891d017a2f1c3d68abf13521fc424d43358cf602f461a800d00061b4c4588a8f1a96110c48e810f182623245d788cb119e20741f4833505fe0c045e3867f200e26a219aca81143e30cc3c2809110be204c6e880971941043e19a867b186a02f461788c9175e00347438a8f1a261b446a584c90cba17d457588cf07ea162448080030b26043c5e343358cf630d400680bd185e3a1c5478d4b1a261b4432e88c9175e232c46785690c124c9419a80030cf630d400680bd185e3a1c32e88c9175e164c19f45899a26287c30187930f221e32264d0e3119d0d362198d42843b0fec18a834d06920e8410e4387904e0fc47cc4317916a31f2001c8a7123a000c3a48867239d000e48e88a723aa000a143c41110f90a0633d8c35001a22c20fac91d0e5d068e4898cfc812302440d186fd17e1068e0fa867b186a30dc00681a3116107d604887a1003e02f4617867b186a19843698c030bc21624264886b050e42020d1cc3701221d9c43c8c3103462f742218bf083472a3c33d8c350122068c5d787e3062e08441c340918ece109c3d080bd185e19ec61a8c3903ea0a2c0488c37001a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x246c42f8f4106d61dbc26b8739016a00b404b883310161554a40801f075a090a04bc2f312362202004c00912361e6442f882f102600b443f85bf218a025cb6b803f08ae580a04bc00910be20bc08b8799102600b433d811a8077033c0994009823e06a404881170512217c417832503ce00ec3698799102614d4016800d012e114c22b83d107ae318401f854f0b3221fc47a8a250b9603b431e88b1151e344c50e869b1592424c6758008812f032408f81a90122045c42f882f064a1e6440980972626079c01d86d3005a003463890c50ae20c8425385a30b324b8466683e101b24b3c44a83e9019a317c45880ef151e2a346a58dfd0a9209240f688cf03df16dc62041ed823e02440f3803b0da600b4006863d170214dc83f87e1053906a608b885f105e0c943cc8813012e00b4221891d240234f41b594e10ab5046e41787990235047e3cc885f105e204c08b802d02371f0428880c880771e6442f882f1026045c453803b03520afc08f885f105e045c3cc88130236229c0168749121607b4862960283db229c42f890b105e045c3cc8813023606a400185a1274e373c9d896028237229c6598325051200fc2f687490235079e00b81e711f613ca0f3c85f105e1e64409802d03cd06a601680030352079e2b785990c4215520d4c67511060b3c15382fd009214c429985012189057e00b802d001a30a42ea812118a641ac34d411f840e220a08dc54f0b4256ec3254117905e3792065c01700062fe205ac91b08b5024e6a58094805f006c229831b115200b4017808b01260dfc81982d707be0f9c065817902bd024e081802f115200b404784530afe0b6c967898d0cd100be00b831b08a6024c016802f016a006c841831b005a114c049802f016a006c3f440b588a622a41cd9208805f1fec01785f88127024c00b94c10037114c18d88a900360dfc05a8fc70fae0b5c120801b012502d618d84531152006c1bf80b503ce0b5c1ea87fa816b0c6c22983e702f222a400d837f005a371c04980b5022e09043a4801f03be167c3e3808d16aa192c322851f0a09045e00d809302f2371c454898d0636114c1bc837f011e40cc16f82d10bda046c44187c70aee045c2e4851d0c8d046e1a186a2822f15dc82f85c8816b22a44c6831b08a60dfc05a824105be19a496740b591520c6c229837f0f3a2ca2049c8a90636114c1cd83788037114c18d802d003615141ef401b8036114c18d88a9005a00bc16d92cf215219a408486390f362962017c7fb051e019c786401b88a60c6c016802f050a006a017d3350b3d006e18d802d08a613a473c839104ce00bc72f9623259e09fc18d802d08a613a473c80ff022e047c00d803e805f040c18d8453005a13a473c802f03da4b3c049831b005a114c2748e790702073c07780b511622a3c5468d4b14d637f40d48b81023506a642880ef005a003483f8ae1187a046c348878f1005046e46783e91b4a21940d4803e816b005c016800d15f63134614906b024230fc2ea907f145e37cc50e92db0d3a1a6c41387f7143e3e1405a810c8127005c3268c5b26d2046c04941ed802e0c6c016845309d239e41c080ef0e161d241cb8bf9005a003436988b1151a37f483f8bee805f005c229831b115200b40068c5303de00bc96781ed0b3e0a140f38e5f0e920dfc73c8c41278a30ac077839707220e6c5708ddd0c4d07b6229831b115207b41bf82550ff60b5c1f34255802e0c6c45481ed18a60954981909684ab22a418d845303da00bc96781ef007e167421283df02f2371c12a4425805e4b3c0f7803f0b3a22a418d845303da3ff412a41ed88a60c6c016852b002e03bc01792cf0e16314c229831b005a023c2bf82d704f639e41c08425124251a4786817b03d910960168453011e15fc16b8e7904f600bc352831b115211bc37c839108491be600b802f005a114c047857f05ae39e41c080ef259e1c2c6298187283207b6081811f063e30ac8b98c1c805f07bc229831b03da1be437d802f0ff51bee0168f0d00ce05e47c087d68df3114c18d88a906fe219465241ed83de114c18d802d03da167e1ef86f907cd07b60f782db10ca00fa00dc59f0a7207b400d8da483df114c016808d01161bec0d881a90afe4b3c64981bd03c207bc43787c08df7005c454831b08a60dfc62986fb1b4e08ec84b46fb8636007c454845306f20dfc045839b0481055619081548de7205404b881284ab0de41bf824104aa220a353c0d901991a96454876a8b6f005c6298c2b0b6e2b8233dc91b0d4e263232bc91d08860ffc4e6462590ce00fa23fc049073600b42e386871cbe05943c087790a6606042be847f0e0d17ce00b8afb17ca31340a1813f021912b600b8bf90fc62e341cd8049014616d411d820b04c1028e00b8bf90fc62e344048049084e1a1c33a86810c9a028c2568bd508a62ff42de8bf3041e2fbc5f6862509da1f3c29688ef097a2acc5139459108217ca312cadd17f917ce27687cf0a5a23bc25e84df15664a9451388e10d763dda256c017073605745d388090d0e2fcc3408bed0c9a2fe41db846309ba12b469f8bfa8b6b19d45f7868117da17343438bf3041e0e6c0ae8ba7011a16d421383ab08a22ff45ea8add0f9e1f2c7ca45b58d0e19d41078bef0d022fb41cd815d174e3bd41b884d509be038c1bc8895078a03640a443719dea) (ReplayFast.packedGroup 6 0x1aa4006415382a600320acc1590019195e355800c8c8f1ba400645478a8e003231ec6ed001918e63a0800c8c4f1cc4006460d8e5a00322fcc72b001917c6372800c8bd31b8c00645e38dc200322e4c6df001915462a8800c8b7b1cf400645538aa600322a5c54b0019021e043800c8b6f17a400645b58bc600320cec3850339168e0648a748b430fc4450459f889219fa131c68104c5076e49981da85230e5c148459d8c9e2de2253c5ed094d05de0bb82848ac3158473b44778b9e11da297c8ab0a5d163e035860c8aff009c3c6414981c605222bbc3911e0901ce2f880728ae31a1c294455b8e1e3a7a015c02b11bd153e015858e82e342ac0b841d38c3e074a026d1e1009915263cc87d486cb24741b24527923a149a2a2c5e11bf514de48d89768a57022c7a142b3a3ca0aca289c68119cd00564958014874f247428942eb80d60baa1bdcef706f505761d3815c85d30ba44a7414b82960b42255c83b0955048e48781228343068416f42a5854a0a72097c12f0179148e543805a89bb57b415843abaa660a9a1b8d3f304390986a988254847b550402d420ba73e11e20ddd38705ad05d6a01805a81f703ec17341199c3e253a06cc2d30bda3ba204ec09d0f7902fe004802e81471ad4006409da0f611bc08c823d0476027407f8a45283213f402485bd0a5a1354b69409d813a2e9c83d846f023208ec1c0808d0092268c3408bed07f2083c5f787db17ea028c1b884d509be3bd407183c506f2148c06c889502e9027608c907b08de08f404e907b08de046411d83810fb62fd42da80be82332e9c83d846f07f2083c5f78381101204641ba842704160eac01f8bfd037611445fd890717a9082e1c0846f20f604641ba8049011a268c05196d282332024024826101fe29142de96d30092082ca0c84fd023112b66858d3a873b1ae400641bb8c3e1b4c26e846f20f60e045fe87e117d6130c3408bed2da603fc30f820f17e617d42e681bb156637cc8708beb098616d4256823b06e906ee5f9861f2da22fdc3cc91530192082c0dd81eb1f9a136426f857110a25b1c1ce91a1001906ee8a9820b01921e6442080ff078a06ec29196c705fa48dc952818511c1148e26a80d91f910dee487837a8987130c05f96d28987202402481650b8e403c493803f0b52169c43f910929b61de44188e4686f726a426142d982060b4c2f68dc91dd207fc11e92ff06f60b64170889b01c612c440d451f97561a245d4447f9012246c23f451d8d1213843408f971b0e371a288c5a9194a21b4170837e89f7192c2cd8e330a090dee455810307360dea279c79b0f3a0422274c88310fe0bcc16744d797a2530c46544a7ab761a9a03cd02d00f22ac200bc0172295128e00b85228257005c095446f802e4e4a04fc017013d048600b812087d7005c1f54357802e0d5a1b3c01706cd11ae00b84fa8027005c00943c3802e0f0a22dc01721b1115e00b8ef28143005c0504453802e520a222c0172269109600b958c8837005cb1a43d7802e44621eac01727cd0f4600b9368877b005c9b04037802e00da1b5c01722010d0e00b8b3885fb005c34642e7802e2e7216fc017187d0b5e00b8c4c85a3005c5e742cf802e24d2158c01718a50a9e00b8c0a853b005c6144285802e316a12ac0171835090e00b8bb6843f005c456421d802e311a103cac5088a34da0f6ce6f01f106a634d86a103324762058d07f0baa02c43d389bb14261a720bbc3f9296102f600b8bf8805b352c016800d28e6341c5ef84a31761025e2ea9056812319ac0738b648013005c0048091012e217c016800d03522fe46298c47157e000c61485d50f0e02f440e900102ee195c7d04177802e41ac27d9056817b005c00480910352311c5fc8787005a00340018c290baa025c090885f157e247461f817709f602f450f89bb22fa28bc50990e102be302c29a85bd20de1c0c40b874b007d05de00b8009012206a46238bf90f0e00b400680031852175404b812110be2afc5e78c5320d639d40bb8893176e204c18085351376284c34d40bd802e002404881a9188e2fe43c3802d001a000c61485d510be2afc48e809709f626ec509815f0a6a1c0c33492c68123217c048890f10620eec74e81ed082602f468d41ed921e0eec0f688310122217c016818708360ac4155867324ea1e7c725928e83db20c4487809110be105c46e91dd222602f605e857324bd06a60d481e7840e079c004809710be2afc001844302ee0dac3859243005a00340f686d305d21f6c6248c251ede4fcc4588a8f151a2a5c6c08d4b143a4b6c6fe8a511f0a212c34d855f1cca1c74263875a840f002404b8c7a82ef217c73a88932626110c83280091a7a087437981772001079e004809718f606a400482e700060024016800d03ce07b62ea821e83cf025c0018009005a509c0f387db12e5079e04b80030da6217c48e8009005a003436081e7149a1fa43ad82fb25d1079e50e869d1a961b1468383bd143d06a600496d2812f005c04b8bf90012025cb69411f80921a1c90240b5a50a046a04bc91b012e217c62288ff2aa202d40048f688237005c9ba40b5812e3e8c2df885f1236311447f82fb216e40047de846b0725025e004891b10be3114449836b1e821dbc17984d7091e025c40991e50169045e00b8c2918162edc3e98c46816b0eb401e8f68812f)) (q (ReplayFast.packedGroup 6 0xd247b881e5103a013c1a58a85147d02c6086825505be0b5c40e8023050a02c409384790a0e0ac43688023053a0e5cb6882a9911e22345598ab1144e352c65c8603119e0cbc12140b1903a141c16f810d04aa1af4011828502420a741a8888f111a253c158802f08f200045178a4d156202c489b80f99cde3c9439380f8821b223c026821d05be0b5c4a7881d05521094289948d04860c04182830705a2008c14e81210a5e2384158802f104e1b0434486e1054e0f44086452f809a08741548513291a090c18082d10046048421282df07d21004158802f0d8211e400b84568a270bfc02d846b06060e5c121917101d2103492984e30bc91096154804d043a0bfc2da842500b611ac1818397048645c4257c0e9095d1096093847905520b7c40e948d04860c04182830705a20dac011851315662ac46f98d4b084a0fb41584425853a013410e82df05ae253c40e8ff90d120c6415383d11dae11f2154c2ff009a087440e84250c8e1a44297948d04860aa418082d08a5f016c23592890606090a212c2ff009a087440e842500b611ac1818397048641740b88f72884b1aec44782ff009a087416b894f103a52341218301060a0c1c1688023072e10f414e81210a5e290c158802f104e1a2437082a7084a043618c810d08fa1a6c31b8ed68a5f5234121830105a2353c09e86bb05be00bc29740858d221a34036821928f609fc9dc810f010914be23c80170d89003e455800f0a5d1b962e18df48dc715f43e342a9887a1a4434692a72a4e01b41ef82a904fe043c0ad46e18562223c7fb83f7153e115c4fd90528d8b223c38790df11d1195e0ad86570f36227a234c63d00d907862348d5703c115b649482fb29ca3f3a026c7a508a6013440e805b017a141e4948fd089870b7c38785cf2191118e49486b887db24a4aa6404d8f4a130c16b804d08a6208c410881d0ada118c283824305be11e438787190e360b5c05e892907da2acc58286c500ad0fb616b8789017a404c4dc913b0ba60fb415e87df05ce0bec7e743ed929e1184009822b03f20fb236fc6390b7a00fa35cc8dd11b618f468d4463903a0b5c3d28453009a130c2b68479002e118c28386b88d1709c434546b985a21e240b58ab3202610b48988ab9104620844a782430d721b7410687b307d91ae63c4827103f21a2e119896c88c71e94229894f05ae0b7c3c48823009a11e4261881d0ada005c0618463048602f434591310d8a0d12345c351129e0b7c3c488230186208440e86b90e521b744ee820d0fbe0b9c36288f11566404c34546b9868a09c449486c511e22ac44f286b88d8b24a4532863d11b51ae61e383e911b91a2e1c58f4a88c70edc23c90c90b96173414e839f08c5030e2e786bd137244c4520842f0862030c34d456d8606090c283c39f0179118e455851b04c6118c7bc87dd0a0e0a9a261c7a50986114a2a2c46b2335147e35394050019144e16f82d72da20a7227ec7dd054d134650e89e50d8604fc7a4404d8f4a114c02684c384aa032e6a780bc809b17d402680cb0509013616f81270d7a1e942e782d708a6243c3c4804d053a0c34292846b06eb1ec48b343458fbe0b9a026c7a505be049c35e864f0baa0b5c22988230f12187c09087b11d5a459c51189fb0d3646341a2804d01790d1602d830f0be50d0e50e83430a7a1a6a1a1ca1d143e4634187849e861b243c1a2837a852707d42c3425185ee41844408251042a0aea128c2db052507d62898dc70d1100ce0198ba6835328741858a81061a04340d441e98d8e173c34540338486490c0198375048607a444980030da607d412888b083d3130c01981e906ea090c1a188b1013e134417d88670c750d0e5d88243068619742a28baa89a324740f48381013e0bec9008e310af6210491d884e8987161c1214033800600ca078cbb104861974330851e806707a45d18bad06ea2ec412186d3024e2a346fe8ae101e2175404d8a8f143a344c5678009176a130c1858bb91a9e01345d58ba520da1af475186c3224600ca0f4c375048607a41b286d3116209441ec41e9824e0dd40048bb503d22ee41b284c39762090c5678bad0136063a0f4c3751dee000c1cb81e886eb090c1ba8b870a4e161a260cedb013d0dd63f1824284a3090c04e8669070224740f4809f05f61c4426041e9923a19a422488a9098617fc12881a706ea0de424881e905f60902261c8a9089224746fb447f8fc603ea0c7c5d5151e063c41292da879f173c1e7891685bb0eb42498183026904a626885c30251098e6ff82dd0a35036604e846f20f603645f7857710121ef206cc09d08de41ec06c83810c3e1f845f58049201e1a1c2e38533240a16a427e903f0986536c25e847f17fa1b1435c856d04c649b4938456d8c3e04bc5f688f30ad91ae634380490d7214ca362c5c70d0e0124299871f0d731adc03684df2da51ade0e385f10ef5036627680d9201e32b45f7457783fe0f7200fc01f0aed06a644781a882e71c540b94325864a1bca0b8c79b02e10136001804c8d6b019c861468f8d1e1d52359c68f0e091ac634787508d5b1a3c38346ab8d1e1c02354c68f1e0d15563478554801b1adc00646a78d620032351c6b300191a86a14800c82b7056c006415182a200322a6c54d00191a46373800c8d1b1bac006467f8dde003233dc6ad001905360a6800c8ce7) (ReplayFast.packedGroup 6 0x26f471a8084849f1a6c308875e849b373ca35912483af0b7c12a86bd0b9e0a740908445050a07442d88a4f1d7e3aac27a84f90ac107461429166808301041bf41cf8f821efc56085ad0afa2364355806702f6086c0f183e48263071409841bd85be253c14e812106ed001e00380bc825322247e7888105c20b6c1f183df02a6226c72883c4819716dc3c780250016032c38586df1f720bc45588a6b025206f433f863d11b201b410a827b057506f6470800d254a14d4310856f10060c84441826705c20f9a094c67302b623843cd8a852549032e005800f02a6056c3cd86210f7e0f142be86a6801f1a8c1ce867f0c7a18842ab963300da166417b883c800f2074026821d0022001c00780cb02520b5c3c7801704aa02642db81bd0802238433f863d00da0854a30858f0dbe099c13f81cf084e0f6c582839d156214d425b41cf8c6a1f0444d865707c106f6026821d0022001c00780cb05ae095404c85b702523dc41218249002e0b7c15881bd05a20c6c21e839511560de4588920909e6042c08486df0ff600fc2a681530a061a9c79884ba837b1e3c4a781bd15622c149148ff108660ebc20e846114220c6476283f701a62a945539013227626e4537833d0e52074473d41bd8da22094413894f1a962a047628319118608ac36e8a39037a2c149148ff1086611820dec233129e2acc55b8a5f14a2360c3f785170a2a1d6c3b2871b03ad04a605e805b009a08740088007001e032c16b878f002e095416f812905621b4403b824307aa5b6c1f78aa70ba6174477191fb14de1c6c38c80db885e036a094c81d08c5036e1d7801314225af2065c2d709860952007c00f0179030e2db831b1156296478586571aae06f436f92ef073a14047af4025a546237431e92a4801f003c02d82d7000e095400880250046026614e812121e90096026821d001e016c17387e5054e032c1688011009e10cc21a8231000e095416b82df129e2074061824301b60ac4368802501a60fdc4fc4025904a209c18c88c3048a10744ac89c10e3248a4012809921922acc33c89ab049d036e261846281870e8c02d831507f60134061821c81970e0404f83fb062a030e51f834921e635a2027c2e705a208c400b82d7160a29dc5598381013e297c1fd83151b06013c51f83490fca13b406d8129054d003e17382d70f1e005c003825500220b7c4a7881d0186003c168842d046202f423182b10da242d48fd8c7d14ee0fcc55c824d06321a2c36e400f85ae00440038255009a003a061c78f129e173c38786bd1372224489880c3148210c421782a10536463434d81430a7a14ec0f8896d0025003e472821d00ae0e44189878f05be032c5598fbb1f72048445585b7001d032e1898445137222ac2e5800f9982003a003c04d043a0b5c40e80bd01960ac44138825000e016c00b81cf05620a0403b8243015a2ac47dc8b0518fa048421382d109e623da0e7c2b105be36dc3df82a709c6098c4a78077078a090c0b080ad04562ac458292290d5d0296b688ab10fca02b417380770485001e06582b1017a013410e801105be0b5c00b81cf000e0a74090948d2da22ac46a58ab314be37cc10e894f103a090c7fc90c90632230c45e8a39014a0b9c3f784f50caa360c3188225046603bcad482d0800f0ac440e861f000e0a0617380a58fca021634482a6800f1e3c1db85f5129e207403b824305fe0c84003800b014a056c0b68ab3156202144dc416d8b6a23a4582870b084e1a8c1f08691254d02163c78825104e352c5358ff906320b244d785df094a12840b6400b8f3a3daa003c243104a209c2fa894f103a29746a58a811ff2021418c80070016266a042ca61156a23a438d9229160a2974535878f076e02140f684a5100502162da878f076e253c52e8a611a9629ac55a88e9160a48a4385871b03da200c73d853514221a9c02c80851ff2090a0f6c2c30bb1073e158821d05be20743608fbb1562352c4678a81045e0fa42e585d50bba0a740e782e701ea13846db91810cce07b41d28614839f3eec5588d4b043a253c40e807704863fe418c88c308fa28e40e782a905fe0c84add830f0a1a0a043df866b01ba138c30b902b01990c3e12487ee85ff1e6c77842a980d6019c0c48215078a043cadd82818cd64cba131c7e505cd095e10b8d6104ae1f1a108c67f08d107b627084728023004405e41e599e643820cac06d02d3053c253410d8f363ec207cc5ed02d2191207ac7e5054d02c6180805b005e0b4200fc90f06f6126c3524011911e2234026821d05be0b5c4a7881d021a0954058805b08d60c441848303048605c400f82b1104e20943688d6101ea00440ca829d02420d0c5178a4d15622b840778daf01f211e20cac2df05621b441818243072e0d9428d8479084e1c3c15488ec80230e5c142851b1bfe47cc00840f585620c0c121825505be03d432d8285054e098c0818f750dbe345a07ac12708f20b7c368830304860e5c1848311111e223465c82a9145e29347f78f2501ea326c28d40f5911e0a7409081ed0c59007e235805b0606090c1cb830f06120c4412a82ff05be253c20892d7134a0a0464b80cf04220d2c24a850f003e260414e8121050a03d404385470c7a147a07ac88f0d7a3a8c5118dfd13f644dc34e819501e902c605882d10602090c026821d19b608641d183fb05fe))) (q (q (ReplayFast.packedGroup 6 0x714244818307fe31b45de867512462852229c73306e10dbe17782fb06dd10d65e4804905a21934369865d178609e409b442b85f6023c31d4425813e11bc2609551201e182c177438982a60032109c04909aa04c41094327864e0e2407d43db809214221e4cbd1005e2f9a1d8c44d07c10e9633384d286ff19341bf439189ee11f21bfc31f04990de60fa80f486ef1934342434b82b61a8a1a1c34504390c7638f902e862f0e4451f431180d6019c35642698c8612cc28242518e8e1f12042c007017900461288262800f02140038933002209a418883170efe16fc7d790fe862f072c003431184d2001c008881d06220a9c18e8316867b178c2f8806c863b16fc3ba8faf281e098a18bc93311120bec1314311810a554400342bb8a6216a49024269810a001c40e82bb0b7e0c7440e80070576061c2df89331fea21fc17d82f90b520b9c036857d04d10aee0088085000e24cc18889a90a6e0aec02d43118022001c40e8311048610441d8840d062e114a18ec9332dc61dfa18bc9331b6621fc179886c86230214003831100b64a9c2008453009a0b9c49981cb1c5603d2188c327057700447d78085000e24cc1db82bb03960e5c741910f05f200fc21180ff1f1e06d215dc9331a36171437b8cec84bf193481140858022207400389330352021401f82f31112171c3b682a7265a098a0d4c5bf04bd0216499873b039a48042258366809b24cc18e4011800e20740268085017a00441fd81a9027f178c2f8813e83530fec49981cb074607f4226848c802302f4003804d010a207400885e30be24a9c09fc06d05f224cc7fa8889089a5352008c085017a001c02681a90022109c49981cb03fa0aec01f8627027e1dfc2e292a68577072c499827385e636ccaca41fd8b7e18343bf413f82b2189c1f0889d0d45004640e8007009a02f40d4808503aa0b441218301024e11e400b82d70022095409f83e91266049c23c8393009d0756499809f05f63fd42268eda827f0c044998a1905622094413812708f2075419c81cb027e07f42e683c3053a17e43be41fd8602455209fc795027d07560938479076e253c4e489c314de342c4e788f106be1c2c6e985cb1116174c2e886a70a6a200c84481d510d106a605e8085009a001c40e84530bd20fb20b3c2bd04e502160268085056247840034085802209542e7804d076e0b4400382d7129e207402188270d8e021423c816705ce02f449981fd0632262415d81c9046206a452e8d830fca13b415385c7111215c417c95fe857701340428167017a001c40e82ba861f10cc20e42bb85ce24cc15d92a729e61f94153844b10da0b6e2d5955083fb021405e800702ce013440e816103fa01b40e582bb8b8a24cc173888910fe0bcc0e6803f0b5616a468782698ae203d20fec06b05f2072c49995951f9d05e649982fb038636cc79741678086013400380bd027b24cc17d8db3254e0aea042c04d000e207405e84431db60212026c007103a02f4026808505f642dc20d8eda810b0b9c3f28310809b0b5c0b382b1104a209c235805b00220954168894f08f210b409e86c7010a2acc02683f318fa40b42cb831910b21c8c20e413d827a016c1688479085a0b5c23590b4827b001c00882550b9a0a742fc888b0b96016c1688479085a059c1588453017a11ac16b894f103a05e40fe8893002e0b6c35386a30a6a04f4804826902c20c6436e8271079a29c440142699f5209a4338864285b710b42f185f100da0f1417c82e705b632a41c0858285b727440568a31048507f62e6829d0bf2172c0fe839d0d46178c134880c83fb173414e85f90b9624cc0fe81c90be219c43be417984aa173414e85f90b960b6c0bc8fa9236e09542e6829d0bf2172c449830f0bc635a49e686a6861f01b415a8cd685b717e41ce86a30bc6061c206826908460ad4406889319ad09a6258826883fb3ea48db4167817a001c499846b00b6004412a82d105ae2074187821d08b61ae440e81fd0b9e059a0fec42d08f23a7420981fc82cf26e4559889113d6208c410894f103a0b6c1e683c702ce05041f4820d1d3a0c5c23c42db903a0b6c23c87dd06230a9c2e386871ddd0c3e05e8a19000d0b6e4dc8ab30fea31f209fc7970afd02162e7913b13721e5c3fc87f7093e27a2026c9e715660f241e38141027e1fd4137820d11e21c8420e4011817a021440e804d002239c43df40858cfa001a008c0070cfa001c0088085054e098c15dc93307250216003804d00220b4404284e30a860ac42068243254e016c0568ab112660b5c09385c908f20aa60b5870b0445021649982a7103a021423c82a91cbe219c150c7e505410aa64998eef219a16fc15a841b19ca2422042c4e30a860ac42068243254e016c0568ab113a224cc15382d1103a40b4385871f053a021407786431b9a1f942d482a1a4020b9a042c93305a248c455682250702027c17d8a28809b001c40e804c8023001c40e8011009b42c4229401183ea001e0038479010a02f416b804d0022049c3c7800303ad0a6e6b48a3126410a0648e82fb04ff48047fa88671f4618bc01f424182420a9c14e83d108e10106454891d11361e6c3ce80030b3e10ac1208040810b001c23c8127017a02142ea8003053909ee6db82fb134e1efa042c00708f202f4026821d05ae004440e8003024e0b7c3c7829d1376) (ReplayFast.packedGroup 6 0x2dc1c0816700d206643388edb1266072c17d920104de092c0ed845f142e07fc24e864305ba0074282406981360e04237809f016e10540b3820b05f6090c1528069009506e62a9879f102505ae1228235045626dc23082771fe22acc55889b90ee608cc4b7404b85f6012c441406980e20b7c158885108be21841e381bf0202016c226848907d201a40da81590d821c3c22b406985be0ac438586390d82115a025c07105620bec12182bf009601a403585b90372016c1e3885102d506e617d844d02d6117c43a862e82d7205c82395b50f32031412e404b857e39b443a88172b6a097422c804a82cf082c04d8415054a090c00b816700b60f1c04d80b7013e11bc158816b039606e41de8eda82d711bc04d82b11252016c04f82fb016e0e040b58493091606fc0fd416b81360b7c23782b1125204ac1058017000e0a944a780b707d21ae4216878f0e1e05ac55889e514d613447c5814101bd07ee494846d2792119c471903525e5059e04d846f013e0bec1c0816715460ac20b3c20b0136005c2378007025610541538243016e0a9404f816703aa0b7a0b3c7dd043a0edc3c7861f0602253c565835515662ac44dc8d4b14d636347fc812d119642fc40082c9048a07ec8b589b702ce1b7a1aacacb0f1e3fc491488eb1f720d54219870b08c21074505899103f6232c5538a6f0ffe352c9148a4d14ba360c28b851509e21d9471680550a7d07ee35d86d103f6095220ac09f08de0bec04d8243016e0a941c0820106de0bbc90082df0c765b6444195b5047259b448e89290856170c10582b100c24a1c1d58007002e2b2c1e3805b07c60f7c0ad889704f217ac130870b295d0f1e0569232875717b440b8dd100b61d4c2a980ad102a56ec55888931a9a13ea030c7250a3a01b40e28060808f011c558438591361e7c0ad83e484b756d412d433185064fc4226867b29990c262a8844c85eb1dcc8b784ea858b154435a8b0908a50ade953815484df0bfc00580dd086d06e6495957f11c60bd47be409b81360fa405b809f08de0e0417d87e10fb60eac1b8804906de1c9431d87a31106071441f419190264c4c2a5806c8137026c04f82a5070a02dc0dc82ff001603b406e819083f716d417f800b069506e63ed837082c70dbc900409b84c2027c152838500662eec05b846f07020bec04d8583176219740fd8bb90da2233c54f8aa91a1629447928163174a06e424481b70eca16bc441836f08e106e604f846f089a10ac2384163919e2a7c6858ff1155229444f1842d0612394c7c583c710a20b14441841d0b5e26443b28163037107ee17d8583176200cc5dd89292b4a124c35d81b715461ae44428ba481370a941c2846f01362ee468d846f1252027c17d8db508e1026e13082a5070a07ec5d8865d013e00cc5dd846f05f602dc1c086d1119e2a7c5548d0b14a2081404d87e107560dbc31d9201011e120c030420591d22a4c3ad41fb884a11c205bc09f08de0e0405b837105f6035c0fd87e70755025e04b829c83f70e04237809f016e0bec06b8199854e1f741b8416185f636c4494841481af012478f82b704c9011e8318a571a96287c71288cd2b163fe42eb80590662280402387b4816f20bc06b82a5016e0e1401990a681af027c06b826102c214741d541618fc202da06bc0d7016e0a941c2803317760e042378427085a2e9409dcdc7038a0ffc1c140d7813e0a9405b838508de0e0406b40618cea012424a849b027600fc03081830f45035e0198bbb103a0bec4208bb911d6543c55886d11a962ec446683e90b0502de0fd87a5054a027c237838104860c0420d820b05f621046e38843105e0ac40e28473025605844a7881d0492127c226805b015a0fbc913931115562ac490c8aa5033209ac138826f11d6165c809841d08c21ff44ba89a11372081439480b701ad127e0e282fb103a12241f488cd153e342c00b88ea829b0534351449b8202125633a8fe88837210423781fb0836027c1c082fb1086247442742b9837e3ca408082b92c4e06d2234c0491d31107e02485bb0d0e31b48348fe685ab0b540434415882a107a0fdc81d054a027c237838105f621046e38843105e0584095846903f612540ed82de892b027c23782fb054a0e041c281db176107ee105812b013e11bc17d808f054a07ec31d84718fc20eaa0fdc38104860ac40e2847108e607ec2de8017160a1e3ca878ab1198e1aec05685350146054c02d4473884e10b424492a700b507ee3ab8121053a23b490c8ab107d20ccc1f78d4b0b3a016c465825502a61aec0fd4471802e2b2a234c585103a0e040938033123a21941c2884f1c62221c4a782b1084e110c15385af0b7e016c16f86c11f822aac9888aa704e209ac13785f3028605042308013097e08aa231c91d05f648047fa8624854b0a9434183aa88a70cf404385510c1a1a9a21acf8901ce1652202c54b0d4d0ef64998d1b082a10046d8845d0b8a4f2497990590809018675a8060854b109404f8049174611bc1c082fb05de09940ef845308c6371c0e282a52cda0e0a152c425013e114c28e8ba3070211bc2318841103a135c5528df31b8e07145e8826105de012417d826503be10d40c183ff18da3f245de867501de0ef415289230c59118e28e872506de0bbc02482fb04ca077c21a8bc92402220c49485af0b862f445ba806d2cda)) (q (ReplayFast.packedGroup 6 0x1412582f104c200945fe8a7d0f4a2fb40b58ab1156e28745288bf70b9e2fcc38786bd0786173c69d86bd198500965fe80050496003c5468d0b05e20762007c84105e222c41c0809d02ce192451f857d1a59001613082f106962fdc3c78bfd0196092c1788005041e02744588a8d1a160094a59870b001e030e02b9266801f16dc1258841001e226c07187bf09b218841e2867f0d4d003e2db824b1082003c01288ab28a2227c3cd84f325de13ec0a886a10a22220c17b8f5900da18f447040258b6e22aca28831b14b21e6c279815b004a099436f844f2609009601288d90185083e12585b7082900161788005013a22c45468d0b17e65b445f740058496032c3f08beb000a3b02065cbfd080a092c42082f1041e0d4c04e88b1151a342c9d48853019629f21a9c24b10821f8c5c68d61042e226c8798f168197032c760420f841e2efc5f794b30b9a32c45598ab1143e0d4c64a4415915605c4795440584c22fb21e1c69b0eb6126429d85190ac102a650e8603015246321decfb918790d6e407835a86e34acc20b821086b318f4202435585d22b3a08cc11915cd0d2e5f6865d17e50cd620388dc804b4a8c012867f1aa90bc605e82f12da620c4493833485e35b4c8f0892710822a743f187e1171a2fac87782f705e2171c2258f7d10da238c2d5957b1eb10d264048576866b236c19a85e88023004416b4335953a20c449391e10f3233d446d83491ef60cd47be4349924e0eec3d78b6c868f2144225964c866b0ad48468819196a155216cc12f11610af60ac86270d45060e18d90f7089e15da002d3d7042e5a040c188d71aaa0012155c5cd11d61c9c1108334854b34344be427f82a21a8a13bcb8f05b22f02132c0870695098605e824b10821f843448bea84bb1b4c68c81f081130c14044424bada602f2122c54b001a007600e815908bd08fe22881b48417517ca5941f1a34223a43878c2283cb003467b86a283b306ac5f941d78eb60756386870f185906ae38794b2833334ec5728c2282d729f469d85b30eed059ea5680bc8257072c33e89f6822f00f41b98e82818b253c21081f1140a1f643f284ce816f09542e787f1010a253c4ce89b9226229bc52084311002037c364811c81470b442a2805a802302f449387f101460a9c05b8f7d08ba21243ee821d23c2004205bc2a702362104307804d04c5028e00a82e714321f7c10e40a1a24a2d845338dce813f1544353409b8bc60cf420682f9106a19dc249404b8a962062023c399069203b491590aa806b0d1c44d889d21561f1428f84d5276100863638eba803b054c0dc904902b500661c0846f013e0a9405b809b129e090c18082fb003a0a7400c81270416008416f8121006a012c32a828507a2147402482ef0c765b640b183711e3e096c11c8929056a0ac403c805b099204ac00380472da1012e04d801d0042048416f8019024e082c04f846f05f6090c05b82a50702012c024836f05de18ecb6c8163110656d411c966d125216bc2e182b10142005c3098799018a4a1cb0a8dd1036e016c3b180ad1499028647483c7156e016c52892a70ec606dc3d1404b8032049c105809b009621441538035003a0084090829d01420a92025c09b054e00d400e802102420064093820b053a0a940258017014313d463a8df314be045c318404b80420064093809b08de082c05b82a5013e0e0402540358136007401081210032049c10582a504860c0405b809f08de00d4445878506de0bbcada90c9102a0b5a01ac03500420064093809b054e222c00e812105be082c14e885103ca23a201ac46f016e027c01082fb11060afc3c288130f1e04aa010c019024e007404d829d054a090c18080b7013e11bc1c081cb222a22fc76d82a707d20ef415880210d760cf42e482b50556098432885cd006a3ab48b38a270f0a2a94468808510324ec43c387c7043900d625e87c701410086237809f016e491404d846f0702027c45f81cb0032049c76d83bd0562090c01092a700b602b455893c9084e24cc05b91150416214417088f1007e1c2c0d5877d0446028c32683c3276200d43c287870f7e087201ac851013611bc1c0809f117e072c00c81271db60ef4158824300424a9c02d80ad14ba02dc88a82a7003a0a74152830109ea00d408bc3590fb1008649985e3247e07f42264019813e11bc17d809b016e0e0400c82b11252058c01081cb117e3b6c68d8a790779008604d801d08de0064158807102561e3c15282430602090200cc01d013e11bc17d82a50136090c05b82810416059c02d8021022e00641b782ef0c76220cada82390f1e170c16b92a70991006616f86c1053a1c7c2ea894f07a200646f9823f03b22ac455b8d4b143a156c96d8a511ff2212c2778829228d045e05b81d508dd0066559829d0e3e0b7c1e886c11fe20062010c09b02ce016c237809f016e0a941218301003a00843d281d503ae147412040218136090c1528301003a0a742ea89b915662a940b3805b08de027c05b828104160bec4a7838106e2045c02491150c76099478f82df057a07cc14a80211ff2562c914816a822f0a742ea82430602287c517871f054e090408b831d039622fc326825513ee4a9a0b3c09b003a0a74237809f016e0a94121828104161c7c03c401d813e11bc17d80b7003a01a648e827e803b105404f846f0136) (ReplayFast.packedGroup 6 0x14143821100ba00443f18b9717422e6c5c48b9117161c3c2e78caa801f00141438929001d00560538015000a068c00888410349029e0538011018e05aa0c0c70f016d031e00a80b5800a24a44208180802b0054053c005125202d442081810022029c05a80051082004406381a3034b3c0468d84130afa1efc85d87c6818f069411780b480bb001402e8313071a0764002892906e2031c1cf84190b021aaa0ecc2b5000901760028d4f00ba0b7c0b0821104aa1af40ec829d0baa090c00289291082060402d830303f60b5c008878f03a212f41cb85630f7d07660028d4f00ba0b7c0b08211061a11e43878243000a24a4420818100b60c0c0fd80b785ae005c3c780b680bb0584002892910820604008805d014f00cc906405d82c20694002892910820604008805d014e076202ec16104960694002892910820604108801103b211240d18f010082346c2be805d0d52544a125c00512520584420818100220c3490681a502c20c34117c005125221040c0801103b107ee0028929002233d41dd8d751a35076688f930d24cd069600890a483033f440024161802a02d600887e8802b0d0c008c0050022286418b8005002221048e382fb02c20cc2008c0050022005405a401180224a140c08161800a24a40b0816280230044002847902c20a020c0c01104ca001417d83950ad60014494837b08923f7c2cf40118302001400a92850021060647283170302001417d892908220e846f088c520522a8c0d28db1066a07ea0c0c2110302427c00882650da60c5c002801911622a3c6a7801f03b106060028011053200146a78831050e0c5c00882fb12520994369821104960fb49428db51fea1aac0c0822e849700643ed824a866b00144948162862f00141ca82fb000a24a418b8d1b108e537446d4317800a24a41b04211800a24a41084299802a4a12008c00500e2116c178829904ca0a7412a85cd000a01c416b88e510a6004409080a302c215b214cc2f104aa0014038845b043a00141ca8265053a173403882d705f624a442987dd00220a9c0908db51a360a642498427087a3ebc898805b1fea0c0c6d8902904850bc66a78004856b10449a94265800a24a417d82b5062e21048e3826505e20cc60028929108239b42bc919884cb00144948e3f108209949004317800a24a40b082f1250a0014494816102360bc62ae8162856b000c0024265800a0bec49485ef1f9e471c17085c51a36535430742618386111c248424b98762f2c7908be084231ae44248db1042238ea117c0050802083e226848e80ab3c943ad875f102201542f341cf8f320cc42a886b4835711d49e7418d8b6e1b7c04f41878aa60e7204fc09f0d46056401f4167975617345d6401f8b9e4012002c005031a02f2002c24b000a3c046938187003e059c0938261050a1aac0d58f7a831b092c0028f011a4e061c420890f003e059c13091e11efa073c7ac82b521de02ec39a89111176063466b401f803e02f2091d6e51001007e125800502ce00cc093826101b200247808d2710820fa435d801f177e2fb45fb83010b9e1e3c8b38891097a254c7da401f849600147808d27030e00240b3812704c2048c18686ab003e3dea0f0c22f06d2287a0ecca1f0fb6294a0e7c0050e72533a0d5c90f0a49059e1a980bc819740bc66e854e801f4acc2038315066a36c49ec817b03c1001605e8167001e06ac002883105e20984065828502ee015c291820f0f32073c0ec420f82ee1fa2065c16705e202740d58005106209844588a8f1a26032c60f8c430b9e1af430084bd1e7615aa065c26102ce0bc404e88b1035600143f880cb17da02a635e80a883b33fac3cc883114b2102c95285ed1ad2428c5844167817a003c00288310fb62fd43cc85490f7e372c2be831681531c3c2e78a8f151a2a5c1e08d13143a342c52880250c021a6c737897f09321202007c0bd001e0064002824b03560bc413081d9001e00640d582f104c22b6c5f68bf30b4a2efc1a58ba70b9e1c3c8a188b106023bac54783c1143e02a43c9879109c9003e05e8005049637a40b381ab05e2098400781d9983e310c2fd85cf1d0e1af45478d1314d21802007c24b03560bc413081d917da2fcc2d28bd50696173c0078407062a2a3c6c98a8c83b3001412583b70a9106ae00282f104c2092c0d5820f0a92076402b838483b309941ac820f0f3220c400596c722a61efc0438d692d2e085426a83c50aa219fc0a888e103b23d9c0a485fe870b00140d5820f17a90d662db88ab1bd5099610787991062038c2a9969722a506ae05e8261000a092c0d585490f3220c4178809d17aa015c00596c722a61efc0438d69042a13541e2815103b21c2c5fe8bbf06963baa0d5c005106209940028831003a4a9480b808706b206ac6bd8289070a4dca0d5d2a507c60a0c0d588e086b320c400e92a503b20e741418553225d083e418801d041e099631e854b048a2c24043420f87a60c6c952901707c20f940438451050600fc03685510cfe0e220ecc3590d4606ae33f806c800b001405e416b80ae016a012c6cf0acd00161788261004a00140bb90310cba4292002cbfd004a001412582f104c22fb42e780cb0e1e1af40b588b1013a2fdc0d58ab321921f8c5138745098a2e320b5ca8d1a160762054c5cf1a2602a2065c2f117e5009617882610696)))) (q (q (q (ReplayFast.packedGroup 6 0x2a7c1eb8a8287d71f7c17387dd054e11e41588311022a0b420a1c3b702862a7c68588ed2172109c07682790d82175482b83d7860205120a1c8cb1f821aec006406f905220ac106881f076e48a473790b9083a03b40c9827900de050a1e4c043043a0f2400e430f916a370c20e41259fe2049447488eb0e320c3a1e4c7dd0fbe0a9c09b82e6862302b44e883c70fa248820cbc2b1015a2ac44768079084e2d34168414382861c3c3608829105648a473784c7032e118452581930ec1001600283108787001435943bb800a1ab21d5c00509d100be002802e8037001400d41ef800a07ba1d0c0050a710e7e00283ea871300142074385800a54621bdc00519310dd60028f4c86e300149ef4369800a34221b0c005109d0d6600284dc86a700147ed4343800a4d2a19ac00527390cc60029464865b00141eb4317800a2c52186c005247d020e00280828613001457f42f1800a313a167c005059d0bb60028bd08563001415842cd800a2ee2165c00518390aee0028c40856b001462b4299800a3032143c00518550a06002870884cb0014211425b800a2e7a108c00517cd065e3878d0b11da27ec414882b0d8201640a18a1108c23fc40cb825b028906962f08279018e11342de8210828720ac2c540438fb62fd400287db189206940048043213e050c0938265184a17544dc8aa505021fa42939284850300146248fc11875099600181a58fb62fd413287e9034a4a12006c5b5018e09e4184800c83c324cc0f042658fb62fd400287db187631246258bb315e6007413286d3268630944589011151e2a3450688531a9628740568d0b17c223b485c842701da09e42ea84ee84f3092c06392a7299a0f84141832100da154c346800c84cb00743f481372509046e387811a826f199c17d8049075a0bbc08a8279026d096e2ed86c10a821a7a125c6911066091211cc6c1028908be385839c8453031c1f08d57089a1b7c108c551073904de31d8239026d083e36f839c83f31aec01e41e18b9217e411140939266117c43f88810b7e024a0b2d551007a045c9368faf106a0be4a534161800a2a3c5468a1f2b320c041e4415f91622a3c0568bd4829b52a45f54141800a2fea08ec1f90f560cb445e8a1e82372a5c5288a8d1a162a3c6a58fc10d82207410240d782aa00fa060c627029902fe2138fd8816b0a240c6409592660e5c0e5867d221e07f40b2803e81270bcc01f402b8b9e078200ec01d017a0014015801906a20074158825501820b7c3688243129e024c4728127001202fc2e7808505ae116c02d83ef11a22a7c4f189fb06ca04840af811d0f521a742c8952d02820b2c21d4093803a087427e801d018211e4015801906a20954121821d02c202542ae8092812b00143c382b105be1b444a78121053a17342658df92db623b47378697122900ae00e80bd003a046c00e8255018200ac1428003000a007412180c104aa00ac14281f705620b7c368821d08f21e1c0b082d10fbe0b9c17d836f01ae012417783ad0c765b64441825b047259b40f992870756021404a80b5154a17dc809833a82c30a140fd80938046014c02d402b800a0ac416f86d1048608743c3802b123a024c3ef82e701ae058a049c005001202c404282b1017e016c1f788d1154a0d94222402b800a0ac416f86d1048608743ef82e705f600ac1b780d700920bbc1d6863b2db2220c78f825b047259b40f992870b5e585463981b700b61d946e88093149900ae00282b1043a0b7c23c87df05ce1e1c368802b0aba0a742e6837520c500ae002839505f60ac43688243043a223c1818305060e016c0b086012dc200ac02482951e3d05861a88a23144e05145528095119e0584465406980462f7a00ed28505da001400e8019018202743ed8c49268230ec5d981e7064e0bec2ae80d7041e01a4625420f984a30ec32e8af32686080c47487cf0f924b220fdc55d0509079e368832b065236643a2401d85da001406092430fb62bcc6249341187634fc743865d17c22a3c5468a971a96431c6858a5117ea233c04a88cb07d20fd43f881e7103a24c42b28c4b1f5a3b741e08f25003a4bd42f3834d1795077649981cb2236443c2bb900a8183030410e81dd09f907de181830100b6008c16841dd818202f4060821d03b31f7c17381a581ae4452058c005060602c206bc2fb075a035a0d1c933222a207401090570bf21aecaa4418187ee1b6c06989f882d70fdc36d80d31a29058640e83e9003a4bd20a1c0050066294c181802f17c103060609284818f054c800801c8183030433687db0fd2171c024900f0a6613fc721803d17e903063ed87e90b8e1a1c02482bb248e2fd205ac99f14aa270c2fe87b4814f173496480c122cd01c65f78dfd139e342c2e68e4912861c9c1158461033a2efa02ec8b106aa00560008a8e801f0ffc1074005800a003c50c816080271f8c8ad4011872e0802007c2f1014e00140388015001e004c0088210802700142088f008023029c23c80a700ba0044235805b03020b7a008c0b5001f029c0028071002a0044002800f059a338a007c0a708b60b5c10e8479014e095416f801105ce0174168894f002a084400786bd0b9e1c3c235805b014626e44ce885910ae290423b86c3023a1a6c34e853d0286050400981f704520772053c011002a001405384111e021fa2053c015001e) (ReplayFast.packedGroup 6 0x42c214864a81c30bb418b8aad18fa2bc411640b39a7e02b454788b1062252c40fd8bc280df010c41787990fe22f642918e8701921f0400580a9042a49a49d885510a960eb4030405180a202f40288043048601bc02b805b05ce0b7c23c82b10166043c00380171596038407a410f85ce1e644178db701e902ce1738043074a03d2037c0bd04920b7c23c894f05621e9403783b701660a7408782d7000e005cb68878f15662ac452f8d4b14d63fe40968d8d020e200411589af14c642246c184f50fdd043e0ec821f02bd02ce03783b705be253c15885f50c3e008c168816906020b5c00380170f1e2b2c0878ab31562347c4dc8d4b14d63fe40968d8d020e20043ff8059135e1294844899901660d8a087cacb0f1e0c049148ff1160a0c3c21983a9020e2a945539013137229bc8b5880103da0a5c1fa8336820f3fe409682c8813f2a3c5468d4b1a163fe4092406f85f60b7c158805b015a2ac4037829d2da23a3c16b88510f3220bc4418db7057e204a037c05b056202b4558806f05ae005c7dc83c706d501be2f08799105e032400582ff09c6065c1e2870b0e1e1a3413f405180de447c028806f00ae010c93381070da622c454690a51a16043c167809f01da375c85c410780a2010c1d287bc813f1154428886311d223ac385870f084e027c12580c723d6061c2c9405180de014488f40e1820e087c13c8893020d0146037805700a2429402186d31162499c5468d0b01c21b4c4588a8d1a16043e3f18b9b2da22e4a070c82f01c216d4006824b039e1a34036410789c216d4785910b11361e6c2d1815b1582086c1fe83e480a301bc349806f223e01bc02b805100ff1f8c12d405180860e940d0804324ce0e940118107151e2a34882810f1a96342c174881d1ff23e64465922900a20fd436a8ff1069a01fa087c04324ce0e94011810f0f4a2a3c5468a971a96342c5289105245201447f8834d083a29cc0a781431f82212c76e8fbb0aca20b20a1ca8d1a16010c1d281430f361e740ad816d28e104966c6812d024a08320a1c0430bc21efc3e082ff09c6079456092a700da0f94830815a821f010c1d281a50342010c0708ab31b02041e88288b081c31c3c41787991a7623a485c842710a24c4c192821b021e413419083ff07c101be021806f059e041c0708bbb17622eb4808885108aa41d2070c06f17fa01bc0a083c9020e1b4c4588a8d1a162a3c03782cf008602b40a180e1043e0ecc0afc82f07da053e17f832081c3342c16783b306361e6441780c907da1f0419f800b05fe138c44a821508be01b4070814882875054105885108a904261a18fb905e1041e03782cf008606242c3804300de0b3c0c481ab008601bc1678189276a010c03782cf031204241bf814307ae06840c484e309b6041c2f0814f103a371c0f2870f25b62ac4a59414f8312138c26d8321001639b417b8194820f0c842f08799105e0cfc1e2800b08be053c0708106828705d40af4109808601bc167818903a622c45478d4b1156050c2f08bd506360fb40d083d709c6136c084881d1b8e3f040f24109863617840058e6d02120bdc03680e10ee1074e2f0864d18d6093425483d68313138433381d3163a371c0c4918100da1afc12c94dc80df01bc1e48586838b2e8c1668ba520da4f6c2169221155a1fc459a822d046609d2037c04300de0ad40e283430da622c45468d0b1f720bc43cc882f1b6e06aa0e2c06f00860f5c27081ab8fc20a62037c2fb008601bc1cf83c9038a087c36988b10706138c26d832107da4ed40d5825d1b8e16d40f243ed905e37ac00580ec8707071403783c900864ed41d680c90da622c4546821f073e0bec12e8d6d0b6a109c785813b05fe06ac06e86910c3507161e4804300de0e7c20084e309b64a9c0e241e582a607920d5c321254e0bec0058e6d07da056c1f28d5707c256d40d5828e83cb1a340f241c58cd609bc0e293b484df371c1e2800b0b81071633583ad01ce07142ba826f07061aec346881d084e232c54f84ad034110061eb804287db046c0d043eb8d1a1a44036416d90a605b21ebc5e10cd639c46c38d7282d31e6441780c900160bfc271832102d20f121e4c51d0085097636988b1023616cc12e439f8a3a587c1bfc0ad151e22c40d08661181e0cee1888bc085933634106406f8086033403742799b6e35a46e381532a4d033618d843d072a04ec00582ff01da506406e88f7019a1efc0a784e3078907663cc882f0192002c17f84e3078a053ca93406f80de050e18183ef015a2a3c458864d0da622ac2f0814306fe040c12686bb16ca033c4fc41439a82261c06786bb13f101be3f0811517ad010e02180bd008601bc10e87dd03b20a9a095c43d039604ac1cb9024826f10f4769406f808601bc10e801d0012116c09382df05621b040048085048602c482b87df05ce1f7415380bd024e175409b829c80df01bc02180bc823b3c6c440406f80860f24121801d053a048423c82df043a0ac44a785f50f0e1f74037808505ae005cb688ee515662ac436a86d713ea352c535839f1c4a33441068059023a2804516406f87d6016c3ef82e70fba1e1c14e812108f20b7c158894f0bea050c41588290f6601bc5598ab12026352c7fc82c912f609e41688301143e569c19d4279822a0a9a037c8ed2172109c076806f04f23fe41fb86d70baa)) (q (ReplayFast.packedGroup 6 0x1fc32e808917a90166015911f00564294015807f00a200ac02b90310cba22c402187b901861a4c5478d4b0da2233c1f482a30cba344c6a98a9714a21e947fc8069151e344c6a586d1119e438c7fc82a30cba2a346858a9714a23c941e087a500b202cc80d807c80b32a3c6a586d1119e0fa432e8d13026e2b045ac860100461f8c8ae402b80a200ac23c80bd04aa0b7c15886d10486010c02c8061076e027c16b8007002e1e3c85f950f15962a945538a9f14de342c40087ff24523a3c7dc82c30a6a0a74385871b122a11842db839d0d4e0c04505815306a644ec03685590a7d027e17d82df05621b444a787a50f3220bc03d82d10602027c047829d024206f410188e90153109c42880d6813f027c0008ab0813f1c3c36888e9040a21440f48a4c811f20bc3cc85b701060fa49538a83048a07cc37140838b6e031c03790170b7a1b7c309844d10c60b8a03dc82f0f320bec16f82b10da2253c3d28023053a04842e6807b15662adc1018a271be629441828307243a0094065407b86a20edc04182050472292a030c2df05621b44121804300b60f5418183ef015a31cc5528aa713f22ac40f98a6f01a23fbc9148de705ae005c3c78fbb160a44ec06d405985f6095416f864d050a196c15383ad05de5b6402481fb03be091c04786e500c100ae02880430f4a016460f82b518862c0c1b48bbb0bf634fc743914317d22a3c5468a9717fa344c6a58a6b218e273c5288375119e0a8c1f490e300d231443c7831911862a044f98a090dba00ac2e88a8b00462f4c119835f21f6066c21c807b10aa09b473d40698fe224c42b285690eb6180438585cb0b9e01ba02cc05917e6014402c806906962fb40a080899162010c3d287b9174e2a3c6a586d1119e0fa41518a8d1a162a5c5288f250782344c6a98a6b076e431c871817317de02245fb93a90f1e214c7dd809e81132a5c5288a8f1a261fc40548931018e16dc2b28569202e1d6c304870b019e0e742a9832121b501a65f9834b11622a3c6a58ba700be12e40a0405f859602b45ec405980a2010c02f83b7090e01a414288b1151e2a545468d131a9629846858dfd023201645d882bb18462d147628e491286000405a8bc901c216cc61e878f1b1a2a0415582352d6e0222070c799105e020a05ac8b1151a37f46858727151e352c7628d8f069a088476487f2810710f405a405980a201a414288b1151a342c02f8487076e0bec02187a500b2020c0848173023602cc5d64083850a22c45478d1302322a5c5288a8d1bfa342c6a587f1105e02a407082870686020c1768da31cde0d7413e40e1818e1b44467820507d21c2c80b808700dd0166028805f090e01a414288b1151e344c08c8a9714a22a346858d4b008610f407081090da21ee40b988cf05462eb461383e907ee04b4a0780590fc206dc15740e1887a2a3468587f10f3220bc05480b581ae031c4289527291e23a42a58087045d01a6028805f090e0edc17d8043016a03845598d81116206840788069087e18ea070c05f00a2121c05a80e1187a16cc57782bb1762010c1de88eb084e03c44588a8f152a352c5308ec51b163634106802317920c041a68a810e861b741198d8281e30edc17d94b100d20eb431d836f0276023c1d585c300c1038624380b505762ec40218799105e03844588a8d1a16273c0118bc9069a3b9c02e861f0b6e031c018842701ae218c36f818d01e201ba06bc0c7291e2054409819103720a242a883ff01ad03861db82fb296201a431d836f236502d630f82fb00861e9432e88b1151e2a545468a611a16273c0708309059a48a405a82f10f1e3ee4582871b00460bb418091b506b6287c1d78d830ba2281c3f084ce816b2a5c5288a8d1a1619743f88799105e02a42db80c7016a1c2c03786a301e30e742b992a6816b23a410288510d7602d440a40e1952e29445468d0b152a29845478d4b1a26197430f83b705f6046c85f86d11aa616dc40e83c1119e3c9410283e905461c2c037802301662ed45d1878f160a04b41a6835b116e0ebc6c1816f140e1f8424b860881672a3c6a590bf0da2233c151865d151a342c54b8a511e4a0f046898d5314d6431c871807d0f1e214c582809f9502027c08389150ba228241618e7a80fb19746a98931179a3eb41a685e680df031c1ce85530aa20c841d8405f80a201bc02f8285116201f40598bab059a05cc5d640b3850a22c45468dfd1a160c0c059828706860b2cb6a895680fb2f64108817317b501be5d882bb17be02b454788b103420c440fd8bc880bf0144037805f159e2eac1668ba5176a3a1c368865d0f722a3c5468d810b1a0e1c4128d4b1a161c6486e86411609017e02f80b305e20b2c32e88b1151a342c58283170fc2157414c405f97b20cc4108852315ae2f8c74383c10f1e2a3c54a8a8d00be344c6a58a611a161c6408388cf160a280c20e90e30fc20b1c11b8a1e80df0bec02180510f4a1fc43cc882f00de2b3c5d582cd174a03c474386d10f72046c5478a8d152e0f046898d4b13ca342c4e78a5121ba233c9148fff07d20fc403e83a9126226dc4c785691f5a071430081b7111e174ca078147084e3ebc1e68267211901be021882f0f321fc417d806f060602cc165865d11622a3c54680a913ca342c4e785b724523fbc7ff83a9131e0384455855d04122184431845f0dbe) (ReplayFast.packedGroup 6 0xc400782e700e3018c07a406989be13549539527026e054ca48815a80cb01a407a400d800e00ac021800d17fa00c4007911e801b001c0158043001a2e9c018800f0d25003600383b7001a0194038809502822fb456d8bef025e2fdc2e68e4912fa1e3c4298df9151e2a5454691cb1a9629846858dfd060a0c1c7628d8d055608341c88d82812b01943de80430056001c03280710fc619b42e385b70bf22e3435b900f009211a428084ff1ce62a44036839d042a05640ad803f0f3a14aa038c02b0086001c0328095001a01c40d5802b008620bc16280c1065901c65f680c3017622c47608a8f1a963b146898119151a02ec41782c50f3253ec01f8627018e0b5435180c5067a0a5403840c381863b02065c97d1b7103161e9803f0c4e070407f823e818720bc16280c18b8e047a04ac82f018e1e642fc85b70d460e7435d85e30be20cf42a9819105060c84428846507ce0fa421391fb078a0cb2032c0430056001c018800f002600ac0038063926655440e5803d0c1a189c19e82eb007d00c63cc882f018e0b1422680d7291e117c04382bd0bc6073c19e400f809a003c95385f11b8e04fa003c00d0056010c0038bbb17d204145fe8479056a1f84607806901062a2c628878f133e1f8c4e18ba119be0bec0f996d8800f0034015804300ca0ac44a7824304aa016c18180ad145e297455880bd012a0a9c018829d0b9a194427a806302d6030416b8007002e1e3c6c18123133e0b041358a2311f23af411540c1808620bc1218255012a0a9c49982b1015a2ac406088eb10a20a82060c933085a00dc16882e705f60e541308060806316dc2fc861f0486016c1588757006237241684031815a2ac44e88303085a0f1c5578ff30061025615883ef060601a404182d7000e1e3c2228aa503f22342032c00d00ca02540d585870176024a04ac065001a00ac04a80b5828202ce5d38bd5015a2a3c16c4095808602543f1825b222a371c2f8803c810724cc2e3882f00c243bc0e1862705f2020a04ac9330086171c0598d131a9602545678bab174a2eb40b3897d0ca6554c5468d0b1bfa1c9c7ff87f3052a0e1c19e8bb500c2070c313877e812b02b404a40b39266171c5589551007a1c2c2f8833d11d2371c428917c812b24cc9ab8ad717b62f644be8653016a2a345de8d0b012a54fc05488eb009a0bec88a8395084e0d8204ac9330b8e1e6441780610f82070c31384472c86020e19e877e80cb020c0a080650b0e00ac041814100ca16dc2fc961f1b9202ba032c083174e16dc01585f9016600ac021866d0b6e17e403280948167499c18887e31b922e22057c311177d02562e38d690d6e0f12041c02b008601a42c38043005601a40d58043005601a404a89330b6e17e40068083201602a4458864d047a44f40e58303015a0fbc3be89d115621aec2f8833d13f20be4067813301de5a9c01b8dc7023902a654780ad24cd020e015893300860bec054881d1b8e17c40e4924f0c9a020c45840a985f600ac49992011f9e0b8476d4069926617e4aa480690be2371a04ac00d008600ac41780690111023e0568d1c811320bc3cc969e80d324cc2fc954921de0be419e400d801a02f4015804300d217242da83cb1bb63c2c830807480d30034015804303ea01a4044809f174e023c0d540898b92010c2da807d8796002c6ed40698056172402185b50cca44742fc806900fa1994830843480fb371c0be924e80d317242da8dda801b00ac02181f5001a022402d82b1048611e415380ad1562098c49985c900d201f416882a905ad0226021802b03ea02240d5400d8b9200340078094811300ac0f0804303ea022404a858703ea023c04f409583ea402c0f085c90b6a025410f8f0b1bb502562e48094813f22c41da8659053d024e04788b0811300ac2e4804303ea16d4034807d011222c4547800f01262fa40568bba81272a34685808f27b62e92007c2fb009a24cc95381291b8e07240fe800e81131934044831f1f120f2c8308376811f2a3c056961e811324cc32690550725020e8dd953f131501f602685c90b6a1e6403080c1078901a617d85c9072a072c49981fd1f5e1242030c82f012501660ce8ee7116a464c20e40518632083436588ca809f0054458402b80860144015805700b2090c23c80bd04aa0b7c15886d100b60b9c027806105ae001c00b878f217e543c5528aa7153e289c52f8a6f1a16459495892292da23ee4161871b122a0314180913a80c30b7c15886d100b6253c3d2806115662ac455b8a271a96431c52890bf119e0fa41fa806880c3016c417879905be0ac436887a5245201bc16883011fe2060403e8061053a06f40548e8e80fb173c38788e91cde214440985350bce093a030c5b7018e01841ff92a70322152c431820e80c316dc030808280df48a41a880e10b9e1c3c0a288ed1cde292c7088914809f095416f894f05620a1432781f70046013c5588d4b00fa001c85f404f85a20ac436882e7129e48a47f8806f05ae001c00b804f0f1e42fc2199057154a17442e98a5f018901be7f8922904620604368807d13a232a487d8433083a0ea44c280f719b2174c05789f907d20fd4037820d0e1e139cb6788e880fb1fc436887a51a96287446783e900de173c38784ee80df16dc047806180de0bcc36f405980b22ff401590a500a200ac02c903100ae))) (q (q (ReplayFast.packedGroup 6 0x123c22582f9039a3edc0aa821b09aa1f1a00ac1f52061003e007806103ea1434499836d0d8e00540658a8f151a352c685924d103a0d1c8d08db8802b24cc026911505f6491c953881d1b8e214405f950e801f24cc0078201002a4a9c23d94dc802b24ccaa881cb29e607fa008c015017a005402d82b1048602b451789d1060611e4008808b000e00ac02189330386009c1538029053a1c7c2ea84f5063a3c7431982550c9a03bc4fb80af05f60b740184029838624cc15880ad13a20c0c23c8737005219c4a7c810101661df42e282fb05ba0eea014c737038624cc23c808b0bc2199405589f70efa0b4437a926d18c60be401882e6804f070c499805b0562090c05689d10606023402181f5012a00f4aa880c1000a06c40d982e718c60b441cb88c1091a061413240158022001c0158043002a009c15a8bbb17d20414a3980ad151e22c43f187e10c9a2e8460781f5183e02d436381c10202012401d89f8804f009c0d58027059a00a400a8011011a001c015804303ea0b2c01b87370cda070408087e304b60f74024837d0266322c0da4027802a2e9c01480150022062c003802b011e193401380a7029a023439b80ab021609a2013c08f28e61d5c021850d03ea009c30f812e804f02b4558808f06063ffc4bf83a91476198c363891713f22a945548027017100a65ea8015802200ac00a93b5011a171c04a87e30d0e50ac5d040158022001c0158015159e0b345d28029175601e45d68587012b070c49985c7015101e62e786c70ca639244be82a51bf22a3c2d08d4880530a4c0214015802200ac0038043002a00a403c81ab005201e40e189330b8e02a401e86bb012a20bc88a807e806f0a1c2e382a5006e1a1ca15825a80f30c0c04783ef00f202ec061809f8fc206ec5ff878f079d01e632683ef0606070c49985c7283a02a43c086bb0e1606c44fc8079019e052c1cb8134805307d401481aa8063371c1e287991f9d00a60fa808d011e02b43268a8f0052027c76d87e106223ebc5e0402987de07d418181c312661cdc3be86bb18e627e40f980cf005100560e1893304222b5c018961f17b2171c0548bdb0ca600544be40a98e6e19b43c04031808607d4b0f40118022016c05e80430056001c12182b107de0c0c23c80a904aa1b1c01840b385ce402c631911b05a102a6021802b000e090c05982a7056202b451789d1060611e4054829d0e3e175427a8f1d0c66193406280ef0dea072c6e380af00164b2c17f80dc815f0b9c8058139072e318c16840a9805624cc0218007048602cc23c80a90cca178415883ef0606447430a831f044e033c2718555067202bc4e489c320260b5c042801714de2a943c795990ffe1a5446840b385620fbc181847903ea095436380bd0063018416b8085002e02dc3c786988023004401881aa8153199493682f90dea371c05440318022161c0088031276902a693683d720c20bfc4448ff52b761da46e686428063004401886bb000e00ac02180a92c3e0c0c0478d4718e602ec54f81f30fc21bd46008cd70baa1e144cf40a9802200c435d800700561d5c30f80a928e651d45528a9f1552404c6c08d0b19f622c4b0f830313f2030c4bf87e129661c8c05c40a98d76587c18183ef13f2033c89480a78fc20cea014c9330bc21bd49368cd70c32371c17c889311123fd43b48ad0802300c435d80070056010c2e381f5002200a4166809500c2050204ac21106060ad4143871f06b20b2c17886870f1e029a014c0070056010c0fa8011003e143401886bb0f4a00a45dd8ba5175a2eac38f8e49054a194c1918c87085e10c46fc84f7022500a6008802b008607d405a80110056010c0fa80310d76001c05981f51266018404a955111621c2c34788fd03522074465863f153d0046015804303ea00c435d800700220ad45dd8be9020a307c1f78c73079e07cc3c78de718a100460158043000e00a41668211028207d416585cf0606018419a82f115022ac463e87e3002100a601580310d76001c0148ba7008607d45d585cf126601845da878f0fc62e1c02682fb222a068c1dd91e520da072479640298c3e010c286875701520c0c04780ad07de351c63989f915622a9455481f3005203446f394b30e461c8405cc0ad15623ffc2108a3513060fbc1818cd90cc602e41e7879305e903463f183110023004410083ad171102a65ea87e317160eb41004095951e02a46a58eed222900c6003802b006202542c381ab2c3e023c05d814d018b24cc12f85bf0d1e088a04ac09500621ef2061c7e10fc60c4413b40958062161c01893b5006206ac01589330062010c04a961f011e02b43268ab103961df4385806111d2593432f9648812b025402140af807e1e644179432812b19942f083cb086a41846ed4031812a00c4057802a816b0ad45f48c1f185a02b41c740af808607d405a4095807a00aa018c02b0086003c5d380430056003c0fa800700620ad45f48105183e51cc05683cf13a21f343f188d517420d245e94031808600ac00781f5000e2f54181814128e600c43c283cf17d900c601580070086003c5ea830303ea51cc0568ab100621c2c4748bed0f920f3a018c00f0cda171c3bd81c71b8e02bc45580f920c235a4036400f8cda171c49991b10ef207240ff8dc705e643ba006c6d9104a2342003c00d017a0034003802b0086) (ReplayFast.packedGroup 6 0x14a014c011000e006400e821d11560e0408191250cd6373c2d380290d62022c0d381b302723a4c02484fc8053449436f80bd003f040c4558023040e016a00dc82f08be220a008c007013a00640118011241a15742c34011800e0064455809d0046040c008801b003e0e04193855d004206840d594b10d82587c0568ab10fc2303c7ff8f39004f02b45588a4d1b2a064c02a402185a617b417d810311561b7c32580211f5e16a4281859b01c6220c6e38151094d00862ae88ab05a617b408186df0c963d7c17d8b4d1dea140c353803f085207ac15c401f803a006e003809d003222ac1c08103224a008c0508dcf0b4e3ebc4da80e30122004436f8291007e0f0c17d830d1e51004604e8019158a081c1938ba4800f001c00880bc800f007c003801b00660024021802700421f8414c81f506b222c2013c007024e004400f80290036010c0fa8007004e2634449807500d6019c1e28012804f006c021801f000e0044019802703ea024a013c1f50299007e0088141000e006c48d8525002251cc39a80330012049c021930b20da007c013961f015a2a3c04f88b0804f552471586bb000a071c54181f3004d007e00387351236149498595db0ce2229c02185e103ea0f2c2148f088037004400380330012010c00f86d31162006c010c127050e0bc42ea878f02c1006e36988b1151e352c09387a500b200ac2668ff70036209c1aa8bbf00a20c0401085dd15010086180912308fa32dc185401f804201fc00f8011000e049c016802100860e9400940218022050400f8011000e049c010802d97da0d2c02e40279b8e403403640218086004428e87bc803f004400f807f003e001c004802f0066010c93380130fc62e5c1d2804c803f001c004802f00860fe400f88b1151e00b40d5401f83a605da008c0070066013c008801f002b008415387e5002a0b9a00fc12705620b7c3608009010a0b5c058878f012d00460088007003e004c010c1cb123a171c343803d2aa23bbc8f287391cbe3e8ca5e401f8022001c00ac2fb1db60eb40ed8fa28023013c00a8007123a00cc00481270da6004400f802105960bb417882bb06020a1c38682ed06121e3c3f18ebf1166096c1c2842705f60eb40b1836f0af60d82010c007024e013c008801500421b4c0134021800e049c00480330da600dc02e84868023013c3698007024e004414382bb0e1a001c019801505da0c04093804f050e175400482f100861e3c3f18ebf04b614741c240118086001c0938033009e0044010801300be207436988b1151e352c7e081a080bf110c48e800904f6118c005889b0c563682008c04f0086138436980070066049c34083db0d1239c4885881d1b8e1f0c0f180e7158218748f2817b07ca004202cc6d3187a2bdc61386c10e1a17544588a8f1b02352c50e92db1f0a212c34d855f1261013e0018006809b34fc8184015800e00cc0048127005e0054027801f009a0ac405882d7010a016c12a83ef0d8e5a94468404d800e049c00a804f003e1124004802f123a00cc021804d04220bc4181878f143e1f8c517825b05f60e541d3848b092207bc186817f01de3bd41e2404d874e0132027c365000d00560038009005e00cc0938365002a0ac414e80b105ae021402d85d50f1e0fbc88840158086001c0198365001200bc027821106060e9c09382870baa0024178878f143e28bc224891d002a0e22027c007074e001c0198365009b00240178127006f1b4c458802b951e363c0568cfb17be2f8c5ed870d031d008636988b1151e2a340568dfd1d722f7a00ac3970d1214241598110802322c48dd8a8f25b62f7a007c05f1755001e00780bd001e0044003802b0086005401b80210077171c14e85d5126611e4121803d2aa2072c09e803b088206b402782d7010a005c0e6878f10fe4794026404f888220bca4787ed0f8e137c26a82b68077554401e86870b8e0a742ea84790e3e24cc030868f05ae021400b81a90b4e1e3c6e391e50a5205ec25e803b156223c4213804d85660f8c1cb826705a20c04091403b856209543638d131a96128c303832f11a100de00780110056010c0fa8021854e04f4131400f801e1ef4010800f000e00ac021814103ea00a2018c5c70d0e03048078049073616a473994db00da071c20f402995b604bc0278bec804300840078011000e00ac0d580290025008601580430042003c0088007006e19b40fa85c70e6e022c0e08101237e1dec3218005074200c40398521158203243e1879d051d00de0fa85c70cda1cdc0e0810100921dec00280319ce655dc0994021801e2ff40188021002500c6010800f0022001c01581ab0053010c0c180291f4a017432f8bea805319c42f0807d07ae1bc437a84db04dd0086010800f174d0086021802b000e003c76081f50b8e0d248078501007e00a40a08bed15b6173c5fb8bbf0f1e0c040c089b91122008455989d900b20c62014c82f2599003e008802b0086003c09e911e801f003c008802b008604f4009402780ba40c200ac011000e00ac00a8441004e1cdc0e189330ce20404a7c877d036a17140bd83ba804f1cdc0e189330cca27dc3be83731e5d0056008802b008624cc0e5827301a9003e0158011001e010c09e807e801f00ac0218011000e003c01580950882010c0bc81c3126600540658a8f1a96245c92683e9103a)) (q (ReplayFast.packedGroup 6 0x14e8558000808b01140004051a7720002027d25300010136a8080008097393c00040498e9e0002023c38d0001010e075800080830394000403d862a000201dc3fb000100e610c8000806f085c000403587460002019c0010066021c78a40338002031c14590170f4247d4419804a8063087c017c0010b6e0fec18a8228805b00044b88449062641742018dc709c60104128402b80020c4c20180672a0100a600085b501d2306410c83eb000212bc023402780025404033801080271b3400940258002138407486811a82187407682ad23ca0e62009c3f311a10016009800500021f843f18beb02ba2e32011c001105e1e640dc90ab113e4aac043400f8b6e1e6400740219ee60002009c001000a01dc0098039003f00041c6831302e20a6a00ec001071a0c4c2da905d0806138c34894e8803700041c6801e8033154c93440118002103403682810432000401a834e801f532c000400d80020e8c335850a80171b6c86a4007800217e449981cb074619c404d877c800b1fa4b698001008a4a12000c0070002036405e4001800a000400383a7003100160038005013a02f2002c00700320004004802f0066049c0028327056202c416f82d7010a016c360878f07de0d94468829d215e2a92002c00700320e0448e8449001200bc17d8e55061a0d8417d891d06ca0f6438894a70bfd000600680bd001a001c000800b000a03d407d4005800e00641c080010016003c2b18011001a0a7412182b103ea00f412a86bb0b9a006c02d83ef000a0b5c042878f2b3259ba002c687007a07d40e58061010603fc00281351ad255da00dc001001e07d400680110076018a007c0011266003423c82430562001c00c801d043a04ac02d80ad156213f449981172aa2003c213870b002e23c2006c00d002200040038019003641ec01080310b0d0086006924280370004003800b08fd003e4998164801b0004003832701b2002e49982fb000e006476d83930396055c7d74001801a02f40078011001a048414e84790486001c00c8001054e0f4400587e501f5002e27a82df0562002c16b80851ac6029412a80cd00b5002e27a82df0562002c12a85cd0da219bc03d8add1bf20ccc069805b086210bc2f38ee08003003c008800d02420b7c23c82430562001c00c83810036015c02d843d02761a2412a82850da2000416b801701320ca477140018da2010c03780011561006e28687a506a209241c589e1147a1fba007c00d043a13f405e821d003a001c00c81150fbe03ea006c011001a161c5dd87db17662ec4003809d0da600641c0800f0a3a1384340927f0ac6442c90683b91395003e2868bad21320b3456780070702059c5d58df90da216343f18a271be62e1c90e91c30c5a18a466e8561019e03bc3e78ae91b3d00360108007064e004404e80190052003400793b5064e008c24381a10356006c3688d131a96233c19991c30811003e0038381003202741938021001a004401482fd001e20bc3cc82fb087a082422f80ff037e359409c82530f81003e010800d000e0064008809d064e00a4044400d800e0064008809d064e008401486d30056003415a8c43183e0dec5458c5103ce1e3c4dc899f154a288c46783330c050036003801900220274010802b064e0bbc112850d00521e94369800d06860a1c15d82cb02120cd4178837115662adc3c790c9144e297c52887d9060a0cac183802509ee153c302400d800e0c9c00c8809013a0bbc11d80210e4a0044015828f044a0124286802905f61b4c1c0800d063610f4243813b001e00045268ab1006e16cc0f8400f87be1fec953815901fa056a006c011000e1b4c0078a5d1562009c5778c2317be30f45a28c151bf20fbc3c78b052b322a7c7628d8d001a1902013c6d3245200b47ff8fef0842281402687152da25214013404d984e30443c78d831f72188cb6d402d97b65b445f1400f801e02b45ef945f17c64d5c0f390c880570c9c177823b05f65b64024872500521b4c3cc882f00560ad46218c1f06f630b4545802d008600040ea8a2f149a44dc4ab81d701de13b42d782130a5900b661682b504760b945f4802d015a5b6c0ea8a2f0f96255a015c82f0f320c9c17d96d900920bbc39280290f4a1b4c015830906860a1c15d82cb06e201341db80430d7a01bc5598203111a1212026c2cb061208ec17d82e5042200b418186bd0406468410287c921962932015c32700520c9c369835100560edc24380430d8e00045178ab100de25fc0f88199184621740cf89148003344c08c8000808701a4064402b905e1e6419382ef04760becb6c80490e4a1b4c172802b060602b45268ab1005a07c401b81990f921f3c6118c1511ce4b2201bc1d50d820812016c04b2d2e01b42a99419026100ae41787990f4a1b4c56b8bdb17be517c5ec833103ce080c5a88a4d040900a6066851d00164ed4011c1ab0342587c056801b95621f8460096d11811002e28e80cd05f61e6441780c905fe1f0400584e32832037410a80ed078a2b14146814908be1e2c00d4021800e0c9c04e8019003a045494240118022008405e800700320e0400f40218022001c00c838101b2007e10081dc802300a400884790486001c00c801f017a0b7c15883510046016c0298e4d015a0924217843115620e2c914841d13b5007e1c080bd08f2008c00f805b0042) (q (ReplayFast.packedGroup 5 0xa1412a829d0baa048416f86c10f1e016c2358357288a510c0e889b90b1216c454f8a4b09f2158452080f3002623443ae84770969001e00280010006001c021805d00120b5c005800d00b211aa006c127000a1e3c01282408017011c01640078cd25842001c0030003001405e8005008a017417380f5008a001c01e8001108621140264001806e001423c80010016021400b8acb05be24cc22590ef039a0bcc16d803e800f001405e8005000e016c000804508f20174173800d053a1c7c00580b7002211aa006c005006e00e4000800704aa173c02d847900160b5c04280170f1e2b2c16f801b08d60d5c05189b9153e1c8c536801301bd002e002804500ba0b9c07a882f0f3235a4086805700a60132003c005017a00dc002800f0002011423c805d000e0b9c0428acb06f20b7a003c00d0089000600280bd000a0004003804508f20174173801d003e0b5c04280050f1e00ec005807105bd007e003803b00c6011200ec005000e011423c8851002e1e64018882f00960642000c005000e011400082e701ea13840108032800f001400380bc801b0014006400f800a11e40228017001b1e64417805f1b6e0d9a003c005000e0a7400782550b9a003416b847900b60064168846b2d850066002804500ba0b9c008c01f01e9003e0028479001a005c022805d05ce016c00e82d108d610b41188a77070200a2006c005001e214400680450f320174173800708f2004404180f4802300dc002829d04aa173416f82850101003e022882f0f32001c0118813043e152c015400d808a20bc3cc8007003a16d410f804900c2136c2a9915f24d1001e00280bd000a0034022805d05ce11e4003803b005e0b5c04280170f1e003c005c005006e00f412a86d1217e543c553842714de01441ef4007800a0034022805d05ce11e402d800705ae021400b800b001f019416f400b800a00e401b878f04aa1b4485f950f154e2a7c5378d0b100248a413883bf0d5e1ca482b4007800a00dc01c805b001a0954022805d05ce1e9423c87f10f3220bc00782d108d608c4216803518fa29dc55883811a9627940058b35000e0b7c85f89310ab2004401380670082014c0278018806b01144178799001a21440118813112e152c0038027806a009a006c00d008901461338800808b001405e8043800a08741a28005043a011427e4039800a253a01bc005056100ce2da80388043010c02a8dc7004100c60188032800300dc00081af1b8e010c0284063818e00bc01992f5043d00e630d86910d1a014401c806c8003095c00040618dfe000202fcde90001017603b800080b30d0400040578956000202acc170001) (ReplayFast.packedGroup 1 0x280bd000a000c00a80008007001402187a50002002404282d7024e000c003801900b2001401b803905a2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2448014 : (runProg 6 (evenMask 217) (s2448014,get4 s2448014 0) p2448014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h51 h52 h58 h59 h61 h64 h76 h115 h120 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2448014 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z2722 u61 61),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z863,Z3641,Z863,Z863⟩,⟨Z1511,Z4103,Z1511,Z1511⟩,(R Z2138 u58 58)⟩,⟨⟨(R u71 Z302 71),(R u120 (R Z2907 u116 116) 120),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1037,Z3835,Z1037,Z1037⟩,Z1628,(R u76 Z2264 76)⟩,⟨⟨(R u76 Z507 76),Z3257,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨(R u57 Z1220 57),Z3936,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1777,Z2377⟩,⟨⟨(R u70 Z674 70),Z3424,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1375,Z4012,Z1375,Z1375⟩,(R u70 Z1951 70),Z2486⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2759,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z896,Z3706,Z896,Z896⟩,⟨Z1531,Z4123,Z1531,Z1531⟩,Z2177⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u121 Z3026 121),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1076 6),Z3874,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1655 1),(R Z2301 u61 61)⟩,⟨⟨(R u76 Z564 76),(R u120 Z3301 120),(R u76 Z564 76),(R u76 Z564 76)⟩,⟨(R u121 Z1260 121),(R Z3954 u32 32),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1829,Z2396⟩,⟨⟨(R u71 Z714 71),Z3488,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1412,Z4047,Z1412,Z1412⟩,(R u71 Z1997 71),(R u121 Z2532 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2790 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z947 u115 115),Z3737,(R Z947 u115 115),(R Z947 u115 115)⟩,⟨Z1563,Z4145,Z1563,Z1563⟩,Z2217⟩,⟨⟨(R u65 Z403 65),(R (R Z3102 u116 116) u122 122),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1122 7),Z3898,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1695,Z2332⟩,⟨⟨Z596,Z3323,Z596,Z596⟩,⟨Z1301,Z3974,Z1301,Z1301⟩,(R Z1875 u5 5),Z2421⟩,⟨⟨(R u76 Z772 76),Z3550,(R u76 Z772 76),(R u76 Z772 76)⟩,⟨Z1440,Z4065,Z1440,Z1440⟩,Z2048,(R (R Z2589 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u120 Z2835 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1001 u116 116),Z3789,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1583,Z2240⟩,⟨⟨Z454,(R (R Z3209 u122 122) u125 125),Z454,Z454⟩,⟨(R u71 Z1156 71),Z3916,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1733,Z2357⟩,⟨⟨Z633,Z3376,Z633,Z633⟩,⟨(R Z1345 u59 59),Z3992,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1918 6),(R Z2459 u64 64)⟩,⟨⟨(R u65 Z824 65),Z3585,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1477 u125 125),Z4083,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u121 Z2093 121),(R u52 (R u51 Z2655 51) 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2733,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,Z3661,Z873,Z873⟩,⟨Z1516,Z4108,Z1516,Z1516⟩,(R Z2143 u58 58)⟩,⟨⟨(R u71 Z310 71),(R u120 (R Z2911 u116 116) 120),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1045,Z3841,Z1045,Z1045⟩,Z1634,(R u76 Z2268 76)⟩,⟨⟨Z516,(R Z3261 u125 125),Z516,Z516⟩,⟨(R u57 Z1229 57),Z3940,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1797 u115 115),Z2381⟩,⟨⟨Z682,Z3441,Z682,Z682⟩,⟨Z1390,Z4033,Z1390,Z1390⟩,(R u7 Z1965 7),(R u57 Z2493 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2770,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z900,Z3712,Z900,Z900⟩,⟨Z1545,Z4129,Z1545,Z1545⟩,(R Z2191 u59 59)⟩,⟨⟨(R u1 Z373 1),(R u121 Z3038 121),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1089 70),Z3878,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1670 65),Z2306⟩,⟨⟨(R u76 Z568 76),(R u120 Z3305 120),(R u76 Z568 76),(R u76 Z568 76)⟩,⟨Z1270,Z3958,Z1270,Z1270⟩,(R Z1846 u116 116),Z2404⟩,⟨⟨(R u71 Z723 71),Z3505,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1416,Z4051,Z1416,Z1416⟩,(R u71 Z2003 71),(R u52 Z2544 52)⟩⟩,⟨⟨⟨(R u76 Z187 76),(R u120 Z2794 120),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z951,Z3757,Z951,Z951⟩,⟨Z1567,Z4151,Z1567,Z1567⟩,Z2221⟩,⟨⟨(R u65 Z411 65),Z3178,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1129 7),Z3902,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1707,Z2336⟩,⟨⟨Z607,Z3328,Z607,Z607⟩,⟨(R Z1318 u122 122),Z3978,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1884,Z2427⟩,⟨⟨Z781,Z3568,Z781,Z781⟩,⟨(R Z1451 u61 61),Z4069,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2059,(R u52 (R u51 Z2595 51) 52)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2846,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1006,Z3801,Z1006,Z1006⟩,Z1614,Z2252⟩,⟨⟨(R u76 Z463 76),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u76 Z463 76),(R u76 Z463 76)⟩,⟨(R (R Z1187 u32 32) u56 56),Z3920,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1744,Z2361⟩,⟨⟨(R u6 Z642 6),Z3384,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1354,Z3996,Z1354,Z1354⟩,(R u6 Z1924 6),Z2463⟩,⟨⟨(R u65 Z832 65),Z3595,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1481,Z4089,Z1481,Z1481⟩,(R u121 Z2102 121),(R u52 Z2662 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2745,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z880,Z3670,Z880,Z880⟩,⟨Z1520,Z4113,Z1520,Z1520⟩,Z2158⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1054 u69 69),Z3860,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1638,Z2278⟩,⟨⟨(R u76 Z555 76),Z3293,(R u76 Z555 76),(R u76 Z555 76)⟩,⟨(R u57 Z1235 57),Z3946,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1801,Z2386⟩,⟨⟨(R u7 Z694 7),Z3469,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u76 Z1404 76),Z4037,(R u76 Z1404 76),(R u76 Z1404 76)⟩,(R u7 Z1974 7),(R u57 (R u51 Z2502 51) 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z2781 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u51 Z907 51),Z3719,(R u51 Z907 51),(R u51 Z907 51)⟩,⟨Z1550,Z4133,Z1550,Z1550⟩,(R Z2195 u59 59)⟩,⟨⟨(R u1 Z382 1),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1097 70),Z3882,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1679 65),(R Z2323 u125 125)⟩,⟨⟨(R u76 Z574 76),Z3309,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1280,Z3962,Z1280,Z1280⟩,(R Z1850 u116 116),Z2412⟩,⟨⟨(R u71 Z730 71),Z3519,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u76 Z1420 76),Z4055,(R u76 Z1420 76),(R u76 Z1420 76)⟩,Z2016,(R u52 Z2553 52)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2806,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z978,Z3762,Z978,Z978⟩,⟨Z1572,Z4161,Z1572,Z1572⟩,Z2225⟩,⟨⟨Z431,(R (R Z3183 u58 58) u61 61),Z431,Z431⟩,⟨(R u71 Z1142 71),Z3908,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1720,Z2341⟩,⟨⟨Z613,Z3337,Z613,Z613⟩,⟨Z1322,Z3984,Z1322,Z1322⟩,Z1892,Z2432⟩,⟨⟨(R u1 Z798 1),Z3574,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1456,Z4075,Z1456,Z1456⟩,(R u57 Z2072 57),(R u52 (R u51 Z2601 51) 52)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u120 Z2888 120),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1022,Z3809,Z1022,Z1022⟩,Z1618,(R u76 Z2256 76)⟩,⟨⟨Z490,(R (R Z3237 u59 59) u61 61),Z490,Z490⟩,⟨(R u120 Z1196 120),Z3924,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u51 Z1749 51),Z2366⟩,⟨⟨(R u6 Z651 6),Z3390,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1365,Z4000,Z1365,Z1365⟩,(R u70 Z1938 70),Z2472⟩,⟨⟨Z840,Z3603,Z840,Z840⟩,⟨Z1490,(R Z4093 u32 32),Z1490,Z1490⟩,(R u121 Z2109 121),Z2700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2751 u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z889,Z3692,Z889,Z889⟩,⟨Z1526,Z4118,Z1526,Z1526⟩,(R Z2167 u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u121 Z2942 121),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1065 6),Z3864,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1647 1),Z2287⟩,⟨⟨(R u76 Z560 76),Z3297,(R u76 Z560 76),(R u76 Z560 76)⟩,⟨(R u121 Z1252 121),Z3950,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u52 Z1811 52),Z2390⟩,⟨⟨(R u7 Z701 7),Z3477,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1408,Z4041,Z1408,Z1408⟩,(R u71 Z1988 71),(R u121 Z2519 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2785,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z925,Z3727,Z925,Z925⟩,⟨(R Z1558 u32 32),Z4139,(R Z1558 u32 32),(R Z1558 u32 32)⟩,Z2209⟩,⟨⟨Z391,Z3097,Z391,Z391⟩,⟨(R u70 Z1103 70),Z3886,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1685 65),(R Z2328 u125 125)⟩,⟨⟨(R u76 Z578 76),Z3318,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1292 u58 58),Z3966,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1860,Z2416⟩,⟨⟨(R (R Z760 u12 12) u32 32),Z3531,(R (R Z760 u12 12) u32 32),(R (R Z760 u12 12) u32 32)⟩,⟨Z1430,Z4061,Z1430,Z1430⟩,(R u120 Z2040 120),Z2574⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2821,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z989,Z3778,Z989,Z989⟩,Z1578,Z2231⟩,⟨⟨(R u76 Z448 76),Z3200,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨(R u71 Z1150 71),Z3912,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1725,Z2346⟩,⟨⟨Z622,Z3353,Z622,Z622⟩,⟨Z1330,Z3988,Z1330,Z1330⟩,Z1905,Z2436⟩,⟨⟨(R u1 Z808 1),Z3579,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1466,Z4079,Z1466,Z1466⟩,(R u57 Z2080 57),(R (R u51 Z2620 51) u59 59)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u120 Z2899 120),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1031,Z3817,Z1031,Z1031⟩,Z1623,Z2260⟩,⟨⟨(R u76 Z501 76),Z3247,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u120 Z1204 120),Z3930,(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R u51 Z1763 51),Z2371⟩,⟨⟨(R u70 Z667 70),Z3415,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1371,Z4006,Z1371,Z1371⟩,(R u70 Z1946 70),Z2482⟩,⟨⟨Z854,Z3613,Z854,Z854⟩,⟨(R Z1502 u32 32),(R Z4099 u32 32),(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2124,Z2707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z2726 u61 61),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z866,Z3642,Z866,Z866⟩,⟨Z1512,Z4104,Z1512,Z1512⟩,(R Z2140 u58 58)⟩,⟨⟨(R u71 Z303 71),(R u120 (R Z2908 u116 116) 120),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1039,Z3837,Z1039,Z1039⟩,Z1629,(R u76 Z2265 76)⟩,⟨⟨(R u76 Z510 76),(R Z3258 u125 125),(R u76 Z510 76),(R u76 Z510 76)⟩,⟨(R u57 Z1223 57),Z3937,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1783,Z2378⟩,⟨⟨(R u70 Z676 70),Z3425,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1377,Z4013,Z1377,Z1377⟩,Z1952,Z2487⟩⟩,⟨⟨⟨Z35,Z2760,Z35,Z35⟩,⟨Z897,Z3707,Z897,Z897⟩,⟨Z1532,Z4124,Z1532,Z1532⟩,Z2181⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u121 Z3028 121),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1077 6),Z3875,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1656 1),(R Z2302 u61 61)⟩,⟨⟨(R u76 Z565 76),Z3302,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨(R u121 Z1261 121),Z3955,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1830,Z2398⟩,⟨⟨(R u71 Z717 71),Z3489,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u76 Z1413 76),Z4048,(R u76 Z1413 76),(R u76 Z1413 76)⟩,(R u71 Z1999 71),(R Z2537 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2791 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z948 u115 115),Z3739,(R Z948 u115 115),(R Z948 u115 115)⟩,⟨Z1564,Z4146,Z1564,Z1564⟩,Z2218⟩,⟨⟨(R u65 Z405 65),(R Z3103 u116 116),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1124 7),Z3899,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1698,Z2333⟩,⟨⟨Z599,Z3324,Z599,Z599⟩,⟨Z1306,Z3975,Z1306,Z1306⟩,Z1880,Z2422⟩,⟨⟨Z775,Z3563,Z775,Z775⟩,⟨Z1442,Z4066,Z1442,Z1442⟩,(R u120 Z2049 120),(R (R Z2591 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u120 Z2836 120),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1002 u116 116),Z3794,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1584,(R Z2245 u12 12)⟩,⟨⟨Z457,(R Z3210 u122 122),Z457,Z457⟩,⟨Z1158,Z3917,Z1158,Z1158⟩,Z1736,Z2358⟩,⟨⟨(R u6 Z635 6),Z3378,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1346 u59 59),Z3993,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1920 6),(R Z2460 u64 64)⟩,⟨⟨(R u65 Z826 65),Z3589,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R Z1478 u125 125),Z4085,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u121 Z2096 121),(R u52 (R u51 Z2656 51) 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2736,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z875,Z3663,Z875,Z875⟩,⟨Z1517,Z4110,Z1517,Z1517⟩,Z2144⟩,⟨⟨(R u71 Z311 71),(R u57 Z2926 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1048,Z3854,Z1048,Z1048⟩,Z1635,(R u76 Z2269 76)⟩,⟨⟨Z519,(R Z3263 u125 125),Z519,Z519⟩,⟨(R u57 Z1231 57),Z3941,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1798 u115 115),Z2382⟩,⟨⟨Z686,Z3443,Z686,Z686⟩,⟨(R (R Z1400 u12 12) u32 32),Z4034,(R (R Z1400 u12 12) u32 32),(R (R Z1400 u12 12) u32 32)⟩,(R u7 Z1967 7),(R u57 Z2496 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2771,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u51 Z902 51),Z3713,(R u51 Z902 51),(R u51 Z902 51)⟩,⟨Z1546,Z4130,Z1546,Z1546⟩,Z2192⟩,⟨⟨(R u1 Z376 1),(R u121 Z3041 121),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1091 70),Z3879,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1673 65),Z2309⟩,⟨⟨(R u76 Z569 76),Z3306,(R u76 Z569 76),(R u76 Z569 76)⟩,⟨Z1272,Z3959,Z1272,Z1272⟩,Z1847,Z2409⟩,⟨⟨(R u71 Z726 71),Z3510,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u76 Z1417 76),Z4052,(R u76 Z1417 76),(R u76 Z1417 76)⟩,(R u71 Z2004 71),(R u52 Z2545 52)⟩⟩,⟨⟨⟨Z190,Z2796,Z190,Z190⟩,⟨(R u52 Z955 52),Z3758,(R u52 Z955 52),(R u52 Z955 52)⟩,⟨Z1569,Z4152,Z1569,Z1569⟩,Z2222⟩,⟨⟨(R u65 Z412 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1130 7),Z3905,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1710,Z2337⟩,⟨⟨Z609,Z3331,Z609,Z609⟩,⟨(R Z1319 u122 122),Z3981,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1886,Z2429⟩,⟨⟨(R u76 Z784 76),Z3569,(R u76 Z784 76),(R u76 Z784 76)⟩,⟨(R Z1453 u61 61),Z4070,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2064,(R u52 (R u51 Z2597 51) 52)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2847,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1013,Z3803,Z1013,Z1013⟩,Z1615,(R u76 Z2253 76)⟩,⟨⟨Z466,(R (R (R Z3233 u59 59) u61 61) u64 64),Z466,Z466⟩,⟨Z1191,Z3921,Z1191,Z1191⟩,Z1745,Z2362⟩,⟨⟨(R u6 Z644 6),Z3385,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1355,Z3997,Z1355,Z1355⟩,(R u6 Z1925 6),Z2464⟩,⟨⟨(R u65 Z834 65),Z3596,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1486,(R Z4090 u32 32),Z1486,Z1486⟩,(R u121 Z2104 121),(R u52 Z2663 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2747 u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z3675,Z882,Z882⟩,⟨Z1522,Z4114,Z1522,Z1522⟩,Z2161⟩,⟨⟨Z315,(R u121 Z2936 121),Z315,Z315⟩,⟨(R Z1056 u69 69),Z3861,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1639,Z2280⟩,⟨⟨(R u76 Z556 76),Z3294,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨(R u121 Z1246 121),Z3947,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u52 Z1802 52),Z2387⟩,⟨⟨(R u7 Z695 7),Z3470,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1405,Z4038,Z1405,Z1405⟩,(R u7 Z1976 7),(R u57 (R u51 Z2503 51) 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z2782 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u51 Z913 51),Z3721,(R u51 Z913 51),(R u51 Z913 51)⟩,⟨Z1552,Z4135,Z1552,Z1552⟩,(R Z2196 u59 59)⟩,⟨⟨(R u1 Z383 1),Z3084,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1099 70),Z3883,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1681 65),(R Z2325 u125 125)⟩,⟨⟨(R u76 Z575 76),(R u120 Z3310 120),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1281,Z3963,Z1281,Z1281⟩,(R Z1851 u116 116),Z2413⟩,⟨⟨(R u71 Z732 71),Z3521,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u76 Z1421 76),Z4056,(R u76 Z1421 76),(R u76 Z1421 76)⟩,Z2022,(R u52 Z2554 52)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u51 Z2817 51),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z980,Z3763,Z980,Z980⟩,⟨Z1573,Z4165,Z1573,Z1573⟩,Z2226⟩,⟨⟨Z440,(R (R Z3184 u58 58) u64 64),Z440,Z440⟩,⟨(R u71 Z1144 71),Z3909,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1721,Z2342⟩,⟨⟨Z616,Z3339,Z616,Z616⟩,⟨Z1325,Z3985,Z1325,Z1325⟩,Z1895,Z2433⟩,⟨⟨(R u1 Z802 1),Z3575,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1460,Z4076,Z1460,Z1460⟩,(R u57 Z2074 57),(R u52 (R u51 Z2604 51) 52)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u120 Z2889 120),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1025 u5 5),Z3810,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1619,Z2257⟩,⟨⟨Z493,Z3243,Z493,Z493⟩,⟨(R u120 Z1198 120),Z3925,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1751,Z2367⟩,⟨⟨(R u6 Z653 6),Z3408,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1368,Z4001,Z1368,Z1368⟩,(R u70 Z1940 70),Z2473⟩,⟨⟨Z845,Z3606,Z845,Z845⟩,⟨Z1491,(R Z4094 u32 32),Z1491,Z1491⟩,Z2112,Z2703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2752 u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z892,Z3696,Z892,Z892⟩,⟨Z1528,Z4120,Z1528,Z1528⟩,(R Z2168 u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 Z2943 121),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1067 6),Z3866,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1649 1),(R Z2297 u61 61)⟩,⟨⟨(R u76 Z561 76),(R u120 Z3298 120),(R u76 Z561 76),(R u76 Z561 76)⟩,⟨(R u121 Z1255 121),Z3951,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u52 Z1819 52),Z2392⟩,⟨⟨(R u7 Z703 7),Z3479,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u76 Z1409 76),Z4043,(R u76 Z1409 76),(R u76 Z1409 76)⟩,(R u71 Z1991 71),(R u121 Z2522 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2786,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,Z3729,Z926,Z926⟩,⟨(R Z1559 u32 32),Z4140,(R Z1559 u32 32),(R Z1559 u32 32)⟩,Z2211⟩,⟨⟨(R u65 Z396 65),(R (R Z3099 u116 116) u122 122),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1105,Z3895,Z1105,Z1105⟩,Z1687,Z2329⟩,⟨⟨(R u76 Z579 76),Z3319,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1293 u58 58),Z3969,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1866,Z2418⟩,⟨⟨(R u76 Z766 76),Z3534,(R u76 Z766 76),(R u76 Z766 76)⟩,⟨Z1431,Z4062,Z1431,Z1431⟩,Z2042,Z2577⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u51 Z2823 51),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z998,Z3780,Z998,Z998⟩,Z1579,Z2234⟩,⟨⟨(R u76 Z450 76),(R (R Z3205 u122 122) u125 125),(R u76 Z450 76),(R u76 Z450 76)⟩,⟨(R u71 Z1152 71),(R Z3913 u32 32),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1727,Z2348⟩,⟨⟨Z625,Z3372,Z625,Z625⟩,⟨Z1333,(R Z3989 u32 32),Z1333,Z1333⟩,(R u6 Z1909 6),(R Z2456 u64 64)⟩,⟨⟨(R u1 Z811 1),Z3581,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1468,Z4080,Z1468,Z1468⟩,(R u57 Z2081 57),(R u52 (R u51 Z2649 51) 52)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u120 Z2900 120),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1032,Z3823,Z1032,Z1032⟩,Z1624,Z2261⟩,⟨⟨(R u76 Z503 76),Z3254,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨(R u120 Z1207 120),Z3933,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1768,Z2372⟩,⟨⟨(R u70 Z668 70),Z3417,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1372,Z4009,Z1372,Z1372⟩,(R u70 Z1947 70),Z2483⟩,⟨⟨Z856,Z3620,Z856,Z856⟩,⟨Z1508,(R Z4100 u32 32),Z1508,Z1508⟩,Z2130,Z2712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2729,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z868,Z3645,Z868,Z868⟩,⟨Z1513,Z4105,Z1513,Z1513⟩,(R Z2141 u58 58)⟩,⟨⟨(R u71 Z308 71),(R u120 Z2909 120),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1041,Z3839,Z1041,Z1041⟩,Z1630,Z2266⟩,⟨⟨Z512,(R Z3259 u125 125),Z512,Z512⟩,⟨(R u57 Z1225 57),Z3938,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1795 u115 115),Z2379⟩,⟨⟨(R u70 Z677 70),Z3427,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1379,Z4014,Z1379,Z1379⟩,Z1958,Z2488⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2761,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,Z3708,Z898,Z898⟩,⟨Z1533,Z4125,Z1533,Z1533⟩,Z2183⟩,⟨⟨Z368,(R u121 Z3029 121),Z368,Z368⟩,⟨Z1079,Z3876,Z1079,Z1079⟩,(R u1 Z1658 1),Z2303⟩,⟨⟨(R u76 Z566 76),Z3303,(R u76 Z566 76),(R u76 Z566 76)⟩,⟨Z1263,Z3956,Z1263,Z1263⟩,Z1836,Z2399⟩,⟨⟨(R u71 Z720 71),Z3491,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1414,Z4049,Z1414,Z1414⟩,(R u71 Z2000 71),Z2541⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z2792 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z949 u115 115),Z3746,(R Z949 u115 115),(R Z949 u115 115)⟩,⟨Z1565,Z4148,Z1565,Z1565⟩,Z2219⟩,⟨⟨(R u65 Z408 65),(R (R Z3104 u116 116) u122 122),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1126 7),Z3900,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1701,Z2334⟩,⟨⟨(R Z601 u5 5),Z3325,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1312,Z3976,Z1312,Z1312⟩,Z1881,Z2424⟩,⟨⟨(R u76 Z777 76),Z3564,(R u76 Z777 76),(R u76 Z777 76)⟩,⟨Z1445,Z4067,Z1445,Z1445⟩,(R u120 Z2051 120),(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u120 Z2840 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1003 u116 116),Z3795,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1585,Z2250⟩,⟨⟨(R u76 Z459 76),Z3211,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨Z1163,Z3918,Z1163,Z1163⟩,Z1741,Z2359⟩,⟨⟨(R u6 Z638 6),Z3380,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1347 u59 59),Z3994,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1921 6),(R Z2461 u64 64)⟩,⟨⟨(R u65 Z828 65),Z3591,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R Z1479 u125 125),Z4087,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u121 Z2098 121),(R u52 (R u51 Z2657 51) 52)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2739,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z876,Z3665,Z876,Z876⟩,⟨Z1518,Z4111,Z1518,Z1518⟩,Z2154⟩,⟨⟨(R u71 Z312 71),(R u57 Z2927 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1051 u69 69),Z3858,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1636,Z2270⟩,⟨⟨Z526,Z3291,Z526,Z526⟩,⟨(R u57 Z1232 57),Z3942,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1799,Z2383⟩,⟨⟨(R u7 Z688 7),Z3445,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1402,(R Z4035 u32 32),Z1402,Z1402⟩,(R u7 Z1968 7),(R u57 Z2497 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2776 u56 56),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z903,Z3716,Z903,Z903⟩,⟨Z1547,Z4131,Z1547,Z1547⟩,(R Z2193 u59 59)⟩,⟨⟨(R u1 Z377 1),(R Z3050 u115 115),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1093 70),Z3880,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1675 65),Z2311⟩,⟨⟨(R u76 Z570 76),(R u120 Z3307 120),(R u76 Z570 76),(R u76 Z570 76)⟩,⟨Z1274,Z3960,Z1274,Z1274⟩,(R Z1848 u116 116),Z2410⟩,⟨⟨(R u71 Z727 71),Z3512,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u76 Z1418 76),Z4053,(R u76 Z1418 76),(R u76 Z1418 76)⟩,Z2005,Z2547⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2797,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u52 Z966 52),Z3759,(R u52 Z966 52),(R u52 Z966 52)⟩,⟨Z1570,Z4159,Z1570,Z1570⟩,Z2223⟩,⟨⟨Z417,(R (R (R Z3180 u58 58) u61 61) u64 64),Z417,Z417⟩,⟨Z1132,Z3906,Z1132,Z1132⟩,Z1715,Z2339⟩,⟨⟨Z610,Z3333,Z610,Z610⟩,⟨(R Z1320 u122 122),Z3982,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1889,Z2430⟩,⟨⟨Z789,Z3570,Z789,Z789⟩,⟨(R Z1454 u61 61),Z4072,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u57 Z2067 57),(R u52 (R u51 Z2598 51) 52)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z2858 u115 115),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1017,Z3805,Z1017,Z1017⟩,Z1616,Z2254⟩,⟨⟨Z472,(R (R (R Z3234 u59 59) u61 61) u64 64),Z472,Z472⟩,⟨(R u120 Z1193 120),Z3922,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1746,Z2363⟩,⟨⟨(R u6 Z647 6),Z3386,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1357,Z3998,Z1357,Z1357⟩,Z1926,Z2470⟩,⟨⟨(R u65 Z835 65),Z3599,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1487,(R Z4091 u32 32),Z1487,Z1487⟩,(R u121 Z2106 121),(R u52 Z2667 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2748 u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z3689,Z884,Z884⟩,⟨Z1523,Z4115,Z1523,Z1523⟩,(R Z2164 u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z2937 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1057,Z3862,Z1057,Z1057⟩,Z1640,Z2281⟩,⟨⟨(R u76 Z557 76),(R u120 Z3295 120),(R u76 Z557 76),(R u76 Z557 76)⟩,⟨(R u121 Z1249 121),Z3948,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u52 Z1805 52),Z2388⟩,⟨⟨(R u7 Z697 7),Z3472,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1406,Z4039,Z1406,Z1406⟩,(R u7 Z1977 7),(R u57 Z2505 57)⟩⟩,⟨⟨⟨Z88,(R u120 Z2783 120),Z88,Z88⟩,⟨(R u51 Z916 51),Z3722,(R u51 Z916 51),(R u51 Z916 51)⟩,⟨Z1553,Z4137,Z1553,Z1553⟩,Z2201⟩,⟨⟨(R u1 Z385 1),Z3085,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1100 70),Z3884,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1682 65),(R Z2326 u125 125)⟩,⟨⟨(R u76 Z576 76),Z3313,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1286,Z3964,Z1286,Z1286⟩,Z1852,Z2414⟩,⟨⟨Z735,Z3522,Z735,Z735⟩,⟨Z1423,Z4058,Z1423,Z1423⟩,(R Z2034 u56 56),(R Z2566 u58 58)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u51 Z2819 51),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z982,Z3775,Z982,Z982⟩,⟨Z1575,Z4166,Z1575,Z1575⟩,Z2228⟩,⟨⟨(R Z442 u12 12),Z3198,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨(R u71 Z1146 71),Z3910,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1722,Z2343⟩,⟨⟨Z618,Z3341,Z618,Z618⟩,⟨Z1327,Z3986,Z1327,Z1327⟩,(R Z1900 u69 69),Z2434⟩,⟨⟨(R u1 Z804 1),Z3577,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1462,(R Z4077 u32 32),Z1462,Z1462⟩,(R u57 Z2076 57),(R u51 Z2606 51)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u120 Z2893 120),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1027 u5 5),Z3811,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1620,(R u76 Z2258 76)⟩,⟨⟨(R Z495 u12 12),Z3244,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨Z1200,Z3926,Z1200,Z1200⟩,(R u51 Z1754 51),Z2368⟩,⟨⟨(R u70 Z661 70),Z3412,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1369,Z4002,Z1369,Z1369⟩,(R u70 Z1941 70),Z2476⟩,⟨⟨Z847,Z3610,Z847,Z847⟩,⟨Z1499,(R Z4095 u32 32),Z1499,Z1499⟩,Z2117,Z2704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2753,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,Z3697,Z894,Z894⟩,⟨Z1529,Z4121,Z1529,Z1529⟩,(R Z2169 u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 Z2944 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1073 6),Z3868,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1650 1),(R Z2299 u61 61)⟩,⟨⟨(R u76 Z562 76),(R u120 Z3299 120),(R u76 Z562 76),(R u76 Z562 76)⟩,⟨(R u121 Z1257 121),Z3952,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1826,Z2393⟩,⟨⟨(R u7 Z704 7),Z3483,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1410,Z4045,Z1410,Z1410⟩,(R u71 Z1993 71),(R u121 Z2523 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2787,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z929,Z3733,Z929,Z929⟩,⟨Z1561,Z4142,Z1561,Z1561⟩,Z2214⟩,⟨⟨(R u65 Z399 65),(R (R Z3100 u116 116) u122 122),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1110,Z3896,Z1110,Z1110⟩,Z1693,Z2330⟩,⟨⟨Z580,Z3320,Z580,Z580⟩,⟨(R Z1294 u58 58),Z3970,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1869,Z2419⟩,⟨⟨Z768,Z3539,Z768,Z768⟩,⟨Z1434,Z4063,Z1434,Z1434⟩,(R u120 Z2043 120),Z2586⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u51 Z2824 51),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z999 u116 116),Z3786,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1581,Z2235⟩,⟨⟨(R u76 Z451 76),(R (R Z3206 u122 122) u125 125),(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R u71 Z1153 71),(R Z3914 u32 32),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1730,Z2351⟩,⟨⟨(R Z627 u69 69),Z3373,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1334,(R Z3990 u32 32),Z1334,Z1334⟩,(R u6 Z1912 6),Z2457⟩,⟨⟨Z814,Z3582,Z814,Z814⟩,⟨Z1471,Z4081,Z1471,Z1471⟩,(R u57 Z2083 57),(R u52 (R u51 Z2650 51) 52)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u120 Z2905 120),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1034,Z3830,Z1034,Z1034⟩,Z1626,(R u76 Z2262 76)⟩,⟨⟨(R u76 Z504 76),Z3255,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨Z1210,Z3934,Z1210,Z1210⟩,Z1773,Z2374⟩,⟨⟨(R u70 Z670 70),Z3420,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1373,Z4010,Z1373,Z1373⟩,(R u70 Z1949 70),Z2484⟩,⟨⟨Z858,Z3632,Z858,Z858⟩,⟨Z1509,(R Z4101 u32 32),Z1509,Z1509⟩,Z2132,Z2713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2730,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z872,Z3651,Z872,Z872⟩,⟨Z1514,Z4106,Z1514,Z1514⟩,(R Z2142 u58 58)⟩,⟨⟨(R u71 Z309 71),(R u120 (R Z2910 u116 116) 120),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1043,Z3840,Z1043,Z1043⟩,Z1633,(R u76 Z2267 76)⟩,⟨⟨Z513,(R Z3260 u125 125),Z513,Z513⟩,⟨(R u57 Z1226 57),Z3939,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1796 u115 115),Z2380⟩,⟨⟨(R u70 Z679 70),Z3428,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1384,Z4032,Z1384,Z1384⟩,(R u7 Z1962 7),(R u57 (R u51 Z2490 51) 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2762,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z899,Z3710,Z899,Z899⟩,⟨Z1534,Z4127,Z1534,Z1534⟩,Z2185⟩,⟨⟨(R u1 Z370 1),(R u121 Z3037 121),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1086 70),Z3877,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1659 1),Z2304⟩,⟨⟨(R u76 Z567 76),(R u120 Z3304 120),(R u76 Z567 76),(R u76 Z567 76)⟩,⟨Z1269,Z3957,Z1269,Z1269⟩,Z1838,Z2401⟩,⟨⟨(R u71 Z721 71),Z3495,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u76 Z1415 76),(R Z4050 u32 32),(R u76 Z1415 76),(R u76 Z1415 76)⟩,(R u71 Z2002 71),(R u52 Z2542 52)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R u120 Z2793 120),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z950 u115 115),Z3756,(R Z950 u115 115),(R Z950 u115 115)⟩,⟨Z1566,Z4150,Z1566,Z1566⟩,Z2220⟩,⟨⟨(R u65 Z409 65),Z3158,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1127 7),Z3901,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1704,Z2335⟩,⟨⟨(R Z602 u5 5),Z3327,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1317 u122 122),Z3977,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1883,Z2425⟩,⟨⟨(R u76 Z778 76),Z3566,(R u76 Z778 76),(R u76 Z778 76)⟩,⟨(R Z1450 u61 61),Z4068,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u120 Z2054 120),(R (R Z2593 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z2841 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1004,Z3797,Z1004,Z1004⟩,Z1586,Z2251⟩,⟨⟨(R u76 Z460 76),Z3231,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨Z1164,Z3919,Z1164,Z1164⟩,Z1742,Z2360⟩,⟨⟨(R u6 Z641 6),Z3382,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1348 u59 59),Z3995,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1923 6),Z2462⟩,⟨⟨(R u65 Z830 65),Z3593,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1480 u125 125),Z4088,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u121 Z2100 121),(R u52 Z2661 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2742,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z878,Z3666,Z878,Z878⟩,⟨Z1519,Z4112,Z1519,Z1519⟩,Z2156⟩,⟨⟨(R u71 Z313 71),(R u57 Z2928 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1053 u69 69),Z3859,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1637,Z2276⟩,⟨⟨(R u76 Z554 76),(R u120 Z3292 120),(R u76 Z554 76),(R u76 Z554 76)⟩,⟨(R u57 Z1234 57),Z3945,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1800,Z2385⟩,⟨⟨(R u7 Z691 7),Z3446,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1403,Z4036,Z1403,Z1403⟩,(R u7 Z1971 7),(R u57 (R u51 Z2499 51) 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z2780 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u51 Z905 51),Z3718,(R u51 Z905 51),(R u51 Z905 51)⟩,⟨Z1549,Z4132,Z1549,Z1549⟩,(R Z2194 u59 59)⟩,⟨⟨(R u1 Z379 1),Z3052,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1095 70),Z3881,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1676 65),Z2317⟩,⟨⟨(R u76 Z572 76),(R u120 Z3308 120),(R u76 Z572 76),(R u76 Z572 76)⟩,⟨Z1275,Z3961,Z1275,Z1275⟩,(R Z1849 u116 116),Z2411⟩,⟨⟨(R u71 Z729 71),Z3517,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1419,Z4054,Z1419,Z1419⟩,Z2011,Z2548⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2804,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z972,Z3760,Z972,Z972⟩,⟨Z1571,Z4160,Z1571,Z1571⟩,Z2224⟩,⟨⟨Z421,(R (R (R Z3181 u58 58) u61 61) u64 64),Z421,Z421⟩,⟨(R u71 Z1139 71),Z3907,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1716,Z2340⟩,⟨⟨Z612,Z3335,Z612,Z612⟩,⟨(R Z1321 u122 122),Z3983,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1890,Z2431⟩,⟨⟨Z792,Z3572,Z792,Z792⟩,⟨Z1455,Z4074,Z1455,Z1455⟩,(R u57 Z2070 57),(R u52 (R u51 Z2600 51) 52)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u120 Z2887 120),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1019,Z3806,Z1019,Z1019⟩,Z1617,Z2255⟩,⟨⟨Z474,(R (R Z3236 u59 59) u64 64),Z474,Z474⟩,⟨Z1194,Z3923,Z1194,Z1194⟩,Z1748,Z2365⟩,⟨⟨(R u6 Z650 6),Z3388,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1360,Z3999,Z1360,Z1360⟩,(R u70 Z1935 70),Z2471⟩,⟨⟨(R u65 Z837 65),Z3602,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1488,(R Z4092 u32 32),Z1488,Z1488⟩,(R u121 Z2107 121),(R (R u52 Z2673 52) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2750 u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z886,Z3690,Z886,Z886⟩,⟨Z1525,Z4116,Z1525,Z1525⟩,(R Z2166 u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 Z2938 121),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1063 6),Z3863,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1644 1),Z2283⟩,⟨⟨(R u76 Z559 76),Z3296,(R u76 Z559 76),(R u76 Z559 76)⟩,⟨(R u121 Z1251 121),Z3949,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u52 Z1807 52),Z2389⟩,⟨⟨(R u7 Z700 7),Z3473,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u76 Z1407 76),Z4040,(R u76 Z1407 76),(R u76 Z1407 76)⟩,(R u7 Z1978 7),(R u57 Z2506 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2784,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z919,Z3724,Z919,Z919⟩,⟨(R Z1555 u32 32),Z4138,(R Z1555 u32 32),(R Z1555 u32 32)⟩,Z2206⟩,⟨⟨(R u1 Z386 1),Z3088,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1102 70),Z3885,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1684 65),(R Z2327 u125 125)⟩,⟨⟨(R u76 Z577 76),Z3317,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1291 u58 58),Z3965,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1858,Z2415⟩,⟨⟨Z739,Z3524,Z739,Z739⟩,⟨Z1428,Z4060,Z1428,Z1428⟩,Z2038,Z2573⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2820,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z988,Z3776,Z988,Z988⟩,⟨Z1576,Z4167,Z1576,Z1576⟩,Z2229⟩,⟨⟨(R Z443 u12 12),Z3199,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R u71 Z1148 71),Z3911,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1724,Z2345⟩,⟨⟨Z619,Z3351,Z619,Z619⟩,⟨Z1328,Z3987,Z1328,Z1328⟩,(R Z1901 u69 69),Z2435⟩,⟨⟨(R u1 Z806 1),Z3578,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1465,Z4078,Z1465,Z1465⟩,(R u57 Z2078 57),(R u51 Z2607 51)⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u120 Z2895 120),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1028 u5 5),Z3816,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1621,(R u76 Z2259 76)⟩,⟨⟨(R Z496 u12 12),Z3245,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨(R u120 Z1202 120),Z3929,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u51 Z1760 51),Z2369⟩,⟨⟨(R u70 Z664 70),Z3413,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1370,Z4005,Z1370,Z1370⟩,(R u70 Z1944 70),Z2480⟩,⟨⟨Z849,Z3611,Z849,Z849⟩,⟨Z1500,(R Z4097 u32 32),Z1500,Z1500⟩,Z2121,Z2706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2758,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z895,Z3703,Z895,Z895⟩,⟨Z1530,Z4122,Z1530,Z1530⟩,Z2170⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1074 6),Z3873,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1653 1),(R Z2300 u61 61)⟩,⟨⟨(R u76 Z563 76),Z3300,(R u76 Z563 76),(R u76 Z563 76)⟩,⟨(R u121 Z1258 121),(R Z3953 u32 32),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1827,Z2394⟩,⟨⟨(R u7 Z706 7),Z3486,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u76 Z1411 76),Z4046,(R u76 Z1411 76),(R u76 Z1411 76)⟩,(R u71 Z1994 71),(R u121 Z2531 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2788,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,Z3735,Z935,Z935⟩,⟨Z1562,Z4144,Z1562,Z1562⟩,Z2216⟩,⟨⟨(R u65 Z402 65),(R Z3101 u122 122),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1120 7),Z3897,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1694,Z2331⟩,⟨⟨Z590,Z3321,Z590,Z590⟩,⟨(R Z1295 u58 58),Z3973,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1874 u5 5),Z2420⟩,⟨⟨(R u76 Z771 76),Z3545,(R u76 Z771 76),(R u76 Z771 76)⟩,⟨Z1439,(R Z4064 u32 32),Z1439,Z1439⟩,(R u120 Z2045 120),(R (R Z2588 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u120 Z2834 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1000 u116 116),Z3787,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1582,Z2237⟩,⟨⟨Z453,(R (R Z3207 u122 122) u125 125),Z453,Z453⟩,⟨(R u71 Z1155 71),Z3915,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1731,Z2356⟩,⟨⟨(R Z628 u69 69),Z3375,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1344 u59 59),Z3991,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1915 6),(R Z2458 u64 64)⟩,⟨⟨(R u65 Z821 65),Z3583,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1476 u125 125),Z4082,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2086,(R u52 (R u51 Z2651 51) 52)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u120 (R Z2906 u116 116) 120),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1035,Z3833,Z1035,Z1035⟩,Z1627,Z2263⟩,⟨⟨(R u76 Z506 76),Z3256,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨Z1216,Z3935,Z1216,Z1216⟩,Z1774,Z2376⟩,⟨⟨(R u70 Z673 70),Z3422,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1374,Z4011,Z1374,Z1374⟩,(R u70 Z1950 70),Z2485⟩,⟨⟨Z860,Z3633,Z860,Z860⟩,⟨Z1510,Z4102,Z1510,Z1510⟩,Z2135,(R Z2721 u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2448014 ok2448014)
