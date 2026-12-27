import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s2314595 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1076488969238724782) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 13422362641) (lf 11476983971) (lf 11476983971)) (lf 68723839311901) (lf 423386749323591702)) (node (node (lf 385041) (lf 141304359002337) (lf 385041) (lf 385041)) (node (lf 8560081976655523119240) (lf 15302344762) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 292768064666468384) (lf 8389369885)) (node (node (lf 87421443301523) (lf 3211569) (lf 87421443301523) (lf 87421443301523)) (lf 11745452199) (lf 118211393151171) (lf 9445746397716005191888)) (node (node (lf 10805813397) (lf 13422362629) (lf 10805813397) (lf 10805813397)) (lf 3825655849) (lf 14027432133) (lf 1925227))) (node (node (node (lf 1597603) (lf 679987) (lf 1597603) (lf 1597603)) (node (lf 30239321546787) (lf 16912449553) (lf 30239321546787) (lf 30239321546787)) (lf 1564735) (lf 5973401625)) (node (node (lf 1695919) (lf 3227907) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 117661166649416) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595545760) (lf 69825498701903)) (node (node (lf 3246879176145877778452) (lf 3260741) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 91880723694654925561987088) (lf 3837319124235667931144) (lf 128108474179749)) (node (node (lf 6375596055) (lf 16912449541) (lf 6375596055) (lf 6375596055)) (lf 66524816023577) (lf 14027448519) (lf 130857655943338))) (node (node (node (lf 1122439) (lf 2072701) (lf 1122439) (lf 1122439)) (node (lf 127005875314855) (lf 138548666662936) (lf 127005875314855) (lf 127005875314855)) (lf 69823216672799) (lf 123709622509769)) (node (node (lf 3422740499) (lf 3211535) (lf 3422740499) (lf 3422740499)) (node (lf 4094042157) (lf 139652339056726) (lf 4094042157) (lf 4094042157)) (lf 1613893) (lf 140202833862815)) (node (node (lf 7969822190145161560200) (lf 3211615) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3959840787) (lf 8560262142083443769480) (lf 131407143297191)) (node (node (lf 53330676293663) (lf 12885426183) (lf 53330676293663) (lf 53330676293663)) (lf 1531963) (lf 6510223437) (lf 139104127590573))) (node (node (node (lf 237573) (lf 2089087) (lf 237573) (lf 237573)) (node (lf 3837174991453258285064) (lf 105565330604086) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 140200551866551) (lf 122610379350171)) (node (node (lf 237589) (lf 3277089) (lf 237589) (lf 237589)) (node (lf 1433647) (lf 16644866168) (lf 1433647) (lf 1433647)) (lf 56629748359235) (lf 53332690051105)) (node (node (lf 837756402579759250) (lf 1089543) (lf 837756402579759250) (lf 837756402579759250)) (lf 279253966913945638) (lf 1053955576194228418) (lf 66527500509225)) (node (node (lf 7084274890716363292816) (lf 16643981319) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 103366643761306) (lf 6241804357) (lf 69826438324327)))) (node (node (node (node (lf 286739) (lf 7449976881) (lf 286739) (lf 286739)) (node (lf 3020202019) (lf 1785873) (lf 3020202019) (lf 3020202019)) (lf 106115557187757) (lf 122610110881991)) (node (node (lf 385055) (lf 141304358772929) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 138550948364346) (lf 1400875) (lf 1400875)) (lf 106115691389089) (lf 123709890977949)) (node (node (lf 118208171548823) (lf 3178813) (lf 118208171548823) (lf 118208171548823)) (lf 16040452263) (lf 7896134315035445444742) (lf 9445746397715736690848)) (node (node (lf 14832345237) (lf 1785861) (lf 14832345237) (lf 14832345237)) (lf 35737953558553) (lf 15906480325) (lf 495455339820105802))) (node (node (node (lf 172037) (lf 2072805) (lf 172037) (lf 172037)) (node (lf 56628540153895) (lf 92369177608216) (lf 56628540153895) (lf 56628540153895)) (lf 69823350956091) (lf 48934106505241)) (node (node (lf 270353) (lf 3326211) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 126457259802696) (lf 129205167022243) (lf 129205167022243)) (lf 1597507) (lf 12913153249393488019486)) (node (node (lf 88520954929289) (lf 3227975) (lf 88520954929289) (lf 88520954929289)) (lf 106114751766697) (lf 128106595147973) (lf 1062977070777794724)) (node (node (lf 12819112095) (lf 139271) (lf 12819112095) (lf 12819112095)) (lf 106115288719513) (lf 14966972619) (lf 7315742765))) (node (node (node (lf 1122313) (lf 8389361724) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 105564391079976) (lf 127005875364007) (lf 127005875364007)) (lf 96114251522628260181950494) (lf 119311441666201)) (node (node (lf 10134659219) (lf 3326223) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 15705260138) (lf 7315365933) (lf 7315365933)) (lf 11953832472922519257092) (lf 140202699612367)) (node (node (lf 1270031589472165906) (lf 3195235) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 3422855189) (lf 1486246156383649867) (lf 127558852591782)) (node (node (lf 53330676293657) (lf 14362001415) (lf 53330676293657) (lf 53330676293657)) (lf 2287666513556575436826) (lf 123709085573325) (lf 1135037413930401964))) (node (node (node (lf 9887797121271134814212) (lf 8523595838) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 92919941079177) (lf 123157516910646) (lf 92919941079177) (lf 92919941079177)) (lf 140200551833759) (lf 999920078253801626)) (node (node (lf 1237015) (lf 3309861) (lf 1237015) (lf 1237015)) (node (lf 7449485359) (lf 136354877866086) (lf 7449485359) (lf 7449485359)) (lf 47834057990211) (lf 436900847076180000)) (node (node (lf 6241361947) (lf 1089553) (lf 6241361947) (lf 6241361947)) (lf 279253416822489110) (lf 6241755211) (lf 136904835915977)) (node (node (lf 1335331) (lf 17046683655) (lf 1335331) (lf 1335331)) (lf 35738222026797) (lf 6241689621) (lf 69826438324271)))) (node (node (node (node (lf 1204357) (lf 7315726385) (lf 1204357) (lf 1204357)) (node (lf 125905424130211) (lf 1867793) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021021) (lf 122060287959190)) (node (node (lf 1302673) (lf 1157564759124410560) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 14631305280) (lf 58827831861283) (lf 58827831861283)) (lf 141300197728441) (lf 139103322218653)) (node (node (lf 118209782145171) (lf 3211583) (lf 118209782145171) (lf 118209782145171)) (lf 3288719405) (lf 8486466157489704943750) (lf 6913024035)) (node (node (lf 2214846491) (lf 1867781) (lf 2214846491) (lf 2214846491)) (lf 4362543145) (lf 5436465223) (lf 495454789460115498))) (node (node (node (lf 1220741) (lf 17249018073) (lf 1220741) (lf 1220741)) (node (lf 88858040197222780681601030) (lf 109961363914776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823350956079) (lf 6510288921)) (node (node (lf 1319057) (lf 3227913) (lf 1319057) (lf 1319057)) (node (lf 1053944578930204834) (lf 139651399532616) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 6644342851) (lf 123710025195735)) (node (node (lf 119307280507017) (lf 3244363) (lf 119307280507017) (lf 119307280507017)) (lf 450611) (lf 119310502125705) (lf 61029808136231)) (node (node (lf 14966579355) (lf 10200743943) (lf 14966579355) (lf 14966579355)) (lf 136901614297241) (lf 16040845519) (lf 8389500973))) (node (node (node (lf 79791760605864921497911300) (lf 17249050861) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322024707295297670) (lf 123156577386536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200686117051) (lf 136904298930329)) (node (node (lf 1220629) (lf 3277079) (lf 1220629) (lf 1220629)) (node (lf 15906218155) (lf 15302656096) (lf 15906218155) (lf 15906218155)) (lf 125907840344261) (lf 9371954918371161194702)) (node (node (lf 120407194837147) (lf 3309933) (lf 120407194837147) (lf 120407194837147)) (lf 32989107339284) (lf 120410282221763) (lf 8121032807)) (node (node (lf 106113677910173) (lf 15033171975) (lf 106113677910173) (lf 106113677910173)) (lf 270248416591036442) (lf 1008921229322190992) (lf 8523735147))) (node (node (node (lf 1286277) (lf 141304358756543) (lf 1286277) (lf 1286277)) (node (lf 128105521160359) (lf 136351656640566) (lf 128105521160359) (lf 128105521160359)) (lf 9371806279240076607646) (lf 122060489179290)) (node (node (lf 47830836387863) (lf 3309863) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243495) (lf 138554169589866) (lf 4228243495) (lf 4228243495)) (lf 98531217785703672605851654) (lf 123710025212121)) (node (node (lf 4093878293) (lf 11274616837) (lf 4093878293) (lf 4093878293)) (lf 105015642742935) (lf 7315529805) (lf 136904835899561)) (node (node (lf 6644080675) (lf 11274616849) (lf 6644080675) (lf 6644080675)) (lf 4094124061) (lf 50583441014804) (lf 131407411994831)))) (node (node (node (node (lf 1335431) (lf 60480119504944) (lf 1335431) (lf 1335431)) (node (lf 1026913085091496068) (lf 15704342545) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1135012671898730668) (lf 1777753)) (node (node (lf 1433735) (lf 3162371) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 128655746220096) (lf 102816082665643) (lf 102816082665643)) (lf 141300197695665) (lf 1826911)) (node (node (lf 7896026205551422750854) (lf 3350935) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737416605737) (lf 48933703852103) (lf 15906709733)) (node (node (lf 2080595991) (lf 15704342533) (lf 2080595991) (lf 2080595991)) (lf 8120639529) (lf 6375989319) (lf 130857723322570))) (node (node (node (lf 73735) (lf 16711884985) (lf 73735) (lf 73735)) (node (lf 100616656707747) (lf 15302066200) (lf 100616656707747) (lf 100616656707747)) (lf 69823216705591) (lf 66526963769417)) (node (node (lf 1543675923) (lf 3260685) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 126458199326806) (lf 3020251173) (lf 3020251173)) (lf 13356277955) (lf 123710025162959)) (node (node (lf 7969714099905612644488) (lf 3342673) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959873587) (lf 128107668971721) (lf 495453140528185382)) (node (node (lf 8191210140627843104918) (lf 12214255623) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614182553) (lf 5436465225) (lf 130307900350637))) (node (node (node (lf 7379454313395251101828) (lf 141304224522429) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786647049) (lf 136350717116456) (lf 26940786647049) (lf 26940786647049)) (lf 140200686117039) (lf 1117015867454570648)) (node (node (lf 172051) (lf 3277083) (lf 172051) (lf 172051)) (node (lf 12684992677) (lf 138553498501216) (lf 12684992677) (lf 12684992677)) (lf 1026932878448541828) (lf 9371954918370892693662)) (node (node (lf 102815008776339) (lf 3187075) (lf 102815008776339) (lf 102815008776339)) (lf 1499191) (lf 129206509461699) (lf 66527500754985)) (node (node (lf 106113677893785) (lf 15435874311) (lf 106113677893785) (lf 106113677893785)) (lf 105015911211163) (lf 680003) (lf 7449927759))) (node (node (node (lf 1679517) (lf 140754602934462) (lf 1679517) (lf 1679517)) (node (lf 128105521225897) (lf 109963645616186) (lf 128105521225897) (lf 128105521225897)) (lf 35738356162593) (lf 6510321693)) (node (node (lf 47832447049751) (lf 3244331) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702699) (lf 139654889193596) (lf 11879702699) (lf 11879702699)) (lf 127007083520195) (lf 123710025113761)) (node (node (lf 10805813403) (lf 12482723845) (lf 10805813403) (lf 10805813403)) (lf 855785096552431766) (lf 14027432139) (lf 1117020816129425576)) (node (node (lf 6644129827) (lf 12482723857) (lf 6644129827) (lf 6644129827)) (lf 4362575917) (lf 52232641470487) (lf 140203773452495))))) (node (node (node (node (node (lf 548869) (lf 1144045712696787118) (lf 548869) (lf 548869)) (node (lf 93469629776035) (lf 13422960712) (lf 93469629776035) (lf 93469629776035)) (lf 8389107757) (lf 396364601467912214)) (node (node (lf 647185) (lf 141304359002305) (lf 647185) (lf 647185)) (node (lf 8560118005452542083208) (lf 126456320278586) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 292768064398032928) (lf 12839492374438441746460)) (node (node (lf 100615582834835) (lf 3244337) (lf 100615582834835) (lf 100615582834835)) (lf 12819226795) (lf 127007486173379) (lf 8302034753247350751392)) (node (node (lf 12684894365) (lf 13422862408) (lf 12684894365) (lf 12684894365)) (lf 3825655833) (lf 14832771277) (lf 61030211084331))) (node (node (node (lf 873787397950718084) (lf 6577340466) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56627600613411) (lf 16912621692) (lf 56627600613411) (lf 56627600613411)) (lf 35738356244535) (lf 53332287348809)) (node (node (lf 927837191354318982) (lf 3252619) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 14631370824) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595480224) (lf 69825498701855)) (node (node (lf 3246879172297385738248) (lf 3342661) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 97318524526761) (lf 3837319128084159971336) (lf 15906676933)) (node (node (lf 6375858207) (lf 16912523388) (lf 6375858207) (lf 6375858207)) (lf 66524279021593) (lf 14966989007) (lf 1941613))) (node (node (node (lf 1237127) (lf 68726792364093) (lf 1237127) (lf 1237127)) (node (lf 100617059360931) (lf 139648178307096) (lf 100617059360931) (lf 100617059360931)) (lf 96111964126363120197550110) (lf 136904298930391)) (node (node (lf 5570224147) (lf 3244303) (lf 5570224147) (lf 5570224147)) (node (lf 7315267629) (lf 15034171488) (lf 7315267629) (lf 7315267629)) (lf 4899512387) (lf 122610245099727)) (node (node (lf 1269787) (lf 3277151) (lf 1269787) (lf 1269787)) (lf 3825623061) (lf 8560262142083443753096) (lf 130857454854342)) (node (node (lf 35736342732825) (lf 12886007872) (lf 35736342732825) (lf 35736342732825)) (lf 34638710399019) (lf 6510223433) (lf 1135037413930598604))) (node (node (node (lf 368645) (lf 69826438225983) (lf 368645) (lf 368645)) (node (lf 3837174995301750325256) (lf 109963377180726) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 140200551866543) (lf 121510733373595)) (node (node (lf 86321931657363) (lf 3178789) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719403) (lf 16913301628) (lf 3288719403) (lf 3288719403)) (lf 47834058006599) (lf 53332690018385)) (node (node (lf 981871590655615122) (lf 1106053) (lf 981871590655615122) (lf 981871590655615122)) (lf 279253966913945622) (lf 1053962173398221003) (lf 136904835916005)) (node (node (lf 8264866511433774596240) (lf 16644104312) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 104466155389082) (lf 6241804309) (lf 61030076833871)))) (node (node (node (node (lf 548883) (lf 7449944113) (lf 548883) (lf 548883)) (node (lf 3020234789) (lf 1786001) (lf 3020234789) (lf 3020234789)) (lf 106115557187741) (lf 122610110881943)) (node (node (lf 647199) (lf 141304224555201) (lf 647199) (lf 647199)) (node (lf 32438613270563) (lf 139650460008506) (lf 32438613270563) (lf 32438613270563)) (lf 141300197744825) (lf 139103053766861)) (node (node (lf 118209782161559) (lf 3195197) (lf 118209782161559) (lf 118209782161559)) (lf 16040583343) (lf 8486430125394151096454) (lf 9445746396616225063072)) (node (node (lf 14832607389) (lf 1785989) (lf 14832607389) (lf 14832607389)) (lf 66524816023607) (lf 15906611405) (lf 495455339820105770))) (node (node (node (lf 303109) (lf 16913465572) (lf 303109) (lf 303109)) (node (lf 56628003266595) (lf 100065759117336) (lf 56628003266595) (lf 56628003266595)) (lf 35738356211759) (lf 66526426882073)) (node (node (lf 401425) (lf 3350935) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 128656283091016) (lf 837765199746654370) (lf 837765199746654370)) (lf 4765294659) (lf 12913288357932668928030)) (node (node (lf 101715631349911) (lf 3293511) (lf 101715631349911) (lf 101715631349911)) (lf 797232803100295312) (lf 128107132035271) (lf 1892455)) (node (node (lf 14966595743) (lf 1187847) (lf 14966595743) (lf 14966595743)) (lf 136902151184567) (lf 16040714443) (lf 68726792478797))) (node (node (node (lf 40134926082057) (lf 68726725247036) (lf 40134926082057) (lf 40134926082057)) (node (lf 6715398561535624495238) (lf 109962437656616) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691405495) (lf 136903762043033)) (node (node (lf 10403094675) (lf 3162391) (lf 10403094675) (lf 10403094675)) (node (lf 11879686315) (lf 16644784248) (lf 11879686315) (lf 11879686315)) (lf 112713432342723) (lf 140202699612319)) (node (node (lf 1270046982769180699) (lf 3228003) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 4094107669) (lf 113813212455107) (lf 1071984270166769830)) (node (node (lf 87045020344130017658339344) (lf 14362402902) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 279256166205636650) (lf 123709085573321) (lf 1135037413527748780))) (node (node (node (lf 1286289) (lf 69826371108926) (lf 1286289) (lf 1286289)) (node (lf 128104447402149) (lf 15302311990) (lf 128104447402149) (lf 128104447402149)) (lf 7084410014100092207262) (lf 122060556427418)) (node (node (lf 30238247673875) (lf 3162407) (lf 30238247673875) (lf 30238247673875)) (node (lf 3154468903) (lf 138553901154406) (lf 3154468903) (lf 3154468903)) (lf 56630687883331) (lf 436900847076114464)) (node (node (lf 2214830101) (lf 1187973) (lf 2214830101) (lf 2214830101)) (lf 105015777091751) (lf 7315497035) (lf 136904835915945)) (node (node (lf 2617548835) (lf 17046757502) (lf 2617548835) (lf 2617548835)) (lf 35738222026781) (lf 50583441129540) (lf 69826438291535)))) (node (node (node (node (lf 1335429) (lf 60480388137040) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 1867921) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472877) (lf 118761685827734)) (node (node (lf 1433745) (lf 1157564759124213952) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833058) (lf 123158187999296) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115557105825) (lf 1008927827197264028)) (node (node (lf 118209782210711) (lf 3244351) (lf 118209782210711) (lf 118209782210711)) (lf 35737416622121) (lf 1646665) (lf 7181459523)) (node (node (lf 2214846487) (lf 1867909) (lf 2214846487) (lf 2214846487)) (lf 4362543129) (lf 6376005711) (lf 131407546245323))) (node (node (node (lf 1351813) (lf 17249018041) (lf 1351813) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 117657945423896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823350956063) (lf 8120901705)) (node (node (lf 1450129) (lf 3178765) (lf 1450129) (lf 1450129)) (node (lf 1053944579064422562) (lf 14631485526) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5570617411) (lf 123710025195727)) (node (node (lf 119309428007063) (lf 3342667) (lf 119309428007063) (lf 119309428007063)) (lf 483379) (lf 128107132035269) (lf 495453140528414790)) (node (node (lf 12819095703) (lf 10201653272) (lf 12819095703) (lf 12819095703)) (lf 106115288604825) (lf 8781650092566125297862) (lf 13429788191944845393964))) (node (node (node (lf 110512261243017) (lf 17249050845) (lf 110512261243017) (lf 110512261243017)) (node (lf 1384489) (lf 15302197288) (lf 1384489) (lf 1384489)) (lf 106115691372719) (lf 136903761928345)) (node (node (lf 1677893651) (lf 3162395) (lf 1677893651) (lf 1677893651)) (node (lf 11879686309) (lf 126458870415456) (lf 11879686309) (lf 11879686309)) (lf 918844288368394372) (lf 8265145767599913156766)) (node (node (lf 102814874558611) (lf 3342701) (lf 102814874558611) (lf 102814874558611)) (lf 30789681315860) (lf 129206375243971) (lf 7047274569)) (node (node (lf 106113677910169) (lf 15033491552) (lf 106113677910169) (lf 106113677910169)) (lf 279255615845777434) (lf 1008921229322158224) (lf 7449960527))) (node (node (node (lf 1417349) (lf 140203773386943) (lf 1417349) (lf 1417349)) (node (lf 128104447402121) (lf 138550679928886) (lf 128104447402121) (lf 128104447402121)) (lf 1581121) (lf 1810525)) (node (node (lf 47832447000599) (lf 3326247) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449468967) (lf 139653681234026) (lf 7449468967) (lf 7449468967)) (lf 98531217821735768159698950) (lf 141302345490653)) (node (node (lf 6241361941) (lf 11275378728) (lf 6241361941) (lf 6241361941)) (lf 104465954168998) (lf 6241755205) (lf 128108474212521)) (node (node (lf 2886000675) (lf 11275477032) (lf 2886000675) (lf 2886000675)) (lf 8389107771) (lf 1761367) (lf 131407411994799)))) (node (node (node (node (lf 1597575) (lf 59380607877168) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 15704662122) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1135012671898730652) (lf 6510288983)) (node (node (lf 1695879) (lf 3187075) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 136352327729216) (lf 129204361732267) (lf 129204361732267)) (lf 141300197695649) (lf 53332690001999)) (node (node (lf 1253401) (lf 3178821) (lf 1253401) (lf 1253401)) (lf 3288703017) (lf 44535120453641) (lf 130307766132933)) (node (node (lf 4228112411) (lf 15704563818) (lf 4228112411) (lf 4228112411)) (lf 8120639513) (lf 7449731143) (lf 130857723322538))) (node (node (node (lf 188423) (lf 141303956185305) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 126454038577176) (lf 127004935774371) (lf 127004935774371)) (lf 69823216705583) (lf 53332287234073)) (node (node (lf 1812111379) (lf 3293453) (lf 1812111379) (lf 1812111379)) (node (lf 4094009387) (lf 128657222615126) (lf 4094009387) (lf 4094009387)) (lf 13624713411) (lf 140202833862871)) (node (node (lf 7969822190145161576596) (lf 3195229) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3691405347) (lf 7969930299079227113608) (lf 131407277777095)) (node (node (lf 1318945) (lf 12214919222) (lf 1318945) (lf 1318945)) (lf 1116998273120780456) (lf 6510223439) (lf 139104127639757))) (node (node (node (lf 237585) (lf 16980484317) (lf 237585) (lf 237585)) (node (lf 57727649128485) (lf 138549740404776) (lf 57727649128485) (lf 57727649128485)) (lf 140200686117023) (lf 1117012018962432152)) (node (node (lf 1946361877) (lf 3178785) (lf 1946361877) (lf 1946361877)) (node (lf 15906218149) (lf 139653010145376) (lf 15906218149) (lf 15906218149)) (lf 1026932878649892996) (lf 1843297)) (node (node (lf 120407194820755) (lf 3219847) (lf 120407194820755) (lf 120407194820755)) (lf 34638307680295) (lf 129207314800843) (lf 8121032777)) (node (node (lf 123705863938201) (lf 15436144742) (lf 123705863938201) (lf 123705863938201)) (lf 104466222637226) (lf 679955) (lf 7449927727))) (node (node (node (lf 1679533) (lf 1153061708313116862) (lf 1679533) (lf 1679533)) (node (lf 128104984289417) (lf 117660227125306) (lf 128104984289417) (lf 128104984289417)) (lf 35738221944865) (lf 68725987057741)) (node (node (lf 84022336846697872777953286) (lf 3260715) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11879702695) (lf 118211393167559) (lf 123709890961617)) (node (node (lf 10537361557) (lf 12483338298) (lf 10537361557) (lf 10537361557)) (lf 104465886920854) (lf 13758980293) (lf 1049465172316979368)) (node (node (lf 3615787041520735256611) (lf 12483436602) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 4362575901) (lf 47834326425623) (lf 140203773452463))))) (node (node (node (node (node (lf 155655) (lf 1144045712428351662) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 14362001425) (lf 1351717) (lf 1351717)) (lf 8389107741) (lf 423386749323493398)) (node (node (lf 385031) (lf 141304358969569) (lf 385031) (lf 385031)) (node (lf 8560118009301034123400) (lf 128655343566906) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 292766964886405152) (lf 123709890977997)) (node (node (lf 118207768879251) (lf 3309873) (lf 118207768879251) (lf 118207768879251)) (lf 16040452267) (lf 127008023044291) (lf 9445746397716005191840)) (node (node (lf 14832378013) (lf 14362001413) (lf 14832378013) (lf 14832378013)) (lf 8120639543) (lf 15906513101) (lf 59930565173291))) (node (node (node (lf 1089541) (lf 2072825) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 17046683665) (lf 30239724216359) (lf 30239724216359)) (lf 35738356244527) (lf 66526963769431)) (node (node (lf 1187857) (lf 3260675) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 123158724870216) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933327044768) (lf 69825364418639)) (node (node (lf 3246879176145877778440) (lf 3162439) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 106114751783085) (lf 3837319128084159954952) (lf 15906676901)) (node (node (lf 10805829787) (lf 17046683653) (lf 10805829787) (lf 10805829787)) (lf 94300641436780481776779288) (lf 16040730831) (lf 8389501035))) (node (node (node (lf 1368199) (lf 8389492828) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 100066832859176) (lf 127005338427555) (lf 127005338427555)) (lf 96114251527134608856825886) (lf 123709622509721)) (node (node (lf 5570256915) (lf 3260687) (lf 5570256915) (lf 5570256915)) (node (lf 4094009381) (lf 1867994) (lf 4094009381) (lf 4094009381)) (lf 5167947843) (lf 140202699612375)) (node (node (lf 32437539397651) (lf 3318163) (lf 32437539397651) (lf 32437539397651)) (lf 4094058533) (lf 1663051) (lf 130857454854310)) (node (node (lf 53328528777241) (lf 13422362631) (lf 53328528777241) (lf 53328528777241)) (lf 34638710399003) (lf 101553310987325458780586000) (lf 1135037413930598572))) (node (node (node (lf 368669) (lf 8523726942) (lf 368669) (lf 368669)) (node (lf 3837174995301750308872) (lf 117659958689846) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 140200551866527) (lf 122610245001371)) (node (node (lf 85771907383428) (lf 3195173) (lf 85771907383428) (lf 85771907383428)) (node (lf 3288719399) (lf 17047519358) (lf 3288719399) (lf 3288719399)) (lf 56630151028807) (lf 53332689952801)) (node (node (lf 1286173) (lf 139269) (lf 1286173) (lf 1286173)) (lf 252231819058266134) (lf 1679437) (lf 128108608659657)) (node (node (lf 8265006124671624773776) (lf 16912449543) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1548349) (lf 5570600981) (lf 61030076833839)))) (node (node (node (node (lf 548899) (lf 7449747505) (lf 548899) (lf 548899)) (node (lf 10773096719422698307588) (lf 15033171985) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 139101174472891) (lf 122609976533143)) (node (node (lf 647215) (lf 141303956119745) (lf 647215) (lf 647215)) (node (lf 58827831877675) (lf 109964048269376) (lf 58827831877675) (lf 58827831877675)) (lf 141300197744817) (lf 139103053766813)) (node (node (lf 100615985488019) (lf 3277117) (lf 100615985488019) (lf 100615985488019)) (lf 8781505959783715651750) (lf 8486466154191170060422) (lf 7181492323)) (node (node (lf 8117414157133615939732) (lf 15033171973) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279136297) (lf 8707854109071898132676) (lf 495455339819909162))) (node (node (node (lf 565253) (lf 2039929) (lf 565253) (lf 565253)) (node (lf 56628540137507) (lf 102264782405656) (lf 56628540137507) (lf 56628540137507)) (lf 35738356211743) (lf 6510288969)) (node (node (lf 663569) (lf 3178761) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 136352864600136) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033730115) (lf 105785658228184424395685918)) (node (node (lf 119307817394327) (lf 3342663) (lf 119307817394327) (lf 119307817394327)) (lf 864788446912544912) (lf 114912455614601) (lf 61029808365639)) (node (node (lf 10671579287) (lf 1105937) (lf 10671579287) (lf 10671579287)) (lf 101717107875993) (lf 14966972615) (lf 68726792478765))) (node (node (node (lf 79790579942186610048679940) (lf 68726725247036) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486285992611741450374) (lf 117659019165736) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691405487) (lf 136904298930377)) (node (node (lf 10403111059) (lf 3211543) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 16913219708) (lf 11611234469) (lf 11611234469)) (lf 125907571876035) (lf 140202699579599)) (node (node (lf 1270046982769172498) (lf 3309923) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 4093943829) (lf 120410416455883) (lf 130857387475110)) (node (node (lf 87046200935750735069642768) (lf 1785863) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 279256166205636634) (lf 123709085556937) (lf 1957999))) (node (node (node (lf 1417361) (lf 141304358887647) (lf 1417361) (lf 1417361)) (node (lf 97318121824393) (lf 126456051843126) (lf 97318121824393) (lf 97318121824393)) (lf 9371810785588751483038) (lf 999920078253801626)) (node (node (lf 47830433718291) (lf 3211559) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228243499) (lf 139653412798566) (lf 4228243499) (lf 4228243499)) (lf 56630687948871) (lf 436900846807679008)) (node (node (lf 4093911069) (lf 10200743941) (lf 4093911069) (lf 4093911069)) (lf 105015777091735) (lf 5436448837) (lf 128108608430249)) (node (node (lf 2885984291) (lf 10200743953) (lf 2885984291) (lf 2885984291)) (lf 68723839311931) (lf 50583441129492) (lf 69826438291503)))) (node (node (node (node (lf 1597573) (lf 60480388137008) (lf 1597573) (lf 1597573)) (node (lf 125905692598437) (lf 15435874321) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472861) (lf 999917878962077846)) (node (node (lf 1695889) (lf 1157564758855778496) (lf 1695889) (lf 1695889)) (node (lf 10994736874783114616866) (lf 15302393920) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197728433) (lf 1135028616763637916)) (node (node (lf 6715326495144419672198) (lf 3277119) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3288719401) (lf 44535120453701) (lf 7181459491)) (node (node (lf 4228128799) (lf 15435874309) (lf 4228128799) (lf 4228128799)) (lf 8120705081) (lf 7449747535) (lf 130307900137643))) (node (node (node (lf 1613957) (lf 16712016089) (lf 1613957) (lf 1613957)) (node (lf 88859811120685952352403462) (lf 14630977560) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 34638576148527) (lf 5973286937)) (node (node (lf 1712273) (lf 3195149) (lf 1712273) (lf 1712273)) (node (lf 1417261) (lf 123159664394326) (lf 1417261) (lf 1417261)) (lf 6644359235) (lf 140202833862875)) (node (node (lf 119309428007061) (lf 3178833) (lf 119309428007061) (lf 119309428007061)) (lf 417827) (lf 128107668906181) (lf 495453140528414758)) (node (node (lf 14966579351) (lf 11274616839) (lf 14966579351) (lf 14966579351)) (lf 136902151184553) (lf 1712209) (lf 139104127639781))) (node (node (node (lf 6198790635083801870468) (lf 17249050813) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663461) (lf 126455112319016) (lf 26940786663461) (lf 26940786663461)) (lf 106115691372703) (lf 1117015867454570696)) (node (node (lf 1677893651) (lf 3195163) (lf 1677893651) (lf 1677893651)) (node (lf 12685025453) (lf 128657893703776) (lf 12685025453) (lf 12685025453)) (lf 8412634141899923931268) (lf 9371954918371161194654)) (node (node (lf 120407060603027) (lf 3285391) (lf 120407060603027) (lf 120407060603027)) (lf 32988704571412) (lf 129207314784459) (lf 7047274537)) (node (node (lf 123705863954585) (lf 1867783) (lf 123705863954585) (lf 123705863954585)) (lf 105016045559963) (lf 1008921229187940496) (lf 7449960495))) (node (node (node (lf 1679493) (lf 140754603065566) (lf 1679493) (lf 1679493)) (node (lf 101716168319113) (lf 139650191573046) (lf 101716168319113) (lf 101716168319113)) (lf 35738356260913) (lf 6510321741)) (node (node (lf 47830836371475) (lf 3162411) (lf 47830836371475) (lf 47830836371475)) (node (lf 7449600047) (lf 138555109113976) (lf 7449600047) (lf 7449600047)) (lf 113812943986883) (lf 141302345490649)) (node (node (lf 6241624093) (lf 12214255621) (lf 6241624093) (lf 6241624093)) (lf 104465954168982) (lf 7315497029) (lf 136904835670185)) (node (node (lf 3422871587) (lf 12214255633) (lf 3422871587) (lf 3422871587)) (lf 68723570860077) (lf 52232775720983) (lf 140203773485263)))) (node (node (node (node (lf 1335443) (lf 811091) (lf 1335443) (lf 1335443)) (node (lf 1026915284316102788) (lf 16643981329) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1135011022429847708) (lf 5973401673)) (node (node (lf 1433759) (lf 3195139) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 138551351017536) (lf 102815948431523) (lf 102815948431523)) (lf 7121298999747529801888) (lf 69825498701911)) (node (node (lf 18143619768341) (lf 3195205) (lf 18143619768341) (lf 18143619768341)) (lf 4362477613) (lf 44535120437257) (lf 15638241477)) (node (node (lf 6375596059) (lf 16643981317) (lf 6375596059) (lf 6375596059)) (lf 35737953443865) (lf 7449862223) (lf 1071986469458493610))) (node (node (node (lf 319495) (lf 141303956185273) (lf 319495) (lf 319495)) (node (lf 100617059377319) (lf 128653061865496) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705567) (lf 66526963769369)) (node (node (lf 3422724115) (lf 3326221) (lf 3422724115) (lf 3422724115)) (node (lf 7315234859) (lf 136353804124246) (lf 7315234859) (lf 7315234859)) (lf 13624729795) (lf 123710025162911)) (node (node (lf 7969822186296669536392) (lf 3277149) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3691405331) (lf 8560226109437932765320) (lf 131407277777063)) (node (node (lf 35736342749209) (lf 12482723847) (lf 35736342749209) (lf 35736342749209)) (lf 1116994424628641944) (lf 53331750395977) (lf 139104127639725))) (node (node (node (lf 368657) (lf 16980353213) (lf 368657) (lf 368657)) (node (lf 2066251531580122365960) (lf 139649252048936) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 105015911309487) (lf 1117015867454455960)) (node (node (lf 1946361877) (lf 3211553) (lf 1946361877) (lf 1946361877)) (node (lf 15906349229) (lf 15436906598) (lf 15906349229) (lf 15906349229)) (lf 1630279) (lf 53332690051161)) (node (node (lf 120409073901723) (lf 57349) (lf 120409073901723) (lf 120409073901723)) (lf 30239992635415) (lf 129207314768067) (lf 8121032745)) (node (node (lf 123708011454621) (lf 15704342535) (lf 123708011454621) (lf 123708011454621)) (lf 104466222637210) (lf 5839151171) (lf 8523735119))) (node (node (node (lf 918828892453732484) (lf 140203706269886) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6789194545579406164104) (lf 14631256122) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 292768064666533936) (lf 68725987057693)) (node (node (lf 84023517438318590189256710) (lf 3309867) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12819243183) (lf 127007486189767) (lf 141302345474265)) (node (node (lf 12684861595) (lf 12885426181) (lf 12684861595) (lf 12684861595)) (lf 1515577) (lf 14832738507) (lf 1117020816129196200)) (node (node (lf 11208532131) (lf 12885426193) (lf 11208532131) (lf 11208532131)) (lf 8389140541) (lf 52232641372183) (lf 1144045712696983758))))) (node (node (node (node (node (lf 286727) (lf 7449976913) (lf 286727) (lf 286727)) (node (lf 2751766563) (lf 14362484822) (lf 2751766563) (lf 2751766563)) (lf 95509714830349899919622172) (lf 423386199232135190)) (node (node (lf 647175) (lf 141304358969537) (lf 647175) (lf 647175)) (node (lf 8560118009301034107016) (lf 136351925076026) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197744829) (lf 139103322218715)) (node (node (lf 100615985504407) (lf 3211577) (lf 100615985504407) (lf 100615985504407)) (lf 12819226791) (lf 127008023109831) (lf 9445746397716005126304)) (node (node (lf 12684861589) (lf 14362386518) (lf 12684861589) (lf 12684861589)) (lf 35737953558569) (lf 14832738501) (lf 61030076801067))) (node (node (node (lf 73733) (lf 2040037) (lf 73733) (lf 73733)) (node (lf 56628003282983) (lf 17046839422) (lf 56628003282983) (lf 56628003282983)) (lf 35738356244511) (lf 66526426882121)) (node (node (lf 139273) (lf 3285391) (lf 139273) (lf 139273)) (node (lf 129205167055019) (lf 15302459464) (lf 129205167055019) (lf 129205167055019)) (lf 9445602263833815416992) (lf 69825364418591)) (node (node (lf 3246879176145877762056) (lf 3211591) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 106114751783081) (lf 119310502125765) (lf 15369543845)) (node (node (lf 10805829783) (lf 17046741118) (lf 10805829783) (lf 10805829783)) (lf 106115288719529) (lf 13893198023) (lf 7315742797))) (node (node (node (lf 1630343) (lf 8389492796) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 102265856147496) (lf 127005875298467) (lf 127005875298467)) (lf 96114251527134608588390430) (lf 136903762043081)) (node (node (lf 3025491222364862709779) (lf 3293455) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 7315234853) (lf 15436824678) (lf 7315234853) (lf 7315234853)) (lf 5167980613) (lf 122610245099679)) (node (node (lf 32437673615379) (lf 3342687) (lf 32437673615379) (lf 32437673615379)) (lf 4094058517) (lf 1486230763086635074) (lf 1071984270166769830)) (node (node (lf 53330676293661) (lf 13422878792) (lf 53330676293661) (lf 53330676293661)) (lf 33539064487979) (lf 114912858317001) (lf 1067481769849749676))) (node (node (node (lf 630829) (lf 8523726910) (lf 630829) (lf 630829)) (node (lf 97318121824421) (lf 14631223350) (lf 97318121824421) (lf 97318121824421)) (lf 140200551833775) (lf 122060556427466)) (node (node (lf 85772108734596) (lf 3227941) (lf 85772108734596) (lf 85772108734596)) (node (lf 4228259887) (lf 128658296356966) (lf 4228259887) (lf 4228259887)) (lf 56630687899719) (lf 436900847076180048)) (node (node (lf 2214830107) (lf 1187845) (lf 2214830107) (lf 2214830107)) (lf 279253966913847318) (lf 5167996997) (lf 128108608659625)) (node (node (lf 8265006124671624741008) (lf 16912539772) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 4362575931) (lf 6241853461) (lf 69826438324303)))) (node (node (node (node (lf 9518817198302440767492) (lf 7315726417) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552483) (lf 15033573472) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021037) (lf 122060287959238)) (node (node (lf 9961593105864873607174) (lf 1157564759124410592) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831894059) (lf 117660629778496) (lf 58827831894059) (lf 58827831894059)) (lf 141300197744801) (lf 139103322218701)) (node (node (lf 118208171532435) (lf 3162431) (lf 118208171532435) (lf 118208171532435)) (lf 1450033) (lf 8486466157489772093574) (lf 6913024067)) (node (node (lf 1302559) (lf 15033475168) (lf 1302559) (lf 1302559)) (lf 66524279136281) (lf 1695823) (lf 486447590205374506))) (node (node (node (lf 1122437) (lf 17249018089) (lf 1122437) (lf 1122437)) (node (lf 56628540203047) (lf 105563317338136) (lf 56628540203047) (lf 56628540203047)) (lf 69823350956087) (lf 8120967257)) (node (node (lf 1187977) (lf 3211529) (lf 1187977) (lf 1187977)) (node (lf 1053944579064430763) (lf 138551887888456) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5570601027) (lf 12913288357382309134366)) (node (node (lf 101715094462601) (lf 3162443) (lf 101715094462601) (lf 101715094462601)) (lf 864788446912512144) (lf 128107668906183) (lf 56631493189671)) (node (node (lf 12819095707) (lf 1187975) (lf 12819095707) (lf 12819095707)) (lf 136901614297257) (lf 16040714439) (lf 8389501005))) (node (node (node (lf 79791760533807327459983364) (lf 68726725247036) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707362447494) (lf 14631108648) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691405471) (lf 123709622395033)) (node (node (lf 84672462880915) (lf 3227927) (lf 84672462880915) (lf 84672462880915)) (node (lf 12684992683) (lf 17047437438) (lf 12684992683) (lf 12684992683)) (lf 125907840311491) (lf 140202699579551)) (node (node (lf 102815008792731) (lf 3195245) (lf 102815008792731) (lf 102815008792731)) (lf 32989107339300) (lf 129206509478091) (lf 1908841)) (node (node (lf 87046201075363972919820304) (lf 1785991) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 279256166205571098) (lf 941365585509941392) (lf 7449960551))) (node (node (node (lf 1679505) (lf 141304358887615) (lf 1679505) (lf 1679505)) (node (lf 128104984289447) (lf 128655075131446) (lf 128104984289447) (lf 128104984289447)) (lf 9371810785588483047582) (lf 120960977551514)) (node (node (lf 30238650343447) (lf 3227943) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449468971) (lf 136355146301546) (lf 7449468971) (lf 7449468971)) (lf 98530627489893313900199942) (lf 436899747296051232)) (node (node (lf 6241394717) (lf 10201636888) (lf 6241394717) (lf 6241394717)) (lf 101717107859607) (lf 6241787981) (lf 136904835899593)) (node (node (lf 3422855203) (lf 10201735192) (lf 3422855203) (lf 3422855203)) (lf 4094124077) (lf 48384015106068) (lf 140203773485287)))) (node (node (node (node (lf 1204359) (lf 60480387940400) (lf 1204359) (lf 1204359)) (node (lf 774711505958748292) (lf 15436226662) (lf 774711505958748292) (lf 774711505958748292)) (lf 864795044787617948) (lf 122060220711062)) (node (node (lf 1302663) (lf 1157563659344150720) (lf 1302663) (lf 1302663)) (node (lf 10994736881380318609451) (lf 126456722931776) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 141300197728417) (lf 1135030266232406172)) (node (node (lf 7895918115861830975622) (lf 3309887) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4362477615) (lf 40136939708425) (lf 13060772241828601151522)) (node (node (lf 6375612447) (lf 15436128358) (lf 6375612447) (lf 6375612447)) (lf 3825541145) (lf 6375989323) (lf 131407411765419))) (node (node (node (lf 1105927) (lf 16712016057) (lf 1105927) (lf 1105927)) (node (lf 96218610196643) (lf 123155503644696) (lf 96218610196643) (lf 96218610196643)) (lf 34638576148511) (lf 8120901657)) (node (node (lf 1204243) (lf 3244301) (lf 1204243) (lf 1204243)) (node (lf 3288703019) (lf 15302574166) (lf 3288703019) (lf 3288703019)) (lf 3615931174303144902723) (lf 123710025195679)) (node (node (lf 6789122479188201341064) (lf 3211601) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 417811) (lf 128106595131529) (lf 468430992672604198)) (node (node (lf 14966841503) (lf 11275395112) (lf 14966841503) (lf 14966841503)) (lf 136902151184537) (lf 53331750412361) (lf 130307900350669))) (node (node (node (lf 7379382255801213173892) (lf 141304224653533) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663433) (lf 128654135607336) (lf 26940786663433) (lf 26940786663433)) (lf 140200686117047) (lf 1008925627905540248)) (node (node (lf 1946329107) (lf 3244315) (lf 1946329107) (lf 1946329107)) (node (lf 15906250925) (lf 136354475212896) (lf 15906250925) (lf 15906250925)) (lf 1026930679425286276) (lf 9371954918371161129118)) (node (node (lf 120409073885339) (lf 3252619) (lf 120409073885339) (lf 120409073885339)) (lf 32989107224596) (lf 120410416439491) (lf 66527500755017)) (node (node (lf 123708011454623) (lf 1867911) (lf 123708011454623) (lf 123708011454623)) (lf 103916399583387) (lf 712787) (lf 8523735143))) (node (node (node (lf 1417373) (lf 140754603065534) (lf 1417373) (lf 1417373)) (node (lf 128105521160357) (lf 105565599039546) (lf 128105521160357) (lf 128105521160357)) (lf 35738356260897) (lf 8389402717)) (node (node (lf 47832446984211) (lf 3195179) (lf 47832446984211) (lf 47832446984211)) (node (lf 4058562945784431853606) (lf 139654620758136) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 118210990497987) (lf 141302345490641)) (node (node (lf 3394471143134332141588) (lf 12214902838) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 101167352037526) (lf 7315628109) (lf 1117020816129425608)) (node (node (lf 6644097059) (lf 12215001142) (lf 6644097059) (lf 6644097059)) (lf 68723570860061) (lf 52232641470535) (lf 140203773485231)))) (node (node (node (node (lf 1597587) (lf 811059) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 16644186232) (lf 1368103) (lf 1368103)) (lf 1135012671898615964) (lf 8120901719)) (node (node (lf 1695903) (lf 3219847) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 139650862661696) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933595545776) (lf 53332690001951)) (node (node (lf 18143619768329) (lf 3227973) (lf 18143619768329) (lf 18143619768329)) (lf 4362477609) (lf 3837319128084159971396) (lf 15638241445)) (node (node (lf 4228112407) (lf 16644087928) (lf 4228112407) (lf 4228112407)) (lf 66524816023593) (lf 14027448523) (lf 129758144315562))) (node (node (node (lf 581639) (lf 1153058409375531192) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 136349643374616) (lf 127005338443943) (lf 127005338443943)) (lf 69823216672815) (lf 66526426767385)) (node (node (lf 1812127763) (lf 3162383) (lf 1812127763) (lf 1812127763)) (node (lf 3288703013) (lf 138552827412566) (lf 3288703013) (lf 3288703013)) (lf 111063963566275) (lf 140202833862863)) (node (node (lf 7969822190145161576584) (lf 3162463) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3959840803) (lf 8560262138234951729288) (lf 128108608413863)) (node (node (lf 53328528793625) (lf 12483354682) (lf 53328528793625) (lf 53328528793625)) (lf 1116998273120665752) (lf 5436448841) (lf 139104127590605))) (node (node (node (lf 630801) (lf 1153060608667254972) (lf 630801) (lf 630801)) (node (lf 3837174995301750325284) (lf 102266795671606) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 105015911309471) (lf 122610379350219)) (node (node (lf 204821) (lf 3244321) (lf 204821) (lf 204821)) (node (lf 8707709976289488486564) (lf 15705342058) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47833655337027) (lf 53332690051153)) (node (node (lf 120409073868947) (lf 1105925) (lf 120409073868947) (lf 120409073868947)) (lf 34638307581975) (lf 981897982156300482) (lf 7047028777)) (node (node (lf 123708011454617) (lf 15704580202) (lf 123708011454617) (lf 123708011454617)) (lf 855787295844155546) (lf 5839151123) (lf 8523735087))) (node (node (node (lf 253969) (lf 141304359002361) (lf 253969) (lf 253969)) (node (lf 8560118009301034123428) (lf 123157785346106) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 292768064666533920) (lf 8389369933)) (node (node (lf 84023517546408279781031942) (lf 3178801) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16040468655) (lf 127008023060679) (lf 141302345474209)) (node (node (lf 14832345243) (lf 12885991488) (lf 14832345243) (lf 14832345243)) (lf 4362543159) (lf 15906480331) (lf 1117020815994978472)) (node (node (lf 11476967587) (lf 12886089792) (lf 11476967587) (lf 11476967587)) (lf 68723839311917) (lf 423386749323591750) (lf 1144045712696983726))))))
set_option maxRecDepth 524288 in
private def p2314595 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x283c628c6771089310662886f51882286c51187a514360254049806f00da211c1f283fd07e6282c4ff89fb0cce22242b08a2700421f44156886708420f6a629ca270d6a282a598c89b1661314662080b501621c1c34c8a1b14161ad45138c4f8fa22192626c6b11415312e27385fe9883288c3398c40989327bc623c5d7188b037c2f64c438f462112620cc3d108930fe22b84a4987b1e9450d4c3b87fa212261cc0df06a124be4ac892e883712ec2bd84d88833106c03b8418986f0e9c61ac24105092e6e20a8b9a986709143a44c31874e0dca617c4ff155930b60ee86910e09309e43a887908b62daa60fc58709a530762c384d897e72a9c3af8a52974f02c405a8a07141e190c3844ba1872e2e660258126968f1a345a34b798a0212fa5bbc45710f12c361d981df027d00066068b0d12e20e64000498189fa1d0a000c00112fa2e5c4b68ba712ea0ea4613400196f230344c08001130a189c5df400197323034586897116f226043b0839f01d200b4015802704c209945bb852105ca13744c486170d321b144d2886910ca30140cf873100012e665bc89810c6630325bccb79130a2efc6068b790c3e26125bccc0d161a25c41cf8ba101d22e5c4b6864917e63032586c0e9183a0df4606838512ea2c344c08b99130a189c5bc4c1d974e25d45cb896d075a303458689811732261431380e916f12e665cb896d17321864322898d175e2fe64d0882913212e660748b99181a263458689810c722fe4074861309ba307c1c28c1c983f303458689810c722fe426e8c0d161a26040748ba7183b307c60e4b0d961a30ae4c28c29982e3032613c0e9174e25d45f48c23970e25e2586cb9712da014c60680e912ce257c3248bf9027e184c30884fb0356028c611897d161a30961c28ba69847259c0748b9712da19240298bf9027e04f40c08611035611cc5cc81e498432e9c4ba4bf986fa2fe260fc757183d307660e8974983f00b4013852096f32de460ecbab13292c364ba8453161a0de260dc7cd10c92fe65cb896d005600a41d68bf89833087c3a64c178c3e2efa60ac4dd0e99304e10f836096f300b4013875716f13046217886697e718bc5f94c0f843e0dda606cb811339302e34e8c0498131f5c4324c07805600a41ab4c05885e21a2601c08f08863006462895512292ffe10f87389217256c4854bfd8e1a2fee3a88bb189ce1cca5cbcb97176226741cd8ba1805600a41a98821174116562c98594927f256449f48c9864e1272455c08f11562322453c8c5114e250c354480d901a1bb25f8c3f307992f762e186ec97632ec45cb8bbe976326145cb80e917e22ec41be8bdd070625d25f8c985172e2ec45f84bf7904217ba5d8c643176226325f8c98501d200ac0148bf712fa2fc45fccba512e92ebe0168029175d2fde4c28b9701d22fcc01480270392049a5cbc62101d2261430c86110c622e5c4c64bf582be0f8a5f9cb9913192fc61d58bdc97df1fac4324bed8d4221aa5f5c4ff0c252fa6225837497cf09043a24be588c20f725f1c6cd17c31fe443a4bdf89fe1d0a5eec96712be1844309837706ea06dc2d68bdb860e028a5ecc6a10dda16562ca886497af19043084bd58d6218425e9c30507c52f4635d8878979f13fc30a4bcd87ca0f725e5c33906c1234e4ac88d2979321a42ce8866978f1b1433548d592b623525e2c69d10d12f0e2ff859b10c92f063ee8864977f00b40148bb8977b1d445ddc70d0e692ee62eb85ee976f0fb44244bb58d86156c3384bb3881a0f723e0c7c100f92ec60168029104a26845d7c6770be12eb634c8864975709041bb4ba98d3221a25d3c02b00522e96198835297471b1c30b4ba1805a00a42f74b9f875e0dda5cec55d0ce12e6e209807c973318445cbc6b113112e5626e861697271f5c4334b918ee626425c7c6c50c2d2e36272873297170bcc4334b8988420dea4aec2f110cd00064b2800112ba023c11a88c311df255c4774b8786662e16015802906a5227e047889f11812e0e27685ff0b3a1cca44fc89f11aa05225c0c82713212dfe27f874896fb00ac013826496f7230c494c95712512de6273852096ef00b401385210b2214925bac8d911f7255447d4b7386660fcc1a74b6b8b5e2daa5b8c7fb0b5e028a5b7c2a90f412db611d876b0e912dae18580a296d31574154802296cf1f3c5694b658afe19ba5b1c2290e692d862d5866696bf0a641ef4b5d81f203dc5adc22d045e2c5658a800e96b3053c1ee4b5790522b425aac4650d9e21f25a9c18b07b92d460af866a969f03cc1b14b4d84520d825a5c58b0f312d2643983dc968f1a2c03e4b4588c60f8a5a1c41116492d063cd87a105ba15fc03e4b3f860e080a59ec069039a22d44ad88dc9677230459cc069166f227c45a4b358f9e1cd2599c89b01b22cc644c800e965f15743cf4b2d81c22cae0078069113225644594b2990fe21d2593c2d107b52c963de87bb00f92c8e2ad8b218d92199a58fc43910cd2c761fe8846963713fc3074b1989ea2c5e2ab84be962b023c44e895b11812c4e460808e962303440674b0f89761e62586c23d014602bc05889ef075a04fa585c10b0c252c261208748960f298c3138a64960b0e141ca8a6096072b843a88adc95ff2bfc580c62f0c3e2ad257fcabd0c362b5a57ec161002201f257dc031019605ec0b0809100f9) (q (ReplayFast.packedGroup 6 0x1a4403e427584ee09d42a14d4d8b2217fa243c491090e0dca20bc07900f6105a6a5c5c30f9e1d4c3d288129a93186c6554d4788aa351608383749a871c344114d41950a0fb454c4d3f867234f6211836097b701145ed4d3b939e028a69cc46910f134de199833114bd34d64f180a2917f256445f4d3389761582698c87d10ea114444b4d2f811e03ec462895511a134b6210887c9a570ccc1a74d2981d2180a693c46106f5349618f881a9a3b19cc5db4cf1816a02bc26e84e719e12e9e33988449137226c50f8825174d346e18f8482974f288c44d8a1f0d2a19cc68d86db174e223468e4d238e1a1f845b14c198f9a3062690c331070a0d8a44dc89b140d347e21088669a3701ac0378696993f007c0668c9e98f3037c2f84b69874e129a44dcc6d11361a54035806f0ce6288c34b86fd0c8219144f78c79142e2da44f7882d016602c4048896b135e01bc4fb838f108a21243d183e51426345c269833101be30ec1a989ff040a129c39487670779345e00f8505022a185a669c7ef10e931e63398b6913ee0e3c05980b10662037c62d835113f60f941fe89ff094610842288b93144d2da605980b118b627ec4248c3b07ca27fc22584a29137282c34a867318da31e468b8a170c22042c4f7860f09ba04440748a2319a625ac4d7889b18b2316c50d89fb1a360aa45b480230ce213dc1ec8a030c7e037c4518123103a012c61d873713e627fc10f8c309a37288c451881d108a1ccc3d18d198f9a1e6a68bcc790d2a184408589ef022203a43078c6d144620b44b589af0ce613fc2828a03004618fc123889b18b2286c62d89fb0552080c41580df0422048c02589f298f331b451186950ce6345c63c8a170c1e14144fb838518b2286c07489f712d626bc42483e518b60cc44fd836308420f6c68a82a9020a008a63cc9f71a2e03a46368a2319a61a54339860f1a32289c1c28d1b0f9a21f42108c789a3713744fb87330e72207410f8229142627cc68d88a313dd346e05980af1a360ecc68ecc3b13fd346e142871f04f9346626e89f7016602c43eb88490e72219c58f83e50452108421789fb13e634544ff83b30939345e34a86109a2b02444d781151a2703341ee4d11903e1cca687c4210905343606f812099a71d6c6698a029997188c6654d0b84761d12684c7d70e65341e3e6886699a702d4057874f0ea2334c2a04d0589ba17fa681c4e70b86147a680c6330bd533fe214886699fb1fbc6204cfb86be1ce267cc36316ba0d82461c8c3011d33de273860299eb220c5bb4cf3803e057c64f4cf18a76280a677c0e906c533ae67589f299db03a43004ceb986e285a674c3fd109d339e3d1884a909b0fcc4264ce5942e08a41b24ce3903e1cd2670c8050f31337e1f689fa99bb02c4057810b076204fa61fc0b30162220c61f4cdb8f9e3366386873299af170c31c86e6996f0cc41a7447788ee1ba2624c63d196d1bc6260853a8d2b01bc03586f10d2a1aec36286928d2b289c34a8c4900de01ac349865f0d32313c50d885b19ab306c3cc4cd389fe285a668c4ef16f72dec0474ccf81be0d4a666c62d1997170c3734c49989a1bc25a4c10b075204fa451c6371889226e05880af06fa0e6c4f786f3821604fa34ac6f100de01ac34b86b10d291bc604a80910de61bc436c46f380de01ac37986970d6a1a52379c091012a1bc436986610cbe281c5078c490d3219cc05980af012601b462088251052216c42e86550cb21e643cf811b0fde2d244fd82ab066600840f481ff04021bcc3bc827d075a27dc30d85d71356259c05286010bfe17ac65380b901f212ac070800f1132228444d88a311b6235c0a48ccb08e6072c3744ccb93ee27fc2118cc987ce0f32663c5d718951bce05a80af012a26bc037896b0a22136429e46f1940e19cc05880af0de21bcc65d8a1f0c3e33166538cc381a204e406f89ee998304fc4f74c49940e32ec50f861f0de619cc624861f016202bc09c80d1194d32fe3398c46997b18846234cbb904e284a65cc31f04c532de0e486e88de71a643798a0f140e186c65ac0e919611bce0748a070bae1a643798cb5143d1bce34c86f301d2281c2eb8cb713de18843004cb7816202bc035896b196e040c1d880e5028132de07480b1015e02444d789f702320cc400e80c9019a05041be83b9076e27cc4ff809300da0d941b18229084210bc2118a17144e27ec43b83e30fde0ab265ac61f0c0132ce30f8cb18bae1802657c0f30c0132b618f88149957175c2f54ca9884221a2653c5d70bd922ce0348547125e22ca652c2470e99328e1238748994315843334c9f8ac219c264ec7e10e65326e34e886499330ce41b14c9789ce1cda64ac7e10e69324e2ee8b3099231a643334c8f88460d8a646c5d90bb62caa645cc4d0e0d322612c8126990f0ce44114c8586620d92641c5170245320600788ed113b256c44e4b3b9676023a63fc0f30c0531f616282bf090931ee2e1881298f30cc41b14c778f221e2c2b5854698eb0704216848298e7036c1a84bb981be2ee2638c3e708fd31066368c4098df0e5419983e7069d31b64148a1298d70f6c4fd4c698bae1a742ff4c678eda1d0a632c24106f5318e459806898c302cc058837d070a127422589f69883286c5118c41141e317e33b8c5898bb0f944244c5b87e6212262cc7a51089315e22884a298ab) (ReplayFast.packedGroup 6 0x10a421c8a609ac721a470a8d629c43385470fcc4f14dd38765798aed1c371f3c3c44e198362058270bca77180a297a70ac43910d1384e2d888050dab027436c46d18daa027c3684e118136025c36c4e0f836a045a706c1b502312d9e5b38ad49c171d745704059815e0162704c7a515bd381e568863d1471381608883749b2b0fcc4234bb386560b5c165879a93d726bc312802293cf01e40b049e3808e01143a649df90461cdc2fd836493b71e644e387ca93af29c44d6820106e50b360ff82cc93a729ac1d88a38939f108c1c3847c9397157425f49c78f320b443d042cd859a085a4dfc33908460e1c5a649bb8c3a331a011c987004526de4bf89be936725dc4dd49a3934626da4d7c98f136526b64cf89ae932f269c4d6495f9336257a4adc98312b525664b7895892af265c4ab4955932625524a7c973129d25364bd894c9297262c4a549c388962eca051c96b014525264b58948928b25a44a24041805e010201bc961006d2466012891892c700cc6ca4059805e016202ac02f00a9015e0178056809f029c027404d814e0132028c0a700a1013e01c804e809b00e4026405180720142051c9630145006e00d80a2803300640514017802e028a011c9cb004526fe4e18022937726ec01149b793ce008a4d9c9d3004526be4f18022935b27ac011495f93be008a4adc9c7004525664d9802292af276c011495593ae008a4a7c9b7004525364df80229297273c0114949935e008a4a2c9ad0045026604c8022812f025c0114047808e008a022c045004501060208022806f00dc011491992be008a04dc09b0045010e021802280d32464034400f9232003a479c91911e5023e4a2808e9257251449548b992aa22e2454c955115122964aa88a49243255449048c592ae2312450c9571141239e4ab88e6919f255c46748b192ae22c238bc95b0e2d24ee4ad894e921f256c49d48f792b623da472c95b11c923d64ac890e91d7256447a48cb92b223aa463c95911951c5e4a48716918b252c38b48bd929a1c5a047c8c7011d22e6462808e80d322f403448b7916e01a2454c8b900d1003e454800e914b229400748a19142003a600c7d7180135763138d5c96bb00ec5ae4b5b807a2d6a68bc01b1a2d309e0238c26913300ac44c4bfd8f9e2ff26cdc3b91b3535460238d509b170ee46c54d478752351a616c88b18592dc60238b7081fb00ec07e41cb8152072a0e7c0a9039d073605481cc864302ac190420d8056083207fc03b01fd03ee01d80fa846700f41194231807a08c211ac03d046913be01f84ee89e700fc27944f1807e13c2264c02d0991171605685c4809f009c027404d804e0132028c02700a136561668d9499bb192c66e4c1f806a307a60ec0351839174e05a85d28a23011c2884509808e1422286c0470a19143e023850e8a17011c28544d7806a135a02cc04100b1175605a85d48ba302d42e845cf816a173a072c03101c90cae059832a865f02cc19741e1816207820f3c0b103cd0156020805480af010402b41e38162078a5b5c04716d504560218114822f010c08b424f808a093a125c04504950466021811889a700d426940e78062039a196c0b306590876019821c83cb02c40f24251808a0942126c0450499136601a84d889ab00d426a44db806a136a10dc033043508660198218842f00cc10b4d73816235ca6ccc0311b3134ce2bd8d32883700d420d4e038c86183a44cc70f0e22003c106889912b2238a700c62b195d37fe0e4839308fd37f60c586971bf701ec20f4df980a604fa6fbc5070e9937d62ad87989be7304c3a24df18ab6199a6f7c55b0fe21e626f6c55b0b6537ae1c18b4e9bd313fc30b4de78c82183a6f2c43f10cd378e02981409bc31e543374ddf82ba0f726e4c2890f1523060bc84a0916b37343f3808f1182256c45a8dc90f5a1eac0344ddd899a12fa6edc1b107b9376615083da9baf05cc42448bf917e023a6eac2d10559374e35a88789ba3139c6b64cd989ce33626e7c2c7069d373633e8dcb880a21226e4c847108a1014201867b00d1371e17a82f306c137162208dc38d4621a26e0c0db080a0d426dfc331070a36f620288491b7705cc1a848a7914e023a6dcc5a70f3122ee0348945117536de0c487029b6b1e944234db38cba18426d8c30f103536be10f8dad81d20d92633c4ff18cd227644e800e9b5719cc3334da98e7203a426e8614966f0c840348b371201247e4ab891e9b4f08fc3a44da585ce0b941b04da3854e0f6a6d0c2051afd367e1f283da9b3b1f5c64d491d92b624726cdc7750ca620fa6cbc7cd10c6365a6ccc0cb02f603926cbc60509ba1d1a6cac1ff0435364e02981369b2310344474d8f84020f6a6c6c4dd0e85362e0298653027d36263f7887c9b0f1f3443e4d858f9a1d0a6c1c22d0e221cd26c0c8471aff1e8c3944c018fb21f6c0478c01088935f63ba8647107d35ee3f088649af30aa41ed4d7789ee184a6bac6c510f935ce0d2817903c535b66b687329ae30f944234d6f8eea20fa6b6c81d0c051f161f183db02fa2d023e1c7c300f61f12492c959124935ae12083729ad309046184d67867210e41e64d65963e219c6b1c42914c13586123837a9abf01e403b87c69abb139c3024d5b81e618126acc67d109205b43744d578882355635388689aa703cc31486029aa3117c5b54d4f8d1e))) (q (q (ReplayFast.packedGroup 6 0x10ec21e8f3713a226345068ad71e730e6419983f318b6211c74e8d2b1d860d442bb820701b2178c63188b71142208c46988eb0e26052414a83d09e6f19dc62d4ef787523bda79acf311dbf1a8476f4f31917e3cc45894f3389ba147a06ec62f117e2c4c74f80dd1e4a17b206ec0dd01aa3cc663184c511393cbe27f874c84bb0974796cb5715b13cae6538eeb8ae617ba76dc7d115a9097674d8edb14b62be412e8eeb14813ca62148dfe9e4f3a7c6228f258bb2176c44e4eeb9dd63c7a791c30f09493c8645f8b13118622846318e9f09893bae06f8397134228844f283331d8639d41a982071dda3bac21e843b0fba3ba278dc2010555393e21e8e4e84bb296c12e839915ea0e045398391153a0df45118f1b157e2f142eb861b0d3a1084676837484bb296c12e8f1f95ea3c764138ae29e370edc325883f1e33351c08586110c260dd41bb86c30e7e114c00c824c84bb28844f2825d153a10a478aceed18dd097608d89a1144227942398f171a562684510862f1cea11cc4f2811b1e2e3c0c21d843d1d862f643508b131d3e22fc63188ad1dd210e453983a908420ccc1f28f151046127c0fb830f04ba17ac263804e9e2f39d476182071dda3bac21e843b10c62f6278ac5d7157e20742398e751d86046c4d08a2113ca0ccc7818421087a10e421d83c317b229cc35083a902163ba41bc821f03f53b6e76d8e9a9e27088c02782609db73b6c7864dff87ce37fa788c5d715813c3e54f842314e93c364148ae49db73b6c7624f0782162faa770c69d19613b6e76d837d104a0e041cc8391072e2a6c7838a71147e3b844344f0b9e12091c30b86c31d7d2fae3248bea9dc3287c4cf86990d3a3b8455e845308aa042c30b8b6b10ce0ddc7848ae9049a1f8400c820115de156c3d04f09848e141c75f4f07947e29c42108ee11dee0dd4074810b19622af277bce7715fd3b8634e8e7715793b6e41283331db611cc7628ef71dde18bc5c28ec31cea0d4c06f8ef31dea3c0c21e843b17b21a847834bd98c5e3b840e58bd89e070ccc317835301be036473a8ec3170a219c43486a30d423c0c783c8bf1626236c6318e9f1e0b072c2e086ee9e070ba417782f304ba0f4c12f81490ec2235c458804e85170a2c1e84f01828619aa77fc2e905e6097a77ece751df73a7c77cc7df16253bde23983330056081c1058eef0c5e3b0c7798ef51dd63bb4431843d08762f6477081cb01be3ba42ca8bef0fce1b9c33a8e97117622f641185ef096222f2774c62f1dd13bd641489d49ddb18bc43486a10d46219c761820700560ccc776820b040e00ac19986751d3e3a5c45d8b1310461fa43f682ef117a12c41e5834d0bdd3bce4148a109ddb3b8c77685d90bd63bc625888229ddb229445088d9118605247764eef90522b82776c2ef07a53bae3178ec310ca219c35186a108763ba645f88c31626318c74f84c51dc6228276dcedb1db916f63178e751d8625f44e089fd0666219c6b2843b117e230c58988db18c63a7c2628ee31142081c1a980df145e072c08586ef0c2216f43248a8c9dc7176c06c85ec898b176426285ea9db710a443383e71dc61a843518333105227545088eda9dcf0ccc1a880d913c22874726c3631b8e393407e4ee593da26c41e6889f07953b8e43484291db93b8646d88dd117e3a7c76fc5950dcd3b764148a949db73b0c1a883cd0796036444f4ed981b217ba66ec9f713de33745034ed78b862a9a76ac7d7152d2dd60a48b7505293b4e3e88ade9da31f4454c4ecf876e0eac5154ecd902a204c18a8e389d970a7c3cd4ec987ce3b1e0e0847e9d8b20a45294ec386660fc4760c0e106a13afe00d801700893af602582628ad71e2c2b587909d77235447b829507a23ae605d81489d6f087c12f4eb580961492759c5c110253ac63eb8aea913f0bbc44f4eaf8b5234ca756c2d9042d3aae3e68bac9d531c3c3888b149d4f1f4458f4ea58fae2b4a751c4c10bdd3a864148ac49d3f19e433a8b389d3b0e6473ac3331ce93a6e7358ac49d331f5c58f4e97840e082c64643c5878a0d4274ac5d90bb62cc2749c6751d013a462e1863b0dcd3a3e085813a988b18c46224e8d885221a2279c4ab09e53a2e50a89d916753a2608586109d0f072c3774e85844e088c58a4e83917e246a740c5bd0dcd39fe10287289cfb399452c4e7b863e11f273cc3a91cef042c1ba4e7587de39ce105834e9ce3099413181eb046939be2e18aaa9cdb24bc6314e6b90522b32734c61b0c3a2a92733c339070e0d82732c31f072211f2731c43906c539862738aa29cbf1d8c3a14e5d862a206272dc43d08762cea72cc5c30a452dee01f843b10ca166c5bd84f09caf02b405486ec9a77282c69d4e558992003c4914e538666208a728c8a111ad393e21d8d2e9c9b233c4614e4b839622a44704bd98dd22f6433a8b3a9c930e541cc8a489c8f0e641c28a449c8b2b3c561869d1565390e14d879c9c831b34367801a9c7f168c2d685409c7b0aa43e24e3b933a2b5c4f08a1d147e1ba437381c5037e38e62e085bb167538de5428a9908460f3271ace35148a0e8c5154e35871e0e345144e338362058a718c3050612080a717c2450e9938b65388a871c2a2bda715c0a10b521e844e382aa9c5316b42d484be9c4f011c02186129c4b168c2e94c958e1a325270bc1150c25358e6b18e169c47) (ReplayFast.packedGroup 6 0x10e478b8a44800b1b740024efb90c63dec40986e18aee2ce236ec3970dba1b8406f8efb014e049a77dc3970d421a8c042899d13c23bec77e88669dcf3b9c5894efb810a27844ce83970d423dec773ce751d3d001636e86df0d3a1a6419980051dce029c50e89f513da28141cc843906c62f2c0748229142a2fac78a86169dcf1a7435086a31e0626744f08a7108720e0458f8ee707de3bea781c6a106660e6474e8b871d3e3c1421c89b91ef5001636e86df0d3a1a643398f03000a029c4f68a050216184430b86491e2b137450087610a453c0e1998a3f157a042c335861102863664324805905163c0c6648a9a9e07042c1d48137091e39da145c421085239dc1d48a9a800b19d433c86dd0d3a1a84351869906660e6474e8b871d3e318c469828b0b7a00fc00289b11392052408583cd0c220f9c3248f02851710842148f7b02cf27044d88e791391018e1e0806302ce38547168a4513ea18bc71d8e8682cf0ccc35186a10d3a059c4f88971136a2964522862f1c8e10e458f8ee31c9a2f2c6e380df188a2c4c1a981eb1e49059e1458166985f0a541e9428b8c6223ec0428af514e210e41458b1e810b1a8435180dd087602120b3c167015a02a450e862f0ddd059e34e86a10d461a640b3899d13c229c455e843907022c7c77383e707e20fbc3eb87df15d222fc71c88db03961bbc30c862d185e183a0b3c3330c5e3e040b38f058b7a00ec01e8369137116f61cc8b871e2a16f20b3c399170e1a843518439087610a44dc88bf1e76236c78240638666018c0b38869087a10ec71d89f112e226d452c839b0c5e037c76183510dce0fbc71c4e3b872e21a421d843d1e6a39d4318811b1c753e1e10383529e6b18c447d8edf01b9059e0b38ec59d8a296a639c33307e231ca0b3c63111f6059c433808515ea0a2e3ef86990c6223ec042899d133e287c4f086a30d422c4c14589e1072e18c406f88fb162626741998353040e3c9a776c00b0e2d021606f83970d421a8c19980dd010a3bb41a94167872e3b0c35186a1087603744ce89e101be18c41cb816685170ccc15a83ef168e31143358f2502860a2a0b3c3331dc639d41a982071e69037606f8631072e0ccc74e8b8706a6081c06e803b0072048a031c06314b627c44f98973136a29643178f8710d2219421e843b08521f3462787dd02ce295a7c3ca29136a27c434c86a30d421a74526810b0c22185c32484dd14963c5c433862f0b861d6c3ef88bf1f0722b47afc04d0a453c5e34e8a4d084210a473c8a4880c7018c434842908423bdc72b88650f9a21a4214843b087a3a1c57a899f143e278462787dd15de059e45f88db06661ba40e5816507e2059c59283d11dcb0a243cd4e8790d210a421e83991d3a3e045c386e90dce0c4e0e588dd0b822ce212dc8530cd5018e34c825d0626018c43388fb04b5018e34c831300c623ee05680a90ddd0c4e30c862f1f0a2bfa12dc7cd0d3a1a64199825b07e23e041e583cd15ea28fc55e82890286042c33586710c2e215c34584bd0b4e1e6c2b0425b8d421a8c199825b147e25b44d88ee30b7a0f9c772425b8d3a1a8435183331d0e0f9c1c8847d08fe0f2c1e6831306321b94771814911b223ec45c8d2b007e001c01c803d1392096c14a8523192a3d7a743c69d1d0e2af44c289c90b793a1e35086a30d32042c30886170c92137478189e1155a1f7c2e188bf1d0d3c0e1cc8b870b7a00e44e287611cb116f61cc8f171e05018e2de80629def18bc54d8ef7147d16f634e8f81147e16f455e4f8187323b0a2dec4211cee0df41d485bc80c71a747c0806300ce3e0c55e8b0113920e6479d4f838d323e1c34c8e9d13c228fc08586110c9210a421d86a10d4622fc46d81cb0dde3e0c1cc85c315593e0e03380631e753e06214843b0d3a1a843518f83157a2c044c289c91f013e0e34c8f831f0f18643178f858c22042c51f4f839f0600b401485f09f0710a421d86a10d463e0c1be85bd075226c47c04e8791b63a1a2dec86308521a8435186990b7a2a6a7c1c4211f0639dc4d84f83885210ec35086a31f0322fc46d8f7f839638e43774f7d87ea211c15e83ca9cbb1f7c72e4f7b887a10ec58945b78b6e138c2914e638672398a7bcc4c70a493dde58987af16713dd676f88bf1ec2236c2b88e869ee728e45358ab7154e3c1c56e4f71904e2b120ccc199017e05227b7c19f032a04927b6c1a30d362c4a7aac19b1ea93dae00c894e9ed300644d64f67984a25d2740c67b1d013d9630285ff018603ea7b1c0b90bbe18027b0cb3916261a8476f85950cf6392c37647858f0a0a525cbc029004e2e5c0914f5f938a3c1c4ec4f3b885210ec21e8f3a9ebb00fc01d89e10c4a18127adcd2b1cea3d661038b2a9eaf177c05f86009e7739d459c8b130d423cea7aac3331cea0d4445480bb1ea723640a44f519cea2ce279dc8dd162616540e586ec84bb097479d8f4f9e6e2b6a7a6c82715c93cee12e8f3b1e6e1e0a7a5c8bb11fa0a527a4c8bf18b619fc3408e7518c51e0e19983f3108e0f2c43387a30f060a243e6879b15a91e1e3c382949e8f03841aa4f4586663b0c75c83509e77097479d8f439e6e3d064138ad097871a945e14f3f8b3617fa79ec6a517dd3c664138a949d9f209c51c4cdd9d9e337479e8827156e3c645354f3d904e20fc3258ab69e773cec79b8a509e77)) (q (ReplayFast.packedGroup 6 0x219c5c987d10fbe22e458988d90bae3b0c4118b390b7e131c28f85ef09be036438b814903f20f4a78ac3991cea1d744d08a2113ca1b6c025863f18e622f42fd88670fbe393e06f8ba1032e22e447081ce917b16542cc85228bf7218c72d85bf102615d475a4167955e2bd44d08a2113ca11cc02c83330db621a470a8865189e10f421d8a730fae1f7445c8b1311a223841308a4103be0ea40b38abf0c8a1bca0b3ca2113ca2abc57a86270bae059c41142618eba0e64199804b0c7e31cc78a81cf0b7e04947278523117a17ec103882303ee098279dc0051f763f2c4488f3b1f9f0e641c88a9a9e773f3c7e986991faa219c3e687d71fa228bc54b8a8f0c9e13fc3a68615043e042c79d4fd59f9e3f4c43386a50d4e3f3c7e985130fa21f7c1998b851cfa1d747e889fd13823caa7e9c6990852388c54d8a2f07321d743278e9d010a3a245474085885227044fe897d01093f461f38e7a9f9f0ccc4148f911f9b0f9c54a4fcb8d32222c57a83990eba3f045e488670f9a1f443eb87df15d63f14520864f1f922afc27f874d0c2a087c0858bcb14e53f264d08a2113ca144c3538f2b918622c40278b1311ee235474e83990666175c761861f010e208c59c8f2b06660d3406c8261029207dc6174fc59f8a2afc06e8ae29f8b268451089e50d4e18ac5898f151f8a15cc5dc4fc781be17ba7e0c699087229cc7e08a410c9e3f1c7448abe9f8f3a743ae83991f87268451089e5010b1b6c031c6a506663b0c30f80851dc6018a7e0c863087610f474e875d0732268451089e506661b6c6398fc115d63f0c04288ab128e1aa47e2c62b188d3f0e2ca859910321ce412a8cce9f830e6463988631d3a1d744d08a2113ca1a647e180851cb63f043158fc5102615d46554fc58ada32aa7e1c6990d4a3f0655f8fbf8c822c6a7ddcfbb10d139f654d83e71cf93eee2148fbb1f7b3b7454e4fbb90ca1f3421d8439087a10842898333111627945108af514e60e643ae87d70fba2bac7bd88c3116223bc7dc8a41009e077c32783a91ce20c3c24e83e506a22b8c068876502761d143a18103048e13e44d14fb99342279457187650e8a1d0c10f84dd1f72037455f4fb987320ccc31585ff0c0a207445e820703f60f0c1a74fb78c46139c7dac733103a17fa31dc63b0b793ece3ef88669f6322fc7d7cfa71e06318c7d6c67b0f5e2112781c67d07ee2122740c5c30c763a4474086ed0cfa3c0a7d5c31b10353ea66ac8e8118c53e9e1fa8fa58f62211a3d6c7ad108d0e761ce81c909053e8e26e8bfe9f4319247444f998e22088c39a4f4f897615ec26a4005800a3d3c7cc4f9f916222da7cec425084e2c527ccc0051f322b927cdc6e7032e1bba7ccc0051f2f20a457c4f958b8215d44094f7f89be3e3a7a4c2e704c52f665ec81cc9e8306747a4478583f21e12002cf7f1e8200127aac8bb11fa0fcc1998f549f27175c6824f7f9e6e3dfa7c8c39718713e0641389d49eab2dcc7aa8f809f1f17742ff4f8d86361ec440a4f8b805200ac1aa4f8985121f343ef829511fa22ec3cd8a189c7302b471c4f8187a2081c14a4f7f800a3d764128f1c9ea3175c2ff4f45924e13ba79dcbcb14c13ce625a84f09e6b1e6442b86669e2f191c58d4f15872e31cc7a84f0587ce3992781c1bf16753bf62d085d09c77169c2b047839c76199a002c0050f063cdc56b4783800a3bf44e8898d141a29443c1843d08763ce277ecf3700093bee2e086e69def23ac14a43138dd21b9c0c983129dcf188c2e18ccb02de1bb2743c5bf0f4e204a727c04b1742049406980fe82cf10f421d88c3119e3dec7b28601096a059c7274e59843e305271dc1b10cdd36ee0e58bd9917223825c3c6ed0ade1ba24e2c2490e99250e0748122917b03b444e85dd104612d42ff489f84860dca36ec74315b916f602584f38a4613cc29242ef807e00e472c89c4851708a45e5425d86660a2a002c0051e59059e004871681bb1d945ef408786660d441e683cb01b2067444f40859ef63bec2b78b3880c710ec21c843d1ef6393c79888c311722ce4006892912861aa42eb8603104617ac38884c709e100160028063149e021471d8acb0cf219d4043408590d2021433c8675131227345048acb073218bc79d4085959618bc72b8e8680c71a8c3508989139a28245278acb0c5e021474e8f810b7a10ec2148f7b11723a7c4708f7e800b0ccc12e8063000a21a4432843d087603744f88971136a296433c87dd1626235474f82ef0736059a177c8651c2a29144f88869087610f44da87dd1172238431784291492108451481cb075239dc52685d710ca1f5c434843d05de208a0b3c3ef066634ac7a282b907a103760b3839710d210ec21e88650cf219d4043899d13c228743ee8ee6810f037c318839710d210ec21e886506663a745c383531cae081c06e88bb010e2fbc3f38e9711790a2e1f88dba82cf21944348429087610f42108e15066619e40b3899d13c228745388a3f1dee1f745898e9f05160fbc1058abd0bae0d5406c8e4f0c010bbe2ff86ed096a170c5bd416790d210a421d843d084238541cc862f1d3a2e1c72b8bd913723d740b340058ce60ccc34c86a30d4200144f88971136a296433581430dba28a41cd80df06a20fbc74f8f7b05dd1b764da897113e21a8435186dd05df219c1e983cd05760bbc74f8b128dbb) (ReplayFast.packedGroup 6 0xfcc1998f8b1f0a2e041c883811f020e5c34c8c5b1f4e19fc3408b3919ba1a9c3528f1499bb3b3c66e8e7d151d2e067c28b81000f316c3408fa70cfe22ec47e83f3108e1e941998f4107961efc00382949fbb1f5c7994fd99f120fcc1998fd90ca2190c7e98fdd072e26c44b68fdb1f893f7619983f31fa62e147ed8fdc9fbf037c0914fdd87e60ccc7c889b11f893f6e3528f9114653f667ec8f8899bb3b3c4468cdd1ee13f6621c8f851f022e0421086990782316c7e286730d4a3f642148f189fb3223438281d703ba209c5358ac5156e0eac3358e0502c13f4e7c889ec9f1321a47c28b811f023f227c2c82714213d5616a832a846b018c00282351eaa26744f08a1d1f0a3e241cb8a3f0c8a2af435386a51f853e267aa8fd31f113f5e3528fc49fa728744f0899d07e60ccc7e286a51fad3e167c28f55070229c41cb8a3f0d323a2455e86a70d4a28744f0899d1f870fcc62d88471f4e1ebc3408b391e293e167c28f551f1328744f0899d1e830fcc19983cd0f7e2f247a04f859eaa3e141cb8a3f18b63e9c21c8a71143a27844ce86991f861a947448abc9f0b3d5473a843914e228744f0899d0d320fcc1998c5b108e09743d78e5b0d4a2af47c88f849eab0fcc19983990eba316c4238fa71f160d3c3df825d0f461ebc3d282071eaa0f2c7c488669eab097419983f31f16218c7998f54846b018c43482351fa53f5e7c88abd0c8a28fa11ac399046a21a27e9c99d13c228747e44235887610e421e8865189e1f5c11a8fd29fab19cc62d4fd38fba1f5c73a8333170a10ec21c83f30eba316c423825d0f5e202445b8e5b11de00e47384fcb896a2cc27e4c8650fba3f1662d8fa71f871a0433f8e5a9d77187c7a8423596e6081c73a8fc3046a23b419983f306a2316c12e8eba9f87029c0558a1d1f831d741314e8f87523a3a7ddc3931871018e7ae80629f73167c2e74f7b8e1e208a79dc5290972135278acb131ef63eca38bc4bd0b4e14222fdc81d0e6509864328c4f0fae2b9a031c0631d8907e649a85c482cf1af435c8ebe810b03442f74063800a17ec0318fcf010a1c5a031c5fb00b20984199800508e6018c57a8aaf02ce0e6434c8f15148207e40ef8abf0c8a23cc382870914e6160c21c83630b9e03a42d0861480c7001479d8eef00b2018c3ae882913aa28443df8aa71f72219c58f843d0db618cc45388bd009628e455b88f314d53ee63df859d14222b1431983c10d321b6c55b89d5185a229c32281971472037c5d04f33815a02ac40c47c1816202d444d87068f7f10ec7d942f38f7e1f02031c8290efe20a45088aa70c4e1a9435383991d3a1d7436d8f3310ce3b0c3528333170a275417980629e67189c1cc8e9d06662e143ae87cd0fae1f7c7618add13aa2c4c59c85bf098e3ccc3a14f3b9e763bba7b9c193039d3cee43488650f9a1f5c3ee88290efe3a741cc8333170a1d747618aa713aa284436e86331cb613742df8f23898e147a34acf23016202d434a870a91e7077c3228b488bf717ec7e788f30e2f1c5c54e48f39f9e1c5c76e45fb84c217ec4798eef15e923ce34c80050eba23cc7e0886717921f343e887d70fbe2bac7e28a411f92193c58d8abe91e7001447988290d320f0455b8641158a30b661686871e8e19ac0eb8161019a2f52791c0b1016a1c22479c5130db623ca77ac03f0076180a479c3990666175c4118ec30c3e23cc7798ef507323a741998b850eba018c7918f2b8fa2219a791c6a50d4e0e6474e8333170a1d7403188670fbe3caa490c8ad009d23ce2eb80df188e17bc258857309921a0c490893c8bf7144c13080050bf627945108af507321d744348e1510ca108421e843b14e61f343eb87dd11862c4c57588b111de3ee4520804f03be0ea47918e708bf700141e085fb11e628fc0ef8f3a9e8f1a1c35887049e77287c4cf886910ca313c71684210f9a2bbc1d484a1094a10545a082f917653bb62e2806912713bae19983f11e8d30be1998e751d860d4c599cb3318c523ce289833307321d7470a88650fae1f7447988291ee52dee1f284a091e721a421d843d1c2a175c30f88230bfe12d42788b7b125a029c05588f31ce117ee0028eef072e11cc19986db170a31cc4348e1510ca313c21e843b0fae1f742fd882913aa28447bd88c3117e037c31b88cf11b60d4c0e7820702423c9407f8eed104517ee1cb8c7306662e1473a862b10520bce4ea8a1101be311c2eb8eeb1cb509860028f3b05e62244042cfcf04c217ec617875d1cea02147e88edc9cfb3a2453040858d3210a47118a2f010a2a3c727c6451d1117ee7e785fb185f2a6c2148e7c8bf70ccc36d8e75170a31cc2fd8bc910ce3f443ef89fd13822a3431f8e4e8bf71d7421489fd13822a34025863f117a17ea130cfcf0db60f0438b8a9b12fe27fc4fe89c1151a098451788691c2a21946b18421087a10ec3e687d70fba2a5c45c88d1185e13747b28a8f0c8a042c1bd82490c221af47844f658c4e3d92617c74310521dfa38bc4291fa10986746897d13fa270454688691c2a219421e843b0fba3dec45c88d111c20982179c059066611cc44589e514422bd455783991cea059c78a8a4103be07e455f8645169229cc21c836317962c7c1108bc903420bcc3e8808f1c9a23f405f8c2e83f30e6473a875d155e268451089e50666189c35386a51f86)))) (q (q (q (ReplayFast.packedGroup 6 0x1864327864112b2261c61c867f0d02100c82750878cee263a83fd02113d6269c4bb833112d2258401a8015002600940088033132641fc4c1875b1092211420284030f461ebc3948c63116e1d9c4ab87d70c66360c7718e951ef6228283fc993006a00cc3b98c430e510bde4b48961004a3a5445f81eb03da10fc6d28dc705ed40f620388a91219021e0439021802a004c0089017934640464148992810f25ec4f58977010e40424cfc67f1089021e4d3899f07e610e44b4896118b6219c70a8bc904ba021a7a0c031005e3d024cfc031005e0df41c1838512de267c3288f40a02325ec79b898e93d700540098011202240840088013002a421c4d190110d3227ac4bb88771112263c81e86cb0d8a1b244c38e0d0146405c83f508b895a151a80bc031005e005400980112116125c2488137202d422e33b83db054e31644cd507f8022004c00a907f1345422615380a2a10f27ac8088883002a004c00888772043116422d9021014540464f59010a10b1224382503181f21802673c3db0f360f9467350118026004400a887d10ea1144444888312f6263c79b89a2a01b19cc80849eb802a004c008903108b6027c4f580231fc21b3c4c788791106268c806894b002a004c008867718b62534811c15d204619c2806c01500ea41b24f5c977206240344f55083802a01d43c98560a0fb0574335507b82ba19b4811c79707c53f2e028812293d700540098011204626b422d907b12de27ac817887893d7074c2f983850662116c4308031005e005400980111112220c436898f13d6268c83e86010bfe03a407b813703720ecc4a78fcb129a42060ae894a9f9725a44b0802507e634ac4118faf040e3f2a83ec1d3070a0cc40c78473002a004c008869b129641f407481b902ba41fe79b897aa0fb25a44b080251fa641f41b1507b802a004c0089023135a0e14198845b031e2184239896912c2009431580f31fa60d8c83d88791112220c4c789a3195e1a6c83ec8b9117e24547d78444a0f71a64700502388b600540098011110e408a806d031201a264a836c99b0ac241b2806c45b00e200540098075002220a44d185d7201a252c0118fe1131e1a5c79b866b02ba2532818c97700e200540098075002240c405084590fee1fec2b0899320f620a42eb900d1296008c3338fe10d2d41ee00a80110026255c4cd90798662350a806c015002600442eb900ca063028c2d885ab0fea40c283bc45120eb10341ed50739052268a838c827133d40c64cd8015002600448188883134641b68368c58a06301c40089030a0df114443c503190f240c42288160a0db005400980110ce6199c4a55031802a004c0089030a0d70bfc1954ec9884e3b226e1c43d1b8541a61cd8c3897db1f745f65067806200bc0ef864f0271419630f8ca6a0c7120c0b6847ca0c3220443a505f8ada15bc655505da0b611fc0b7816b194d416e0ba8171194d41663248610a0af206423c86eea0ab1f743508864a01b403401150538d4a2f02828c1231ee6049a827c969004a175c0798caf06c63f4c7f38602a09b0c9c1864fb983be1c14383864f1f71412e3fd80a2a09308f42298378a08f19145ea894aa08b108c4bd50439b8e2c4a820c43f1b8e219a81fc2a70f3540f60088013002a252a81dcbc9114d40e62178360a06f17f430b8022a047408c43c503583be1292819c1bb08fd40c6338894aa05f00540098011204540b6039802f00660a0c14382fb065940ae3eb8814939f0c7c4e7502989ce336a813c5d7204b18846574efd8a7e3bf42a150238d96252a810c6c91295407e3b48508a03b221c4db501b88a2221c43c5019835e19c280bc959202b186c2eb8caea02706b433550118cd6252a807c1af08d54036362894aa01706ac0f250098f721edc03e500784521c3c1b280f71141354e2738d52a00b13ac2768b14a007055c33750018bae18847e34fff897214427fec3dd059e0f8a7fdc1a50e053fe617581f305253fde18f875d10313fd620081c309093fce1b18fd3085a22fa776c847108a10041ff856f1dd93fc640f834e9fdf06ac0f04fed88c20f6a7f5ca0f0032005c4d74fe98cd619c40c5857d00f93f9e01f8b391fb13f96411836306c21c3c07580ef16b53f8e36687f910f93f864448bd09fb706b408a4fd98b323f5e0d18b129fa70d8c17883649f93177426f86029f8b09041d782829f87034c19b83509f171dcc029853e966b1c3459a4f898032006c0214f4183be050273ec3331f21353e31f86291579282e31a8ba093171a1c505898b1a9d30b631f8eb497031ac46164063800a018c0038b811cf93c5666e83ca833b0fcc1998c5b1f4e06744344e7d90d226d44b889f107e60ccc62d8fa7033b19fc3408b39079a1efc5e4819d162533760f682b905292e065c0882714a52e064da897113e229645c08cdd1e2a0e6c51486451cf93c564da897113e20fcc1998fc506a21a9406f8a4d0c8a28a266ec699087229144da897113e233741cd8a291d1239f67eb8a4c99bb1b6c34c8439148a10a421e89b512e227c462d8fa71f8a19fc34086a51672293446e8e890c22073c51480e90c6e34325c0c9b513e225c47e4423583e20832003c0630666001411a8f891fb22e043288643000e25b41cb8b84800f0ccc1f98fd3000e0e5c4d88a331fb61a9c7e1400786660fcc7e980069703) (ReplayFast.packedGroup 6 0x42be42390ad8022004c00a882913460f941f983db129942ae1bd83a9022d42a6183824ca14f0ea40ef849ca14b087c1bd50a3810e0dcc1bd810b077d42860eb8702a13b0bc484e509f83ea07ac1a7509d85ca11f284dc33d0bb6208a84cc8ef1205425e2618b2aa0f71fd43fb907b0145304e198837f1825425618f90938b862062739c3f91ce5320623183da89d313a46408232a10f0fe41a7907f857e11f2827c71110451d2e11f874aa08b0364063503387f6071c23f5011854e0f8a6f8c8b719df239c1064087a022021a4bbc5990e65021e0438977131e25fc00a80130022268c5e9c677187525de0398071010e2f4c20f9033134e004400a80131be2008c35d907f12de41144bb8ceea0971fe48254977810e25fc4bb8073002a004c0088421084625341ed908710f941163228031005e0754084813899df004400a80131be2008c043897f20fe25bc322897706620dfc4a58cef17a940ce043897f0022004c00a8bd313460ff483f896f1be2008c322897706620dfc018802f085e0d8c074903297a7021c4bf897717a6269c217833106fe33bc822504786021e6a822d07f12de004400a80131be2411c0114e3383ee23bc1194e0d861611ba5e9d07f12de004400a80131be2008c32286bb110221d443c8bd306163834719812b0212413c3844e338c8a25ac018802f027218540ea8b6a9c1b25dc83f896f002200540098df100461914198808712fe0dfc018802f19de04f26f8cdf1104a38325e9c08712fe25dc038801500260044210842310f221dc4a686bf0d821ad45e94b45854e2d12706cdf1208a269c442808700e601c400a80130022268c20f8e0d010e25fc4bb8071002a004c00884210846253443c83dd0d6a38ca706c08712fe0ff46f89045134e2214008907f12de17cc328897706fe00c4017847f037604e47069091987619cc3825045802a004c008907f12de37c4328808700e601c484889a3083e41fc4b78977010e25fc21783fd06fe00c40179045206740cc09c5091904a37c281bc22506c1405e1fe847c9ef30ab41f04df192ee1b6c83f896f0662021c4bf837f002a004c00889ad1be2193c4c190371d82422480b842b1b4a120c0e688dd11be22c47bc508986620dfc216907381f20d8a80bc08712fe25dc1bf8331002a004c00889ad0c3e41fc4b78df10c9e40dc76089830bae25a44b09017115e2c4c27185ff0c06164c07b851f0a46131c261804d132642241a783fd20e542264b48961004a3d661058f58a02f021c4bf897706fe0cc400a8013002226b430f907f12de37c432790371d82260c2eb896912c200947bc88ad116222fc27185ff0c06164c07b851f098e130c45b889d07f208241a74ec187f63b027bcc015002600447bc83fd202d40de3ad89829ef3187c1a8834f01b225a44b08025206e22741038209009a3de281bc969004a130c26f8cab0a3e14842b7903700993de659c905f1ef131c61bf842318e1421e18280a30fea0ab2822c9770be60cc4043897f06fe0054009801101d204640d683630366108c1ee894c9be30054009801112ee17cc83f896f0662021c4bf837f00e601c4018802f132620a44d1841f07fa37c409c80e9023206b41b181b307ba41126f8d07f12de021c4bf897706fe01cc0388015002600440dd81d508fe1084211842f129a269c1ee83db02c61ad443e8879060a1bfc1568df1014524f6454893d0d0541fe4bb8331010e25fc1bf80150026004480889eb134540ee81d8868a0e310bc5c9504f8b4a028a810c0df024d2f4e7198bd3014527ae1fe8c38810f264c043907085ef092c3a64087802a004c00882f7129e1d744bb89eb134e0054009801105ee253c1c28331010e255c11483650fae408281bc20b1671408607480150026004443287390d32137481b4087806625dc4f589a7010e0054009801105ee264c01a90111346413c3948331070a3d044b48961004a1d944c1908f0c6641fc4338865084210fc84386770cfe1a047f390211672210c58983510b2a17a428f5087a11e25a44b0801500260094008884518b221243d7895f07ca10141ee83db16720a9c589858f21034204051507f93d6269c0438015002601d400887cd0fa2257c3cc879b054e092c3a685a70abe028c284844f0d8e05741ee866b07ca419e3398848a09f0cc41c287a3108a211c33b867f0d02100c81047e78fce22fa810c969004a2ce449b8f412042204c83390438b2a1712810c96912c2410a7a0c44106c6068443442f7a04241fc843897713d6269c810907f010e3d041c2904f0ce6094c198882d12d200540098025002219fc340894b2122256432d908d1872037c35883e50806210c1a986670cd6318c45b854502ba239c10681eb03e207b41b088230f1e108417b895f07b6163c8445091810e00c401780110766077c32281370232383483e4f41a09e260c00a801300223d044ac8331070a42346e0896912c20094847867f18722ce4421906720871f74821508f88063e92846c44101de0d8a833c75b12d22584012886510ce204c0d1843f0b7216fc59d504f802a004c0089087209e3d044ac90670ee6264a833c035005e005400980110066150c29f85b509ba419c01184ff12ae1f5c3a889931afe204a833c5d720ce18ac3014f4187663d02833c0e901e6419c4b7504f870a0cc400a80130022)) (q (ReplayFast.packedGroup 6 0x91c02350d3a1360cec4504c1988722c7c60c8360a1a3186c86450cf93de006400d801712b14336198837f06c1432e2e086750a9143260e386790dd1431e55c828b14f5431618e8b3a9f1f12ac7c74fe98fde1d0a008c0111fd1059e00881669f1300447c442f380220bca804c01120113c260088f089d7f004475f4f0b80223c2a71ec0111c79026600880989c23004470840978022025a021c0110085026e008809a808b00440224e278022389a023c011008d278e00889e28f8b00443e24b9b80222e6a5a3c011168d01f6008807c968300445a04b2580222c925a1c0111685430e2eb8331104543064148a22a17f062c0bf83dea17b05f40b050bb8f9a1d32159c2b305bd42b600890aca16306140f150af870a32da7ebc5931fad42b63e687d713c6255a851c6a7086621aa2a4c69d0dcd12de2a484b6a12f180c2cc8600a12303c430081970241420e06f839b06ae36061028d80a1030e9c2258d6aa0f70044022804306620ccc4d98d27129941b622b904b874e0de2823c11306e940fe3f9903ea05f1fbc43b4fc5835a045a673c6c70c212bf62858616934f03a41bd499b824a095c241499382260dea4c7c0df06ad261e430806292f725ec126498382c219aa4bfc2ab0f3525ee184904692df223c25049698fc2219a4b0c0e9181d070e0e48120833b19dc6a440878cee27ac039c821188901c62198b3a802300444c940358cee32aa019c76b1f8900c62eb8822805f0f94012c6771091005608586450c25004e2eb8602802300540098011104e26b4043802f004a18dc317861f12de263c01188f3006225fa012c015002600444a580150026004441489a300e20284039855b004a211433986770cce1acc4c740258026004400a8829134601c40508073033a10142ad908f0386087c4b48961006a009401987a30f5e210c3948799116e3b8c3a787cd0e7a255c39a896b8e1e1c44450419d8ab6212442386730f46028e33380758b621e62039c19d002a004c0088829134601cc4cd82ad0f4a42ba038c0150026004441389ad1052268c03889a7211e00c44db81c3043e021c4b48961004a01d4340867f167225ac05182e10492255c3a887d717261ce47ec886492d7004400a80131052268c4a58677131e19cc4d3819d010e1adc335815d035a25ec1ba83a700c501d600980150022070c0ce88291346316c424894d07ca42b41ee8301210101c60098015002220a44d18031136e070c0ce808700ea316462d895f129a01c44b580a31a8e25646238023205e252c7f0898292d7004400a80131052268c03a8c5912be06741b5894a80e31fdc1808ce68063070c0ce80150026004441489a300e601c4239841f0062269c03a8c59176e257c4a683dd07b6252c0ae830101460dae3fa86c910f901d60e1819d0022004c00a88291346021c01a8075006619cc33b898f12961ad443e896b0cd6199c18485ab035a158484183750fde1ca4138824c806301cc038882908e6107c0e1819d002a004c00889a312d2258401a802500662c7461d908f0f461ebc340872918c6252c0188433085210c44a688bf07ba0f6c2c7815d0602028a0e1c19d002a004c0088827135a20a44d1808706f60dcc07481c3134e2bf44c3861f19621a6434e836b131e045c1d48133025625fc448909095fb004400980151052268c0e189a7033a021c1b9837d06f603a441389ad12d20094085895901be18dc847812115fa1a0433b867f116e2ce447388dd201a073c23983fd13d6428c816c357066a094c106500d832a065c4344afd802a004c0088827135a20a44d1819d010e0dcc1be863701be25a44b08025187617b44248845136e208420287af18620d4c74b894e83870674043837b002a004c00888291346070c089894b0d8a21e44c1888912fe0ff4833896b833a21f44b5807300e2005403a866b0cce2bf42d5907b0ac1260e0ce887d002a004c0088829134601c403a898f0d2e3cdc33b894d18b241ec4af41c3802a004c0088827135a067404383730386255c1bd80e9006a00bc4c385d70c3e180c65884dd09ce1a644ad887d0f9a0dac08b83a902660eb44bf853b129e16d47fb436b802a004c0088827135a187c0438107035a25648068c4683870674043837b01d200540098011104e26b441489a300ea070c4c385d70c3e180c26e874d19621fbc3fc869920d9070e0ce808706f6044c825874d0c1a21f20cec421002a004c0088827135a20a44d1819d038625fc1ca83fd06d639ec4a7436b80e625cc043802f006640b41b5828092e70bf419641c3806600d40ce87290f46005400980111052268c8588086833b108400a8013002220a44d1808712d225840128031136e115c22589a7033a25ea018c0150026004441389ad1052268c1ca83fd08fa11fc18f831d037625cc3b3877312ae260c85d8023006225644f58fc303860cd441080130022005406f8827135a18cc41489a312d2258401288a3212e17ba018c087006200bc08590bca17700540098011104e26b4319882913460ff41ca847d063e25cc23f81bb063a021c018802f0bae4174273860301d242ec4b790bd875a04da85dc5d7002a004c0088827135a18cc1ca8829134625a44b0802501be27ac62380ed0bde0cd484bc67f212d42e61d490b782162fa285ac10b0c8a2f52859c46110f942c62258d9512f5) (ReplayFast.packedGroup 6 0x45143d88847058220528a2c9ab014a259c898c069167224e4589904321ee2062675c0b3015e1d3c3a8875d19d544be6368a2313d627ba79fc59d1e7d34364d580a5086210cc5894c8b886231ae3f68866989b0c4465e89ee862302d4058809301220254503889b0622287c321913286230c4450946ada26a34ea188c89b140e02d405880930122025463589ef1a1a1ab45018a07189a322c5138c6d14460c4442388490f5e1a048a2431198da288c84780df0122024c04a8d3b0c6e226c4d580a512ce10141f989fb0cd6199c0af912f0622210c3d287af0bda286c6318e950aba44c2897c865189e1f3450d879b0aba44ba645cc8b18da288c44489ff0c6e26ac052896707fa2fdc61d8b1d098e1a0487851458c6e26ac052896721e22fda356c6ad07ca1e8c63688471445322e44d8a07016a02c464546ad9136281c05a80b10126024404a86ad22461c1a356c89b140e02d40588093012202543568a0318d7190489946ad93de1e8c036806f18da1f24356889b140e288c0498091012a144c69d86b10cce15743ca84d30e3231ac513888913fe0ff48414c6b90d236542108c6a9feb0fb44234d0d873627ba356ca070162226c05a86990e061904501875b0c6e31b451186db135602944b391470622289c44489ff07423434356894711560c5c7fa881b102a16fc17a806907fe11f2686c1a1032e3432188ca070162226c05a86990e061904501875b228e31b451186db108a1a0433f91450621451e2c9859d1025451631b81a1032e037c1cd8120862326ac05289670d5225044a38b3911560c443ef8814a28710bc5a751418aba199a89fc767161144f618f8484a277151433351398e661ce43888230a26b02d405891350e0544de3ae8caca26b1ac428a8a06a267448c381513183d22522897c2a912912fde1cd8c3901be2fda896c1bf0dd144ae4048480a2530dec1388374a24f057c1f051258c3e226a6ebc4051bae0d5a891c6b11a7544864ff8bb713f5443e0498091012a19dc8878a0ea23f189c625511d82be19ba62bc0b30162315a88dd10f10e91f0650386bb0f8144666c7824a987b1f343f78c3d102936be41685f306b2442c6d784730775443e35a8d3aa21318942f980b1015e024c04880950bae19dc2f680d1027203a408c8601019a1a648844daf8be60d6488583b313fe0df48878331016602c405790af06a2081406882811b5e04e288ac3fd06a1443e1fe910da182284a885c0b1015e02448894cc389ba330630f80128a2b187c28a4bc1816602bc12083ad050914568868a030a2a3dfc8878cc12231145628a80e9016202bc6618bc09983145407480af0162034409c89ef197e443a5e0d11b198a1454074910b142e284c3b389f3198226ac4b38c4f17823e1c45088c50bbe03044114bc1a216285c6628a1317821454074876713e6330488a89f7223e44747c3c3351f0d447e07489ab016202bc05280ed01ea27bc461813f0fbe0ea4435843113fd447628a80e92216285c6628a130ece27cc66089ab12ce2274466911c998302c40578cc0a23b4434501910b142e33145098bc1222a1d9c4f9874f0a2a26ac052911d01e2012c46187df062a21ac1788262a23b27dc07480b1015e27bc07d813f033e064c1d48d1b13fd44568858a17198a284c3b389f30a2a03a48868a03135602c405780a512ce03cc07c80f713de04e40689115223a3dfc5e091171629447628a80e9015e02c407989ef0272034488dd10f223319cc6535115871a445288bc43f0fbe21aa88ac33b1f0d33168858a17198a443c43287cd221e175c6c685fe998b14540748673016202bc6625111816202bc2eb8cc30bdd145688885d70a2a4434501910b142e26ac05980af014a024c0488967012a2194352869d221e180c69d8a0f0ce6284c34385eb1446130426388451092219c3d183e50592416c2108fe7087e1ca472d843113ee27ec4ff83db186e0b32888c51522164442889c141027e032408c51118f9a175c50b8d8d0c05361626e8d8510c914568858a1714261d9c4f9874f221a280c4d580a5012602444b380950bae180430190971dc21a9c8878d3b141e19cc34385eb1446131c28a8849108a0b2482d8b391cba2c4a886d10d142533061be83a31981443e05a80b10d321a743818a0ea21b442c50b80b5015e1d942a0854309ba13042eb80b5016217fc34c869d141e1c0c33985eaa21730242f9910b0e5602d405780950e9e1d5c7ff8a02a2171a7450780910126025469d80b10d3202d438185d70c3e1a1c51186730d4a1a9c4d580a512ce17ac2608cf10bda211442481710aea0b2459c8b130fda25764ae8738a21319ac69d4fff8a823ffc2a15107811e23c411851058f6e133c881c7990b5e12fa880c7670f95105620a8b24a1ff297c5458d23150942a61bb90a906e943f6154879ea1f71a7443285ff0b3613c259fc79305b62cfc3e250f988c61fdc43e50f785ce3eca87ac84510921ebc1fb8c62a1e7102c0ab818ca1e3130c2f4835706a20b1c0f78337165543be1858471013e200a876c6c702b619aa875c58b031601f2874c17902c5439e11f8744a1cb0fcc201844311ea318a871c45b10f1438644190df8ff6116443b50dd93ee006400b801b1365436e4338bc9201a0ba458950d9953a2a2469e8a72a1ab1d1486a8742a1af13e402350d589f2))) (q (q (ReplayFast.packedGroup 6 0x304e6368a23014a259c6094c4d8cfe131c2f54bc18622289c65d8a1f0126024404a851511361ab23e0c311144e10cc65d8a1f08f621a2240c0b1015e01ac0a0813f0192039223dc311144e02f40498091012a1a9c503889b1a76191489a4311817a046c6368a23016a02c41888889110a27fc50f8c53189a175c3e086730d0219fc88787030c9e280c3ad847b142e2f046598603212e137465f81a3032e120418f89f319e2087c12089f7187b0e2c1b34481987a12042418d1b10f932fe4308c6d14461b6c67e86ab187a24fc43e84211a012f061888c5318da288c05e8c4d110a287c3e0910f0cfe1a042eb888913fe046c36d80a512ce2f043e68f3f10fa108465f8cfd229a22a447081cd0902120c68dc3ed071627ec23089f69a0331b451186db014a259c46d8c63039a0ffc2404cfd935602944b38cdf862e431265fc42101f2064c4fb846113f60fb48958846978311ec50b831118a631b451180bd189a221450f80b10f8219cc05a910f0e06193c501875b0cfe1a042eb888913fe218408d86db014a259c57d8c63116e22a449f88b111c22f042ff84dd09c632fc07c819f032627dc66f831f13e60904678ccfd0e99337e40a8843090132fe6368a230db626ac05281cd117e0c5c61e881510fa210c210848097831d6c0d085fd0d5616e42918ff700992bee3d8831d102911ee1888c5318da288c05e8c4d110a287c05887c10ce602d488787030c9e280c3ad85d7111227fc43086db1356259c2738c4b0c0606845e0873315f61c4438785ef0a3e02e42c9800f08f52bee273875b0bae180c074867f0d0226ac052896709862bec4fb80f71b062cc4609d14d18c52f064d580a51e7e1f6c4084afb8eb6024404980951a76443c33f86810ce626ac052896715f627cc18f839f178221f43e68815108643c25e0c42119bd2bee05880af075a04dc8a2806d00de2bec33547c1862202f462685d718a6221450f888913fe31b45118cbf09821f045e08b8b142d2f0660989f719d627cc5e08767142533ae60989f70bae02c4057875d063e17b40688139028230f4074836f182a180a609c5d70be602c4057809301220d646d7910b0bda034462c8139143603a408c87ef0c06007426e874d04e2092a3e0c0bd189a32fc18885d7110a287c44489ff18da288c37a8c591436284c5db87c113f6285c3f7887d084211844fb838b182627cc18f901698271d9c6098744989b281c3228c4c997f32ac629c311110a287c30c861f18991f061888885143e02f426087c11716313605a80b1140e226c35d8702971702c4057861f19e2329c30180d1161303a409c47c18622221450f8751111227fc05e8c6d144626ac05880af014a259c30c86450c9e281c50184e7098e130c2ff86030bda03a40d080b901a204dc3e08b830e6e3a145ad89f3075a27da3e0c9ab014a259c3888849229a2cc482d8c62862302f408d8c6d144626ac05289670d2a1f0430c86510c9e175c50f8a0316121d6c62c8d011436130c2f68b8b142e139c62586030d32068405c831113ee31343e687391b0608a45ad8b310b723e0a626c69910e92e2e0498091012a1fbc88d4b0998da288c05a80b10ce6443c383431190f2115c5c540bd817a0c444f78621016a02c45848cbf0e0d2e2e23091209613314c4f783110c42175c6368a2322922f0c05e89ab016a02c40528967188e423c33986810cfe2ce43838b130d32266e3ef8864837b0e241989142817b02f465d8a1e817b27bc05e83a1071e27fc67589f6817b20b46368a23189a19fc34086730622175c4f786210be61b6c4d580b5016202944b380bd13ee03cc6578603212e1a64381865b0a262c244218d1b07fe01a463188b7128e3fcc40f90d309d606f4044842b0d562e2c1b341bd814a26ac4b38c631fe60cec45d88f116723f9c5898367037a266c1194d1b81e6425c36d89ab014a27fc4448a272292346c1608de5118622ac45c88b1127223842e281cf103604943ae80509bcb1f7c6f24d1b935602944b38069167224e458985c50fbe43dc40b4b0981e6180c6578c6d144602944b3884706623f4c5a787b11fcd2046455847b928e1aaa05ec31118da288c4f78621105a02440498095189a34ec33f86810ce6175c2f980b5016202944b38ceb13fe44bc68d808b011a2f0c79f8a270d6a1c0c8a6865b00d222ec59c88b71246245c45780bd07fa11f41ac8333089102f6289881f0c420c7c4f9805108f6211c408914f142602f426e8773161111ee23d914aa29f1e944088a1314361ccc3b98a170fde2f9a8a5c6212041451623083749a370c446368a2313de188467589ff105a02440498095189a34ec33f86810ce6175c2f980b5016202944b391450d6a1c0c32d8513229a2ce4457914b01e206f430081250346346c028514d87fe3e928a5c0910126025469d86b510c231b451186db1356029449b89411626171435583170bfe13748a58ff7103227cc3a7875116132c2450b514b8f9a0bd443e8cdf88fa118466f514598da33ac4168890a0870b1c4c740bd903e175c4d589670e661cd427581f50992228405e85ee99d720b46368a23189a19fc34083110bae27bc31085f30db626ac05289671112289c28a8bc30cb6144c67591450fbe452458988bf167224d43d89043108e0b0440d514981e21a9c300514598da288c36d88650d4e) (ReplayFast.packedGroup 6 0x2cc462283370cf20d4c10580689df3284c0378a030eca285c05e8a0f0c7a1d3c6368a230cee3be42fd88a29eef02f450789ab014a259c2f785f1104219d433c8e9706a51bc605e8a0f13de18f404a8091105a01bc50180b5015e281c2888659022e1bc48884481803a02440378a03017a283c05980b1015e01ac0728481026e19240748119140e2f045138457187e12740178a229df331543d880bd141e19dc4d580a512ce1f643ed88070dce1bbc0cb81c51eed3ad619c8d429b6710e45e54cc5934e180a65bc3fd178f0dfc65b4a1f87ca42ba037c0bd141e01bc4ff8cbb142501be509882700dd14563d28c5480df443450f8bc718aa1e8c28a851300de1e9450d8cc50f9a2c3c2694cc5817a283c6628d158cee335a662cc550f4a286c3ad87b10f5e02f450785c308e620646e6875b017a283c2e186390a2a130428f859909ba14944d580a5012602444b380951176318c59c88e9120a22bc66288bf1fb20c8434f81a107323ad412b8d3b140e0d9c4f789f702162e3a662c4dd0eb6284c18a82e513e601341cd8cc5142e1d9c7f44cc59356259c2708735103e1c441068b31186f034c1a94bc7817a283c50f8c550c7226ac0528967144e37342e187af0f621d6c82a8ef918c61a8c45f847ba1ee11ea2dec4bb09a514565098827143e1d6c50988291446209c50f80bd141e19dc28a8c550f461ca461d89ff18b627ec662889b140e144c3d28cd714361a642de8bc708a221e461b83db1a2a0b3261bca1318aa1e8c394820507ca124484190af13de27dc085910a978f024c04a88050f831e6c3e087988b7b02f45078a13104e287c4148a230c7219dc66b85c30dde065c62a87a514361ec43d787a3198a226c28a8513135602944b385bd178e289c5e986a113fe373461b8c6313ee379445f45bd8e5602f45078a13104e287c4148a230c7219dc66b85c30dde065c62a87a514361ec43d785150f461ca41028cc5135602944b389f3059a0e643cd8dd70f9a1fbc0348ff71032289c49683150d4216f47ba4cc5817a283c31185f30a2a144c5098829104e288c50f865518aa33143d18a270e52284c4148a23017a283c33b85d7104e287c037806b0d2e01b445189ef0902316c88483a913f60eb4230841f059a0f6a5c5c7532051145650991571b66284c5c587670a2a27ca675c69d189d145605e8a0f140e20b43118513142620a4511865518aa1e9433b85d70a2a286c66588a3144e1fbc34c89ef19d621d443e8481091627fa5c5cdb3140e02f450786230a262e2c50b514f88ae453c623c46106e52e2e4168a07142602f450788291446195433b85d7188e2e2c4f74db3942636cc8abc827143d36ce05e8a0f142636cc4ff8cbb905232ea6d9d15718da288c3d28a1b0f621ebc05e8a0f0c7220b42e18513135602cc05880a512ce19dc66686ef18b61a640cb89fb1b66289c44786a11b9a212459c83e51626128c3ef8d1e9b6702f45078677105a114443e87ef0efa317468ac0bd016602c4770849d076634546d94ef9817a283c82a89ab014a259c6ac86ed10ca2ce48068ef8a2b3007c0b0515798aa44328aac0b5015e19242a151539106103462b4c37942602cc0578767186d454606f838306a1273e1f689cea29f107424e514b8d422fba8a4c42f2199451616282c104bd44d63f78a26a217024c036837506ee21bc230910aa2670aa43cd512f81d22e3a895c23906e544961289121803a039264cc4231931446e33283dc98ab02f462a510f81e632125e3c09300da025403787ef0f361e643a28743097a08ec78d85091292157c0af8bc6a2173c6c3cd50f188ae35a2862c45718613ece4108cce9f0716ec3ee88129dc302cc05883a7089612726f5c3311bd51f060498091012a1a6469d87c10cd5343616182c9090934062bb85710ddd33f6351843310d11f062ae87c0997f087410140878726021a65dcbd314452f0630d8ee08f83024403587c1003a0aa40b047c1812601b44a4815f05551ab625e850a8d2b19dc5db447b8fbe2062188c16f08fd02f618880bd016a02c40498091012a175c65f431188f61a541888a27017a2f043288a1f0c8a281c6368a230f8227fc3278a0317861ab44d580a512ce32ec340875b1a0233f44fb908f18c6231c68689fb089622fc3ef90f710ce20641788f830c06139c28d8a171ad627cc1cc82629f07046c05880af00d603a407d8137016e039223dc695017a2f043288a1f0622289c3228a0708f636be4348d1b833e1802686c967014a2ce44d58e5b0f7e21a43538b1299fb2f0c4d580a512ce33f2680c9ab014a259c1d489f719fb355c678cde5211e2cea65dc311144e02f45e08645140e32ec35286a70622289c05e8645140e1a5435687c113fe31b451189ab016602944b3884510920b241f2905b18c622fc6f287bf13ee27ec22590a6997731b45118695017a2f043228a070622289c35689ab014a259c82988451092219443486010592416c3ef819f16751a563e089ff0622289c0498091012a1a52356cc6d144619fc65d88448d2b186434a888d143e44943564cbf940e226c3229132997731b43d78a228f8331b451180bd17821864322864f140e280c2eb8c53189a1f02629c40118271a0442447c1817a2f043228a070c32175c1888a2718da288c5e187c1135602944b38c13229a2ce445f8d0d1f65)) (q (ReplayFast.packedGroup 6 0x3f5a8b3c7650e8945960ab83e0a2c70a843cd51618d72315a8afc1b722bb06bc335515b9196238a8abc3ff063a11f277bc3ed06722edc7fa8fa717960f341e5857702d21e94631909d03e63bda8aac28905bd454e2eb8c86a29f043c04b51438366033a89ac6771885444621d8c6aa21b0ee46f1510b8202025a884c835105e1c02882c1b5036e0dd287cc23d1861439632380bca1a708ec14150c1821e056c067508384921d12824c2d907b5181e3538869033e181a814c06b0aba15540ab815f00fa2cfc04c4fd9848a080a7bbc55d0a113b862be85609d2f06cc2354a278ce2199c0bf81609067209c412860f0c223f144178f711ce63a2c74b85a7017a12f42a18fd910fa06cc0378a271e8a0c0c17e8833020a014c7138203043a01ec16d8f770ac120ce035860f097a169c3088fc5106620bc41388251dc2015405a801d04fe19ac10d857d200b01dc34b4fe98cee212a7ecc8250c1e18447e28f711d2e12f42d388871eba21bc7ec809d035a200433587970ce60f8c4138fdb98b62a027eccf450fee0c142b0807900f615f420f866b07b63f5e06681609f8b01ac43c8bdb10e93dde43e879b03660c0c7a2c06b002e3e22793c3030f41021e5698a97010e28ea78dc67715853b860358f891c4e3b8408a4ef9820a03940a04ee1944e227a74bc06b0c2220bc4438827104a39cc74586710cce06b4066817f1bfa1a5c0b0858b1dc2150c27d84f71d2e3e22770c06b1eba209c56e8ad1154e352c56f879921fa43e42d7801b12a93afe66d8af09d2f01042318e9385460f6a745ce850ce2199c0bf85830d2d3a162cf85790ba139ce20d86710cce05fc2c386969c5704243084dbb847a0dca0e1c0df0726070a0f3c1e503ce0604029813c9b5b01ac15387c49b23061c20f4d1388ce31b2672c45b08ca2a741f38a8899771b3464ec7f510e931b63fb887698c30c2c4004c5789f6183a62ac06b0032006c00b89a2988314fc2a0858109b12fde4428bf717a130fe6a58ade98331e8c3cc8e0897ef01ac32186bb0c2221d43078bdb83662daa513c06b08d2119c03780190036005c7138f8910720dda511c053050d286e0298284942f0c240364a1382261842036c06b00d9283e03586cf1c82006400b90dd008a010c1bd4a07867230624ffc3fd13fd001e12980068fff0e248a147fd8ffa02843ff43139cae0c4a501c81f21a527fe20290e480c7094c03149fb8c6e2fda003c861000d27de3ac8b6293e700fc80249ef80563a5a4f5c03d1d09152e2a5910493570e844f54981815236ea4b3c9951d1525261c989ea91370e4473946238c5a3a4a2dbc6230b6d1f062d88e2a8f0b1c3464e4727815a3f5a378c7ef0e991ab61d390488a2b0af43c2448186023c6a05ec5a70d5902d60668fda816714fc2d08542816301ac00c80170036255a057c06b0032005c00d89b6814b26040394095819a3f12039c06b002e006c00c89e280df01ac5ed406d80323afa035c0bd141e284c65d8a1322ae27fc509806b13e6430405e8a0f0c5e284c0378a030ee602cc05880af18aa19dc3d1806d00e627dc198809513de0ecc1438285040a087c1a980d11b5a364a04aca1301be333c2f88093840a0246260872880e7316c4fd8c5d1dc101b605e8a0f0cee316c4fd8c5d18c101ae4ff80bd141e0e640358c6d144618bc05e8a0f18aa1e8c33b825300de280c50980b5016202bc036872909823ddc6a485eb01a2037c503882113de19242a08b49027213fc4fb80e919c901b662a87a3017a283c33b806f1406284c05a80af00da02541028727042e0b342a1853d004231043cd87cd00e627bc8aa8a070a22326c89a4073817a283c0398cce80d70254049806f1406284c3b28a1700d6289c40287d7218202f45078c550a2a326c3d18a1b11361f04432406b8902284c0378a0307321d9450b80bd141e094c41689ff135602cc05880af014a259c03589f7077a08a4198836506c203a4210819f0122288c4419153094627ec1f28e75086a42bc1a8820701a202e409c86190c92281c0708ee90bae401434d85fe8123284c0378a0307321d9450b80bd141e27fc240806b13ee0cc4114836506c2067c430874f135602944b38c550f621bc43d78c011f322d8c39c870f1b9a01a445b8b39125a401c48884ef011a1112035ca1300de280c04980910eca02f45078253014a01ac4b38457075227bc6368a2318aa14543d88dcd0de21ebc50d89fb116e30fc2488be507b60aa4126837b1a26045c4a4816309ee13344e54c3f817a283c31e8a1300de280c1cc8765142e1d3c4d5896718ae21dc1f287cd1f863e64450870f0e6612ac5fb46f1817a3cdc5074481942601bc501876504a627fc05980b1012601b40358481049a1bc46c889f7187e453a6c8c9ff0de2284c0378a0307321d9450b874f135602cc05880af014a01b4035896704520cc41b2836101d210840cf849d094a0f944418351069e288c20e80d10172082c1038c55078204dc3d78c0113de2d8c6e0870f16551bc6509806f14061d9450b80bd04a620b451380050fae27ec68f80bd016602c424e8d91094912064ff801d004207a424080bd141e27bc31e8a1300de280c1cc8765142e1d3c4d580a512ce037c37885f31eee3be42558fd900ce3e5479387d91e893f6606f806f017a283c4d580a512ce132448d89231d2a) (ReplayFast.packedGroup 6 0xf561ea809f0836007401084d900f249ee0b0866ea4f3139c3c2527790ce2b7c3f08adca4cb2be49328adaa4eb2bac8c8c9d915a62ba455c847788ee4642926d24d155d49ce1308ae4a4e32be455f869d15b1123e2478ab6a4932b4c34e8ab887ab0f544139248a49b2afc5788b8b15d549261ea924900421d3c26c841b09ae01ec2c085290ed21dd49269262a4df2b7c3868adca49b1acc87e866f07b20874050924ca4db2b6c30d8ac0a49b080c10f824f089620949268af924d72bc464a8aeaa4d349a456043d58e3a0f52934c19d15b5499e5778c5f15ad499633b85eaa4c743f43fe85b2a4c32af434e8ad687ab492401084c109b2106c26b80790a6a14dc1ea448f8d3a2b421eac01d0cce19bc36186b307aa2bfc92d885f01ca2254247848b0282497e51c8bb9156d496e92d8ae2a4bb19dc568525b95fe2b4433b92598bd6495e2eb8ab6a4ab495430d8621146d495655a86311465492638e9248a4a7298c5378a6d1a9629a2928c3311699493e33385ab10e94936704924b963a211433b8a92a4931b24923c41b0ccd491638e84d8a487104403e524186fa0e141bb90dc9fcb055c0c383e09d533f94411843f1d5148fe5ad8360a47b06cc0d683e2a4770c1c2375239835a033408c523780f201ec20e5235886a10dc58952338f9e1c343a887328fcb089c3f28734a3eb00648fa5231864e114c252522f99562aca916c341104548ae11d91fea4531d0c3a687670495489e0878616922f23fc19044478346451c0478917088d48960b58980a4471d9c3a24e7b873e39ea910c3070495487e20d853ca43b1b3c366806ca3fb11a4360887ca3c71e9465651739b9a423c7664e41956a2a842e18ff6941f06c41f18ddb059e0ab23a0c7410d9a3904438886d141e3f46124837b23fa18347174e418e821b343678e410222005c23391969c831d0436686cf1c8221dc23380729c831d0436286cf0ff639048f1894a8e831d048b98fd08e8300748f8874108ce11a48f24741a3e221f43a09170a2e745cc43e91d31ac2481c30b517388ce11a443791e323ca01cc04d917324370dc43a64fd197c62ddc43c92111c921084230846708d245ec8f18017015e3f444a752198216485e1d48378a42b0fcc6da521380ae09f2908c46708d2006a907c23d06f1482e1d6920aa41b1afc8305173803614048b9520b88d248260838378a40f141402351d38226474a8fec99306f645c48e991fd0085481631b86331461264e2348992a407141c6a8845d08be01ca900ca170e9147fe3b38748a3df141c22a845323dd47f6282874ca3f70e9c5d551f988960f728fbcb9b10bd47d600b801b132d47ce2d881b70616006283fd07f063209928f8c1110c2d47be00c91e4a3db1fcc3f88f44a3d7239c45b51e98d9e044c3a08616a3cf15748be51e58a0a141c00b8046a3c7091c00c87f91bed478600d80170032008a8efc2491e12185a8eec89710f1476e5db83cd1e0319cc780432d850a0a0c169832ca3b3173c38151d78746012c09151d58492119c1b951d38ff21fec7a251d1912e21d28b9ce410c2d436e35b9172857307ac17582b921b5473e1d981df0275473617d832aa3970ed424f84a10652061403e47e78fd21f9a791d05f1e4547261d48be888ef189434e8677109211dc5e251c78cd6199c0ab855500f9456e1fe909d08fa0d3c843825521b708cc8ad820c8dc30ff480b847f163a30ec16190db02de1b828e2c40f1bb1470e8e18a2f071628aa8e1c3a1071e29828e0ca3d07422a627f7c70b1fde1c028dfc75d10250f3e1e983cf067e0d041fb83f5165546f61e3878aa377015429d4ef788463bda8dcc2a5003146de3a687450eca14228dac7fb10ed46ce3868e52a363091c11c877ca35f102c204807ca35b1d9405251ab8822103c03e51a988960dca83fc2c520fd469e1c3833b044240e28d2c29d07b510561ec917480d701ac20a4b3f80d62cfa875c06b21d50046035801082cf01ac0b34f8980d63e22179c06b05e5402603590089e1301ac7844f0b80d63c2a71ec06b1c7900660358018802f01ac00b401b80d6006a720c06b1c8135460358d508f8b01ac3e24c2780d6309a5cdc06b17352d1e0358b4696e301ac5b8405580d6015202bc06b00ad2dae0358b6a80fb01ac03e4b4180d62d02592c06b16492d0e0358b42a3474684571882515c14686414882715e9467e03583db07ba0a840ab807ca33b01ac03680170036006402387468de70eb43794cf78c4e33da8cdc2d9043546661d68e769ed301ac00d8f689a6b01ac36486cb1a69465e43b8a1706f54656534822915a53bde1c58ef6a3271c1438485830b9d464634e85d70c4a19dc64d8dcd0dd2228c76f8869201a0bd44c0518f88463bda8c6c06b164a1e6a8c5c60f0c2e192408a466d80d6104420783d500fa2d1c2aa866c9ed701ac00d8f6a97b701ac1bb874917b61d128c4c5ab230f19c45c78667230b05fc8b44ddb836e376a8c1c3090495460650188b6a2ff10bc435517d8f3e1e6418282aaa2f701ac00c8017003625328bcc42322ef0e2c67c517586060aaa2b1c0a1054e158a2afc5a7097a157a2acc0210ab20ab28b9c06b0aaa01f434481510cd505163b5874481af2ce444e80d7028a031a5bfc76d16fd45c6088837aa2df0844718516d8ff621f28b5c7050e0e19042e75169835a))))) (q (q (q (ReplayFast.packedGroup 6 0x4d72721c7f71c854ea611b8202a74f0e141a853a5802e00644aa53a3957e2ee452053a1841e080a9cfc09d100a4dea9cecaeb15f24dac5c9539b8fee4e6614d879aa72f056c04b517d9bde307426c841b00f61e7c3c191b922f94e569ad9393847a0dcc1bd83ad25a54e463fd823f0e994e3e43e93890ccd4e36260841b0cce1ad492d538ba4ba2b8a9b4d36915c94e262d58d32a70f29dc2178a5ea5572a2c9558af8a70b10e45a65383a3721e6a9c0c29f0f3d4dfe3378e19003a45f29bdc15102b64dec03e537d835a056c1bd8201012d4dde33393770cdd4dee7658096a6f30dd41b9804304863d129bbc1b101954dd627585fea6e728cc3138a30a6d34da494f537184920dea9b7cad70c6228fa9b6ca790c7229fa9b5ca89087229ca9b4ca6b08722a029b3c5350a661c029b2ca8915d62bc453987e1163d3d3e5408429152913567a784d50b0e199a9b1d16922514d86544842915394d7e542842915314d7600b8160a6b701b47a2837aa68f0ccc955c3f307a11f062118a9482f71c740bd43d58fae1f44573417b87aa4d1c3e092ab02f619cc412930ea6b31acc2d952ab8e3a4aaa9a8c30305fa0b7a995c7a515313de622e8f78a5570f549a392ab0f8312ec3cf9297161e0f6433881b70f814aae0bd858709b614d49589347097212ec1ea867309824aac415868726564d643fe9351263e4d6c226801b0d8616ca9adcb47081e11bc181860f0cc20f829a8c45d26a24c7a9acd349263d4cae98f932b0c1d4d5e1c28a6aa6ab0a843cf52ab836e4aaa9a9c0b50c294d4622f860f0d864d3e00c92d6a69b1b149a48b6b10e94d2e36487f51bd94d26362860ea68f05ec9a2c71d18394d0e94b82a126831e6c3cf855b10094cfe5778a5915d24a84538533d8f4a29ba99dc2a105bd4a265778a5915d24a2454d53398f9e32b21eac71d07a94cde97e9313266b4bcc56053338cbe1e642d88804a663316c543532f871a2d3298bc01f0aba4c5a996c68900f94cae0db86c300de006c185874c9a972a8455a8abb1a962ae2974cc5b25d22112994c5d7157d1bee37d85b2a64f0ccc8344471813e11c2992ca7b01e628b2991c30b10e94c8657f800524fe17aa244c48909161c2298cc20301314c3631b861f14651f062d8801a87ab0f540bd93190cbe4c340db8c1d00421f0400d428b951229cc575828b14b54c765408bb7152911c60508470a557027c0d78d330ce10f560bd84c10836307400f83d5263a19c495586870ce61b14412931f95fe496298ed31102f54c6e2698844a63305ec20d8c1d003e4c5e1ea8670a62b2afc57a93138bae187c2f553118ce64c3e26992c3908a2b8a1eac17f035e05820bdc71d07aa05ec20d879f07b219ba94ac76910090f5638e817b07aa106c94a930d25861f0433352c388364b0a986c30b0f3105ee38e817aa5b72d4496d8666a617005c2d4911ca2b7427c8ad5309950e2bbc90a8af4a60f2bcc5588aed17fa2b02982caf114e62bac6918a5aa607185c307864b01694be654592f915f14bb657792ed15e943fe54190ff148d4c064018072a5ff261c5445085891642122dec57b0b794bf6543898715ed4bee4338a8b25f3485457950c794ca431c52652f795a62b5453492a114a14bd6544898715f14bce4c38a7aa5e32ac430e8ac0a5df2ac45608cc715d94bb65568ad71a962ba2975cb9712d94ba63d28a84a5cf1e9457952e5951e2a345c58a9699930ccc66452e3800a2a2a970c3e720d14b7e5458a9f14862bdc19989aaa5bb028423552db9a6612ec04d52d9870a29d296bc6c30036005c71352d58a02011a969c0cd022d4b4657887e115d538265408ae31c123652967ce271c210bde3b582f6a59b18b455a52c78cde057c41b8043215105ee1ea817b259a106c96352cd88364a5459092cb80364b2600b8954a54308a459a417b82f6106c210846325414b165828a7106fe2a6a0bdc17b25894b1e9558666a58b106c94a8421258a4a869508666a58b106c59092c3a2b219ba960cc5114fd456600d801713ce136220bc333006105ee20d866f2582199c955809d08b221c442f841702fa456426c40cb819605ea960c41b0cce4b04955c69925554b0635a92bca57f0ce42eb8d42a57b2b8c70492bb98a22b42933d26715e94ae606680b502f6050295bce09108d4ad63198aaaa567135c26d801f13cd4ac6299858109b54abe29484b909ad4ab61fe8a94a557108494f52a98c12142294ecaaf15e22bac5fe8abea4f70c7c54a44d39c122b8a1eac3d5004249ec94e872125464a9c00c815d036e19a469985550552134c3cd876510094a9e18392a58546080a951c46308ca006294ed27b07aa008420d84d70a52199c0db91f3003238bc94e52a18d324a7e4348ae4a53b06dc00c8463084243f493b527b8e3a49ea94dc86910ce1f5c9245299950e41a4516529786160c0c3cd527b8042136420d807924f549de93b8ae4a4f749ec94ac1b7035e19a293dc01d24f54a4e234846700314a460028a8082f705ec0b052798e9e1dc40028a79151629ec541927915094a3e1998bf087ab1c741ea528d95122bc48d98aeaa5172ba452c8a9b15de2bd4944c31f0f9e4a1e3d28814830304f409f818101c94a1657a8af114b629cc57592838f9e4a0638689f6a32b465452851d188ae474293fc5d714f549f629a85290c1d) (q (ReplayFast.packedGroup 6 0x516633783d70f3d515e0da80cea0ef1b2c0af8b4526153fee94f871d1ff60b3ca2b817b20ee4f7634c9272a71f08e41b98277040541dea29829d07b6103c20487790e9e4e8410f8239287d3fee16793dd02ae0574a2b801d0e3a4a7c0bd84c10ef21ddc29a85370a524d249c786990d921ad400c82a307b60f949c6907703ca03949ca8139a47204e47fd89fb1471515e167871d25b63abca2ad11d12a9514e333866b0af6055c03e54518e9e0a74a2283db043e46c4204943fa87e0f54433943d1776513e537842f153150fe5768af315f250fc5dd544d808601141be838506f226caa23c15d07c54916333857b24894abe2d685b10e994a7e38e82cf02f6130426c84d708364abc03d876d223a1e0c333821d288e2554a2486990d861acc2d8925b0e9a32946c7840d15ca29ac94f944b885e2a52a24d2a5048a0062a23c6c912aa4a9439e925ea88b0a74101544390f221dc3648e31100109ae135830ca883026404d8097260150fe3e89439153d50f654b842f14d922ce6da8c590f4a05d440a878b0f1a0b0438988b2a8772a5ca1cc3fd1b6950de14e807ca86b4a247248db5227b2a6489e8a56a8670aa41f15431846e4a92a17cad519362aeaa16c01904864a92a15c15d0d6e19a2952d2a5003150a687e809b284f1e649dd8804a78b4f1453853f7a7ee045a36ac0a10da95096572848f24e53fbe7f7923784920dca167c2cf0e3a135c3ba923728472b94a10c987150150763eb873899c34eec0518ce09fdf20f41d88feea46f507491b541f8ec61da426b541d904a0b3aa0dca53152a26fc535538b865e0b7a966ca97084629b291bc17b059e374c260871d09b2135c957807900f614d43ba9349259a221c43c8877246e1b2c835849f09460edc0f152cd9ba64b346a4cad1282a352455f52cd9ba64e2a734ce69259a2a829d6d3ad157d135626a8aea9ba722146e942cf8e3a0b3aa0cc4dd0f09505e3eb8cfea82b21241f98c3b14ed504e9a48d750b5e142a9ebc3f327ad340e5758abf15b2340c55753c787e64f1aa08c1071e89503e9898abea81b212442287a51a81324697194030fa2324443253858d62199a9b9ca8514ae4e145374d4fa6e6353c3158aa0a81705bc242403595e22aec01a8ad4a81301b47a28378a80f3c442f754059b2a2a0a710ce21189e2a12941caf715e62bb452e928314e9500e4c38a84a80303340214f0f9e1e2a2a9ffca890cee29fa932cf1124c94ff65418429152d4fde0da93f6a7f710bc53b5261a4c22bda9fcc7a51fe94c1e9838af6a7ef06b433453b3a76621929facaed15624f2456053f392de09e425140a38ab6028a14dc29b27e30c9416f538586720e349c253efa3724c629f6c77d27be4f84909904b23624fae8dc8202a097010c022904a80eb156c03a53e994fe1a7453d53e7872a2a7a9f2c24312f53d4e69b8a8b15f229d49558f5301760d429f1c09f273e1b1c3355213874e005c11e86ad064e040c90953e1a7be1adc9cf866aa7bf156c3598666a6331e6c50b931910094f76335866f0d9234ca9edc3cb033605229ecc4e116b54f5e53c8a7f1a062a0a9eaca7f15a646cc56a53d38e1e3d6a9e8ca51227a2a4a161c8190586204a5dccab5177228da986d30d157a188451f53cf952e44f452a53cd87a20f341768294a79729ec9d68c5aa793139c39c4e13802e055470953c787fa29da9e2ca6314da29bc5fe8a649ea73e9c423884907a20f2c2bb843711523d4a460c17d11814f0e137849c9c6f0fcc6da8e36a18f29ec5328a8f0846431a9e0c24306f54efe56a8b3515a50aae03b815501320aaa9dece5714194ebe53f8a0d131a2a4c8c78a68a75b19dc55a539b893e128c1d98d72a6ff009497b5367902a49ee93d8a52a4bf01cc71789e2859f3074167809f0f0634cc2aa9244a48f03dc4f94ffb957a3fec53842cfa48e0b3a064c0c90085491e60e841b26fe199a167cc1d02f6491c34c82cf0d6a1acc3588d330cde497c8bec779272a45f292fc69909b2456403c916926e245f65728e2115010b3e60e92470d3205ec1678779083619bc93986c90d8a4e547044ffba04e28fa704cd3724de14ce0188ab6859f0b3c26b876d25210b3e1678c1d248e1b243628d330cde4ddc26084d909ae456403c85350a6e43848b481e502722bfc92f44d58cee2b4a167c2cf183a382435b84d50cd614d42998ffa9c133824167939b02f64d9c34c86b322fa1de49d293af06024eb461893b4a7771e64182879ea2fb45f470453679c120b3c9cd8c1d02f613549b386670cd614d429988910ab615543818179093601f48b4935d06ea0a6c3cd87cd276d4ee61c2839b14554ede57293ab95022c7c535539b983a1ad459184d50cce19ac29a85330aaa1c0c0d2817926ba384e9cd807c859f38240bd917d1ce64eac709809f013a06d40d58805276e4ee444786990f360b3c16584a327694ee604e897ea76f1a64765879b09020dec9d653b595ca4ec67a788689c2738248be8e7327564ec47098df50db14ebe9d7879aa76338248be87770a5214d473993ab0c261a649d88111275b4eb457293b38fae2a0c70a8a6ca763382473993ab0d864e9434c809927064ebe3e693ad90ca2b929d4c29b275202629bfcc1d09b2106c03c807b26fd4eae7398e0922fa1ddc299852926961b2c60e84d9083601e433787990fee) (ReplayFast.packedGroup 6 0x3cec20d82cf003e12ec338817f22d205845d184c109b61db499b441b8e3a04e42c38f3b09ae19cc260841b09b614d43078e73262a1a2403e935526354c1630786451a2d136626c88250e3a04e42c384d709b21a1c26d85351e7619cc26092b18c1e4c7a26cc71d09ae05ec83b84d91ba639ca26cd3b50272161c38e84db20ee1dd426c8021003e14d4958841b09ae19cc0bd874f1ce619c4344916902c2027c04e81a5284e0934384883d111a2b941bc931d26094ed609c85870e3a106c26b86731ce61a2403e9355261d4e361fe8a9a9c47388c7875377949a2ae455d8a6504522eea9a2ca87176e2a6a990cbd10dfa4d22971caf9153a2bac8388a72a53f21143d28c3b153149e65dd873909ce2aaa5a9cc5912bd14a602380430c2913c63b1876909b5135e26b81390cc2161c0bd84f10d621b1436186c724f214d4294876f0eea184c7a2929116a62d7c5a34b5396a61a5a93cc1390b0e1c7426d4f758b862aba6a4d1af07bd13c626b882509e114de53c8cc7150513c6278817b09ae374c09c86610b0e19cc260869700ee06140c5871d09b61dd429b83dd1a9113c626b882509ae04e42c3817b0e3a13c436a84d909b61a5c01087750ed201dc99982ad217e4b8a70cc4a3107a1272278c71d09ae04e432f86990b0e307497284db27761da493944d789e23dd4362817b0272198470c8b4709ae4da45af84b90e3a4f7434c8ae51c4221943e689c4a4cb098456d8cd7156141ae36486cb236a006a7bac1391c321a1c57f867309821c7492c4b5f881e2d7a70cc4f1027219cc38e930e99232bfc933940f18b200d2587c9dd15aa29bc6e28f7489e3135c09c865f0b0e13045878b2f00ea4eec3e692e526d2006c36584f1284e1c7426d876d0ce6130499044f195fe1b2c34c82a1168e219493244d7a68a04e626b84bb0272209433384d709761dc409c817b09e2374c94f4537910e128c835887689e314dc26b84bb0ee204e46488e190e3a13c43ba92909c33324425d801f0e3a4ac427885350cde38640bc882f0e1513c604e84f099231a64972936924f2324497153698d861b1c00d52798ec6133493c52e3a5c60014979940319d629fa977c5b110054b9635986b700354ace9728a988a6f14dc26b84bb0ee24a7e38e92bca2fb0f948acd2b715c53fbe33b8a689f9b19dc56a453789ae12ec3c186b300361dc40bd81391ba619bc0ab853709761e0c359801b1ba619bc0ab86990e3a4ac441a8ae504c23fbc4a74c918ed649ca29bc53715ca14dc34c862090db0f6c17c849e8c43313c56f45378e42133c299d1af253e01f2278d2b30cdd09ce30e8621146104e626b84bb0272199a135c3a7278630c209cc4d7097212ec00f817b09821a6413584f10cde1e0c3b893771c3242f40bc885f0e3a4acc29a853704e61b24362888310da4564299874d049204e460dcfcd150114ce9378779272a34dc29942738f0619bc959827327ba1db464842738d321acc3588ae522fa1db413944f189e21b1438e938c8f831f0454044f189ae12ec337826b0ee21e0c0bd871d09e21a649da44f1803e38640bc90bd0d3213c41398ae489e313c444793f289e31a64359801b064e12741d3936884e7313ca01426b89ae12ec337815720ee007c072871d0f061a6425c802102f6130413986c90d8a1ad400d826b0ff643849c8874d20161dfc10c830105f6092429a8537099604e4977807c84d71ddc3bc84cb00fa103c191885f10da09aa139c4d7097619bc83b871d0ee21e0c25c802102f61304278807b09961ddca2183e5081a514c0ab900b0d321dfc3bb801f01ca09cc3618c1a84e71dfc3bb86990db21954957824104e604e2a29c4d7097212ec278871d09961ddc34c877f0f061acc60dc01b047e2b9460d874ca8870f6ca12c2ad283f0c04182874c89e3135c25d866f02ae41dc38e87710f061a6425c84a9004205ec260807d09b60ad4207851310be0f6c14c801b0b1e16c436186b315fe496444a8ae515c20984395876d0e9a092c55b93bd182e32cc2eb80e90bfe47242788bb91d3e249a9f8ca9915aa070c51e52f1a7221dfa977c3e505bd4b6e447939aa58f102494f494f989e253a94fc29927e14916538842f153546963198aa4a2372aac5738abb256a331a135c29904d60b7a83bc71d1055407616583da9ff70a641ed494f9532301453747718f06028c9dd801a8af74bc497744d789ae41dc33344d78af62094167894f1ff60f942bd817b0ee2407438e941f105e510c16c84d70eea087280ec57b1ff6507c34c871d24e53abe5378abb204e28f23b8ceaf223a026c4d1911b0ee24ada4a7cffb0af60b3c0bd8825129e4b6c8d29452929f3abc88e8783248a1b244a78e930031253e4d189550ee3257c3d280990e9e1d8c3b889571002253c3e78877195a4072922ceaf0f06446c6c783db054600642d685b10d861acc3a6871d2849446e757911d12be255488e89970e9e1d8c3b88957129e4b1c69189b29ff73fec167945920ef1c7420d4ffb859e05ec7fd945d0ccd3fee0bd82cf1af21c7488d94548af73fec94f82cf02f6491438e946128b215eca2f945720ee2552a30c71d02f60b3c7fd924528be51540bd82cf22364912a2fd0fd0cca50caa2ec57b233d515ea2c866528661a641f182a1054e01f40c3945d28ae4c2aa2ec9571812265aa2dd11b284d))) (q (q (ReplayFast.packedGroup 6 0x4dce0aa866a9a330f2c43382891a314cfe273886717621ce421d843d0e22441a99bc20112f54cb61f9833307954c563889006a61741a451d4f49844e3d227eacfd50cd54bde0d189eaa1ff291c1c68a5e89b31c6c26c4063a1fe4bdc0318a54a5ef4dcc3f08b1f00c62912011c71900454b8e8d791f8a5b71e541f052b590d221943eb943ca53f0f54433528986f60dcc1d493f6964f10245935245a48a2bda935cf69155d49960ab841ea20719947c4c4bf01313da633b8aa49e774c2c5a8496f9e762c82167d0dd01623da41678f6a804720a4011495788be117400c427187c60c340ae8018804704e41388f89004637244cb896f00ea255c94b81b723e93e2687e82a91c3a15542ad879b042601f44028157252e50ca011c271004601d44ab9297036e02c43eb8bac92af01d4a13855d0cbe1554a2b945a804709c409c80231b9225bc4ab89a328522bac15482130aaa1f5c8e3807d10ce108485f4957827209c40118dc912de50a44ab85550ab60aa4109879b238e01f44029297217d25be0af927516a219c49a192970aaa156c03e9315002d255e09c8dc901360264a148957100a15543eb879b10ce0a841668421238e01f483b82770ce6062c0c28c3b12de26da011ce1d00462bac3eb8867084249d44d18dc98aba12fc3cc85af284d008e70e8dc90045387687e82a90406156c3cd8309100937260af927516a219c421092970ce6156c43380171876113c76a40238046156c881809a8047509c2ae8047012e026402189572632185c3eb82a10046471c64d90771fd509c61e0827115f22bcc57687cf0e1a4b9c4d28a250e9e31646da908f1c3a1e2c0ba8569117623f47fc8b34984b13dc25f427187aa49ac68f827096f319ac33381570aa201f2138c27115d22bbc3868af50f4a0f546e483db161f0f946da429d974e199a138c71f04e20a743b983d50ffa04e43a7853302ae057403e8b79161e0f6c10183e5043e08dc00c854d0cce19cc2c185b309ba212439c8aea961f055c03e856502ba0f543fe874f05460f5c10080190b1e1534333867320ee160c93284f10b66137443381a3161e2bac3c28af0961f0f543a78867111e4a7c4248845187630c49f984050806494c6b98c25087e046c4b3878514322c3a5bcc15700fa057493a8b7907b60f947c48aeb15e2268c2a884bf09ba336a7c4d2891f120262944cf8912b6026c4ab895f15fa2ff48f04f898aa23e225bcc15700fa0ab41eb809905f2154433384bf0ce641dc26e92db253e3afc5754271853a1dcc09c821528a23ff40af815d25120f941eb840905aa2de4138804525ee4b8c11e92b4a5ef0f5497b823d2812155c7c4d0670ccd2de61ea87fd061a4ad497b912906e63e2402183ad0aae2de408b52f790ce36d4a2752899ffa05740af874f07b60a2414c82cb256a4a248948f890086155c33384bf0ce61c8415992d3214e4a7a944c15d02be0f549448864a56b2bac5788aaf18aa268c5fe855716f22afa944c3d510ce068c799928913ba266457392b512be29bc254801b1bca360c2c785571186199c45086731dc54a263d28c590f1a44ee339913aa4eb057c5a88ffd07ba19c483b818b0afa1a5a14ec29d24d71a64130449785120f6a14ec497053a31a60ae85339ffa4cb224bc3d51a3d0a7638f877d02721d3c14e8ae915ea2bbc94484970a663244996815700fa31a49529263843e2cd2634c5c70a9a199c931907709ba13ec6344c918812363ca2245338a664cb40af8157135a01f42a88667097e41dc26e84f718d32bfc56b8c69157914ce03d80771ffa14cc0af8b19263d125e225933e853b1df41ea81390e9e347c14e932d02ae01f464881e924d60064952942d10ca0b8410f8d8f250a391ca1f83e510920094433867325ee068c2e684970c32193c32092eb26ee1a9493a8db515cd49d639c8c950e6a00fc50c8a5714de207c80388c2892f1c0424b8702a4d70f542e3854d0b1a498c83b84dd09f649d43c2942e99230f5468f932d192249aa996c01107b93246170851307aa057c0ab809900fa12a42b285510cce12fc339907709ba13dc6489275099224743c2826110ce28644ee8ad51eda2aea935d32d055a2fd214ec74f07aa347c3be87fd027201ec03b829d053214cc1ed889107ca0b54186821f24d61df43a79435253e00940dd8673277e14e638385390e090a761ea8d1f1ffa057c996829d040600641ed821f07ca1024448926b286a4a7c01281bb0ce6199c2cf8707277d4cb61268b190162006c7a28f6b12be0dec38689f721b92c6658c809aa62b06cc98a531f802e3da298ac189019d4ac62eb8cf6a4a341dc8e3521786f626ca8d2d2971b4541de342932ca093185c084865c842f412410b5005817a185a57ec01b1e8a2bf23d6c44b242d088e20187ac83f7081c19a822303f53cee2ab809a983f155c00d472180f64012278c62f2349135e56d8af917a62a7a0bdc17b15f112ee16c841e859f0e3492842b38ce2057c14e8299008e140429a417b98762a7a09cc1390b0e136427884d70272161c33984c120ee1a1c25d82cf09ae05ec26c887920ee220c09c8859168e362443e93890ff245b439087650ece307c1978021056614d600d815d0ce10b3e09c82cf0d0e135c2c3867309821c7425dcf3b09b614d4958441b84423ba2167c4d909ae04e42c386730e3a) (ReplayFast.packedGroup 6 0x29dc6088a5ea9330e5454b5497968e1ef43459343248552562e69280a92717144094d9f8842367aa3ed47d0e055246247886499f7023c71c890519f5523e56c863d148152366048aeaa91716d440c54899c0a44ac4aa54878d62379aa42c4532725441e433882305e207d4883548392c609f2a40c67b108951fe16c91a4a82f2a74a0b8a88a8fb14ac307547b945a28bc5db8a40a8f321143d19342a8ef1a142e68700a7371034226939b07b951d6631922d9d2a48b4598547386820cfc598547180120cfc0f683cb07a2109c0a4546fa2ca055ca36c30307b93fae00d8feaa8d746bc22684a29ff33fe463b546982863322a33c3a722563814825546587ce0e5423e5463866629faa30caa10d3a2a92a2ec0ad014e28142738522a8b71ab496b54578f463652a2ac5f10bd60384646545381361582a28c8451b2a4ffa8f3c02123cd5116571925d18b5510e62d8a7e853f083c14f82dea87f0ecc0ef84a6a87b316c4a654358aba271aa07c529020a18429fbca8327eb2edc54b53f394f22edc54649af8cee26ba8a1d2752286005a9f7cff515354fb66288ad6a7c7057c93a8bb507c61b1c1538016a7bb43f46bc8555235d4f0e3708071886201c29cfcbb7150d30962ae8c24a71f46bc8cf5377868227ca9b2c0a90156120a9a0c0171ed5490e8cf91c524854cfe9de862f14194cae0028a82a5f347145a34eff9dfe219c17382f104bd4b7e1ed82a100f90c46200831110914aae01f803d0e6d4a0e5a391c6a50315542c652138aea2112609c405182501c66298070a3631a0482d8848896716642fb84b309dd46460d281e182f207827ebc44b07b53dee5298b6314d53d4e011882a9e9703a40924eb1822213dc0234e6f8c6629e23f0ca830fc22a12011c8290045043603a87890e1a2aa463d8ad280eb2b54737881280c71adc335402380c63ac43b9810d15f2008c5458aed13d22694512874f25f20ccc03a8fa71b2a316c3d187af1e963d4c3e687db0fb21e6c14492ab265a066c0b48b3a9ea72ac45768ac115ee189c9fa89611ba13d2e1d383ad25bd01d6011806325f23ac40868af9151613646ca8c5b0f4619cc6e480a319c215549f1871f00ea47d494b91289d63018c0118aed14ba2be45458af713d22694512833307320fcc1a880e101b2211c62d87af0bc63dec7ad410d80c62be40118a8b15da04341298a7506722bdc4f492d907e60d448578fa718b603642f1889910450436011806315ee4a0c3c0810c93af1a0433f8c62821b2a2c57c8a7514ba0e347d38aed06722d3421a89a5144a316c1f98d9516e609743d782071e963d4a031c0631d621dcc57484d915ea008c54387d723224a0499589d710ce33fc432842115361a649308d950f46372438f8373225246c47eb904b0ab60434909532b943a27844ce837d074e2a6c21486e093af4644758928106b2018c57487d700462a1c26c886719fe21942108a9b0d32381499589d7271e412a995c55d1b92450497dc67102fe4022940c06300464c228c8c06315d21f5c0118a87163e29c2758c0630046261c5434cd18206010a621c70f0e6522ce5418a47150a4a0452f40638046018c459877325ea261c3a785130ee6334426c897913f22a0c3eb88650d32423c43384210e321c7c6218eb125e6326c30f8a7f1ebe0dcc1bd80e91ada3f5c2aa855b232219cc34093e11e8a0b8433f8fe6a323505465e83a914593f5ea138ce10ce2027c3448fd69ebf25ec99b824326813ac603a852f8c2e14bc3084cd19a6e391c4c389bd13f22a0c5238a5f0fae27dc1148de51e82219438783650e7217f42cc8cd09167018c01184d90efa22cc7af87190e3e37241ac877d04a61d3c7588421085244a403a92fb26561f3476a879918b615543eb867327da4642995c25306b24bec758842110ca1a6462d86730cce028c3358555273e4e5203ac1110226010c9f7855b00ea289a97dc9e514422bac5578abf0fae3cf499f4eb186663ac27afc4d90e9e29e454187d70e321c7c6e4863310ce21942108699225203a46e88a7b0222044c4a68a270ab64fba621d1411b9219cc62148b38efa094c03180230e9e22cc69b8eb126d610e421d89b912ea27d45368a631f4e1f5c1f98d9518b618cc834868110ca15dc72d88b71fce16544588f5e9d63219c75883f31b2a1e8c68c48b3804634dc3be82530e9e25e44de89f9151229e45418a5f0fae0e14432908f1b06219c6f28f41085e18cc45986810cfe22ec59c89050e4e33ee19088189167423c3eb8ee31092211420287af1e6222dc7f3859511421ccc258851e84d7189c2738cfb1ba1018e011874f00c61dcc9b288b30ee60f54432869910ce33fc210912925f649349598c5b0ce619ac8b480cd035a42f40bc826aa5f71084894843d08761a643a785f3233204440898a27017a183c32e86db25f627945108aeb15e22abc45384e50f094bee21091290226044462d8d950ce619ac8b490bd02f209ac99548b387aa25e44de89f9151229e45418a8517fa1e94432881325f6170c2df85b9034622cc17688a6a6cb4ddc1ea936507e62c7c6da8a6ea76b0e14531537787aa26f44fc8a8914f22a0c5428a5f17fa1e94409886525f6170c2dc8441087e229a031c74f25ea018c1ac898728061e941ea897913f22a0c523870d1026219497d81a31b6a31643f2856f13fd)) (q (ReplayFast.packedGroup 6 0x21f494b889708b650f2a69d3831c260262a1ec019002e26bca1e54ad804621d4a568896a977156c38c87989c371c3470d54ad9aea52b47c184590a5e2bf2a59c55b138d47468e8887c853b0a74571531da63a21e2883c8790616441a9d2c203012d2e462ad89da853b008c5c8887910ea0c2c14e94b908b606bca59866aa6c713ac5ae429d8fea16ac269829ca63b0c2c7c1852f16d646247a24b9197222b8a93ece53151145e619c9178a4b747f42338c549723008c5c888892976008c5c8888926c61ddc3bc925b10de1fdc36d886124fa52fc4c88a1115022adc54a931d1f4e175c629867f0c3e19cc0349141128e4e940c7912901d232cca68d0970d5549f693e8c250a5e4e9408994bf932228445408a951dee29aa92dc023172222249b1925aa57706a40d9813ea4b721f44c88a1115022a5498e8ef70ce629ac8a091fd08ce4e928aec67322b92e465718b9109a64aea5c8cae30eee4d8c01194bf0fee1f343bc8add299e45049d28a8124b64974289874f1722212292dc66b035a14ba5c8c3f707ea21145c88a1124b61ebc45b891f099212c42558732a99f19cc7ed4b4b8aaa2d2aa66c45b10f952fe9b18023297e21f2a65c45910f90a7e04b8419041f083c101826f053d53260d7887ca98f19c49c0815b1345531622c845b18a9530e194849ca9830e9c24e81a706e952fe44b8459297b116ca5cc01b274952b622c8f831e894d8e0119363111252b4269926f29722b8aa5dc4d324de52e6a5986670a8a52dc4238a9707da2a0aa5bc8471c363502a59c67326394d8ea5684d324de1de401194b3296e4d8ca2894b4a6c721f42d58671164205fc9b154b7a4de134c43791d1257652d65448abf22a629caa59d4ad09a61ddc011852f09f6461c30785ab0c9221f48e880b50cd652c633992c2a80b501457554ad80461fd42ad94ad13b652be2c58666a95b156c01187f50f3152ae65e8abea953119493a8096859f108422b8459059d4d763358707034a05e49ae54a18cee5052a4dc57d0ce1525e1f9917aa92b0e7c6378e9d1d923b0c1038ee89dcb0fb47fa83cb0f463b924efc38d04520ce44ef545d8c3e2afaa2dca1528ba2802167c017059d4fce9f98aa6a8b31cdc1ae88229f9b3f3457853f395ba331c55b53e1882e2a82625ca8314f629e493f8c4aa2cb119c43b510788d231527cdca951fea2a027c1c6c5036606bc7a386709ea7497498e4f478a5e4012703c4631c7a026267dcd95163a29da155c2ab02c12da66638aea8ee315743b84959802e25625a4c6c510e92d0e22d86cb10f525fe55f93ad151e2edc53d4959934625344db89af176d1bde9f98aae8deb0414021441590e2105433841e1862632c2035c7db100e3e6c5894023804601ac57241db83260732035cf5300461ddc289877904a61d3c50889d515ba1f5c0358ad103b649bc56f8785166a35ec4b490550d460bc4455892d0966208c1ad910683b7008c3bc87771ea62b840358ad115ba1f5c4ea8a111322094c3a781e11c0e28e41cd81db08e61bd437b87a30f762c943de88151f0605944ac8a810f7e370c67d83ef057e34aa4acc1650f462054239839b13aa28444c88157238e4b8c34c8a6b0662423488b8cfb05820afc85746f78e9e008c3bc8f5315c22b743eb877700d62b440f08e0703b61bd42398a3907362754508899104a604e437b8a8106661efc6e18c7320aa33ec1f790688def37244bf8ce08deb28e41cd89d514222644339868b168e2e6c15a87bd01be25642f88a811f2a41544338ec31cb5078601187790eee3d4c0358add0fae014c0ed81e1164a07643de88650d32123c3248b4925064eaa0f0c0230ef21ddc7a98ae115ba1f5c0358ad103b607840ed8add0fae219456e87d70d32123c8a086491d12199c4bf93aa83c30ecc239805302362644339868b168e2e6c15a87bd06520a7c317813929422adc3248c2512aa0414a51813f28b64eaa0edcadd0fae225454a8cff15023784a4b885f22ca5162035cadd0fae275450882530e9e1b6c035926f15be21943c28b3512d216640d182f1114e17dc37b8d4280d72b743eb874f03b6078454a888b0dea1e8c5928de100d620540ee93ab061e2da237ac88b0d0e04e4a4a91f683c32b743eb8cff150237843438139292a07848d586f51b92028c28841db95ba1a1c3eb80530c9e3d1c54a8cff15024f843dd8b250f7a2d0c0ed91c70d321ac435986b722fe526c1d68a6aa7c31a1c09c949523561bd48cf8dc901464f848d2846f216a1442a53c8211d813786592868d1bc125fe2aa897ea8fb105c55e5327871610b467c4de1968637827d9ca3d264e2a120f0c1391f6607824bfc0a31736467c227897e8def0cc488346f59b924f84051885f233e46949a180191e764a0c02086f50dee14ea4bfcb9b10be467c8d2848b00de4d0c00c8f3b008225fa7d9c88b292a190442f91ab1701078609c8c25292a1ac432093e10cd60784a3e495985422cbc194829f0542528c16f8959040a0e6c7d988a2a94b0e6c51654a38542449a921c301040209424bfc21b04fa0c9c2468805248625faa50c69d17824194374816b0625527e7298a7ea8b73a240e9945aa93b057c04d4f478766014c343888b03be193c58685391e8e1acc35b911324623d128b2c555235537860ab8de122c9526e09f91131e8a11748cf4d659aca) (ReplayFast.packedGroup 6 0x291c54286f70f9e1e946568a76853b0404127829d00461d3c3b9871f134227945108aeb15122abc5788bfd0f9e1c341998abf104617647438cdb09ba4d248c386450a8a29043c88e1b073631cc15e829128e91c7e14e87730202093c0118f011dd61c7c44488791f6710845f8471f8046093c080829d0ee61c6438f8f011f663bac20c9013278a2fc421192b2a0272c4480985ab18c220049ca830505fe19ac16f9076a027199c803c67325d13ece7758cf918c220047f0830505fe10641f982df20ee199c05e93490c8a3dae6da8fb29dd70cbc7758cf918c23f82780c87510fa22242108eeb17e30ccc9748f0117e13bae5428dd1a87229da5b4c5af0b5612fc04d4b3d8f4a386a588c09f013a200237bc88916ed13663228114865f2a0c53c8a7b17fa2a12080c24f0db60a7426c80230e9e04043be86f70e321c7c58887cd0fee401c19789a114422a2452d8c55031e14dc765839906660ad454e831f1fee0f9c7608815090a15c48348b3c865f1fdc3e68dd10a6e0ad4765832f1c92106416f8797266e199c82486710ce64c5c0d6837b1a6e2da48634ecb9112438a6e8c01b22f602c400b801923c2525c7b58945006e24641cc8d9520f60d4401887af01b203849e942cfa0121e4c34482ce96d33ccc42287af1092391c9fb83f30c3e2da2672c4211cf51bde3fa855b053f52cc137d0770ccd040614e824f09b2008c3a782530ee61c646468b110f9a1fdc08089a113ca28845758a89155e315431985371d960ad42878abf1396139c5d894c71e461ce4388870f0f2e087c9d08097016e2cc444c8eeb18c504060118b110fee0a7438c8c8d0ee6093c26c8ce50a6e01ec2e78ecb0a1e272c8248797020219ac9ae815b11120a7a080cb1100460a7438c874f049e1dcc64687f719ca14dc26c8ecb0a1e272c82487970f9a1c7c339901310f2222437f84190cc60b7c0dc826f01d24e8404b8101261a1bdc9fb88491ba20fcc53d50498ce24e049cb501388b65052765cf8317a23b2c05e86710cce06b47a3c6fd17a93b2e30b93212025339600d8a171e8a45ec058949715fa005c00c924106660d448f08945006e246401880d901c23654388870f16571ec43d78b2a9623008c14e8719191a093c43a887d0f321e6c44492970aaa15741448f471512315492d833326f614dc0d98ce5258a3b2c1a88b11012d3d1e011887d08423d1c7c1937b0a6e06cc3358ecb0ce6025c62d80cf14f603448324f47a65a45ea646c7f51be914de83b90db0ccd0b3e0a88668849f0a7401182cf049e1c6438f8c8d0efa4124630880110f20274182830905fe38c444b8f4710f214bc1458043144e13dc2a285512692462c3248373090e0df416f807d0a6e05944f28a2115d62a2452d8af11482386c1998d43199e1e9c4f7504999f23d1e29b8c9f957e175c9464c8d853a093c16787cd00461d3c3b98c9f19f2318440088790612225c6188d370a6e26844f28a2115d62a2456c8aaf15e229cc74385c30e1a0e146c182c310463b0c6464cf98b5e462264fd24d29ae4ba229bd2e90ce613547e686670f4a37b2145c0cd193e19c42be866a849f0b3c3e6829d09b2008c3a787f50fee14dc3b9871f1d16401c57f8f470a2241241278abf134227945108aeb15122b6462a8a5b031e45742eb83991a6e29cc145822913ee10d41b280f72959093e57f87f70fea1f349e58d0322ba093c67c86730cce19ac3cb815b274933e67238d37288621244228f3319f20b243d78c5b16d3305c4de8a4714be3e64018905b16d145762348d4723b9412632c91baa00f30942978f45035a043c08980430ce2093c3cb82029e8f450448bc721122d340e00d943c96d3401c45b4537859e008c3fb87f50f9a0a743a7877d04a613c46818537157e2da45758c55155e29cc6e8846922b914de14e84d9059e008c3fa87f70efa340c28789cb0e321d3c2e987cd287a41249e585370ce649ac26a86670cd64a04273879702a2056c39c807d012e087c9d045378e9e13c49e5945b1092510c1f282ef1e8e33e49eb8c5b0a6d33e679b8a828a6f00b469b84f114f214dc52f84c30d360e141358cf89e8f116c862826f2981340e6818afd0e42199c33581ad1e8d45760749128a093225ca0a915d10f1340e0118afd1f06245c28590492825245e2ae914125f6479a167c29d004647441678d03122e1dcc9424917859e2bac6818af10f9e1c34544802323a229cc19c8ad913ca26843a7877d155e094c2e188751046225c2ec82c310322cd46c18473245a0b9448b4ded8a8a386a681c2cf004647445398d0314b60e3457582290efa2a2419c8ad9144227944d08ded169a2c0455f8437086a175c1b280f7104652b63878711113a27cc7b685fe9a070b3c01191d114e60a743a782530ee652eca568b69955e2bac55f84e715b2170c31c8a2113ca268466080f901e603dc681852316d2130c026869b16b622b439b937f8e222cc2167c02323a20a743a794d50ee60b3c45983f326fd34b627d9348916722cc54187cf15090b3e14e94d50ee6008c8e88d2d10ea21f444b845b059d34b62ad87a10f320a243d18d2d108a19cc9ff8fef0cd20ce40a183d29bdb52b427d8e8b1bd9535e93593ad09aa2e2c7e654d5a9aa1d3c974867309aa3f3433387a50f9e151408654d5853a136401194bb295a143c4e5871910ea)))) (q (q (q (ReplayFast.packedGroup 6 0x274e56e945b13a639f6442924c93a72a0454a83ed15ba040441f8e7d06b20ebc4e94e7d86fa2a04535928d06721f041dc94968e3f4934a2d8dd30e3e21d24e9c9d31cfa294aa56c651292f2d3c51c4d53954e175c6a9548588460ce41c48b4e9293252451650058c8e2bf40d781b3200a19c24c1c0170036289c70480790afa260aa2dd45b15a151d61da9290a8b72b8c7edc6771fb550f632980531ce63a2c2a14c87990e29a2a09c37f0dc1478e26a91e2a7ef02d433553f58f9a326a9f7d44315b14f5e65e8a2ca50337fc54e51e395064fd45754f839b3204da297cdff1471040608088250a5d3ca654a8a8115ca2b447948a388a5f0404413852f15b9331e5418aeb09aa316a61cce5b10cd14be08088270a5d2d0e54791e3157520f643a87f5220d14be0808b43107a30e466387750a5e191c3078fc5110e4a32663cf83020130e641e8b43187204043ba8d37156e175c6a18adf23124a3261ccae3107a34dc5a181010e9e2a045538a6b156e139c1f98cdb15be462454a837f1ea6374c4428e1310ea1fdc23581a92326194461c8a38907b2d0c080874f230a20f46638dd3110a108443a871f0eea2a045298f0515291c7e2348467154e2adc2738cdb15be1fd4908871e907b0404940852f0c8e0444089860f09f613dc7e28f450a5220f4233889ea5030404940877d107621e46898cbb08d22bf2663cf5315c52d0e08094230eea331c5a193d323764f5c9f6d4cf15c54f5e88493df0b9d4f4e56f8aa717162ada663c10128461dd466388350ef94e96572934527554e063358667017a4c0a926d24d15c94d768dd866b27be173c9ae809d29094dee4c38ae4a6c31f5c57c53458fae2b9299bca8915f22b645208a9d26c237fa98ed4ab14814bee2c587ca998f331c57252dd958232f452152d386561292946d41b15014a2e1ea87cf15e54a06080877d10760aba92dc59f24af15e42e74f838efa20ec43c82af10ea3e0c65d830b15f949363eb922d950233fc54a51bb8aaa1a143335189910e21e443a845908b61fd4a5c5185910e2dda663ce69198e2a9a831cadf1e8f2b446758ab69d6b07f40224cd98bae29323bec77d0c21331e55b848f198d2d0e3218bd50efb183c05e915c855f21d47a38878841f2c445a1410180461d3c08082af041e2bbc831877d0ee62ab466c8aef15ea1e949768eb510ea2f447a3ccf918c13ad6543888927dd37b69c2915d1e8d336657487cf19b22af23bec101041e2bbc8318af50f4a2ba4011874f0efa3ad42978ded22bb199c8c286709d6b2af45778af50f4a2ba4543928b0bae4fb437b8eb514e1418e41482ae8833085416f420f855e20a40808af50046083c8318b2308321fdc98f8ecb15ae455633b9330a0c7040433989ada6622bd220cc101055e083c01194bb0832533498f4419a996008a107c2af0202008c83187f50fee4c7c8aa91410cd6199c0ad81510aaa1e4c3cb89ad00fa084c20c820f2715418e0808a9b15ea2a1c011915522822c8c33586670aaa3fd43d19062a2ab040457a8673268944a64418878a18f03dc1b15063a6f6534c98f42af82022b8214ec45908b64c7a080c02302020a742f28829055d41266378a98a027333c5174fb394fe29dc0e18a2c9c1316ac2b045e5a0c21a1c4408e08855f1ddc14e810100460abc2f28883263a306a704c6670b56318443c4c1ba4de3eca2f2c29d055e2c443bb8c1b0bca19ac33385ab2026382260dc29d055e2c443bc87770046179433586670b56318440093930cce19ac297810b01d245a403c856109ee4d2430c8c1a8bcb0abc3bb829d0202008c339904915fe4964540926f0666394c54a839507ce17941a8504990a64c7260dcad11472070c54a42af8202008c43a888310a619ac0a182af1167306c45950138a5e45a40668079231613dc2b042af8046040443a88530cce19ac43e915f11060a74937877716ea307c1578fb39502495c72942af8a5e04441b89169008601dc1578203040a2a046378a949ed72a641c58a6e9e031f3c55c4e3780622a3a459ca811a6e22ca709c09f25b92dd6233887c90bb027c00f855702c219c214ec101053a20a43bc42ab815e31bc8bd429d820220a4080802305561fd43fb829d110652f443c429d80460aac3fb87f50202217433591410cce050c2aa87930f2e2dd4540829d22be083c42a8878853b02bc14e8cc8841f05440ad807d041e025a5bacb75142e005c7a290bd06f621bc42f4b75a2be06b4894485d8202008c5a3885310b6217443c824f8842093c54048b3857a0f32171c47d08fe0b8c0c88b748e3f4a4c9644539910621d2155c101004621d443e885310a23cd433591411646457c3cd85551c264e0c15542bd8f8229aa14ec0af08464372127ca95066631bc1f39465040a0f2c18791548203008c3a7824f0db6040414e877d0a260af44d089e514422bac5448a5b15e24a143e7870d0dee2a741cf831f1fee205466d87e50ae21ea42c885c5126a24dc45f8b39084e418a15ec24f053a1df408080230e9e0af438f87cd162214e49748d950ce6199c33585ab028631844008a171c6e0dec459916925a605e432787030b6a1e94775ca571fee2a6229cc74f057a222497486730a720fcc0ef8f6a9c6f365469b8e37267922ce320852f216a4d2408883bf09ee227c023471f9f6621f215ec8b31506) (ReplayFast.packedGroup 6 0x191c4aa8eb1254211749f154eb90b246ac2aa911ca9d301bc1bb5079820a057c3098bb50a15194e252849f0306078a107c20f104e2ada107c82729d220b414e86532a3a221c2288879041e21dc3648a171002546418288250bae53ac5698ad520f229a2a75c4d308a23d741ed83e51fd1194e41394e9105a0a74412951d110e114443c94eb168a53eca8686992a2e006c7f58f451a4e005c4dd90150082256c86783b70ca60602a8ec82715ca5474568551f81d22f02a8ecd9d15b9546e2ad866eaa330eac62354a9aa2e52a48f04ce399c60d8299ccadd152a294c56f8755267130fe56e8ad115c630fc5535511aa222bb2a8bcb4500324a8ca7a5333969601f25b2c7cb25f62d92670c55d19c237249dd93331ce502463d18090aa2b0c0413f551380f201dc3e4551195e629d48228a5caa1f4cf462850938ea6424aa86cb4506d653d40584d2780da3d1469390dc9edb0ff43ed937b19d2202440387b10f5e11f43738b391dea3db220ac4150f41542e7fe82acaa13170c66f8818a9ff32f480080ed29fd310e2758c42aa0f22b4631804f04160992a82d2390279540e07b8c84aa031e8c3d28ad5168a32347038feaa9ff19d472a54fd82ae0f8aa7dc6cb08ca21e2a74c82729d13ace3d78eb2838b19e40e286e8a9f3070437654f7862e2052703c46529e92d16703815f168953d60ae9433295153ce23192cba546119496554a9813a1b2ca7794a8a9e3118c23280aea9df157429a4e078fee0a9c70394ed8aba1e82a75c6c906d6156c3fa8b210ce21c8497d83d90f3953a641691a3152a497461d54e78e424bea6c8cddb1ffa364406754e590d2219421087cd1c79538e0f2818328dd538604e815d0cd619c42be8dfd0e421a5c1f08189228653842b08021055953862ae82a9012d491e07c9246a9bf19448894e43850e0a0c17d82508cbf197c5a388571c8551f65ae8b34853b0a7434c93b115d251f435a8c0915ed51f69d8947ca2ab455457a5445875a483a9d8c29d288a346435a86992762537c7a694e1104e2adc4dd8aa6a9c3223432689871adf0ed46b753b18d321ad47a688272761105e20b8a82a9bf209c56e4fff80aa3ffaa6eca9f1f76290aa6dca951f7628e2a22c8251a32209ca2254d990522afaa6bc017003600644138954a9972a1454493ff18b131b622c8c6ca7974f2c55f54bd948632bc53a495b802e006c00c895aa5af433c6898a3c9a33209c540429d87122ba4a5e94cb25ae2a1c570870d10522bd45778abd053a2bdca2b83f3143a267419989e120a634644238c13211e1ebc72d429d950e0fcc14e4b2d8ce641dc2f68ee3056a2cb2a6ac329042a288a14ec889108e1e8c646829d10f1532ea6594d39082468a382c64f03aa1c12a65c38925ae2bd4a658a9aa99f134403e54cb87122ba454389e1143a267462987110e1e3e9ca6554cd8b3a164c40b54cb87ce0ccca63cc3b0cfe530663188b71662239c06c835106aa0e4410654bd871251f6a3e8a86a92f2cc446d891b292e15b42e184c8a8fb2b84414910d15ad4b5e1c4947d150d22d607086790bd91fa63f488b4a1eb3e9c87a426b8eae09aa920cf4524814a8636392d69fa3119c7e851d78c7e475a507c1b7141d41163aa92a097c70cdc822455f8fde2d248178be310ea1b3c2af54138fde221443a86b50d7e21dc0db855f80de1d3403983030f424a5c2bf855ea47f0d8c07c80f7247d078630d81e081af3c9406b4ecd9e663b3287dc62521f53bb60568eeca73710bca0949df8eb2277a8a1c15f22854e4e193939a977349545dc4f238c3a3c8a920c06d24814c16282930490db113443652b9835a4ae29bec09d272540a60d7937c9fa31fec7e84a0f813a283a5fbc795205120ce5fb8832967f0aa459f50cb8c36432a115c71104550b3e35b82cea977115461847e58e1a1f920e1c6310385461e3629186a62f0e5481950458bb641125c0c88b17013c2e1248f0a9c0f1fdc7034ecb8d823b2a945c72b251507ee38881faa5534c5c8a05231874e48c27c3c3991f0d3c261248f089c470f0471150e98d6a41826a7c82d1a9d422e2d692a88ab302842ac45678ace422a0d2c1a521d143ae16e90eaa95b2ce46318b1304562cc2511c3b31445525e2eb8c450dce1bbc34f81caa6eb318c7748b310d3e4dd29e9cf95099131f615f82c718fa1b9440d4ec7884e3b1a9d2c0e10cf241929bdc0a9015612129aec69f03821ba2115c7db04561cd284ec7db213a1cd2946c7d916254936234917aa31320a455b518590522b7a886cf3715e90e264128388a1cb49bc41150858c22439430b47c78afe1f1a758c6470c223ac43074389904e0e22649c5df1925035606a8b309f8b194c8864c278ca2309a73ec5c51031309e1dc883e837b297c0de8a2c93a70f9c1998fba8913384c43e438995c6516c08083890c8612244e9888d107e0ed4a1149d3a8b60e242448a8115ba2a54572934519fd122632186111c0622147e24389a8b604041c4888d15ba2a0424489d3230a4f4ca67935d26f5274e55b8aa709ce1d4c9d28cdb23122b7a244c88d0c9a122441f8ae5076a261a38fc88d0ca20edc41f4489911a193441f83b7076a01546e98c271d96116484284890a7e172c00d8c1c8713516c56e8ab713a619345538753071229ac73e871e8713194451c8a9515020ce43e083892959)) (q (ReplayFast.packedGroup 6 0x77c32891130ef71dec13d84a4a6f30edc0ef94dea6730a84804879e9aa729ac56e8ab71aa628e2950c5d714c948f634291af200a113c22694b922a310845c887cd10ce2b92802d077294635e45aa4fdb8662454259fcb510cce4f7c8e38b5500322cfc8d282d91c39265e4d189b3123200dc4db89452736265a61fc55d228241dc875935496ab25542ae91410d0a136c4ed89cb16d2143a5a4d00d08fd20ce9a182a121d60f82418c52902ba49d4a1980968a53027404f94ee80c7057422f8ffd20ee018a13ac4d32671083e10782750d8a0e24362882510662d544188b4910f2118c2308b6b0a5240125aac09f16aa1194a7a8b108ca7027ca7045298b562e7a13ac20f04ea14a41c486c30d8e30fc41388250d3251d4a5c865315a24ecc5458f3715f1194e323942308a60dd41b9860d047a0bec02a853f105e194a61fc827104a083c29483890d8e1b0c13a9475297230fc7ed84531c0a0dcc9bc8301061253b27edcad11fb64e727afc0df06a937261c183608a5320b44128529104e2b442698c51234535de4cc89dd14322cea612c99113aa284459d489f8b161f22305c0470086185a294c20f113e191c412860b04ea14a436186c71aee209ca5c844d054e36b49c78a1700f6155410e879f254a162461292ce8a53191c307861109f613dc29482a9247a209ca5c844d1ebe36b4593821d1c6114a629480c927c611348a14d778d8e1b0c9f1844d002d227e412882704ea083c6e4889e8c17083c13a8825076a182c41393dd0d861b1c9508c3f0c8e1dd43fe94b9089a0c9ca1e8d77054608dc1384d779aee057c7fe83e304365452a1ec05314460a144b181fd23360f6a950c20f27ba209c13a88251b931b1c3618ad129724a842268dc928bd4f76413882527ba227c61f53dd904e083c13a88250c16191c3ba8c570c2250f405a8533089e4da622694b8913f20944138275041e227c9b482a921fa4f743cd855b089a2012a36ca73066229cc52093818706333a950cad12972113415393e312aa2cbc6e4c7a32541135657584d5108925ee04f809d02ba025c29a82ad0afa352244fc20f1ce6182c13a938129ce37244aa93e302be113c2268bb515f9182e13a844b104a083c1d58be9022638141b988270c161b0c3069409142e4de41808dad07b60f8c8d78665097e132c61f460b8c1609d42258825104e0eac1078be90226227c1b9897b187d41e61f29078913f191c7588c57113e00624bdd38f00f615548e3858b21fa25ea305c20f04ea0eac5f48113089638141b9860b1b7644ac036904b0aae1404338866702ae209434b85830b0e16cc4e587fca847042c1d894e91ced4b56a3683e08473191c1d7860b047236ec62b908582263d126bbce27022a35da83cd25d10912e7e98186708473182c1d78b9f0c2e42141ba82390ce2117c037815f25a9182e1d78dbb20f20ebc6dd860aa26b17642f88069124613226cdc60f0c22366c27d9134a7f718b43188a30a69f183c30880bd19c1160661d8a728a7f150429f85810ba135f61b18e6327f5224e53f8a93146e0f9c7dd4275904e2b9413a83890d324ad413a8893104e508a449c8251126083c13a83890d8e1b0c1d788271afa52e461f823d06ee042c02b837306060bf418592970f4209f416d866516c90cb6036832c84eb209413a882725794a866288ae2a26b02d4770c6711dc219aa6bec3af1af93d2e7a586168c171b0c363860b00da2e7a83cc6c30d8e4d3a6ddc45d1b75085610a87289b37183c30884bd19c302d4338483988ba117ca5c427584ea209c7ae884115a2083c41c864720f2366c4aa8ce1226a41e43088c572a3204247a28f5f29ce199c5fb866a9ebf38748d28eb585b20872670c20f0c8e4a84a7395270c22315c333866b02262fdc7a2483984ea209c7ae884115a2083ca8e8ce11d6a255441c8f5f226b1b0c3638019226a54827afc20f26d238747af821d0e424e029b4d4e70cd6199c0ae855b17ee2bf27afc2a91ebe43f43cd83730ab60c2c4024eb5841e209c7ae951d19c221049f1815f176a20e4285936915ca3ad434c92b49d6b083c0af8bb52702185c9138eb4aa3b209c7ae884115a2083c6cd951d2a45549e36186c7285a549616d821c9c2f183c05e86669b37209c7ae8ce1041d09d67ae88411126209c1078e170c8e366c6be83af19c241e471382a92a321b0c3638019046e4e8410195210f9616142c48274aa434a5ca2f55198c22315ca708114a0f34f8c0af8bb520f21b1ca908016a0f3057c5da861116a2538475acdfd29ce46947a24e179eba209c4208ad1041e41e402b8ce12a4a385c41c8835226a0aa400e8e1d21fa1e6c75a855b100a522617f82849c2f0074107951929ce52249c086c30d8e142c70b548985520ebca44823912ae4e8436191c6aa4b2554a9193e302be2ed441c883526d2390c4b1919b224d4da6088845d08be01b41bb4ce19082157467094e7228219bc9b48157054e1e8418583db083f0b7420f552392aa4f8c0af8bb50a16183c30986c71e8a54861539297224e51fe16e8b64a0f33d74420882715a2083c32583b928fe41e4a8ed1352a330aa487e879b0ab602f4402830b28be183aa3fc55d19c2539c8a0866f0f064da46cc94e3027618344e5858909b541e683c8954a543083c67092a10552387487e879b043a156ca3f8804a543) (ReplayFast.packedGroup 6 0x2d4462b899716aa510470786669c3f41e45714e1d95422a946758aaa9c1f02842d582710a9a169c652876b235e44643a64c5798ae369e413906315c9315e335815d0ef62d440319141238e10246bc8045008e278c04c8749252a1d8c380477b80c6209c3bd8c57104a49d4a738e731c1e027c2838def0c1e185c6d3864b022a20d46514e0f80c61dec4129275104e39cc62b94e71b36369ca708dfd1d264c026d3c7212882481c25f857d0d2e509485f4d9ba4ea20c481f8d53803600643054c5796a2199c3358c570a0e2d542d59303194a182a62bcb510cd620940ab815d18ae4c049ee83db09765124648d2070c1e20d44254c578cd6055c0ae866716a245042aa860b233e2fde25d94488ef71dec4138063104a2fdc3398c3f261d2fde4128bf6987f37bc97c94e697ef209c031877b132e286a59fcb3f18222a525aac0a1013e307c3334b3f94ca29a434e8e1e95fb0cc4535499796a21fc48a08e3d01351dee4138063104a49d4a7089970ed21deca738dfd0e160f6c980884b0546435a3bdc063132e1da42998157104a538493a877b2602212c9ee84f9008e0f6c25d8fd8932f20944138afd0ce6539c4cb930e95fb2094413877b1437134c9258ae28e1749d4418903f00360064023870a932f49d44138063106240fc4b1c01b0e01212e3a487430612200a3e5c76b1b4d1dee93a882700c620c48a087010ed21c2c02387759c7a1fcc00c470ba402497a380c50924be1be63f994b88af7200c17b450f9db62b6a1c4cadf0fa22b92192c745048a0804a23919c85671d3492f8201288d09d63a48a170e85083e3b5850916da083a138c5ab0b4e1d0a11cc7450b5e1d22107c509008a1d22031c0631eba209c412820f0d6a221443a83891ba6406ca7987f50b56134c3338a950ce633a2031c20f105a018c9d886b10711018e4138825041e018c35886431c0618442868239111a09c462b94771e8a11342bd42718d6218442868e17017a1a1483b91af05660f6c225844d269e2bf40ef85a10e1108e6031820f0c861ac41928c570c2214347a282391c0613dc413882504e2108491d8e0d05fa09d46cd92650eea0ee450d4275907249449a189db00ee107c5aa42718d6218442868f4524ea265c30587fd054609c411b82748a1b05740d985328473209475882390226255ca1682cd29d20f6a192c20f00c61ac470180bd0ce205743218e1720ee19cc4138825064a2dac4e3930e864b20943588e03017a190c70b9077056619cc41383db132e0f94269884b15c5018e413820f00c62234286850f0d321acc35b87010c9a29aca5c83250df220dc43691af0d0a1c2c0ef911c8e03209c9b4882714d64e7488e450f80c6083c4468827104a143c32694770af6113c22694b90b961c043398c9120ed15ee8d7853324ea14dc1ed815d02ae1ff43e189628a6f20e49c7450f80c6209c412820f0a1e10842279277247a2cfa287c20f00c6209c286853302ba4e746a9450d841e223422583ab17d20dcc29b850d0d661adca04450d8756112c107888d0a1a143c0ef864f28ee46bc250453786020bec1f184a503be0252287c3ab0896083c44688270a6614346cc871f03be19443bd81408a1b14cc04a837480c7209c10780630d3249cc41386b7104a1acca5c850f054e143479395231c1a1f2a286c3db07c6055c3308665083e41f2031c8270a6e3ffc29b882700c6108493b4063841e209403188270a6e1ff4286853324ea15ec413882504e915ee1d7939526fa44ac9ac89548a6f209c412820f0af620e44cb85372a460c2c3e5c7cb05ba276c5aacbf725a9265e41c853324ea055c8cf8c3f083e12ec70e8954907301ec34291c68af7083c4138f5d0af620e49ef867328f241da2bdc20f104a018c28688270a66055c6cc857b132e4f7c2ad868520ee467c20f9354932f52e41538dad07b6285ca77457b8c9a1dd41d79395107e0dd49ef86ff1f8a0252286c827041e143434c86b30d6e15eca5c92b504c2143e22e8dad054e285c5fa837b06e60ec4707450d904a209c571850d09a62c7454a450d841e20944139005132e143428791512281265e9618b551e4e14dca9184db054e1f2c16d82dd13964a9c893899696ab49d4a7a8b55167e35e471e9151142e53b2961d2c31e4e14dca9184db054e1f2c16d82dd1396449c9d452c3a4ea53d45aa8b3f055238f483b9151142e4e82802c20f104a209c0318b3f0d1241dc15091511072401493a841f097630fc98c5151a0ee0a84344868522a2156c802841f0f3d499694f951084e309c41ed83e305aa49927ffca6b15ca512c94f4c91a5861e8c9a184d28df322343268d6f0e3e3ffa192c5cd0df246bc192946f00f9258e4b1807d19224b1c4aa93592971447655b902714713c9e342855528563834793846ea0fb44743b8942890671c343c5453788de1adc0ae907d106614daa91d297268611bc83b86b7238d54862a8858caa3b2b0453a8deb1485546600d8019002e02bca1c895eaa2b1d5465653598b9613d460f9358a87750ec57354fd9632133404d54f58d6e20c2a77d275014230fc04c94eda54a53a616694dfa9fa12eaa3ac37b28d702541f1545f9ff601f25bcd07716f150f604e80a1060a285c1f183db0502055c25d5423958229d48138a42a7bb2d44151829916f20262192c32528d54e76446871f076e))) (q (q (ReplayFast.packedGroup 6 0x1d8c14f821d12c6278c5a0d03f0fe60a9c3d0866528fe4b524f1c6b72971258e10e86b700c6107c3b1829f0d324c044b1873f132e20dc22e8372932f2b8c2698b1d129e2a7a4b1c41f00c61d8c3e181390e130a7c10e941f0e122fd488183e28e132da44cb441f883e0a7c10e80630e12258c36c82751b364f8c90349638e12107c031821d02ba06dc38580450aba1e0c6fe83dc8e1706d40db8d908e13107c14f821d00c6212c384809d0daa0b7c6cd8bf5240d1c26031829f043a4c040ae81b70af7542c1f1441f80c60a7c10e86b704ea366c2988535104e107a29ac7f3054e1e845fa855d008d14c635b92e50977005c022441f80c60a7c10e86b71b364c0416f8c9085ef0bfc17d874485bf0c041828744853f2094031821d0b6216b472f92af0142027c16f83d9048e11bc14f42df80c608742d685b11cbe1d0c2d486b30142027c41a82df1bde276ca7385891e762c5c96742df8d861acc050809f0f8604e458b8e111e761c846fe82ad224d0b6e656934085b32adc5358deb14710a7e8be8d8e843b087417b82db053e199c2cf9108853f087403182f7104a209c14f882d0ce60b6216dc2f7104a018c10e829f105a09c43338673104e0b6698d91a284e709cc655429f8ab61fc414f42b38042007404e844f10060aca0ffc1fd03fe1d145b483da843b0b7c01082f7104a0b6c031882709a63b840ae944905b21dac3b4821d00f6173ca58910885b30084770815d003209141519449104e20944258d9b064a0bfc1ed841f05b2223438f821d076a0a1441f853100ad107e0108cf30ac2199c338868902ba2fda16fc2f7104a0b6c03182df0ec61f0c3b587010432510429a841f16f201ec96384092602057497184ba8a6b481c701441f883e0b7a25dc70128821dac3b18219104a1f0c338866b097a41dc2bd829926a20f7a20fc53500c61da43b5805905b60bdc4178835106e464c20f84bb1b3254148c844bb8a664b540d49300883f107c25d85328a6b018c3b482f7104a33cc2e783e50ec64424339870889770dcc91b815d00d9107e5b4845d035201ca16fc2db05ee2094031884b0e02011c4b184bd09f219cc34290770a6a02746cd82df104e1f0c20f888d258e46bc8e58218883f0bdc412907705321a241ed80630e8a1f3425d841f05fe50f413f83b900ad0b7e14c82fb047e209c3e1821905be0f94384c84915c51be63e88aaa883f2fcc269936685b70bdc031841f0df21da4412870924a220bc41a919303520064a2482db207d1c2641887748df3107c15482f7104a018c92880770df210846cd844f02ba0f841f28b4105b21f34101823b1bf51be6418870b05b6512220fc063083e1da43b182f7104a20e492885cf0e121be45a894a3002e43ac81f46f98df2278c2ae89da8e13494403b8825013a14a4a7a8097228606a4073882f0ca21c2220fc2f7104a018c41c925100ee362c04e852929ea025c8a181b3089e039c20f864b17a9362e6cd92750e1601143dc855d00361fcc4ed441f80c60bdc412883924a201dc20f82a1013a14a4a7a8097228610840d981a92946039c1f28b410f9a369c3a485091b1637ee4338a9f1cca29726d3c21f10ce2a7c8668a74883f369c6cd870b083e467a6d3c45f29e91c060af870116a133ce03c8dfa994b2b6430d8abe967f2a4c8668a688ef71c8434b82ad0316449a329cae5261e3cac7e643d98ab6329217bc77b104a0bdc3298e8b167e209c679883515ca0f642d3860f20c50f66031876b104e0f6439f873d0b6533ce0318cbf84e24c443334ca58fe22dba1ecc6670ce21c841ec8cbe994316ac2d38ca485ef194c050877b00c632842258cf30b5609c42d382f699e7194c0318825167e199c338872102ae057c03e809b1b4e133c28184be967f018c4138b3e9943018c3bd8653104a028404f846f104e2cfc6d3815f16a21c846fe8f78967f37bc2ad94e70ccd1c06a4d8cf28ca71dec3298701089e113400c4701904a018c38087630ed6194c59f802100c65384a24821d00f61c846504b3f80c61c043b1876b0ca6209403194e100325124a92903e8e031dec41280631b36113ca70458194c229cc7f785808ca71dec0318653089e11346cd87012601194e03186530ec61c04572877b16d2383c0ae815f260201bc22e874d240e0e2459f4e0f80c61dec329870116d22094338866b0afa1c846fe85611ef212f44cb857a8e03018c3b48763104a1dec707815d02be0f64380914129ce2cba707c0630ed21d8c412877b0ce219ac2be855d29ce1a5c94b81892286025c380c60b0e01194e412877b00c6194c6cdc27500de2dac3a24c3f83124b548a14b698616200a4cbc3070e99011602280470e91258e333866b02ba09d425e80468ef7018c3bd882524ea258c4cb809f0a0e183c30b864b022a0eac1b98827106a091c7398b690e85265e031882512c6209c4cb8c3f0a66057498082a3192345f41ed4c3f80c620944b19275104e32444cbd27500c6366ca73866722821e4c71e860a92c7018c3bd882524ea265c3908963013e02844138c3f1b4e383c11c876b0656387c70c90b1076e3a4e417849e9c1f209470f8d8e9b4f018ca208e73162f140c58b496392c6369a62bc3b5047e0c9c13f4963932e018c3bd882524ea20c462b94e70e1640fc3b4896298af20943b1870b0f6e4e3a4cbc77b00c6) (ReplayFast.packedGroup 6 0x49966b9849c84d309a4125525f8b4e12f47704df9876637e291ec0790aa2025c0b04ffb88c63fea640d3dd190148ee8578a72a39745dc3e78c42a33f546462a51939c0229ca7ffcfff150506fe0df8e38a323119c1bd456d8ae615b437350e78eda439a3e0ca6b0f820b628bed46f28bd456644b8876a2a311643fb887aa287381c98f51099aea21d422d8896a20b4504335850b035a2e3a80dca83203629b2881c9e515b22abc55f8fb709ce357477385c30fb2148c3768193023e2602871ca830162406c6898a6c97f72b745538bfb156d435e58894c896b710b45ad4f4b89ba146c7a550bf912e0aba858ca9719922a0a83ec4231bf93f663a88fd8a0f3121c7f6506b88c621e2812c1c119bd407e1ca91149f131b24365901f08c64b540af83dd07b619947c482aca03f006415192a307b5406e4ca8a15152e3bdc5755005a42a2baa7ffc3f315d53f663ad8aa89f8b2ab455e8aef17162ba27cdd47b282a2b649408a8899231b140508507091247c46484f7982b63b827aec45b00e53c9e97882749db71d6c5534eb590fa12246cd4eb194b632b454e471b8e3604e2757c7fb22da3a4e43a8459112d39962698f9b15c51cfe00f84bd0e7e19bc186816100ee0ac270fc7fb21cd38666ca8a7e935b26b4708d2e915b2335c5574e0f99f637f2701cd9514ed37f65448cc915392c5e58b801a9bf708fc9114dd395de2b5466b8aaa9b4f2b845538cd715a136468ae85611dc201e48b44d8b8d921b2c50d4cf3839228e265fc4bd0e8512263fc84889943119c8da4c91944e307c6509452812b02541bd4bf78d921b2c00d4bf3802e006c0204bb38842361a196c32d142e52225c8c6c917c12de644386cb21c52d9614f82710ce12d063f990e696531fc45c84a1b8a1209d2507c241075e2f6c6b541bd837a29da4f1c271097a09d24cbc76b04820ebc0a2874916d635aa4b1c55d144d217653d927f14be409451648378fe61e823e1c6710cce05fc42e421d83fe08743bdc6cb0eeb1194634473b82ba119410c421d843a07fc031888708a2209480d91b51ba641ac81786c91fd6006400b895f18be315225dc021003214243fd8e2e843b07fc25d8063043a1d8c36494b908c62d148da887f0dab2b8c56f92ad1b6908760ff84bb0d92018c192821d002e118c20f432580324a8c3fd8324843b209c0ff84bb0d92018c10e887f0daa118c8da421d843a07fc25d86c900c61b545a28a1a8dab006c02246538ff6026427c8742897708740ff80630a6a194c25d86d5003220bc5f046d580c61d8c10e865300c607fc29a94b903fe018c3fc809b162e2ca4739465380c607fc29a801d02be2d4400b86710ff2156c2a68b290ef514d6231916c8977209c25d801900c607fc3fc8b2907b232fa25dc1ff00c60ace02282b31b3645b400d42b38ff2140c3a1421d83fe018c44286b51ba62f8410e876329e508760ff8dd300c61ad44428be108c64a8c00d84ba843302742bd41ff843a08640db815d00c607fc0d5809d05661dac7fe882f106e4b4a159c827043a086436382b3104a1adc04f86990a6a1b5428484bd0f0619cc39092fb0f321f3432946d5843a086435b86c70a6a39a40db815d056650cc03181b50d321d0c3e686d5012e2fd4067879701a21e0c3398865194e2b0236ac55d097e136c3c14535843a086436381ff036e05741599433104a1adc0da86990a6a025c067938f1ffa03442aa8b650f061e6433987cd10ca2b049368ca68ca721945608adb19962ac226dc58709b514d6159855d043a086403181ff036e1e0c27c84bf0b0e4e3a159c21d043206dc0ae86c7013a07fc031857b013a027c40180210566407c192453185960ab210cc219104a087403185310a6a1d8c5a0865307b20062329c063043a07fc10c88250a6214d43b18b41297220943b18b410ed64abc2d485b11bde52cc12587a117662d9422583ab07ae3a4a29ac29f1b3609d436c85050c124f8c713882716820062298c063104a1acc2988763168252e2298c6b31b3609d43ba86b30a6a14c210cc82500c61cec3b1876b03fe087410c882f106e1b5405092af0d66091c70f91190842194a36ad30128923ad4436421980c61cec3b187c302721dac0ff821d04322b8c4b1944102be1b54361930120f24b5236ac6d90daa387c95791f90495258e00f8b170036258c90386d88433018c39d876b0ec608643e1876903fe087435886b326021134963899728821424a0f8bf4932f41dc0ff8063043a1acc980873b0ec61f0c09c801f12c61cfc25e81ff00c608743599301089a1ac439d87690ed6016434c928926f2508c6278eae92c71134a0f84bf0cca15446a4473b80c6087414f8d9b26020b7c1ed83e5104e4562385ca9d085e29ca384ca65254217fa20fc2df17e90a7e2d685b10e8507fe412829f043a1a64031841f104e07fc41b870902ba06dc8829433132d1c26031821d053e107c41381ff0ed61a6400c944905462d0475a83db12ae265a0ffc1ff013a05740db943310060c920ffcd9b003251241518b4129be07fa20fc063053e087420f876312c61c245a094b902ba1c2c04b855d0f06539c3cc81390e76272a384c96300c6107c3b1821d0f8604e450780630ed21dac02c829f043a1b6498087090c12481c306815f019e20dca7192d5030e04fc07347098e12018a4b1c063083e)) (q (ReplayFast.packedGroup 6 0x1bc418088510f3504763da91670ee2142208cc119023a018c44390de823b0464362832f023a0a745af9266823b1b1408e8abb231213920c1c49f094a46bc16e818308390476362832f15fe046422c82e10d32306c2398cb513ba2b545738fcd194e32cc7a886e9023a13b40c99224996b14ac3a88ad318be2baa295ccb31ea24cfc158c0e9177e175c1588c5f15d61c3459a90a515d614ac5394c1b8d321b1457f882919664cfc7a885d7177e2b7c08c832f01d2306c5af882924de2c0c3628aff06fd306e44184590d961b248cb437f9ca62a0c275837e96bf220c22c840d07b60c1443b432f8d8a0464870832f16b7139455d432f8232438493386c515fe0cbc08c86cb0d921a647a884dd04ea43845ad432f8232438436284730d961b2434c832e96b71d9495e432f95fe3d4426e84e3065e1d3c13a44e39f9a374a197d33f0bae3bd46598f510ff60cbc62f8f5109ba175c77a8cb305c22abc77385c309c61bb40c989c523262602197c4dd177e175c3fd82e115a22a9456c832f18b231342718db5138a1d3452886811fde087c1c680f9228a2cea584c193023a26024d6c67721924d7445f83ff18c521c68f1887115aa2a1448dcf3715e121c6386927d2942527a3e0ca83066620a4872474b95ae2a6c5e98af48e7f3d444bf462395fe49fc2ff8a7a823304644138119043a188c031466594fe186c53d46238c46516c43f8ca1152a2a045298a6b08463c12330c23f0289188e3b58e1e89cb4eb462c8abe864b43242e186232126139419246538bb6176474a8f251142249c32984ef0b761b9c1618675116d194e2e186230586318a295cb8326c62cd220fc5df10420e2c5ad923e86ff2a0c52f8b8328f90cbe3b38e1e864b4094376411982322bbc54d8ae128724682168c4eb09da175c1bf8ff3045a422448d89f327a63b6208cc6c505a2046455a8a7b1e6e0c368c48abe8233046416886990bae4f5418687510eba26544ec8ae7152e526454183e71d8e0ccc4e988230e261c547f8835119660364598889d11c6233410680fb0846421a186c2d102321b142eb93d50d322bfc5df8f511dea4cfc34c8cb305c24e941868a9915ce2a141ca83e709da13ac19989d31d8e0d448bc80d91a5d0c3634c8cb301d2175c186870d166a13b42758e53043e2d748c88a5e861b175c54b949915060f9c76383331ca6274c1a884b50e2a036444e88a1119a235c07d8199084642c2168c6990d8a04640c0830d0ea250ec168430d8d321b1457f811903020b841868ad515762a6457393a5072a20a42eb8ad513ba26647e68af10dce4d747b68afb1c710c3634c86c5023206041868a8f28725362186c6c515fe046434c8181267e118c5df8f5119660c34191c0e9152e2cd427684eb043e2d741bd8a60861b1b1457f8699196603a47a88bbf267e118c36586c928720c3459a84ed09d62d744148897232e29ca186d43905a320a457542b181d22b4c9df84ed09d6087c5ae837b14d1060657f8b03183604e62318adf267e264455b8add1ea232cc59a84ed09d603a45ae821f06f629aa08cc1190ff604e40c08a8715362b848b3821f049229c421190cc830304e43fd81190d8a1b2c364818122ce01bc8da8829112d060634c933f0ff62b4456f82e121ce39244c889d5156e2a0454a8a5321a23b2473a94951c7205863e98ff682731fec2318877112e20a4570846302321b2c36481390e9e060209cc6990d8a2bfc99f84630ff621dc44b811902c204e4568427b8eda1d2a09cc6990d8a118c3fd86cb0d9204e4192865317ea0c043a384dd1ea22ada09cc6990d8a19e433a87fb0a261db409c8e49156e305c2eb8cb10bfe2754529927b0bde03a426e90012a0e034406c827b02be033a13dce2f12aa1d34254821f1662081c12f413988c61fec43b84c108c6215409c8ffb0a563e220c0c325083e194a0b0c7fb08c621dc44b86c515fe4964260869915a21b9c2da81398cc2214433241198d8a2bfc34c865516be046414e8fd9065e4acc88d92c7072a0f9c199813906a241a466b85c301a217a42f186ed0a4a46cc0dd8049157228ec5848cb082732aa438693e082332d7c34c81190ce6369c41489ac82331b2436287fb16be1a6408c889710ee32842108307258a1d3428484bd0cde050c6fe9309275e38447078843004904665af8119027221c441486c90d8a1b2c7938509097a007c3378161217a357c42f411990521b1470f80590d961fec5af86550e8a362c124801f02320eec0c087c0827320a436486c50d9612ec3fd8b5f1c4a1dfc11f82b102721d34284873f097a5484191866f00fa05e413d42b18efe08fc3fd8d5f201609ec18682d1056109ee3bf865504f209ec8ea91130f812d7e36586c90d8a1a642318b5f0f9a1fec50b917d15fe3f148ac929d06f632d46a5517d90523f149378bfaa2b33f149e28331253a352c2eb943b1a86446a5afc46310ee225c330915922f919865a3866116bd45f6362889715fe1a6441493f2a2b345642318877112e0b7c42a83daa2b3118c8ac846310ee389496181390ccb45f42c6866510aa4b52963cad3154a26ec55a517da35645f2961c46310a221da956c12513d94a9e92f8670a52b119443e528980a60a02940c467278149de228938ea21f2afc5208a730736443a939c09f0ab6289a749ce9310f949b65438d9515e9) (ReplayFast.packedGroup 6 0x1fec18391b708ce108439582e1013a02643a68d9b03d212ec26e874f0a263304000869514d51b161f48b388d2b00ec1c580f701e641749b2808f1626230c47888b1009e2a045e5823320fe3a7c7984665803e06443a6456d8be603c457f85d722da0c1c3fd8d050e9905ae2f980f122da0c1c3fd80a102d6007c2b6461ba31a215c9b9416b81e214d48b6830702d61fec04e80a1032215b68db8ad0832312f4513416b8ff61d32078c6c90d9603c45fb806d002e0064023816b0cca018a0b5c6cb0d9203c400c8bf7002e3fac36291e10d3234d434a819118aa26bc0b58d271e6e45ea0b5c0b10032005c48c80370e7e186c2eb875119ae17ac7c7856d194e32cc7a88caf1ec61ba407c84ed02d626041158e548e7f02c430d8019002e011c4a28919006e175c02085ed033a26ec7a88f630dce4d742608f8f0ada256c27685b50a7a1d3c72a84c904563a0a0c8c0f103211a5607886c90d9600645fb8017008e01b4332c6f1032231544d784e5802e00645a941918d961b2408cc829297103c63628119168a1fdc0788063032240bc43f873f0d2a39a43328ca50ed20b7c272473f80c6064481787f7049220bc3a24695823203c40318191205e21fc4438b450d8a25fc4e586990d8a1b243658119168a1fdc0788063032240bc443887f18361a547c98e5f15291a56031873f0d2a273a624c03b1a5d273e53489cf14a1306e53f8a7b27fe3e4c13a8769199629e24e5c11901e2018c0c8902f10fe1b1434c8abf1f260644031902f10fe1fdc72f8ae28e7f1dac5a0419180c61fdc36586c90d8a0c1c1818d9b0de21e843b48f7681e304645a286c501e204749e580f1023206445a286c50e7e0a742398aff05c21a6460d8b090d3204643628aff01e2047439f8b45053a064460d85d708e60b845108aeb1342279454487512206144c7a88cb309ba03a494086ad1396296c1998e9d1046175c45a8f5109d613b4659871129fe4dd433a8312983704745a28ad3131a27445068ad914fe3d4465984dd09d603a494086ad13963864a218a510f5e210c34083991eb5064608c8b450d8a03c408e8aff0fee0b8434c8c1b156a29ec9d68abf14ca0ce44e489851ab221147d386e70dd21e8c71c879b086e064414483d2983704645a286c50e7e0a74078811d15fe1a6460d847305c22e1c584c6770bae35646538f5119663bd437386e90b222c225c3ca2115d626845448b8714e5306e08c8b450d8a1cfc14e8aff05c21a64569898d141a29a453f8b8786722d7e2eb88230e223d449238cb28e7f0464078811d168a1cfc8aa8ad68e7f03c408c811d0d8a2d149e581190d8a2bfc3fb86990e7e3e4c4e2473f8bae0464078811d08e61b1457f87f7168a0b8436586c90d322efc7a88cb31dea137437882752722087c180874f0f361e8c39f8b5f18a232cc2eb8a7314b632bc07c85d71dea22d474e8e391d9a1bb479f898096bf386456c473f977e29fc54493ff14be43fc52388470dce03e482d91451c711396a2b879a823b220c63640f18d321b1408c8b45023a0a7407886c90d962bfc17088971a26438c39f803f12fe13b427584e5152626b653b8f37153913965df933f09ca45e432fca731fde2eda272cbbf14fe2a249ff90c9033a4d74373856d1c7226b47d240f1823a03c4104c829160503c608c8b450d8a047414e8aff05c21a6499f84e506b2119c32f8b5f15262a3c4e0897d152e175c7a88cb309da0ccc26e80e92502352c4e580f1162634bc4f988a3199e082474f40f1996603a49d28f5109da26ec2eb897d13820b840c980f1170e28bca228a491d3a2ce49ba88af040e3c4a5afc11909ca1a645a286c5053a2d7c8c484dd007e119c99f8b45177e32cc0749281183632d427689cb1892352e1be920f1c913126864835905c23b245898d2f1892072433a8e9f19be0fa424249cb8bae02dc7b180990bde13044e54cb5996603a401f835905c252641f3833313a63b241a88a3b1ec651146978a550b76166c7fb4c1b996603a401f8359267e0b84569946309da0e541f3889306a241a4a228f6327a2064c6974b5f9ea2462232fc119168a188e4148a8089cb1a6408c8b450d8a0a7499f82e1065e13943118a8f12fa298454b85d719660ce407b80f9209e27ca311c4e50d8a462401f86990d8a0b8408c8b45053a4cfc1978bbf0c46197c4dfc4ed09d645e46598d37160a0f9c83483511d923d8c697465f8d3243246598bbf05c229b41c5842306722f2c07b80f909d300fc1f390871e0a427c2748ee88c4700fc5698a6909da13ac8bc44e58d321b141708119168a0a7499f832f1ea21c2455c898513922ad4547838b08460ce44df8bcb06c64324116833908460e2c1f38bc706a23b2484380b91dd222643ec8732865f49fc4bc8a8314f6297c2ff860101ee03e44f98711067600c208ec1190d8a2bfc5a28699023a225c81783070de2137439f411d865e1b1408c8a9b15fe1fdc36484e51a2609243a6865f023a2b82272c6c5157a175c5a28a870d322af453885ff084613743789391043e399c52c432f82321b1457f87f7168a1a641978467060e0c0c378918d09ba1a347a886230e122d7c547432f82321b1457f87f7168a1b24817865f065e2a3c53d8b5f14ca0924272874c96bf1b14364838b08462f2c10f86f109cb047455b432f82321fdc34c8f5109ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcbc3a88f330562043405b828b171e137475f87390e662ebc7d7803d0e1e4dfa086c601041203c4050827d00022d6c757809d1d26285c17f87cd065e1d446308a271a66043477089e71c1104360788a270a8a42fc0808021032204745c7860f0cba0434096813102661e8c24e82851d5a1ca2300c2e1041203c4000827d16b63a4c3e68eaf217e11cca6580a1013a0cbc3a882b124de272c399828b09ba2e3a158cf33131a2b645348ad51f4e36d462c9287208a0fdc300420981e209f410487f710ea0ac404e80a110a24e0a158c2b10fee21f443a83030c364a5a158c09d12c60262104c0a101e209f4158820909e226fc15788830f222b9c3a8882915ce2dd43e6926f0e6613745c780e902164fc23c8c0a1013a03c413e82b10412119c5ba8a1722e2289c6998e850a8a1f341ac84f1137e0abc441810100020b84196870d0ea21cd439984dd171e183c0748d91021612a432e85130a7a01541298fb31c361e443d48291046223b447888cb11ca24ac47f820d09de164440c8c6f06410cb64148adc841309f415880f1137e0abc441809d0142082456a8a8515323dac537833908460d8c0748b8f0c222d4c28586491bfe28f2104c27d056226fc104882906592d4e00f8190865b03c415788830142040404e8a81065a35d418382fd15ba336c26e8b8f0c1e0a2c08a813102660a14a0d432d81e20abc44180a11502040404e8add19b613745c7860f051604540988133065a506a278c61909e24d2430884f71b212cae66d836309ba44ba4dfc27d013a0284078916d0ff6438421083070cca3b84414814307d32a046648a94856300048c4427d8562118c5a28001013a02840788b5b1aea21e450b8305112e41e44df82b101e2118c0008b4507d22d6c43c88971aea0bfc050809d142e1f3493a85350ea218bc799827d14de138e3a88d8315e23f344ee899901e20e141988ee309c61c3c6098b2b1089138e4cc87330e6a13745c7918b01d2138c55583630b32273e0d193d884fb1d4493a8c5f19b64a1426e8b8f0c1e045409883b3025a09f424e820507ca48ea4e5c75124de134c399881309ba170c8c58ae324d64c6a4dfc3e908c603c41588535168a0b844c68a0d15b20dfc5348ad516ce1c3443c89f7112e11cc62c8c13211e4a1c300c67f166d0fa607882b10a6a2d1419742b188c603c443c885507d1047627b918a800317cc000811d05620a745a292668adb066415b42b181e200042b682b0892f1a6c3a8870f0e22227407b92b119821cb439f42b181e2000408e82b10be62bfc30082e101423a4c3e68c610a56175c2f98aff0ea221e444b847310fe2b5401a8a851e062c247ca8fa7092d21fe3868c5f0f4a350c6da91bd14fd14ae5788a211342279456c8bfd0ea214ac34d8c430e7d1de6578870d29691806197856d8fee3a4a158c001168a047415884e98ea20cba1bfc75115a50ac6000811d168a118c2f98aff05c20cbc1bf835d05623f34578884510922c243d787b120b6125e34f869b1aed0ac619785d70e1a2e0c3e78bfd19b6310c158435d95b2540456a8b6706ba20cc1f2849686ff0004078846308e64772158c5d71dea2efc799873f056218021aecad92a02211a197cad315d6317c57343238c060d7439b41398d3e40c208ec00101e23aba000c8290be62bfc0008323160604e4197811d15290cbe078837f065e2a621bfd26f0bae17cc14e8ef5177e0b8407884e90ada2e0c3e78bfd19b63ccc621873f152a180467a837e8adb2a5c5418cf514da0ce487244e9952629fc67a8c86865f1164894432381e2000409c85d70be62bfc1708b4508c60cbc54b8a9313fa27044be8a9b15321d4438687cf17fa2e0c66d8c4306460f2639f8cb2865f118c8944139905204e20c0c5d7236505861c58423067234f41b1882301ee03e43898715113a23b458982330b76058209cc2e10be62bfc0008139053a2c0c07881810fee2dd4197400b8d36108c8bc800b07910cbe5df841715a20cbc27480a913ea31c44fc44e98d361a7c2398b051a6e175c77a8bbf15023b0c6378c7d14d63ba41168d3c865f175c77a84730be64ef42ff89bf065d105e2398b051a6e175c50a8ad3150629b42118d3d21123b0c86383c909d217fa0c0cadf0be6000409c829d082e2b442f98aff16061f3c79985d724de2e0c77a8bbf05c2060434f88ab126615b45404417a4de105a09cc1391ddd1cfe34f88ab1626248c9e993130dbe0b0c74f453f9d0e542209cc82908c62d142f9800115fe0b8404e80a1160649bc39f87cd142e0c145fa813915ba1ccc26e887f188e0dec1f18117272a04cc09787790a7e2fea43fd26f0bae2b7439a8bb10e662e0c568869f0bae3bd479988c314d63ccc2fe8c430bae3bd45df8a0305a11cfe23186c981e221f209cc5f302711a5662191788adb1f3c66d8c430bee31dc411829126ed107e742921e87d332047fd8b4682d713ac276841f16ba1802000c5f3013a0284078916d0a6a1fec87083070cca46dc54a80a10be61fec078916d060e027429a8665236e2bfc0b5856d15c21a6c34f80a10be61fec18391b708ce10841708001016e29ac1e4c69b0d3e175c1c58bbf1dea41749b288b9117e23640a48a8106722f2c15b869518c50ade1f4847d056e0f2234ac0670cea3cc40f58c6e89774d9466f8b3907d211f2000c0a10be6) (q (ReplayFast.packedGroup 6 0x13a401a94cb12fe406c0b08779177e286454c8ef714dd00d60978b5b15fe04bc0f28897065e0bbc5df833f14322b547e68af1153229bc7b5803507764d741a0842120ba455c1e387db118635dc2628a0322ed0f1e6218f95230245da1a0c0f110f10cfe5df87cf19b62ff415984ed15b22a4ca808eed10250ace62f83c914e50796097889701e221e40f282b31332286457882d1953229bc77b8a8485670a3c4d6828f08421cac1598c5f14e60e2c19c82b91a790ace62f8a88851f26345068ad914fe29a477b8a9283cb04bc44b80f117c20004a7d82b3297104be4148ab715fe0794078812f19ea20a4581828f053a2b7456f926f25560c941e48a6a851f220c837412f825e3bba0c0c801216504be8c481e5025e0fa40c091848267208c1a0833f1f3a04ca0c0c5d72366188a099c341067e227400788ed126631dc14783c71cf608c2097c18103ca000407890b308c21f3440085af0b4a0b4455a8a8f15762ae43a88bbb043e311c1bd80e9038628cc1d6812f02662adc526861b1c810b4676e82d123090cb619b803085a32bfc0f281810002118407890b316ae0cb43e687511002163c2d583c1166a087c1bd80e9182e125c3a8870d255626fc6218f33274a232c3d394ad18c6234c168461b8a821c6c29d4497a6ba19cc590418183023bba1f4c5d70f810b469d2814b17c506060f28aff03022b5455d8a6f1ed62b9c16883bb89da0fa2168cae70ea22a6456a83bb1b06310c168822f0856338a168c5d702722b9c50c89dd13322c4c461889d14060b4484d43bb95aa175c09c8ae7143227744cc87db16260cc401882d1892e2d7a0c0c1e515fe0b448c481618bae06043a8837f132a28544ec8a83152e29b49668339071600c4389871502c202241478fd320ba0f4c07b8e5102910606177832507760f240c08a5e87931f3c79985d70e1a2e0c6218b3517fa2efc1178b5d07910eee5df82ef0bae28545418a9714da0584966838b011a186a192cad30e1a0eea168c1e515fe000407882d114ca2ae43a88cdb166a087c11789cb0b1e2a3c7808ab90ea22ad44df8d830e1a27dc526838b139228144c2800101e20cc47608ee9064a2ada4e5c801252a4782192c38b139228144c2818f038210b463a91e11a420c3c07781a114660c943748aa10ce61dcc9448b51042225ba4dfc31d0f522052168c82905a1232e7998bbf102a204c82f8cde8f231c3486142d195fe07945818a95160a004c5688c17000203c43c8858f119626fc7998add14d62bf45fe8cdb18862cd42158b5d05a126fe3e78adc91974d9456e8a6b15fa472a3c8c801252a52e20f2c00101e20794441887917c2116c08c41e59dde079476e469ba27e0904148920b16e1079641481e48523090491141e5872a0a440f28aff00021a6ca5c8a810f220ccc1f38f0529b6232c5294791831e1e4456f48cb8482482a3c8c01306b21e42009c03f0076004c4e44791956e10942eb8bbf14220ccc1f389d31ca60d44389871501b2228444e88c3119a03ec84b469b83ca03c43fc887d08422a0457f8ad115be2adc2c785d7177e3bd430dd36506660f9c7648cc928ca394c1a880bb062e1c4c38a8b148a7f1ea418d8814883722fc59880f7212d0ace00b801900e60acc3e687650c350a46414829085730f9c6378f0505720f2a148c29115c10fa634d8f508523079414843bb956a29fc8a98a68852303c4244800105210bbe01f803b19822722148ca9514d652e40c7829105b3108c5404291952a0a447828a8085232b7c5828d371d82421c54083e907ce31bc1e58351052203640a48cef11ad0796078800103ca0d6485984610ff231a469341e59052079215ac75b0eba292a0f2c8cb08ca00043c888cb08ca079415a82d908422adc57089d514d62b444c88a9514a62bf498b889b1fee433484482251c710b6657088cb08ca079415a8aff000210845828a1115a252e455b89d514d62b7c4c88a9514a62bf42c7905d21121f5444d841b06c10ad6000876d01490796465846500021e44570860103ca29ac00088cb0842119454a8aff15a23ccc17794b9156e2b7c4c88aa70b1e175c98b81390a7d079615a800101e2232c2108465233a272c0f28655137e01641dd911305b1272e0ab868d04e219a24dfc421137e19c492f8747043e29ac8668a948d3f08ec11c42b5800203c4465842108ca1d3c3bf8aff137e19ac3388673168e1a2c60f9259056a15840168ad115c2163c5828da705de2adc5088adf152a2a9c82e869f0faa131c59d49bf88ca057ca7984db90ea136c04d823b0e9a169c4b1c8530ccd136e5aa84db162d24ae7058a52919720a4078887d000231a43c8c7f92971186e98f80af1fd6006c4ad8a1b0b861d9c7fb93408c033b6c570427d81d23482000c00100c603c410e827c8517314454e427d813a1fec8b6887508ce11644178eb4800303c40008ad704fa2bd4145845910fa1fdc158cc5f15dd0a2e0008a9b04fa2b5c57a867701e24774231939e84fb0004777411d803e0472104c62f14fd000607880010fee0824749410d87da476a05bcf531bf9000607880a104fa00041048b5b013a3abc7498101217e318450b80b7243245c45138d33021a04c60508d9125020262086ce8b0322183c32e853d218a015205bc27d041203c475794cb00022d6c85f84731d2602843e684f105c2) (ReplayFast.packedGroup 6 0x4078870102c2354a01ac00b01e20004380828f1aea477401a815d1dc219ac010872112f50a3e23292a30036182a09cca95038628e201acf4516e22e3a005c0350566002c56b829d027237bc3d194d318a22bd209cc035056603c4005829d1b1210843f78a870002105c1478a7115360ce4a698ee515e9002e07880350566002c3fa836b0ab652cc3d09175003a49ca005c00b056600d400080f10ada04e420b832508ae21f43e693cb15fe040466383bb07d219dc79b917b27ae0ea46a243e99fd6510c70c9463108641a46a38a3687772b645448c550ea20eec3888f990e6a296c10f94ba8777175c45a83330ea2063c4f289a114420eec33a8d4714824e8c1cd80df20d2333c26083e907de08146bf8ecc8777351c98e432581e2000401a852b0273002c15993cb00022bfc01a82b3001604e41dd832508b6340a192caff006a0acc0058139077603c4000828f198e106c33b8c5b08e6297c6c386770ea226f44bc83248837175c4c689d1141a29fc5348feb06fe0ce40c788230e1e1c4421a84e90fb6106a21acfa713ae43d21ddc0f100020a3ca6280f1198e2b641dd8751151229cc19c89a1144221f43e68c43086a0e1491f44358ea2310c56c83bb14e62a244f289a1144210d4135873f170d13a619c8d831886324c20d8b31045e10d407b8368851f36243f78f5c8273002c1598aff12fe13a48f1813929420a3a09ccad9153a2a24539838b027113a601a82b3001615b40788d8909d21084294456d80160acca2d452b80160acc8ee92a9252611a44ac41398bae2efc32f8013077604e419c84231a7a4d9482e8363045e08b458980f711aa15b47904529843e34dc58290d9167e0d8433b8a61176e297a125c2010495002e01a800b0fea03c42ad8f3510e9002e414800a89d336243f792a9236d002e55b88290015139654b8c6f1505002e005800109ca11a4a5c44e5806a03c4000800b0566139443c84e90a562a0429485550f2e1e4c67a8a9510f2214c42a866b06660f9c63781ad02a2536c102837500fa0eb49c5452b80024d6a294c67102a240a4592879e89d3214c8a044e581e2000443e92a9252611a441492c8882f36243f7846900e5002e414803509ca1fbc3e680f105662bfc0008b03177e002c894842108b64aa486e917b002e00647f580b1070a34845e589450776310c5ae400b806a13943f78b0315fe0acc1778a6b152a2efc5688a8106720e2c21193650016105c6d2946489cb1b24078853900020acc235887505b3214c8af400b87160eec5df82d917961a54117873100163d4215bc33906c603dc452834111b2052415b42b3806a000407882b306ba125e24b914286bb04bc98f846520464a52159c035000203c4159841506ba52a424bc7f50ab62c84338872102ae4cca20ac35908c20dac4188d2686bb0acc01a80f106ba0f663fa8d3086bb0d7423282b300023fac2328c5508a22f4ca7843c996961a5a1aec2b301e249d401a88310002031c57f950d06d621f443c8c5521ba006c00c8feb0f9a246401b89af112e1d4423983259886360c1e4412f8fea04bc43a42b3905200d415987f500024b2c078800110f252e4294815d2866025c94194eb29450ace41480f1006a21f443a94f3025f156c590928310ae0a843ce40c79b121fbc232887500e6156c1ec94b3082900d601a812f24cd00d601a812f15fe031c1598b5b064a0cbc07885d708ae21f43e6835d10fe3f34974435d81e2115c43e87cd15e213142958751043e1f946188a5a864b00d415980c701e2115c43e8b11025e49d4192821f0f9a125c19780f124ea000443e8801043e1f341ae84c50ea249e4a7e802f1b1d13165de8af0892f49bc5818735065d0c9622b90ab188d0ace09782b32796031c159812f07ee0c9456a8f371509121e51181fd04a10c962eb83250cee21247ff8d371a850fde3bc8aea856704bc5ad8aff025e00d406382b308a20fdc33b85d7175e419462f832f1826423c422801311f6036453783310f5e208c4b588b687ef0d7456942b393ca2b645788aeb0ea20aca0f2c4bd22b9031e06381e5090d0fd63d283390bae00c442387130e2a0fdc1fa8c590cfe0d0421b9072890f0a3433b92e8878b0e14532428d94fe485456a41e5818e03c401a812f1a621fe407884510002079433b853302ba006c27241e5800203c46348fea818f03c401a8473025e2bfc0008abf15b2031c5bb91d10f9a1fe462a818f03ca2a2457889e513422884571828d07360e64520869b14b50a3619985d700621c4c38a83c9274a19d414680d90bde0d441a983ef00d222ec49188e9099208342e1875b10320c5412c85b71dd1079622b815d03ca15ec1238486818f2bfc0978035018e2afa1a0c8b718c6228420d80f71fa5031e53985d715e22b644f289a1144211cc1c28331274a04e41a08a8924fa1c4c38a83c90cea0a3407b80d9018e0f14690428d9662228463188d7051a0fbc1e8c14907a10fa61a8835307de37c21e4d3a51dc6525c655434181e200042288d31067f1fe46348c54806b04bc3a5812f067e25fc2eb833f006a04bc4384035825e00d400080f10682225c5f08879242211a427286771fd50d06097803501e20d021e3c1431bf90d0644b91d117c2441a19fc035025e03c423091dc83cb057423283dc82c31cec0ae80211dc100d60978aff03ca))) (q (q (ReplayFast.packedGroup 6 0x2204444809d01421ad429a87fb22da0c1c33291b70da900d64c28a0514f62a3c55f8ef714c9002e3658d388003002c413800b01e2018c02187ef10ea221c6c48035043a0004145900f1d2e096c3358611051e20ec3a2425b8016087400080f100c6010c6c487ef10ea221c01a828b201e096c3b487450cd60a3e39094e709021e6a145c4170ab637bca578b2884b7002c078806300861fbc43a821d1b124aa412d8509105e1d0a021c00b104e010a12dc21d00c62e44443848883fb366409d418185162a4a0b0c4bd0a1103563b58a0e80eb006c00c80171dc2289c00b923d0ac1010e005821d006a2a0426980351b2a2b8a01ac8250017010c0058a8715ae01d4886400b80862b5c005800101e200d406a8af5082a0ac206ac46110f242cc1ae80d521664c7c0c091e9132500d6021800101e201d424b80750086002c0788d31006a027c3fc85ab0b5e4bb4338815f231500d60788d31000200d440040759dde010e00580f1008601d40b08cf923a207f2127c09f0a0e32442a6918683fb03c4021800b02c233e403a81fd176a2c8c9398155079107f600580f103fa2e3c074816100ea010c67c8d750842532c5f88d2114e507f60b0807501e2002c0218cf91aea108426e850729962fc419787511d7d058603a8043001603c40b08461216649d47f185ab0b5e199c3388b8f0c1e19cc0a1815701d2042c30c86970cba15942c38513163207a407890b30f9a000420a832f049e14a401f825b175e317c5f18a3d1146037c0fe425b9342290445180df17c607f62ec8e550be1058603a804301e20f640b0800b0086027c078807503fa114493a918b1aea3f8c2d586670ce6183c30c832f0ea22e3c074867102862f8c3e6858f1e66093c12d925318be138a12dc751134229cc5578ebf098a34844e78cd6849f2b64a80884483fb002c0788161171e03a403a91dd084234842c0416180ea010c07885af1a6101d6414807482734124542412f99f2384c6ba4105952e2aa484a8a5480eb010c00580f100ea1fd465d8b2306d604bc29c8b4710b2215c12740758086002c078807502c233d408282af12c6169c5c780e9021604e4568410581e205840218461020a42ca0b0c043001629ac0b0842103fa09f45c741fd81e216bc2d3896310e90586021800b01e235d4082c87901ab16ac4b140758086002c7f185070ff22e3c90d800b01e2010c2838b8f1722220c04f8001091201d408a885316a101d6283860f171e1fe404f81050c92136c3bf87428087002c00080f1056601d40b08e0704b604040218469022621e48ee8b8f0c2220ac16c82bd0a4e0dd41bd83a7093609340dc81fd02a24024394404384b6058403a80f10002002c15980d505b209a4078800b00ea000415981611c0e096c06a82d9057a144c147845b1aea1f34080818f0be6106c9139187174615542ae879301d206b4021866b03d219cc34b816527de0fa42788c5b148251b410280df0e5214ae26085f089e300fc47d8d3712f2297c54494a5145a2a0c94c8fd30ea2100c6228ee90b32194a1f4c4f107d1106e00580f100020acc03a81611c0e096c06a828f08b635d43e682d9057a144c08084dd07d2106c33984f189e24fbc294c7510e661ce440e870f0e2200f42f5802d1f2a3b8c72a44f198b62baa20dc4f721da19ac3c18047035a05442aa87930c2201f429382130e510fa653f93ff145a2a0c3a885fb18890eee0d68fd485b3381c084828d171e441448b850a851f01d412d80f10002002c15981611c0e477421092a9036606bc5c7866b0a1619cc1468f9a81ab096c0b0807501e2000400582b3051e0354134c6370c5e28da06ac00b00ea058407880010566381c12d826908b60a3c6ba87cd1606035426e8ba3035a4fb433540d595ba1ccc5718739150220743878711007a2644508925d147210d406a85ec857b19743be428f9c0e04241468b8f220a142c39092fb23cd09a603a80f10002002c15981611c0e52fc571425b80ea03c4000800b056605843f7910882c320a4078800b00020acc03a828f04b64aa40b081b3171e142c146846908b609a212dc829001635d43e680f102c200041598b0304b6044c5c784dd06f6087c39c8adc84b701d4078800b2252000414782b304b609a4146c10920b109a669b8a8111262a5415e852e84b7058403a800b01e221e400082b310a644120b0c0f10002002c03a82b31b120b642af407581e2000400582b3064a35d440080f100160004159832504b635d48ee807506b2474c8f4906d0e8101d600580f100020acc192825b1d1635d40b08075051a461c5d1860f271204240d68d910cba19ac01087650e42227c3a4853d04d21ca2146c16101e2002c278800105660c9412d91dd08e635d43e684dd0a0a13fc7708d3702b6481c0f494cb051a246c62f8a21134227945398aaf070a170c3ad88130f4e1ea476188190a3e148c6d284c3166e0964617428d851a2b6203ac0f100160004159832504b635d43e6807509fe2e8c0d693110cd501d6269860115a201d44098c5f1ee90c960d981af254e2e3a12dc0f10002002c1598d751002096c8e991e9171e35848b8920684b703c443c888302c2096c7708143105222ca12dc001001635d4078880110f20acc2828ba3035a096a159c0171aa50a3e94187bd0542103c8938b2f051e35e430541618016) (ReplayFast.packedGroup 6 0x1fe48598889160a04ac009803501e2305c04f8f3b12de07a42eb87f900021ad443e8421216622246da8c5920b619fca1c89fd14c20ae407c85d7211e0cc4018871306810d769b282b901f203cc66f81cd09050ae63018e5906cd04be1e091e1002e006c00c8d27015e02c448c803712be1c343a887cf0e6645341ae412b800203c401a86b50eea0004444951881e300d400086b501e204ac5e88875064a0acc5b585ab269a33e45c786710c8a118405a412b806a03c409782b900021ad41e483f70dee04aa1e4c03501e204bc15c80010d6a41bc09542b980021ad45c8887510f2315488394c508ca0ae2097c0010d6a1794168800121d200d435a8b91025e260a168c0010d6a21e4099c68722bd04be5c8803529f60462078c03500021ad4444888115e203c4575870d0ea21f3c095813121ae3154099812f0e661374168413380021ad486b815f02660ac623090b30b5616bc990938482670ac426e816a82572bc457587cf0ea21c344f289a114422a7455f85d70e6613b4275873502562a2434a813282572bc457587cf0e1a1d4439a821f153a26fc55f945d0e6613ac2eb929d13ca268451080010d6a0f041ae8a7308c242cc623927510022c441bd85a5022e0eb4327812b14b63ac43818f990f4e2cb21aec70d0e6a13ac27685d71046280c47c89311ff103c6000888111122a7401a86b501e22a241ae8131049e050c62a8325035a056c5c792071ac241f4539435d800222045448889153a0ae41ae87cd06662afc5788ae30792296c1cf875d13ca268451080310e261c54656853f0f4e0e821e4c69b25c229021d0c3e71d8653021aec2b9153a2b8c19fc0010d6a21f42108a8905223c1452d42b995121cac54e8a7307160ce421182b921b103c60008881006a0cfc078813102ba057c62a850702d50cfe00088810d6a118419f90b281e30004440803501e221bc3fc8c5502ba000435a8532865f0c7c1128bd9090503c600088810d6a21f42108889153a29cc1c580f1066237ca078c00111021ad443e8abf11122a74539945d08421d3c1c5905d0bae2bc44f289a114420cc48669089210e208c571821f03ee1c4c8b383410e9a2abc26e8f228087000435a90e9061621e201ac0010d6a010c19782bd060e03c401a8aef157a2ba453892bf150d0cbe2338878860f4c8c5e84191951e3fd453d40358086000435a86db057a064442080f1006a116443c42af8f4a000435a8c592276386a0c8c0010d6a010c15e80f103220c1c57580010d6a0abc3bc43078142441c5ba42bd8ff621d20c8c0010d6a43a43fd85e481e3010c00086b520d5010e00088891102010c5778af515361e9414780011102010c57a80f115dd04c600086b50cd64a9c37e860e8087010c00088811112027405086b5057a119c5ba916d0f9a0c248b883070262289c0c885451a664c845c7866b22d2544c16880010d6a040473287292876081459e813885a300045c780e9216a2a2454e8a4107420f9c16843078002220402182bd0d6a119c8b68b750f9a0c147f683e50612311c1be837b01d20b4485a888901e22a64573875115f628f454c8c53143226641be88470f5e22dc47383bf20d2037c81642d9866a08341ab42d1800242d435a8af114822bac31b870d0ea21ccc26e860f0c822abc4fd80df19050af602180011102222415e82d9060e0cbc4cc8a1905a10cbe3d2901b0e1a0004a5b940d0a8a19cc9c2430785b2027405080010d6a45b498284211dc236440a18bd50c3219148e192eb060e28645428a6f231e2a62183c7a51c1d0b665788a8914e62a7419c842307160b64575875116550b6654e8a731512108c04e80a100021ad498283c71dc10af602180011102222404e86b508c614d493a8d750f9a05ac26e82b1057a26644ee8a1915322b9c3a88733103e1c3c3888c5315f60ff4a6342bd8002220435a8535013a010c231927502d6137407882b195e248cc575416b80021ad45c784d90c1d010e00088811112010c0b5829d193e096c4cc89dd14322a1454c8abb1a822b9c2eb8c3b06660e5472988470aee1a041a8914d0e1e1c44599425b8f4a36546e8416b80021ad40b58b7506120c143e68467008622044448fed188e0dec1f183e506fa03a40a1937d04b62bbc5748af5153629643d2951484b7096c1588ab9149a1d445a142b185c2187c2eb8603182e50ec6588be301e2286489e8a570ea2065c7cc89f284b7288455f89a115e22bac54e945d14b61c343a8873317c613b427584c519624bdc73d416b80022204444816b15de2bd454d87a504b60a3e7fa8a8684b705ac5778001110203c457a416b8086000444088890db605ac01ac03507ee406c12d8a6114be4cf47fa425b8bae187c60b825b14322a1477b8a9884b71c346a18b8b06721e943a887cf14ee204c5c18eec82d70004440816b157603c455f416b80022204444816b14e629bca1c8a6082d7000444480430c3e096c3e68b050026305c2eb82e102d650ec1478a1915321d441989089222a3b046218d8315f60364450834113e6230c3d791471f690a3e3c8943a82d7000444086db1112010c12d87cd0c3e0b844308a21134227945788aeb153a1d44386873309da1314844881102d5096e23180010d6a21f2045c5d70c3e00c438787110682022c99340f180021ad462c8db50ce60f9464040438002)) (q (ReplayFast.packedGroup 6 0x1d435a8035025e45742ae810f14e6298452f816b1e8a1fdc5db8ff50ce61e8c3359383019a26ca0b5c0010d6a06b468e866a821f0004444888100ea00d409780e9021e2a7453b833902d63d143fb8d7508422c141b1416b80021ad41dd410f800222244408075006a04bc074838b19320004444888100ea00d40978a8306620e2c00086b522ba1574074836306ca108410f82291aea291c3fb879722f6436c08793a10c1504e61c58c99151104be00086b517aa2e3c32086fd2282142a01ac7810db62184078803514ca298452f8a6d137225d44fa92a10c3e0fb47d3843518a634dc06bc93f11d6234c411870f0e222cc49e681991eae051ca684035806a2a3c53b89fd138225f454b85d70c3e0ce44118fa7086a0c8c3878711166203dc66080d7212e0b6a01ac12f067200d2097c38b006a0fb42118fa71a7a323c18883cb079a07cc05f82e2806b25e44de89f914f600d454140f194e62bac55f945d153a28844d089e515121d442eb842307160ce482e90d906c608bc11680f901ee27cc7a888111e7e451c62182b7018f15d42bb93128117004c0008889110201d435a8d8908421fbc04580c701e20004444888100ea031c35a8d8908421fbc0978a771c061e8c3cd8289265904be69b80c700021ad46c484210fde3b9400086b5018e0e2c6c4842106c603a45ea8645135628b2063c0010d6a36242108881111229cc54e8a8907160ce464780e917aa1bf41e3866a8117004c0008889110201d435a8d89255210843f786db0116031c078ca6114be34dc77240c780021b6c0098889110201d435a8d8908424aa404587ef018e29dc5828bcb043e46dc54a40c786620e2c00086b51b124aa421087ef06c2087c77291b71501022e3f78a73157e517454e8a2113ca2a241c585d70672521486c8c8f20ba087c07c86f10e8a137428485ff0eda296c1978f3f0b263fda03ac0010d6a2d1406395171c0e315400d8f45002e02c405790dd128a246401b8047171e478401ad14d0115004e0098aef006a01d40978af5172203c2097cb9100021ad42f240f1855e2ba203ac0130002222454d8aef110250e457a4035802600d498f807529f62a1c1688af515de000476593f9153501d60098aef0002220457a87a511122a6c1478013006a1dec98f401380021ad4009812f00ea03c467c887481e304bc00086b5002601d45c8858f01e205ac55d8a8515ce04e437b8a6f0672175c50c89dd1332208c21a8fa706461c3c3888b3101ee330406b82db8e5e48d41b4416b81e2004c097807517220abc4209005150504e609780010d6a004c03a80f110ea04e4339940c80eb004c01a80010d6a01d45e88325056501d6078812f002600d4000807508b62a140058ecb14de0ce40b58a9880eb00d4009835d0562000403a825a8563000435a86f7001602ba12dd1e11d962a3a03ac001006a1ad4078812f04b63b2c03a425b8c3e29dc4fe89c112fa298458283f482d7108c086c0010d6a0432098c0010d6a01d2097c013006a000435a94fb049e04bc5e8887505662dac9a685ab171e1914670412f8026000435a812f026241bc54c4131825e004c01a94fb08b62e4400086b5049e29bc078914d15ce2aec50c89dd1332022e3a8838b0646022a097c03501e2004c00086b529f604c40b5812e849f118443c416b80021ad462c8673249d04e600086b516c104be400812f08a221ea098d4fb00021ad45c8887510f2006c00b80190f9a11444db87a529e6366c3a7876705b5004e078803500021ad444480130262050c12d8139150a05ac86b82b319f235d4210928e82d72a1454c8a191332000435a824f05663bdc19281ad02b629bc5c78d61240d04e600081310d6a057c0ae82b3027205ac53785af0b4e35d49c284210dfa09f613e861084b7000444480f10562096a15cc0010d6a34b43be42b1802604c400080f1006a1ad40af815d056604e40b585a705724e1209cc0010d6a0ac2009c001111203c401a86b50db6218400983f7133228645428abb1532350477b8a6f08362b9c6298323086a3e9c45b8b3911a624fc47389370912163c1f485c50272295c7758bb31cf504e654c8a8504a604e4a38820c891320048fe845b8036005c00c895e883700044448a991a824adc542899914323bdc537841b23820e7c34d8a5688372a144cc800111122a6450c8d410d6a211c8a687af18a610d445b88d311d6239c09c841b28e21fe41068ce510f9106e6a08a99150a21048cf8139031e51c419983511d724f321fbc0f100260d7400088890f4a380a1ecc315117d04ae8a38d4d1025004e000888901e204ac00983d915ce2a641ca8abb00021d444448a99143227744cc86b5229a0c8c0458a6f216616ac6d58c3a87d326ec1e492b086471ebc4cf408b98a6187c2eb88b70116280c40f84eb06450f66078801307b20abc55c43d981e2004c095858f000222241ae8a9713fa25f43d2870d0ea21f3c39984eb18b236d470d88330d0219fc2a382bb1cd90f260d086aa86bb50e40784013825600d400987f9013e187c3198aa1235a2ada009c12b0ff2000435a90b3111203c4009899913ba28645378abb15323dac3fc80010d6a21f4210905d0bae163c36d835d0f5e19fc674435da2ae2ce446e835c8027000444480f1002650e4547401381e2004c15cc67318b1004e00086b50256) (ReplayFast.packedGroup 6 0xacc8f0446b889247d400c8017003642b2233c46723c2448c159446788ca119c00c801b002e011c03687490ece2552233c0b108d6116c3eb801b0032005c60488670d3210844a5904b21ba2c7c233446ba9ae4c7c3a8801b0032005c3868c4f192a1e144b485f70842208c825835b21b9119e29b894c88cb47d4224c0011a75010600c80170036119423391e10c3a256c020876f12a9010623280190036005c23391e10082011c30c861d0892256a233c01b0c32005c00c8e2688cb006400b801b0c32389c98f861f23c111264138c40884b01dc150918c88471ee48b1441b8bba1c4c41144178c822f3a20ac67715f10fde30681b504e90fd6307829f04ea06d430943eda3061d221f5c82107360d421f4d13f0a0a09043b38239052245c40228d6122de42121e7c88d0c9a35ba1e5ca09000228921e4c69d078f29d40008a6687772a7c0008a9087430fac362436b9fde29ca1b4c5d715690d76788800104b50cfe7878e23270d06460c88abe864b08f4862431794fe3a4453c431194ea2bb41148c84860f09045bf42e3895613ba16dd3fb154a18d451b42d19d120ddc1ba86bd0d7201ba15ec71510450ae61388560856f5354a6742b197ce44fc22a8b6a855f13e4266853c8333132c00d84f503310aae1d98053090e0a1214ac6d300021b62145c1d91bc5008e000802284b7175c55941af89fa06662e3853c82d73c6c566414781420274193828500de127209cc39b066e30da099c61102120aca098c1eb05ca0afc1199099064104be2399414821b000453e41019b2a2a1a078c21f0e8d035e00086c30c12212a021c0010085022e0ca819306c501d682d835080871b0c27f884a806b187c547401387124eda005c1c1101a31d2000c0130016000435a888500c62e4415e9413043a2de409840138016209c000800b043a018ca0988251cc9002e009800b006a035c54380010fea43a457a86b510ea22241458a9a806b002c01a80010d6a004c66980f110ea21e43fb931f08ca0a7201ac00b0002220401a80130d6a010c0b5812f0539010e0058001110200d45438a710672222454d8423021a2bd201ac00b00262d148a1400b8026000435a808b193a004c04580010d6a334c03a804301e2002c099803502021e0443a887918da096c76587cd08424aa42eb861f22f6005c00c80b121ba251448c80370ea20ce4411870f0e223e9c21a832311d613a45988089028e0a541e741339a260ac2080c0010d6a334c078800b00862a74a62887881e3000435a8bd1060e0acc0d981af0201002e021807501e211cc00086b519a600d4689800b03320adc05840f188e6000435a8cd30db6218441e8a7301e204e45e8830701d2403c080cbd5171e19c432080bc80eb010c00086b5168a105403a883924ed010e00086b521d21a1c0218879021e04cc00b8101015e289c8dd879323ed0406239878100021ad4874868700861fbc8a088790842043c080813322f6005c00c846b17e641ec1f3839520d24b5c1558e7b08fa08149a0830f075a0a1a099c1330001043e6f0866d10bd022e009808b0ab6035c00082b90b1e222436d8861021e0abc5478a7713fa25f430f82d1152e10d449f83e9151a172c9a584dd19820f247a842d1a8ae37ba15cc0010d6a37b2145c28b1fe90abe009808b021e2c74145c7a31919043e00088890142035c04f836b08d6156c4408a9d021e0a2c15c86fd27090a2e06b800111020abc544833305150abe000888111120a3e1ca8a9c8517000444088890142035c04f86b506d611ac54e810f15d62afc0808a8908421d444f283e71f760d3c1a88f0528ca421c520820501b2296c1878899075a0a1c13f8053043e325c557410f81ae1fd405080010d6a0cfc14540d78ab61fd400086b516de494433894352939022e009808b025e000435a82891102043c0b58889051e2a745478a7713fa27044be8a97015e1d448fe87cd086a310ca398001138227f43c086db10c20fcc60980d6825f000435a828902d604bc08982b2851f000435a801301162204087888903320a3c15782b786660e5417783ed00021ad414487810db621845db8fa718a64dec3399141056e063c06b8985086a234c4758351069e0364a3881492799035e7d385d70c3e305c06b42b79f4e0bbc00b801923c224642eb861f01af035c21a42af80021ad4144816b0db602c455c85d70666063c50a899507da208c7d3832318a62ce445b88dd11ce1394a4c89ab03e208340e68253279d0a3e00086b51102043c0cc828902d62bac55f945d18aa47f4157881f051d0abe00088810ea2279451082af084a0c5ca32428f8f9a1d446218395018e0a3a157c00123fa1f34234818f0bae1b6c4308b830e6a204410f89a719650a3e3e6875113ca2684510871107ce0d3c1d0831d058e2052063d05f018e204a0ccc28902d60d6436d8979137a27e45448a7b24fe2a0c8bd861f0ea206640c791fd0f9a2bec1ca905d051e207c1918b8317622ce466f89371cf90a3e3a8861f18862bec82e861f22f6063c4fc89bd12f22184191882318c61c4449f8b31051e425c3558cb0851f02e488a42898fee2dd20ccc9f912f22184210887d0f9a1fdc8bd818f0ea22bec1918c5318c62ce447a893f126e1124046831707d239f20b5cd8908ce105a087c0010d6a2d1420a408b8026022c00088891102)))) (q (q (q (ReplayFast.packedGroup 6 0x19b62698e21108e49c22d5c5ab197e0ae2332c5050e8516ae2d588031c1202744f1465f8fbe0b0a329c7b12055191e4c38a7e8c3b08ec5bf461b8c36200c04f8d168c3748749774303860627140b088368b67033c04b40f189ba03c22c4c877036e21d2299c6470ed213fc78b84e98b6213a2270c58b21d614ca081c4e114a20e6c5148e491c8e0df430d8a4f000200145238e77149a040c52d840d1386055c0af85b3238a2d1c2c445b3800229746758a568b132c946bc87712899040e2708a5106fa391c724839b1452293c0008a5d0c3600145238e77149a1a746048a55246e351c8e48373002e040c123867719ae292ca7e8a5289c339241be8e47073618744458a5b111229744c38a470c3628a40ef863507ca10248d7840b1a8e47241b9810309c2058c2c48db514ad162683b93df06e6005c50b8dac89c30f8c1008301049a15eca26801723da140c2a785c909c216cc2c48e288c6b127480e8629a39a0dca30eca2903be186c25284a105aa47341b9861b88ae112c52e8987148d182e5bb8ecb0c1507d6388882303ea1cda1f6c3ed0e8506fe37481bf0dcd1836445885e8c171afc00b45ff80022b122f2c6bf0bc917ee3af90948bef16c414a45e58d82005a2eec5ad036a005a2e3c3ad241116de00e8ca321aa16bc40141a98352069c1bd45878f3616ac3cf45818fe237da2b6c3fd131d15861d38be88abf1174808454d813e02842364539884235aa29bc6cf002d14ce1ee8b2702fe01f2297c331270114a63518fb08a4f45045a8809687c30aa41f045098d7a428227ac50509e3183c35c84e98c260fdc30744e59a9e2af451f86291559138e52187d1147909a6134936e89c347b43cc903f0a9e005a26dc76509970a7c13a449ba40a28fc31a8aac89131fc43f9801688d7113c00b426780fa1a4c194943e8137026c235849f064e099c238c7450472200a235c1a908e2366a04dc4a70942099c87787448133185c30884ff0cb9025e04b809b0132005a233cd95151511962bc879888930544337439d974e2be21b3c1df0c9e37e219ecdb90e990cae0b3861686330ea468f8374859315bc69242b380022b2a0f3c2cb0655046653d833914c902e60298e8902161bcc0d581e681630a441f48241227e2dac0d9837680e700ec01e8c85137101b63b58986808b18943744041802e1afc64e40379012121200dcaed00022b1a00bc465002e01b400c801b1e8a0104058803700e6011201bc861006e010498080b0815f1eac422403788d6219434c82b30232315400c80170036423c036846b10ce3d1405784c508ce10fc43281a30842251401b86a512962c4c9c78945123215946098b3880e71f34039404786a60d3c0b882c92079011624488668083006c00c80171e8a01b402089b3171211245c991f48083535c98f8045268202e4057839f0eb2010422491f50032006c00b8047128a246401b8f45045210bc8d383672072207c410833d180a125c43387370d3217f40d087ed23c22c4c45c8615113a234427084ab01fa256c3208feb0bd60e7418c8e9e8173005c00d80190172268c4148954817311248fa84c50936006400d80170082535c98f804526821d6422491f5128a246401b80b910ce21a45e487ed09b60e34114932f06ce116c40f833d0676280ca2c81a1095627cc45585eb128e138a05cc44923ea302424d80190036005c02094d7263e01149a08759089247d44a28919006e218c0d18f990996136c1c6822908b62d8c13c8497103e1c3c45583651142251c05c85ed09c719dc35444db8036006400b8f4500da119a265c04129ae4c7c02293410eb211248fa8f990936247c00c801b002e246401b8f4500da089c21f87351366207438787ad1142433c1cc80d91dc63d242f7867f0096132224dc0190036005ca6b931f008a4d043ac844923ea11cc4a28919006e3d140368399182613141e0849b099621940d184db044e10fc17387351366097c40e87ad0416433c45b867f1145136e48988c3088613661148496899711248fa80190036005c262849b128a00dc7a2806d0fd61fb4461844108cf119c4d944c5808a4d0400d8019002e001c4a6449b889247d400d8019002e251401b886710d22f243f6869911861a9c159449797de1fac2cc873888df207c19a8337114227ac46187ed0e69119e225837a88b7208440e875916c6218c997427984520e343ac8735103e0d941b0819f0e1e1ce47cc826b01e603dc4f98b3112423d22022c46508ce02bc00d8019002e3d140368489008909de2bb904318c5011600d8019002e00dc48c894529ae4c7c23380af008a3154087c3950dc101167a2801b003201b400b846f13662e2400c80170036121c7f58467008a3cac22d894b0032006c00b804700da1d3405887d70935011600c8017003611bc4d984871fd6119c05788611e8a01b43e68803100a33fc24b894d0d3201144a5837b17561a1c336827904ee043c428933b238d11be233846f016241c4057446f88ce121c7f5846f00e5126e057801b0032005c67f8497129a1a64212925088df21841ac846f015e006c00c80170f9a200c67f8497129a1a644a591c524a1121e23380af090e006c00c80171e8a01b46028869171226ca24bc0af1e8a006c00c806d002e21ac244c421085e485a233c46b08ce3fac22491f510ca121e34c869d0567) (ReplayFast.packedGroup 6 0x417c27381f880df164439c4019904e00443dc90770016000480487b70f6a1e8c9c286b127be436c3ca866b003205e48b5889100de1ac433580210002033c05a86451c2e183c38185b50a5a4ae41d992f525fa119c4c38a4715061f5c8df40cf8c22185c320850a80df090c392820280230044037855b0f26033c00c82450e321d12067c06f0f72436a037c011003a1ee483b800b270a01bc06787a10902056c04f86b3144d056e01091b6819f00443f882cf003101be152883680231ee483b8011012e4504972855d106e1c6416f40118002209c3dc9077001640240aa866b27be19bc34c86b10d6e1e4c00b871904ea420c26e80111d7638b2008cac114ca385453d400b904e004434c900902ae00043dc800b0d6241dc35b86b3002e0a9c337855d0f264b543e2855f1fca0f94037815b15ee2b0453a81ff012e033c0748cb283ff4a9410290ae82b70044005900902ae1ee483b866f0d32056a005c00b002240243d1884702ae0f943d18bcd036e2e9ca8d818ba5aa005a0adc79519520f8a005c7b5002240243db8ad915ea28844f2800115f2268434c81650c5e07fc0c58a73070a445c10786730cea056c21783f922fe2fb474f800b1625056e51089a10782059454e815b058a40f20adca73070a0cc4a36835301a2056a107c3310dd21b9c04585bb1c720fe4162852f1301062e0ab81ff07ca0f8434c818a83ff1a640ab81ff041e29cc0c5c18b176a546c55f8673031232cc9898cd701d2130455780cf1631083e3178a2113ca000457c89a102ca0cc41c2820f20d22a745208351222e03440ad86730dd21b9c04585bb1301062e0ab855f002e376c22f818b07c61e54224420f872a10bc1988bc7222e43345f6847f210e07ac0e08ee883ff50cc1f082a923e606dc8d787a1153a16a44ab806f254a29cc1028bc6802340240ab87b903fe00441f041ffa012055c5ce87b90f6a149c0ff809721d630fa0ffc5270ab605fe338817f02be01f42a5809683fb175c30f8bc283c719fc1fe93c3117e343446d8277039906f60ef864f0e05029600b87f101490696410862f0bd90336225907513861034436849f094223040f382cb00fa2fa489580cd012e0ab40d287bb25f21dc20c2c58b0942127c0c282d700f906ae9159228832310fc6e3886a830318944cd8b0882b7076487941458806373c42340e782160b4206ad1ef08aa1d24265837123bd032e0db8d9a816f29a41e48a648087018c3b580d50cc22f9c00081ff00c61dac02180e7028a005c065882500022d940a180b681971dac1dc8651184e1acc1388b650cce457406586ff0275051602183b900c61dac000809f028a19440ea86b710964a9c0d681fc828b0004021814501ce07fc412800115ca358c7a99270816f0cfc05b40d58f9a03520a2c64b0212339a08bc1071755035603180d501ce00040ff85aa81cf010c031876b0e3e018c000882503fe03545728ae309a629ac628850f163e29fa021c00103fe20940218e6481af2a541c4809b99fe2a02021c043003a018c3b5800103fe0ed406b809b022e0514073828718ae015c00b86c71e2d039e1da801d00c61dac8cd821b00ee039c8608d9b03c6127204dc3b50ed622341e7805701aa026c14341458086018c3b586c30a0e47c40ad40d7864e035c446804300c61dac00081ff104a03540a2818082b700044128ae300c607fc28382712606401c3344145803a051400b91e5053e06aa0a2c6c70321035e19383b50086018c3b5800103fe209441f80d5028a035c32b866d07ca056c7398e8b0322005c27e823904da14f206bc01d01ae064400b91e5035709c45cf4191803e027c7bc415b853e1b640db81ab094105161da876b107e007c00083cf0c86051414f908b109505161949077079e007c3b5826f0cd609c40ad8a1a8137466c04d4043800207fc03183af05ee2b940a2821f1a6e20940218a4114e64dac6e44043800207fc021806305ee051411f820f022e4b941d7876b0e862b9425c8b170aa220942698191037a0fdc44681d704de406425241bd904a134c031876b00861544000820f022e00841d782f7028a07fc3a184f915ca08fc972819100ae06f4143826f163a3b42137c32904dd06f63b5919b163a3b44446809a832300040ff8825076a06446ca81bc85ef00040318043041e045c1d781ff0ed61f3430d87cb047e0bdc27c805715ca0a141da8d648c37018c3b58551000207fc9728803013e289a1d7c0630ed600044cb8be7013e0274401420f80421dac90386650f961d24120861a822f2094000806303fe2b8c06a81170cd906063368ae3022f0fcc5168a7f27fe49fc622404380c62094269876b000207fc04b869f04762db43a2880305fe2da404e8043041e0ebc27f81171ac219b41f28181076a12746b98ee0830334dc0c0933707e625221d7c00100c61dac34f823b0e8a200c17f81ff00ae0a141da8f28841f018c04b823b0ed6083c3218b7f17aa015c08a83af0509083e031876b012e08ec3a287cd0d3e00040ff820f022e0f3c6b085ab9e9a0fde19f88668087018c3b580970d3e000411d8745100602745b4869900861ac41078117079e35844a7942280871a64031876b0d3e000411d8745100602745b482ff0db2010c1fb8ae500ae358414283b5129d154600085510b5519b6269866d0d272b6c57c84151089)) (q (ReplayFast.packedGroup 6 0x2a2c00c80d507fe090c2398a8101aa0d6468c8a8714fe25e44fc89bd1052082469b8a8927fe31441978ee3182621246e28edf080609f421f8f611302340213ece4d10cd090e1c78a83021a2a2c00c80d520e229da00cc10d15163464543864100320d64121833f1ac61a6413e424380320ffc1ac838f150604345458473048620a469b8a89076a3d046098359150625e44fc89bd27661f5c6f2908f0646219c59c8cf10e4e125c40c8229166d0ed668c8751150d090e3208243089100663208d19150e00641be83f72949006652f8641076a0064224c4491511006652f801904873464420882a803319041da80e7145a0e3c5418d19150e29f4a4386b117aa137427d84f7022604446c8917b048646e400c93eb0f3608143e68ccf0ea23442073c3a901cd0ed6320838f021a2a2c68c8a7715062a1c3a887d710ca1a643078e8909ba28b454087331052207c4d58a88871f0ed4243838f04e9121e5ef84ff09d22c6a1c7c3b504de2f7c27f8749043e1f3432480d51a322a1c516838f10ca1a6404c80e9190909be27f826e87ff34641c28a86876b043454583b514f63464543897913f226f46ab8a8110522a240fe8c13072633c21dac2cb14f60ed413a8a7701aa34645438395072607f41c3848718a61b6c4bc89f9137a10c403883ff108e078c424448792f227e44de86e0876b346454380d514be29ec2348a47076a2a2c0fe86db0a2625e44fc89bd06461d74609908f00d2318c49c85c51cba22fc3538cb30903067c43443b591120ed2234c2411ad20e9c5ed44678d4653e2224cb8114f910565a6881f16c50fde52f80e701a90f3e40f872f06c90f2630f897913f2297c69b8b5e8773077c1d484a4876b32842f28be1249a21e203ac0e100e90ec679f812a875f170c63d881b228e0ba445f43ab902a205c3ad85c4872719fc9099312825f34640868a77150e0e5409782ca870f10cc6aa434d8fbe10c4433412f951625e44fc89bd229a0c8c0fe93c281ab04341658841025e2a1c9ff8a7f14be2a2c1a68a7b17a629dc1d580d506ea0dcc53e811300c60924123917b02221b0c60f87c281ab1084434869914fa018c06a91ef106a183a1a6ca8b178a108465e8a2d0762547c1ba42d78d46403437442d18d4644b2097c2cb14fe297c168812f05ae0cbe08d862f0cee20b4420882b294a037c2f6882114fa17c44228ccf004613046d042d7825e18bc33b882d108220ac06f87670bda0ac49e383ea825f19dc4168841105604bc53b82d705ef1d9c15842d7945a19dc0978a77021a2a2c6a388450f4626f423b8a7b2332042c2298319098a1f343f08df514f90ac61588d6885a3291c1cc82cb14be29fc3178841148e19dc4fc89bd025e29dc168882124fe51446e68a7d0f460b5c51680df199e17c42ba89ee85af000454583a91a8e042c18c83770f9a3c2c85487e104021e6a168c62f0cee05e42f68a2d10920d340868a8b0eba19dc0978a77075226f4628847714f6042c18c837710123ada167c3ad0c9202e2165c62315110a9619b80d906a5010644080411a260a762f2887884eb0434545426f8c8213c2136c5c315b109ae1c3832e848b207c98a4239872615b210cc63917b907160ac821882bf18c40e24153836a143204bc153012d05660ac80968223044404b40e381c6025a072c15f012d007e00f80e482c7007c0b1401d803a058a08ac01d0229083e31b8fc684071ed40b28acc83ff2224689860a83eb1c2c57c40218042144209ec0d101d204f20e4cad9153a072452040419a2611a402041d1882a2b6a0c1caf926c2219a0bcc677188905960058165234100465a080a48017000400887b5105a223c0aa800b0f7240243db816515f22b6454492f5066644040bc913f17ce2d042d7848703064cdc52082b103a20e9c5bd9068830709041d680b1157e2f1421085c682f32a2457c936b14e60e144338bcb0f9a087c911416580221ed400587a328a1055600087b50022002c80487b702aa05943d18179280a20b4134875128a22be44f28ad915124d843df8dc310262904199839b172e41a41f78e3882f31e8c26a87a302f2060c5458adb082a21320c1c1790ea220b444787a319f62e4c21081830766001496041838f46060c187902a82f31d44416888f0f462be49b092f5102a505c433830f076610840c1415b98121a843df852882ab1ed400587a300c649b2063ce052256025a008c155104e000400887b5001640240b287a302b600f40638abf130a2b045028abd157229ec3a887d710ca451c1918fa71871031e3d187b520120594000800b002205540ad86db053a175c30f8c17018e2a2c57c83cb15da0c8c7d384350ea22ce449f893703ea451c35581a10c064ac40bc41f59ea226ec27681798e62524a063cc170c3e175c01e8bc3018e2a0c5758a150f7e0c8c7d389671cb63552063c61f0bae2f0c60b803d0ea21f5c5c98c091e66031c409881503460bc445f88c3126a318c47785c5063609ac27381f5046105563dc907720124e1435880190cd615740aa809682b7056c00887b515d6002c3d18fff108d056e41380010f6a002c80481650f46056c4bc89f9150e2a2454587510fae21944238323102a1ce443382c121ee3f9a0adc82700021e8c3da86db1b2a2be44f28a2115ea4d843a8881310ca451c39c88670f7e10f445388bf0c3e) (ReplayFast.packedGroup 6 0x22dc48f862f08e613242ec85ed01a207843748313158206ec72586491d1e06546908a7482ff18bc06f85ed182644d2051c69903a22be43d18a430a660a345678589002e156c051935521fa05fa2c4c44d277615549c7428d8d32113c14688311c89054e57c869325ce135c57c87b10f5e1e8c0e88adb15ee2ac42e1863915f211cc51289a519ae1bbc34c819710920f940b68c63115224fc47081cb023619742998cbd25ba469456786af0c22163c0a980168adb054c0e9815d089e376c0dc44d79e1a135a2afc76500451546474820c8a9748dca0883748a6f05b40b881268a67316c545452d8b9a13442a144fd87b6117c22e8016808713f47a687d1008614b4a0140438fa2209c0218ac88a5b0874294c7d11591149e9458aec8a234d84575450b87e63f6a1dcc0a128610ba63b68c3485ab115c1d481df0772128416a8628853b222486f829c857f204c40d82bf05d22cda26dc69d077506ce3b68be6819713fc06e87650a661d241f682010a16032c7df8617016a04540d984db1052477226dc00507c6002a065c7650e920fb41008c3306760a7c26d827501961af40d8800507c629f2285cbeb0c92142a286cbeb0c9213fc285c0dd0eca042430785b1240113f641385fe89db1f6c946446390ee21d423185e489d348342c49165002d1356a359196898b037c51a4455821623cc5f58058889313ec2a040b9875a02e21ffc6730e050fde35e8a12876b10cc5a4438f80022b2219dc6cd0a6d0cbe83387068633113c6ef42bd86624102158c6b90d7a005a13ac6c70d86005a0f2c33b0579058e1d6814a82ab184c30781090995052e0858baa825f1a9c6d7410d88a6115400b40f58bca21ea073c0e7035a0072073d401035a058a06acbef0fd625da00ccbdb06e5002e3118a89065e3464543801914f218cc4bc89f9137a20ac00580d514be34dc1c28ee31092211420187a301ce03d462685eb104622dc26188cf114207dc1b08365033e03f413a81fd19e103d65448d191056002c06a8a5f150e006453c8633070a21143d180e71092100c7718d371876176493f8a7d00022a2c7a090410f5e00045458a2d065e3464543801914f218cc4bc89f9137a22dc7b088a114fe07a4358864517aa183c0f286f481cf0cbc68c8a87003229e431989f9137a037c29785f10bda081426084c714fa1ca44f783f681ab002c68c882b15120cbc543801914f218cc4bc89f9137a3b8c42287a301aa28b4a5280df0bda17c441085d90982131c53e8ccf040a3d641ff40d586b20354544800b187629dc07a8a7b0c8a039a07acd19150e006453c86331512002c61d8a770752351c42287a31092100c771832f12f227e44de85d7194e32ac6268347098622dc01888a10e221c545418a8514fa37bc086923722f5002e68c882b15120cbc543801914f218cc4bc89f9137a19cc9ff867f14fa000454580f501a2037c06c85e3145a002c53d814b06b204bc4238403278e0d1c45b815503be0ea401888cf00b20ac409b88a101d207a438a8cb319a22a1434c9140825f052c1ac8d19105619cc9ff8a8914fa03d406f8a2d001629ec2f180d900022a2c33f832f150e006453c863312f227e44de87a30f6222dc46782b1114207a43d28a8527be1dc4668812e8563137c7e4860701f504be3d182b122f6351c09742b1a52e51141bd937127c9052e68c882b0ce64ffc5448a7d01ea037c516800b14f60004545867f065e2a1c4bc89f9137a297c69b838503fa3d048208b13028a2ce2005c0191a322a1c9c286b1216a19143358bd51c2e183c0d693050b4e45ec6c8940100161fcc9c140f5951229f40008a8b0cfe19dc9ff86731a3220ac1978a87003225e44fc89bd071e03d452f8d37076a0e149cd8403278e22dc4548b3911ce238426983531e824104589858f03fa29ec9c286b10cd6052c05a916903be191403c91d8829700642de8545040a34645438a790c662f543228a2d1742291c10683c903e207b4394878f02ca2a1207ac38f151229f40008a8b0cfe19dc9ff86731a3220ac1978a87003229e4319897913f226f458e884714ee100c45b8c631152234c47084d302aa291c7c38ba11d2a28b42f790b50892130c53d872b11420cdc41188c5029603a407a87e70631052e6598be30d4e052a0aac0011516006453c8d19150e0e9c1e482b115061d5c262837306ea44ac10f823d01d2325454292b102aa4f7c3b88a7b229e45ea269d00d039d13160008a8b084204344b493df150911265418a7d00022a2c9ff8d19150e006453c863313f226f485a8a7b189607f467b86a701d222fc3f68318871f2a2453e8d1910562a1c00c8a790c661e8c421838f0bb60cdc2f7835506a21304102839907ff1ca41fbca4707931d9c011438f951229f4421867f27fe0cbc00c8a7912f227e44de838f098617843d888b711420cd441181f106a90ed668c8a8714be34dc9d3438f9a322a1c00c8a790c6627ec2f78a2d104249fc85a8351070a297a197ca811052304c544427d870a0cc47a04243885e043a086c45308aa45ea00cc019021a2a0c3b28a80821b346400c872b004629f200cc2cb0486144c1c78a8300321b6c0868a8b14f63464543897913f226f43a887d71e7a3024353908f18260c8c8984243803229ec1c78a8304ea34645438a7f01aa0d6434e899b079100661c785f3021a))) (q (q (ReplayFast.packedGroup 6 0x2e602089f503c2029c05483b68083078405580a903a227f419e84830842010419089f1014e02a41b9837b075a14ca020c07f01020174041805b00be0c844f8824112ce087c0e889fd03c20cf41e68a2101721d441f98b3500810cf628584af017242d450440b983a20c844f88a0d067a186431e86390c4a27b450080b914090cf60e889fd03c20c844f880ab014e02a472b83cb140a120c21091990869074622b8a05067a07442138a0c83a30cf40f080a7015210d419e8457140a121c19089f10a2a28042af8a15227e13740e8829a8abf1d5c273829a8a2b077c1d3864f0ee60d9c0298de329aa041c296807d030e06240a380170b9638fc0de4457864227c41d38ef31442145422b832113e2078405380a906ea4664299c0e92559115e7798a2108ae145622580bb13f10cf619e84570a17187c5024457864227c48cc84ae867b017402f807f0102020c02d842108ae289419e8b9312cd12be31b89ec867b115c512810d08420c844f880ab015a09040e88f3310363cac3e687a3067a2862243c05d00be01fc040808300b6309221ad02113d9109e72b83cb8d3a0f2a0f0c42703c228341c289f503a218bc1e583f3886a3cca0f0c1e107e60e6c4f643f387e60c844f8839513fa077c0e88f330f9a10d4512888908ae48c407a44358f9a0c844f880a7015a1f5c50a82410e9a2f9c26e876d0a4628020e8c32113e21d440e84041944a010450c43f387e6109e1ca89fc87e70fcc3198a0087e7078430f8a05064227c41cd89ed00a623ca1e4c7d710310c861e5807f01020174041805b00be0c844b383c9143a1d647ee43d990321f5c1e543d181be282a1e6c3fd26f50f26190806314110ede07981248643020c040807f00be016c02e8c250642209c50e875d0792087c1db8744879302ac05383991f810c8602e805f00fe0204041805b064230921dbc7cd1e650e7608991ec86430c843b18a1d0e9e02ac053839904c6087c85d8f3286ab1d348f6837686431d9450087630e9e137450e86330537029c0568522851b219c43281a304ba27345048b1284bb1a9455941a5a1ee0c82095c81502560f620cdc0bb151505ce35b844f106105260918193024d03162f1882280b304dc09d864f00b102ee0d2803302e6267405d843511d6234c6098af707e621246ca8333000e03141aa85e301b20524411828d079903160158d9507e621242bb908f1b6a069419988a9117601b446c88e911fa208c10683c9018a066a0b9c173005636541f988490aee423c6da81a50666304c21a88bb11a623ac47483c902920d441cc820d0012066e0f693da8293304c1f988491b2a0ccc2f180d9104605240cd825c82e70fcc05d88491b2a15dc84781a5066634ac1aa837d073200a40b98103115222ec45b88d911fa178c06c882304ba108414689e925b235ac4b58aec851b10ec21e851507a10976996928f051a145205dc1a507e60ccc000839d1b2a21242bb829b076e2e145b9835104ba0b1c45488bb11b223f45488db5079202ec0a48089084e337499643c987e60ccc1e6934705da33721dbc39515210e76000803306322b2a1c8c88918da0eda1c7c6bb111245441ce431982d2222490a8313063217941c78b7719a60e741c843b79112085476587f5002d0e764448cbb1d96005a1c8c333170a06941f988491b2a15dc12e835116e600044e68a6715662b1c06c90c30e1e3d64036438fa42a0e3a18cd21500022b240b4888918d90c4e444837d07320e6c08183130bca116419384a503be28f468993b886270e14444800116ee299a14dc0330565085643b887508b217920b4c001042901b616391eb046900ce7b8803300023d32019cf4302d23dc4031829b00da223441383f306661c7c41f8a390c9a142c7af8f9100ae29ac102803314a50a6e1f9833306fa0edc1a880df1d9d05a60b48f18842b21040b58c5a82d330ec214928f02d22c742bb932d06663df40d283f3042a00a405d88bb18c623f446985e30292022428a8822851b02240a4421586a20d541c8802b03da37c20d2cc5b034a3e1450e41a5941219dc50683f3066641a44f681a50bae178c5028351216a07861c289f4834b06944f8833307e641a44f68d950f4620b45048677141a078406c835106aa0e1410289f5142242d41e48a050e52187c75141e18666208c6ca808100fe016c0f088d711f2052428a934683c30ccc41189f11352259402e83f311ce08d46958c6f070a27f44fa81e111421c440e841e18e1e074650882f71429069600383ca82ff00044e6417b895e3bc20b2c0010ce60594414817a82cb00040b28a4314ea0cc40bf86731052209c57c8af7014641dc83483e507e62a2c62c8845199e0c6457987a3040a37bc14d801682cb00047a6800110522be433980a320ee14cc62c840915e615b40b28def033b40fc00b417f834a00044138af70736290c96c819d079220a4051907702fe08520d2c00110521e8c1ce419d9e9a29741cc8af682ff13044168673000205fc85a9313158105fe00080a282a70d1c0d240a382a62be434992e709ae2b6c57b81d10a262be43d887af15ca28944d2817f01462be43d889a50f5e289456d8af715ca144c0e8817f1486304c63189250c5e078493485eb033a192440e8acf0bb21b9c2af85bb101e201c24384ef0e662bb20f0c9a5144a144c0bf8a431826) (ReplayFast.packedGroup 6 0x874019471f82b20f7238dc99b06410c062e280691271018e0318f7084970c0412547199eaa1282385c6e509091a4e06c80e10d250a2e1d9828a8e1302ec53f47018176002a37fc8cf06050b4e14182d30509078e1c38c530bae187c5e18c3b021e2c7421881e28dfb32dc53346f78fba0c82166c4bd0ded085e16682168def1404a1346f18142027414a46e1860623bc118460d9736183236cc06912451b56497817e86df079c4a887b285cb1f3414842bb86de16ca0fcc2f903f1000e3a8800302eb1f5c8a388648007313c3a882e51726068c177893306421f5c70d8833108e21140ba82bb0ad20744001854685cb1f5c40a82e519291b4e3eb86afa1ee2052021c0430d5d1b363e6829107a91b2e05083a7021a2322364c20b080642ba362ca3b0c562ae2360caef070a29ba35ac2a11a911abe3e88aee85670acc930469b9c8e29641c08a70848b207c1c68279048a371c1814695876e0c0a349c33d02fd04ae17c817e80830c3c8d7849e807300e4020812a80db0104036466d8082392a121c0390082090a15fc041057d198601c8041207513b601c804109d9078e020803903c50ebe01c8041075d056e01c804102b5195e01c804118050e8602083a0837f00e40df4651808200e47ac42798072010413c446f808200e4237410f808200e40874277808209da023c041008d0d0601c8041068112ee01c84ba8c9b00e4020881084d7010401c826a8c9700e4465464380823122318c03900825302314c03900825422311c0391ca9186e0208b368c170104a8346078072010466f406b8072010403545ff808224f22e3c03900824f0a2ddc0410072229a038c039008201c22d7c04100725152223c0390082111a2d5c04100721b822d3c039008245ca2c5c03900823aa223bc03908ed162602089fe8adb00e43934245807209122afc0411f51154e02089f28a9b01047f3453380720104740450b80723c9226dc0391d2912be0208e9e890f00e40208ee888db00e402089ee88af010401c8e5a886b00e40208f60884f00e44c043f38072010479843d9807238e21e6c03900823932007c039001d0f2e01c88a4879300e444e43b78072228219ec03916610c8601c804116250c0e01c804111850be60208039117d0bbe01c804111550a6e01c80411171023e01c8041011d0a1e02088a883cf010445d4069808201a20f0c041116d07460208b3882ff01046314173807201046004167808200e43f441199526136c54740118eda0042061c1d3021204fa05cc04100720ce458f8e150872398c8208f410b3a393404780c3017e23f44118d6707a60aec3c340b185f2079a039c75d149900fe08c8f40807b1d6c63d40399f02278401c80b880770e9c0584039807226d40bf89e91f02278401f89d9007a00ec0b3807302c627044dc842f187901ce01f89d9007226d40b389d5076602c44dc80731f020e144f041679f020bbc4f040399f0227841778f8113c20e640b989b913aa00e44d881d1138220a44f28bd302cd074685c89bd017620a44f240399f02278401c803b0c6e3f7a0b9c03d02e505563b684ff0c9205520b9c03b1909059e4e890b5139902e64d88637073600e401d8fde807f02e47c089e1007a00fc3a8941c817305fc4f440ad86962122055c61f14c902a62a6846d06160c0a053c61f0c662a82052c2a9054205640a7855300f9020e0e9910b1bf1020658f807f816e2192019c0331a31017e14282870476466a02ec0b70e11009e02080271f3e014202dc041004e00e459d40419de628840208a1d1412087401989f88083017402f807f0102020c02d8c25014a0104041808100fe017c02d805d0156029c4b387510152286479987cd24861e6a054c07f01020174041805b00be029c4b3875124c60292053c0a5043e01044fa81e1064227c411f823b0662029c500836501d202a430c86390c4e283450281670c2102a60538a010eb60c844f88f330f9a1d9c6c6829a814f078405380a9076e01044fa832113e20cc4052821f03c214345028173141a0d94074836713fa0f341f940ab814a087c02089f503c20c844f880ab015a1e8c19881d1142a08fc1e4875b14020f2c40b83650f9a03a406e8a0502e602e450689ed06ce27f419e83cd144a28842f2906087970f243ad8a0103a2285431b89ed0a1a142a1e4c7a3015602b440d41d18f4602ac0568751103502960e880a514020c844f880a7015a18cc50891ff09ba0f620e8c07f01020174041805b00be259c0528a010eae07841e58a050792283405580a91e6607443e687cf144a286435d838f10fa343c4fe43cb8106020403f805f00b6017461280a51402189c05380ad07960f663ad852287970c844f884dd09ce47fc50a43c9814a280431c8a11015a02a4377867707e502960528a0d0792285419089f116fe28140b9c625084d02960558083010201fc02f805b015a01741ec87cd1422029421a8d76814b0f6450880a5079228543f78a25008227d40f08173079627f20b9c829144202ec504817313f102961ec832113e20f2450a876d08ae28643f980a488af0f643e680ab015a284421ac8170f4a0fce4148a2087b30c844f883c9142a1db43a2433d80820cf44fa43cb885e4d9219ec42f06790f2605580ad0ea20f621dbc9ed0c6e408219ec1e126c9074605580ad0eae0f2204bc09700f9)) (q (ReplayFast.packedGroup 6 0x1f400b814f028a47e453343198f4640fc3cc879b0b3e15e41508017235e2d6403e42679ee22b2c7508acd11120c642318a7c842b3dc4565821506fa0c4c1c2839907362b345338a4f146a222c229810d03be099c1a585b50b9617245518b9b0c1a1d6c25387a31b61099e445869113161a3c20982668697077c1a58706842b3dc45658215159e3a8456684210db6262405d8a7d211e219c434844b0fbe299c1988f411a4219842fc85f51b7e10b225ac88b10be1c1c0ee8b2488d711342354215911208521f9d1470b75022e04581ce86971a642f28acf10ca21a421087d71ad22b1a189cf7115960e6c51a838514ce0e54548837d062642dc1e543498562393a189c34b06fa3dc4565839515220e64527838514ce0e6c51a8ab30c3e262405d91b1211e0c8c1a48a7d03a2112c6b58ac70ea20fcc6da8313159e2b143eb828d0a2a39844ae44ab85e21ce21f9cf7115961d440ef83e5108612848538889061e40ac56743cb817629f21a5c84102d62acc7b88acb069321241a59064852f02ec74d41ff879623820fdc1fb03de28d20fdc11b0d0219fc4c4884703fe0b1c2f782c906920364466826f0062194425a81fb1ea107fe340867f0bd20d4419a8337108e0b1c164817f119a0cf42558f8f03f7180c0d080fa82f73dc45658c1313122acc12d922f0726329c0f08347104605ec38883b6828b2b1c19881ff028a3dc45658acf0662410413e8c1313120a5c11681fb06420b2477183f283f713544c48f7115962b3c0fd83312082304c3f585950646186c40c44d59ee21d44565429793123dc45658acf0662410413e8c13190a0a5c3a88496852f0be4190829b02fe0b244688393108a3b8c2ba8c7901f907ee198904104fa304c05d87590d9208a46918497064223dc16482971dc607ec1f941ff9ee22b2c5678331208209f45488ac7182626240ff8a4f0eb21b24114849705f20c8c0bf41ff9ee22b2c198862f0c6e28d456181df0c662a8c30c8ac71826262412983b306ce378c07480d1190a0c8c8478353045a07fa192cfbf1545091613c87d904890a764308a7d08a23f84559829d003622241c8906f1d9621dc56486bf0bca0c143c88a6709aa0c9416a44459f2e0004735436381f20d8c0d18cb2885b2f0c1c9812a82cb2b3c0b2835d085905960b2876501ba13fc3a4830904ea4fdc30b442d90522be453a8a43158203cc7a68af72772547439f8a750662290c7a68af7135603cc31b94bd212e068c14d864d122a3cdc222442b8766038c09b437186e22f6a200c76509fe044c08884cd13c612fa1cfc2110ece434a1a2c2d71dbe195a16cc0b107bd08be117842b06c10b264c4867f03a10316062884683c710b4045847e818b3dc456582c90d0219fc4c488430f6203140f181d1158e23b415f8751215e0d3c7f88335213a08c439a41e3818a1a044c4867f0f62078447381d1115e2b143d28ac91ee22b2c1648a4f0cee1d9c1a290af14ce44fc0f182d904720d5c26e8aa3009a17a42904345958a1d9c7b88acb0eb62a8c37e81e39ee22b2c4c4830717ce2acc3f781e3159d031634089890cfe1ec40f088e71ee22b2c164806d041a0cd40629114857f202415f84ec85b3179c16c8350857f11f40ca848484df1a0433f8989104601b442341ff99de07820f7cf71159618dc06f85ef073617b4340867f02f202ec53e8989211e074446e81ef199e14bc11c8357073e207c5338a911086130c25584ad15462b140ff802720a107fe2258f71159621040b5875d03fe2b1c3b28f71159618dc137829d15662b3c84881fd1dfe0c820ffc84102d61ccc70d87d7159207fc56741ef9ee22b2c31b80df0bda1a044c4867f211e078447385ef098221040b5820503de003426184ab02f612c41068aa3158a0d1419882c90eba36d44238a6715222b243d181ff0e522b3c3b28d09158d07be06f86370bda1a0433f839b211e078448f88e703a223740bf82bf06a23f0c0f7833c857f18dc06f85ed0d0219fc0bc85ef07fa0d1441181f1057e13221cfc39b01be333c09c8357066a0cf4201817e857f08345d081ed9ee6475a0a4c0df1ee22b2c1cd882106a608141f584031b82176c2ec881d13122b14319875b064607b432881d103c213042f08a4f076e21140f587a30e521d9c56387370e6a145c0a484ec83db3dc4565839b01be18cc4c485ef0be22074410825b0bb2176c1f5867f0d0226ac1a98843080619440f083b703da1d6c33f8681131201a449981d11202293c0bf8841152205ac05d8a7d1ee22b2c15f85b90a8e1e3c564838f159e069440a87d70fbe2b1c17c908104fa299a164c39f063e405c1cf831f08021d741648b7d0cee21040b586730b363e347fb8cad02fe07442da884311ba24dc24281bb032a07343a38865159e18dc2ce85910b723d445518ab30d761904381459d8b3a0be23a3c9370ada164c2cec2f10e821712200c4012815166e3ae839f05920c7c5be859b032a0ff424242c98f5e0b222cdc2f50842166c17c914d02fd166e420816b0b3a1f643ee859b0fa62b1c5678ebb1592362435d8ab28e8b1ec48a288468e830e8c75e406380c62ba239fc3311fa51cee0478904815f19ec057473181be28f20b0c27102c1194e18e8652827f0754083813e8e4f007c37a413b837604ea36cc6d909911c867e8833a843b037c51840339ee2) (ReplayFast.packedGroup 6 0x2c3c564428d884235a212dc05915863dc43178aca849f1cd439c870f09dd01ae5628e6b00d60f2a0e2c2f10cad054e33d84270ddd01ae1918f7115960164561875104b621040b581530c5e26241278a4f18a2304c0bf81d100d607147cc84da84b7100c3d88fe8849f3dc45658059158621040b581530c5e304c3a8898918a20c8c84781d102fe05241d9806b038a096c26d90b71b06299a0e2c8230bda1c44387869280d71f64035415382a621220d6c0eb0b1505a621f8c6a81cf0bd4164401d9af250cc0d8817d0039011602c8ea102d63dc4565816914fa11840d6805901ce1c847508acd0de22acc34c8ac3008a316466b81bb15922a8c3f781c5197a28d20e2cd690752351c31a826f235a0f942d48c19109d06b67508a9100b22b340bdc16b187505a602c8ea102d22b32073c17b00b23dc429a8461049e42cc3fc801701ce311c1bd81ad17ca124442a889681cf3dc456590b30482293c3ae80590a6a1fe400b84611b12091c2bd81ad06ea0df40e2873d043e063c56487cd1586262456280e7152233d456687a50b4d039e7b88acb0eba01645618ff7197217ec2da8049055e2a8a062c633072a01941fd8ec101c20d5c4108335066e17bc2f684c302de0cf424288e3063e083202cc0e71d36016454883fd109201640628a9084bb035410ac4330b75081e3eb905309ce2ec439c87110dc107ee31f8b9883df137475d417b852e29f20a2c3fd219a0cc48ad40e780b22a447b88395159501660738acf042a3aac02c40e780b2085443088730d7617943fd83050fee2b1c564870d01ce0f6c12d8e5314f9039e1f28db5088a2b1202ccac500b22b3c4148acd01760a7202cc2150f9a26247508acd06961ec43d780591b96074443382150f9a3a84566834b158a1e9456483cb082607bc3d887af00b2039c8d78145158e1fc41378a67087e1fcc00b818f0642219412e864503f505167b88acb042a1f3423989890ea22e4c4328849034610140e8817f12020514533843f0ada0be440c8497045206920a2cf711596068c3a881df042a1f344c48359075242dc31a8589156614541788e610e71039e02c83911d422b341a581ef03be085418987a515921f341e584130f5e1ec44308473131201e4609884910ce07441f2817b040e15f49dd81fb028a299c1d491f90c6a366407391ce83f71f343f8801704de299c21f81fa82f7212410a84130f9a18643228ee302f60a345638de50fe2299c137c3a90a95081e7b88acb042a3a84566834b0f4a2b243e6839103de077c4c487b10f5e304c0e887030b6a16942e6857915464eec3ad8017103243dc0fdce2b051901661c88ea1159a0d2c0f781df1ee22b2c10a87a515921f3456283cb08260f043d787b110c2262434081d110ce21940d1820700b246bc24e830f05fe07ec2da85a50b9e2064402850d0eba0a345278de51ad6299a02cc07900b1081e7b88acb042a1f347508865159a219c4c4834b0f621ebc34081d1108607bc189886108e60ecc1d48a4f14ce1d74198843f028a0d442b6828d0a9a179c2f4851f064901663d787b113121a040bf8843042a0c4c3d28ac90f9a0f2c209886710ca068c23183510bc60c4c1a880d901a20d3c0ef82151312208c1378207067a094c254870f00b22b1c07391ed2866442a231c2150f9a219c4c487b10f5e074448887a515920f2c1e0886108e60cc4533844305c207ec2d285790a96509a0a4ca351ee22b2c4c484c50c6e17b42ec81490be2304c36c41ef9ee22b2c3d787b1131228d4262863703de118c60985d907d601a44218923099217c2209c42108d62e4c3f88ac687571cec0d243918f463a6c1a5c2150f9a11cc36d8845211e211c202834a863303542dd42ed83460bc42dd42c985da0c62052c3db1af202943cc4267812e1e6210acac51cd6099c5678c13211e0852133c391059108561648267042a02ec53e8e3d07561e8c3cc879b054e104c0fd884907ca02961ee8097854e0a8405280170a9e156404b41fb93121ebc0bf893f11ea231c0e88f7115960c4c36d8673108611940468de513361a6435485d70c3e07bc0fd8a35069e0a940de8335067a03ec7e48aa288cb11cc190858f0fba2f2400b828d088614247ed86451469104e15382a11ee22b2c0c7827d002e299c2a78559012e4b8a1d5c4730db6211c422834b0fae1f743ef8ac70cfe0f947b88acb131205fc17c827d14ce42041ed8a4f0162429c51a84c503de3e1c26d434b9ee22b2c4c4886510ce19fc0e8834b126e023487b83aa85933dc4565847313122b243d282c90a52423c6da8c591e56313c202831905da19fc1a5c1a302fe074417c89010ada53348df81a486331e2c3c687130ad2165c36a854685930854567888910ed099e7b88acb08e616d47508acd04ce2b3c8478319159214a43d28db518b2205c8df8405034a0b2448043199d422b341338acf1ee22b2c05d8a7d0696423c10a8319108e21141f2840508ca104c3ae875b158a293c55180dd21022acc164825b14ce414c30f812f09ab37941904465a5be161423244138b6a3a845668267042a02ec53e834b0632206c187884707ca38f403c84130142172c2cf85a11546276c91490a7146a118e0a481ee88272d646d1801686973dc45658acf062616d42398ac70fae1d4440987a30f4a2b243cc879b0b3e15e41508563235e))))) (q (q (q (ReplayFast.packedGroup 6 0x1941cd8a2f001e137400a8e36801f02a454b854b00ca0e6c51784dd002a00d454785d709d6144c4be8337066a0d0c00785ed0bde248c2b984c883031a740c040c588960312133d13304cd0db61b6837080071e9400141ab9bf606aa32dc07726710076337801c8cb319ac00e4655a72e00722abc55700391946346801c8c9b198c00e415182a200720abc157003905760ae801c8c6b1a2c00e46238d8e0072305c6b700391826359801c8c0b1ac400e46018d1200722fcc687003917d6342801c8ab7156c00e45e98d8600722aec55d003915562aa801c84ef301c13b45198a323d2a2f3cb7d0c150af61c282bc8bc710fc81b40c5875218d2030c061018917861e093b28b93443c78f45b397f60bfa1d1c7610e8107ee1d181fa8b5b00a434945a98ec230b216ac88905a906ae14881aa805700ac32842b78ee60ada016c02d0c45114e22990f884df043413744698eda11a2036c02b00d90ee604e83b8830b43ac0c245a78ee65352157c765055d1696a478f1e855319048b040978552025a2d0cf6718191676362806280e701cc1a740ab81560f3211ac2c7046913a644084e886ff0dfc23243c5878a0d3a01ac03508c5082610482308a73529411843afa8ba3c7a17ed3b507010b4e9ab82fe859f39bc118423da5b207ca0e5d36d0461052e9f381f282332c1c1e64103820611fa08bc4cd1f15008e2a58e49073628bc11e805301520df41b982fd00460a12083c0a929321d4466d8a9881530e6c5178e490a960df40cb8a8d06fa152c724839b145e045c1be854b1c9200049f380a91da214e443340a986fa0e6c517814b0a26000412080a914ee35ac6dd8bab06aa49046a887170a062dbc66840a9878202a46b540659c92152c1be839507362a4c5178065152e065c5468639029604641dd814b151e09046758a99175603a408391ed182a18120cbc05305a504de66b82190cfa19ec847899b201a10d2032c39515260b3c54686390eae1cac1cd8a2f1c92094c2a585c30b36042c09b86990c2e137405e8cdb0a3e148c263804d115a22bc458893b11be1674377819703960ebc0328c130f65167633983778cce007209bc54b072a0e6c51782cf151a166c0858a930b8618e43ab872b1c920df410c8cd7037619cc1bb84dd017a148c02486f3026e18246cc85978cd200721bbc395059e2a34724839b0b3628bc2a5859706ed166e5498757151e04646ae8fb71dce08643ed87d90326109a011c02300390b3e1ca8e490a960e6c51782cf023230241dd42d38eda0b4a2cbce490a9608f4085861704eb09d400e45918ce200722c2c75709ce3ed47b287eb0fda1bfa174d25100390b4e12082e905a625cc6b545799c9e0ac411e8376851f0a3c78f437782160eb41bb42bb8ea21cd20b5c6f5057500ce019816a8ad300cc360456780661a6a2b1c03312550ace01982b2814700cc051409980660262272c03309c9126e019849a84d300cc1344101806604022acc0330c01008e01980228aa700cc922454f80664e322a5c0332589151e01993088a6b00cc986452980664cc2290c03325f9145e01993068a1300cc7e744c5806619521dfc033077d1246019889088ff00cc52c446580662b5a231c033153511160198894882700cc32c43df80662bba1dec03307790f360198a70879700cc4474391806620aa1c0c03315590d3e0198abc869700cc57f433b8066196a196c0330cb90c960198a3e862700cc3bb42ff80662b8217ac0330efd0b360198b02859333f44cd82f882c305843a14217842e1ca2133c2670f350aee07185b284ab1414166413184aa04c214fc719094900ce41280331e390a766798a94852f0e041988c85211a1cfc1108694852700040f9424b849648841ef400180020072132d00300390396072801c84b70704219847e8463346454341f39e9a2bda0f7c8eb125e0a4c2b3878c836f1f54a7b417b865a154a006c23103e6003463b413582163a2430b8505240639dc1bd8d61026a0aec0ac8f0882d7046c0e180e901310526680948081732f2419c80b900120f32050c75d04c901ae27d8016803b007474d4059858e3b041b74045866e0eda00ec84100b200740bd8a90803b01645618ea1159a01140358ac7003a3a8456680bb14fa06dc7508acd00b22b0c7d6806b158e01640508e4515862b3c3518ea1159a3dc4565908f20aa373405d8a7d131207441908de514ce420485c8a4f0eba397436f814881433a8402c825b15862b3c050816b05ad028602c8ea1159a096c567899b211e2b0c6e6898901420f640e8867b0dcd06de2288d88814301645618acf20aa1c6a00ecea1159a0164561801d008b317c564401d80d62b1c56280a11d422b347b88acb003a2b3c36780bb14fa2acc02281b70362027434c94330fde07bc91440a180b221843688ea1158a00740c786991ee22b340358ac715962b0c4c48dcd211e21944cd90550f9a0c8406e81d1154619ec66b401d958a016400e86d70b6201ac563858f01423a8456786991ee22b341898acb158626248d692af053e2a8c10f874f0ece086466b886910ca293c0b781950cf60bd43a2812a803b01ac563801d0d323dc402c8ea1159a2b2c561833b0ff62b1406e8d151545007602c8ea1159a01ac56386d10de217dc14a8045017629f42288ac50b5a3a84566806b158e48a4957801d1b1e) (q (ReplayFast.packedGroup 6 0x19cc02f40a58b6a29cc05d8a5f079a4ee42a581df003e0bf43ad80e7014a29b439c84dd09ce0f14322860e81cf0f9424a832e814b0eec00b87f10149030e32284f4816f1a8c350886310320b0c87b83aa80ff068c073844280bf15541bb405d8fa2205200fc3cd2772159c2a5837d00a601fc0618a6d0eda007c02e849300bd007e1e693b9003e159c0618a6d02aa02dc1e28b0114d2000411e839b0a9611cc414836b10ca1ba49d287df0fba403421340c380fe0f349dc801f14d2000411e854b0fae0b4c06183c5010211dc52f840d14e5030e9dc856700a6152c1be8649018606d40c3828a81071f5c3a88733104630242ec85d70bb61664351822a80ff0f349dc8001047a159c2a5807f03a60764041815514da1f5c16981b58ea24ee4324856700a6152c1be8773056e3e2c05984dd002e0c9c5ff828481070f349dc801f016e0f142a5807f03a629a4000823d0ace33ac2b48c09098901fe1e693b9003e000411e805d14da1f5c03f8083079a4ee42b380530a960df4324813b9df237e2042d1210e4d01761e693b9003e159c0aa8b01010a137402e408580020f349dc801f0ace05545808a69047a0f143b6805306fa4a8409d80851781020e04182d2810b14f407484c1010a364a041c3cd2772152c2b38001047a014c1be8773028e020c0da8a6d05561d443eb830f103216d411b83c50c9237e42a0810900d508de1e693b9003e29a4000823d08ee06f64148a72836b0f349dc854b0ace007c5348001047a014c1be8155073e0f1409d82af0856442c67580170ad247b404ec55b0f31020e1e693b9003e29a42b38001047a014c1be87a301060c3c0688a6d073e0272068c751205502761e693b9003e29a42a585670c5e014c0aa83c5016e4a8409d82af19da10aa041c37d0ace152c9dc80530ee6051c11e84a705560f2c0aa87b5078a33ac2b440218176297a00fc3cd003e172c2b380530a96193c586837d0042020c0848549002d020e01085670a960df4327805303be0504586808314d61dcc08b828304220322041c56700a6193c2a583c5079a2c340748cc28043159c2a5837d079a007c2e580530c9e2c340ef809d002e0424068808300420942068c56700a6152c3278b0d079a007c2e5837d03be027400b8109028203445358f8b01564a84751409d80a6027200fd3b90ace014c2a5864f161a077c1be84b9003e027604e823722261bd453584f7022d007e029864f161a077c00f81b50562444a00fc64f00a6077c0a0801f037a062489280838c9e077c0298155047613e404191128973193c02981df028214ec1948a6b0ee614b42a082830a8601f410884b901c51526193853b850a1dcc535401f8c9e014c0de85410a7606243b9801f183913160088a6c8327432c34e86250eb6170c77382191852414c65881930cda197c213413ba7721b6c032813b03a6159c04f85d300a63a142e88583098a06c400e44c5a77217cc26292390b2d13161be868e82771b6c74293b906fa17cc345868d0b46152426282fd0baa160c0008597047a366434e813b0431152634685a30b6a1b6c742868b0ace4ee4312805306fa000411e869d0a921bb433981bb0d1f3e0c2cb468d8db617442c185f3052a3a141bb468b8c4a17cc36d80e9070a02dc65846898eaa1d4423f46878f4a2baa081c399020519f633e839b148628ec6ce8a368d0b02ec542467d869e0e6c519467188d60f72337c5f906ed19ae07286588cd31a641bb46678bea180403e466382ba182c32c465d8776005a0acc1590371190e21f82f88afb0e0c19245799e3e14c605d8230897b12f471d45098d32196215cc5910cb215f415c44ef86e2468a275c65100f910ae0ec842a88e3090423844e982ae01f2240c46317a61192230c54506ed116622583db235221b424f8d8f0a61111e34c8098829b05340bb43d3826a042c9b88274877705741ee41c3813203a40e14397865a183a0e3c397064907060e381c102550de655d87a5157d0dc63d283de86872afc75d8f1e845713bc493892d079208ac17742eb8e1a1f8c5c642898ace222422c832706fa40d49dc413f873614e405d8a40827b18bc2eb869d20ca2f0c097899b095e0c8200cc2470031041e2c9905f0b7502fe40a8571103102a615480168047181472740158d4e12046ae400f873628bc0548a970a9601940078a8d004613742738015151d008e1cd8a2f1c92152c03280230af22a3a011c37d00ca152c1c28e490a120e6c0548a97001e2a3405f82e10ea2041c011911f19ee1a640d08289040e2a7a05fc751145e0d2454786270046447c67b813f002e02fc35283ba817f0684517813d115a013429180bf17621ce4388821f0dc2482c1788867153d04fe07481a10b1e04f4456804d0a4602fc6078738817f068434c87cd0fae1f6c4038a9f088e190c85984e9017e383a09ec0e9118e0be407d87db066e02fc39c821f05d60bc41bc83d310ce29dc2308a9e8047207439980010fae2a7a007c39b145e39242a5806506fa003c011813d06922a3a09ec64f00a604fc00b85f306e213041a18035198204f42f743438be620741a143718b96150c3b98a948687208471b400f81522a5c2a58e4900ca0e6c51784dd002a2a3c275864f00a61d4401a85d7001e1cb43888a950ee63e2c2a084c10b6a17ac2f78813058615dc2d6400f8a96) (ReplayFast.packedGroup 6 0xe5400742af94fe143c67f42378aae08da140c42f1e55074e1899243050106266b58bab0eda0db20c3c1a31a35054e7958aba826304c41b041418eca13fc1f640c38aaa1e7a056d03f08c1021607283dc803f054c00f829280f3074c160401f82a60bfc0a980790ad2125478f81410ace030c00f854b06fa313c3b985a700a6021415981df0c9e14b40648de3222601f403192bb030e3a641b540858c92317c23281df1bc602140c4813a810b0abc042407982a6125478f81410ace030c02980790a960df40568699056e19cc169867708ca10740ef864f06ce4ae432c42b785a602b424a80c302a601e40a085670a960df415b815501920aca15bc7730b4e3c7c430805306fa018c3eb8c5b0462219c210841d07960acc324842b03b20adc03e80b30aaa509a215c4a1081604ea056c153018605042b380ad02aa302403140ad82a602b417f80c30282054c03c801f0ace152c1be80c900c63a6421540ad82a611941a784951e3e0d2c2eb8677015a17b2253c58709391296921948282771924029813a893b0a849aa846b0c9a352224ac15329a5124e2068385870a40fc3f8846188d61972187c55b08d509fe33c8675080e0a1c486423d8cea3e542f840c382a6534c000815300f205042b3823d061e09fc3e680430fae018c06182d282c3191481f813281871d9c3cc85bd0e5208445a080c302c109fe11e8153070201e400f856704fe11843a787530ab2018c433843904622eb433983770cb216f40ae87290422278c335446184fe0c3c0a98f1f05a6423c11e81410a96054c78f8c0d00f2007c2b3837d163e08c433f846108321a040e844619026107427744199bca21942b6886684ff054c78f81410a960c3c03c856706fa106211dc211047609fa215c41d0461030e32282b10186503a20ccc5b04622114277841d05fd0ca619484090542106220ec1df077611ac1e3840929850f1e0ef8667078a15548d780e300f90f169dd80170c160dda1ddc55b0cb60a0a197c08d0d510c3e11e8153003e05042a58465061e0cbc35186a109aa054c78f84650cee054c78f8465181a21143d787b11b9a07421d5d03f070a1fc4235801703a604241cfc15d03710e1681f91330f32156c2ae855508d6005c8d7871e865f0e0423285c31e3e30346e686eb0cf60cbc84781d0865f0cbc23243838fbe1bda197cde51b8a1bdc432430f88ca3c7c6e68465023611cc18786a30d423794213430f88ca046c23982fd9bca371443287dd084d02763f8809c85bb1bbc37686730cd10aae42286050ce6183c1bb87030a0e495a145c28b0f3103260ef864f01910a2e2aa807c82670ac40994285911617e442f418d83fa355c190417d850a02120a3c43f088210d20a0c01f277215f208bc5bf103501e603c82d28203076432880e382ae0f840c680e30aba007203cc01f070a01e2064c0531bc637e41cf80c909f2045a042c64900a60aac1608141002e02140c3814680f3000400f8383064a01e43d185670a960df441482fd079604040e981d9002e40241938f1f108e151c1f2846b093d0406414800105fa0f2c78f823d003e01e42b3854b06fa05f419380170202061425082dd087208c420591af201215fc2b48c4f0d320a2a16ecf2b10d20f7c34c830f201104063d1846b020105f625384a521d60b74210846b10d2107434c817d0cb10bf64148f1f003e0e0c19280790f46159c2a5837d03be0bf400b83270176211c11883e5089a127217ec8291e3e1e8c6b8854b003e01e4000823d10523c7c17e832f201215a4753836a865f152c00f8079000208f44148f1f05fa0cba1b5c3bb04610cbe197843916b208c2197c8690d321804187c1510cb10bf6235853085e71c5c1bb42c182120aae3248df880f3000403c815310520aaa157c05309f619246f185411c7e36642cf859685571e8c6288f1e851710840c2837680f3007c1c280788513156c1bb428580a61dcc2e5864f1bc638fc6db40a58eb6211c19188151bca0b0430d407988ca01e405241bd8ce61182052c23d2012010c2a5801f07060c940ef856706fa06f403d8329014a219a0ded00905e601f444f857f046d01e6232807900ee20a414187c881cf3a6430086090ab6039a0a9c385003d039e2cb8157046102962108439093a46bc118401f85a6007c17e83cd0736152c23980a501ce29a4000823d037a03d61e68bed0b8618e44ba822b1b9a423c43386a30fbe054c21a40e7879a4ee42a581df003e0bf43ad82d306fa0a1453a8289105229cc2f288890176297c22884a1094a03d418780e70f9a522a142c0a5003e0f3416993b90ace3cac43388690ad21f343eb869914da1d9c1428161138e199c1bb42858ece191433292230476503a052c2d31052007c17e83cd0eb60e6c2b382530a9611cc53980a514d2170c11580b7078d08ae1e6863912ea04dc1e340a5879a29cc21093b90a9611cc2b3837d03be029405d8a5f04561284a61849d11120c9c11e8c4f10ca266c2b487dd0cae063c00b82838cce09462ad82378c120dda115ca730a960f948d788470f464cf4000855519aa08f2052c3c714e6423c05d81a30ace094c2a58473014a43dc0d2844311ea23fa052c86314e602ec52f81a30d320f349dc854b03be108400f82fd0eb611cc1be881510321e8c99e85b90cae0b8417880a5093a06d61f291af1092))) (q (q (ReplayFast.packedGroup 6 0xf696a8274806705dc01e803f09ae00cc0a68cff150207040e18275054e1fcc23041c3826a070c51c41c1982229aa0a6c03f09ae5244019c1770c5e00f43c0803f088a135c3e681c100ca08544c880331d1a2a040ed814d063a0fe423e848508420a743e28135054e09d20edc7dd059100ce3ef86990d46218c1c1803311ee28e40ed8135150108563e6848f1d1a2a04212828b0ca210440ab826525b6217a0e0c03f09ae1f7c3ee87cd02ee18bc0e08a6b085e0e2c57e9149210e40cc10f8f2f0e9a156455384dd0b86147c2918467098e016a0e0c03f09ae05dc5358c0b156d05de414803f15a10536864817f0cea3bea01ec82905fe20a401e41438c5e2a4a01eca95007e135c01e83d5059a26440a185f315a22b7c3178867189e26fc67e834d20aa0c8417784af125a415c2e18add19b612cc17185ea828700fc26b803d07aa524201ec829007a00fc26b8a95055e415467e834d064223dc169935f03b62a1201ec82904ba0f0401f84d7007a2b4454a862f028619cc771899115be1ea43d3834d19fa415414d81c1184a23641fd80e10299050e01f825d088a085401e8a9509ae0194568885f07ca46ac12d8c070aca2b7c3d48c4f069a415434c81c1184a196433c80e1028605da10ac25d007e1e8c01ec4d7042a135c5688ed3050200f41208b7f154d0ce61908301890e142c45a425d905200fc83184d683b70ccc1f38f1518dd06de4c38a828367190427f82b6831719043b281da82eb466422e8348807f20a401f40d7a0be0c0202cc75100b1026e2e684d104b900fe04d81f308c600fc06b818b036605d41b641b3813607cc01f818b0aa60f340d98231036e3a6403141b783e6219c3e681b70a41026e007809b152907160d181c48137026c57242b78c0a183a0bac17506721fcc15841f981d218145eb409b836600fc0c581f9056e026a19cc175073a105a15bc7cd0fae05d42fc82b683f30cfc6b1869917260d342f986db1f7e2a0c1b58a6c82eb13fc4e2817483b713fc27841b383160c2c06b418b95ca0bfc0fc922d03f200fc55b934515ba175c30f87df0fba2a047a78a950f9a144c36d83871d1a0e0c17c82ef11b624b40c58563101606cc535838b067200c479c860320ba1ffc0ed84828317023c4788add0c3e2a544c8818b074239ec52981b314d60e2c82e84ba83172b742eb861f152a09ec083881b1a4a49ec0d98a6b0672062c41181f783ee08ca0fcc1f905fd0c1605f83e083f32a5406b8781108207e44c88ab7001e04ac166805915b909ee2ba85771955016630f8c432146175c0fe834d06420c0c02288231d821c4432583c9054a3b8c2bb805884bb15542c641f981ae1f5c0958adc836f13fc13d817585623efa06bc17501ae2b920bacae5007e05d42f986db036e49bc16683d5152a2194433834d04ba2b720dbc5130db606dc2b18215152a2b7c3e887a71e560d3493d8433103216540fc42158ac62b7c3e89366836f13fc3208fbf0c3a1db435e82b109ea184c13d940102220c1470683e282eb2adc57286db007e05d4277800f152a144c277861f15be0e243d487a7214607f41a68c2506420be482d8ec101c2239449a8357066a17147fb820c82eb0e5417f8ae5059a0f540db8a8f157205d45c988650da608520dbc3d5059a49bc6148815152a2b7c56e81b721463cac3998735001e05ec23a909e872b0bfc5728ab7152a2b7c1c4861f001e07f485182811e560d34181842111620e542b19366872b144c12981971472319402880df128500fe414803e86db018c3eb8cff04620c2e1b685f9058210ac30286590512157420782a102ba005c07283db06164e0a1b6c7bd085500fe01f82fe825717e4095403f905200fa0c5c38b1a7d00fe01f8ae482570db421283950516182c304841102ae062a01fcedd105200fc214812b0016108423c91c5085511e62ac842f086210a42198421092a2a0455384790f0221048e2898b156e414c047895106da2b742d9820709ce207c6568f2311361eca1b6c7f30fe213141b6447988f229aa262c60b002d12563e68a6b08f22a0201fc829007e219a1f0c30110310e562fc836d084a0f821b6c7f30fe20bd600b815d0cb100fe09587cd007e0bd41ca86050bf22a04a34865885eb00fc3ef86db0be6198201fc12b0fae1f342ac803f08f22a04746869905ea1c5c33742f595ba1b743a6824105e900fe05387dd092a00fc1c1899115022a9c55b8a6b06723a341c5836d1af900fe262838b007d13161c38a64807f00fc25cc6a701f232ca24ac7cd084a2ea41f0428b964a0a2a23cc42507c2182c3048471802e0a9c230c45d0f8910ae30283e18bf219bc2aa855d235601f4335815707c10e560c786050bf20b0432c82890aaa055c00b8b25273201f21b6d05d0bfa3c8c25d436b86723d0433043678ece0a441f4830b08e10b4e7a78f2a825720a409582fe85831814337412ba30a20a457282c110822a9c30287d10ab217cc36d8633152a3a1c4df8c4f1e56003c030899105023044095817f0bfe068c7278595118e3b8c51c881901fe037c23c81208257313c79581a30fa204aa160c82905fe15645728991152a2b7c5538ab707123a1c1c381fd02570d3403089bf02550a0654a8adf15ca0a0453542b795064ff46648e8d02861422069c0d301d60482022c3350089065e1d68196801f) (ReplayFast.packedGroup 6 0x219c30880b70c923b5a040cad10236058c0c48ab703262a9a02bc057002501ae085808100f21ab403540818c922c2a01fc7d7007e2192004c01306b20254019847304d226445688a3901be0024540805707122b7c6278f2b20aa1a8c32b90f705e202042b18a53047a206429f8f8707461b7c7718c450b5e1764016408180ae0202004c39b01be264400387bf1b8631cc199905506420be41819069199e239445688cf07de083461284af027a00242f880ff098e3f2a02bc0570065020601983a7081a112c4e18d7320ea1b2ca61912b0559015e22589c3238a41d4153809702ba055c00b8b2500fa1e642d881c280930a34434401394d6004c5408439012a2b4400f8b9315ba012470a86a3017101262478e148027012456f8a6b012a2b441c489910026046c00f8afd00ae158c52988650bc61a7435186a106420c0c29f88cf0c5e12bc77180fd190a0884180405795be02545688389023600cc239825310ce313c24780570eb601de2e180b680af2644067926f01690126535807714a60e342b1809515a226441e0801302362bf4024805715ba020431787d7082a360c114881d0e1e09e421f8441092e22d414082f91212036202bcb25092600ca024c033081a040201ec275029d004e01e8013012a4a4201eca6b002602542b1803d15a20f0413485a101f61a8c350838915be28e4529886701be14fc21f8f87067100f6535803d012a123c01e8095002609a45688e3525d60f04019847310822bf451c8a5302463e446678add058a116c02b403d94d6447404a801300661034024803c81032b743eb8f7a80af09fc6224049877a5394432886918121f3421080491e5e2b72024d11905f64994125403d95a20cb401e8673199a2a9a009c0810026020404a826907822b4407d848f012a09a404083c115a203ec34c80570a261684024926f15fa02d60418adc8093007c134876d09fe026407480b50b22107c0248fdf147103ee2d0801f006611cc4208c4f14de28f4198819120d2333c0af82c504fe06fa040c09504d2015c289807715a204ac07d87bf0102370c82a87d7060624a424781511456299495090011f1e43ea095c07700ae04ac34c801102ee4eda008c61d1bd2004405a914f0aba1642095c07700ae4ecc43287cd18cd01de04a8033081a04ac0a691a5029e09d46ed85f700ee1094145414f85120bd205ec15d002d015e019809500ae0cb423981f7029e02f40e941f795a2387455b8a6b0d3a409c0c9414f812a0cb40a7863503a61a6404c860f016a12f42c841d3871221920a7c6210d32196405a809881f74fa442e4057812a053c02b80fb14d6123c0a8ce1510b9053e04a805701f609a400f814f0ce6074c0058ad105ae05420e9c095029e19cc02b80fb065a074c05ec6990c1e184405e80b50b21074e2f083171459053e04a805701f6007c0a7800b15a2370c0a8ca6b017317cc70a8b1f08721a6405c414f865a053c34c85e11501053e1bb8659017a4d4a07dc033081a04ac0a6885f092603ec245848d08d612942c340fb862600cc2068d79238a41d410d8e430932074a03bc033081a01dc0ab826501f6156c12d414d825600cc4288b252726053c132855b002d00f6019840d024600f459291a504ea183c05e8376807b00cc206807702ae00f407d412b8066194431a8b2500fa0a8425341238066048c328863510b601f404e849c824700cc2498851029e12240a640a987ee02a2067ca3902aa2a9a04ac829012903261d980c8819b0bc41d1409595ca04ac04a8123019e00cc2fc830b02a20334126800a819f00cc44585f90582181406686590aaa15747dc80b5019d04ae04a812b0245070600381f71b6504ae01985f90582181406685551f7e173c5cd84b482472b9404a85f30db60e2456f8123059a49bc56e87331812166459a82ed1e55048e1698ae515be048c00940d9806611cc42080d9054a0d441628406824700cc20685f902460a1204acae503fe04ac0e080331116025400580330bf20544066824d930e114c00b40cd8bf2094204ac033081a112c4e180cd20ea35e41d483a7054e093404a41c180662b743eb93ab0bf210341428b2502ae07020ffcae5025649bc019888b156e2b7c2eb8e530bf20abc540412b95ca17e40ff803305a604ac0a8829d15010b4e2fc803311160e2456f886708420abc6b49420855f0abc019429d930e0e9c12091fb1ad2114c1aa810d0bba0a220ffc5f903fe2b920a8c151006507fe0ff829d003e2bf40958a6b15024edc21c89870f9a1db46f942af881a048c42f414f80661034227885f07ba053c59241518c16070c32c860d02a22c9214ecae503fe007c095800b14d63854503869905e507fe57280130066222c206885f15be048e6278f2b0d3210841bb8b270f8d03b602581fb0246073c07681fe80670004019428187920976466832101fa1cfa12dcddb052903ee0e184eb0cb103065e08031018203ea05cce63017203a408d8098838718d402f4033905200cc17f41c1a5b60992019c82900662a5201fc6a30d42219c041835b05e20ccc32b403380660b3401f84d700ca264456881c115ba219435186a10c5e08544338c8b03b6070a10ad4a71169076e33a85c120ad070e612860705860fe438541c1807e135c01981778fae2b72019c82900662a520a6c4250516194420881570cb2)) (q (ReplayFast.packedGroup 6 0xa9411e88652172096a020c00d023611cc0208001000a028c0a3898d1d4a2b4c1bf8a6914a246544328b9304f2068c21f84970b75051e2b382090fae326c0a3420994da295419885e31b7a1b246e2905502933eb44b341478d121f5c5c988650d461a846e6908f1d66014c2d081510869014e35086a30fae18e4371847b016e0c0c32b82291252093a020c001001a040c051800d000a0d6408d8473008226347528ad306fe048c528886517262ad435386a50cae39741138f49211e310c39c851b08de36f40a740418146010485c8b01001a046c2398dcd211e014c041c1811571014e82a86890fae302464d8eb30d462614526843500d23974113892d0b86093a020c0a3001a4cac3eb8b931936108473c9334801b0004006825308e6028c0208bf9054a3cb40e1825503ee1d445c98331088210fc43286a1064202dc6c186df0dc63b8c041870f07910106239811b001a08240ff80a3003e0ecc1298053131a3a94569837f14d22e4c198843f084236f484780790aca010405f407983a2186c20c881880a711cc08d800d014618bc2d08dcd00a60604628867714ca1ebc16b908f1bca10d2029c62f0b42094c08d847300a63f646e6908f20aa01e45368de51b8a109c0a4896680f31f5c5c98c091d6601dc0a38a6280a718bc6e685a1019e046c239877300a6192403c867710920b5c2018323086a19b417086ef002e16d422442098146082412682af9726070a104c7091a6e028c00f8209004202ec2d08a830ea21f5c5c98dbd1d66423c0a3420981760822006c0010019099e12d82ae84ab070c3a88f2d014609b40c180b7055d003605180cf04aa1b3400690b905ea09849248003285d00361ac825306d6070c10d82cb0e1a2e4c3a8843b087a003212ac0a306b2094c239825506d642e41a28fd907161f341338ea487174a6c43292490346518403b8ab5040e0e2627384aa86f313a4971434586d642e4580929b07820d642398513182630ac1b681810cee099c1a287cd211e0c8c17881d1124e2ae476f8751049d0db65808c2b18263a9455a837f06d2423c0a780fa84cf314433b87a31092099c1f291f884ab033c05182a50386080c5c9886508421a6412d94670216095430b436b84a611cc1b58fd9017629fc5418a79172601dc604436b88e601ac0b341c78732071a1adc0bb0a7106661ed857b235e05740cc80e482cf02ec0b38a7e86ab2c0412d830d038606b400a8584821b13dc27d810d28cd0d2627b8ddc86872f9c89f83ad1aa235aa0acc45f208d044e0898d6102b1024e06f85ef0126333a1a0c1fd0b8d0c9613e82bd0cc100b601683248673134426691af25c63f5c0ab943701c900b62eb870d1a86400465e8789066a0cdc2b984ad005906f642281bd0f110c5e0228d42862717d40048666861723742694301833606e214cd1af00fa0a6427e42fb8cee30ec0c08a8e83cb079420d8340844716442ad867082cf0b2c0c08a7a815f3734057410fa89e043c54c40af844602bc0b342f58386096c6bd821a838b25a46bd81c5192902c622590b923f20f6c6b980b109450bce422867300790bb611f87f3089a0a9c826416782fe37140b3886510ce1a8432142e38176468a169c56108a64212003c0070d0d0b360038342827f001c09f42c1800e0de2147c007051d0abe003948c855b001c2d240a3800e028a152c0070a21060e003818284db001c136429d800e51b20e4c007039107d600381f4851b001c994428b800e3afa144c0070b910a16003931c8503001c97f427f800e0eba13bc00729550996003941684b7001c938424d800e4daa125c007274508f600392f48443001c248421b800e2bc20ffc007079507de0038a7283a7001c52041c3800e2baa0dcc00715f106b60038aae8353001c34b419d800e15e20a8c1e121ee0bc44948150832706b41b2400d800e2bac06a830311de0bbc4998af125a2003464a41538482054c2c0848908e105c60038e5d134211cc85c8a7306623d048578ba5064205c40e880471f55064653d908114c90626542908114dd05de331816d813a06720afca9314d210bc2d5415382ba044c311845f035206e20a2c42f028903c60038abf14e629042e480f11ab50546849824e811b219c0d1808d05e21ce427386a8829f023487b8304829b175c0fe80d71cba03ea09ec01f08d2040a095c465056640541a74123946e42e453f410182161ab41a440ff873618cc6098c4d1146083c41184c3066a0cdc022833d03c2100c13b884681f704bc21640e18bae0e4c0fe812f03a2171c19082bd14c103663028610819f001c1c840b582ba198c7fe866681533e1c26180ec812b1a746c28eba81031904054400790520bfc0008829000e2b92008c0110eda13fc31184ca800f20a4003403f9cba1bbc1a28427066203840b68350806700fc1998033073641a494f83ef07e20f0c21e843b199e308c82a848708ae07c4041856b15cd00ce4b68a3d006628ea02bc39b1fbd00fe542897915061d44386803f177500ce3868082802719cc2954009893a156c32d4007802602540198009000e015c56f80b51502001404082cd15ba033c2478c08819f042c35682752832185a05ad0b91e8d02060b1828d178a054a02bc09515a1001e019801300120ea404a847315a2015c5408005000e02041668add0fae302434c848f0216) (ReplayFast.packedGroup 6 0x304c0b4d08f029304e43eb886503462444088844305e24f240a740d3a11e1d444b88a4d18260c8c621813a812f000484780070e0200341298097158226940698a751b7e0c8c861870f0275034e000800d019e1c040038097134a2b04129908f0ea2112c191861f01a6310c8d8813b83ce0784474804500621c442d6820d06a5034e00087cd251636b404180e30ce64b7204bc253211e1d4423987d71726023419881691b7e2e141918078811b1f5c43281a304a6423c3a883c10db611cc6158139120224444a08111034a110c352861f011a46c4182403388a23f82009d08f0275001e00985f30e02003436d800101a626545368aed066200cc52a875d0d92178c6df827d0cc2108400383230272259c1c184190b1e46fc3d194270aaa46bc1ed809707b90296204849d1af219aa003c00115da2b9c130800707e500ce00980d314da0cc40008aed132a17cc00686db08e6094c0198a3b261618dc06f840508060c94220843f064604e445788dd0706134c03c81270eb60142019c2530026034c536800115da265438080cf001a11cc04183d515ce00cc0038c13014a2aa2069c00d0c0a1c04000801307821b6c2398751211e05240be89a514ba29d4188822906624cbc6df80e9033e05cc5b18f990e721c3c26e8323027218540bf88dd0c32191419e808b01a6290a0bec5f307821b6c23980eb97261d443eb88650346423c1918c1301de0cc421f8b850b7613640754149a11e1d4400686050e02000400980cf04a605f44d28a75066236fc0db8083148614bc191813903ce05242a841b78002149c9738af3036b1c340de417d84a6423c2f983c10db611cc3eb8b9310ca0c8c60980ef02770cc45c280ea81df25d4040c1390221004e380800d010242e451d800115da265436d84730c6e037c0098c130272295446e84d307a204840fc8aa88103003438080ef211e42e400086050102269452e8a4301be0c8c6098f8702fe136c451867306ee151402f92e71c362bca02fc6050cb2055c01e805f04a20a62040c7512172112c1ac85f307821b6c23980030fae2e4c432808102224bac09cd08f0646304c0e84111834624444a0832f08850206302849b010218dc51e40ef8ea242e422580cf28ce30c422982d3043e0ac42808b350c1e186400983bb0e6103ae3a887d71bca01e2071c66304a2005a061c3c105c236b432b8d0681032f5c6f382a90102137427b8dad054e04443e68e3109fa1ccc10283e51fe1004e1d3844b018e0b4c2ab82370a02004c25f40838766077c20e87b92012199c20580e280670ecc0ef877302fa04ea006c00d01062fe479681c303a60e6c01981f70662030c7628229190a03bc0758139028f00040dc41399812452c22d858a8187020c01981f7001a0ab40e9847304a60004061412583ce078447481388187070c1cd87511e5a028c152818304aa3024220843f229602dc34e83030dca22c44948051024a093a019c00100660d6404181c3019e1d447968473014607fc11e80051812452c0e2869904b602c410d91af0406155406183d70b2100ce00082530106003406781c31e5a11cc05182a5030609546048421035a096ca338041069215740194083801a11cc04193b9028e06d44c68ad306fe29a45289195146e0cc405d86c9265e36f41b280ef01d605cc5b18d830e1e0edc0f087af108a15bc8df41b5828e0034041847300024ee405180050412014c34487d718122e4c2d083310d461a8421f8dbd0642423c75981d0828f00040a34139841a04e41db4149845a360c1b280ef09d904961af8124828f028c129800d01064ee4239814724aa16840a48ea515a60dfc5348a37156a360c19880f31bca42341b28d6d0e5e05ea0a4d255017616846e6908f20aa056c5368a3b249237946e281bf0cf6259a0a3c0a304a6003404193b908e617cc0a3898d1d4a2b4c1bf8a6910ca2e4c19881a3087e36f484780790f5e0fca0a3c0a304a6020c2398147078216846e6908f20aa056c5368de51b8a05220adc7510fae2e4c1138eb3087e01e20a8c5650cf646bc42287a30ae20ca4373807d0d32055c11141478146094c2d0802101762a0c3a887d702d237348478eb300f1020e00080a306b200342398147020600140a89255211e4a6c97580831d4a2b4c1bf8a51146e2ad443286a518861a9c23786571b7a056a041c00d08e60d6404180538fae326c0294151828e07fc05181511d4a191c569886500061a6456a81b50161056e87b82f10746053a0a8c5f3028e003400281ff01460d642398053036e00be01780b080a7040c34487d71726219435186a100a6423c6e68eb325d6054432b4147814600340a3867d073628e451d8a3712da01040ad8538828f094c0518359001a11cc0a392550176423c94d92eb05ea3a94569837f156a21941c586a50d4e144c32b82f1029e1cd440f8dbc85eb003492a92eb2536423c23980bb06b237340418227a0aa1d443eb8c091d66326c351807703a2195c49382f1049d051e05180cf001a051c05d804114fd051e067800d028e02ec0208a82828f033c12984730ea2000c3eb8b9310ca108405d804100ee519c3428a790aba0d22020c44b05a6519c2f485570a020d241cb400d801a01040a381f70002040c76281c3066208a41b280e90d12028c15288650e721a645ca825a828f000400680410146)))) (q (q (q (ReplayFast.packedGroup 6 0x972017c033020601e401980a308e603d416d82b525d600bc07c8a69154a28dc5288dbf02720c2c1e840f981f204066f2827d01ed03e682a908f1456291407c8a62805f00bc019800514fe07fc00180b107ca21246da88470ce62b543d1903f007900be03c80f505b64bac01982b5000a07fc051802f20aa423c5168a4714f203e62e18e5d01ee1a8c29940f580f2000c067803303fe028c3b280dd09fe1f343a4886710ca0c242108699012e0ef40a0829f0132069c08a409789fe1d9465184010c2d01e601980050146046c00180cf08e601e4610850d056a025c6f2827d01ee29fc52881390706106443291bf0d321e8c3d283ab15a9025e5348a4514c6170c11580f51cba068c07b40798236000c23990b90246291c4bc875d1e0e29e40e585c3026e397435180f68067000c019801f2102058c1ad4033814601e400180cf007611cc61080970662379413e80b701ee2a943ad803281ef423c6e680c2806737941298032818741541908fad03a102de5bf80dd043e1f341b2886501d2111a04bd08f0176000c01d8a6914be28ac6e690550c7a025c531875b0b86094c239847b0a661a8c03b83211e5607440a88188812f00ec008950e80f3028c0018155019e00ec3b384730176308484780790eb62a945318a7920aa02bc6e68dc5057a0c8455581d116821ebc17940799842055408d8253000e017e13e82bd006736fc00dd08f02720c8c006c38300f1001e5348a630b8608ac05b80f48007000404b800300663b140e1800703a6033c3a88bf9001a0a940dc886510ce068c06181f700360c34829805e81870e6c198822908b6125c0c9401b800606e41528865012e033c00681b9054a219c21081a303861d44004801b00bd025e0018033000208f2019c0010006001c0e98033061a18ac04b81c30736033c3a88bf9001a0a940dc818310ca414c0d1805f03ee03cc15e8d831ada0f3c0bd405f83720f040e1875108e60d6402f81c5043500ce04b82530006070c00381d30ea2003436d84730be600cc15281b910ca219c34c81a3018607dc15e8d8303ee219c0e9886503460a747ed82c50b7608342ca88e712060232061c0330372219c21083c10ea211cc1ac83a705a60dd4618858f01d2087c32b863700ae1ce4061847b0a3606b204bc0010006001c0e9839b03860b2c63982530ea2003436d8473054a06e44328867163e44440d1824d01ee0c343159053012e0be447f8935011a041c2e240f790ce068c34c82530ea21b6c23980c3035a18fc07b82f9011e236c47f88f109a6023428c913881ef2fe42ca91470b320bac28f82c30aea0dba061c641021a183a003c00101860f0400180070206033c76281c30ea22fe40068473054a06e443288670d32068c07c830d20a609e40e280f703ed03e632290b903ee08a46d48c848187000c0038ec503862fe400682cb047a0ccc16a81f7265e411421b821b071e0c3412289de800f000406780070006070c3a88bf9001a0a940dc80c3061a03e40fb8b9310ca0cc40d1843f0d4a0c0c0418c431b060edc10d85df1a8503e600180c3061a06e4067800703861d440068515035a2ff400a818320a603de02f821a8187000c0dc82a5019e001c0e18751001a17cc08081f7172621940d1843f0db6020c2dd801b8b320a2a003c003028e000c16580cf000e0c340e1800d003609345c9401b84a60d6428a80970359001e0068003038604040fb8e99028d000e001801b00060034003801f02060e6c51d810115720d6406785151fb22aa405d8a830896265404180f915ce098494f92871d0e36d435390f70b11025e3a880152222081a046c2c3034a2062001c0070736040c00f800d0002025c0018a4302ea033c04185150a2d000e003801f012e0e6c0818359001a000c06187d7011a219a061c44b217228f40048a38812f00040cd80070ea2007c00687d7012e030c07b8c090d4e1a94081835908e602ec09f851510ce29e41c4865681ef02ec53d40c381762a0204bc01f001a1814727813e80bf10841e0847306b2030c32b86d30f4605f2004c05f0cce17d4270800880573dfc12f80f70055001e00380971572006c0b98a6d0662304c0c78a550d92178c8298d570726259a0c7c00d019e025c0b98a6d1826006c0038ab90e02063c43286a70d4a37941c9908f12cd063e198801b15720f540418a3b169e108407c4173812e006c3808001000e2ae41e080cf001a11cc1ac844b01f205cc52a875d10ca414c43386a70cae0b9c1708815250e1e8c573817d8776509c00b855502ba4b8a0b9c00d019e1c0404b801b089603e40038ab910ca1a9c1c9908f1826094c4ca86db08e60a1c0e888e11202073c0b98fd90eb614540138a3b0b3a40820b9c2530036112c07c800108e60694943881515ce1e8c1dd8329284e15541bc40f98f9a0f546d687c501c60a8433340d386420c541824097800e1c041e084730002025c0698a5d158226940be8a7506220cc413c80f902e64cba0bec00101a626940038ac1012e297484787510e020034225835d18260c8c09c861f02fe01a40f0892302fa3e646218045076e16b4771940706a2132442189bb2562068401c417d80021f3494584ed1b5a063c3e2801705420a0a069c097000e1c041e0800d0db611cc3eb8b9302fa0d641988b8501a609e4075417d87821b6c2398c2b0ea2) (ReplayFast.packedGroup 6 0x3602f80090006033c17b80790b4200346f2812301290036239800304a6033c3b3800505ee01e401084e5211e16845328a6314561d6c95081390646304c65e80fb001a19cc17080e28043139484780bb0b4234dc0108a79145a29ec99290411e8237ac3ad90531b8232140478321043e24140e88d97034a02fa03cc003000a033c17b82530db611cc28985350b42423c09c83231826237401384d3204228ac03c8a3280bf000c00480cf000a0bdc02f8a75066236f405d908f151603245588ac10c4e2694041835d15e631341b181e480bf002400180cf000a032417b825308e602ec2d0805f211e04e46098083064600343ad8a6300f22a82006c901034a017413e8de50019017699e805d14dd017e53c875b00bd0026004801f0206000c01d80ce8013000c00280890366126c00485a10c0a17cc36d84730176423c0468a43156229d454580df1fb614bc1988dbf02720c8c1f288dd03c2022c03f88e70242083407481e903d6185c1b0850508420212046c49b0176168400180cf000a1b6c2398095056a023413e8de51b7e04e400d88dd07060c8426988650832451c40c87a30f4a02dc05c807f147a0c4c0bb40b994620874644852e816f28b403f8a788167012c04b81d101531ebc2df88450ae616a204bc383064222f4432408d8272023204ac49b211e168400286db08e6094c04a875b14c628c410e83311b8204e419188dd004e134c093409584a611cc09c8c13011a09f46f2801a811b304c46e84d3128202ec51580df024201dc07781a117921aa202fc05f14bd022600280030012022405d8a8b003a29d2044c009000a000c0d980cf0c8a0adc28280d90dea141c0998089056a30840ef82e1021203a44c3808d012a007413e8c8514f2291c09c83830642219420c88bd04ae206204ac2b70a0e06cc52f944905561c940b6933c811b06cc167801d0c66298a044c3b30ece0c9c11d404d8ece06ac6858dfb0cca1c7c8f2401d8c8a0adc06c85050a0e042437a813308d60a8ca2483db040a287a004c003000a033c003803b06b217cc36d8473036602ec00e849b25d6013406f8c130272237403f8a4714ba112c03b800902223cac52b407f81be07b41e8407791ba134c43288690242067c1c1404da11e0ad436d8ab114f2292c22580df18260c8c0048f8702fe2aac37c84db0f4a313c0a7820f228e07ba00ed08f000e0d64239896d148628b4225800909c628f4609813910ce21943d28c59122201fa003c03b08a900160008003000a033c00381f71e5a2fe423980a3003a2c04186825b1aae41546f2886506061f344948049035a08647bf8ee705fa046c0798e0101e2177c3b382971d890126186872b0a260b3479c90c2803b028c003800503ee0cc4001801f019e3cb439584730be6007415681d320aa37946e2830305f224a447f803f035a09b43ad863b09e63b1404687cd2446087c6428361023e01dc10c403f83a6028c00f80cf03ee0cc43b280dd09fe02dc3e683ed0e923b1411e8f9110ce08046cf401d8be6028c0018005003e001c0fb8f2d0e56046c00e81ad0c7209b43ad90551bca371418188b1125213cc0268f2d1b8a41546f28303119e0c8408d85f308e602e40248ee3007e03f46904049859641545fc84af0cea082c0b8401d8a1a033a002c001000e3cb400e8003055a0d6423980a320aa0224186825b178a266c02480050cae0a340974089800e3cb400e81d301464154001839b019e0ab439585f300763b143ae802f035a09b4025847b0c7624b417786a300673dbc434402f81ba3aac04b401d8002001c796801d035a1d6c136811b000611cc051905508f600bc186825b1dce2f1410c8195084d00be0b190b90479007600180071e5a033c7838765061a02540a340078002001c00f8003020642043848003000e007c0819081073604f401780a308e602ec0864007805e2c040518473000e4bac00e80f516024bac01980a2803b00bc580800725d602ec00180cf014611cc07c8089146e294455a801d154a0da45dc8c1301be04bc054401d8006028c01780cf017603e40038055003902260038003014600bc0678b01017603e402a92eb08e6007415a908f20aa02cc04480f7133611ec2e194608113022435182d10a663da2059ca3114661a7409b401d88e61d940b3841306723bf42a180b31d0a160c1bb801d03620a52003c02f014611cc0038c21020203d2091c27d022f414c08ac1390641040661080338202060453240078176000c06781ff0752001c53f8be9235209bc1238cd10a06155c25f84cf0e4646bc04e8458800f000c05181ff005e033c0038033023602ec2398115021b25e40864115814600bc58083a90006033c0ff844b17d246a41379237048e0a7c66881bb0a06155c16e84bf0b861c7404a8aa080670ea4239876502ce112c5f4826f246e0064668829f099a04b409481af1df9001e08d802f0176000c06780a308e6094c01980f91842001c5348aa5156a423c1988de504fa1d6c8298dbd011e0c8448281d1034a1ebc08b4007805e000c05180cf017603e4610811b0066094c239810114c61d6c003410d96024fa409b8a7881f30d64840829103224fd453f4033805e000c0518469184200cc07aca69156a04e403ccde5031900ce0178b01000611a46108473014602ec0c08677027241540c882d71dc6)) (q (ReplayFast.packedGroup 6 0xf7a012c003033900762ae8376801b1ee419440058006003429084652346001401283e5004e11948d18677108a1e8c1c2400d800611948d18677000a07cc239800d05660d2c00383cd0256304c17e86e8801b00140678767000611948d1867703fe07cc01d800d017608c400e884907ca00c419683f50a0e11ac1ed83dd05be02f2018c76701ba18745bf823f0022200c977809f04e2026408e94010b21007600191a303e602ec118801d004f0dc4628401d87660bb401e82750756347c0c2400d8ece1f340218d0b1bf606ac33291e5229e188c32a80990cb216440b585550351001e8d190810a610016001846503e6018c3eb800900060014290847f00c607fc23291a3000e19dc0068359066208a41de884906c20f9421084a1093e35cc16c400d88ca468c33b81ff079a3174058400780060014290806303e6119460691a32172001a002c00303e6018c3eb8465000a002664d834e800b000c0678465234619dc0048c5b0462001402083cc800b000c8d184650cee21242018c1303e6018c606832303a20012004c00308ca468c33b81f3181a11cc08d8c1300120e042e18ccd0c5a211435187af0f6219b437740098006468c60681f308ca018c0358007879a04e4002cdc51bca452c19040038002000c002800d003d001600481b9000a1b6c0018473004e3b144c38007061a414c00e81f704fa3794190827f051a00e418690c320a609f46f2830312521cac0d68f3918fe00c201cc75d066201d4485803900ce09ec82f84c7080e206c2928259215d00e63ae8075121e2fe40e886830636082c98980470142147440d40318eba0c34198807520a609f46f2830312520c8448582f917f21cac28980490056019c13d8107080e204c40d90af10c604c2015c5e70636074200ec0090372009c7628007061a414c4c3823d0006033c5fc80050db611cc1ac844b04fe0a34097802103a6092c14280df0ae619cc7c3801d035a2e84261816f01d90076260875d0a261d9400e87df21ee219c40a82f10f4639fc12f401d8642195c48e88691e56219c264869904361f342548e3d0cd5001e00480271d8a06e400381f71bca09f43ae8987047a000c0028473036600740d6920503a60a740258fdb0416025c29b890b080d001e0018009004e3b140dc823d019e0014003844b03a600bc0d6863f00960f4402b81bb01d235841bd824906560ac428281131e11009e00180cf001206e45fc80050e56094c17b81f70662009c1868031097207f46f28321011e23c40e082cb0056086c041829d051207c4119402b8662106c38a83c90466540a013c00900060014067818b035a18cc0dc82f703ee1d6c6f2827d0be60cc43b386db0cc21084126801d03a60a74834820507ca01343e688650b7616548a385990122147a004c009003e000c006c10305ee033a004c009000a1b6c0018473019e00340158027148626945608a5d0c5602ec545908f06ba4b7409c900101be304c191867311ba4244034807f039e248c55881210992059407484a91f1e112c6b080338d3219aa013c003000a1b6c004800d0056017c239853525d6423c01380390066414c847853525d6144c042827d00b7379408a40398a6a4bac0678a3314ca2934039833104fa37946df807b0272037c29783230eca0c8403b846d01261e8c8a34027a11e14d49758003019e001436d847306b201e40138033856a0cec044805b23624bac01985d7072603ec097817f0fbe266c87b847b10ce00e434c92870b6a0bc43d18a3d04c605b428e81d707fe09ca019d053009602a401981d100b902265148a4b19b203fc80083931826207c2588ccf03e20492013d08f0a6a4bac23985130eca0ce404580890eba28a409c839311ba009c26990208113144c0a68088811710146c08dd68113414c66c8c1301f6035c23d40798a6a4bac4c38a330272037c60988dd00ee134c088812110ce06841c1405fa5e6017c03c407b89ca423c9758a3314ca2a845268331211a37946df80b280f31394975898725e6291c5168a79211e414c0258033015201740e8840501b621240b781fa80bb0e0c190886721ee0332019c6a7006500ae00281df001a000c00486db00ba26945608a5d0eba02ec545802114ea0cc46df807b1562189c1ae8079189a04e41b1832112823f4c6d282250d5600aa03dc00d14ba1d746df8331211e02ec54580091582269400286db0a2604e41b180790642371c069407980122b0430f835d001a29743ae80050006163c84b83b108d603a43d192e702da182c1cf405d801a00244c380790112423c610805d04fa37946df80a701164bcc93f80fa80bb0ad4610908f130e000c067800514ca04645318a5f148a4a84626812f0272304c07d838302fe43dc433803900ba10843d183bb02da0f1c0ae807b0d69022603c8005001a002436d8513211e3084042827d1bca0224045c1171bca09f400286db00e6198409c84210706106419088651026163c34c87a305820f1c9aa807b0aba0292044c05f25e502165328a4501561d7402d4079801a261c00180050042002a02fc987148e423c3ae89790a26187c02dcc13029900861d481df17d209bc06291a9235e091c2fa823719a1003602f8003019e00240068a43158202ec8478a8b2102059453a951d15620cc40798dc10e7e2b04315835d189a061c84b805b00ad) (ReplayFast.packedGroup 6 0x1c5fc828f1f7a070c1528751172621940d18431002a0a341868f3d00b2310c18b8302802b2e4c34c84210ea21b6c2f9801503a6042c322837b1f46185200ac0031f7a0a3c5c9843103461d4406f8017003e005418e83f901a20b1c1ab401f8c6e068c08380bf102611d42ba89fa802f3b0440f8318802b068c5fc806903a215344a9832119b61ecc8a340078006003c1ac8007000a1b6c001908f002a265454b8ab906460d0200ad08f0fae1d445c98865002e0ff461d8b1d1916301c2bb8c530272171c2b68014802f2e4c3a880bb000625f45478035236205a2003c0050006005c8478007132a2a5c52a85ab07fa0ed41918139063e1d7403883830b2a2062003d08f0fae1d445c9800707fa30ec58e8c070aee01c46298595002b03547fb8014800f0d6436d8006802f094c00280030176423c00b8995152e2a0c1fe832318a605d498581e114760cd4473820d0471005e847825306b21b6c3a88b93000e0ff461d8b1d180e15dc0388c5301aa00560368ff0800f2e4c3a88003211e02ec4be8c130291001600291a300061202002c0a3000a001c004c00303ea0aba003c0a300060194002908f18424ad40af8dcd0d46030c6f2834d14c10016003800300ca028c13492eb001200147de8f2d03920a9467e834d1fee44dc10a8d0d07b100161298003000a0f04043875900060efc134806525d60d64925908f0fae2e4c60487af08420dcc10f82bb0e72207c6de854d069a014c549400984d2000c03292eb014600247de8f2d0386072415281d319fa0d348a5818320421d4410a82f903b622b431480508013000c00283c1010e09a4001806525d6492c84787510f5e00245498a371356171c40f80d480132e4c60481a3211e37340ad834d01ed001e05180070012000c032800d2496423c23b905318521ebc2e38a928013099c05140078012046c00180650146001c5fc8fbd1e5a070c1528ec50ea22e4c432862f03b610c421986a106420be410a85fb0055001e08580170006019400a924b0f5e1ec4003898d15263a945528ff70b72171a003c0031fb2001c082886710ca108434c837b1f46185a00bc01500060194925908f0f5e005c4c68a931d4a3fdc43285930b8d005e00388650d323e82003c003000d00560018a4917a62942004c11b06b2028c1298009002a144c133800305f60db200ac0a306aa3f640018b01211e00348298017002a265454b8ad324920b242af4015800600542cd834d040d005e5528d9d15510036001908f156a26145478dcd069a33f406140098006028c8cc842110ce0a94752800797a63b52002c003000a09940e14005800602eca508a7e8007000c002801f000e002400690f108fe0b540e3400d8012001400f8003019e005c0e382f708fd002600080090006018c0038005234607cc00b81c708fe00841a78025070202ec118800d00bd00960018017000e00140e3847f004207cc004801f06b20b8c118804d005900860018005002e071c23f8009000e007c1be802508960b4c06386b90a02183c28086b9007208dc2ab87fd0df5005e0018009000e001400f91a303be005c29080c507ca46bc02e8371108d005e001811b000a007c1ac8c0d234611cc12983a50272241a004c00305fd001e00080cf000a007c004800308ca0df40f981ff002e0d3c003847f0a42071c225826f246e0a7c0ec8ceb07be402404e40178006033c0048005003e00ec23f81c721721482004c0010006018c23281f305fe1f5c004800308ca468c33b8529000a007c00190b9038e010423f40058002000c0f9804707be005c1a7804908fe414c00283310bc6313c3538056800b000c0f980050702005c1a79053009211fc3af8047008600941e083df23460dc42398c4f0d4e3cac3578656800b000c024847f002e0d3c0028027019e07cc023802500b61a9c3528021079a0cc42f1805680431d94225802100aa019c12482df28e9019e19c844b0eca16dc0cc8dd5042d016e00181f3008e313c1ef40498006005c1a7802703e6011c01283df210201241e64057981a04548d14049989e1a9c3528c0d00b6468a00bc005004e033c00181f3008e00941ef91a306e21b6c2f981b30702005c23f875f00920cc42f18c4f1e5611041f940498be60f0436d8c0d234611cc62780811e55005e30287672102005c04f869f04e24c140728590802f1d9c425850505720574072801704220ee2023c0cf004e0014012805d235e011c1dd80ac808f01748d787b92012199c0244027800607cc01382e304620d3c03182ff000a011c1c0805700bf2e2c1ef4057869e0e0427387530fae003423f805d00ae0f34114873880bb17d402e400d98121a64041800d0676199c02e837900fa0f340ee80e723b101763db855507760f12023c00303e6009c171834f00c60bfc0028473008e0f7c02e802d0d12414c0e2405d80c61e441a7402d80060f7c8d183710a260d3c03187d7079a145401640478a26000c0f9802705c608c41a780630fae0bfc00286db181a468c026847f0d12011c02b83cd066208a4609836108823e3409c905301a5015e8d7837905423f5a023c5f5008d01360068667008e46bc03e804982ae4b5407140478f6e026a013c00300c600940f982ff000a000c3eb91a30c0a009c01cc03100720c3c32d4039806210246ec40318c0a0ba2013c371036a))) (q (q (ReplayFast.packedGroup 5 0x40088003001e001c84783fd10922c742bb87a3180e19cc00285c703fa00340bb82c08023000c007908f000e0ff44248b1d0aee301c05d8301068229ea005c001000a001c1fe8003001e033c05d8b1d180e1e8ca1c800b002e00541df815902da2bcc3988a3d0026407c1f58aab103e03fa003c0070006003c609897d00022a7c0088a8f006a423c07040118006000454f800714c2001400d875b151a1d74524897d02aa06cc0088a93015e2a62003c003019e001400d875b151a1d745248007052244fc183819709ba2a3c01a8a2f0bae180c83480e9278e3544632401b80060074530800f12fa04e446e80bb14ee001c6de80cf000a000454f8de504fa063400d838301ee0c84547825308322a4c2c780cb237e2a343d187a500fe043c0b08a2e803b000c00780bb14ee25f409c908f000e36f40028001153e0074547803508ee175c0978a9301f60e0c87b8867250e20542108a990f4602d40b6401d8006000454f800f017629dc4be813911ba0c8c0038dbd019e00140098a8d002a28bc8098017149211b40bc807e802f0004002815306cd005609a83d308ba09d2009c005005e033a003c003000a033c4108333066229dc53080070e9e1d743ad8a49151a0a44120913f06860c1c6a8837b09ba14d46948a8e800f000c4be881f1826423c191806912660cdc19a81e1076e04e44108001153e001c547803508ee414c09780fb070643dc0a792870986137c25b4007866e0cd4001897d066629dc1988a611826423c19181e1076e12a44108007068e004c45185ed145e008c0a1401380060ccc53b881f0662298419b833512fa304c847832303c20edc254800710420014421924b0366008c54680ff145d001e00180cf109236d433986771532005c54940058002001c17f800505c608c400480072346000c231806303e60d3c3eb8c0d02720d348519053064100268d180030a9e118c4238c3b06e219cc302801d002d001e00180070a9600240dc8aed134a2a7c53a875107fa0cc40f18849215e36f48478b1d045e1ebc00a81e103a2360c4738321041a08a40378ff68013000c003854b000a1b6c0048021152e25f45308ed5003e09e41c98c13002500860038009004226541218a6c80430ff4001854b0fae1d443298b9310ca212421784310cfe1a044ba81e103a2153458e88e70ada1ccc7fb82351fe1007e001854b152e02ec0754007800a000c00381b902962bb44d28a9f019e1d441fe8849017619cc8478b1d15161e8c97387af002a1a041dd81e1078a157400b8ac1188604ec0228f990c61005e3028031007a19ac21182131c61005601b82bf02de0742003c0050006) (ReplayFast.packedGroup 4 0x10bc3ff8c0b229209ac00940158002051a009d089000a1cac829834d229238cc18140118002051c1ac80010006003c005830d04fe0a347de8bf9019e0014395838720a60d34003830305360c8446788ef11c20034762831f1ce20044030804b0026074413d85bf1a49004e1c383f9041612147f880c1039900460028003019e0004005828d061a09fc003800d1f7a0d341c390530606247c45881ad009e1d9408d827720020efc33985730032132425480331f1d00361488241227e354426e8cc4801700040a3800b0002033c0028861001a1d743ad8ec5035a05540c5803e801b000400581f700063ef42178331000a2fe400780cf1d82421c13e886722921f341c1821f01ba07443a681ad098e16fc26e86330a3d002e0008147000600047de8005019e001c0068ec5063e004c0d6801503a60efc06f91d712c20e8a003c0031f7a0014165828105ca33fa000c001000e000c58e87a307fa212433980110016001411080a3060229d4973833102da0274a6e860b03aa0f14382925b0e0d0046008800b000e0ff4001800f000a1cac4248673163a2f4c61081450f464cf40bb815e8023002c69b800310c20cfc00383fd001e0d4401485aa801b0a4489f8d5107d1002e0058001000e0ff400288490ce62c743d18011001a028c0bb92e6801b)) (q (ReplayFast.packedGroup 2 0x118c8d18005069e30341c39053069a0452002c001019e001c0028230800f000417140058006000423191a31876002433b8464800300040a38001001e1d74762800300160c3413f828d1f7a033c00281f70026430a002c005001a001a007c0010006003c005830d1f7a00440fb833121864224760801520a6) (ReplayFast.packedGroup 0 0x414980030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314595 : (runProg 6 (evenMask 217) (s2314595,get4 s2314595 0) p2314595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h42 h45 h50 h56 h58 h59 h61 h64 h120 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2314595 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2855 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z830 65),Z3991,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1497,(R (R Z2193 u59 59) u171 171)⟩,⟨⟨(R u7 Z286 7),Z3293,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1000,(R Z4083 u50 50),Z1000,Z1000⟩,(R (R Z1611 u64 64) u160 160),(R u42 Z2348 42)⟩,⟨⟨Z501,Z3546,Z501,Z501⟩,(R u71 Z1148 71),Z1783,Z2482⟩,⟨⟨(R u70 Z670 70),Z3915,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u26 Z1377 26),(R u70 Z1944 70),Z2700⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z2928 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z900,Z4011,Z900,Z900⟩,Z1534,(R u42 Z2227 42)⟩,⟨⟨(R u71 Z313 71),Z3321,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,Z4103,Z1039,Z1039⟩,Z1636,Z2390⟩,⟨⟨(R Z550 u140 140),Z3637,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1184,(R Z1823 u164 164),Z2583⟩,⟨⟨(R u7 Z704 7),Z3935,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1394,(R u71 Z1991 71),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3158,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z933,Z4030,Z933,Z933⟩,Z1553,Z2254⟩,⟨⟨(R u1 Z382 1),Z3384,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1071 6),Z4131,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1693,Z2418⟩,⟨⟨Z579,Z3752,Z579,Z579⟩,(R u57 Z1235 57),Z1850,Z2639⟩,⟨⟨Z749,Z3953,Z749,Z749⟩,Z1428,(R u56 Z2025 56),Z2797⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3211,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z975 u148 148),Z4064,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1573,Z2306⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3472,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,⟨Z1110,(R Z4150 u50 50),Z1110,Z1110⟩,Z1749,Z2439⟩,⟨⟨(R Z627 u69 69),Z3897,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1344 u59 59) u155 155),(R Z1901 u69 69),Z2667⟩,⟨⟨Z786,Z3973,Z786,Z786⟩,(R (R Z1479 u89 89) u125 125),(R u42 Z2122 42),Z2817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u56 Z2863 56),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z850 26),(R Z3997 u45 45),(R u26 Z850 26),(R u26 Z850 26)⟩,Z1509,Z2201⟩,⟨⟨(R u7 Z295 7),Z3300,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z4088,Z1004,Z1004⟩,Z1619,Z2359⟩,⟨⟨Z507,Z3598,Z507,Z507⟩,(R u71 Z1155 71),Z1794,Z2486⟩,⟨⟨(R u70 Z677 70),(R Z3921 u45 45),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1381,(R u70 Z1950 70),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u122 (R u121 Z2977 121) 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z907,Z4015,Z907,Z907⟩,Z1538,Z2232⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3327,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,Z4107,Z1048,Z1048⟩,Z1640,(R Z2404 u45 45)⟩,⟨⟨Z558,Z3645,Z558,Z558⟩,Z1200,Z1828,(R Z2590 u113 113)⟩,⟨⟨(R u71 Z720 71),Z3939,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1407,(R u71 Z1999 71),(R u56 Z2757 56)⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z141,Z141⟩,⟨Z942,Z4035,Z942,Z942⟩,Z1560,Z2258⟩,⟨⟨(R u65 Z396 65),Z3390,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1077 6),(R Z4135 u45 45),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1716 u50 50),Z2422⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3767,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R u26 Z1277 26),(R (R Z1876 u5 5) u45 45),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z758,Z3959,Z758,Z758⟩,(R Z1449 u157 157),Z2039,(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z980,Z4069,Z980,Z980⟩,Z1579,(R Z2324 u105 105)⟩,⟨⟨Z474,Z3495,Z474,Z474⟩,⟨(R u7 Z1120 7),Z4155,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1757,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u6 Z642 6),Z3901,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1348 u59 59) u155 155),(R u6 Z1914 6),Z2681⟩,⟨⟨Z792,Z3977,Z792,Z792⟩,Z1483,(R u42 Z2135 42),Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 Z2872 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,(R Z4001 u50 50),Z875,Z875⟩,Z1517,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u71 Z301 71),(R Z3312 u120 120),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1022,(R Z4093 u45 45),Z1022,Z1022⟩,Z1626,Z2371⟩,⟨⟨Z516,Z3608,Z516,Z516⟩,(R u56 Z1167 56),Z1798,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z688 7),(R Z3925 u50 50),(R u7 Z688 7),(R u7 Z688 7)⟩,(R u26 Z1386 26),(R u7 Z1965 7),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u122 Z3090 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z919,Z4020,Z919,Z919⟩,Z1543,(R u42 Z2236 42)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3353,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1055 u69 69),Z4112,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1650 1),Z2409⟩,⟨⟨Z562,Z3665,Z562,Z562⟩,(R u57 (R u26 Z1220 26) 57),Z1834,Z2613⟩,⟨⟨(R u71 Z727 71),Z3943,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1411,(R u71 Z2004 71),(R u56 Z2768 56)⟩⟩,⟨⟨⟨Z164,(R u122 Z3195 122),Z164,Z164⟩,⟨Z950,Z4040,Z950,Z950⟩,Z1564,Z2268⟩,⟨⟨Z421,Z3427,Z421,Z421⟩,⟨(R u70 Z1093 70),(R Z4140 u50 50),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1731,Z2429⟩,⟨⟨Z610,Z3816,Z610,Z610⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),Z1883,(R u56 Z2652 56)⟩,⟨⟨Z768,Z3963,Z768,Z768⟩,(R (R Z1453 u61 61) u157 157),(R Z2061 u120 120),(R u56 Z2808 56)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3247,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z986,Z4074,Z986,Z986⟩,Z1586,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z481,Z3505,Z481,Z481⟩,⟨(R u7 Z1127 7),Z4160,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1769,Z2462⟩,⟨⟨(R u6 Z650 6),Z3905,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1365,(R u6 Z1921 6),Z2688⟩,⟨⟨(R u1 Z802 1),Z3981,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u26 Z1487 26),(R (R (R u42 Z2143 42) u58 58) u170 170),Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R u56 Z2884 56) u64 64) u184 184),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z895 u90 90),Z4005,(R Z895 u90 90),(R Z895 u90 90)⟩,(R Z1529 u90 90),Z2223⟩,⟨⟨(R u71 Z309 71),Z3317,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z4097,Z1032,Z1032⟩,Z1631,Z2382⟩,⟨⟨Z526,Z3613,Z526,Z526⟩,Z1174,Z1804,(R u122 Z2578 122)⟩,⟨⟨(R u7 Z697 7),Z3929,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u26 Z1390 26),(R u7 Z1976 7),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u122 Z3094 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,(R Z4025 u50 50),Z926,Z926⟩,Z1547,Z2240⟩,⟨⟨(R u1 Z370 1),Z3376,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),Z4126,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1670 65),Z2413⟩,⟨⟨Z575,Z3696,Z575,Z575⟩,(R u57 Z1229 57),Z1842,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z735,Z3949,Z735,Z735⟩,Z1421,(R u56 Z2017 56),Z2786⟩⟩,⟨⟨⟨Z190,Z3200,Z190,Z190⟩,⟨Z963,Z4045,Z963,Z963⟩,Z1569,(R Z2272 u106 106)⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3446,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,⟨(R u70 Z1100 70),Z4145,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1744 u106 106),Z2433⟩,⟨⟨Z618,Z3866,Z618,Z618⟩,Z1322,Z1890,Z2656⟩,⟨⟨Z777,Z3967,Z777,Z777⟩,Z1468,(R u57 (R u42 Z2072 42) 57),(R u56 Z2812 56)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3260 u123 123) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z995,Z4078,Z995,Z995⟩,Z1595,(R u42 Z2342 42)⟩,⟨⟨Z493,Z3521,Z493,Z493⟩,⟨(R u71 Z1139 71),Z4167,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1775,Z2470⟩,⟨⟨(R u70 Z661 70),Z3911,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1373 u123 123),(R u70 Z1935 70),(R Z2695 u120 120)⟩,⟨⟨(R u1 Z811 1),Z3987,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u26 Z1492 26),Z2183,Z2849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z2856 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3992,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u26 Z1499 26),(R (R Z2194 u59 59) u171 171)⟩,⟨⟨(R u7 Z287 7),Z3294,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1001,Z4084,Z1001,Z1001⟩,(R (R Z1612 u64 64) u160 160),(R Z2353 u45 45)⟩,⟨⟨Z503,Z3547,Z503,Z503⟩,(R u71 Z1150 71),Z1784,Z2483⟩,⟨⟨(R u70 Z673 70),Z3916,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u26 Z1378 26),(R u70 Z1946 70),Z2704⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z902,Z4012,Z902,Z902⟩,Z1535,Z2228⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3322,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,(R Z4104 u45 45),Z1041,Z1041⟩,Z1637,Z2392⟩,⟨⟨(R Z551 u140 140),Z3641,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1190,(R Z1824 u164 164),(R u122 Z2584 122)⟩,⟨⟨(R u7 Z706 7),Z3936,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1395,(R u71 Z1993 71),Z2753⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3178,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,Z4031,Z935,Z935⟩,Z1555,Z2255⟩,⟨⟨(R u1 Z383 1),Z3385,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1073 6),(R Z4132 u45 45),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u42 Z1695 42),Z2419⟩,⟨⟨Z580,Z3754,Z580,Z580⟩,(R u26 Z1272 26),Z1851,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z751,Z3954,Z751,Z751⟩,Z1430,(R u56 Z2028 56),(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3231,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z976 u148 148),Z4065,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1575,Z2311⟩,⟨⟨Z448,Z3488,Z448,Z448⟩,⟨(R u7 Z1113 7),(R Z4151 u50 50),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1751,Z2440⟩,⟨⟨(R Z628 u69 69),Z3898,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1345 u59 59) u155 155),(R Z1902 u69 69),Z2675⟩,⟨⟨Z787,Z3974,Z787,Z787⟩,(R (R Z1480 u89 89) u125 125),(R u42 Z2124 42),Z2818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u56 Z2866 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u26 Z856 26),(R Z3998 u45 45),(R u26 Z856 26),(R u26 Z856 26)⟩,Z1510,Z2203⟩,⟨⟨(R u7 Z296 7),Z3306,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1009,Z4089,Z1009,Z1009⟩,Z1620,Z2363⟩,⟨⟨Z510,Z3599,Z510,Z510⟩,(R u71 Z1156 71),Z1795,Z2487⟩,⟨⟨(R u70 Z679 70),(R Z3922 u45 45),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1382,(R u70 Z1951 70),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u122 (R (R Z2998 u90 90) u106 106) 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z911,Z4017,Z911,Z911⟩,Z1539,Z2233⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3328,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),Z4108,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1644 1),(R Z2406 u45 45)⟩,⟨⟨Z559,Z3649,Z559,Z559⟩,(R Z1212 u120 120),Z1831,Z2594⟩,⟨⟨(R u71 Z721 71),Z3940,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1408,(R u71 Z2000 71),Z2761⟩⟩,⟨⟨⟨Z161,(R (R (R Z3182 u61 61) u64 64) u190 190),Z161,Z161⟩,⟨Z945,Z4036,Z945,Z945⟩,Z1561,Z2259⟩,⟨⟨(R u65 Z399 65),Z3422,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1086 70),(R Z4137 u45 45),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1720,Z2424⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3769,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R u26 Z1281 26),Z1879,(R Z2645 u123 123)⟩,⟨⟨Z760,Z3960,Z760,Z760⟩,(R (R Z1450 u61 61) u157 157),Z2042,(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z981,(R Z4070 u50 50),Z981,Z981⟩,Z1581,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z477,Z3498,Z477,Z477⟩,⟨(R u7 Z1122 7),Z4156,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1760,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u6 Z644 6),Z3902,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1353,(R u6 Z1915 6),Z2682⟩,⟨⟨(R u1 Z795 1),Z3978,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1484,(R (R (R u42 Z2138 42) u58 58) u170 170),Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R u56 Z2880 56) u64 64) u184 184),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z878,(R Z4002 u50 50),Z878,Z878⟩,Z1522,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u71 Z302 71),(R Z3314 u120 120),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1025 u5 5),Z4094,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1627,(R Z2377 u106 106)⟩,⟨⟨Z519,Z3609,Z519,Z519⟩,Z1168,Z1799,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z691 7),(R Z3926 u50 50),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u26 Z1387 26),(R u7 Z1967 7),Z2729⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u122 Z3091 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z921,Z4022,Z921,Z921⟩,Z1544,(R u42 Z2237 42)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3372,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1056 u69 69),(R Z4123 u45 45),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1655 1),Z2410⟩,⟨⟨Z563,Z3670,Z563,Z563⟩,(R u57 (R u26 Z1223 26) 57),Z1837,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u71 Z729 71),Z3944,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1418,Z2005,(R Z2778 u50 50)⟩⟩,⟨⟨⟨Z187,(R u122 Z3196 122),Z187,Z187⟩,⟨Z951,(R Z4041 u50 50),Z951,Z951⟩,Z1565,Z2269⟩,⟨⟨(R u26 Z424 26),Z3441,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u70 Z1095 70),Z4141,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1741 u106 106),Z2430⟩,⟨⟨Z612,Z3817,Z612,Z612⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),Z1884,(R u56 Z2653 56)⟩,⟨⟨Z771,Z3964,Z771,Z771⟩,(R (R Z1454 u61 61) u157 157),(R Z2062 u120 120),(R u56 Z2809 56)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3257,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z987,Z4075,Z987,Z987⟩,Z1587,Z2329⟩,⟨⟨Z484,Z3506,Z484,Z484⟩,⟨(R u7 Z1129 7),Z4161,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1772,Z2464⟩,⟨⟨(R u6 Z651 6),Z3906,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1370 u89 89) u123 123),(R u6 Z1923 6),Z2689⟩,⟨⟨(R u1 Z804 1),Z3982,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u26 Z1488 26),Z2170,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R u56 Z2885 56) u64 64) u184 184),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z896 u90 90),Z4006,(R Z896 u90 90),(R Z896 u90 90)⟩,(R Z1530 u90 90),(R u42 Z2224 42)⟩,⟨⟨(R u71 Z310 71),Z3318,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,Z4099,Z1034,Z1034⟩,Z1632,Z2387⟩,⟨⟨Z527,Z3632,Z527,Z527⟩,(R u56 Z1176 56),Z1806,Z2579⟩,⟨⟨(R u7 Z700 7),Z3930,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u26 Z1391 26),(R u7 Z1977 7),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3095,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,Z4026,Z928,Z928⟩,Z1549,Z2241⟩,⟨⟨(R u1 Z373 1),Z3378,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1065 6),Z4127,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1673 65),Z2414⟩,⟨⟨Z576,Z3743,Z576,Z576⟩,(R u57 Z1231 57),Z1847,Z2626⟩,⟨⟨Z739,Z3950,Z739,Z739⟩,(R Z1423 u90 90),(R u56 Z2019 56),Z2787⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u122 Z3201 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z964,Z4046,Z964,Z964⟩,Z1570,(R Z2273 u106 106)⟩,⟨⟨(R u26 Z433 26),Z3469,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u70 Z1102 70),Z4146,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1745 u106 106),Z2435⟩,⟨⟨Z619,Z3868,Z619,Z619⟩,Z1333,Z1892,(R u56 Z2664 56)⟩,⟨⟨Z778,Z3968,Z778,Z778⟩,(R (R Z1476 u89 89) u125 125),(R u57 (R u42 Z2074 42) 57),(R u56 Z2813 56)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3261 u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z996,Z4080,Z996,Z996⟩,Z1601,Z2343⟩,⟨⟨Z495,Z3522,Z495,Z495⟩,(R u71 Z1142 71),Z1777,Z2472⟩,⟨⟨(R u70 Z664 70),Z3912,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1938 70),(R Z2696 u120 120)⟩,⟨⟨(R Z814 u145 145),Z3988,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u26 Z1493 26),Z2185,Z2850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z2857 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z845,Z3995,Z845,Z845⟩,(R u26 Z1500 26),(R (R Z2195 u59 59) u171 171)⟩,⟨⟨(R u7 Z293 7),Z3296,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1002,Z4085,Z1002,Z1002⟩,(R (R Z1613 u64 64) u160 160),Z2357⟩,⟨⟨Z504,Z3550,Z504,Z504⟩,(R u71 Z1152 71),Z1786,Z2484⟩,⟨⟨(R u70 Z674 70),Z3919,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u26 Z1379 26),(R u70 Z1947 70),Z2707⟩⟩,⟨⟨⟨Z35,(R u122 (R u121 Z2973 121) 122),Z35,Z35⟩,⟨Z903,Z4013,Z903,Z903⟩,Z1536,Z2229⟩,⟨⟨Z315,Z3323,Z315,Z315⟩,⟨Z1043,Z4105,Z1043,Z1043⟩,Z1638,Z2399⟩,⟨⟨(R Z552 u140 140),Z3642,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1191,(R Z1825 u164 164),(R u122 Z2585 122)⟩,⟨⟨(R u71 Z714 71),Z3937,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1400,(R u71 Z1994 71),(R u56 Z2755 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,Z4033,Z937,Z937⟩,Z1558,Z2256⟩,⟨⟨(R u1 Z386 1),Z3386,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1074 6),(R (R Z4133 u45 45) u50 50),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u42 Z1698 42),Z2420⟩,⟨⟨Z586,Z3756,Z586,Z586⟩,(R u26 Z1274 26),Z1852,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z752,Z3955,Z752,Z752⟩,Z1431,Z2033,(R Z2801 u120 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z977 u148 148),Z4067,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1576,Z2317⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3489,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,⟨(R u7 Z1116 7),(R Z4152 u50 50),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1752,Z2444⟩,⟨⟨Z633,Z3899,Z633,Z633⟩,(R (R Z1346 u59 59) u155 155),Z1905,Z2676⟩,⟨⟨Z789,Z3975,Z789,Z789⟩,Z1481,(R u42 Z2126 42),Z2819⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u56 Z2869 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z868 u50 50),Z3999,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1511,Z2214⟩,⟨⟨(R u7 Z297 7),Z3309,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1013,Z4090,Z1013,Z1013⟩,Z1622,Z2365⟩,⟨⟨Z512,Z3602,Z512,Z512⟩,Z1158,Z1796,(R u57 Z2499 57)⟩,⟨⟨Z682,Z3923,Z682,Z682⟩,Z1384,Z1952,(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3052,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z913,Z4018,Z913,Z913⟩,Z1540,(R u42 Z2234 42)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3351,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),Z4110,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1647 1),Z2407⟩,⟨⟨Z560,Z3651,Z560,Z560⟩,(R Z1213 u120 120),Z1832,Z2606⟩,⟨⟨(R u71 Z723 71),Z3941,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1409,(R u71 Z2002 71),Z2762⟩⟩,⟨⟨⟨Z162,(R (R (R Z3183 u58 58) u61 61) u190 190),Z162,Z162⟩,⟨Z947,Z4038,Z947,Z947⟩,Z1562,Z2266⟩,⟨⟨(R u65 Z405 65),Z3424,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),(R Z4138 u45 45),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1722,Z2425⟩,⟨⟨(R (R Z606 u5 5) u45 45),Z3773,(R (R Z606 u5 5) u45 45),(R (R Z606 u5 5) u45 45)⟩,(R u26 Z1286 26),Z1880,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z761,(R Z3961 u45 45),Z761,Z761⟩,(R (R Z1451 u61 61) u157 157),Z2048,Z2806⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3245,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z983,Z4071,Z983,Z983⟩,Z1584,(R Z2326 u125 125)⟩,⟨⟨Z478,Z3500,Z478,Z478⟩,⟨(R u7 Z1124 7),Z4157,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1763,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u6 Z647 6),Z3903,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1354,(R u6 Z1918 6),Z2683⟩,⟨⟨(R u1 Z798 1),Z3979,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1485,(R (R (R u42 Z2140 42) u58 58) u170 170),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R u56 Z2881 56) u64 64) u184 184),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,Z4003,Z884,Z884⟩,Z1523,(R Z2221 u123 123)⟩,⟨⟨(R u71 Z303 71),(R Z3315 u120 120),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1027 u5 5),(R Z4095 u50 50),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1628,(R Z2380 u106 106)⟩,⟨⟨Z521,Z3610,Z521,Z521⟩,(R u56 Z1170 56),Z1800,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z694 7),Z3927,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u26 Z1388 26),(R u7 Z1968 7),Z2736⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u122 Z3092 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z924,(R Z4023 u45 45),Z924,Z924⟩,Z1545,(R u42 Z2238 42)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3373,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1057,Z4124,Z1057,Z1057⟩,(R u1 Z1656 1),Z2411⟩,⟨⟨Z569,Z3689,Z569,Z569⟩,(R u57 (R u26 Z1225 26) 57),Z1839,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u71 Z730 71),Z3945,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1419,Z2011,Z2784⟩⟩,⟨⟨⟨Z188,(R u122 Z3197 122),Z188,Z188⟩,⟨Z952,Z4042,Z952,Z952⟩,Z1566,(R Z2270 u106 106)⟩,⟨⟨(R u42 Z425 42),Z3443,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u70 Z1097 70),Z4142,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1742,Z2431⟩,⟨⟨Z613,Z3823,Z613,Z613⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),Z1886,(R u56 Z2654 56)⟩,⟨⟨Z772,(R Z3965 u50 50),Z772,Z772⟩,Z1457,(R Z2063 u120 120),(R u56 Z2810 56)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3258 u123 123) u125 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z991,Z4076,Z991,Z991⟩,Z1589,(R u42 Z2340 42)⟩,⟨⟨Z487,Z3517,Z487,Z487⟩,⟨(R u7 Z1130 7),Z4165,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1773,Z2467⟩,⟨⟨(R u6 Z653 6),Z3909,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1371 u89 89) u123 123),(R u6 Z1924 6),Z2693⟩,⟨⟨(R u1 Z806 1),Z3985,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1490,Z2177,Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2926 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z897 u90 90),Z4009,(R Z897 u90 90),(R Z897 u90 90)⟩,(R Z1532 u90 90),(R u42 Z2225 42)⟩,⟨⟨(R u71 Z311 71),Z3319,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z4100,Z1035,Z1035⟩,Z1634,Z2388⟩,⟨⟨Z528,Z3633,Z528,Z528⟩,(R u56 Z1178 56),Z1812,(R u122 Z2581 122)⟩,⟨⟨(R u7 Z701 7),Z3933,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1392,(R u7 Z1978 7),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3096,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z929,Z4027,Z929,Z929⟩,Z1550,Z2242⟩,⟨⟨(R u1 Z376 1),Z3380,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1067 6),Z4129,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1679 65),Z2415⟩,⟨⟨Z577,Z3746,Z577,Z577⟩,(R u57 Z1232 57),Z1848,Z2627⟩,⟨⟨Z745,Z3951,Z745,Z745⟩,(R Z1425 u90 90),Z2022,Z2788⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u122 Z3203 122),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z972 u148 148),Z4047,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1571,(R Z2275 u106 106)⟩,⟨⟨(R u42 Z434 42),Z3470,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u70 Z1103 70),(R Z4147 u50 50),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1746,Z2436⟩,⟨⟨Z622,Z3895,Z622,Z622⟩,Z1336,Z1895,(R u56 Z2665 56)⟩,⟨⟨Z781,Z3969,Z781,Z781⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2078 57),(R u56 Z2814 56)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3263 u123 123) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z998,(R Z4081 u45 45),Z998,Z998⟩,(R (R Z1609 u64 64) u160 160),Z2345⟩,⟨⟨Z496,Z3524,Z496,Z496⟩,(R u71 Z1144 71),Z1778,Z2473⟩,⟨⟨(R u70 Z667 70),Z3913,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1375,(R u70 Z1940 70),(R Z2698 u120 120)⟩,⟨⟨(R u65 Z821 65),Z3989,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u26 Z1494 26),Z2188,(R Z2853 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u56 Z2862 56),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u26 Z847 26),Z3996,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1505,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u7 Z294 7),Z3297,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1003,Z4087,Z1003,Z1003⟩,Z1617,Z2358⟩,⟨⟨Z506,Z3582,Z506,Z506⟩,(R u71 Z1153 71),Z1789,Z2485⟩,⟨⟨(R u70 Z676 70),Z3920,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1380,(R u70 Z1949 70),Z2713⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u122 (R u121 Z2974 121) 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z905,Z4014,Z905,Z905⟩,Z1537,Z2231⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3324,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1045,(R Z4106 u50 50),Z1045,Z1045⟩,Z1639,Z2401⟩,⟨⟨(R Z553 u140 140),Z3644,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1194,Z1827,(R u122 Z2587 122)⟩,⟨⟨(R u71 Z717 71),Z3938,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1406,(R u71 Z1997 71),(R u56 Z2756 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z939,Z4034,Z939,Z939⟩,Z1559,Z2257⟩,⟨⟨(R Z391 u137 137),Z3388,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1076 6),(R Z4134 u45 45),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u42 Z1704 42),Z2421⟩,⟨⟨Z592,Z3757,Z592,Z592⟩,(R u26 Z1275 26),(R (R Z1874 u5 5) u45 45),(R Z2643 u113 113)⟩,⟨⟨Z755,Z3956,Z755,Z755⟩,Z1433,Z2038,(R Z2802 u120 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z978,(R Z4068 u45 45),Z978,Z978⟩,Z1578,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3491,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,⟨(R u7 Z1118 7),Z4153,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1754,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u6 Z635 6),Z3900,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1347 u59 59) u155 155),(R u6 Z1912 6),Z2677⟩,⟨⟨Z790,Z3976,Z790,Z790⟩,(R u26 Z1482 26),(R u42 Z2130 42),Z2820⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u56 Z2871 56),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z872,Z4000,Z872,Z872⟩,Z1516,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3311 u120 120),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1019,Z4092,Z1019,Z1019⟩,Z1623,Z2369⟩,⟨⟨Z513,Z3606,Z513,Z513⟩,Z1163,Z1797,(R u57 Z2502 57)⟩,⟨⟨Z686,Z3924,Z686,Z686⟩,Z1385,Z1958,(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u122 Z3089 122),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z916,Z4019,Z916,Z916⟩,Z1541,(R u42 Z2235 42)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3352,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1054 u69 69),Z4111,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1649 1),(R Z2408 u45 45)⟩,⟨⟨Z561,Z3661,Z561,Z561⟩,(R Z1214 u120 120),Z1833,Z2610⟩,⟨⟨(R u71 Z726 71),Z3942,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1410,(R u71 Z2003 71),(R u56 Z2767 56)⟩⟩,⟨⟨⟨Z163,(R (R (R Z3184 u58 58) u64 64) u190 190),Z163,Z163⟩,⟨Z949,(R Z4039 u45 45),Z949,Z949⟩,Z1563,Z2267⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3425,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1091 70),(R Z4139 u45 45),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1725,Z2427⟩,⟨⟨Z609,Z3811,Z609,Z609⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),Z1881,Z2647⟩,⟨⟨Z763,(R Z3962 u45 45),Z763,Z763⟩,(R (R Z1452 u61 61) u157 157),(R Z2060 u120 120),(R u56 Z2807 56)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3246,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z984,Z4072,Z984,Z984⟩,Z1585,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z480,Z3501,Z480,Z480⟩,⟨(R u7 Z1126 7),Z4159,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1768,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u6 Z648 6),Z3904,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1356,(R u6 Z1920 6),Z2687⟩,⟨⟨(R u1 Z800 1),Z3980,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u26 Z1486 26),(R (R (R u42 Z2141 42) u58 58) u170 170),Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R u56 Z2883 56) u64 64) u184 184),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z892 u90 90),Z4004,(R Z892 u90 90),(R Z892 u90 90)⟩,(R Z1528 u90 90),(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u71 Z308 71),(R Z3316 u120 120),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1028 u5 5),Z4096,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1629,(R Z2381 u106 106)⟩,⟨⟨Z522,Z3611,Z522,Z522⟩,(R u56 Z1172 56),Z1803,(R Z2511 u50 50)⟩,⟨⟨(R u7 Z695 7),Z3928,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u26 Z1389 26),(R u7 Z1973 7),Z2742⟩⟩,⟨⟨⟨Z88,(R u122 Z3093 122),Z88,Z88⟩,⟨Z925,Z4024,Z925,Z925⟩,Z1546,(R u42 Z2239 42)⟩,⟨⟨Z368,Z3375,Z368,Z368⟩,⟨(R u6 Z1060 6),(R Z4125 u50 50),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1661 u161 161),Z2412⟩,⟨⟨Z574,Z3690,Z574,Z574⟩,(R u57 (R u26 Z1226 26) 57),Z1841,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u71 Z732 71),Z3946,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1420,Z2016,Z2785⟩⟩,⟨⟨⟨Z189,Z3198,Z189,Z189⟩,⟨Z957,Z4043,Z957,Z957⟩,Z1567,(R Z2271 u106 106)⟩,⟨⟨(R u42 Z428 42),Z3445,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u70 Z1099 70),Z4144,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1743 u106 106),Z2432⟩,⟨⟨Z616,Z3854,Z616,Z616⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),Z1889,Z2655⟩,⟨⟨Z775,(R Z3966 u50 50),Z775,Z775⟩,Z1462,(R u57 (R u42 Z2067 42) 57),(R u56 Z2811 56)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3259 u123 123) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z992,Z4077,Z992,Z992⟩,Z1590,(R u42 Z2341 42)⟩,⟨⟨Z490,Z3519,Z490,Z490⟩,⟨(R Z1132 u151 151),Z4166,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1774,Z2469⟩,⟨⟨(R Z656 u142 142),Z3910,(R Z656 u142 142),(R Z656 u142 142)⟩,(R (R Z1372 u89 89) u123 123),(R u6 Z1925 6),(R Z2694 u120 120)⟩,⟨⟨(R u1 Z808 1),Z3986,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1491,Z2181,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2927 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z4010,Z898,Z898⟩,(R Z1533 u90 90),(R u42 Z2226 42)⟩,⟨⟨(R u71 Z312 71),Z3320,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z4101,Z1037,Z1037⟩,Z1635,Z2389⟩,⟨⟨Z532,Z3635,Z532,Z532⟩,(R u56 Z1181 56),(R Z1820 u164 164),(R u122 Z2582 122)⟩,⟨⟨(R u7 Z703 7),Z3934,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1393,(R u71 Z1988 71),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3103 u123 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z4029,Z931,Z931⟩,Z1552,Z2243⟩,⟨⟨(R u1 Z379 1),Z3382,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1069 6),Z4130,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1687 u105 105) u113 113),Z2416⟩,⟨⟨Z578,Z3750,Z578,Z578⟩,(R u57 Z1234 57),Z1849,Z2630⟩,⟨⟨Z746,Z3952,Z746,Z746⟩,(R Z1427 u90 90),(R u56 Z2023 56),Z2796⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3208 u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z973 u148 148),Z4063,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1572,Z2304⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3471,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,⟨Z1105,(R Z4148 u50 50),Z1105,Z1105⟩,Z1748,Z2437⟩,⟨⟨Z625,Z3896,Z625,Z625⟩,Z1339,(R Z1900 u69 69),(R u56 Z2666 56)⟩,⟨⟨Z784,Z3970,Z784,Z784⟩,(R Z1478 u125 125),(R u57 Z2080 57),(R u56 Z2815 56)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3291,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z999,Z4082,Z999,Z999⟩,(R (R Z1610 u64 64) u160 160),(R u42 Z2346 42)⟩,⟨⟨Z500,Z3545,Z500,Z500⟩,(R u71 Z1146 71),Z1780,Z2477⟩,⟨⟨(R u70 Z668 70),Z3914,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u26 Z1376 26),(R u70 Z1941 70),(R Z2699 u120 120)⟩,⟨⟨(R u65 Z824 65),Z3990,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1496,(R (R Z2191 u59 59) u171 171),(R Z2854 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314595 ok2314595)
