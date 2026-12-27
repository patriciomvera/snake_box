import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2268766 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140203773452463) (lf 155653) (lf 155653)) (node (lf 24741763391523) (lf 92369177608216) (lf 24741763391523) (lf 24741763391523)) (lf 69823216705583) (lf 423388948615282762)) (node (node (lf 385041) (lf 3350935) (lf 385041) (lf 385041)) (node (lf 58827831861283) (lf 126457259802696) (lf 58827831861283) (lf 58827831861283)) (lf 6778626117) (lf 123710025195679)) (node (node (lf 84022336846697872777953286) (lf 3260743) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11215841098488869093392) (lf 12175328519692063703115) (lf 15638241477)) (node (node (lf 14832378013) (lf 139271) (lf 14832378013) (lf 14832378013)) (lf 136901614182553) (lf 14027448521) (lf 61030076801067))) (node (node (node (lf 1597587) (lf 130857454665904) (lf 1597587) (lf 1597587)) (node (lf 1026915284316102788) (lf 105564391079976) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 9371810785588751483038) (lf 53332555817037)) (node (node (lf 1695903) (lf 3326223) (lf 1695903) (lf 1695903)) (node (lf 1053944579064422562) (lf 128657491050586) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687899719) (lf 9371954918371161129118)) (node (node (lf 101715631349911) (lf 3309923) (lf 101715631349911) (lf 101715631349911)) (lf 3959873587) (lf 5167996997) (lf 468430992672604198)) (node (node (lf 10805829783) (lf 14362001415) (lf 10805829783) (lf 10805829783)) (lf 105015911211163) (lf 6241804357) (lf 68726792478797))) (node (node (node (lf 581639) (lf 68726792364093) (lf 581639) (lf 581639)) (node (lf 127005338427555) (lf 15033172022) (lf 127005338427555) (lf 127005338427555)) (lf 106115557171377) (lf 139103322218715)) (node (node (lf 1812127763) (lf 3195173) (lf 1812127763) (lf 1812127763)) (node (lf 11879686309) (lf 136354877866086) (lf 11879686309) (lf 11879686309)) (lf 127008023109831) (lf 123709890961569)) (node (node (lf 50031738707987) (lf 1089553) (lf 50031738707987) (lf 50031738707987)) (lf 34638307680279) (lf 14832738501) (lf 66527500754985)) (node (node (lf 53330676293657) (lf 17046683655) (lf 53330676293657) (lf 53330676293657)) (lf 4362575917) (lf 47834259308566) (lf 16980484325))) (node (node (node (lf 630801) (lf 69826371108926) (lf 630801) (lf 630801)) (node (lf 3837174995301750308872) (lf 138550948364346) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 5570650179) (lf 53332690001951)) (node (node (lf 1946361877) (lf 3227961) (lf 1946361877) (lf 1946361877)) (lf 7449600047) (lf 128107668906183) (lf 7181459523)) (node (node (lf 2214830107) (lf 14630469637) (lf 2214830107) (lf 2214830107)) (lf 66524279136297) (lf 14027448519) (lf 15638241481)) (node (node (lf 8265006124671490523280) (lf 14630469649) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1135012671898730668) (lf 119311441666201) (lf 13503584176538181550126)))) (node (node (node (node (lf 548871) (lf 16040960177) (lf 548871) (lf 548871)) (node (lf 6778298403) (lf 109961363914776) (lf 6778298403) (lf 6778298403)) (lf 96111964126363120197550110) (lf 423388398255423514)) (node (node (lf 647175) (lf 3260681) (lf 647175) (lf 647175)) (node (lf 102816082665643) (lf 139651399532616) (lf 102816082665643) (lf 102816082665643)) (lf 125907840311491) (lf 140202833862863)) (node (node (lf 118208171548823) (lf 3260747) (lf 118208171548823) (lf 118208171548823)) (lf 106114751783081) (lf 129206375243971) (lf 130307497435301)) (node (node (lf 1302559) (lf 10200743943) (lf 1302559) (lf 1302559)) (lf 136351858360472) (lf 15101206733) (lf 486447590205374506))) (node (node (node (lf 73733) (lf 679987) (lf 73733) (lf 73733)) (node (lf 30239724216359) (lf 123156577386536) (lf 30239724216359) (lf 30239724216359)) (lf 35738356260913) (lf 6241869853)) (node (node (lf 139273) (lf 3277079) (lf 139273) (lf 139273)) (node (lf 4094009387) (lf 125359358771296) (lf 4094009387) (lf 4094009387)) (lf 98530627489893313900199942) (lf 53332690051153)) (node (node (lf 101715094446217) (lf 3342701) (lf 101715094446217) (lf 101715094446217)) (lf 3959840787) (lf 6241787981) (lf 131407143297191)) (node (node (lf 12819095707) (lf 15033171975) (lf 12819095707) (lf 12819095707)) (lf 103366643761306) (lf 6174687300) (lf 13429720636300764741676))) (node (node (node (lf 1630343) (lf 68726725247036) (lf 1630343) (lf 1630343)) (node (lf 1035923583015338118) (lf 16643981366) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 869299194305118368) (lf 139103322218701)) (node (node (lf 5570256915) (lf 3211559) (lf 5570256915) (lf 5570256915)) (node (lf 15906218149) (lf 138554169589866) (lf 15906218149) (lf 15906218149)) (lf 1646665) (lf 8302034753247350751392)) (node (node (lf 87421711769747) (lf 11274616837) (lf 87421711769747) (lf 87421711769747)) (lf 279253966913945622) (lf 1695823) (lf 57731139051561)) (node (node (lf 106113677910173) (lf 11274616849) (lf 106113677910173) (lf 106113677910173)) (lf 68723839311901) (lf 119311441649815) (lf 16980484269))) (node (node (node (lf 9887797121271134814212) (lf 17114579134) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222793) (lf 119859653066816) (lf 101716705222793) (lf 101716705222793)) (lf 13624713411) (lf 69825364451415)) (node (node (lf 85771907383428) (lf 3309885) (lf 85771907383428) (lf 85771907383428)) (lf 12819243183) (lf 128107668971721) (lf 57731139264549)) (node (node (lf 2214830101) (lf 15301640197) (lf 2214830101) (lf 2214830101)) (lf 8120705081) (lf 14966972619) (lf 16712016041)) (node (node (lf 3422855203) (lf 15301640209) (lf 3422855203) (lf 3422855203)) (lf 1564735) (lf 136904298930329) (lf 16040943791)))) (node (node (node (node (lf 9518817198302440767492) (lf 15906709713) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6778363941) (lf 125354526933016) (lf 6778363941) (lf 6778363941)) (lf 140200686117051) (lf 122610245001371)) (node (node (lf 9961593105864873607174) (lf 3260685) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167038635) (lf 126458199326806) (lf 129205167038635) (lf 129205167038635)) (lf 1026930679425286276) (lf 122610245099679)) (node (node (lf 1253401) (lf 3342673) (lf 1253401) (lf 1253401)) (lf 11879686313) (lf 129207314800843) (lf 57731273482279)) (node (node (lf 6375612447) (lf 442375) (lf 6375612447) (lf 6375612447)) (lf 34638576115739) (lf 745555) (lf 130857723322538))) (node (node (node (lf 1122437) (lf 2072805) (lf 1122437) (lf 1122437)) (node (lf 56628540137507) (lf 136350717116456) (lf 56628540137507) (lf 56628540137507)) (lf 292768064666533920) (lf 8389402717)) (node (node (lf 1187977) (lf 3244315) (lf 1187977) (lf 1187977)) (node (lf 7315267629) (lf 138553498501216) (lf 7315267629) (lf 7315267629)) (lf 118210990497987) (lf 436900847076114464)) (node (node (lf 7969822190145161576596) (lf 3309935) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4094107685) (lf 7315628109) (lf 127558852591782)) (node (node (lf 14966841503) (lf 15435874311) (lf 14966841503) (lf 14966841503)) (lf 35738222026797) (lf 6174572564) (lf 16980484331))) (node (node (node (lf 79791760533807327459983364) (lf 16980353213) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663433) (lf 109963645616186) (lf 26940786663433) (lf 26940786663433)) (lf 1597507) (lf 1135030266232406172)) (node (node (lf 10403111059) (lf 3195179) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 139654889193596) (lf 3288719399) (lf 3288719399)) (lf 468418346611163204) (lf 1013430876934635680)) (node (node (lf 120409073885339) (lf 12482723845) (lf 120409073885339) (lf 120409073885339)) (lf 4362543159) (lf 7449747535) (lf 128108608659625)) (node (node (lf 123708011454623) (lf 12482723857) (lf 123708011454623) (lf 123708011454623)) (lf 106115557187757) (lf 122060287959190) (lf 61030076833871))) (node (node (node (lf 1286277) (lf 3162371) (lf 1286277) (lf 1286277)) (node (lf 8560118005452542083208) (lf 128655746220096) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4899512387) (lf 69825364418639)) (node (node (lf 30238247673875) (lf 3277119) (lf 30238247673875) (lf 30238247673875)) (lf 16040452267) (lf 8560262138234951729288) (lf 57731139018789)) (node (node (lf 6241361941) (lf 15704342533) (lf 6241361941) (lf 6241361941)) (lf 35737953443865) (lf 16040845519) (lf 1925227)) (node (node (lf 6644097059) (lf 15704342545) (lf 6644097059) (lf 6644097059)) (lf 35738356211759) (lf 1117015867454570648) (lf 17114718415)))) (node (node (node (node (lf 1204359) (lf 130857723298000) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 138548666662936) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866527) (lf 120960977551514)) (node (node (lf 1302663) (lf 3211535) (lf 1302663) (lf 1302663)) (node (lf 129205167022243) (lf 139652339056726) (lf 129205167022243) (lf 129205167022243)) (lf 47833655337027) (lf 140202699579551)) (node (node (lf 252219172996694036) (lf 3211615) (lf 252219172996694036) (lf 252219172996694036)) (lf 450611) (lf 1053962173398221003) (lf 56631493189671)) (node (node (lf 4228112407) (lf 12885426183) (lf 4228112407) (lf 4228112407)) (lf 279255615845777434) (lf 5839151171) (lf 1941613))) (node (node (node (lf 1105927) (lf 16712016057) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 12885426230) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691421873) (lf 8389369933)) (node (node (lf 1204243) (lf 3244321) (lf 1204243) (lf 1204243)) (node (lf 11879686315) (lf 136354743648356) (lf 11879686315) (lf 11879686315)) (lf 127008023060679) (lf 123710025212113)) (node (node (lf 1269787) (lf 1105925) (lf 1269787) (lf 1269787)) (lf 30789681315860) (lf 15906480331) (lf 66527500755045)) (node (node (lf 53330676293663) (lf 16643981319) (lf 53330676293663) (lf 53330676293663)) (lf 4094124061) (lf 47834326425623) (lf 130307900350669))) (node (node (node (lf 7379382255801213173892) (lf 8523726942) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3837174995301750325284) (lf 125356808634426) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 6644342851) (lf 69825498701915)) (node (node (lf 1677893651) (lf 3178801) (lf 1677893651) (lf 1677893651)) (lf 4228243499) (lf 468418346611146760) (lf 6778806307)) (node (node (lf 120409073868947) (lf 13422362629) (lf 120409073868947) (lf 120409073868947)) (lf 35737953558569) (lf 6375989319) (lf 136904835915977)) (node (node (lf 123708011454617) (lf 13422362641) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021021) (lf 123709622509769) (lf 69826438291535))) (node (node (node (lf 1679517) (lf 3227907) (lf 1679517) (lf 1679517)) (node (lf 25841543503907) (lf 117661166649416) (lf 25841543503907) (lf 25841543503907)) (lf 6778560579) (lf 105785658223678075989245982)) (node (node (lf 47832447000599) (lf 3342661) (lf 47832447000599) (lf 47832447000599)) (lf 8781505959783715651750) (lf 58829979623499) (lf 468429893160960036)) (node (node (lf 12684861595) (lf 16912449541) (lf 12684861595) (lf 12684861595)) (lf 94300641436780481776779288) (lf 53331750395977) (lf 59930565173323)) (node (node (lf 11476967587) (lf 16912449553) (lf 11476967587) (lf 11476967587)) (lf 69823350956063) (lf 52233044189259) (lf 131407411994799))))) (node (node (node (node (node (lf 548869) (lf 9372022478413690945710) (lf 548869) (lf 548869)) (node (lf 2751766563) (lf 10200989720) (lf 2751766563) (lf 2751766563)) (lf 69823216705567) (lf 423388948615282714)) (node (node (lf 647185) (lf 3178761) (lf 647185) (lf 647185)) (node (lf 10994520702001000833058) (lf 128656283091016) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97926681079912863791333380) (lf 123710025162959)) (node (node (lf 84023517438318590189256710) (lf 3342663) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11215908654132681342992) (lf 120410416455883) (lf 15638241445)) (node (node (lf 12684861589) (lf 1187847) (lf 12684861589) (lf 12684861589)) (lf 105565532782744) (lf 15101206735) (lf 495455339820105802))) (node (node (node (lf 1597603) (lf 129757943038128) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 109962437656616) (lf 1368103) (lf 1368103)) (lf 1144019871287591070) (lf 68725987057755)) (node (node (lf 1695919) (lf 3162391) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 136354072559706) (lf 1417261) (lf 1417261)) (lf 47834057990211) (lf 9371954918370892693662)) (node (node (lf 119307817394327) (lf 3178861) (lf 119307817394327) (lf 119307817394327)) (lf 3691405347) (lf 6241755211) (lf 495453140528185382)) (node (node (lf 12819112095) (lf 14362402902) (lf 12819112095) (lf 12819112095)) (lf 104466222637226) (lf 6241804309) (lf 68726792478765))) (node (node (node (lf 1122439) (lf 8389492828) (lf 1122439) (lf 1122439)) (node (lf 783718705347707014) (lf 15301640246) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115557105825) (lf 123709890977949)) (node (node (lf 3422740499) (lf 3227941) (lf 3422740499) (lf 3422740499)) (node (lf 12685025453) (lf 138553901154406) (lf 12685025453) (lf 12685025453)) (lf 7896134315035445444742) (lf 123709890896033)) (node (node (lf 10404224882845128286226) (lf 1187973) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 30239992635415) (lf 15906480325) (lf 57731273269289)) (node (node (lf 87045020344130017658339344) (lf 17046757502) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 4362575901) (lf 51682885550102) (lf 15906676941))) (node (node (node (lf 368669) (lf 140203773386943) (lf 368669) (lf 368669)) (node (lf 101716705222823) (lf 139650460008506) (lf 101716705222823) (lf 101716705222823)) (lf 6644392003) (lf 69825498701903)) (node (node (lf 204821) (lf 3277113) (lf 204821) (lf 204821)) (lf 4058562945784431853606) (lf 128107132035269) (lf 7181459491)) (node (node (lf 1946378261) (lf 14630821978) (lf 1946378261) (lf 1946378261)) (lf 66524279136281) (lf 14966989007) (lf 15638241449)) (node (node (lf 1335331) (lf 14630920282) (lf 1335331) (lf 1335331)) (lf 1135012671898730652) (lf 136903762043033) (lf 16040943847)))) (node (node (node (node (lf 286739) (lf 16040927441) (lf 286739) (lf 286739)) (node (lf 3020234789) (lf 117657945423896) (lf 3020234789) (lf 3020234789)) (lf 96114251527134608856825886) (lf 122610379350219)) (node (node (lf 385055) (lf 3178765) (lf 385055) (lf 385055)) (node (lf 129204361732267) (lf 119861129461846) (lf 129204361732267) (lf 129204361732267)) (lf 125907840344261) (lf 140202833862815)) (node (node (lf 118208171532435) (lf 3342667) (lf 118208171532435) (lf 118208171532435)) (lf 11879702697) (lf 129207314784459) (lf 15369543845)) (node (node (lf 2214846491) (lf 10201653272) (lf 2214846491) (lf 2214846491)) (lf 1531963) (lf 15101206729) (lf 495454789460115498))) (node (node (node (lf 172037) (lf 6577340466) (lf 172037) (lf 172037)) (node (lf 56628003282983) (lf 125355600674856) (lf 56628003282983) (lf 56628003282983)) (lf 35738356260897) (lf 68725718605901)) (node (node (lf 270353) (lf 3326231) (lf 270353) (lf 270353)) (node (lf 7315234859) (lf 126458870415456) (lf 7315234859) (lf 7315234859)) (lf 98531217785703672605851654) (lf 53332690051105)) (node (node (lf 101715631349897) (lf 3162479) (lf 101715631349897) (lf 101715631349897)) (lf 4094058533) (lf 7315529805) (lf 130857454854342)) (node (node (lf 14966579355) (lf 15033491552) (lf 14966579355) (lf 14966579355)) (lf 104466155389082) (lf 6174687252) (lf 13429788191944845393964))) (node (node (node (lf 1122313) (lf 68726725247036) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 16912449590) (lf 1384489) (lf 1384489)) (lf 869299194305052832) (lf 139103322218653)) (node (node (lf 3025491222364862709779) (lf 3227943) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 15906349229) (lf 139653681234026) (lf 15906349229) (lf 15906349229)) (lf 44535120453701) (lf 1013431976714764448)) (node (node (lf 102815008792731) (lf 11275378728) (lf 102815008792731) (lf 102815008792731)) (lf 252231819058266134) (lf 5436465227) (lf 66527500509225)) (node (node (lf 123705863954589) (lf 11275477032) (lf 123705863954589) (lf 123705863954589)) (lf 8389107757) (lf 122609976533143) (lf 9298226494919463764140))) (node (node (node (lf 1286289) (lf 140203706269886) (lf 1286289) (lf 1286289)) (node (lf 6789194545579406164104) (lf 123158187999296) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624729795) (lf 52232909938719)) (node (node (lf 85772108734596) (lf 3162431) (lf 85772108734596) (lf 85772108734596)) (lf 16040468655) (lf 8560262142083443769540) (lf 59930162520133)) (node (node (lf 4093911069) (lf 15301910628) (lf 4093911069) (lf 4093911069)) (lf 3825541145) (lf 16040714443) (lf 15638012073)) (node (node (lf 6644080675) (lf 15302008932) (lf 6644080675) (lf 6644080675)) (lf 35738356244535) (lf 136903761928345) (lf 17114718439)))) (node (node (node (node (lf 1204357) (lf 15906709681) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 126454038577176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200686117039) (lf 122060556427466)) (node (node (lf 1302673) (lf 3293453) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 128657222615126) (lf 102816082649251) (lf 102816082649251)) (lf 1026932878448541828) (lf 140202699612367)) (node (node (lf 18143619768341) (lf 3277149) (lf 18143619768341) (lf 18143619768341)) (lf 12953460909) (lf 129207314768067) (lf 61029942616103)) (node (node (lf 2080595991) (lf 1105974) (lf 2080595991) (lf 2080595991)) (lf 279256166205636650) (lf 680003) (lf 1071986469458493610))) (node (node (node (lf 1220741) (lf 16913465572) (lf 1220741) (lf 1220741)) (node (lf 56628540203047) (lf 138549740404776) (lf 56628540203047) (lf 56628540203047)) (lf 292768064398032928) (lf 6510321693)) (node (node (lf 1319057) (lf 3277083) (lf 1319057) (lf 1319057)) (node (lf 4094009381) (lf 139653010145376) (lf 4094009381) (lf 4094009381)) (lf 127007083520195) (lf 53332622835744)) (node (node (lf 7969822186296669536392) (lf 3252619) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4093943829) (lf 14027432139) (lf 1071984270166769830)) (node (node (lf 8191210140627843104918) (lf 15436144742) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738222026781) (lf 1761367) (lf 15906726093))) (node (node (node (lf 79791760605864921497911300) (lf 139104060407996) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128487) (lf 117660227125306) (lf 57727649128487) (lf 57727649128487)) (lf 4765294659) (lf 1826911)) (node (node (lf 84672462880915) (lf 3244331) (lf 84672462880915) (lf 84672462880915)) (lf 4228259887) (lf 360328107062231048) (lf 6913040483)) (node (node (lf 102815008776339) (lf 12483338298) (lf 102815008776339) (lf 102815008776339)) (lf 3825655849) (lf 5302214727) (lf 16712016103)) (node (node (lf 106113677893785) (lf 12483436602) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187741) (lf 118761685827734) (lf 61030076833839))) (node (node (node (lf 1417349) (lf 3187075) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034123400) (lf 136352327729216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55530236715075) (lf 69825364418591)) (node (node (lf 47830433718291) (lf 3309887) (lf 47830433718291) (lf 47830433718291)) (lf 12819226791) (lf 8560262142083443769480) (lf 59930162274341)) (node (node (lf 6241624093) (lf 15704563818) (lf 6241624093) (lf 6241624093)) (lf 66524816023593) (lf 8781650092566125297862) (lf 61030211084387)) (node (node (lf 6644129827) (lf 15704662122) (lf 6644129827) (lf 6644129827)) (lf 35738356211743) (lf 1117012018962432152) (lf 17114718383)))) (node (node (node (node (lf 1335431) (lf 130857723297968) (lf 1335431) (lf 1335431)) (node (lf 774711505958748292) (lf 139648178307096) (lf 774711505958748292) (lf 774711505958748292)) (lf 864796144299262110) (lf 122060489179290)) (node (node (lf 1433735) (lf 3244303) (lf 1433735) (lf 1433735)) (node (lf 837765199746654370) (lf 123159932829786) (lf 837765199746654370) (lf 837765199746654370)) (lf 56629748359235) (lf 9371954918371161194702)) (node (node (lf 252215324504653832) (lf 3277151) (lf 252215324504653832) (lf 252215324504653832)) (lf 483379) (lf 1053962173263995074) (lf 61029808136231)) (node (node (lf 6375596055) (lf 12886007872) (lf 6375596055) (lf 6375596055)) (lf 105016045559979) (lf 5839151123) (lf 68726792478821))) (node (node (node (lf 73735) (lf 16711884985) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 13422362678) (lf 96218610196643) (lf 96218610196643)) (lf 106115691421857) (lf 8389369885)) (node (node (lf 1543675923) (lf 3277089) (lf 1543675923) (lf 1543675923)) (node (lf 11611234469) (lf 138553766936676) (lf 11611234469) (lf 11611234469)) (lf 118211393151171) (lf 123710025179297)) (node (node (lf 32437539397651) (lf 1089543) (lf 32437539397651) (lf 32437539397651)) (lf 32988704571412) (lf 14027432133) (lf 57731273498697)) (node (node (lf 35736342732825) (lf 16644104312) (lf 35736342732825) (lf 35736342732825)) (lf 8389107771) (lf 52232641372183) (lf 130307900350637))) (node (node (node (lf 7379454313395251101828) (lf 8523726910) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3837138962656239321096) (lf 126456320278586) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 5033746499) (lf 53332690034719)) (node (node (lf 1946329107) (lf 3211569) (lf 1946329107) (lf 1946329107)) (lf 7449468971) (lf 114912455614661) (lf 7181492323)) (node (node (lf 837756402579759250) (lf 13422862408) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953558553) (lf 7449731143) (lf 136904835915945)) (node (node (lf 7084274890716363292816) (lf 13422960712) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139101174472877) (lf 136904298930391) (lf 69826438291503))) (node (node (node (lf 1679533) (lf 3260675) (lf 1679533) (lf 1679533)) (node (lf 58827831877675) (lf 119860189937736) (lf 58827831877675) (lf 58827831877675)) (lf 5167980613) (lf 123710025195735)) (node (node (lf 30238650327059) (lf 3162439) (lf 30238650327059) (lf 30238650327059)) (lf 1450033) (lf 58829979607107) (lf 486444291670442020)) (node (node (lf 14832345243) (lf 16912523388) (lf 14832345243) (lf 14832345243)) (lf 106115288604825) (lf 12396576851988690042896) (lf 59930565173291)) (node (node (lf 11476983971) (lf 16912621692) (lf 11476983971) (lf 11476983971)) (lf 34638576148527) (lf 52233044189211) (lf 140203773485263))))) (node (node (node (node (node (lf 155655) (lf 16040960233) (lf 155655) (lf 155655)) (node (lf 55528088969251) (lf 102264782405656) (lf 55528088969251) (lf 55528088969251)) (lf 69823216672815) (lf 423388948615217178)) (node (node (lf 253959) (lf 3211529) (lf 253959) (lf 253959)) (node (lf 10994736874783114616866) (lf 136352864600136) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 112713432342723) (lf 140202833862871)) (node (node (lf 84023517546408279781031942) (lf 3162443) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106114751783085) (lf 129206509478091) (lf 128108474179749)) (node (node (lf 14832345237) (lf 1105937) (lf 14832345237) (lf 14832345237)) (lf 136352328261800) (lf 123709085556937) (lf 495455339820105770))) (node (node (node (lf 873787397950718084) (lf 811091) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239321546787) (lf 117659019165736) (lf 30239321546787) (lf 30239321546787)) (lf 1144019321196232862) (lf 6241869901)) (node (node (lf 927837191354318982) (lf 3211543) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703019) (lf 138553095848026) (lf 3288703019) (lf 3288703019)) (lf 56630687883331) (lf 9371950412022486253726)) (node (node (lf 101715094462601) (lf 3195245) (lf 101715094462601) (lf 101715094462601)) (lf 3691405331) (lf 7315497035) (lf 495452590436827174)) (node (node (lf 14966595743) (lf 14630469639) (lf 14966595743) (lf 14966595743)) (lf 104466222637210) (lf 5570600981) (lf 68726792429645))) (node (node (node (lf 1237127) (lf 8389492796) (lf 1237127) (lf 1237127)) (node (lf 1035920284480454790) (lf 15435874358) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 7121298999747529801888) (lf 139103053766861)) (node (node (lf 5570224147) (lf 3309861) (lf 5570224147) (lf 5570224147)) (node (lf 15906250925) (lf 139653412798566) (lf 15906250925) (lf 15906250925)) (lf 8486430125394151096454) (lf 123709622460577)) (node (node (lf 10404368998033204142098) (lf 10200743941) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638307581975) (lf 15906611405) (lf 66527500738633)) (node (node (lf 87046200935750735069642768) (lf 10200743953) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8389140541) (lf 423386199232135190) (lf 15906676909))) (node (node (node (lf 630813) (lf 17114710238) (lf 630813) (lf 630813)) (node (lf 97318121824393) (lf 109964048269376) (lf 97318121824393) (lf 97318121824393)) (lf 3615931174303144902723) (lf 69825498701855)) (node (node (lf 237589) (lf 3178813) (lf 237589) (lf 237589)) (lf 11879702699) (lf 128107668906181) (lf 106993846205060452603936802)) (node (node (lf 4093878299) (lf 15033171973) (lf 4093878299) (lf 4093878299)) (lf 4362543145) (lf 16040730831) (lf 136904835899561)) (node (node (lf 2617548835) (lf 15033171985) (lf 2617548835) (lf 2617548835)) (lf 1135011022429847708) (lf 136904298930377) (lf 17114718443)))) (node (node (node (node (lf 548883) (lf 16040927409) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 119856968712216) (lf 55528357437477) (lf 55528357437477)) (lf 106115691405487) (lf 122610379350171)) (node (node (lf 647199) (lf 3195149) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 123159664394326) (lf 102815948431523) (lf 102815948431523)) (lf 918844288368394372) (lf 122610245099727)) (node (node (lf 711652314142883974) (lf 3178833) (lf 711652314142883974) (lf 711652314142883974)) (lf 12953460911) (lf 120410416439491) (lf 1062977070777794724)) (node (node (lf 2214846487) (lf 11274616839) (lf 2214846487) (lf 2214846487)) (lf 33539064487963) (lf 8265082710607389065360) (lf 131407411765419))) (node (node (node (lf 303109) (lf 2072825) (lf 303109) (lf 303109)) (node (lf 56628540153895) (lf 126455112319016) (lf 56628540153895) (lf 56628540153895)) (lf 2398355985748246003744) (lf 68725718605853)) (node (node (lf 401425) (lf 3162395) (lf 401425) (lf 401425)) (node (lf 3288703013) (lf 128657893703776) (lf 3288703013) (lf 3288703013)) (lf 98531217821735768159698950) (lf 53332622934096)) (node (node (lf 6789122479188201341064) (lf 3211631) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4094058517) (lf 6241755205) (lf 130857454854310)) (node (node (lf 12819095703) (lf 15301640199) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 5503483924) (lf 13429788191944442740780))) (node (node (node (lf 40134926082057) (lf 16980484317) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 17046683702) (lf 26940786663461) (lf 26940786663461)) (lf 869299194036617376) (lf 1008927827197264028)) (node (node (lf 10134659219) (lf 3309863) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 138555109113976) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 40136939708425) (lf 1013431976714698912)) (node (node (lf 120407194837147) (lf 442373) (lf 120407194837147) (lf 120407194837147)) (lf 279253966913847318) (lf 5436465223) (lf 15638257893)) (node (node (lf 106113677910169) (lf 442385) (lf 106113677910169) (lf 106113677910169)) (lf 8389107741) (lf 122060287959238) (lf 1957999))) (node (node (node (lf 1417361) (lf 140203706269886) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034123428) (lf 125357211287616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 111063963566275) (lf 69825364451407)) (node (node (lf 1237015) (lf 3211583) (lf 1237015) (lf 1237015)) (lf 11745452199) (lf 7969930299079227113608) (lf 59930162520101)) (node (node (lf 6241394717) (lf 15435874309) (lf 6241394717) (lf 6241394717)) (lf 8120639529) (lf 14966972615) (lf 136904835670185)) (node (node (lf 2886000675) (lf 15435874321) (lf 2886000675) (lf 2886000675)) (lf 35738356244511) (lf 1117015867454570696) (lf 16040911055)))) (node (node (node (node (lf 1335429) (lf 15906513073) (lf 1335429) (lf 1335429)) (node (lf 95119098552483) (lf 128653061865496) (lf 95119098552483) (lf 95119098552483)) (lf 140200686117023) (lf 999920078253801626)) (node (node (lf 1433745) (lf 3326221) (lf 1433745) (lf 1433745)) (node (lf 129204361715875) (lf 136353804124246) (lf 129204361715875) (lf 129204361715875)) (lf 1026932878649892996) (lf 140202699612319)) (node (node (lf 18143619768329) (lf 3342685) (lf 18143619768329) (lf 18143619768329)) (lf 12953460905) (lf 981897982156300482) (lf 61029808365639)) (node (node (lf 4228112411) (lf 12482723847) (lf 4228112411) (lf 4228112411)) (lf 279256166205636634) (lf 679955) (lf 129758144315562))) (node (node (node (lf 1351813) (lf 2039929) (lf 1351813) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 139649252048936) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 292766964886405152) (lf 68725987057741)) (node (node (lf 1450129) (lf 3178785) (lf 1450129) (lf 1450129)) (node (lf 7315234853) (lf 126459138850916) (lf 7315234853) (lf 7315234853)) (lf 118211393167559) (lf 53332488618016)) (node (node (lf 7969822190145161576584) (lf 3187075) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 32989107339300) (lf 13758980293) (lf 130857387475110)) (node (node (lf 1318945) (lf 15704342535) (lf 1318945) (lf 1318945)) (lf 68723839311931) (lf 52232641470535) (lf 15906726061))) (node (node (node (lf 110512261243017) (lf 2089087) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786647049) (lf 119859250413626) (lf 26940786647049) (lf 26940786647049)) (lf 5033730115) (lf 53332690034775)) (node (node (lf 1220629) (lf 3260715) (lf 1220629) (lf 1220629)) (lf 7449485359) (lf 468414498119122952) (lf 7181475939)) (node (node (lf 120407194820755) (lf 12885426181) (lf 120407194820755) (lf 120407194820755)) (lf 3825655833) (lf 6375989323) (lf 15638257865)) (node (node (lf 123705863938201) (lf 12885426193) (lf 123705863938201) (lf 123705863938201)) (lf 139101174472891) (lf 999917878962077846) (lf 69826438324303))) (node (node (node (lf 1679493) (lf 3195139) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034107016) (lf 138551351017536) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5167947843) (lf 105784551419033653416149022)) (node (node (lf 30238650343447) (lf 3350935) (lf 30238650343447) (lf 30238650343447)) (lf 16040452263) (lf 8560262142083443753096) (lf 486445941139456068)) (node (node (lf 10805813403) (lf 16643981317) (lf 10805813403) (lf 10805813403)) (lf 66524816023577) (lf 1712209) (lf 61030211084363)) (node (node (lf 3615787041520735256611) (lf 16643981329) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 69823350956087) (lf 1117015867454455960) (lf 140203773485287)))) (node (node (node (node (lf 1597575) (lf 1071986469257216176) (lf 1597575) (lf 1597575)) (node (lf 1026913085091496068) (lf 11274731560) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1144019871287689390) (lf 1810525)) (node (node (lf 1695879) (lf 3260687) (lf 1695879) (lf 1695879)) (node (lf 1053937981860438178) (lf 125358956118106) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 47834058006599) (lf 8265145767599913156766)) (node (node (lf 252219172996694024) (lf 3318163) (lf 252219172996694024) (lf 252219172996694024)) (lf 417827) (lf 1053962173398212802) (lf 495453140528414790)) (node (node (lf 6375858207) (lf 13422362631) (lf 6375858207) (lf 6375858207)) (lf 105016045559963) (lf 6107586627) (lf 59930565189709))) (node (node (node (lf 188423) (lf 136904768684216) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 14362001462) (lf 127004935774371) (lf 127004935774371)) (lf 106115691389105) (lf 105181121531399715726917660)) (node (node (lf 1812111379) (lf 3293473) (lf 1812111379) (lf 1812111379)) (node (lf 12684992683) (lf 139653278580836) (lf 12684992683) (lf 12684992683)) (lf 127007486173379) (lf 123710025113761)) (node (node (lf 50031738724379) (lf 1106053) (lf 50031738724379) (lf 50031738724379)) (lf 32989107224596) (lf 14832771277) (lf 57731273498665)) (node (node (lf 53328528777241) (lf 16912449543) (lf 53328528777241) (lf 53328528777241)) (lf 68723570860077) (lf 51682885648454) (lf 139104127639757))) (node (node (node (lf 237585) (lf 8523595838) (lf 237585) (lf 237585)) (node (lf 3837174991453258285064) (lf 128655343566906) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 5570617411) (lf 53332690001999)) (node (node (lf 172051) (lf 3260721) (lf 172051) (lf 172051)) (lf 4228243495) (lf 128106595147973) (lf 6913024067)) (node (node (lf 981871590655615122) (lf 14362001413) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524816023607) (lf 7449862223) (lf 128108608430249)) (node (node (lf 8264866511433774596240) (lf 14362001425) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139101174472861) (lf 123709622509721) (lf 13503516619794991923246))) (node (node (node (lf 918828892453732484) (lf 3293443) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827026554915) (lf 123158724870216) (lf 58827026554915) (lf 58827026554915)) (lf 55530505183301) (lf 123710025195727)) (node (node (lf 47832446984211) (lf 3211591) (lf 47832446984211) (lf 47832446984211)) (lf 35737416622121) (lf 12175256455500821782594) (lf 486445941139210276)) (node (node (lf 10805813397) (lf 17046683653) (lf 10805813397) (lf 10805813397)) (lf 136902151184553) (lf 12396644407632502292496) (lf 59930564976683)) (node (node (lf 93469629776035) (lf 17046683665) (lf 93469629776035) (lf 93469629776035)) (lf 34638576148511) (lf 51133398278171) (lf 140203773485231))))) (node (node (node (node (node (lf 286727) (lf 16040960209) (lf 286727) (lf 286727)) (node (lf 3020202019) (lf 105563317338136) (lf 3020202019) (lf 3020202019)) (lf 69823216672799) (lf 414381199000682522)) (node (node (lf 385031) (lf 3227913) (lf 385031) (lf 385031)) (node (lf 10994736881380318609451) (lf 138551887888456) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 125907571876035) (lf 123710025162911)) (node (node (lf 118207768879251) (lf 3195211) (lf 118207768879251) (lf 118207768879251)) (lf 11879702701) (lf 120410282221763) (lf 15906676933)) (node (node (lf 14832607389) (lf 1187975) (lf 14832607389) (lf 14832607389)) (lf 136352328261784) (lf 14027432137) (lf 495455339819909162))) (node (node (node (lf 1089541) (lf 811059) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 119858042454056) (lf 56627600613411) (lf 56627600613411)) (lf 1581121) (lf 8389369947)) (node (node (lf 1187857) (lf 3227927) (lf 1187857) (lf 1187857)) (node (lf 3020251173) (lf 139652607492186) (lf 3020251173) (lf 3020251173)) (lf 56630687948871) (lf 1843297)) (node (node (lf 119309428007063) (lf 3309933) (lf 119309428007063) (lf 119309428007063)) (lf 3959840803) (lf 5436448837) (lf 131407277777095)) (node (node (lf 10671579287) (lf 14630838362) (lf 10671579287) (lf 10671579287)) (lf 855787295844155546) (lf 6241689621) (lf 68726792429613))) (node (node (node (lf 1368199) (lf 8389361724) (lf 1368199) (lf 1368199)) (node (lf 1035923583082487942) (lf 15704342582) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 869299194305118384) (lf 139103053766813)) (node (node (lf 3422773267) (lf 3162407) (lf 3422773267) (lf 3422773267)) (node (lf 12684992677) (lf 136355146301546) (lf 12684992677) (lf 12684992677)) (lf 8486466157489704943750) (lf 1013431976714764496)) (node (node (lf 10404369013426501156891) (lf 10201636888) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 279253966913945638) (lf 8707854109071898132676) (lf 66527500738601)) (node (node (lf 87046201075363972919820304) (lf 10201735192) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 68723839311917) (lf 122610110881991) (lf 16980484301))) (node (node (node (lf 630829) (lf 17114710206) (lf 630829) (lf 630829)) (node (lf 101716705222821) (lf 117660629778496) (lf 101716705222821) (lf 101716705222821)) (lf 13356277955) (lf 52232909938767)) (node (node (lf 86321931657363) (lf 3277117) (lf 86321931657363) (lf 86321931657363)) (lf 11879702695) (lf 128106595131529) (lf 1876069)) (node (node (lf 6241361947) (lf 15033475168) (lf 6241361947) (lf 6241361947)) (lf 4362543129) (lf 13893198023) (lf 16712016073)) (node (node (lf 2885984291) (lf 15033573472) (lf 2885984291) (lf 2885984291)) (lf 1135012671898615964) (lf 123709622395033) (lf 16040943823)))) (node (node (node (node (lf 548899) (lf 16040730801) (lf 548899) (lf 548899)) (node (lf 6778331173) (lf 123155503644696) (lf 6778331173) (lf 6778331173)) (lf 106115691405471) (lf 121510733373595)) (node (node (lf 647215) (lf 3244301) (lf 647215) (lf 647215)) (node (lf 129204227498147) (lf 125358687682646) (lf 129204227498147) (lf 129204227498147)) (lf 8412634141899923931268) (lf 140202699612375)) (node (node (lf 963857191810515078) (lf 3211601) (lf 963857191810515078) (lf 963857191810515078)) (lf 106114751766697) (lf 129206509461699) (lf 1892455)) (node (node (lf 4228128799) (lf 11275395112) (lf 4228128799) (lf 4228128799)) (lf 34638576115755) (lf 712787) (lf 130857723322570))) (node (node (node (lf 565253) (lf 2040037) (lf 565253) (lf 565253)) (node (lf 30239724199971) (lf 128654135607336) (lf 30239724199971) (lf 30239724199971)) (lf 292768064666533936) (lf 6510321741)) (node (node (lf 663569) (lf 3195163) (lf 663569) (lf 663569)) (node (lf 4094042157) (lf 136354475212896) (lf 4094042157) (lf 4094042157)) (lf 113812943986883) (lf 53332622934048)) (node (node (lf 7969714099905612644488) (lf 3285391) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3422855189) (lf 7315497029) (lf 1071984270166769830)) (node (node (lf 14966579351) (lf 15301927012) (lf 14966579351) (lf 14966579351)) (lf 4362575931) (lf 50583038361620) (lf 15906726117))) (node (node (node (lf 79790579942186610048679940) (lf 16980484285) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 105565599039546) (lf 22542605918217) (lf 22542605918217)) (lf 869298094524989600) (lf 1135028616763637916)) (node (node (lf 10403094675) (lf 3162411) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 139654620758136) (lf 1433647) (lf 1433647)) (lf 44535120437257) (lf 1013431976446263456)) (node (node (lf 102814874558611) (lf 1089590) (lf 102814874558611) (lf 102814874558611)) (lf 1515577) (lf 6376005711) (lf 128108608659657)) (node (node (lf 123705863954585) (lf 1187894) (lf 123705863954585) (lf 123705863954585)) (lf 95509714830349899919622172) (lf 999917878962077846) (lf 69826438324327))) (node (node (node (lf 1679505) (lf 140203706269886) (lf 1679505) (lf 1679505)) (node (lf 8560081976655523119240) (lf 126456722931776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1613893) (lf 69825364451359)) (node (node (lf 17044108140563) (lf 3244351) (lf 17044108140563) (lf 17044108140563)) (lf 12819226795) (lf 8560226109437932765320) (lf 55531981545509)) (node (node (lf 4093878293) (lf 15436128358) (lf 4093878293) (lf 4093878293)) (lf 8120639513) (lf 16040714439) (lf 9150634525732254580904)) (node (node (lf 3422871587) (lf 15436226662) (lf 3422871587) (lf 3422871587)) (lf 69823350956091) (lf 1008925627905540248) (lf 16040911023)))) (node (node (node (node (lf 1597573) (lf 15638077617) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 136349643374616) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866543) (lf 122060556427418)) (node (node (lf 1695889) (lf 3162383) (lf 1695889) (lf 1695889)) (node (lf 129205167055019) (lf 138552827412566) (lf 129205167055019) (lf 129205167055019)) (lf 1630279) (lf 140202699579599)) (node (node (lf 18143619751945) (lf 3162463) (lf 18143619751945) (lf 18143619751945)) (lf 7084346957107568115856) (lf 1053955576194228418) (lf 61029808365607)) (node (node (lf 6375596059) (lf 12483354682) (lf 6375596059) (lf 6375596059)) (lf 270248416591036442) (lf 6107619411) (lf 130857655943338))) (node (node (node (lf 1613957) (lf 16712016089) (lf 1613957) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 12482723894) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691421881) (lf 68725987057693)) (node (node (lf 1712273) (lf 3211553) (lf 1712273) (lf 1712273)) (node (lf 7315365933) (lf 128658162139236) (lf 7315365933) (lf 7315365933)) (lf 127007486189767) (lf 123710025212121)) (node (node (lf 7969822190145161560200) (lf 3219847) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 32989107339284) (lf 14832738507) (lf 1908841)) (node (node (lf 53328528793625) (lf 15704580202) (lf 53328528793625) (lf 53328528793625)) (lf 4094124077) (lf 52232641470487) (lf 139104127639781))) (node (node (node (lf 6198790635083801870468) (lf 69826438225983) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 2066251531580122365960) (lf 123157785346106) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 5570601027) (lf 53332690034767)) (node (node (lf 1677893651) (lf 3309867) (lf 1677893651) (lf 1677893651)) (lf 3154468903) (lf 468418346611163144) (lf 6778806339)) (node (node (lf 120409073901723) (lf 12885991488) (lf 120409073901723) (lf 120409073901723)) (lf 8120639543) (lf 7449731147) (lf 15638257833)) (node (node (lf 123708011454621) (lf 12886089792) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021037) (lf 122060220711062) (lf 69826438324271))) (node (node (node (lf 1417373) (lf 3219847) (lf 1417373) (lf 1417373)) (node (lf 1400875) (lf 139650862661696) (lf 1400875) (lf 1400875)) (lf 55530505150531) (lf 105785658228184424664121374)) (node (node (lf 47830836387863) (lf 3178821) (lf 47830836387863) (lf 47830836387863)) (lf 16040583343) (lf 1663051) (lf 486445941139456036)) (node (node (lf 10537361557) (lf 16644087928) (lf 10537361557) (lf 10537361557)) (lf 66524279021593) (lf 53331750412361) (lf 61030211084331)) (node (node (lf 11208532131) (lf 16644186232) (lf 11208532131) (lf 11208532131)) (lf 69823350956079) (lf 1794139) (lf 131407411994831)))) (node (node (node (node (lf 1335443) (lf 130857723101360) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 102265856147496) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1144019871287689374) (lf 6510321755)) (node (node (lf 1433759) (lf 3293455) (lf 1433759) (lf 1433759)) (node (lf 1053944579064430763) (lf 126458467762266) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56630151028807) (lf 9371954918371161194654)) (node (node (lf 252219172996677640) (lf 3342687) (lf 252219172996677640) (lf 252219172996677640)) (lf 417811) (lf 1679437) (lf 495453140528414758)) (node (node (lf 10805829787) (lf 13422878792) (lf 10805829787) (lf 10805829787)) (lf 103916399583387) (lf 6107586579) (lf 59930565189677))) (node (node (node (lf 319495) (lf 2072701) (lf 319495) (lf 319495)) (node (lf 127005338443943) (lf 14630469686) (lf 127005338443943) (lf 127005338443943)) (lf 106115691323553) (lf 123709890977997)) (node (node (lf 3422724115) (lf 3178789) (lf 3422724115) (lf 3422724115)) (node (lf 15906218155) (lf 128658296356966) (lf 15906218155) (lf 15906218155)) (lf 127008023044291) (lf 123709890961617)) (node (node (lf 50031738740763) (lf 1187845) (lf 50031738740763) (lf 50031738740763)) (lf 34638307680295) (lf 15906513101) (lf 66527500755017)) (node (node (lf 53330676293661) (lf 16912539772) (lf 53330676293661) (lf 53330676293661)) (lf 68723570860061) (lf 51682885648406) (lf 139104127639725))) (node (node (node (lf 368657) (lf 69826371108926) (lf 368657) (lf 368657)) (node (lf 3837174995301750325256) (lf 136351925076026) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 6644359235) (lf 69825498701911)) (node (node (lf 1946361877) (lf 3309873) (lf 1946361877) (lf 1946361877)) (lf 7449468967) (lf 119311039013063) (lf 6913024035)) (node (node (lf 1286173) (lf 14362386518) (lf 1286173) (lf 1286173)) (lf 31339772715033) (lf 14027448523) (lf 16712016101)) (node (node (lf 8265006124671624773776) (lf 14362484822) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 864795044787617948) (lf 136903762043081) (lf 13503584176538449985582))) (node (node (node (lf 253969) (lf 3326211) (lf 253969) (lf 253969)) (node (lf 58827831894059) (lf 125357748158536) (lf 58827831894059) (lf 58827831894059)) (lf 6778593349) (lf 140202833862875)) (node (node (lf 47832447049751) (lf 3227975) (lf 47832447049751) (lf 47832447049751)) (lf 35737416605737) (lf 12175328513094859710530) (lf 15906709733)) (node (node (lf 12684894365) (lf 17046741118) (lf 12684894365) (lf 12684894365)) (lf 136902151184537) (lf 14027448525) (lf 61030076801099)) (node (node (lf 1351717) (lf 17046839422) (lf 1351717) (lf 1351717)) (lf 69823216705591) (lf 52232909905947) (lf 140203773452495))))))
set_option maxRecDepth 524288 in
private def p2268766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x319662289da98c7104443289d306362cbc41589e30b1e1a3c4ef4c5787d21b544fb80b50166216c4ff841113a6273c18d882b0b1e277c597844f13c61a3c4328357069203b42eb849718ae316e36a80b7016a1e6441187eb0e6e1c744f74c5793ee273c36a89d306362cbc4f1882b0b1e277c05a80b101261e0c62284f713b617844e380e306aa0d1c19c822303fe0e2413784e1180930be61789e713e627ec3188c5b18ad31861d6884698bf0eec4234c5d816a02cc2254c5b93ce24fc05a80b3014e210c4238c370f321e843d183ad079a0eec4eb806913a6222c439889718b627fc208844a98b702dc05a8c5b0f9a1f3c40e874d13dd316e4c180a710b621640ce86630122316620289ce98af27ec4f989eb0f3630bc62ac9e718a718c44214c458e8a30aa61dc31f15e130be6178c45016e02cc3668653187627fc39b80b7016a2084628c7cd10b130ee6178c45016e02cc36689fb0cfe278c3138c3a95e321cc5784c4f87d20eb42254c2f988a02dc05986cd0ca627cc4fd80b500de01b4617862713c619fc4ff88590f9a207c41086ff0f9530be3298c2f13be19ec2ee89e3138e31362c88c3e985f02dc05a858f1882271c2f389db185e27ac421879910461d34625c9ef189312842de4c478f36210a622c9fb00de01ac30e8651186a276c2ec85e713be310e4e38c418b1e30fe07185aa987727ec05b80b5187530f63cc8822986b02dc05a8c3518771cdc4118c398f32210a61ac843016e02d43cc8c35104530de1e28846986b27cc05b80b5185e27ac3a686ff0ec627bc40f89cb0db630ce3e6871f045a273a618c0e3066d30be36a8c2d8f3630ae23f86f4985302443ee889f123a24c2613c27b0502180c300813d028213ec27c8aea920b24d448243e388d214d424943e187c601dc1f04c258da61b5456087e3158d2eee2c48bba96bf0f745af4c2384821cc2610c7ef04821cb260fc1d70c961b2a5f6c4c117d930762a2807d0c961f2a60dc5410919306601184bf0e561cc43f78242982f2aa42ed8a8e982b305453e85db14f130562ef85e51519304e2a0849298231fbc4104c0f816602dc4ef89e70bb61b3a606c06d00de02dc3e5882298170dac026811e9813301c54087491459301e39d873d1445301630d86130bae0344323815a9807174426f85d6980306840d6844a95ff191c57f4bff8ad6157c410486d88261fcc4364bfd83b204d25fdc5e70d9d2fe625b872a97ef1d543964bf58ca62f625f9c315088d2d465a8895097e32dc44a68b7386ae2dca5f7c82305d620625f6c7ed0e552fae111834697d30ffc5d94be792e21e6c4b44be587ea216a5ebc2230e592dc64ba8b7117ae0d3c41e882d12f22f3c4a285e916f225925f1cb8312b92f863f2886497bf197c5ec4bdd805a00ac19e4bdb878a2d625ecc3f510b92f5e39b87530ebe2f564b68b5d12d123c60488409113a24bc4784bd389421c725d1c54f1745245e49a891696f300bc0158b789143247c440c091110222825e8c3bb07292f3e5b8835512992f3641485ac96e300b40158b7112992f2e3ec88589793125c2eb4bc782b20eaa5e2c7c300f92f0e329885c97831ebc40e4bbf8972174a5dec7c710452eee3e18822973b1f1c5ce4bb98da620aa5dbc6d30e392ed636987209767197c42e4bb18d2e2ebe3ff8864975b12e43954bab8fb6216a5d4c2f301492e9e33687d510c12e9633186b31747154442c4ba18bb217425cfc67b0ba12e763e4807c973712e42ea4b99875a0e925cbc7cf0e4922b649a88ac972b06c42114b938bb617425c8c85d0aba216a5c7c68510d12e36048814511322e2e49b88ae971316f42ad8858970f19a442e4b85862a11325c1c02f00562e062c785ac96ff0ed44234b7d8d1a2dee288861a96f318c42d84b778fd6219a5bac31b06712dce016802b16e30c6419c4b6f8cb221725b6c6910bad2dae18a844e96d30ebc1c94b678a26186a5b2c37d062a09ca5b1c7eb10c92d863e0882296bf0f6c03e4b5d8da600bc01686f896b71a3c2eb4b598c46211a5abc49f0e39232e49988ca96ab1d545a9c7eb0e652d4618d8b4f805a00ac19c4b4d894e16f45a5c55d0e392d2624b85bc968f12e43984b45805a00a41304b43926623fa5a0c6db10552cfe2cb8667094e16f259ec5910b592cee3f58820967300bc01484d50a9a136246ac92f11a92cde18d83bb06692cd618c835306712cce23f86f896631b4c37b4b2f8b2220aa596c4550a4213f42418905126a23da592c56f16492cae14c879696531b543cd8782964f1e6c5704b2585ee0292591c6d50f152c862b58612963f0a241d34b1d8fe2219258dc0ff01fa2c5a58cc0e3141d2c5e118823315b32b640084b1582960e92589c4190d3221ba588c1590c2d2c3e20783a4961b03e41a44b0b88fe16a2584c22d068d2c1e2a2878e960b218c1d24b038fca219a580c87500212ba6008821115d12bfe322807c95fb105c1d54afb8f221e5c165853900f92be60ff81fc95ef226457ac06910ee2232579c87301ba2bc6438801095df144c3ca4aed81ca2bae0088ae980d221c449a888a95cf225c49a890c8f7f1efc3de807c95cb1a4c3094ae387fe216a570c3c510892b7e25c85cc95bb11fc53e44af895e14342364adb8742185a56cc09110ea24dc44c4ad79132024256ac4690f1d2b4e1ab83691471) (q (ReplayFast.packedGroup 6 0x275c1ea8445024e349a696c0e30b6134ae01084bf021a175a694c7cd0f21349e0498987021a349606883a487231adc05b80b300d601bc1c886cf0c99348e10783389a4302dc05a87cd0f9e207c3d889f299bf02dc05a8095012e33d466f8822995302d40598ca89a3f02dc05a87990f3620743f189f29a3b08f43964d0f8f9a216a66cc59718910e464f1806b00de1874687839113be176432789db0b223362689c3ef10b50e461c889f700de01ac416864e8723278c68786b700d601bc30e83910cd2199c33589ff1a26193a68dc7611045346636a86f69a2f0d143914d139a26219268ac34916360d1a689cd130bce22bc4ed489b91360242689c7cd106a165c2d98983016e02c4053893f138e17cc66b87eb19fe27bc65f85a9165e1c7438f80d908de114c24b81ef002213bc43c876b1266272c44d822b0121312e25085c0915f1f343f58cff13de1cfc5e9439193c6165c4c180a70c3a312c4ff86010c06216442e85bd0b7e0b842ad819908b603040488899126e22bc4838cbf0b52058c290814309fe0e443bf882a99b316a423f8ce09897343c4f185970d6e187465f8cd90bce312c4ed4d118dc620aa687c06b00de1932625c8650fd6312a66bc0b7016a1cdc66b4d0d8ec6272a685c02102b232e2684c4ed13b5341e07683489a0b1e3428b4d038b2e332a680c9f30fca207a67fc7eb0fca27bc36d89f299fb210c3e68799103d32763698c9c99f70fa442e4cf78db61c7266ac31906692d8621586ae90e7083c59846b780de01ac35b88730d0a1a3c326487399aa194c4ff8b6113ce33dc4394cf9841e1be267bc0b5016e1ec4445cc51103d21ce4f989ff0c3a260c49f80a710b221743e682e10faa1f3c4f78cf313ee1abc0c78091112e21cc4458cf50e6e1d343aa89eb13b61b5464b847f166631142d882b502d201a267ac0b7016a2082679c0b7016a33c63a9882099df1e6437a4ced81c60ce2675c22d0e3d33a618c882a99cf083c19a4b618d6e19ec4f1859119aa194c30e80b7016a273c18c8601105613dc67189ef19ce27cc36a89eb0e9a2d82673ccd50f6233963f1878e99c71b4c670c83113d5337e3d8880299ab1adc037806b0ca219ec32746b7812e024c66a86b70d453356037806b19aa194433f864e99ab335466eccc9185d333e2c78c488d6f277c30e80b301621adc6678cbf19b703540978cd981c6271a66bc82110461fac3e089ef0e7227aa66ac9df199e334e30e8c43016602c409780d5197d33460e086ae999f194c07689df199b163c2df4ccb81f216fa664c0b7016a1f943d8881e998f1f3440e4cc58b1e16a2661c7cd0e3933063e68864997f163c2d54cbd836e1aca65dc363139d32e628b861a996f0fbc5b74cb5816a02c439b874704ea272a659c5170c3132c63e7871c995f197c42c4cad86420d22655c4a10e4132a61f483ff08960f544e94ca78f9e1c7a652c47d0de9328e239849909a932862cc8af0993f1e6c4224c9d845a1c8264dc6331933164c2ca8aea992f1b543ce84810de930f605b80b5187932564c1893f014e03640708aea99270c844154c91869e323e18c834a991b00444648b01926e21d243bc87708f22c0257bcaf70121322e24b85c0991303e42e04c8785660ab421a4c8386320d22640c78b0f0a149427e4c7b8f9e2f92637c1b907e610ca636c357139d319606f83369703038c5c04c57875e10c2619c983127e029c07880f5162d30be4f98c2f105a20c44fb89eb18ae275c6368c6f13de30cc63289ca98671ce436a80b7016a083c59887991866207a639c36906360ebc19a4c65985e20b44fb883113d627cc36a80b7016a31cc3e6881f10421e643b58c6498e731ec4ff8c2f105a27dc62b89d7106227ac6368c6f13de1ce44f986d5016a02c438f871d0446125c64081ff04de09ac6418c8718e63212643c0b5044602c44f98c2f106227ac62b89d718da31bc4f7882d13ee1ce424b8c8103fe09bc2eb89df094232163b589da9907049c1c34c818daa02dc05886f9166611bc4ed876b09dd31fe3e6886698fb20144294c7b985e315c4eb8c6d18de27bc4f987cf18f3216c1fa89ce98df27cc6378737167627fc41889eb0daa02dc05a882310421e643e6878510b609dc1f483ef18ed2cee05b80b5167531be41889eb105a27dc1b489f3016a02c463781ff041e31c44e58c790eae09ba63cc09500da088c11e829d139e0d1c1f483eb18ef0e8c4e94c6f8daa02dc05a86f70f3231ba63ac58f0cbe16f2637cc67104531b6617882d13ee20c44f58c5713ae0da41d6884f18de27cc4c1893f014e273c18c8c6c98e711fc25089df0d1e1a144f189e70b22187c2d44c718632273a631c75d0e55315e617883113d620b44fb89f3130624fc05b80b5014e025c04a8c57075a214442783d513a60c6c6378c6318da0db44e58823103e1d5c4014c6d8daa20ac19b83350b2a164c2d280e50412084400886f510e21e744398c6b911601a2631c6d518d6318c4334c6b863602d40598c6b07d231b2637c0b7016a1cdc4114c6b86361b5405a80b3072a04e46358c6d889a0d3c19b833501c6083c4e3837b139531ae4318617165e278a62bc9f318ae30ba634c6530d99319e39b87550eae276c4e58c5d841e2cca62bcc5d106227ac41689f718ae1f3436a80b7016a318c4ff87cf13de207c41087990eaa) (ReplayFast.packedGroup 6 0x40e01e8102860702b41814301815a0c020e1c0ab0385071e05581c6838b02ac0e24213805a084a082c03d0209040601e8100846f00fc11b4235807e08d211cc03f047112a602084a8895b010425644ab808212aa241c02f09052cb60178b2c80a300a4028404f8052013a2bec0af0af915ee057857a80a700a40294d9f8576367a6abc0b71aad2f063a68bc0983700dc60d4c13806e304a263c049098d130e02484c2898b01242624491806e124202dc04300b5163605b858c81d300cc0744317816a0c5a0edc0b303b5015e021805683c302cc0f04059808601620eec0b303b92c960248b24821b01140864247808e091a121c0470485043e022810e891b00dc24640eb806603aa110c0350441077e05981de848b011c1224249808e0922249c0370925123e01b848e892b00dc24a421f806a087a10ec0350439086e01a821a9b0302cc6c040cf8066033a495c53512550f8e01b83e29917176c2e648bf81f20d341a482231052322c39948718da61b7436f8011042621c449a88be9bff07041b384309bfb061c3288dfb80f60f9a6fcc055026937de26087349beb1b3436381d90be537ce2508db49be3074c2274def8ae2158c4104ded903615944114deb8a221fdc3c74de986aa2c326f3c4b90bb213aa6f2c4b90bad378e202885a9bc3015409b4ddf82ae0e926e0c3a704ee1e1244cc175089122366e287d50122226449b888d1b821e8c3d080689bbb067c1d24ddb83560e926ecc5890d99375e3d987b500f9375614883a2912f225c0484dd3857e0a726e8c67f10d1373e32988689b9b12846ba4cf7894233da6e5c7cd0ca621aa6e4c1b50d69371e15a83349b8b18dc6e1c3cd108d37064228843079a0f2c31a80689b7f0b8416f83469b7b101c6ddc66510b936e606f83cd066d36de0b88336912701a448e88929b6b19a46d9c5970b7936c641286f48d8b1b14411453f903614fc4104daf834a11326d6c1d708952c0658080109b571c8c076849710b2194c2eb4da985a60b441a34da7852e0e8a6c7c1ff1b1d36961d683a29b470eb46d0c0d5066d05de3b685eb1079033e067817701d1367e0fc821e9b3b07ec1d14d9b892e1caa6ccc0550bd604d26cbc61d0d5d36563e6886e9b27088c1a54d9184621b7c38f4d8f8f321c326c6c76d0bbe20f26c5c7cf10b12b9e2bd8ae70121362632c88589b0f0a641d14d858962174a6c1c65310b136060cf817503b935fe0e88157036535d66ba871c9afb0eb44224d7b8eda20f26bcc7af0f6220ca6bbc623108535d641285c09ae7162c4104d7187560e8c0bc8afa978b1f145e248fb926a23ea6b7c32107fe0e526b6cae310b6107e1f78a38883b107c04f841c9ad712842e14d6981f2170a693c6371a4e211a6b3c4071acb19cc42e4d63898615842b7881c9ac31924325807c9abf1974359854d0b79357603c807b07bd356e39c87209ab329741da8a709aaf14fc2c64d558da630aa6a9c3591aa30c846a7c3eb068d353623f8a7a9753011c5d44d4b8fe6105c4334d4986161fcc4104d478b222c2a6a2c31b063228da6a1c69910d135064dd80a49a7b06b42eb4d318da61b5455f4897926a225a495c4690a2d23fe4f7827913f627ac393861d0b1e16a423f89db10861d5468f4875926a24aa13cc9eb04f234c41c8864113de1c9c2c785b3016e02c430e85a910ea11bc23f85f113b61d5427a487593de1c9c1c8858f0c82279c30e85a908de120423f84790b5621d432f8d3d13fd21d606a89db022227bc4c180b7016602c4053893f0b7a16fc35686af092e03b405d854d031a05a4277812d09561d741a788fd11fe272c49b8933111a21d445c80690022070c10583c1063a0cd269ec6b716c509e639383910b1e16cc698864113ce27dc4f58983014e24fc30e87390da634f42f8811104f216a423c85ab0e3a2d3439085c10b7a0b7c58d80bb0cc232a60488101113a24bc45442798e4e125c1c88d310b66190430e89f713ce34f42f689eb0b1e02dc0588ca913ae16a4237848109de16ac13c8cdd13fd09e64f584a5094e197c2df86ad0d5e02ec0dc81bf09921b4c4c180a7127e1dac2bd89cb121a243c49a893710e2225c4468011012201a41138209063a09e40fa4ca99a621c9c30e89f71a7a1c3c66e8ca9139d34fe18d83349a7b27ac36987390b1e260c053893f0b5211bc23c8d09169a1c842e08b1b139d342605b80b1092e12846844d318e4e1adc035806f0c3a20b432880b701661b3c2f48c42978302dc05a87e31781303e3fa88648e4f1c9c4fb882d181d338e1078b34981f1c9c4fb86b71a621a9c6074c358da61cf467c472793be1c9c61a89ff13f602dc05a80b30c3a210c4238799075a207c3e6885b07d2112c6714d3b816e02d43cc881f10461f8c3a689f30f3627aa69cc3e91a0d349e0b586ae9a431b6c3e78cea99c730dc4eb4ca993fe32a4671472793be30d44ff89cf0d6e1c9c2e685d701da349c66f4ce393de27fc690885a99bf0c641ab83488e4f30d44ff84970e4e27bc6908cdf0e6e338c38e4727816e02d4426881f0e4e208a69bc3e910b530d635b8c351992335c5b1886513de1f3467f871d092e30bc2e64d35892e34ce07685d6986b27ec69886b7016e02cc30e86cf10ca17643f28c3513b534c6035806f0ca134be01080d11971349e1f489cf016a02cc1ff83f513a6))) (q (q (ReplayFast.packedGroup 6 0x3b2602684d89d3b083c36988730fb63a7273ec6d50fae39f2763c20f1a7d3b1610786fc971b0b6c5c64ec18ad224aa730c90d0af500260048ab11cc23b045574ec38f9a360a760ca2915363b044188aa89d830db42c889e512ca26a418d820f10563ad419c86d70db2039406e8af118d63afe3128e509d7b12e43aa8ebb8fc61caa730c0091cc1393623785ac801300244be89c113fa28d45688aa70b2220b4567836d1c52391e4188abc9c53083c72a40099c8e38a400486591c993ae64188a9c9d6f18cc3178af49d6b0db4745c31b1d15002672380091c9b393454e8e6f90622a92726c36d106a0c6c10787471cde240619c877f904a169437c400990ba0fbc20084031ce6216418d85910c3e3ab4726882b0c0216a42d586af001202243bf852101ca2402714ce29154a19647048a4a9d6720bc55d4e299c5219647574eb18406082c64c4eaf905a2a8a714c38b105a38a2756c61f18993aae2c9859515e13aa63178e8c9d4f1d245994e47863628cc5138e471d4b20c45154e478cb2217420084030b2226344a489c91c8d3a8e0718a009d43167c43c4e9f87de217274ec6f915ae14bc57a4e9b8f5601a44944e9993da26c457b4e978e9629fa74ac6e11d2716744154e9183861ad2747c22b044e2b62310c6211d1b15e43564e8b876e3a26105833491ef23ec47b4e878aea1ab2613cc2707253a1617e8af69d070ffc1a44e818ade130a73fc5610b1939f637b8ad70f3a2bd273dc6d5105539e60a08aea9cef14c46354e758ab630a2498c9310fb939ce05780ab0d6539a63018e690c0139c65548a8f0caa2a724f1c9e3003a006400d891c9cdf25844d289e1144e2a8c107836d1ca939b6241801111f1399622f854d0b5616a406e84cb0a4e3992735c31b1055392672481429cd316f42df8e5b032620ac0a1831d10f222c20b0c18d018205840a14e6788f212aa72dc6d30db2396a732c48311ee23ec57886df0955398e453889a9cc320b45584e598db21b5c36980410b5232fc23f80dd1cb1397e0e18e5d90fe22ea480c1c309fe240445d4e5b8082154c72cc4ab0022240a72bc82d152d395618d882b067234fc36b86d901ca03741db8af118d6394e3178e51890216a2727c61f197d39362c8861f0d5a1abc5d188911176070c0b086029c970eb469f4e4997162b5a723c61f105616ac30186010dae1b6435680bd0a962b62722c6af174a18bc57b4e4386d20db45104e4186da0d5c50e4e3f875e268a71ece3d1c7e2a6c3348a8c9c7f196432f8a8a9c7b2acc54c8655154d38ee19083469c73158c2b684f29c6f0fac1da842e9c6b0a646b84e33948e1e6c5214e3186ee01341304e2f957a1d1c51a4e2d85e20bd40fe4e2b84821cd2714ca4914be38245674e279bae1e3a712c0a30ad21e5c4cf829a9c471d543954e21809201142e94e1f8ada131a653c6db194d384620f8e109c3b0fbc1ff8a38883f2174704841e9c2f385c70dcacb0f362af270cc1ab02b5385e5658e0d157938566988e138f361bd2708ca4f17b228da707c939125e383636a86f49c17027c3504e0987fe2172703ca5b148a0c841ff8392993b2af451a8ac5193a293234fc09f0d451a6e34f80a10d35381604e80990d45380e0d7810e80b702c402d4d9f9b3e28741ad8a009b3f0dc41ac8a029387283407c8a3e937f0ae43c849bb923a188c4c349b780f2056a4d9c049008e1cd24d7c6d3045a26ae41587210b7316e41a5499b83f2266a4d3c20f166d268e18d836519cd267e3c782bf0f2d266e15d821a932f083459849938e722d72012c95f0049263e4ab89969317253c4c9497b92f6263a4c3c967131526164bb898692c725fc4c2493992e624e249bc95b126d24d64a38934926725bc499492f92d624ba492c94b124924864a98920923b258c48e40a592860292484c9431211241e4a08906808700c40214039927600e247ac02711e924f601a8d9e80b700c402d40578062015a02cc03100b101460548050809f02a402740538152014a028c03b00a1013e01d804e80a700ec02940a5927a029200ec01d0149006e00d80a4803300640524025934600924cbc99b0049264e4c98024931f26fc012498b935600924c3c9bb004926164e18024927326dc0124937933e009249ac98b004924ce4d98024925f26bc0124925931e0092490c997004924764d380249213261c0124907930a009204dc09b0049026604c8024809301240124047808e0092021c043004900e601c802491eb24e4012409d813a0092022c045004901a647a8068802323d400848ab91ea22aa048c91d012121f648e887c917b247445e4891925e224243fc92f10fd21ee497887a920324bc48448eb925e240246ec92f11b92226497888890f324cc43c48e192662382461c9331185229e49988a6910f24cc44348d1926e2492467c937120d231e49b88d0918324dc46048a3926a23aa44fc935119d227649a88c6912b24d445146e592421b92048c89f0121224644e809080d32254034488f911e01a243fc89100d1004643f801090fb21f4008487b90f6004243cc879002122fe1b188be9c031b545974c5b8f9a316a6aac73b1aa9306600e8c18963700f458d4b17807e2c5a6b1c0491ac534ae00e8d2a90e300b44384d5b8da6356a606c0b518192e5e36d8b9682ef0e040bb4d9987023662439c73d10e5) (ReplayFast.packedGroup 6 0x39727b1cba30ab6135a7b0c7a7132d3a0e1908e829ebf14cc2c64f5d876a07042184f5b88f61362748ceef112e3cfc45a852b1d2117ee1ca85fb10b93d663138c5e930313fc4858069130200427abc82f13593d564178a9c8327064c06081449ea7067432e8ad69ea31b4c39e86f89e9f065479b4f4d971605127a5c01b12493d2600d89849d1b18d47464f478176166c2df4f3f95ea3cfc56b4f458626208a7a1c7cf15813d062bb86b29e7f198c7778ba30c6a397c3594f3d8ef60a1279dc20315d53ce62cd80c10b7d3cde18d8e8b066e21fc05e88b302893ca67458af4801300247948f359e2a2aca799c18f0d5d3cbe4178abc9e5300247948f151e5d3cc64568c6a9e5f0c6c1dd88450726216c3cc877704ee1f343c88aac9e5b1e041424f2b81ca0cea794c00907fe3c545204f27905e2aa2792c76710792e263388b889e47156c2de4f218ce22f2a78fc82f14553c763d387a515d53c6e4178a6c9e3320bc5084f1786da0c6c1dd8c5f108a3ad469f8ed5066e14c410180dd0b4631ac4478879105622b444f86e1028a0a141cb4f158c62317a777c6631ddd3b5e44b8ed715ad3c4e070811e9e23225c56b8eb71c8a16ac2d4848108f231ac06d8b009dff11fc26a4ef78eaa2eb2775c47f1c8a16a276bcc6b08ea2c025bac8cf15ad21de2d2882b0df20c9c43b45a58db21b5c5804009801216945ba8ab09c531f3c5564b75956628a441688311552083c4f2896513520c6c2fb8aaf06da3b1c1dc833901ba038c5ba885d10b615747148a411cc6066c1a44e298aba163c339882b0db21b5c76b4b7587fe29022d2c0090b4a28cc5688e2916ea2862759ceb7187e39162c9859516012dd67228acd1d66038c1b58b749c8b038c1b5897913f226f418d85f707163bdc76a8e8b066e0ce455d83ad075e080c77f8a751dd60fa420184010f9a215c7748e4517961f540da8ac31592112c189830d0f5e1d343c8872d1e1f07ec14d4e5590f2064c45881449c5328cc7148353149538a62fb8a331caa2b347148eb3841e3aca714cd3f0bee28cc72a8acd12f227e44de882f157638a42fb8a33077225e44fc89bd0636164c2ca8ef114960d1c42e885b1b7a08943318ed69cab27e44de8e5514ea0fbc77f8c729cab25e44fc8427137a044472a8f0f1de30ffc5254e559d163b541018eff1dd6100c20088571de1169600485a51ca93c361d78dfe9e07163c54c4e55946a39544168ace9e0329dc1f58a4c9cab0db44fe89c112fa3bdc72345a5905a169472a8e4114613b9e32f8ccc9cab1694416835306da29225dfc5e1177d1b9623f85ac8b4b20b418d85f71dce109c72a86e50b4a2d3c76a8e8b067203740718f0d1e023c0c787840308023bc4331865f1dd2225c56b800f110622d446c8c6b1d6e070c35a857900a20c0c12b826104463a3c39b8831151e2ad45a38a7e9de33bc40e18e449e1f0c6c19c80e301ba3a2c76a8b4f10b6217433286631e1e3ba444b8ad7110622d446c8c6b17163adc0e181450d6a0e642bc81ed00a20c0c12b4f0f85aa0b6c16f8257073209640a2874b1162221c0284f0d86362d3c3a38f0b1dee00ec01f825c9e1702a405682608b4b1694784c3ff14911696372885b17661692783c1390c2d3c1623f87490b52209459945a5952a1f3418d85a506713a9616a82df04b1169675289f5137225d471488250b4a1be439b87490e7a2a145d68ac08dcb109c18d85f7005a083c101820b1daa3c047818eeb1dfe215c20184011c8a3bc40e180e31dd22e8c5e587d50d5a18bc7588893105616b422c86e49e0720c44d64eff90ba198c332885b1daa080c016831b1dfe082c101820f005a0c6c3178eb71d62224c56b882b0fae1f6c16d86e508b20e4c19985ac9e0320c44f44eff9dea3b5c2c98efd8b523bce22c882a9daf21ec43c88b31136051477e4ea590622ae272ac31b1392272c4a4894b131a28c44188a2b1d4a0ce472a80e3104a163c2d28a01144a1be439b87390e8a28b451185e10972388c39885cd17da1fbc348801b1d9d3a964188a2b131a25244e4831b0bee3a941048eeb1dae194c332866310ae3bcc30e8eb70c2e2b5c09c8efd85b60e62779c2091daa0c6c77a8efd06663bca77ec5ab0b623aac2408c6a9df3214c30b8eed875a3bb276bc9c9129226347528831145608247758ed5084e0c6c42e83e9080610047228ef1036a070c0718337075a112c77c88531df61f5476b4efb912e2b5c6358eb7090216c277cc94b13960c4c57f4eeb9daa216442d86650cc61004774c89711362b5c6358eb708ea3bd443c4ee7905a3ba47738a7313aa26644aa8eeb1def0c6c10787471202395277ac59501ba16aa23ac59308ea16a2776c13907293b9e1d78d3f0bee3ba41f7885b075e3bb433186650636083c41889ad13d23b9a731c3491b7e398c0814ef3872a2e341c94eed86362174201840107de27544cc89551daa3a2c7228ef11dda070a778c8b5116e225c75b8eef97461ab2776c0e30672083c775c83114d93ba618d85f71392263451083ef075e216c42e86650cc63b9e76a8337072a0e4c06e8b8c9dcb11fc37e4ee38daa2a4a770c47f0b613b7e0c983489dbb0a3c3c84edb875e3b660dc84309daf1ec45174ea584223a9276ac31b07723b4e07283369da306942254ecf803a00640234ecd8f0a14943c54ecb8af2)) (q (ReplayFast.packedGroup 6 0x1c4019803100ea43044a381cd10d2194c3458695035e04b41bd8925137625ec418896b0c9a42a43a3820f0dee0cd43cc8e5d875a214a4ddc013002e00544b38941004e26ec693884710860adc72e50c1882a21a43298ccaa17f105400b8015002621a43298699035e06944af90bf209e24d285fc03300620dfc09650bd81c6406a85bd069216e42ee20a8868a16f005c00a80130d2a1a6485b50a5802e005400985910b1e429285cc3d5074542de48e859712bd3b6e1f68eda9b77100c6dd50b5802e0054009861d0c822474859c5910b5542c6019803103b2179c09750af8a4e14a466250ada15610c40b68169197d42ae0b9816f197d42a600b801500261b5436989390fea25ba853c2091c894296012868f1239428e40080a4a1430eec422509f87d6254a84ecda90601426e10883c10669426615a8af6a12f2bd484acad7212710146df885aa1230a5c3c8508f87ea0d1a846c5bb0bae0092845c6eb108542261a789411276005c00a802700260dec49a902301c631ac19c82091d5620ac37785aca10f3b1410790858b4e0ce2841c7471a311bae41586eb0b51420619c86f30b6141fe4b78ef70972201c277507d8af606f435a4d19841e346283dc1d9089941ae018803520d541e62c584f4a0ef1d1c83ac20f0ded41ce3448b1ca0e300cc01881cf035a04b2826d04b209a077a837c0ed036a04b2836c1b5086141ae18a8274a0d31fcc3f880a4a0cf1cac39887ef0485419636b86d915e1418e4998c35124941861168258a0bf1e9c36b86d915d541763d8878ea0b71044434505985c22bda82bcef50422082482ac0e520a71204828c47915d5413e2c78cca8d7706a420d41e183c2076c35d904d834621a2825c1a503bd41263d383c710951eee1088d188f731eec3dc807ca08f08b436e834b01fa21e2822c07900ee1f2a821c7430e4141062508c88a07f1d9c27a503d894a129c56c503b87d20e9281cc61f187d40de07185aca06b162c279503388ce131a818c58b0da140be1d282bd07550b5e16b81ed050540b637b902b904e0cd2814c1a503b5409e4f3801b0032261a812c6170c36061c29b807c95d30824574502387961e9c42250218db20c74415501f80822bd480b501d81ea2c5a80dc3bb066d40660d3810ca02f15640ce8ad6a01f0d2416e834a9f3b166424c85c09ed3035c18f83369e9f006c00e80449e6f076409b4f178cda2f2a383d00f07760c6c00487071f420ffc524840107fe100c78b85e71e6d3c5e62f862706360eec7ce8989138a3c5a383d00f07760ffc3838a43202a2922383c3ff202e292480783ff0e0e3cde51d836d07761004201831b0e963ad47b48c5f108a3e7419b86270c72168c2d3882b20163cdc7a7877b072d1c1e80783ef0802100c3838f5912aa26644ea8f168e0f403c00486b70b16317c30e86d103b2251c02b8706a02f3e9c807501586da3b1a809c7e30e5940462cb882a8e0f1adc2c5876109ea1c1c2458823062601f40eb8ff10da1403e1ff8239105a292a806cabb15862a1c107847f1ea1402e05780a909b22762804c669151d08e61ff82391491401e2c486d084730db41ff82391d8e401c525423987fe292c1ff840107de0edc11c90079062290a43bcc3f142108e61b6831b0dce083c3a38b4f067200ec06e877f10ee20ac46488db0db21b4c11c50058626112a801c5910c054006189881e983f19ec60f423984723ffe18182589ffb0e4c7fdc1e7054e0a127fcc1eb04253fde071811a9feb037443c4ff387261ddc42d4ff18c3a317a7f7c36718613fb626e8467091d3fae7f58ad69143228433a4feb8b4a20aa7f4c46b0ace130a7f3c6e310f13f9606e85a49fc71a1c3418ece9fc31e64762403b807600fc4d6820f04b93f7e05980b70e4e1b327eecf0b041e27a27ecc47b09a11ade7ec80b3016e1adc3684c1f983e19047e9861703a2056c0688b9e9fb7164418d80dd0282032a7ecc0b3016e1b3a7ebc041007a17027eac88300a13f4e320867b0d953f4603489109e570c6c1dc8f2a9d170c6c7458ed506722bcc635491b91222b5c48d86750b222bd47e7c47b0c4a16a27e6c5d915bd3f2e3188b7e9f931c7441285bc9f8f18dc7e2c3bf108d3f0e6938e8d18d53f0615a88449f7f097c12e82ad06053ef63d188449f770dc40e084329eeb0c841a48e630b2a02ec0608f750b553ee636f82270e3d3ede2348535091d3ed625084d09f67221c4474fb190622b427d7c6e110f13eb624c8f9e9f5702ec0814fa985a6097a7d3c3bb1f4b0c6c7d04f3d83e63cf27a7c89311ae0eec18d8f4e9f47163c5a44fa186d630c27cdc6311ed53d3e59b8f4f1f353e7e2cc85bc9f3b00ac016833a9f370e5c10182849f3304cc09a817d03bd3e5e2c785bc9f2b39147c9c8fd09513e4676a8b8c9f1f177c56f4f2986d631947944f8d8ace145a7c3cf870c253e2e56386d515713e2602684d49f0f06ac30c4f8583863e0e44888ba9f031acc29486ae9eff1d2c0268f629efb08b471d4f7786363dda7bdc74f17593de636c86d70a622baa5c6c31b066e0e541c980dd032e2e327bbc3b91b6d3dd61cc839505520b6c75b8ad69ee714c457a4f71875e0e527b7c2030671319618d83b918c93db602784d69ed702bc05586b49ed30db476a4f67877a211415583929ecb100c2008ad69cbb1abc35681c30a56) (ReplayFast.packedGroup 6 0x3412869c655199543164a780f905c6255c0e08351211b038c08c4f1d8782407a707c3c51861338e17189570026005400b882d12f60f144a7831906a230c2171c017002a004c1718977219e338c4b582e3105e25da671c2e312ee253c707894706fe41ac4ad8f1d19c6252a78ec47f0632250449d802706a6083c3a48b331a463b1436c86d701ca037478e506b86fe17ac7924e0f929e0b8c70789769cef038c6914e0f9376252c1be8ce38ed241aa4ddc0e319c525ce7228ad691d3090c39644cf8f36383a171ce77129e01cc01b8017002a004c01a82e3124a133c4b588e912f625cc39b874b0e821c3449b896f0f321ebc4dd87ef0fda0a74052840f1b4a21124ddc035006e1c343d78e77137601c400b801500ea004c395872d1ef612dc12182e70a2e027c20682ed1ae61a8c1d586510c2605724b9c94f137625fc73b8017002a004c1718925099e25ac474897b06ae0c644a0893b004e41fc4b990c5126608b41a58347194e101449c908d0f9a1f643c88ad704ee434c36f86dd1602037477a83390c7218ec86ac20b15e9434e49d80271056391410181f4a11b03b400b8015002621643918653092e4232862c035129e26ec4bf8e77002e005400982e3124a133c4b5803711d225ec4b9874d0e1942c61d690878c3a211a4b9c31906ae41fc4a0893b002e005401380130f32210c422861d0c72189c31d83cb18d624743d78973210e36fc84bc7d5112d421e4a0893b002e01d442d8859080a194c44b86130a92145a474c017002a004c4928f75099f0e2c26788e911ca083c3a383570632109c19c833502de0f3c15782b704c23b1423f888301c60142474c3570632083c3a39087067223a419a5087841e24ec0138ec50dee0ce422c86d915e523a60b78427128224ec01382b7079e23a4449852f0df21b6436b8af2a0ff101c1a4819b10b936e62968842899f083c3a384cf1b713cde05e81429b730d5c18c884306721dfc37544cf86ae083c18c8747066a210484342e3899e41fc858894f137625fc267907f1cee36e479b8357212e18741258319106a250400b8015004e004c31c86270c76247486989350be6430c61880e30cf60eb41e588410672184c30b8c6b111e13dc0ab88c3042607940f581e7068e20ac3c483e905c624e41d185492189434e73b80330062004c1bd81d90bba04b40878e032113055c30b4f3786ae425c4ad824b0632250449d80330062009c3a290230c7218ec23f908915ea434c4428947009e07642ee84d9025a257c5d180ed1ace3a2e8078ad69b73425c4ad83570632005c00a80131e6e24d46dc83151d1625ac81190d3928224ec013863901c60ce423f8c6b04123aac2d64e8b86ae0c640398031002a00d43b18e8b0f5e09bc3cc8223108a0d1c1d683e907460bb414e50c3880e03d41a450b588fa14a42684f3786f63cda84bc357063200c400b8015002600d418a876b20d609bc1bd8223126a0d2c07c8025212e42c63188966a12f00dc018858b0bb213d283fc4cf137625fc4a780370062005c00a8013006a0c5484b896720fe24dc3b5858b04de35cc27782f50e52092284bc3570632250449d8027108e210c6e28dbd1dde0f2c3cc8e8b12d61e9484b507f86ae0c6442388430f323a2c4b590810e8a422c199877e9d1700dc01a87630e19133e125894f06ae0c6473b838b137625fc2138017002a004c4bd83d51d1624d407190b520fe18743208967186216ac2d883391b7a3bbc15982e311ca24341e7806502d61ad408f84cf0af541fe07189411276005c00a80270026214c41887990f6225ac4b986d51056163c012907f188a1eec37b8c97066e08247228eab110a42c4635507f806e00c400b801500261cdc3a2873920fe24da85ac017002a004c48e8591106225ac85a88530f62430a85ac0e300e201d485a864ca1a304e41d242e3928224ec0138eab112e07940f384051b5236fc17150b180a605ac08f50a5879e21fc4734f75906225aa745c37b1cee0f540188015006a0c548358bf304d61d5c20682489cef253c4dd897f006600c400b80150026254c19083ff214a43444c28e7706ae251c7ba896703b23a2c4a5837b1a0e04b2745c013002a005c4bd883112d639dc4a3897f130a0d5c7ba896707fe0c844a0893b004e1d1c107833906920d1c3bf80ed044a20ac85886d712b63a2c23f8f050a621bf27bac3ff128224ec0138bb31b76216c5c88f749cef005c00a8013130a25ec4bf836307fe0c84418896b01c60d1c19c8223128224ec0188017002a009c009803503ca0844107894b062a09bc39b876b0eae256c499847f0da616b42d886f51daa3aac73b50d18026005400b90a5219f20b44bd50cd88fe2e02852c9531376253c852897f219a0eec1ff8321128224ec62f885b1c122e442fd8f7717193cde01980311e6d43360198031069e0d541ab894712ee43062f48f36a14b254c78a89669377430485289bb0822104c20a80a50d12259c0098015002e25ec78a8952a1970eec64f49bb9376219a864c557218f115427e50c5852e0292852c94f1376430400a883110ce25ac2088413082a0c6485280a51c4a430e73d8972a18326ec43250bf8cc23cca85bc0ff0b7d26ee00b8015002641a420a89bb1a860092854c1570c361e341d549bb929e41a485b8017002a004c85f898506ae0c6420a8189084e)))) (q (q (q (ReplayFast.packedGroup 6 0x4bc09685e1070a256c12585d7092e20c44b5847f09a213542bc8fb3009d23ae41a85b30932259c03a8947129e0c64171895706a225040198031004e0d241a3843301da06e4097812d0bc20e144ad824b09a6002c2ca80dd1dea16b419c862f08fe223c444c8c30425134e4a0893b004e040c45288a91d6e2bd444488eb0af23aa423d8475009e2c0426982310ab212b286ec2e3093201c40ef8eeb07d221a2862c5590e393bae2d9849912ce01d44a7831905c6255c1a88941004e0d2419a8337086210bc46082ad017606e475b88a50205230624c896705c6255c4a78351086206e421785b300ea251c18c893b006600c401380ed025e04b42f185e1070a256c1258ef50206229419a834711820ab40f28eeb0425428e171849912ce255c00b8015002625ec83cc631186d341e3ff90a292870b8c4ab894f00e6005c00a801307d20fac49083a320f221ba24cc94312fe126432982e312ae2f644a7449985c6255c4a7894312fe0fd418c83511a0e01d44a38013002e005424c802520e317742e8506d852e1e5a4bbc82d12ed3bfe17b8422928701d44a38013002e005424c80250bba1a14432886905ee3bfc4a181210212431436749438bba250c0198031025e17540e78b249dff01d44a3907120d1126624c882d1dfd2bf614b8afc9dff005c00a801312f60b8c4ab83c50932005c00a801300ea251c2d985e91dfe0e04492894f06320d444178ce712d53f4e7e9906d025d42d63138c369f070fc47bac229068d1ba61e2842e8933253c2d986a700ea251c18c82e312ae0d4400b80150026261437485e712b63e0c4bf90b51da63de47ba83f11b5210cc0e288b71172221c24c4f7986320d441f980ff06913dd61718957129e0d4418c8017002a004c4c285b300ea251c37485e71f0625fc85a8ed312b6163c4a0893b1eea221456b849d0b7a17042a780fd09a2135c23f847b08e2013c4b58f79066a0f1486ac83112f53de64a0893b004e3cee1058f3a9eeb0b8c4ab894f06a20c6400b8015002626142d98075128e1ba42f38f8312fe42d4769895b0b1e250449d80270932220c4438897093a16f42e0854f01fa134423d8471111e2c041e0820706693b4e1e18ed28933163c4a08017002a009c0098499078a0f044bd8af508f616b406e83331ef23dd285ac95b002e1cdc39f896f0fd61cac2618f5b8d12219224cc337066a03744a0893b004e12645808203040e013c7ad44999282009c2388499198a134426a852921aa013a671c93b004e0d140f28ce2a1330bec1118031006a1cdc129826f12953e0e03a89470dd2179c4ad8017002a004c4c2858f129e1a9c18c82e312ae0d444a0893b07ea0d2485680ff21b24264218842f038a36a47c15099929e163c171895706a243640098015002e0fd48568319069203fc84c897b01fa250449d8027078242d456b8af508f616b4199883112d61d142d28b32a1b319c424e85bca16b0b8c4ab83c10026005400b894f06a20fd48568319069203fc84c897b01fa0d1c03a89411276009c6d48dbf045e10cc42f81c50b7622d445b883115e22bd44b584750e8a42d284cc2e312ae253c1fa831906a2250449d8027078a216c5708c37066a2e446df863921313d6e57a90af1eb5427e0da812e98af0d441f58c56a0f30bc405287fb0539414646c83009fa7253c2d9831905c6255c1a88017002a004c076810f034e0d240d683eb1f3b0e9449046e9802e0054009894f0b6601d44a3831905c6255c1a8807300e200cc01886e912d620c44bd83e7078a3e7409780ed021e069c1a481ad074a427a7cec075128e0b8c4ab894f06a201c400b8015002606d40e7843107d20fac1fa892112fe0e946e8815c8dd30b8c03a89470b663bfc1c28017002a004c4c28fd3129e0c64171895706a21ba419a833907820f0c06e8f791f3a11fc4ad4f79928224ec0138cc50dfa3de437c4fd3802e005400987451f3a24da374c94f0632163c374882a9f3b00dc018876b20f11ba610482110496163c03a8941127600dc0188017002a009c00986ef0da61b5c37485ad12de039406e8b0115e22214635804f215e136449b875d20f13bfe0198031002604cc09b81a1021d01d64a78013002e0054171895706a20c6403a8e0f12f5338e7ce8b0080eb0b8c4ab894f06a2005c00a801300ea259c86c80e319c60fa41fa842b12fe046407c8b8f0049338e418896b129e0c6407182e312ae0d4400b80150026338c03a89671fa60ce4107894b041243641e183c102220e1c4a0893b0062009c01a8349068e03b407c80f104460094138826b0e6e0bec21981151dfe24742c8862520a216b277fc67b173e175c2ec84971dfe256a86dc85d1722228286cc31918613f4e00b801500263f4c626891c9fa701d44b38013002a005c1718957129e0d4418c8e0f12f61904071811100e230c42d583af0b1e2484012867b0c2e055c0ed90d9126e17647e950d99dc23dd286bc3e7074943162b280a480eb005c00a801319c6253c1718111070e0c644ab8351006200d40e08075068e10cc11182fb04d624941288d0581c6047a03ac94f05c6255c1f483f512fe01d46e78cd080eb004c00a8017129e0b8c4ab83eb12420fd44bf83f307e20fa418c8351128224ec01380750c3a4314618861f0c5e18cc01283ad0782247457a868f07462b5c309886f0a92) (ReplayFast.packedGroup 6 0x415e82b8cbea20b19a442c510382f2056a880c2bb053543fe0be844aa1fb06040ee50fb86ae335287cc39903da08da87bc3c510952ba6240847915d143ce3f1872ea1df2d34252850108c943b636990ef21da43c487950f58b8215642df50ed9662265c87650f39d1e2b5c12c82b115e943c61158ea50e3d03de07b85bf03220462019c5bf00660462877c20d21db081457550eb8b1e16b410790e708f20ce419e8827063e42ac37b8879056e223a874c3191315439e104831d0671439607c8118a1c7038c69150e18ed220f2848c7f92121437e3fa8866a1bb18c435a50a38f4e0f1c422509f900e1b32691c7491a4542661e08211067941be250904d8b2e19542de504b8d2217427e9c4c50bad3e7633f88649f131cf4250847f1f113e0e1e4862d108d3d4e337885c9e3b038c19e4eeb83a21132744c15b0c2d36560718ee09abf189c2d44c698b2e31a2691c20f1a46209c5994d438f9e216a683c57519c70bec40e4c8d88e61b5c37c4c8785f610ba634c6690b7d25fe2c1881892ef070408c496f974615f24b5c6391095259e578804f093613524afc5e51e49256e3188e0f105230fa4abc3f915ed254e2cb86550b7d253e2c78c4a929711fc4a3c6311989250e28887e70f1d25062c7882a9277163c2e048eb8c2623062b8878e89a7063c0c8885c8933038c00b42e3863e20aa168c61d1085032e16e82d1085d01d61928595105501ce2388aea80e311fc62288250b5900de3cc8844806b18c44234033836a31a2018c4790b51009e3138846802f164431385aa8027134c4af849912ce004c4bf82e312ae2f7c4a740158e3616f2009c2e30932005400b8075128e00cc0188013025e20ec09640138026134c0878e03035a21a200bc0712099005601a82e312ae12644b3894f09a6257c1a880371182252c18c89411276009c2c78ed3002a0d2c66685c101963d4c475895301ba3314671847b1e3a0cd200ac4d312be163c0098017002a00d449082e312ae12644b3894f06a200dc46083e912963de403a89470632250449d8071006600c401380ed01fa0d140978073036a077c0cf8d5f0d5e0e9456b83ad12863ada460c94f093201d44a3831905c6255c1a88071006600c41a480ed118204ba4a5c94f00ea251c18c82e312ae0d44019803107e236a4807843301da427a01bc94f09a6257c24c896705c6255c1a88075128e0c6401b824b070a252c7c182e312ae253c1a8831909a6257c24c8967014a3b4c7bc8013002e005401a8921128224ec0138ad71dd23adc57a800b044a42bc1a3834b00e61ab24a5c58f006600c432e8d5f20de3332052c3c11d1100de26984990bda253c4af82e312ae0d4418c894b014a0fc41a38233006d02964a582e312ae253c1a8831909a6257c24c89671da617b47bc80a506920d1c07e872512b608c401bc96f006e194c5b140378b1e16f424b803692b7163c4a0893b004e3ba432e85bd207a128c64682368e4b0f0419a82ad855a10ba052c4d3093217b426482e312ae253c1a8831912be259c00b80150026163c7bc80351242250449d8027019603f41a280730b7a125c01b8933207a163c36f882a806f259c01b8031002e0054009875d09de15d4356861f123a2d8c34a86931a0e02940a3c23f0e6501ce1f48941127601cc00b80150026194c32a85bb1ea624744a98cc5028e25bc4378d0710021fd40ab829d0755051e49d8027028e1b7c22c8b00828f365439240cb85c6255c4a783510632134c4af849912ce3b4c2c78f79128224ec013834b199a170432a8f530cba2e2c44d81471686032c4a98cc508a62c5c25549539282009c3558eb70782250e643833491d72504013833712d632fa065c0dd019523060da81df0346067c7ce43df878606fc2184035806a0b8c039807107160f7c4ab83af129e0fac269895f00ea251c1a8803300623f4a01ac49912ce005c00a8013006a20b478a897a806b0b8c4ab894f06a20ebc69f84d312be0fac71d81e504463de418c8ed30932259c2c78941127600c400b8015004e004c01a85ed085e0bec1568da9049a3ba44a5865d04de16f43ae84a71265134e1718957129e134c4a983eb075e315c0da8eea89a7253c00b801500260b8c4ab849912ce23ac46081a90356067c0ab891d0c3e134c1fa886912fd134e03a894712ee178c171849911d604244a7895706a2259c77a8033006204b41c2824b06323b4c2f0895b031216cc1a484d3068d23064758d430832250a269c8c10782134a6a1c8eb05c6255c4a783a5075a412c1fa8d4312fd412e1718075093223ac4ab894f06a20c644b3833701ba0cd40c485b31282009c7ce8349085e06d408182ad11823adc4524f9d85c6255c4a78351002e0054009843118ae0eb47ce497785c601d44a3849911d604240388031006604bc82585d091d723ac4a1c97f05c6255c4a783f50932259c2d9807506a236f442d8b9112ee250a834c7570e5925de1718957129e0d4418c8dbf07ea12644b38075128224ec0138e6315ae037475b83c1066d25ae1e08eb6928716cc18c894112763bd46de885b1722398a475c2e312ae12644758697014a01c40ef90691a96219c4a983e9075e3baa475d0a305c6126403881df21ba0eb44a1897705c6255c1e183c100ea251c24c8967129e0c641a88941006600c4013883511d60d241a380ed2132)) (q (ReplayFast.packedGroup 6 0xe444fd80b7016a02cc42188470f320eb440f844b0f9a34da47fc39113f6310c47f85dd0bce277c4ed858f228645645e051438792416631d88469783310c47f85dd13be163c45789ff072227ec8a189f71712416408886a71306029c49f915f178221fc57a88971176452c0e2885b05aa45742194bc1878e260c0538b89108a225c3d387a307ee27ac4f9885b17821f6c4f7515f9886450c4fb9059072227ec08886a7014e24fc45a8c6b038a456c8aec35d139d456e1e38845056210d28acc63908f616a247fc8af13fe450c4fb80b7016623fc39386c90ca62f644e75059915e27fc1fc914313ee416442e5143a286310a8abc0b3016201ac09b8135019a03a28a1c5e90d6d416645789ff1886025404980970ce619bc4ef872713c617748a14f6f86ba0d327b6c8831ed93426300884309ee1e643c748af9ede342462186b70bce276c457905913de1d344f5915588fe331282cc8af18861adc2f389db20b245527b7c39113f602dc059861d1ede1b328aac0b5016e207c3cc8d550dfe27aa82ccc430d6e179c4ed8d09094222bc39b87cd19fe1c72457cd0918861adc2f489f70bce276c05b80b5115e2082678c0b7016a1fac6784f89a116120a621d059138e02dc0598c430d9a18746204c43988627fc4e39059072227ec7b78c4098871adc82c85b3016e02d40598c430d9a194c42c87cd103e20843cc8f890be61d543b5876113de272c43989ea9f1341644e385e50ebe1da43a989db13d6272c7c489ee9887416430e8c4299bb0d6c18c8cdca2a70b7c42d515187e610c28a7c881123e19da8a6c2b51e393c8e2ae8f22a297260c05383f707f22b5a8a4c3f71755325641286d70db232542d65059938e1c9c4ef839113f6260c05b80b3014e0254049893f012e1adc3668d090bb2194c33d89ff13b6278c31385910b5603842d480271086400c300885910ba11ec15b81950aae41628a3c3b5108933761fa8b0c9117144c309439187221adc3d88c2e87230e4466e86b6872327fc1c880b701661b3432980b51115451627b8612a28702dc05991430d910e463208390a28719ec47f89dea2831d14599513f86de2f3661880e3179944f6158842ea27305cc19b513782b20ea289ac79b0ded3f7e0b48fd19fa215ea7b7c0950126025c318862713ce19fc4f14d9b8ca6195489b4d0d82b21862680c0b7016a1e643cd8d009a13277c3428fde99a7189c61f48ff9a1227bc669874d11fd316618e8f6e91ff27ac68689db11fe03b423f8c5899a734244f78cd3226a336e42c87cd0b1e366c2de4cd391fe03b46694c59816602c42c78cdb0b5923fe47f858f1a1a276c0538095012624fc04b88590cd2197c89a85c113c6279c30e86410b5227ec23d8843108e216c15b90ab18b2407a47fc8ff1a1244e289dc137026a033408751398f9a163c4f78d9b0b8123fe68489ef0e9a342447f91351999343668489ef0eaa343405b80b100de13cc27a8467092544d605b80b30ca6197c36489e69a1b34244f780b701621d3c27984f5092e11bc2c780b7016616f4329865f13ce1b2430e85a89a1316cc05b80b12276342489a8d0d13b6163c2de84970ec213ca686c983016e02d4053893f094231242e18fc9104a166c2cc87cd0f9e1f6442e872113e606643d78e8f1a1a207289ac9eb22721adc30e827913ce44d44fd4d098b66342489dc70f016e02c404b87370e7e44cc4ed4d098cbe279c0498095012e19a44f180b30ca602dc364858f0c8227ec30e86710ce6260c053893f0b5211bc68485ab1086211c0b7852f056e2bd456b87db0e460b7442d51398d6e279c32f86b710aa16cc049809713ce1a8c04a8093012e163c2de8d0908de0f8c2d4861f226f184c4f151358cbe260c053893f1a4e210c6578f2117661e9c3d287db217e2bda899c4f3206613d2898c3b5146d44be18a881a8b7320a42dc512b946e298c6908a5ca2530a643ca4e7585c2197c773858f033239d42de5127882e1ff44374ea18a8a061c03e4de78b3a3a82399c58b0eaa273c25c85d91bce44a4895912709260f8c2a18733225a446434386c903421752896c7ed0d0615ca399c7ef0e660b9c40e512ba252273c3aa84b90bb2162c6f39127182544a64e78755097217642c5912709e63dec5f687310fde446434385d50212042c02b823d0085449e011872b0b9a1cc43f78f4e9c930c9c4154ae78cb236242d4848108fe400c42e8eef0d5a06541708ae68c131824300819502ce3922892c757224708fc3964ca58f4a3292890ce8d0d5a1abc2bb816b15ed447e34c90baa23b200488dc41310cd44664e7801b003200744c55117862a208a88ac8470d5610c2889c85b1722134c16a8ad6a22300bc01686fca21f01d41918878a21b01a449487a8a2171bb48155109938e006c00e80191269441e18c8bb8a04b0c641a883469fc706fc31986ae9f3f114c7cf4013802640927a7c0131fc53b3e0098f4e8f73004c3dc4eb380263b3a71ac0131c69026e009809a9c0b004c7024e278026389a04cc013013101160098044813b004c04e40478026011a710c0131c41012600980489367004c4d94bc580262f126b0c0131ac135c60098d709baf004c6eb4c1d802630725cec01317392d7e0098b5e95ff004c57f407d802601f257dc01315f51efe00987be823f038c0e090e72132047c759888500a5) (ReplayFast.packedGroup 6 0x6dc4ed870f00d627fc66489f30daa1b9c13c80b7016a02c40378c2f09da125c04984b10e3a124c3e684f5103e1dac3cc809489db02dc05884f309da1dac2378cf9139506de03589ff199227cc36a86e704f206dc4e3839113ce260c05b80b5014e24fc6179157188a2ccc1078c6d042208243cc89cb10a6207c1bd83ad0f9a316c4eb89cf0e3e127c0658f1103724542606c06b1a0227fa5e6c6110749277e218843505a60c02457c7e50be3104443341b78dce06f413c806b13fe06f40db89ef0da620b44fb836f0e72332405b80b10be2276c45786f5185e11bc27a876b012922be3cc8c3d10a61dac1d689cb041e3c722f8c1bd036e27bc369882d13ee0dbc622847f0f32214c1d68bcc837b06f44fd457780d627fc37380b7016a20843f28c0c837b01ac4ff8d01012f0e4462a409590e6272a049c9df0b1e125c1c889e7012a024c04b89df098e16f42358d9a836f06dc4ed8755037911ce6d885a8837b06f40db89db00d627fc08886e70fd60e4405b80b100de1cac5d684b30be2124c27a41bd80d633c44ff41b780d627fc67889f70fd606f41c889e7036e02dc05a8821103e1d5c3cc89cb06ee013412e820d188a11fc7658c94837b01ac4ff874519e227da0dbc06b13fe088c0db87370fd61cb20dbc9cf06aa0e444f388af13b6088c61987350e5a125c3ab8753139627dc1128229009a135c26a85770af211cc0de81b7023906f64c180a7127e03d40788ad8836f0e444f3804d00d6260c053893f038206dc0de8ad701222bd458088f3041a03c41928e3102360d2415782a5017a0e5c2054c678db2079437b4c3380d61fac4ff4bf78046130a457c06b13fe088c036c7eb17ed01ae63389f700d601b44e789c719760c64676806b00da271c4e78c6713ee1d144ed873913de1d1c4e58737016e02d405881ff196a09bc1118c9101f2277c5d684b90fc630bc279406b98ce27dc03589cb041e22bc4e3836f18e233b24e9c3d510a501ae4e78c6713ee01ac18d8c850da620ac1c889e713a622bc4e3836f18ca36ec4c180a707fe382457183491c7619646df87cf18662b5c22b8b8b118e1be40c98ffb073132161c889e718ce27dc03589d3115e271c1b78c651b760c6c1258983014e273c1ff8e0915c60d2471d86591b7e2b5c44d8b8b1196064c87c49d38722279c3318e09139d01ae45789c70722279c03589d7016a02cc053893f13a632144fd8dc5204634e4046808f0cc62e445d28eef179621641f4863513de1f342ad889311e61d5c2048d1f1ad221144ef83ad175a111439689db04463d8c08a8c909a73319c4fb839113ce22bc4e38c8513f6408c6e280a7127e368c3d28af51a72273a73ac7db10b60b7463b4d3986de260c0538d389b470e444f38dc506de260c053893f108618d457a89cf1a730c648619094990b22bc4e3806b13ae02d405983d5139e112c18c8c6713ee0dbc3738279016a02c41f4834710a6088c3cc8ced01c607fc0388c8504dd31e60ff8cec915f01ac4eb88af18e2044463389f70722279c4c180a7127e273c1ab8dbd18f20dec4e5820f0672039406e877f1056169445288b70206070c8078ba515ad31e663389f706ae01ac4eb8c71016a02cc0588c7903fe083c4e5826b04460d1c1a583e901da11146d1812c915f0e444f3806b0cbe163c6668bb310b22e2469c834103320b8418d88ae9a73163c1c889e70cbe260c0538bb310b220ac36986d51ce931e618c80b5016602c487d8339075a03542228d39025901b663389f700d6275c373806d0e6e1d1c4e5837b18f232d26f4c3191bd1319e1c889e722ce27bc41689fb18ce314a8b3d16700d6275c8b4834f06fa0dfc4e789cb138e0c6473b5169816a02cc69b844ca2cf1b4c05b80b50f9a207c41087990e6e1d9c61589daa2cb1e646295033a07e40cc279516385620adc21a51618a6214ac35a4f41855e0c0269dc6631e8133d63328cf387f2217263cccf5043d31de369871e92b70d9c4ad4c678ea6347a035c06b18f11c9e369873d19d501ae3e686e71a7609e439389cf012a2154049842708460e444f3809722ba278c63386d517b227cc32986130c2e144c0358791109e002463b4c67a2c227bc3e68cf313ee1c9c4e580b7016a41dc3cc8c67103945864e787271396457e1fa9115845a409269dc9cf07ea02dc05a8d3b1d0b343c40f4d3b93f6273c39389cb06b20fd41c889e71306029c49f8799108621146de8bd9172205cc31a86ab078e3a142194727816e02d463c87cd0e4e27dc3b4882099eb02d4058827503ee09ca484c27504e607dc10f4727939e0e444f38bdf0722279c4e78c790f9a0d741fa8983014e24fc3938d3b13de1b4c39c87d90fb61f3c4f98cf50ed6276c48489fb194a36f45ec8897222a0f1c1e48c6a9213024c04a80970722279c4e7915d13c61ec43c787910a2601ac5fa861680d7024c0358909003e0a640ad4909812a01b448481590535457632c8bd8a29711ac2624d3b816e02d43ab8820988720b44fd4bc182da10c247fc3c506320cda457c983014e23c21c8c391188602dc05980950126025c2c7859113be1c9c4f185dd0cf61b221c8cbc10c3a0e4235bc85d033216fa1c8c39113f623fc4eb8c430d6e17a42f389db115e27fc2ee89df016e02d40598df50ca6217462483e913de112c69d8d7c978322bc4ff88ff13ae))) (q (q (ReplayFast.packedGroup 6 0x29041168aaaa3a7197c2c78631195e37143578c3f1dde217426982e11929474603587bf0f21473e2e685d70bc204328e6c06b00fa2bfc28386129e9701ac00e8f4aa39705ec7ae4ddb8362376a8e4c7950f1e0bc414d51c780d6006c00c801d124134561f5835d1a294716177829aa08708b482151c386fa43828e0c56708d614528dfc6430c2d143e011850f053946f6035850b00fa190c0a68616a3771d6c3964b478eba2d1a573c61f0b222b9a7aec1a71eb944b62608583225946e63698c44a36f1d3439651b58e8a11fc26851b387d22f0a8d8c151075146be1f48bb2a35b01ac4268aff23570a443c851a98d0639926cdc76b1b35469e0d891a58352185a8d1c1d90d9d468644f8c6a9e6f181c30081971e6d467e3b58822a33b09dc166519b860e207a8ccc313089d465e2c78c92a32b1b54622519380d621348008d60a32301ac40d8819062616246b08b5f10a5463e0858098a31b06b4069518b8f3246262ba8818a30f3a1c4105185813e01dc18b840f08822c52819d033230701ac1348056a30310045d54de1870237828bfc81922fb157c7af517b85720c5a8bcc06b0d7a075c6eb881e818f031c0a151778ea645aa8bac83b04e545ce2ef8ba8a2e31cec37a516f8f36314a8b6c23d04e145ae0d8872d0e5645a62b689e6a2cf0b1c1d151578c4e210a8a8c7cf0e4d452e42e88590c020b842ab8c289c271b547094bfd86fe2ff2892c4a1176d443e03587670b16179479286c706fe0df402b9101a07e13cc2338c12a1f3128484ac73b176d40f63b385e509d5406e29b8516a0331954356501794b2083c50f4f8586a20d9450e4f638c36184c0bd815a9ec301dc3284f5d81a2056a707c06b10d2383c4324f0f86b60fac7ae4ecf80d60064767495b955629bc4ad8a129d6718c43138a9a9d63164c1048aec9cd30f8c30d861302f61504328497781c60d9c4bb4d7180d60a5c6b84e5983060f9a6d8c82d1cb22ac4561882f15761b4c4fc89bd1cd2219c43485710fe6194c6d88e31152e06bc0d286950356163c552861f199e2a1c7588eb3187e32fc6628ef5143203540728ae90bd60cd41a781309d6720b418c8a4a9d63163c1d683a51d3339ac5304e69905a20bc55d883513d639a474c8eb114ea104c71887f11e1e2192758ce9906321b4c1d78a61082e38c43f888650d2e250454b4e69905a20d44178abb156227ac18c8e6915923acc43282f70fe238c420a81ad14ea0d447658a970ba2178c7584f3d8da62502759c6d303623acc7188f0f8d2e2a5c765c58f220d3ace329831907d227e44de89791a9629844a08a970d1e2a9430f8591184d39a641a882f105a2aec4f58be10fca06c47348e311a96104c7598a749cd3194c416882f15763a442b48a970f1e1e646678e689d672f840d887e50632109c1a8841b01460bbc3c8879910e628cc3b48d491aae05dc758cc3114313a6620a841914ea0ebc5304e918d2e3a3e3fd88649b6320b44348db10d3238c273bc7fd10cd39a6543904f143205dc4398a329ccb12d42e64e59905a2b0c72c8e6510ca0bdc73487f11c6139a673288650f9a0fa44168e15152e20bc55d8835082a068c20c8a7513d635141a88e69161a2862734c6d30bd21b3c2c58a8709421cec38e4e65905a385454b858f105e2aec3698689036238c420b8e5b9a8a20aa72cc82d10ce21a4344868b0fe638c6035801b003a00644bd44f189e213cc29d84929c2b38545c74e258d2e2c7270ac06b0bb61a142e888650b9a383e0d68b249b631a5c4344da380aa09d26cdc05504e534e617a89db80d6276a4d7c73d135d347e4128e649a33163c72c4d0186d639da67fc36f186133c63b88e148f771e7c3dd4ce18b2e39a266bc827221d1c1e125870695d300b45744cd5808240f2664c31b203532ee0168eb0996b21540044cb1807e3a3a656c31b21790dd61ba8e0e992b02ac7c24c9192da3a62642c3671c1d02961b280a4932f1cf44cb4c7188c6396a636c5711c49316e3a58e3098ab1b6c6584c438e7a3d8261ec7ef224930ce0209016985f1fd439a4c0d85563cf25fcc2ed1e1d2ea62b3914a967707e488049ff81a240624fdc06b0036006400e893293ef01ac00d8019003a263a4f9cbf913df01ac00c801d003626ca4f5ca4b105a29224f3c06b1751276e00d8eb293af2b447738a96939f18c461f49cb83fe11bc38649c786422d024c1c3ff1c7524fe1e2857786a23352276c8470d5e0adc269912087231964059c6230d59029e234848c812f1e8c3d08af680d7029c03589eb106227ec61e8096814f01ac4f5875f0ec627dc4e5836d139e01ac4f5875f0e9a27bc39b8763139608b418c834b068e06641f4839113ce15dc4e389fb0c6213b41c889e713f6025c4eb83e9130602cc053893f13fe10146e28847075a0adc2248e9102220e224e3c06b19c115de03589eb0e6e1d344f78763139608b418c834707d2423c4ff84ed90ce1f3467f871e84f300840ad41bd81c60d5419b41b78cc62f2a05bc4d10d52312204ac3f5204901be15982af04b101ae05b806f00d627fc0db8cf10aee1da404a89ee836f20b403740b780de303462140b585321e42037c9f700d627fc037873719ae15da037c1bd00de27da058c01f01d1024e1f58cac80df01ac4ff80b7016a33244f9806f13de2cec3f58757103e272c3cc8d1880df) (ReplayFast.packedGroup 6 0x2a52972cabd15961b5494b4e059c423812961d2c310a54b6626e92d925ca0fa4237873725ae49e2972c3e3258211bc39b8ae5003a006471884cf9272133c49752d9936e0f8c1f484170c32184c1ce885325b14b8e698900b10ba00f455e8acb156629dc37c87bb1fc608246358eab15e202ec2d652e195a629241a88a72a5bf21746418a4ca5b311bc32992b58e6e33e24dbc3e325824adc96c92e125be108495a89b70c2615c440f843910a54b7e1f192c125bd4b861f192c107d211bc39b92e125ae184a970c3e325bf2b9496ec619136f007400c89b709254b6e18d894084f3214c6ae817904f2124a96cc2e905ee4adc40f52d78ca633e296aca89158a4b4e6678a98a5a32af45448ad1158a386c6aa52b789c614ec24a4e17957a28d45628e1b10e533e667c885d15a133e642e8e168e0b171c26144dd99f2008c95b84dd0e0a4b4400d815703621854495850b0ec21232968c2f31e270a4c0fe4af9882e106400d44dda56e33e4011846f07c6124426e861303623c4c00d8e2b0362006c20b829313ce2be2967c39d10a54b0e1ce861895f30fa48948af925854b3655a8d43156d4ade38092b6a597297c67f8a04a5930bdc1778790a58f28d4567836d146a2b145848a4ca56f008c24983e300f24ada951cd3125454b169538acea58734c439b92a38df24a8c55e52b7a56e4b060d881a90c294ade00f92b6a57f00245304cab95322b146558a8897a30c6c5e84cf98e0233e295ec133026a05f407452bb8db61c7a8ead1d514514ae62c78a5299f333e405083e3003e008c2498079256f056c30c52b587c61862959cd3125594ac655b8a8f156a29fc957c4a118a94ab637c8cf12557083c51752a9a54e390c9548ac91a862b0a954c85b25464a840168cf113e226d43748a70a54f2b1c6a18ac0a54b385c56852a39a62216c37c92a09e873d0c56352a1956e1f3c55a529f8ece1d7c2484cf98e0233e2945cad125162aca94ecacf15a229dc721923699f3008c237873707c612443aa876b19f12d865b08ac2a52b4a545684cf9a25234c41f486190c260e84329869319f207f40ff885d25371be455e4cf99a620fa41119297253233e46538ab699f3217c3e78cf9145d4a665168cf915694a5e51a8cf91579474e18b881e96c326c45558a9116c2474a94acacf146a2af470d9076a5272aec5618c3514654a465688a970cbe2ac2943d287151d4a3e555865f152134c66988ab70db62ad2946ca99128e2aca945c6310b514a2654a865f155d4a1e32f8aa8a50b18c455452838daa1be2940c319068d49fe1b4927d86322c2293dcae1108618c4535527987c6184a93bc3d900f949d629d848ca4e705440c183a8a4e32c5c1a3526f8a8211b2936c07d24d7142c7135269835a069c1d5526785e6108a932cac30c4e2a7a931c07900f60f92930c73918ed0ff61fd83fd15ad497e11587d30e3d3ffe1138ffea44f006c913525d862a1d5c139525b90a601ec4168acf151220c455e8745054618744e0897d13fa16342b2855f0f1e2b2c36a925988fe325c758cb331dea16c475885a8a4af1f9c3f48ecea4ab33142d4859115152fee2c58bfaa4a70ca441552518fea21ba927c6970d324462926c23d2465492e39587350ea2090a924c7510e5939e609e8e78a42712e4909524785e6090a922c68516c5490e0ab89faa48322b40a1523f8fe6219a91ed21b0e6941a63f59068a477144c3c75239897e012291bc3c5086148d669c8730a4671d443985231836a1aca917c4bf0e6948b65af8852a4570ba440f52298f323112913c019003a258a789c57103620bdc00d41bb83763c4a912c7ed0fde3b3a911c82110320b1418b52219186223a90fc7eb10d5487628991c8a43712fc2608019009148660bf81daa42f007400c801b00493c1e5bf83950c3a3c1a1bbc377242b013408d425d86ee013412e52138eba1cba908c5610985483e02d85ed026546f634091bca41b1fa4185881ca12f1f5c84b4fd9a15e3f62905c757222d482620a886696c3197c318884716c22eca903c6270c0d481630b861302a2142c03e4f7387ea1c5c42d46e9878a1ba42188ae1186e0ac4889816d1ee537561eb8dd4a0531b4481486c6a033187c80c4e818e5a3a0439845fb87760c6c2fd8c5ea40718b457b4295852a006a900c43b10c61b328ffc80110cd47f61e983d100f947ee1ec83d700f947e642d8b91185144f615b913c855b0acc15651f786b20c8c112908ea3eb1f9c3f48018a3e71e3c3ca82f10fce3d2a8f8d1f114561d0455a51f18e721d1c5164ea195761d1c519406b80d63a82009c06b00253d3e0358f4e8f7301ac3dc4e3580d638d2713c06b1c4d006e035801a803301ac00c401d80d600725e2c06b178935860358d609baf01ac6eb4c1d80d630725cec06b17392d7e0358b5e95ff01ac57f405780d6015a02cc06b00b12c960358b2480fb01ac03e4afb80d62bea3dfc06b0f7d47be8f68abb105a2ae28f6c831105e2b328f5c5930b2a2c5a8f4c06b07460e94148815100f9479e39c821116620adc19a51e58eaa1fb425b872ea3c701ac4ed8019003a006c024872e80db1fac036872b096e279a8f0c6d30e721bd289ac6d52269477e163821ea3bb0d9c7b44f4980d600747a44d4180d61a4c34a8d40a3b72c0457a831d014947663cd8d54a3af410c413834aa3ab)) (q (ReplayFast.packedGroup 6 0x4a849bc4279a53e09e29e7cab5145a38fc537538ba7162a5a9bfd37f158509e63808278a79b29f45468aab19ee2ab26a9c22d1aa54f2e42383bb186e293a9cac3bb272902de54c8f03198a128405b53c98cf6184a9e3cacb158a28d45448a4d15321b6c9c853c594ba28bc9b38a46a7872b1c5188ac11a4229229e0c81708994efe52883ef14c94ef642c93b90f9e2b0c548894715554ee65648a93128e2ab29a5d34b15914c4e00c9312a6af21749dc9356a7770c6c5a053b98f9e4eba9dbc1d71eba185a9dac0d100893c067808a62a7672b2c56286db19554ec6530863114ad4a2e781928aa75f296c1f78a6ea75b0fd452753aba5122b3a475c51111d54ea618282cca6cf0c841b09366852b0a540fe48c18a2223029d3ca570cbe294a9d2c36914ed4e8e16183e4a743144433e8612a73f185c30c869312554e760ca8144a7372a446658a12a7330e5c1ca82d905094e5e529938b18bd4e561e28a4ea727476c56b489982f222629c8c4a120854e3e51d8c49148943fe0c190fea71b39cc4f2538b8c622a329c4c44708960dec6c053878b5a05c42d4538586422922715c9ef1c5626ca9c1c0fd19a94c0e981841f27032a64526904f14354c0e9818a36819b0334022537f8c622aaa9bec78f05e21e529bdc35706de280a9bcca5915c6290a9bbca97170228629bac15501314dc643793710c254dce42c92a4a6e315ac495536f8ed612429b6ca4f07ea28da9b5c1d120614da61dd8396a6cf0ffc584535d852a1e4213ccc1304f13396147879484f309e4672933f0ed601e403d8535091e186470c801f2391339613c8ce50eaa4d741f18f86a5bb3e1c285809f26ca185c0d780d325ba474a9b2c14d02aa4b7403e535da6ba1f343f491f50fce006c7a589fb125e3ede393911899cb3edc672876ea6c70eec80a535d87c61e3a96ecedd013149e654b8ac318922a1a13cd2dd08de1cdc9ae8c1324f2124427284e30eaa1dac698849307c601e430c8e19027206ac05c93630cf61b44429827903b20eb49b0936514be29241ff8c6ca6cb39049768d3f1ade290c1078a1ca6c7124496e876b08de1cdc00492eca6c327f44be89c1157a298c5678ac5146a2934190822d06c220ac37c8593193a31dc1a382051602156c1fe52e9a5d221629aed2dd26ba11bc67cc6530e6e33e49524e138fde4d4a67cccf91c263bc29afccf115253bc67788a609c274d7c1ff8e1314b14d7e9af8a429c27384c52e535f948e38cc706535d982649e2976ca5925da29729adca5907de29b2247cfb7091e1504309535994c20fbc53a535794ba0fbc53852dd873a304c434923f07c61a5434992dca6ab1fcc9a9c30d103d133e3498695099d4d4600c815aa69f29845668a33149629d41b083eb26394d36547928519894d2e01a8aaca6931d542485347841e4a0a98bd317108e311c6ac53438ece12529a0c67d0ae50e76380839ca66f0bbc17482cca547331454744dd882e1a4c00e442186ae290a1ced33708d2108426e839d15fe4a8c95ac2910f294a8e1ce842109ba2bfc1eb8541092a1dac3aa92b7266e119c234802308de218c951840d200200742b8821d0c360e849a152a387ae4d0439b842307d20bbc17492a305990e7626e8541092a1d54210933708d2119c95b934107d211bc39b92b51cd2186c321815707420e7403e8aef26864a8e0ff92a2a68b331454b5343859a48ac406857300394ad6210933708d2119c95b934108de06c495a92c915aa1f9c00e5341882e106400e86930fe215ca99fc7630ed6123a431c1b110c53b8e7718a8ea6773904987885b10ba2e444218847079a4cf46a1933b0cca2aaa99ecabf145e49f4523533b9a861e843eb8c90a58f293418c92c6a6731a3c99c8b2510c94ce634785cca66f137499ac70118254cce0d68ece88431c0421053318012471a997cc5f14bd4cb61b08b08a65728d47d08a1aa65330fc50d53278c8601f2992c58f152d4c8e6628a98a6430c6c67f52d781424b5a98fca5301f2281298dc009257216a2636ca95149237a450b44218842137498d860b263206c4609802318da007298eca6114962b0c7be8a32a62f29645bf8a6ca5af028c21244cf9c62007400d8019099d26de39a8d3090c702840d4892b0c35108626e83e3256e304c01089b725ae186c43181b115fe48ac00e84210ae24002915c2f724554b5e26e8c13256e0f8c1f4846f0e6e4c5c96b931aa56b194c1f492b4a63713741f18c13004226dc30d5317804226dc30d88638362218c349922b003926de0bd81a902b5137638084dd136e0f8c3ca83a10c31137638084dca583006498b44dd936e13741f192c126324c6c6368612a6370f8c96e531985ee1e3a4dbc701136d4c5e5e18962a5ef2c4497b8612a62b00642b48d0ca627009449b8ccf12654c466a18a5b06360eec7f990a0a61f2b245258ac31a4228ca986c5d70b9a178c4ff530b952e2b0c984cccf150d44ae52d912b143d029e29a80a6a60f297c18d8394a60b2f3c4a25303a572294c6658a049ee30c6c7b853018012298a97fc3af19fd4bf65388d4314dd0dd65318a7714362b3c18d8374a5f7028c20d52f98f9e218297bc92b08d2027297ac357066d4bce52592f1952e37a450c52ef86ae2932976d01725054bae56492e98f9e2b0a96cc4e30a7616324dbc9b707c64b0c96c52e7999e) (ReplayFast.packedGroup 6 0x11bc39b876b0b9a0e8c15c8289103e00743e6854925ca264c5608a31186a2ae24c9cd3125324a1c94786f924c2264c38e803f03ca33147ca85a8a77b09e42a08701092611a4734864307c6186c010849509ca4adc9de815b033e1b3a9ded3bd04f2150438083e308d239a4321807d256a125430e846f0e6e1dac9a292b325454f861e28a72a77b09e42a0870108d212542728fed0b994ea670e8f00a6e728945488a93147a08b495d5361998a2a4a9abc6c308954d3661b8a70a6870c4c8fe844b088e07641c45335986e299a98dd2bb0e46128454152d994ea2b0c5648c7b14954a2e3cd8a6ca337504c2674d59809201142ea4cf9a3fa0a446c3821d0d730c4c8fe82cc89cf47f41d3446988d209e42a0875f268512165288a23150228ec6a98a6488d3121467c839d04f218342738aff08d21ae49a58b1f0a82187439b8701092a1d543b58d310ca611bc94c85a90b2a4d8258fc3d7163d1ae667c827909ce190457f860d0a8218741ce86b899f309e4273864115fe11a4349869525b200743f9919a8d7311bc38084950ed640bc98d44e784f215042738651030e1214306839d08de1ae43478701074a33e235cc2790a82139c3288187090a11a430686530c3a0e7423787370d721a4c34a92d9003a4d5438084950eaa4d149a683a51ab11ae6237928b0d7212543aa93bc8d7311bc3a6940889cf09e42a0864300fa1ae423492f7090a11bc39b8307103e1f34380867f0ca64dca242c4690046008413c860b0ca615041ce846f15aa2bbc460937d0f9a4bdc9a5801d0d2a06bc0d28485239201dc15e82b909ce1942981c46f2635139e8e480771062112c24a80e909ca139c0979302890b1a54329829115fe21649454469a66a09e613c8469090a184a9a5c68d0d22007297bc67d0d020072971ca331576340450c52df8c62290296ec63115594ab61d182e5088d4a9e5418a2f21c62852881d1fd275201f270cc30d0895121613c8469220612143b3875f0042125403c8e190c31440e242882d090a1d4c3b3875f04f211a42478f8722061da4237873725a2194c95651038d26352c00e4ff592822a3a271c4e310b1121613c84690c2609e42348021090a3fd430c8f872206214a94dc58f1529418e52f92a70e0e28c27facff50cfe1a4c96c827908d23e1c00e868f091e121401086191c32057c03c845108de1cdc9aa8701092a1d543b58d3127c24d340168d5914c226f44fc8a3315622a5c9a2820d040a18bc6358af1065225026acccf11ab24d2a7fac46f04f21214234848f0e0233e25e6d35710b1121613c84691f0e0e742428693247e0072242c2791fea01ec2348bcd0e024adc7c38467090a1d5c42990630fde4b72831c3d520c53fd638084950eaa121613c8469179a1c04247845108de1cdc97b851f090a50541d683d5282e34c432992e125be27f44be89c115962af453b8ab3253629347f187bb04120c644478ff5066d4b7e970941312e229c452383f525c64b7aa0bc6530cf64cfca0992d4a82b214c5e6541390b221743e793f2a5ef09e42348701091e194c2378737092a1dac97b53dfa7be292aa08c3c519cd4ea614493a8a81f29241fa8a72a81b29b45ec8a42a80f2ad49f7ca7f273f333c54753498f9e2b0c1e28a6ea67f2a0c55f8ccf15254b7640f82e70e694a7e53a8bd91495418e00e83170f192f36380883291d70a241d1478d8ac615c440f44e38f9e133e5388bd9148d123e7c388eb26fa007213cd29f04f2123c5e684cf267e14d49b844cf979a0e7413c848f20c61e3438093490ede138c267478da25218449f644cf88de4dc429a93710c220eac14882970f1a01f41e98183099e4b7498a4bcd891e09e41ce8d8720c6123c13c839d273e1f945e6878ea73f194c9cf853523d14e7e686878f18a2258a9b8c619073e1e529b7c69502b22bf498a50638c2614d499f8701091e09e490282910c2e055c309851126920e7423783a316220b1c2678e351c5a006a267d063125d123e380936f091e194c9a484cf0e0211bc39b92f7a5324b92954d2a914594a66698885927ce1be494c820f25531f3c517449183fe4f8a247d349099e09e424887011a620e742378737091e501c3b5828d07460f5c16383d1252a4ab4954822327f54ab669893e7255a4fdc37c52a99a624a5495488570e3e4a62760c58f1681133e13c939f02ae12441ce84cf0d2648fc00d44cf873a4dc2248d34904f24bdc3298ec11a1a24cc49c84911b16258a248c2790e024bdc7608d0d0c32054404d8043008a3e1c329846f0e6e1a3c33f8025099e214c1ea849101d2262c82781df09ca4fbaa05d13f142950269de928aa80f184c30b853502a201f2a02ca4707ea29c2a01c15707555006329922722322f644fb53498e024d229ffcac7156e28bc523820f21f54ff62b685710e694fee14681fca7f324bc492934712714fde1078a32a7eb33dc9f853f394de0fd452253f19502299463d8a3aa7df04bc49a53ed85320eaa966ca4314da0fd496653eb94da1e6c53853e995a22b0c54b8ac9255e2a1a9f3d2a110b14f963e78caea7c7006c7898e2d05ce207a9f0c6f926994f7e8278a18a69b4d3455d53dd95222894549915114794f6e53992a707ea2922789cf1300354f665248a7307ea4b129ebca71148e0fd421853d58cfe1b1a9e9c7e524d91a7e051869ea7a3))))) (q (q (q (ReplayFast.packedGroup 6 0x1b2a308c95b158512be257809c80231d8c3b08011128644843089227158a2a2485486530d224b4a854c9432242489c0ab91672152185c1d2902f030e49b28b3c3e9258d3fb64cd8fed043518468b380110ec21d8c32993bd0522184434086911bb64c2c1d691211286211c42c861d0f9a4dc4936850b07a616348e94611928644849de8299052200746c187cd25821e3c93683e90c220e941e99400a77b3b0c3c8533580323d228b3c0112242250c3b087630e6e459c9de818902ae185c30d861d0a16144c99a897913f22b0c5198a87152e4d142508cbf0b1e24ec77a847101aa49e486c80ed1962034c948872312f646f43e68edca66b18740ab8847075a47a41d483e9081e0a4442e8c37266a4ba432f8a6aa77b27ec00d801d0032485c49289370942163c624865f204e4ef43e6879105224f1e9749204a77b1c8c9a4c22d13154c9e9648da6a5d318fc99351bf8bba468a8b3c7611c32250c89080db02ae186c5d485cd0bae04242fa5121a5922d827e9d167043538664a18e1907d24b2442d80db0f9a06b43c78fbd9752175a70ccb6101b6055c85491bf205e49b25b0c7e91ae1036e00e8ecf1fa5004606d876115121d8c5658011158a194c9698ac50e6e28d436d925f15a227044be89fd0ca619ec5598631108e210c35787a32242063c96348ed881a386206dc0db0022194c3b088ed10b2217499f8ac315022a4417087d50b1e33348ac819916c218ec6488f3387963ef25b0ccbf108e03941e58c9091db4ef442c40db8ec20044329867b01b513b61e5884681b7216442e938d05c2036c3e789b112da2b0c555888d26fe3cca06dc85d10b20b849c689b512e22b245418aad0c6213b46294097912e236418140118ec21d8c39b809700224f1c5b080db15262ab432f933e81b71f3c62a8ca7279a4d2442c8559271627744ae8a2514f2199477a849b1961004606d8427012e1d8c1c58737002227f44be8ac515962acc51a8ad10db618c46e288471086497c15b87a115ea23b497453c384064cee18e822703e94ba65678a3506da2b149638a4d08160c641168199069500463b1873727861cdc04b87610ec64c3c13c80db0022185c3098ba9162217342eb85f502461c0c09392e908920eb4423937f0c624fa2974c157081a0e8412392e89ee7143404e4f618a1a0072789c07b1ec1004630e930f1086211c15b933b07d20eb41d2817b0ca201ec28f83e90c3a211c1d683a313360e940ab860f02b2210c15b8f7303c6367478985490022291455583cd1b7a101464840118c3a210c42382b727d200444f889b512e2291c6de8405079a3ba2008c3e90c3a211c1d683a304ee1f3c36d8c55194e21643c58041092e0b74332845b00214fa65148aad1a4229027b9c843108e0adc14e82cf013611b424b8f73148a2aac1e68dbd1dde32427b9c843108e0adc62a89f1136a25c45418a2f148e2ab48218dbd1dde0f3477a86df1dad036e39b87630ec2025c06d93e91ee64f6e6d28ab29ee73dcc9f48b611a4a4d2442b93bd8f9e4cfa9a4ccaf279934969c5933481b7025c3b087630e6e349430984f70716036c99ecab315a2369683c8a7681b74f6c6d293f3261e466c42b819d280a1b6c9f88c55194e1e2c3c18041093e126c8ea82dd03da0aac1418b7911ae024406d887c9a4b025c3b0876304f21cdc30e8d25256f4c0c5684da59c864d22692d3c31bfa1874721930f2692466c9a6884710860fa49f98857033a1b6c9f892b70f42329c0208497093e126c8ea82dd0023175c5bc8d250bee0e941d1860f04ee11b43c5804509fa078c48588810022036e03a89cc812f036c3b08763012e4cf46fa85890c2e05446d2807ca7670d4c962c31919d94a762ee81d90d95025e3b08763267a025a7b9d2c51c864d244fe897d13822b145658a3527662a245688a991e0629dc94e91430db62d341158ae122b231240c88897227a31aa04bd3c71ee625d44dc89f515822b345638a73258a2a541fc83f71e42450c04b8ae09ee71cdc721934923364fcc42b937326364fd45418a4714e23dcc5e95349a5fa4d0c6a189ed136225b43748ac2a68727c44da89710dd22b2299ec0db0c2e055c3b093c917522c442eb85cd0bba0432974c1fd1d9e1434022527f958628cc5668a7524fe292a7cac2c707cd036e31f864300fa1d8c06d8da5a6860fa4206840f258a4b1c720885b0f9a400499e85831a8627ea48dc98b12662614492870186c249f206dc63f0c8601f4151861d0d4e1d843b187370e0225e44de89f915862b245198ad1150e29d436d87cf25d24fa42d98c5524be3ee46a1849b093e30cc1fc8b011c8a246c06d85aa8e031cdc3b187610c3a369499a934d108e4f1c9a4870127ea4fca6d2c7610c7e190c03e861d1f2a2ea4423934d1b4a0fa43809303986e29da6d2d2991b4a211a95bcc5527e61c0294cc61b02b20a341448049097612527cac63f0c8601f42e685d70d7e17747ca81ad2456108a7f6c2c7074d3e564ff902e8e034d2442d4495803a055c30d427984f20e742a087010eaa1252272c7a5108511a62e685dd1a550e769de882d08d20e7443484e49327331454844e58e0209e42a08469277a264c3208fed092a13942e6861d092a1dac98149938e020f8c13c8541092611a49de861b02ae2bfc95a83d70c82114424a84e509924adc7f6861d073a) (q (ReplayFast.packedGroup 6 0x508473a8b5d10ae067463b871d007e1564a1d543d86da3f72a1dd423114150e63298011095e1dbc4199431286a50de0048a58a86b1ec4a19829107ae2bbc89b892f1b0e250c89083a90352006aa19caff240950c63d886410b16214c27486c702fe179c30b8613033e142c5af81daa85f142c2a3542d8c7233142978842a0b30f3482c542b9686089a9e2c58b0bb24f1436387b525d133be0348af512222b5c2bd84d30d650e7639b846f19de0e72a14cccd1282163c0cc80c30b7a0d040488cd511e60c9c2045427a286255aa11c67315ae508c57a54258cca3c42a11c63b2156211a113c00f044e12a4390542189021e9437a45b58f9e498462a8d4318f615641fb819d0122226c4668b43046a11740f7882a88bb15642da845d0951507e0ec8bfa895f004469887371f2220fc25789f1136a25c455b8abf145e41dc10787990df214bc23c93fb14e230ec1518eb515fe274c52e4c3b86da1eac49189271126039462c8c3b06714fee107836d0df211e483b852f21e239f43ec941707f24feaa0bc36d112e248c3d5806323ce0c7c87653fba27a1eac4918927112e224c2699145878610c273ec20f06da1be423c90f11f721c7438f885910b615640ce8c331962391417144af80223e44698876f0e6e45145168ab520ee1e643cf879d04f24feca0b8e7d10ba0fa43838a5b07aa214c25783a49cfb1f344b689b113da194c73e8aab0c82162c40f885308861b3273ec7d50fae0db410786651cfa3c440728c58a82f216442d865307d21c1c52d83d512b6214c257c3a302ae056457f8289051a12bc4fd53fb945a0db455a820f279e296c537896d136227b4a0b87d527f621741fc8e7d283b03941e1833ca7f71f543eb896d136227b42fb8857283a39f485693faa83b134c332843115560eb43208852a82f29bc42c885b0ca60fa40ce83f7282e4a3c320858b0d8e1b344ad941b8bce50660cf817503b5505e32985f70b664fec3318aab0c8250562c585d90d8d4fee4b689b113da22846488f11063a3b4a8a2c0111a621cdca0a842727f617dc8a289c9131a25243e78e4110b231542ac8ca70f76325c6a1819d05ba407c0488ad71daa039447990e70812391467451458f9e0db442c926118aa45146a153fb8f9e27a44d68a2b10b2315492f8d2127f550560088737194e350c3e7885918aa390c69885f7259a2d7416e819d0ab200fc3dd91451392288444b809107ea325c63588cd01ca439c11a51458f760b742ac8fdd0e0e41dc1079144a81f0b5c3c553fb9a8615640ce870711e14cee3188dc51dea224c44788d710f20a1c99d53c58b16176433d900125d21b1a74ec7d91d394c761079134a62328ac6758a42a28b30cc37c879d118e233c22982d709fa2c8a895cc47228a2ca27c8c011106537362d3833c9a2f296c3e78a5c802320c400845cf8cf617642e74cab8dba1c72270c5d709c2174237fc4a11a2e373205cc3571475004600880b915a2298c3b08763159e1cdc0048a3506da298c1dd831b15122b144e0897d13fa016c526822d1d6a2cdc19b8ed52656323c71d820301aa03b478081d9025e177454c8f031956411c8ac888e8173004437f87af0ec602e47c88acca0c7220448890629f23297c18d83bb14621c1c6d5c39310b634a613b8d288173004437f87af12861d843b187370171153e2a784d6817302e46d5912a9c0f0eec18d83929b5717dc6d587cd0f2209dc7c88ac30776381a7c8cdab1c821f64988898d139228cc50e83bb07fe3e4470453119c823514383839307764c72895ca5114b6287c5298f2109420db44e8899512a2351451b8b0920fe410c202889b04731b7c82340b981722984519823906da4c727d4c22b1f5102e689580b914b544ae004867b1b561f343c78ba90b9a175c2ee89ff1fe2185a6d5d3fb10b502e66a28e410b6626544e88a1f146e08b4584907f069610140768dab0f9a1f643c788910a262ea445485d316da175c9ae867b124217d405c81110205418e26a84d70a4e15f237fc73700221d8c37f8ac5159e298c5688acb146a0c6c1dd836d066e2d042d18c5e8dff4c3c831912b262228b437f8abea6234f143e7931127f72b8c3838a1c8dff1c1c98840118dfe00427b9d40f159d3d263188ab295b7502454347038832105c00c8f48804b1d843b1801127f61c0c01283e9082e106412393910e023dcc3498adb03f9009643486930d2a00946a5801a804b1a4c34786951a964c5400e8024a7d3349454b4611a67e1844a0a93e91f2e4e2aa0ad3f51a4a211c25094098c6229f2012c025127224cc8748ec0a7234c545884f7395ca007488c89fb1e963b3c49c893700921b6c5ad939100493d261f4841708321c02572cf7315c91c0688c89fb1e921c047a553fb8ec6004438193fb25d2352ca0994091bfa1044434860d0d2a0eac00d829ca813504ca0083e908322be4a0454138d262c72a04cd4b053a44dc1d4891b0c1a2c7400e5401874a183443453fb80f63c4c33f886910ca352c1f4841910161fc49f18d0b003a246a9faca8709422a5a9f4c847158628cc5438a4b0db6410a9e6c7f1103d00464188010a77b4b240d89334a58f185c30981510a0e01f28a2c61d22894b060ac8b11205e0e9430d92e9030e14dc32851d382ae256e817895aa2cf4ba427450a987a236749fd495b80260e92274c6cd09d2) (ReplayFast.packedGroup 6 0x45c00884af0ede00543d882791d4a083410282e2a4d747ec6cbc7b110a50b8e42e83e905c62d7c8f4943685c70fa4468935a840b1ec413c8ea50c82162ca1888530d0219f45af82050fd247d497b801b125d08363d882791d4a132439b82e3041a365a921c0191e95365e51489c9131a25243698859179621743ed83e9248618bc3198cef00120a8c50f807d07b247a2106c2e30f6209e439b820c814b1b4c83b8373066a02947a883c30a5e3a6a106cea50992365c9c686d310b21f6ca21820c9b2f1b4c5ae9443271a365a752c7b10a16161c3228546841b21741f48bcb16ba1b4c3d88ea524861874317863319de265c10682b71ea2169c9168e430679490e35786ad09a6225c486857b090214ac37a4ea594d62d7c8f48e7d8012295a6cbc6d3107e1dc49fd48d1a3d2375493b42e38f621cdc320858b2862214c3ee86810cfa2d7c10287cd0fd247d463b92f700364d247a54205903e1e4417282c3062d005608b8011095e1dbc264801512d227a44d68abb040a2aa49428d2718a6211c42c8bcb0d5a0adc3ed852b19dd081651586a70b161f741028a6d0b161f744d689e912d221645e5885d0f9a1f6ca24867b151e163ca1487150b7908164d689e90ee20dcc74f885914b21f643ed914310ba0fa41fc8ad7112e234445a91e9075a211442386390f52082c8b1833d01c6071200ac117002212bc3b784c90e6e00544a4898d139228cc1028a291a4e36e46298e7517961e9c67742058da60814510858b0fba27244c6894910b21f343ec87db2892217433d9429144908164e4898d129221643ec87db2146081442e4015822e00549c682e298773d4423c8c3a85c739f400a86d3022e0044257876f09921cdc42c87cd0fb21f6c5ae944310ba50a47528d9720fa21741f484c90e6e0b8c54b868d0d2238c495f9167a3fa369a6cbc11710b21f342578d9720fb01e49354d978e6e00443b784c9022e005473e8ea50da62d74a2188590fb61f6442e942907d212bc3b882e315624afc9fb88731ea21e64297847919f2505c902818f1b2d0b8e369944305c53a963698b5d288621643ed87d910ba50a41718a749cfb005408b84af0e6e4e3473e401586da12bc008876f022e132439b8ea50cf6005473e944d0da6510c5ae8bcb10ba50a41718a96802b02a405689dd04be163c00a88589cfb1b4ca218b5d0ee241f473e4ea5802212bc3b7811722ce3a9439b944d0da6510c5ae858b0fba21645e5885d0f9a512453a92432852299a921cbcb0e6e1b4ca2184c90b660b8a8b3c73728793a9639b86d328862d743b88ea520fb310c9fd4ea58e6e39f6a2686d328862d743b88bcb10ba4fec102cdb9284d045e00884af0ede194ca1c8117286208144c98e678012296a4c9c7b128660a441eb8943264e490c1d4492d87d224b49d742058ca650c410289930012287a4c9c7b128660a441eb913712864c9c1d481571e9508161b68204925b3754a19439d8382458435a852723c1081639b943d0e6e5134369944316ba194ca1884c9040a018c03382a3132e08341588f5104c211e41ce86630cca43b444b85951106014406c85ab0d5620ac0618118873b0024a198a56840b1cdc369944316ba194ca1887b1099250940048a571cfa50cc3e691aa822f50e400884af0ede132439b839d13da26c44b68a2d1586045c555937f18a6198c33288470f4a1e9c496820505a60d8452242d39d4a216c16982dd04b1081610286f30b6216a40b78c98925b26c44f6889728a6324208bc653123229bc1b981169233162c3ee94490f9a20343f387e910b627ec1f481d1089642c436647dd8f6609e4a2241178d4e25b44d889ed0ee2132439b85f7084e450c85181170b6629149f9885b17221f740458dbf0cea209c4c989188fbb22843ee907f125a209c4c9d42115e9045e851914312da26c44f68a910ce219cc2c7899315ea508c45b88fd05fa0fdc219885b038a0b7c12f8117022a16b4733893a9327120431c8992873b50e400884af0ede132439b93c5129226344e48a33073a28a433186650c6236e46298e750f4e2b5c44b945128aa2bd4486907c873b50ac2c586a713921b4c32987370bee0e74a22916706ba2872a15c58b0d4e27244c689490da6194c39b85f7073a5114a159167944251248b387cd054650ec42d542b9cea36e48a190a32876224c57a8b9111be2b5c180819108654f169e29439002212bca15876ea8ab198c3328631112e3cfc4239453921a05aca1fc57b0d6950ae39b944d0da6510c5ae8771099250ac4fc8ab10cc61994a128067132e083437c8479282d50ae86e8c431b721cdca2686d328862d7426485f7284a50ec5c8943ea84b5134369944316ba197c3318665284a50ac44d50dd815e02ac86e89e4a8a3198c3328ad715ea513e31b83c9108d4f16008876f28724f14257544d84561f6c63b544b8a621bd2a24c58b22ce1ed4800516780fa075c8b35447852201f2a22c7b30a16510631f854697830f245e088469b731e946dc91e0a78b1cdc369944316ba194c3b8943d28824fdc1b68e7d27f641dc87886f90f9a1f6453a852f08f24f14a0b8673152d510639b86d32882510e020803f0e4151062fb86a7188650ec5c886d3284239d45ae84c9287f508c171c6d32842310c5ae820f20b21be457a8c6b111e11e447e82271d560b8c43c543b8da6))) (q (q (ReplayFast.packedGroup 6 0x184a496c7b10ed61cdc49689571326296ca3ace9f10b229bc3e6831510a6207c3c794738a662d7a4abc7370ed61b4c7f2892d10b21f344ab888b0f62185c309850b0a224d948cec58d10ba21643e68bcb271a1b4ca218b5d233a38247b293a128fa28ea9d0ca7d22aa4d2623f8e18a33b46748e349578da64e82496c7b10c3a2bfc320895715561ab442c885d0aea1f34800892c92af1b4c5ae9443274219049c68aff0546187442c885d17961f343ed8c77277e255c853d4751ec9255e9c68a57149e3aa47f18956895b3e443d88653095a429c94486410fba222c42983ad16be29cc9a48a5f06360fbc6d550a7802212b455c8ac11f22194c00a876b214e184c5d486130a16185c44587b110a62d7c0bc85d726923d72853c65315fe085452f90a71e12216a853c65315fe190455786650cc61b4c4fa89b90fb62b5c10a8a5f0ed62a1423f89b912ea1cdc18d8e1898ef190457f86450f6231da70cc82b214e1be210ac3110f62509c1eb8214895b00447c886530f6200543b584ad1c324a1c32087dd10a649ac5af8a590c2e29b49ad947182723dc270ccab50ca63864a398653286a29643d8947110ae4de2a39c653286a29649bc8aff0546191455486650cc626b44f487b104961f3442b87db0122237c180897314da31de80089430b1925ce1d78369085d12b639b876b0f6212b43298973251e19043ee8fe510a6209c1d68b5f132624b46d58a5a92e7194c3698fe50e6e1dac4b98c76a7f70c6c52951558636295a63bcb5d0da651e49fd885b0e3a31dca32912505ba2a348a08c33042251ea4b9c6530da63f943b587370c3a25cc8aa93fa9fcb1ec43b586410fba214c4a193a10c2e05e403e82bd15f6202c3f486cd033e4d42256c6530b6651dc4d8896d150211fc70c8aab0cc651cc41286d70b5a16a435491b5095a3f9447e54738cca198c23f86531326296c4b689b113da1ec48a08c45056a51fc42d8f651d6e51caa3fc9b113da194c3b887cd10ae47e416782db28fe222c30b86130a1614449b289faa8ff18742d485b110520ccc1c954778ca61b4ca218b5d0b6617dc70c93fb12e651e442d871d18ee067416e855928ee11fc8a08c452016079415a8ad71c8a3adc2d454798ca6184c28585110b1a1ec430b888b27f61b4ca218b5d0f9a15743ed936528f2199423f9141188a402c15a947b15ad51f65ae86d32282311415a947b9d6e51d2a3cd027233b0c2c40f4973a7f6194c36993a128862d7430e919d10b61c7463b819d05ba156423f9141201616a40f28972a8ef2794450519d95fe0c4430e86d328861ec42fb88570aba1f6c8ce86651ed61874369944315ae51d6369944316ba11fc8a09473a14e16a28ceca5713ca228423f9141032e16a40ff8829072a0e641d6919ca7f7194c36993a128861ec43b889d914fa2944331866527f60c6c415947110ae100438e888112061172a38c31b1df14fee5288aff27f651be5718a3aa7f70a8c332866313b21b4ca218b5d107e1f6c4408ad7120624a418d882b08ba39145da81e518ce1be429787aaa7431ec4a13943307ae0c4414893fa9c331ec432093a110a6222c30b84c502f2175c70c8f5ca8db362c541546b988e2afaa34d2eb10b1519e7048a48a8cb02bc05489dd0942135a280c47f0da62ccca10902320b20824635888f120a3aac280882b063e21e4232c49b08c9518e82c820918d63aac4159461865e16b23eec5890fb9517e23f8cf089cb18d42724eb188fe3ac24c2c5b10b52039464c4215852244dc10a8984a8bb329c62a8d4305ba1564619849b033a226c46388cf119632040f6823507fe0b5c3cf82a70ded516e366945982ea185aa2ac94328aa006a90ec0232439515e0ea85f2a8ab1fa49ae545395764a1462f428f98be295a10ac215051e0b32a28c04f09b151261bd944583b2113aa1eca5b28772dfc537543994a22dfc532542b95762b0c8dc8a86a253142c8945429830a01f24c3c631130d4636960918d0031509e289894322421252a12c07924d9508e0a8861aa82f448400d53fb859a44dc0ff8215228224da67cc1510c2d005600a801119f21e6455c8a3110e62b029e2cfe30d5a2bd42a69115921e1ac267cc011002a2b0467c8ac70f9e2ae4518872714913a96320858b0d9a214c363817f0bce185c0ab81da99f300443b78f9104f23a9400a911516be214c4a18aff0c8232d467c5115802a28c45398ac114923dcc88a4cf999f2297a9a4d43307ae0a4489b89851b0e3b741d481571dfd48ee71a923b130949de0ac92c116fa0eac3488297003133e648c8cf89b9b1ba4677c3f7284d32f60348af512222b5c2bd8cbc9233103420793348d632b5c2bd81b90d6112be83b8a1e867f47f48f442e388ba083619f882a822f02ac0568432802b12bc008876f022e00545168ab5041a1ec413c8ea505c621741f4800911a2296a171c7b10c8250c442986810cfa0eb480a89fb2242296a106c96d136227b42648ac3041a147c3d9850b0b0e09e42a387dd0c3a2aac6938c5310b221747778918841b2b0c4b689b113da132439b820d14de0b8c555937f1a4e314c42c885d1dde1e9448cc7a705c233ba171c91905c61e64409880510ba21148bc8c4e85c7162c48c86810cfa21644fd87cd26a508361b98e9f14b621741f491e9075a21144238205a216083c6e686f8802b) (ReplayFast.packedGroup 6 0x1e64165884b278e3d22844cad1075a327c565888b1622258c8449454a16342c4568428385064dc60088015157a2b4453b8a63228e1e9c3d28ac50da62b3c4e0897d13fa4dc4544847f28c645029b8ca770ed628d46a98a4c850700549b893bd002200549d08ad11c3621140b98a77078e2b149d08ad107162af4369897d13fa1cdc2fb863918d6227c48293bf15962af43698a3524be0a0a9dfcad11c362af439b92a58ed630ac544428395a218e45658e1b157a1b4c95284790b422d0437b81e905061e143c487d109f94ef6588888b12c60a646c383a9035205446eb9454a6e34dc453b53a1a5862b429b8c61d186e2b429a4c29107512d7632192e91bae2d7414887e70fd2489c0ab83a8a587386c4214b5d8522509c76e913712c505e65ae8178a51307fc37c4ed183623b42935c85319f22e728cec64110a620448ce8b9ca47746c40a891f585de0e928cec64128b545e66678a84a27f0f448fe92e91bb1429e4a08a94a0fb0c343f49178a04f297c6498a48a0174bac67b4f098f62250c78488530c323e1c9b8937d07ba4d42784c7b10a1648b277cc7c907b6214a3eec319042905e63ee87b100fa05e44294b5d8f92214c1eb80770c2e3d7415e888b2862250c3c884c510161fa42eb86cd0d8e4d440e785f2925b1eec496417982f2185a58fc5751f6924b6369831b01c60dbc4158c971daa439c64c4901a3ea1e423d5c01d204d16d68fe840d089512b6107836d042b24044154015842a12b45638ac1002a194c6c54015842a12b45638ac1002a297c7848d42802b00543b58f91042a12b42da87aa91a3227c16b47ab9f2212b410a8cf9173a214c1ea93d88b6b2b1c5428ac115fe19046a183e90f563c2452f85b50c1a1a343488b1f26691eae94492e68b6b19148fd8aff062219041f48f732712256a256c011042a3e4400a84ad0ca64f9c3b587370b6a194c69888d110ba216468b82e108060c6c3d589ed136225b455f87d508fe386456b47ab863621746c58b5d28862f2c4f893491ec916d63b587371a62092c2da865311a21eac4f689b112da2afc64b8c4510ba21643cc879f0f9a1f5c3ea8eb1125a41f4555492d8cfa1a0442989fb23f60c2c2c4881e8f57194c468883f1b162d74a2189f1267e4504622867b056a1eaa468d46d150116d62fb861d15fe1904151892c895b08547c880150ed6004439b88d1095a4f4439b838b156e29fc9508ab513d234c42fb8ca718aa362c6a182dd0ab2126c61988c7119e184c64084f705ae0aac3c144ad8e6e004400a876b1f22085446884ad0b6a296c55f8a8112da26c44f68d3108fe450464b8c450f3e3be45558c9b863608247588c9b10553be63cc8a5b10a60eb418d913f1fe6284c1f493af18ef0dec0ec8b848b6b085439b8011002a1dac698824b0b6a31dc2fb87cf2886402c6c54c778b6a08542568737002200543b58f9111a22974698847f188a31dc7048a4698ef1e6452e8971136a27c418d8ef91c32215c2008c330e3916d610a84ad002a1dac54187cf28de2942256c737002200543b58f91042a2344698824b095a2a0455f8c7712da26c44f6914103fe325c622885910ba1e643cf87cd0fae1f542da8aab1d6241f63198c9109a60fe43598a6f0aea509263bca810e6e25b44d889ed08fe45040ff8c97188a1e643cf82091d6216d455586330d523adc63584d9110a3aac81b804e8b6b2c4442983d7002647ec30992c702ae162428193e3126512b67c88737002200543b5821511a212b4a368d8b1a6220fc4f889b512e211fc8a08c45267e1e6415a8613175216d43d5caad1d521eac75889270c66224a2dac8530b9a0eb42ee940a895b3e4439b8011002a1dac10a88d11a621dac12587370bee16d463b9443095a1f3c805d45d1a1b11fc80544ad96ba20fc4f88aad2282311415a84ad0c6618bc74d4c778e6e092c3b585b50bee33e45ce861710a6055c1d683d523f6162436686c7036a076c2ee92e127ae1f3ca32944328b916d654189d9133a33e45ce885307aa16d453248d19a62092c2fb861d15fe1904151892d27a2092c2fb88d1288612b49c68d8b10ba2f2c54190a714b924b6698838b125a27a455a92a114fe2adc554885b25761c746c5866305ba126c6198957918e233c16b8c80925b23445ae9443095a4e346c58a83155a3aa475848d193da26c44b68a8124b22afa256cb5d288612b4a218b5d08fe402c2d4882911a21f3ca2e48d188fe16c45568eb101c638642bcc57911832214a2844ad93b22a0c53e8d4318aa329c32f86630cca325c16e8881112e31ac48184a908ba11e49c342159f2212b44608215125a1ec413c88d112ae142ca178d0d10164b0c91d49578f6247ec8f489432779085600a88c1095a3e4410a892da8ce297a10ac215286523062568f91002a004449688c112ae29647048a4292af1ec413c88d124d601e403d942f101649b2468caff0c164ad2460c9571182234452d87b128e923063b588d10e6e31dc42c87cd20fa1ec446088590fb61f349c68bcb10ba1b4ca218b5d233a16340c48ad7274251f49df9425862a207a63bc8d112ae1ec43ee885316be38424cfce9f14cd234642c885d0f9a0fa44688dd52849264e8fd885292af2bfc30588590f9a267a496c4ad1f221ec400a876b002224b4a1a8a591d3e216453687cd062a31dc429881f28e6)) (q (ReplayFast.packedGroup 6 0x6c4c390f687c31a54349861d1bfa182c1d28b2b082e13741f0447d82f2375c0af80110fca42243d887990e6e2194329867f08fa1dac24890a1269d124652c8a5b0da612ba23ed38d092225e44de8ac3157629d45308a8724f22a5c36986f723c20da418d91e70b32166c104847d15d512468508ae1149d087600c801d225105e600887e5043a1dac0bc8315103e12447528be10d261632248c07900f64f4a0bcc703043a1dac00887e5092205e4a09886510ce1a54a2a8afb10a61e4415e91c495f72bfc32283110b1a207a0bcc0110cfe19040bc449180221f948448703043a1dac76e8fe521de2f8432986930d2a246ca2a93cb0c3a123c7a480190616207c248858d05162bea76ecea50021246e6678ac2891f144c2474703843a1dac0088b030fca105c20c945521d90f8600c897b186e263a10ec0110ede08741f087e51fe25154381921d2826219c1f4841312352dee356828e8e071f947f894552002160443383e90826007448d43e1915e004210ec0110fca08741f0883315fe2c0c3c891a728aa47121f0c21d00221f949e9815107c21a4c381886695f701e49e943e1802221a45bd8702843b00443f280771dba46ac10e941310ca219c34a83e10c16214c15e8afa87c34c6400e89f70032471c8f98e3f125d08760088ea523561f9476e821d07c2504c43288670d2a4cdc00e80191e9146ae00887e52355246e00c891aa2533d7c4bd50b18032007485850ef950e2b6ca1c50ed8832422443294130ca6137498950b1a42e27ec6678936a1131a3c4324ff1882a1a544354fe5952e3e469c58a6716fe294a7afc92116fe263a1ebc58f1fae4a149bf8631276227941eb4f4992f624844c7898716fd3cd608380449d4b1f947ce4e19875a0f5419b8dab8636298a6cbc0dd15d1326e0c681c4980b20a47694b5d8da62cc457486f492cf18bc2d8492d86de281248ac2ed03f60922443c159013915e641485aa844f0fbc1d7831b1b5502de03489150c79005631f85850d8d00460088737002a2b145678abd0da602dc3298f910af21dac113831525aa19ec3468691244e1f745318ab3151227044be89fd188a1e64425851f192e163456587e9103d212e599821119351f761ea840d27120e92113c01514ee15e43b58a89049602dc3298011157a2b143698acf138225f44fe873708fe089c5599141188a3f8c75482b518d6223c44382091d5616b406e80e312cd089e32982268923207c7af879285072acc83c8ad0844f19ec96940b78022005455e8ac5159e27044be89fd0e6e089c1418491156615e43b58315151211fc3ee8a631096184c30b8f0917522b2c4968a1b06f62c7c1ee8f5d0bae02da58fc853089e074c5ce484b862a187457f8851109a34b492d8a1b20020dec5f9844f245607349138b250ad6301499147dd8e6e0f544258acb24d61b4c4e0897d13fa187457f82a324b115e600a8acf00221cdc51a836d157a28d41078ac50da61f745264491802a0a0c1138011157a2b1456789c112fa27f439b8641233a05e41ea8b5f1596298c2c486cd03b224b450d4283802a0a0c5318ad11e6a124400a828314c62b441138011157a2b1456787370bee15e43b58a8908fe2d7494e8a99163e37d25aeca6306360eec67f8a1a8af32af456286d3138225f44fe87370ede28d4274858b03b21b1c50d85d915323c0c415942118860c9c1eb9323197e11e4070846588ca31aa1ebc6d310560c9c19494210c7631ac48283d715e233c48774491802a0a0c5318ff115a11196755925315e10a0e00a822700222af456286d30506119458893bd111647f44b187b3225111965688abd0e6e386c95292948507187400a8ad118c2187400a838b15a200445628acf05062acc9778abd0e6e311c3699421138225f44fe90231d622a243b58a35252e083c23c90f126750a0e30e8ad116ba4b0a113c01500222af456286d3050611941138a63075a2b3c9d2831b202a0cdc51a91e714c629dc39b8c730ed62a244e0897d13fa12447f28ab30af218bc64d449194c60c6c4e0897d13fa2b2c41585a324b10f5e23c85a110560ca41938af0844f1194141801500222b148fd87c707b20f5c8e68aff1622258c8948279159e4e9453b8abd0da6089c55983d907ae473457f8b1112c647ec3e385891d4a004c2a38a8902ae140c248914088cb0a0c00a8a7700222b3c562919d1566119470c93a51b2e089a70cc01500222af456286d3159e187457f82a30af11ac66358af5112e243c0dc943e8af32acc39b8a6314ee27044be89fd274a4c041d7831b1dea38fc6398ed50ed633fc5748209151238642bc898488cb0a0c8ce8015156629dc5678ac50022212c35893a5044f1cdc55e8acb159e1eec36989c112fa27f464b82270c6631ac4478f490ed62a2423f914104123aac2d680dd0c262bc427b84649e932af44e0897d146a4b9410784790b4e316419c831f10f1089e5658737157a325c3dd86d3138225f44fe82268d6300545658a7700222af456286d3159e27044be89fd0e6e187457f864105462acc64b93a5044f3bd492c8a890ed628d4972820f24be11e4672941d0da631ac57a90ed11f62bc448786b10cc2089a672c7d10e3a15649e2484b8f624ef4a138aff19ca4d22141c01500222af4141884b26e13396307815919ca258a425cad1075a327c56590b12112) (ReplayFast.packedGroup 6 0x2a4c52e9197148d0f5e00880a507ae104423284ad87aa500463e886688cb029400883d708221cdc1f081791a6217dc23285b9095a21a4329938d1caa25e44de8ac3156228cc2c78ccd132e497c5a68a4b06c203fc4d783231e2112b62dc84110e6e1dac248937f15b6333c6e58cf688cb1cdc6988abf13e225c45498ac9155a1c0c9dc84e12842163c2d5847f0ed62d345178c4308ca194c3578fdf0d5911964358ea9148d0f5e39b8011014a0f840bc8d3107ae20fca09846510961dac25686b10d2a330496d91c68d6321b44348e41082a471c4fd911900321ac47a544ad895a294a425c3e10e6e1aa442588519a8a2502425ca8d12ba26845298a79192e212a232cd31157e27c44da897115262ab42708a5d0b1e1dac7298a2f20ee083c75a8c3a87af1cdc00883e102f234c42fb84650b720f5c96d8a6087af1cdc2dc879b226a311c64f911105660f5a232c9f1136a25c45498ac9155a1c0c9dc8a5d2842163c42184791f8e422c3d3832708c9078654789e912d21cdc5548b1b14b210444288a7f0ed628ac59586531486497c1b0822d03c12cae43587cd262121464f4896919ee12843e687d10e4221ac329885114852c6e39b89ad13d225a47e38b1b14fe1dac5158ff50ca62caa4d5c361045a0c844d54b2b86da42841dd831b1d6a2cdc3d08b2a9feb28ac521931106c208b43e68e3b1ea30fa44354b1b93d225a467b84a10fa21c845218321105616642cd8b1b162e19846b54ea98f9a33aa660c7f3223521466b58fad16351c06660912a8d630c844d746a993da51944ec45b9951a45bc54b41e18e4216e45a085bf06460c9407f8cd4814b00441f081e102f234c439b86a90ca61a4c34a867f271a1c04264876b014a1ac455a8a2b14da2aa4547925f0b1e33345a685bd094a214430e8d4b262a339600d801d125d21467f189ad12d24a8c77a86af0d5a063429393928d6334c433f8653014a390c34a86930d6218746a59315003600747a5820f21d242149fc46b1a71a1ac45c18851136229bc55589fb0f76325c2c782cf278a16f2428cb83271a510c64b858f197e33147a3847920421eec57646b195222a344ae89a114ce289464b8fe324be265c67286b0814b390c9c68d31156e2afc4da897114e22ab45178a931972083c7f1858f107e02947a890f1169a394c18f847921d6476c2d391148e031cdc00886a90d2a1a4c1f081e110a2352c433801b21d91aa60f086a90ed6004443483e9082e1064a0980190e011aa600883e103c21cdc43484192826214443244e1956e2afc5568a8315264cfc250847f236a1aa49b043e18d1e13841f049978f3e265a72acc4719e2327c3cd9135005e14b41d6817305660e8c6358277120a1e14864878899732b245388703186d2bee0108516929f2ad453f8a8f148612842c7894f101b1c841a1882a8e074b745644491988e2a1c23f9344859b2aec150cc3714d907860bc801103c20a8433f86410e050a860088179059a13243b582a10ca61a3c39b8d31101a390c9c68d3114b225444ca8a5b14ba293c52b8a532572124450f92ed1fc6325c5a6879f24be43ac2d386b0901b0c6c7fa831b128212b618d84ad14490a8600881e1163a0b3427081790e062bfc151876b0e6e34c443288690f9a1fcc40683e90542390c4a8899514b6274452e8a4f14ae294c8e392b9143e42b40c48b4d24be3ee477444e1a1121384a0988690fe64cca166c01103c21cdc0bc8d310bee1dbc1f082cd0ca61a4c34a933f10a22bec65c8ea51d5239544334ea9a73e2ad272accb91d4a39547544ea5a5b629e272acea51f5a33345f89229007a0fa442983ad06360e4c1ca882b050203240b38e549d5332e49c68ea912b226745328a79198a415c6394ea999724e347528ccd007a2fc43dd92589d4b4e34546895d13423aa44254cb994b6294c52892b918912bee57f87c915f521463e687f313f6006c00c801d242e24dc892892e859b00443b781e10e6e05e469887030c3a2bfc15183111d4a0a863818aff0f921cdca09886510d21fcc323864515fe32e40d4861b25c2351428b882b00460a8442882cd03fe31cc19c877f14d932e69a8801d19713a9652c8951132a274452e925914a11c0ea09886510d220143f988531aba184c8d384e99ec2145a1f0c68f2112504c43487f307c2036a0f0c17900221c0c752876b03c2187498b934e83c3162c33f84e927aa179ca2c81e09d4b00443818ea50cfe1cdc8948ac315762a1c54b8cc1224944a600887030cfe05e498b861d0c2e00440bc87031d4a4c5c30e867f28262194434880b0fe606a49ea86cd0032515c0ad4edd8272504c43288690fe60fa40d48bd1238d3a9633f8b8f21120f8499c94130fe6176406d470382f234c4008873708fa2ac45648ea51fca1c0c3b5934e9d4b1a3c844886928261fcc71883e18d1e06b40d483e10c352cae19b820318d620ac7a38ca08e072b0c2c78b4d1576325c4fc89bd12f22a1ca15927909422f4c23f879f0cc21c8416f938715ed11f698b93b1250a4b743cd914722de29aa1f0c4e11f7905e600887e502f21ec41f088af08f913760eb86cc88fb00447f8879910ca1a4c88d847d1c6112be1bd844c88fb42848e343e182f21ed4008847d07c219fc9e343e1802205e423e8dd702a22bf43f287b10f322194349869507c24dbc00e89f71c62)))) (q (q (q (ReplayFast.packedGroup 6 0x49e41be837f0012405c50f8a05276628da93cc83d24a60c54733926b8c3a49ac2ef85e31a0149ae30e800914a6298c87785eb222b31045025111a3562af27e5d1151f96444292dca5b28762b0a864ca4d1476432451e525995522acc5148aad22a22902929d22924a61942914c5452451494e0c38181089d48a629e8822a43b0eec6734d018012340452c5201801247ce95c8c3f1409476e54b8d451e7a2aea8e6c0cf0259472e3a18a2aa38b4a4493c435f804a20b41af4d018012287c5288a0508fe340441485a8a3572a247818b0aa34b0d4c1b58a02a33b3b3c00c92bca32f006449751798c2e184c5d4930ca2570bcc124512994c22b445589127943229d49ac8f0c814b029450c50899532310450d4ce5a6f22af2621c47f15110f8600c8ce486bf0d7c01283e117c2296c3b48767188642c40044c4394b600943af8ab50ece2a0423f8769152200245c08a13223630b69e78a5a86bf00943af83e117c20d7c55e8ad114c61da451a831b0776339c1a98a4c86bf00943af835f15761b4c012875f0ece29843b48e6b0636163c9718a970bc642221afc0250ece30b4858875f0ed20d7c4b489ad13d22964515831b07763e84508911b14da4d6c1b286e886bf00943b383e1185a42c43b4835f224e25444e88a53143e4ae44ca8a51149e11fc62183650b523c8431c8dcca24f1da41dd8b1b134728944d18a668a031b4c735435f804a1d9c85887710e6e17dc1af895113a2294c4ca8a511e4214021afc0250ece42c43b48d4522363cf45128a3d06be282a88dc7670ed2016c1bf81d90bd204d4367913b035a4f02875c36b19cd30b68758c2ca22b2994a048b7ea223432453350ef94a629448648a56a1db163c5125089a1121742875c02507c22f843b487670e6e00244a889d1143e26549d88a511d63310c36994211d6130b6012875f07c22f843b4943687c330b4012875f07c23df655a8aab157e45bc56143e187c200943b487371efa2b245198ad11a42292a7bec0250ebe30b41f08769286e00943b483e1185a1d9c7be800914a13df639b80250ed20f84616945f001229721afc3ff06be3df2864c65f199d3a96010810c985b00943b390b10ebe1cdc6168a79152e2a4ca2f8a8e985b009439b87670ebe34c46168737004a1d9c1f08ea4a163176c5cf90898b9a2ea476e505794462a0c6908a3aa0172a643e78a929d4b3a945688ac920162a1a752c0250ebe34c43b3873720ae16cc5e98ea514a1415e012875f0ed21d9c39b84851fea411e23f92b29feb2a0c3e78a88890b4a8455e43e1804a21943f987cd28260f84434875f0ece3fd43af87cd1a621da43b38737208e12146988c2d957e30b456150478f9a4dca242cbd309093fd620a89fb242e006c00c801d126e43e449742c185820b1c2254ff1963a4cd27efca5715562a347888a409e9728e4788c6db232d30b655a8c2d150137d62c4863f1be93b7630991cb0c35365e0728d969d5303f41a44e55945a28bc36d92db1449372e6768a069a5f15ac28b4d1594e20d745234c7d9282299a61dc0a125f52dee61f8a02965714b4a254b1b8da64b6a583c8b703892bf6974861295b74ba48de861281a30344697861b0a6e185a4d5c61d2349253e1908d149097068c0d68134900b142c583461194c22a5c8cb8a4a8923151430940a598822a5a012c011014a1d840128ac1150a1244329868f25cd124600880a5092220c4012884b100a20c43f287af0c21212ea0980108c23449ca138791266a0a644a74491814a0094560801109221d843478a950ca645e2248c02514be02943b0876314622b04008873707c22a54a098a49045a0784539886d266a3fc43e687e5263507860f08ac0804b02943b1876100b6004424888311096194c34986950d1e19fc2f689ab004a1f0c5e28151135e105c1d283ad23fa05fc0c18611070a04da4d7c01b216126ae3b087af09c2505c858484b814a124400887610ec61cdc4258805804a2014432484b8fca1ebc89394270f22250c14c884b129e485c00c89fb2232241c01c8937124a23d4250822d06c2163c49d8c490336410c39188270dbe411c6df855d1135253e20c92c10131212e58980da892302944188011092219fc05287610d1e1a5434986532616253c4d58adb10964e2a4d5c84710862dec0bc87990aea4d524cbd37f2879253e8778fe52796212e667937e892302944188011092221a2380c19f02ea4d42358c63127951246052876300221cdc1f08be109222b0c5308ac914662a5c36d89ab1495124624880108b7314dc30d4491a82621943f987e51dba185c30d861d0a6e145c9e584151ec105e61dd91c6814b0044052849102f2352c6a044e98c1a40ba0bcc17910d113868908dd702a22bf20bcc417083205e2248c0a509222ae2256c7b1259112460088a4907c22b043698a950b1e324c52f44659bae250a1ebc6530d5907866a98a4882f3504c99a40a580221cdc0bc8d31014a0f841eb8ab5151e2adc2c78465157607845a0867f1486253c190876b14b2104459544659cd6296420884ac87af004405283d70cfe124482d8464892319fc8ce864116be219443485892401119600880a507ae0f840bc8d3108ca12443b583e10e6e13845618a61152e292c4d58a3289c319fc38044918cfe124430e8df5101616242c18ff110d6184c20984e888cb) (ReplayFast.packedGroup 6 0x4ec49a88a63187e281483590eea6a31a4c34a8cc1238d4d3e41692db268b4e5c54b533b8b460cda99bc019003a006c49b4f9186ce280a4e5c9cb1f224c6e4168a60a62b1ebc9644f91844e272c3298f91105a29d474f8ad09f23272c6d849a3875e268a7b2cef516b9272e41f89cb2762449a6fac82f14b12bb63b4881a939720fc735858f1f211c6664787190b81089e147835f15824c6c11393150da62ae436d8ac717c22b3c3d78a5f10622b341dd86df0dba0c6c54a858f137227d44ba89cb142e507c5428df522b23c84576888b0c2e123409c870d03fe0cec06e8b011eca2f42576c61d25d216ac77a82a315d9272e0718b8113960cea113c28f15824c5436d8ac70da62ae452f8a730f5e2f841138acea64731ac4478af11186037419b833b06ca084a1f6c3ed1ee14c6e1478a5f15824c5498cc6d3157220c45578f1515994c561479313a14e297a5dec58717794c2e07286330b554c2607285aa9d3b1cf474e488d8fae223237fc73f0dfd09763a5825ca5f71a9c65a52078b22481a938c34901fe03f4938411f86ce047a5c6c55d171932f67398cbca5db0fd4892518d82b24632889c0ad2225347e0208d1e8fbb0c243ee470790aa1c1a88dd11b1829025e056809688d312fc23452ad881a4ab28ebc22d23ad39d639c8e74a5cf1cf4a264cf98c8e33e235cc07b0d71497e36d925e80db1d5403652e58d1642ea971c6df27854b563e49000a5a70c6c9b4503d8b1640f262cc36d18b14b0e1c593a8a57b109c7de4f3d8cf63cf2382c56d0e09143e051850ea18f1484863406b859601aa6d1c37b1b453b661f68ed8a56702ac0568434a54b03943198cbea547198494bc1b90d5d4a561fb87db10bd49e636d87391ca6479c5a68c6b112e49ae3e982332575429e18d90a6a4b71ebc4a15259a3ce3a6c5ae521d9a6220aa8b9c5d122e6175a900c0f91dcd476e9cd8a44a3b34964555518b904637b42c6428f905a20bc1474e8990ca21a4a0987f31d11445653b8ad114c6445450d51019a7209ca650c59b194142f69bf8c5e9bc317ac6f050b18bd240ca820ca03128a26244e29124a0670e0441e4b35987621ba4d5c18103650a3e1af828f13562aec81985db2082305441e8a1906fa038c5258a3327ee2cd2820c5db0ba20d7c8588c2d8b1630b441e503393562aec561828f06be2a5c820910f206541064d5828f06be410454b8abb15863874819cfb5150d38762f2883d20663872820c9ab1b613cf62ed85d11c1e322a60ac5e906fe20f24d5c28f13560d3c60a910f06fa0dfc8588d451e7a296485e8a109e7b35148718f3d143e28148668a509e7b3cf490e8a24982b26ac147835f182a176c2e890b10b1630b681986cf0d8e06040d081da982b0a3c4d5834f182a296495c8a4f146e30b41c08d452822287a616ca5314b60d7c502904114a217942c58e1d0d9e3744432941303461fcc8e34c1593560d3c60a8a6f148a2a441f58321161a284c1c08c2c982b26ac60a8a6d14860fac19091010702354c5155101869e2a3c5868a10982b0a3c4d58c1523b2299c1da91010702268a880ca3d14ce0fac4d089dd12ba0d7c505910114f2476c8888a98a203162c70e86cf1ba22194a0981a30fe6485a819c58b17f61b1c09591009c3b162c36786c703024ba40ed80a1013e40cc41188210f6a200a60ac28f0d4e0d7c2f285e91c3a47644ae89dd1342299c60a8a3d07d6476c888918aa3b71cec23f8be126bd47666a28f3c93570a3c1af89ab14b220f42f28a5108fe176c52985e917022812871ca13150228b4866c36b21c526ae147835f107a176c4d585e90bca016436291d9156a284c54890cd150147661dd831b23b228447d08a2aa3b30eec18d86d31c3a4b6c875d0eb14491b1618a827304ea07dc8ef821f089e0b24362518b9e062a2454c8a1b2082293270eca091f6a282a618ca67140e433453249ab851e0d7c4d5435b87d60d6a4d5c83d0bd235144d58c311f7a29345018a39129a27344c88e1d22213ef61a88355140d30c61dd8b4f1862286c5038989138a387437449ab9ba221943f9841b1356317a1adc32106b62c32744c5df01b606a40d68fbd0c350a3e14788650fe62f84a0988691b62226420a847c9133006400e8f631a5e01e429b8e88851f22641478ab112ca26a44f28a57156629ac1f78a41224b0d44374511186ce1ba2680c73b19e1265e4cb8ac2851f22641478d0114c22b4453a935928e2185a680c8990d612c6e53291d914e122661478899069e0df41bf8e6716362ac45548a57134e28a258dcd45163634042e889ff0c2d34062ef92e30c62340258dd1db0c62480244cc28f222222645548a5715562c6c5464fb58da611fc39d91251f6a1bd43e6918a91330a3c888889914b62b0c55a937f15220c6c2c7908aa2230d7c41e85df22f122661af828f106a185c44c93b106364e2c3188f3d23dd226641e9111014a36048448c5f14a6197c42e8d8b10b20fa452e87cd089a2264189926ca22317ac94a911118be43ba7e5cfcb14ed445618d8c849f97321450d428fa4f23f2c1af883d0c3a0a3c8938009070244527e5c61d24b618747e585e3051e4454893d3cb14c144569e5912715a13f2e30e926b1f960a3e1478ab09f973f2c5298a6321de05dc88a4fcb9f9605dc9e580a49f9744447e59295952e4a44984527986be)) (q (ReplayFast.packedGroup 6 0x42e5618979143229d452589bd07ea37fc1d683c10786042c329929510be1f6465e410b8ba24ea46ac810b24ee4e441779136a51320b4944882f157a2b145448d550f324b4434f93cf2242250c3489226a7c73f2c52653d9908e2114942c7030f364a129ebd30d0c354a26417882d25122c6e6988b1b14de29149ec8ac2963734c496c93d716364f6618c83c506a220ac99d8846a7af290c51d8e331aa90a869a6916f05414a263b4882d0d3e20d49e786530d1a1a449b792890702283c9c1929ea5134a249c187ab27ab44849e9c79924f54e0e3188c3714ca29b49c189f6a51347bc5438e310da61cec23f8b610616279c944826ca79f48ec9e753d1a2de2afa9e7d34f26b6036a9e2c9110af52c6e58d8a6ca787088c0ff826ea77f17342e893a9096a4efa9bfc5cd0ba22ea49bf4a0f92ca26a44f28a6b1562290450783f522214f0661b8a4aa75b0d2474193aca6bf295c535935f141d4efe4ff901b8c36406c30b4fcb86323f2a864c5d11cca03448644c8386a2320a9dec2190e194ece51c8a4112ee280a9d4c5cd0ba211ac9bfc9ff0c3547161638220a35717345d48612a1931744732935b02193df61d183e785960f9a34fc835044e3df49d98f7d151a20b454b882f151e1a7c8b78a928d3f3df434f8a91105e2a3c3698835044e28f418c937f144a083c39e83530429422e22e8b969efb1a7c41a82271efa1044660941310d24e844fd86532232333c827933720d64ea27bec82f105a422c7be908b0d3e20bc2c790c9155a4efc52050c98b1e34c49e090c919d22932864c65f219241ac65787cf2779422e417882d2116163c8d591af9552441c52051ab8b1e20d4113869f105e20b484591c50c624f048d586310cbe43243b38caf0f9a461c189926d00f20f4c8d791e8a6ff20b418a876906fa36bc929934f240a185c03d80770f6a0f440ab91211046113c4ed858d1b360772845cab515864dfc522858f0632422a8d5d1ab187e41ac50d50c99d9643229e0ca43157a197c8278a1120d6501a8e2c58f25224f7c83591c4a77f0c645a053bd942a413c52353b995a24bac5618abb14661c9c525539182b2108c00c9391074a01ac4a153b39a96504c9d09216a75f504c7184caba05e0a72130c4a5195501464418c6b00a2082c13053a99a96504c88493a18d2a4e7e20c88688d3f20bc34f539783721aca65ec1c11f0232f299ec31907ea0d449385197882e2be420c801d232d4ca628984949c3f376c8178e5901a5378642e885907d21f3471a4d979b2e0cd234fc82d27d220b470f933d0d3e158c2b693290ad2194c41a82271bc211944a181510f32186430e927b158647bc0528d55272e2a1a6f0d469273e378483c8d8b15594ca63298ac515322acc7818ad10c62333c9948a89272f17ac3b384eb26d311bc662533d905a4fa44168e1f0d3e20d4113934f267a4e5c4169368a73f2ad49bf946a9bc33784535534f8a22508c2324d2595662b4470d8c528d3f387c4168835044e3494351869f1bb606ac0d781b11bfa0eac817861907ce01e40c180d3269d4e5e975929110b14da69b49397250e362c55b5397a72e29ac5938aaca72f41e46f0d3e514e1349641a8227105a4d6c6f09397247634c46928a9714964e6e18c89409a4b34942c7921d0632291452093e5148d48ee89087b51bae48146fe923aa72f27dc3d5921717be44626f0c82d1c3e20d41138ac515322acc9138abd15a218c465f908901aa4e249c98de115124b449c1d3831aa94e4e0ef817f24754e2655e8ac5146a385c43993838f3244829adc09f02ae185c30d85371bfa3c4c32883a9030a46349a7d3190a2e008c14e53198a260a6404c4e1f905a20d41138d4b1b62504c98c86530d2a00644fd801d0036485c02190e9269e387c66793370ece17ac27853199a9621a45f08af90832006400e892f1272261c623531381fe4e0a853c5e922753de613a827105ce09224e5ca111996290a113c227133e2b0452f89cb0d0219f433f933500223de485386d30db62ae456390ef861a1ebc3f4881a9ef3267c11389cb0cfe297c3298acf1d3e29ca4e5c99f14be2b0498c89ca9e5f3de481285bd046233524e5c99f262512b6256923e933f089c4e5899f0cfa1a043298f2f21de2a4432992db1426413c52250ef8da64d8441793ee9af70df46bd4f2f8cfe194c7978ac5275e2172797c6530cfe1b4c797882f26b621724cfc99f21dd4de63b49032933f267c9b9c85114a5267e416899ea1d71794818499f844e272c33f867d0d02194c4cf90eb152e333c5439361a5b61d9c9b950eb8d0219f433f8653133e4b6c8759379199e4d843af876714fd4d869b99360a6f320bc54753738bca162c8e1937180ae44ca96dcc1503b20dfc2f4906b0ed2016c89d50eb87760c6c9b8876925b643ac50553718dce0eec18d92db242e282c9b880590d8a43aa9b8c5e517de470c3cc887314491b161be86c52385267e96d899f153142f641790bca6bf0ebc7f74bef8ece162c5f750bd94da3fbc5084aed86162bb24e5c9cb105a4d7c52d90bd15854dbe5619369a6fe30dc537535f8da620b46fa86d326bd4d864179406a6bf20bca294daf86fa0c546f786a3036236ba9a8c8211aaf355c40d534f93ee44246428e309397272c877ca9125b6296a4e5c22721de272a73bc4131ced43be416934f2572) (ReplayFast.packedGroup 6 0x446e03d863f2409444692b8dd70f2544062f28d7b182a4dc2134c76702ee09a441c882110460bc47bed0451ef9249677f89250845438e3b3817704d220e43f48820a1931b6c3c250a7953229346f48a1aa08f2b445258a7507ea4bc2820ca671472413c5034e89a212485c99b9119248603e40718355242930266048e8914fd3ed66988fb5208e410282bd2a10f9e438a64ecac515322a242508c9ca0832a3c5e98ab49f974a9c55b4fb79b5a2f127dad05715013d2688d8681106d1b163b486c521620162758d19b15122af4a2f8aca9d13472c55a4e65a59a216c9ee90f927e538165378a2114e2348451c4dff9c6650141fa928a99cf29dc55e8a4d146a0f141a8831919cd217e42f85e90d8d26be329867d0d0226ba6c2d10924860f8486693369ab30c5c15c82c3074524de92183e11f6e27ea499c93725e224cc6ac8a6f14ca3ed45364d59a09e4102603c2c9043d26f697492c691d70f9c4754963813e028c1788d3907560e8c13781511f2924de5258a39139a26444a686e8926725744ee89a114ce4444505492585d22082480c7af2241217e36694190c2d20e64fb9217244e446466e9108860b0c142da483786fe076485347b985221ee43ca469f8b1e28f20dec31903790f4626984308217042c0ab92c127da0262085c09f01424ca2009c69f00261a3c147905b105a042c744933910d1042e050935a80271a7c0858013051e194c3468691105a20bc1e885df0ece470c7339331260200241868e7d2762287c52c8a370e7a348452e87e9230d0f46417882d0d3e004c14786910d1a042c1d08e6700120f446038a5887a3399c95f800912a226544e893b114a2287c7588a5887430df48e183150ed2178c9a8805922010a4e1078214848b038c19d40cd85ea1e5a009c10b0d3e361400985df019a1a34348882f20d61d9c02b824510be006c149840d061a0e8c8fe83d11ab214fa122c6910d1a00840ac801909e241b42e58dfe819b1a7c00985df019a042c83593be802703344168d8502161a7c02d80130ca61a34348882f120209141d0802126961034186892505f24d4441b8839255a11348fe83d3073e077428380e9026618642e5926e924b1f3449243a1898a24cc1d04901826e006c206829312020e8a499c159003241b4206830d07a60eac1789351106e20e42e9844d020e0772492c85925a10e864b18937124a24e449989bd1315004e4168d8502161a7c8bc8f13105e0884009801f1c0a103c206824703fa0e8430d9173175204342f185cc9c0b004c01180cd105e361441681370d3e45e430e895b02a24c343288497098a15bc2b0854510321cdc8ec8e0527a22ad2716c971136a27c457b4b7d92d226b44f48af6802720b434f91791e2603340858b7d081e103406d829d0026263c7b084bb27ad004e0ac8013226d2df6066882f1b0a20b409b810b0d3e45e478992c1197a256c4c78151261a194424b84bb0a8a14f400e830d2452207c39b87cd16fa34c438e4e05a5a231544b889b513e22adc5178eb115052df655a8abf28be2a024c7c049008a175a066c82d02161a7c4c785df20d6033434686911f962df47028e20819b174473293a913fe03344ad801f081e04326acc2211c5903366ac80cd24ee10348c6498f905a3614085869f105e263c34686911f962df449a8e05803610345b049359c0a178c49a4b7d8d221a3493b840d003124d6492892f131626ec49a498f8d3e45e47898b7d131e008c14c934f044213140fe930d048e004c836498f8d3e263c28587b327ae509c024498f8d3e263c8bc4d858d3e042c1be882f1b0a1a343488f4906fa470c18a87690bc60164139827513ce276c176823b23be0e8a6c2c69f021620b41be8d850d3e042c1be8f498bbe3c926c2cd8522f137fe06983d301d536661aa8cec9b0b0c543b49252997b028404f81570132125414e853709cd2df693b8159081e10345be80da931f19440a8861b22e6144c0224901875a4f62085c69f02160a3c329882d105e1a44480847d25b22b42480c98f24f64f2c3cc861d2762515424792c31c0e3d2413b8900931f384456842a188fa44a2085c69f021620b441782a10ca61a343488b1b2336194c7e5898e96373664568498f9636138c3188c371bfe37844c74b1b94ea3e146c242a1905a20bc34f8b1b0bbe042c65e93b905424762836d1f507513f2e289934b0fd241b26ffccfb24ed36165618a751466292c18c822d211d2c6e085869f105a20bc6c28b1b25a1361609b93cf0ca61a343488d851b334e249134d85826e138c9c1936e941f208c40c82eb062d1c9e53f8a811fea288c3938a3a937b1d0c69044e394d62f64520413795762a1c23f929282171a7c944810b09c620b45688a4d1b0a3f2c3468691026d138e085869f251220b44de93e315a1042e417869f2512042c4168d850ca61a343488137141e0a842718ac2826f177c1c08055233a0c2c9c98d9b1b3204dc176810724e603a26c2c82d0bbe432473285cd0ba20e049ad84b1020e3b3c710830b0476366a150c6310541042e34f92890bbe132441689bd141e32f43468691021641e49ea89f68217286453a8a4b02160fd414c94551bfe375c1d691b0997b48ec73285d126b63b3a4dec82d0bbe0e0402a89bd247639949ad919c937b01543468691233a2d8418589e71b35217e710810d1b09))) (q (q (ReplayFast.packedGroup 6 0x308625984ea98133b7428b901b00f23d725e3c86f0352406c30d846b0e552cd63ff8b3496cf1a4c34a801c858b1d4c1624b6196360a3c30d4afd8ff2448a49ac7f90f2d0e8602393a1074123a620c8af88743011c06d87531a96504c162c7eb23c5090620b91fe808f0b141d0868101b61d4c02386911b5e06c40ab809f04821f8c9f688e88483036c02383a1013e0b14340869102ae06c43a98daf126a2c6c3298af904820eac3e681fb0e62130c835885927012be604f8aec926b1d4c01182430e5a1f8c57643a181b60b143a98b1b074212f6610801a8743011c06d8753058a2c6c19f84bd0d4620bc25c83a1097e0f9c57c8b67126912f658d8afd003612f257ec7ef061a304429f86bd0b692b6e65f8a96808f0b1406d8753105a2c6c02380231842006c34081570362376c9f68dfd110e32ca023c0db058a1d4c58d882d008e1f8c75d85b924da054456d868115f92bbe53a83f514952b6e1f38adb23c5011e06d82c5008e027c57740478ea62c6c41683e716c2011c00c8b67874e2f1a5b0c75316360f9c00e87ef074e0bac4178f7d10352c6e2b685710e552bf60d88afd008e144c7c38dfd07492bf60d781b11c3d2be6351921b067d2bbe0ab81b115db32ac1d54adb8ff20a5c3cb8bc70a26012225ec68125ee006402342eb85d60b9c39643a785da0bc439642c5874e036c25e87530fda160c147882110320b1457e49bd951e290c6f48a109367130464549af982a17942798d7b00ad267e36a939a897b0e9c06d8753133e12f40118c21003623ae0ab901a897b036c1d3899f0ea612f402388eb137a18fc4d791fd06262b6c00e840f180235fa4d7c3a701b61d4c4cf84bd008e26f44d78adb092a11ac4d94adb8ea6027c14483e7074526ce4d780db0ea60e9c4cf84bd09d21cac19f87310f9a1fbc0ab83a507d2090c894885b214d26be06d8753074e267c25e88eb0c3a011c4de84e9105a0eb4161806b10361fbc24a846b0e62090c8948847208d267e3f193c70b730a443da879089d348e464544bd82b216e458843a781b61d4c1d384bd003e008c61084e901421fb45f6813713e61cac11e81fb2422016c211810f104210fc21e8439107a0ea48e685ee92c71ca440e488780f237ea25ec0db0ea613a43f6828f0e56186c25e888689d320b41d380db0ea613a24adc28d075116e62dc8d0a89d30f9c207935a892328e452592df27810f9e19f89e7164a1cb21d3c0db0ea60f9c5f683a687cf20b496080db0ea613a405080a30fda04dc14789f30e5612f42b0809d047a07ec6ce83ab02a20f9c8fe849110310f9e3a98d5907ce358a499d2910b7a2a5a274c0db0ea60e9e1d38933105a4b0406d875309d2011c4758f13197a0cfc00e84b3061a1fbc9a843a781b61d4c1d389339842474c00d43a7905a4b0406d875309d2011c47583a708d6125430d87ef02a21cb432882e70a8a14f440e4047808e012439848eb8c26185c0ab833f08d60122274d2c109d21f8c6eb89b302a22d9a1d3c82d1e26036c3a987310e561fbc69c829d02ae37f41d3485f803a20e600d898e8e4f028c0508f610c2515be18c8a42857f0afc54444e9a582042c848801d00360124263d2351c550906396824103f6500c8f143e394e2367c7e54383951e2af49438f96867f1cc469c872a851f15ac2b3872a826f1cb42b7873081b7004c06d8f3d0cfe37441478417083220bc6d8941317c22be400e83e1003227ec09b893922521e6c439924284d34af47c841378832105c1f49119242e37a488440db802620d406d899f0cf60a3a06dc82f002609a433d85db191604dc887867b0ba20cfc8d58ba90c7e4ba48fe9299074610349bf80db03b215843674137802609a433d85db0ba220bc09b876718590cfe0ab81ad12b504de13480130cf6322c2ed85d1105e20b48d58ba90c3a190c974861b2532055c9bf91292222302409b8e17108e0f1470242bf957a28d48668a1a84d3004c13482bf0cfa1a049b0882f067e10341f0921713f63b2c88c433f905e20b436292db026e36145b08382857f09a4009882f221e09a4417882d00260afc02d81371e920e0c9a793c70f6a0cfc890840f1d110e0e6048c9d1f6a415c51791a51f950cfe88d833e857f09a441786c5002509a6417882d00260afc33e868107c617943b3858b107a44cc4928269070604ac87584e925d109a63b3892521c609a21f1c013057e1a0433e8653105e20b41f189af1636466c67d8b6087c7004c15f86810cfa194c417882d0ed244a402c883906160f8c263892524ce3bfc2c4826f15da0b243e544c786161da4417882d12c623ac8228aec87c70c2c02c8b6107d2499c8538273069e24ca15fc82f105a004c1f184c7057e302409b8e17259a1c9c702847f1cca3e147588cf110ae4d0a15fc013105e131c41683e30ed244a402c885f07d2429c56d864325d20c4442d87cd10360b241f382bf04de0ea40ab926695b744a43b4861702ae506421192670d960c2c8ba485fa2521da4417882d12b6055c0a8941911d620e42c1885f0d9e4ba441d831104ea0b246f648eb8616258c40d853f11d61f2a49bcff51501131e3b38e1c87c720bc4168013269e4f1c14887b5256a2bbc890879107c6131c3e6903d15b644a409b8ce7126e34dc08551298ed242c256dd34f1072042c56d83e905221ed43c88d0f214d) (ReplayFast.packedGroup 6 0x16a245fc14503ce0e5a428ca5720f22982248c72d044640921d8c3b103be2f821d8c85109224d141d8849110a2184445f8aad1e2a29724cbcda303ee092245fc58f1fbe18c44238d851a8a2d02308cac915861b6c3084491892210440ef8868913311ac76e486f86ae28f2381c88f0dc23f9a33cc88f18d621e47ee80fd201d09ee578887918d622c413d83b7028a0e5a248c8511f22214443784911fca265c33c858f11321c0c6788a5c91333f944cb86790db6226451c8a4f064231f244cccb920f242da33cca6115923c44525449190de2144012869310aa17dc248895d13ba2684546938b152e28f45338a9315220d7436d8075108e450c42183ad078e1e643d0888f00d231ac453891f1132485c2a487f1117e225c33c83f104663344081834c917f06e46378d070d6922660ab841907491246428849110a221bc44c8a6f14e21b6c18c8c7c9133226483c9057155922665648ff5158521be428869303be226459a87eb10de106c57e874d178d226642893e903be1fac4378851113222fc8db822315a60fa49408490917f1a4c3f581df10de106439b91e307d22c9c5728aad148e2adc45f87470e8a28545178a8300aa36a2572cae514d645bc5364da9896e1604277846f128d2b963f58ae499734b7c61b4ae58d26077c43784190e6e478c83c873703be2aa462387470c3a28a45888f0715c92c9e39b81df0fd621bc1f48a4b15763a8445f874514322a1c02a84b70b0239a4277489990a23e1465c81df0fd621bc1f4889914d629d451c916f14da46dc11192e1250122660ef87eb10de0fa444c91b704464094248489983be1fac43784190d26226483c8b830b1e0fa44fc8e1714962aec718835d0cc2152459385a90df238342d682b51d6e2b5c18c8da9066610ba593c47f00da2a1a44ccab1164e2aa2428c69303be214482d886510d2105458e88989a9f077c58e42bb85760a72428c3b10d26077c428822727423fc2428c3b110a22a4c523831910623266698894090a30ec434981df10a225744ee89a1147a299c548835d0db60c647698fb514a620c41f58d4f1cd62a3c39282310e72325c64c4fb5a7422c7490b48518762429c7da86db10a13ed62c78fb4a16f2aac7888a56a14f1a4c0ef90a727422c7488c50a783be1a4c1d88ff527422c744fd4fcb894e3f2a82bcaab14823fd636d939a9fbb225c57880fd21e93f2e32e8f969f0b010401e893b13413cbe3cf82ad0ded3c1e11e81369d332a1423f8ab895bb2b7455448019002219272ac3b51e0d350623e8cb299e32dfc53889c7147132a63698c9296cf086403e46618cc242da57ec47d0d2b385c308469383be1a3e3f988648763077c5b142c587622bd20efc6930d2a077c34782c501b51a3e34a869303be006c5b380190f561a3c90b865315fa32a4718898713f6006c00c8049008600942c78ccf0b524cdc2378e8709dd32a60ef86930d2a2bf44fd8d410f5620fc34986950d1e485c00d8b670032241c47a80390b1e194c88c835706324c2c66680fd01fe20c41f087391ca649e492c4afd83be1a5434987eb13dd268e01e8ca887c71d6c57e41df83be39dc1f144e18c62163c6938cbf1f2e33347eb86ad0d5e153479744ad8b1e20ac36f8f97262633321f1c6530d1e077c27089a3044e12b47f283e3129f29ac5278f1514e90f8e1678cf1132e0f8c02084a7094a2e0c9c6894e99e3295c4ca89d114b629849d883e3094e12844a392a30d5a220429393c4929f253c52592df16fd12b625681de9347077c4d18497095a1384347865307c5268e3fe86950d261a3c7118cf083bf33040ef417f888e11348fe82cb02fe0f920efc7f303be036c8bb923e83bf1a3c0ef80251346352c1138e9914a6299c5488a3d1a8a0ebc1f58cff265a282c72a805518e6409418593c29e5f06340898c949d333cbc0ef8d4b0b1e265c74c8aad14ba3c545644e998db63a643588afa9e5f077c6a582cf0ca6163c7c2897113e229c455f8a5d148e33341f580fd1e5d3e16329868f03be352c113858f134613249c68fb50db62bec7e588311f093f2e7358a4e9f0b3e5c253858f1fae2e0c1678fe30db639ac7c28a589f6b296c18d883124393e465578a7320f22b327c2c739192e1eec0348af512222b5c2bd93969c07367c5408cbd8e8a2ad257dd1551055268e0ef80250fe61a4c9a882e9247d077e349869503be1d341f3923e87c73e5c7f241df8d2a077c036923e83bf32f46a58f850d1e35141c281df07c6268c55c8a6d25fe28424d1c6d518fa25044d141df80b61a3c2f686950d2644ec0ef817502fa01e40c0920f0c322bec7014f8594be297452c8a51202e1b548a04cbd8eae32f27bec23f23753d8636a8e6a828f1d740a34f498626206a79ec11d13893ac687e844a9c3b387430d4e8980aa09ba732cfdd139138ae1c3826c9c3f08641364e1d8ace11ac80d4df986f637e20adc0790a0e02640ad4d859b0a296a293c52d0a4e1ab270bcac90daa2aea702c05709dd222e44586130c2e142c0a68dd726c937ee54690f9155137469ce8396998f15d46634d9f8e721cfc53f4d8587762b0a6b1c449274611320aac1552035342e260872a99e333c428984c3185e279c86f4cf1926a0bbc86f4ce786b6292a65ec801224532ce5308f7114e932ae5638ab90f362b3264ec7450e8e288a616c23f2491)) (q (ReplayFast.packedGroup 6 0x187c2c885a908fe0f8418a90ce8b87007471085c3242e006441c4e21862a38841f090cf8ec6433a710c5c3242e19ec4f18d75266e38842ee910908fe46ee2c890369c43170c90b801d1c4135d600d801d0032012402185d916a7162c3b584f28e17006c00e80190092276c617873112721d4436a892e8b871c2c3ab89fb003a006c00c8763125e1b4c2e1922702b6278c2cb90e910551c2e18a85c3244e056c4f1859713b6446400d801d00320124021827304de0dec88480f90e164cdc6258b5313f51c2e2c584ef10461c2460345c389e24cd400e801b0032010c4ed870b266e46ec4fd873f09420c548e5827306f6446488480f919be35d442b85c2a3971c2c99b84f1237627ec0128df313c546ee00d801d003201244ed91b18eae1cc2385c01b003a0064024804313b60c542c5876b04de13bc411870b236135ce18a876b1ae546c62a18492a1e71d5c87950cf803a006c00c804313b609cc137834f06f607fc88c92c5221113c68d89119242e006c00e80190092010c8679337206a1eac27885eb23764422278c01b003a00640248043219e4cdc3b384f0a363433c99b87670036007400c8049008646c28ddd201244e056c59a89e2a19f006c00e801923761d4c06d89e3105e24bc8d390cea377006c00e8019105e24bc23f91bb13c616444168d5f1c6146ee00d801d003201244ed873101b546c62ef84f1905e13c28d3c591233b189c5854b658ed22d9281ac5e50ece40d2710c019003638828bcc077052247422ccc5990dc220aa4c7c98f242d45d67468d271f863cfc7bf8896a14f429c5584b9b8bb22e6a8b9c1870c9d14ee29d85410d9943d63188ad0820f4d4487a9222808b042408384bd0089355e60882eb0fde355a8b7c5cb035e0cfa89dc5df09721d6489bc5cd16360cfc0d785d2a26303842d55123977e3bdc0849224a03b1b1c367818103b5167618c882b19be0d1c2cf859d2039446e2f28d7aa22327840ad89fc9f13164401388430b520adc0b7852f18d601a447c892922363e2419691111d4220aa7c4c00d017e3e2288dc5910b5211c4888c5a90a5e3bd47348af0a1fb197c32a8a4d02b628fa87ac58d00f60c5a871ce1b02b63fd21d9c27f07250b161d982c4a1a747043c750b788ce419a853ca7514962b448ae8aa4a0e72f6451e505b8b1e2a32781cf0302b636a282bca392262292a77fc3a9074606a477f4fdd898648440518fdc9e033c04961936c9c6738cc525501b9c764c7c1a64e1b9c362b427faca9d154a1e6c5504ff193862a2a7f3c0170b5a3f96543847f15753f7e51f83f514d13f763f692229faf189c53a4fb5a58638ea608c2eb18212e4e3438b929cb340bc72c83a49f3b29dc52688ff15a135b66b6936d10b53e465358a4107ea320a7b1c49b093e2b627a5ceb3154a187c5584f1186322cba1e1c82b20420cf418f8af1078631aa750d0650dc21ea2734d021063a34443d44e5588d6365e1478516819b2fe4066427184e609c4187821e932f12cc24384ee92c701541bd8d97062a49746d189db039a258c163844e92c7015418a837b24ba368c11e8963039a01f41d8844f035a060c096496380f201ec2c3821f09162f144b184ee8d470dec02a899704e51a7634e815b0d4536a62c8858f1515365e11f830904e536162cf882a81af0dbc18f80d7067115962b285710d9d353e05f816f15d5341e2c88aa699e31744084885e919320f452683190702286c1be8a77105a3214568465d905a2b42251c2371192233458080910b32197425185bc99cf109c9e54c7d82b62952621c62718812cd62cb90d2964b1b546744b219e06198454c467f831e06341a441df98862af20adc1df0cfe31f40ad4ae59472281c1908b34937f1ed44df881a82b7077c33f8be102b51aee0a2939882b7504c0ad8ce703be19fc99a86bb15ca2e3a35dc15b19ce4cd49d08a5f14920c8454a858f158e2c845a08ac082b7504c67381df0cfe056c5c78ae510bd056e0ad8b2519ce077c35d893914ba4b94523832119e229c235dcce703be1aec6838b2503be2c8467386bb1a9e4b948e389fb1e2244626a7ca4f1e9629ba683d21725ca299a35dc15b164a339c59086bb14a628f41908cf187d6077c33f8e548d77077c33f8869084e0fa435d8d07146e29142c7842703be19fc30b861d19e1341e2c7842706ba2e0c7eb81171a0e077c33f901b0c2e114430e8cd7168250f2592cce703be19fc9d08d4f171e2c944324d4f9a9e339c9d094131271353e6738b212742504c4fd92171fea4462683d14316b6211442183c70c72223a5adc7a10f46223a49cc01d0032006c49c415b99ce077c33f815b171e21945728b2590be2c942b5933916b6186c308c5dd13fd056e0ad8b210c22339c0ad93a1275d2c860ef867f16c5056e6838ce703be19fc5909073003a006c0ad4b219a0e077c33f88690c822c8400e8cf9173a4b3c80d4b2183be19fc3208b211f39341e0ef867f10d219048d34bd797ae0d1a673c1df0cfe1a3a65cc60b0f1d12be2c7835723ce4a947298fcb0cc22bda1d8c1cd095d077e1d881df18fb2d8c06d4c6f99ce28625e3c46b0985056e00c901b1ec600640ad8516966b2c345334b278f8a207257ec74d0e550ec66a783b08d2703b466f43b183be2f840ef86930762217c4348ae5835a06a470e8b5a90bf006442f4ad39b2e) (ReplayFast.packedGroup 6 0x173c4148e450b260d2c2548103009a097412f8201012d173e27893350022490c3a083c7244e006c00e801900ea08b439088590fb62f2c024890711ea00e4767882b19ae126c229845b266e16a430489870b9e2472490c8f50072209441386df0dba16e41a588790176005c2d5891d0c3a261c33d92048bf70a1400d801d003213c499a801124861d041e39227120e23d401c8857033a3ee42fd911906c208b43858ceb043a263c41386dd11020d2c43c891f0176005c2d588ef8c6219d22fdc3c7244e006c00e801912410a1600d801d003213c499a801124861d041e39227084e241c01c817907160a142fd8859033a23bc490c405131523be477889b081208b44c745fb878e489c00d801d00320a1448380390fb21f6c44d8407131505e6278933520b20044921836d003a006c00c8907007224840bc87070bf6216c5c6885c850b0f1c913801d00360064483803910b621745c887db0ca6226c3398284931f2f2c3ec85590e451ede413831d063e21e4658889b0fb61c7a385c829104a1d04675885726590f1e00e801b00320f1c49786d309e24cd400892430e820db437fd0e905250f1e00e801b003243540ad89e30c4e0f1c00d801d0032056c4f18027002e05bc3138843056e23d448385910b5214bc449892718d622b444786e700720e2c88c8f3708aa335c5a087a8878f007400c801b18be248210ec22d06c21d0438f882706960d1c0cc86dd0e463ee437f80f901fa33545788fd51f5100462789335008627dc88c835d0022489c0ad89e3043a187c3d586290c4a16441e3824b003a006c00c890711ea00e4874902519be1c9444788c30e160ce42d681e504262ba423f80fd266e35d490b470b8022489c0ad89e3043a18a400e801b003223d44838625078e010c4fb84f1266a44641ae90e90e4a2bd446d88b719be187c12580e319364274219421da232007400c801b131e24841908011244e056c4f1804313ee13c499a835d13b616441e3890711ea00e441585a9043a180c300870b08b238ec27b852113f607c436986db1cf20f8449c82a30f6e47224c7c01d00360064874804313ee263c61b8e30931f0044913815b13c616444c78011244e056c4f1801d13de24e40ad87b10fca219c3c8878f0736145429b885293df16445a049db8022489c0ad89e30b22007400d80190ca6276c4bd8b6313f643a44188bb9125d276e008922702b6278c2c8804313ee007400d8019120e23d401c80170b52450c5bf8843108e446415b852f18d6223c45689051e6e11542aa8cd709fe1c663bc882a878f0044913815b13c6010c4fb801d0036006448388f500720fa438c8e310b22189c01391431ebe210c2d483ad078e446429783a518d60fc41f98139112e400c2aa92068e33010c4fb8011244e1c6490b83e9171e056c3d589e30c3e276c2158dcf0d5d276e008922702b6278c2c8804313ee13c499a911906ba1c6490b83e9171e1eac30f85ab003a006c00c90e9120e00e456988388e33010c4fb911907e20fcc0089227003a006c00c90e902b6278c2cb8719131f27ec385882a8e3300449139119003a006c00c90e9008627dc278933506d2056c4f18597120e23d401c882b0dba1b7c59f8ad7160203f438c483990620f82008c04313ee007400d80191072004242fc531229a31aa008c01d0036006401c88f5120e13c499a804313ee0044718859f86d21ba2008d11910be1eac2789335008627dc42a801d0036006448388f500720d741fa898f13f6350c49c87b10632409466f885b0f9a1f6438987170e3600444f1859d170e41fc406859f1cc50046320801110a6206c1d68c86931f010c4fb83f50036007400c804913b61d5c687872e90bf010c4fb885f003a006c00c8bd9131520e61fa898a84d727bc4fd404389e24cd400e801b0032010c1ab898a808744641358043075a06f22e1c6451e11010e13580430b861eac41c922710b2217e329865f050b217c90b40439072489c00d801d003201244ed87cd008624e43e789fb0eae1cba021c5c30f5613c441c922722320c646df87cd003a006400d898f050a248448e90c30092241c02188f50072276c6fc83e9062a43cc71089fb002238c43ec826f1b8a225c0ff8335079631ac28f91e89c4346b47844df9961a485c42e865310bd0a1618c90c3003a006c00c890700722b8c74183ff18ca38ec3e68dbf17222b5c4f78b8b118e27ec0c98d4304620e646b782a9050909ae88c83190032006c00e80431d9e276c8848df906f60eb419a833703fe03541358443025937e6884837b17e6170c3d58839244e36f41f48839244e170c3d58319068e0d2400e801b0032241c01c885b17662e443e68e6313de03144fd87171055263e2e187ab1072489c213801d0036006401c85f70cb22dbc350885907d20b8488c831920fe3824490898f22120dec6fc897b07aa2fca6fcc6590c462cd66e28eef192a1aba4c7c01b003a006459a898e9073276c2e1801b003a0064024883913f60c545aa87570fd64d4241cce2110724cdc0ad89e30b861eac6fc8ead221137e6767815b13c6170c3d5801d003600640218df906f604b42f080d51c9e485a710c839266e170c0da90cf221220e499b876b1c41433e88c815b13c61eac00d801d0032012459a9217239e194c30f86ae9c431c3c18a86a29073056c4f185c30f56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36c131875b047a08fc0aac0db02b6011c416815517da48e41348d0e8d2b056c02380db04c61d6c416883d04d3176c150426382b6011c41682631e0209a450d81df17022a62134c6951a8a2b941348c85131227144a286e895cb28e47de8ae484c720b488a80db0eb6056c02382a10bca162c41e826324cf1f346b642638e5a098c410511582b6011c88a4155803e0554008921b1636499a0aac69102a9499e14793d682ab0084050815495cb2b94527525d897e1caa400c869175e200492bc4190021091e1798246a49f1a144325243940a294450f90cd14b148fe61f85a90036284215ec313057a3b4291dcc3f140d489632c8d8aa433295490bcead1409485624293108d831b0484e52118c922d7a907c591153d481e2c88a9ca40b1644513520380f601dc3268ef8a40328f42cb8a3ea3eb2af45318a7723d338fc51a51e3943a280c8668a3aa3b3473c51f51d18626462a8e7ca9d144e26ec50651cd8142027c40151cb8636287a8deca6907de29528d6ca2f14464abc51240d381a602628ccd23f231b1a24434516f90ce06c4432468f80221a74347514d882a112a88fc17b074944661ff92f8a013402454e42e785ea0b9c40d51098bbe1d6425c8f8f21e715c468750e993a2265404850d590d2105400850cf861a104c22650a5945e1e6c515509d9ac20f6c8cc503b83b2179c368413d827a0e527eac1b10d393ea626d92748d131a247d44fbb8ae21a727d4c68b00213d7e7818e6a9d03008c7404f4f91b2277a798c7e70fd200421e1c365041e1cf436988730df2426419c852f08f220a41e1401d8142007223bcb0108ee2bd278ec76b123937de31388488ad71e442b587948fef1fdc6fb45398f221e5c29c85149e1321944338d4b1d9f06c40084e93878a3c72747c61f154d108e1d483a30352108a744cf3102c1396620c84170021393e34c80109c63355460b4d9986323662588cb110131033e0678e5880e7164400b85a922b2038406c80729c5736e442288471cea1e9c9014e2185320ea20c2d25b0f5e24042dc878f0f2200449369319162250cc0c2918c9bf31b747494179882a104c0bc4d75897e34f62e686831a1f174c8b785cc99f31d3c643cb1b067d2f5e4218ad0971f2af4554865915392e1620783a296a71fe400849fb8c4e2a2a4fbc40f0021276e03e864d061e51224c5c5d70ba212e42fa47b5836234f204dc757062a09b204cc0990135027645a81c68137027404d80108397072c55987b50f321ec456890f510851ed63f187570f6a2b448978a77039641e455947b58fc61d5c40d830b062220643c8878f0a66157c03e801120261cac5fc91c123f6376c67c47b383be4a32168c7e30f662074299878e839729343ab87e3159e1ed417d831506220c2c53b835d12f601f40e580110846160c40c87990f622b4471b8a6305a2262c58d86cc9317075490c941907490b461688ad083971f8c3ab81cb0e5925ee3d985891031072e3da831506160c443ab87e3047a098c13281cb0f6235843c8878f1032214c5fc853323f5072e5678a4d14ee0d741118ad112f61e646eb88150396262c87b8a990c3a3d3c366498b949a3e7464780d501da03e40968a1a92f71f8c3c788190a6625ea3dac7570fc62b3c40d853f1042160c61e801113161ed43f1879712f725ec75d498b8eae1f8c410858310361e646eb858b0f5e2af43d88c3d00222a243da853f149a1cb40e58ad1044608f45fc898b029629dc1ae8c45104e21141a383ad2075262e04f829b130f47f4207844a92f746f48e0493986fe178c41e492f8c4e2a8a292c7ef0fda0042231c4b71c4507ce1ca83930c0221240f984630a4a0aac73c492190b22b3a48fc6970d3212e40a38010923b3a2471545c5904a010401e85c4920f1fac77b48f58d0a21aa477c7cd17ad20e62f3805516a51eae0fb82428e1729dc0ad8a688073493c34c869700711bfe01e803f191e26422fdc85905c221722e7c37b1709131e3448e8e87c329348828a3c869b3c0c415429394d2289c71f8a9c84d7272c54740499876219c2b88868803b028c211401b88fe282200cd11f09e100462789335069a38c4008924304d624e42dd83e1052627ec00d801d003201243a684c68b771d1c98e45278c720f1e3d08842869b0d34135893886e70ce419a816f056e42921a6c8390022490c27893350032007400d836d0e8e1b5437f426b852627ec3f1826b0527007400c801b0072262a100c5270b5100e627893350022490c0bc89f706e61d041e392270036007400c8049120e23d401c8ecf045a0fd48fb834d211e209c414832517b2263c42d87210ca616ec0cd87db242e2b5c44885d5160222a424d845302064cdc2ec87ab0b523eec17f8eb682f313c499a801124861d0400c801d003605e44bd836d21d220c449786d3052505e61e39227040205e2142c7af0f210806142801b003a006427893350022490c3a083c7244e241c47a80390402216c42e8b910fb644641b0822d265a0d343858827064a0c8c66b880d0336114c66a88810b52247c31388ee8403006c00e801913160f1c91385fb10b21f6c00d801d0032241c47a8201199a0d04256420189e24cd41e392270022490c3a085fb179621643ed801d003600644838039080e2b5c11683611b1624e43e6838b050a2d0c453842711ea485c490872100ea) (q (ReplayFast.packedGroup 6 0x297a23bcd9313e6298c51b847714a635e441885a519cd35e66bc8a588ddf1bbc8424df5997e16a477a90549af3364c4f98a63146e11dc5298ce71af21696530858b04e225444e889950b4a507c81d86810c3a42c452a4d7984e235144a086d514ba35e43f191909b2727cc5318a5314ae197c7cb849718a2388a4f9ca3708ee44743f5920913e523be4a889d1132a29644188d5f14c111de527847714b220c46a28a61186e189c52a815b11dd11de5298d4527361b5452e847711df09c452f8a4f06ba298c78088ef1ad9357e31390b099cf162c608852513e5252e2b48fd484e309c46738a4e84e309c46af8753238620f4417901706fe28146cc8a3684e309c44a585eb0bbe47ca4a5ca511b2617a42f18a531bea295c416894b14c1364e5028a5101c609c47708df499cf20b45308ce704e309c4353882d276109c66af875314ae18744a889d1132a09c452985db1c2a20b45318a610c4e29545cf90e5107719ec2ed93b70d9509c687e91090bd244545278a0500b216cc6af8a371a8a0d5407c882f1076490c6c98270a22b44242f4931b140a189c52a815b222a298a884d0fd12a227444ca882d14c2189c52a815b14c64424872d0e5149d445666e8a36a213305441e882f06fa490a87ec61d1abe44245278c15223643f2884c82d14c2189c52a815b14c6109c4a889d1132a439651b8f012249357e41780db14aa357c502859121ca30fa6afd10914c6036c6af8a4f12a227444ca882d146e4bb4530510981b629542c891091b62189c61f8a0519ce41ac527510994b2036c52a882d14c2189c6a38a509abf29542c88a5920d6294423f882d1abe2982872c6272635062e0c58a60a01f082475090209d1725444e88a371a8a12b2728c76b1a91106e3f287b116064b248b7841a98fb2cac7284c1d8cc6195c63e8a628b4f157416a8896831725442c8861f0b56211c0b785a9108614bc4e882b718d622b430180bd0286062c3574043862a162c3b58d7310461ec43e087c9173a307426e81d70ae23b4422582f7008516965308a5f140a0d8c2d9931f13a2265466686730ce2036456b840522a6406a06cc5b3263e297c502895113a2265406c8e8b14b103662c78f4f285a2bd466686710ce6197c3d390a310862114159900f01b2169c2d286faa01f0d8c2c785ad21ca11e40e388b51172225c66b900e9e9f18ec8984e8b94be28141b185b3263e25444e88995106229846a2942d259633341e583cd0ce619c457a8e8a96c320c45b04db982da3d3a5b0ca6312a227444ca8a61186e167c57091431e4235941fb8b6095ef36e473a8af69acb0fe46b250fd8ea620bc02b9243206a17942c590eb096e1b1c60881a5238d42de34891c68387134c0e14d8f8cca134c357492d822218c441a883f106624b407185ab105248642d8884319da00942378d8ea1633e2400b504b863e037419c4ea1904a20a410a4477a1be30ec2748c0e87fb169437b86f5041211da1d9c32110f22c0444d83fd076534662ec8d3c8997132c2d4469580561a522cec3570b392e3676a8b8c92672154499400380063a825c1cb831a3136be2d98dae9a9f00ac6a74d018e1e34027e7c8350e0d3ef601190b69d5345549af4e9386323aa26bfc7411a410d9e1b38e9295f3056c464415982a62be20a7c6811afd02660a780988293052404c415382a60262073c0e7013103a60ac809880430084074415d8042057200fc01f02b9043600f810c821f007c087425d946609745434f7d941a009c50c4f239fae29a2783c61f252d3a062c88fce8cd719ac07f8ccc9c532a945588655152d2bbe5778ad089e3164453442f9852e0be201cc039273e13c23fdce7710ca21a43fd841509e1371e0a593ec9b5f476c9c785bf189203e450447fd90d2219c3fe86889b0319a451e8d4187ea299a692d0f51565343e2e885d70bb21312642cf97152d30862c78b8896c318e41e28dcd112e458c45a885f03892b962438c2089c3493492543618bf6138211cc361043a475c82180ff104a209c11c8f231b7e226a4d9c16b02e61aba310c3cb1b8e21121dec6230caa165c69388470cc2188435783bd1cbd1ca63698b2e86b30d6437446958c0618040b1845515d517be755882a89d306c41f3447d955638a4559429f837e1aca138ce8104e1087e603821f00f6462a139cfbd14060d9c51c42679482055687e8a3c808f036c1338f7d02b6011c06d875b01a2055414f801108fa20b40ad8b61027209ca23ec75b21610a7e068912902b603441348155008e20b40ad8d251c2211f494842739e023502133c15501a2056c023882d0f9a44a413342698bc6042482542679ada34920aac0d102aa178c8e14263a2122eb20aac82d01a2036c3ad8c150702056c023831524a636bc3098617187a2ffc38080110352173a068c0db0eb620b40ad80d106fa0c5461e815504c6446c6d792530c2e184c6c08bff089a06a40084263a3861b142f7415581b630f418a837d23861d6c2ed85df17da494c02c801126a22d943488729261a185a068c0db04c609a40688f8f24261a4429240d181b6098c3ad80d106160554068869504ce0c2c0ad804706220a7c13481fc81a3016413480db04c61d6c13980d100463c1c25e86910543056c023883b18121742068c0db0542176c33d8b9f09d226cc06842a182b6011c41682a084d3) (ReplayFast.packedGroup 6 0x3a0c52c51099b6e20fc71989ff1c3a43f655b87a313d225a44d6883f1fea481c31380731a230c8c6884c878ba617340848c86a1e714f42c650e9987a0042022c4bf0982011285fc525103909f613e8c809d1b4154812885d0bf63bbc74690bf1a4e42da872d055204a349c74690e91dde4392812d025155143a641f9284a1cb17ec42e883f216e43162038e32a16f428c55b87a71c59428e3d1879b16f942162c193410cfa40042819084a0ab16cc32f9054a11b5104800908580fa4ba426e5055a50e40963cd8aaca02f179c8184f938f361e9c4f88af7157d1ade33986b69f132a4c3cd8a8e9c1f383c85283531c653a2e541879b14fd383e7458e0f1c2e2aec51993f706da32ac8358ea7150d3a2e7458a3306ca29d2745d0a51d160d945364e8ba14a1e6c1b28a709c1f383c6db836b2149383e519836b143136de50a879b1421364e189807c9af31a244354cf3864239ea60ec7eb1032158c5b14bad8eaa160440c45f18fd617c24cac6591c1105760ae81a7003d05769da81a702b923060e8914c8ff3468c37ed3550d1114a6188919e812f2f2c3ec90c480cf09c452f895113a2265404b8a5116c21fe44188a590e8a11fc44c85a9206e16b406e80670a52025c528827114be1fe44188a590e8a11fc10886fd056e43ec51b452998d6419437c83fd865e20aa033c0670a6214a41fe8ec51181226623f8745104a1be4622820f04220824755888318d614c429585b109b2038c02747f994c22d8404b8a5112a227444ca87f91dea211c42183cb113245642d4888f112611c443c89271cd12266530827110661fe451b8a5f06ae210c3cc8bad140a211c1e58ef51a8a30dc5b089950b22164c95c8a5502b6298c83f9093113214ac2938a5d183a295c35a8eef1929307633d85dd173e17340848edd08d6515479a489982b6298c5028b6112a227444ca888f1e7e21e452b81e30cf617745cf85cd11323cd25d6cb6104e2025c52889d1132a038c6cc85b1002e16ac0ff846f08f629543868cbb19e51fe613888330c3a4ec4530862714aa2eb40718a050ff2294c0ad8a630c722d8452f895113a2265451b8d4506ae308483f909315ae188457a47f9812e4f2433d85dd0c2e2e7c8d585cd034e11a42b391c718124ed43d787f926b92eb6530862714aa056c53186390c624ec430e827110662d8452f895113a2265460e8a371a8a2eb41ab92ed07964e54447887f15ea230c45d8d19067241fc8498ad71842294c9e4867b0c2e35e494e89fe9af3025c05384f703fe1b9c1388a51173e17745028c0b143e084c60f81eb03ce1c343c487af14b9346626981c699e7287c60fc751004930765308841175b09c45d68a5e96c32d8452c883120b229825d6ca371a8a4bd25b0c27114be025c528847f146e03941ab8319227216c24a1c357063241fa496c7d916ad247618c835711df0f346db884690a31f9443388650f1e15a40bc46938fc6169680989bf17f111de3ab912e81b30fd42cf409781b2025c3aa8a5a812f036404b876b143d10a63378cf2812f03641388a5f06da1cdc51b8d45161208b46478199049626543b08a59202e1b4c8f392611ab60cd487882590ab610a404b418b8b16445c021c84f0085036606c8a610b4a11dc52d883114b21b4c9b940d984e220fc419905908ee296c2d2869314a64ae453180d910b216f451b87152735036623b8a5b0b4a294c0c5869314c61a9c42888ef149e4ae41388f210b1625444e889950ca619a43398a5521d2225c56b88f3283e281406c8c3f285a102430e8c6b1a86216c26e82a314ba1f3493648ef84e2297c1b48b6090a31f6c42d8405146d1a4e0ad8a5511de1694529815b14aa165c23b8a5b0da633a451b418b8b4a294c23b8a5b14ae1a4c531815b14aa195460e818a8d27295c32f85fb1d15169623b8a5b099209c452f895113a226542d98bad14c61a4c52b8a370b4a2144213891d14b21ce46a286d31b7a06dc415900f0b2647ac7228f930e41247651b827114be295c4a889d1132a20c46a28a612762314c4968ef520b2211c6de8eef079624742028f3f192a458248ece6310b521463498a4f123a20c4428491d88ee296c5d68693146e3c045278a570992296448e85e1140a09c452f895113a226546a2932d023d24761388a5f08ee296c5d68a630d2628dc5278a5714b231ec52e915d14aa3c042d28be50f9a1f6460f87b11a8a1e444a1902519be4cb449e822301da287c48e85d105ca42da60fc27114be25444e8899514c2428c5e08dbd15ed1a4e23b8a5b175a298c1388a5f0bb228dc60f8f011c22194c34985d0983f28dc2d2847714b62eb45318c1f0bb2162c68c85d1283e1b3c0768a05036a423268cc6530d061a1c6c591c721de297260fc5d908ee296c52c86d31a8a34645308c1f165e295268cc271107e20ca5d6cbad1a321a142e68e0f0ba134660ad8a55183a295c2c88a610c4625444e889951f1216aa60eca3714ae09c452f895113a2265441f88311a8a29641ab87390b22187c2d485ab1dea2d0424080e524b12eb60ad8a550bb2178490b8a5695bf2eb425c90f315bd11de23b89f3146e295c25c873104462eb43e6827114be25444e889951d7a448c4838bed0a4a2814531818906c6216c42c84050ca6307432c889b131629540768c090696114466b49f3897234622d2c27106ae))) (q (q (ReplayFast.packedGroup 6 0x38cc1ab8e1b204a46ac82a8caf16e636f469385fb0dfe39cc85b888d0ab62adc6b487a71e7d053e41f8e1b20aa409474686370a350236292925d01d22fb425e4089907e38cc8d587571c1e02240b0815b1c3604f413c83bd029e27c413c8653107e38cc3ab8e0f02c2056c70d813d011a1c3c0c48b3907fe474c8ba414f84f2194c41f8e330eae383c0b0815b1c3604f4046883523561e6c1df8189123a42dc33186710faa40947c48ce503a2053c89f844902120e221dfc279107e38cc3ab8e0f011205840ad8e1b027a46ac1dec525002215241df8c0884f320fc71987571c1e05840ad8e1b027a46ac42c885d080e09e43d1879b0faa24745be4279907e38cc0b0815b1c361d5c707808910ba101c42c813d0e1e26d44f8827900221524614427982c220fc0ad8e1b1c661d5c7049175011a20d40ab8b9927fd0586046883f0eaa3a2c04484271c663fd413c8011077a159c70d87eb243e17c46bc869922ea40947c48e7302c1159e1de808904f200440c4883f1fea1d5474591ab0bf6216423090b71746156c3ea91b5156d118602e862d108e0594302860308c2155c3ba84ff136a2dd21dec08904f200440c4883f1fea02343ab8e0f1c6646ac329921f1c3619b409e8c0884f320fc7fa808d04f240941de86530cb2487c70d43bd84f2409441f87551d163fd43118f6b0a9202342138e331a4e146c70d921f0be21a5c8ba8f8902c3340c0b083bd0f3625c228dd1ab1b7a3f0a13cc7ed0a9220fc7fa808d0eaa3a2c0448e33235635e470d82790bf6217420390b70c5a211c0b286050c0613dc2cb912d1f1109e62c180a1107e3fd471986530cd23e24234912d0a3614dc36385dd1b6e469c87e408d907e02243cc83e9011a17c42078e1b0a4a004442e86530b8a1e6c13c8b8f2012160c234912d103e146c21f85370d9909e63ab883f1c1e022404685f11c66386c20780110a92171429283e910ba0efc8d5885b0fae428c3cd86530f3209e42b39025250e18dc26088470bae05bc07685790691159e2c190850ace42322e2c757107e383c044808d0be2386c207852500220fa442e83bf1c661c3c4f8813d16710efe41f8e330f32359c3378dbd1f123fd481284c1210904f618c9092811b0fa43ab90a5107e383c0448e330e1e45d419085c5136a27c40468e3b045204f48fc8e1a827b2adc3d383e9235620fc0ad84151fea00442a48e2d077e04f2046cab70f4e25c48ba83e9107e38cc8d58189084a056c7fa813f011a0c841ca83991c760d2442083bf03da03ec0cd86050c0611844c045c5907e38cc8ba832107d246ac2e28e1b02b610547fa80110a9223d409f8349072a0e640cd88410efa181247ac79b13d225a44d687a306423a5471d8229044a428c73c83bf0729171619083e910aa10940c48ff31722424c1df90a2811320fc3ab8e0f1c661c3c8d582cf01120fa420684131c362e448ba832120fe42dc02e83bf1fe62ce2059cb9110ba46ac33290b700ba3f1c8728b3881130b3c3aa8e8b107e1d5c8528737084e20d471991ab0f3202cc70d8f7f1f1223d43298b611fea171481286650112302648e90b68b8b027c0518e130b1217142348c090a2e174435f861296c323d441f80b31c360b3c3ab883523561e6433686590cde42dc812862d0b8a211c1df8b6091eb20fc3ab87370166386c16787551d16429421388351c6646ac3cc885d1c12101c03385c5204a349c04490b68b8b0c3470985890b6a47f40ec8389255902ce18687ef0eaa3a2c41f87571c1e1cdc719879902b6487c2f893551fea194c2ba80b311ea1af47c4844b0b2e0eb46a2882b0b8a442c81581eb169e0cdc7328fad0b7a16fc55b8a590176127407f83b2816702cc812517594ba43963cd8a58967326d48fc4089810602243318b3910b245d43ea87a7156d3dfe41f8757059e1d5474590a51c6646ac3cc90e51ace384c2c4891d216e19c41868e0910b23dfc3ea8db714ba07642da416da0b242da06fc3cd01be211c0b68c0aa3571e943d08ab6a2c7450c85b515d8ada159c309515387423fd25edcbdb2049453678a8270a273194c41f80110d2e217470d51318d061a1c0084fc38bf642da231c7ed08c52bce41f8ff51b1240942ee8db70c4e16442d4847f15e532f66cf8cbc99931a4434680109007206c6f6880299172ad43cd8abe95e7481c61f497f8ea620f244ac835107e32ac06d9207156a2adc2b78b408b93056c1d08047001209c20b0cab70f4627a44b4862312a6165c357818d1f86211c30188ad112a3ce40b08101076a0ef20d0c1a10f320a842c4912f10360c4c03e8ab70f461e844f4896902be224c4938f890b163a2c41f8e0f18d606244d6858f1cd2172452c85f11c36290c86c8319212642da2e4c3bb063616645798336854314944bf9124834320fc3cc91091916130425f912503a244c408481ad0b9236dc36786cb0b120684655883d069e0a84071864f22e6332488f827083431e6464584c1224a12e4745913102120682898c83f172620ca88ac415243d322e41f87992212322c65585d71f9a173474585dd034144263418687224906866db8799221206840d78683224906863cc81a10fda25fa0d0c83f1c661e6489281a10f6a445460c8315089615bc1d68cfea24b1494008830d103544262e59108a22b03b41b1883f035a487c70d90fd11d6) (ReplayFast.packedGroup 6 0x37e04391f1107e383c6988e1b0ac6025ca2190a5085636dc3538835084e2f9c8d58799099201343b780df05f60c4c1868c5b04be0794116822b0ace20643e6885910b62f4c38e819d216e01747b188a111e20ca46c24567856a15d42c485831d9201f400886f302be06245be40df885636dc0438d31107e386c2b1809723561e6440d88030f9a0b3c42c885b033a037c85b455b8b16467a248c49103ae074441f8e1b08561a9c2b180871a622f9c8d5855b0b12162c2c1807d1d16016400882a3197a0b3ca2180970ace27c455b8573079a3e4c4a18e328ae7021c698883f1c36158c04b9443106a2f9c2c380251fea38ac2b98f528b0f0c543cc82e704de07fc87d8e328ae720fc70d856317ce431471545678f36362c3e78d4318aa27a45e9819d203e22843168dc28ac7021c645455b862a20fc70d8835010e46ac3cc881f10461f34012876b10b23fd4745866d220a19bc42d8f8915e61b1c30e88471c6610141e690b689230c5441f84910a97112c719842b1b6e0eb418c8cfe89230fa441f8e1b085636dc41a80871a622f9c3cc885b17221f34950912f0f3600944f88abf1fea1674719442b885612441c844618b22189c8d5885910ba17ec8018601032a155c23090b68923194c41a80870f3220fc0ad80250d0219f470d8011061a314440d442b83b220d40438799107e507c1c8815b1c360094215807b0626200c40d85b50f9a45d45718e3288570e440ad883f1c363a2c0438cbd17ce4ba436686cb0b12177403e8f891f0a4ac40af858f18421adc7c94391907e021c6988ff5004e164400b832d105509462c193cc82db34c4415815b240d00666608e25003102260de8db6810f05b441f8e3301121fac70d87cd010e32ac5718237874209c20b6c83f1c6602243f58e1b0a4a06243e691ab1fea216442d866d080a05b2044c83f0112021c65587530f3220642ba823704e2094441f8e1b204a20fc0438cab0722454a128c83f010e32ac11b827107423fd412883c9893236da128c83f010e32ac71980891c361d4c60a93eb1bfe124211bc83f010e32ac3a98e330112386c1ff8f15204a08dc6db8c1509224faa11bc83f1c6602361aa8cac811320fc0438cab0ea61e6440c8089204a453440085631e11022641f808719561d4c3cc881b05d602ca043c089011a20fc0438e1b0fd6409441f815b1fea0584313931682c3352c059c68910c9021e04493eb107e38cc1ae8dff178202246ff91ab1722021c03f8081216d021e0448dff27d620fc719835d227a46ac04493eb011a2f9c57a890f12de22dc6358917115a20fc7198bd90ca637fc5c8885b204a0d74059808b010e424c3eb82df05aa20a4190832506462adc7b7842f08662bc40a180ed1082071408a80f91f1219d45cd86071d1611540a7c74509b102ce41f8e3301124fac5ec86531bfe2e44046902506ba1c3c5f391ab216e3594269819b20fe3e242198f6f064a0c8c0598fcd1d1502ce01f8c6b15ea2274578890f046e25bc3a5825109ae114c26c408d81124fac41f8e3306ba46ac059808d029e386c6ff8bdf1b7a2f645e0885b17223e2432990b7059e0b7c0088f6f098234ca0a7c0b3071620fc04493eb2356056c7fa8623108e3dac15b83c9029e3e2432a859712a61abc3018bf11d11053e8d5883f02b63fd40a7865b01124fac31188470792195c85b80871ed62fc4858414f816620fc0ad808927d63fd43118e33108e0f241d6808d0a4a0d748d586ad0d5e15d40dc842b029e004489c8549098215cc85b872b09ee1d5c30090a510523dd20a7d1ab059e41b485b81390a961812059c83f1c6602249f586a706ba4c5c059862321c5023641f8e33011202347c4855b1b6e042405093eb02c2386c0a78bd91fea194c5b684bf11d5156e41f8e33011202347c4818927d60d748d58f0f038245d40b08e1b1bfe2e945e0843310b60b5485b41618fd62c4a046d3eb107e2f7c70d815b1fea188c32a8597262e211c3018419075a4342044c089204a20fc0b087eb1c361f340468e33031246ac42c885b0cc6101428dcdc5216d022641f81610fd6386c04680891c6607443e6818923561e6441f8ae310b2216c8ba8653080a068436688230c3a0c4c42392e91fea005c336816f216d06860e8880f0b12261a0b0c08d0312022441f8e330e1e1e640b09025225e206440d8e0f03421624189879b00fa26d44f883631c3604f48fc83e907fe45d48fe8b1486c71a2c88a4161811a02243cc883f02c2386c0ad91151fea206432986231d0d0586318883f02c23fd4353808d06c6211c05983ad077b103c6ef4363811a0284044883f1c661e647078363062a36dc40e896322fa163429e8f8682c320fc719814f8cb2188c6938eef0a35023604484270f320a840a7808d02c23e22046c08d002202245f6408d8a4a1e6404482a1204a20fc0a78e1b011a3fd4186881d0aea0e420a7cc1d224902363cc80890542056c0469175029e3e2441f815b1c360ef41dfc5250e56130487440b3907e38cc8ba832107fe409438780b2877b20fc719917506420ffc812870f1c1e02ce84980b284f31604008414f907e386c8128be91c6502360ad879901120a84292883f1c66023420680110a922fb47c4814f175a3a2a046c15b0f3202241508525084e05847c4808d074a47f440c858722fa14f430c4161907e)) (q (ReplayFast.packedGroup 6 0x219c4328f0307760fa4329834d0da626c44b689ed153e49940f9434d90aa0d3228dc1611a8905b6433917710c902260b6808910d23304344416d8112104420984151a8a1a2400887fb0a361ffc0b6451b8112124620980b288c31fc40084089811211840b087f1232d02264168abb02b62a740448e1500922a3c6218a1126f212443a98b7709d22d8a248ca2b04e229b4521835109222ad2120c47f1445022628d80890bca176c417882d0ae609042b183550aad09062ed8241152d15ce42a8f0302b620d451d8a3f148646744f5456390aa176c78185e50bd2056c5068a11003616a4313882d1431155e6a283e91619152e6498a3a8a37022420c841700221a2458e408988c202221ebca151f4e28ba039c62700e502263fe85e5105a0b8c0448ac9157e2a0c4178ab7010e3552044c2e3011217a40ad83d7153e20b45618c431425134e0718a0c87af1b6c13888550bb63d7a044c7fd0bb617943538a7905c62a441eb882f011112461168d5088c3352c8c643d78bb6395a171d1ff231909062ed815b1516179453c86a70c4e20bc60b847f24a902260448e3083d32004120868881c336f444640dfa4ae21a2043c83f01be018e171801527d6158c0438d3117ce46ac41f80631c36056c7fa83d701c2429470791f1288611843138591004e2dfc2d485ab10560adc6358069115a21d447c8f3708aa353c24181e91f721e6c87885570fbd11868d5807f0102020c85b442b85f6207a070c01527d620fc0318e1b02b63fd40708bda87230e9409c900281c30b8c745876b107e018c70d815b1fea00543cc858b1a92206434487f10022189c9cf931680c700549f5883505c63a2c2b180871a6220fc0318737004a1dac04b8ff5214a10a47c180e080c70b8c745842b204a162c00a93eb0ac6021c6988799107e018c8528e0f23e20f5c04b80e107f2134c42d84330f9a338a031c39100c510ae2b1801527d645248d581b719ea513c85b40638ac600549f59149010e34c45f391ab00c61ce455b89e925421e8c6a18d8b1a260fe41eb8c6b216e407c44f8555281e2e5a1ebc01522864faa031c24b002a4fac0438d310ac6025ca21914917ce46ac1e28c372566167c1fc90b7112e018c6dc4391802a0da49f542e3872220fc70d82e3010e0224655801527d6158c1eb83f909a6216c6a184851a2a10c423f88410b510f5e2b1801527d620fc0448cab0722386c8a484c9010e32f4698892d2356458a171c83f07ae0b8a16fc72105be1c721e8c3f907a10b8e70d815b05c50f5e00a93eb107e022465584c9010e32f4719835d1052158c69891ab1bfe24b463d907f21262f0489e8e2c85c716447fa408985c620fc719801527d60f1404440399a96389401c42e3810e225423f8563010e225439d82e31f12178c69886f9041e4de485243c980f216242a0902885c720fc1718ff5010e036a171c83f1c66158c25080871a620b8c82190a485c70b8c8128597107e38cc2b184a1225232246db42e3907e158c2508db30cbe1954871416b98be09c200ac83f002a037e655808701b63fd42c88d3119d238ca00ac563010e34c45f391ab107e005481283c90ca60b8c3e6816b02b63fd443580df02f238947c4416b87920b8c2ae856302d620fc00a90251d16021c8d58e1b090a39d433290b70c6e211c0b7c16f1dc10b8e1e480871a62158c0b58d9f107e00548128e8b23561c7424f83911c360b8c73a86650a350f261e4839182b60e421e4c56302d6367c41f8e8b010e34c470d892d0ac605ac6cf883f002a40947458d271c360b8c0438d3128862f9c7c9883f002a40946de8e3285c72adc3d189e90ac6021c6988be7235624b49508ca718aa362c6a18d8905ba126c80f8c331f8e255a0b5c015204a20fc1e48e1b0ac605ac39c8ab71b1619940db91ab084215bc7198dc52126428a0b5c3c9107e386c2648015204a109c2b180871a622f9c8d59443036e05ac55b89e90f46362c6538d4318aa199416e901f11023f1c48182e311e105ae00a9025107e0f2470d8563036e13245f391ab0f361e9c4f883d709a62bdc31b816b108d0f5e73a81b707ae199457b88970c6e2434a1f43d79a4e3f4435943c9802a40940438d3117ce46ac41f815b1fea0f247c480df8caa188c06f43c9879238942b1817910d10f2600a9025107e056c7fa8623079215d41eb43c98ca60054812883f02b63fd431180871a622f9c8d5879926aa0e347c480df908e0adc06f438d8d2e393a06fc5970b7e26cc3578f6b1056180c0c680c318d60e3492040158f32005406f858b0dfa1e6404380df0b1620fc00a8653106a118470d40df802a3a2c1e480df062a00543298e8b107e0f2470d885d07d221643e68799103e1af42a543c98ca6158c41f815b0d0a3fd466c8f88802b20fc00a815b1fea10ac1e4422b862a156a00ac835084e158c0438d310f3220fc70d8491214a47c4a21809701be3a2c2c580150626400441187cd004a216442d871f19d63fd42c3822b01c201743168fc511e1005624880df1d16162c04391f1107e34c470d8563012e42942158db7106a1e6400a80e10b0e118642c84610ae5161e41a8799033a19bc42d85739fea1f3401288188acf1e8c6c58d43203e3152070c0871a62158ca218be7235642dc7c9925f156d005641f815f00fa03847a7858f002e3e247fa85d90029) (ReplayFast.packedGroup 6 0x20c040807f00c2017402f92e5054232444288b411c591486318862713ca278429089f50d5e038c4e28703105e27a2381d1291392269c1a989cc8d5f036c041808100fe0184055805d00be0eec18d833b0d5e27144178b7d041e27243ad8c15139a315c4ea46af811a2732290c3bb063614842d18579066d148629089c906360eec31390a10f3220d44f0882b0d5e037419d81ff0dda27a460f8e4d0e191abe18d882b2142020403f805d0d5e22c44698145181a4b4a357c31b1056017c1dd88c30aa634fc2bcc3571399154e3768ff88a43189c88890a1106a020403f805d07760c6c1b68707066e381c5e880dd0b46051441588b311aa303222bc4571de512c6297852d1091116618681d9288a1134035922a840f01ec03b864e830b11643008f970a4231c42a9848311ee12aa0b5cef50b524c2c829410b8c3a056c416816b15a100560ad8185021600547d8410b82b600943938294802b056c25885791566109c5268319107e061456286e70c3a25f44e085f722223c5477a8a6320b230e400a890124b600440c4840f0216194c3058cc90d5a1abc9c0879515323c0c94690af022209dc7e58c491f2e3e7c7368e5f162e347c10381f4802b20fc00a45798c3a056c974863f06261f1440d88231bda1b0c3ef81a10b6a0042258c15b0c3a4c0a0c2c15b0c3a061441892b6830b056c0c28a4d02b620bc4188a1b0632187414484b125d215e418987c5104628d42ad86bf04321c3460d8d75211112c60ad882f159e20c456883191566005478a8cff14c60eb4483418582b6293418c861d09620a5451a8831051215e498080150f5e1f8c65c81848af3056c56885790c3a25f44e085f722224ba415183130f8a206c41182a10fc606845658a6307763bd44248b371daa1c0c3d08cba896320c4417875106f618740ad81cb062a005497481d904321f14226870d10c612c200ac15b15a22acc78a8a6318c20052393c765004915e60ad882f25de2b3a258c31525d2387c8978ded1a71122614a8a3506da2b3a144c74d004900560ad8ad120b2056c56883a1159e43d4423822f25de0052117c32d0af100560ad83a1159e2b4456590f510861e8c4be85f722221e846358875120a227c61b8a77002a3bd435389c10e06209478185931d56078c117906d081a054407483a3051201f4244850708da125c25884bf15122b1439f872104622932117c1e3077a056c565838b0bee332400885490e4e0fa45268347045e0b5c11887e119011c9e1d283a301d20a7478987268e0716a4415852f0e05241e92d89010022103c6ed810a90030db477a8747041e408c4218ea110021baa47ac7570049227679a80d2912b376c0d9465b8cb63c1a420c6d91c91203e4628212900320a418e90530b511ff643f888f116621e422a8f368fbf317c53145678f42159a163c2c7030601f2145c7e90f220a2c936465d90b2216c6c08fde8b0b189c55042bf8b0a122c27a42958fbe0a5415f865d1566036c7478c3714ee341c83589cf14351f7e14a87df050729dc41682828fbf0afc89d82bf20d60a545598a1b105a2b4478189ce8b8b17143c847b38f662b4215fc82f057d1df668385a8857f0a544168d25157a2b44544816b1a8e2a9a0b5c3a102d50a5651a877d105e2af41078753052a20b456882bf182a293449f8a768efb2b1414a8a35105e2af40ef8c348edf04245c9449383a2261a14ac767019a305414a43c98eb21794066858b20d620bc4d7805719ce12cc27a8c1326d50a5650d8a4d146a20bc4dd8abc8257434c395412987463bfc21182f30e5904962f284f509e6119c3b740cd8ece162c066812500f6150c5074125819a0f242f28767107a162c09290eb0d8e04ac0e781d51c7240d4008846717de2f142494125819a17943b3883d0792162c4168089105e304c7de846701b640d48b981250256174c367877d0146159491140cd879217943b3883d0b1620b481e903f02561b44367856d105e1f7c0668c11244600443f186810c9e01dc8228a0e819b1d9c2c585e5107a0f2481f812b0da21f7c417903d0d9e15b40928129105a022406d91c122e6193c03b817b141e0884822877d09621a1c0698011124a4fb406682948efb194c352809f1bb6488c8fa87cd0ef91f7e03d8545141d1df678088608793162c3b385e500ae40d427a846707921dbe41784928e5f15b4397470b90ce45ac432455794de26c44f6896d148a4fcc1ac40d18bb6178c75985571d66004c30e80d08dfb1d6c1f187e317da3324445801081a31d6c4178c3d17da034466480110fc6222a34cc7e30f211a5e23c86f88d171fa43c846758dce20d4717873903962b1232bc3cb1f8240aa302c6550cbe1c2a2e2c3a722f620722cec65512a6044c357410d89721d3c398906703f616742e28fcd0bae27fc08681ad120e00241d580668b8b16743a7873120ce07ec611838d163633e466484e90d0e06ac00483ab2432295a2cecbbf0bc216722dfcbbf0bc212e42cecf7b0e9e04242e685712469161e4328867082e0e322b9d395004d158e34480de8aaf002411b41f38c5a223a044c82f011207cc28dc7f30d1111861d683bb074609c20f9c08910d20bdc0f9841908c107ce04487eb03e609c418d88551c2a0d36781921c83e71f94044416d85ee4cca044c16104e202240ad885502da146c4168e151b62)))) (q (q (q (ReplayFast.packedGroup 6 0x2166d4882a800b006c00289b91192023401685210776428442382b50a6202140458e0703ce0324107910d0ef60d8e046802d21420eec4238531056a1484635831b0bdd032685083bb108e14c404682b5005a1484447801b13720c6c0858363000e20aa045c08d005a42841dd88470a620ad429088c9000a021443f88e300360444213831b07fe1c1c08583790fc1021600d83bb107e0c6c1c5815f0c6e059c7bb8aaf072a0d3c0ec83e91ac5001621383bb0636211c002863702ce3ddc1ca83e910c5001685083bb108e14c404682b5005a148418d887f111e224c45988c311ae238465a824b021620ac00281f3000e002c0f38393072e100c0a24007811a428415a83bb108e14c4290802d1126235c44788c310fe22cc18d8213193e4e640648145011606542d24005800a021400389a904262d6464f86ba91c3023401690a10776211c29882b50a4221fc4598c6b11920c6c0ec862d021621d44158e410b9e0fa47038bd103ce03242fe8145010a3aaa464c01b1192285c52483551192234e00d8cad142d23261dd88470c5a4dec445cf7710eb0c6c290808d005a0eec42390a10a62042c3f0d33b105518b604690a1056a0eec4238531005a148418d93631f9e0db47bb8ff3221907ce04690a1056a0eec4238531005a14841b181f2867700ac31c85a31116223a142c7e305090aae0ec9445048b160c6f688211bde01ac84f408d86360eec19d802b0a424284423853102e20234373862d048a21fc88688b310561dec1c98397032a02f40138144848b0c6c1dd833b108e05c48508d3f04a2006c1558f67072e065405e8627048a051445888e110ea2b3c1ff83ef0fc121d618d83bb108e3d9c31883e91a7e31cc431ce4106ae290451c8c7726f51f8638383788c5b0c6c1dd833b0b46211a046c31b07760cec42385a30119154e7988790811b0c6c85080870ee20eec19d8d3f003602342108ab8811b0eec4238171214214c401585210636408c810887f112622cc46b93990c4e41641dd884721420c6c2d180dd105605140ca8e0717a2023460643638776211c31690a10a62148418d855306c516967fd8e0686c7042c41542518b4a056c29083bb0636428442387990a621f841b187710f46021c4318251169e0cdc7bb8b5b00d224a443a88c9004e2692464c31b0b460374445cfaf105521d63d185310b4639a2128c34f1c820c543b1825110361fcc00884151dd5218e1dd884702b6006c49747e18776211c0ad801b125e218c3f083bb108e4284298852106360da4639882b169e0cdc7bb8657221607ac447910d0dc21dec1c9839707d602f44c8887890c71f841dd8847214214c43cc815b0a420c6c4aa899914d220ac43184e914e21e4413b88751ea20e4a43ac31b0b4a42843f0886310561a2443a886689d31b8c3d184e890eb1e641f48e0725921dec53848638fca1fac5388b4114dd1f861dd884702b620fc79183bb108e056c00d831b125e0da499d47df8c4e2a723cdc6d3151d1dfe4dc897515b1161640c881b0e5a1cac2c1858b05d62fdc12144918922219a1b1c5a502b6006c29083bb063616143bf8ac7010e2a844da8971156e1d949b18849166e28bc315862d0422223c2a9921d0eae0d8c150477f8e0616923b2cac706ae291a2c2c6e70b4a056c00d852107761c0c2c28ac7154225c4523884906ae164476a8b37056a443425885a88e4f0fa443347058ec644ba2d2c15b0efd13a674a877b09d1154e2fe8de703ce4b4a274ce79072d042e15a92210aa5006e085801b077613a40138aa689e31da446444e9821620fc0448764821720bc00d83bb02b60a5406d875b15f2056c14a804707c61d6c08587e31d7629348ae81bd244e286c7c3888b0bd6144c38243d7963613a2149d1a5143a0d54500408d8116051200dc01b011a3c54793408d87ae036c3a986e700360eec41f838b21424f643cc87e30b4a1e4200dc29307ae036c290831b09e220bc0468753182a20f42f285db0e4e25144c4801b1412282c362858f198a28048ac85ad105618ec3a48ec501ba417a393c4f106360eec3a9883d0bb6179441780e31f421b1487686e51445023614983d701b61d4c4178c151422023452144f187760c6c1a7837d06fe0cdc3cd80e31e310a4e1eb80db05260eec41f831b0716253c78d875309e220f41a78337134e038c5109129140d13c62f285db0bd230c21ebc293107e0f5c7918c5e87af1dfc27883bb06361f141eb834f06fa1e6c41787268f370eec18d8337134e3a8a1ebc4f10f361f141dd831b071620bc393859112be1d4c362882b0daa0f5c3f18ebb0d261e5c4bd91c08f371e6c3e2c75318291e6e506808d147d13c62788f591ea91dfe41f87659e96317a393ca43037a28441bf906b2252016c51590c106a63682278c3bb107e13c44b689b1153e499490788490f361e943d3852107760c6c73590210dae1bb473c93991e564682278c29310aa0eec18d86d3105636a42788727240a470c0688c5e8e4f083c39e877f06750a4e57083ef0f32381c13b87270dce021c21383bb06363c547f7802705261a6406d4293877620fc1498a9b22523df2393cc3707de2f440b38ae10a620c6c7b385210e4e2d3c44989270f521dc441780868e4f109c1dd831b1e2a1c9c85e91291e4d1c9e1b28f1e8e074b947988e77016514862908c5e8d5f) (ReplayFast.packedGroup 6 0x4744ee8685022e276439f80af015215e426b84971a660d2212bc1371392020c040807f00c2017402f84f113aa15141f48d4313e2216c3e6912f0f5e095a2a2c579015214844f28137139202ac63b825a880701fc040805f01060174030813713921d8c12bc25716f9047608b89d90b6604dc4e480a90106020403f806100ba02bc02f811d16fa1d1435484d7092e46c208ec11713b214844f28137139202a4057811d138a151426b873f13da492483487cd13fa216c27883e90805151609b89c9092e128491989ec8a43095c4f48397815e02ac35a8631072d095e08b825689d31dac2c58d490d1235cc11583150fe200440e888c100d61b3208bc4e913aa045c27889fd0af202b4055843307d2373c9c644f189e2273208bc9d5139a045c4fe84f187ea12c208bc9d50af246641f4811682c305846a587f10ac513a609b89c9091e0de44e2448f862a123a021c043045512c62bc8116891f0dec6cd442d813201f2201cc7713a904764e68579015202ac08e4397906227e21bcc579015202ac682436593ba0d8e73986550cbe44420a7c0a9015e11fc0a7433b8b12433c20a868900221b342a293cc84bf1d8c5dd425793b21d14686413784ae27d41b6807f0102017c041805d00c204dc64880ad0152095c4fa874104be08b44e642e581da3cf212bc25705290b060718c0a85070a0c4ea425780fe020402f808300ba018409b825713aa20bc5be80db13c216443138b0b13b241ac61f89c485070f1495941718582086a0a2c61d10a504de02f808300c2020402e807f02e238b414189f506da0b944fc85bb13d21d3429089d1026e1d2c4ec81451c461f3429287eb13fa216c42c83e90ca60cec8e989e08677194c334865913ba3f344f241458a42274424b84b7096612e44ee8f970ca60cec0a289e0867723ac70e84bd01d105167cb858f004e189c00b8db50caa0f14421832d13fa27944ea87990d5d04de0b8874d015a02a412f82230e6246dc09b84970f9a14943f589fd10b2194c0a289d9096612e447589dd0cd22782172c28313ea0db402f808300c2020402e807f10622df410787471e150a0e1418295905a27e2141d0dd052a095c14189d4852b095c4ea836b138a3e6c3e289e485131fac38542838ea602a40558c1504b734144e24257878a0d949594221905a27d210fc087108507ce4f289fd271a3dac32f80d113b9047607c811c82e307cc0b88083010201fc030805d00be087c3f187af0e1a3aec56a8fa91031087e5be821f0446083c05680a904ae096c1b2836d06d61d244ea89f5138a41ac4ec421f82e2404a0f9c24b133607cc11082c90d3107ce125899b050906b63f187b10f221e3c40d8819137e0b942af8533062e00445af807d10a605ec587869282e31d5402f806100fe0204041805d0e9a2df439b8d0d13b1059e05680ab07d610b20a2c0a9015e135a064c85b10b20674064814515ae278488289dc828b269488289a0819319c43368a8a811b07443618f31103d005604680150bca0322046c82f002a023454c85db019313c414a408d83be005414a91291702286a00ac015052a20b469291c3256d005600a882d15a217ac50d85df1e06273c5594015905e00542f1882d0f65005602c8283105e0a54003c37d062a1da45b2827503ee087a002c251000a001c2448ed507760c6c1288005000e006c5678a3526c602341018eb5138200b429080150192223c6f3882b1bee13a488640c98bee12c4315877c802b03241dd831b04a20014003801b159e28d49b18abd001202340ff8aa7051205144b5851f002a1e643d0870d159643bc92d848f00221234340941f26550516128800500362b3c0038a3507760c6c2448337011a3ad44e08521028a2124001c02d1126249c63582031d56037441580031e750516046802d04a2006c0028acf000e28d475a852110fe22cc44988d718d64d8c55e8aa70512032400483bb0636122419b820313823aac06e882b1e760cec36e8acb27322b143d7814503120a82064c01b04a20014567800707760c6c2448337011a28d41018eb526c62704016852114ee4284423853102e244341b186e12645001e128801b000a2b3c12580c9000e06b49d28874800f03241258251000a0234016852107760c6c5598b592142211c15a853110fe042c459882b02ce001c00581e71ba106b6128800500362b3c9778251000a0eec18d833706f2094400281f3157a1d8c1dd808d03fe0c6c19b84031512035418a80c9049600b429081d906f631dc155826d07d2279c70381ad03ce0a9c09882130bba23147819159112507ce1288005077602340ff801b06360cdc1cb80bd062a03242908211041207cc6568a1b06f631dc13683e904460d1c5264403862a1dac6d18378872f0eec18d833704a200141ca83e918ee0de60718a1a83e7092c4e0802d0e6e23d43b1876b0eae2a9c55e8a89158a21c46fc8ca515d50326128800500362b3c1dd884725de3dda002c005049641640f9400581920eec00288471c8618b444541f3800a42841dd88470a62023415a802d0a420c6c43f810b116620ac0b3840307de26640f98007001622fa0b3c3bb108e02347038bd103ce17f400340c98036001485083bb108e14c404682b5005a148418d89b914e60fbc7038bd103ce059c4498c6b124e17bc15a86ed0ef61ea2045c5dd2535)) (q (ReplayFast.packedGroup 6 0x4b60fd82ed048502c605587e30f621e3c23b805b105a28c43c88a8502920f545af83db07ba2fe428485050a66207c39a830d0882110c86684c30536004450b80b1021204b20a4c83f23dd04de41687b1026e214c0a480250c8a2bfc32091d0829320b43d8813710a63abc2c88148829f20b40128f4515fd052630e8b0b150904de41683d514be2d7c2e18eaf0b22140456040ad905a20c40568ab881571f8c05540ad815a20b45af85c31d5e16441ea9026822f1dac89740ad905a309436986d515822b1c055c7550f6244bc0d640638156018c1be875b0fc63c9475d831509be2082055c063105e1d6c3f18ebb062a1b14054d3510ac2208203fc6c5000d018e3ad8ebb105a018c00a875b00fe02a4809822301560e8482380ad012a281c5338f23188102b651e8a03188628fa055c2711e02006c97940a980fe12fc26083e3002220b4031875b0fc6404c11e918f172602a41d086910dfa4dd420e880513561942054c82d231e2e4c3f18263214e02a40a48e271bae45fa054c0d301d601e42c693d3103101fe24b806307c61d6c1c087e30e5a08f4894807f24ba486c2f18269021217440d581a501a604d407382651c4e0b448e0407f905a005403f808314ce31d45354083803630dc13883a11d65020632e83a11ad901fe992893280c71d6c3fa870a80c324f4603879080bf2a5c7148f96805301740148fb300a5017603189f50152017406d89e080bb02b44fc862700be017462089dc80bf018c4fa81371392271402f912913c9017e1b2805d80c627d414a805d069e02ac141405d80c627d403f808100be020c02e8061015204dc4e48d8d105e27645be80db13c202bc4f285db21c102be30f8d468157018c4fa8137139202ac2ed91c2815704dc4e4806313ea1da48e189390bbe20bc02c80068153273405689f900c627d405489e10742006c4e840a9822e277405489d5015a27e409b89c900c627d43ad80af0c4e31044e28c1520322792054c0a9015a27e405583f506a248da08bc0a900c627d408b89e50bb6273405689f910aa053c30e862713c22e7c1d080ed10763c0464189d4829f018c4fa813713921d6c08b89e502ce27cc4e2814f13b1059e03189f5026e44a44e44117815202b44fc885500c627d435381f3022d053e03189f50106020403f806100ba017c4178d9516f9045e03189f5026e272408b91c313a9045e056907913f102b60318220815327f403189f5026e27243ad828880c702b44f2805f00c201fc040808300ba096c5be80630e7227b43a289d90af202a4055836313ba12e473986530b9a175c2f082e4815b017c030807f0102020c02e825b16fa018c39c89ed0e8a276409b89c9015a27e412b89d5062a13a46b9822b13fa1f34292879903a20de2056c05f00c201fc040808300ba096c5be80630e8a27642c58117026e272439c89ed047a08fc39b804313aa053c40c87b10f8e374c05681670e1604a20b3c05f00c201fc040808300ba096c5be8063026e27243a289d90086275408b8223139a15e46a889d0815b27342bc83ad23f602b20a7c05f00c201fc040808300ba096c5be80630e7227b43f584f113f902b60b389d080c7045c1118579139a148409b89c9022e088c2bc805f00c201fc040808300ba096c5be81c91c5a02b465389ed0eae08f411f84f113aa0c5420186d5139a20d403189f907aa111c1bd814f2736323c4ec89dd01da2fb41d1818b1316004415e829c80c7045c09b89c90446017c030807f0102020c02e825b16fa072471680ad194e27b411e823f09e227542018063188e15143e687ed0a4a216459481590ca613dc2fc849513c1151602f806100fe0204041805d04b62df4623861d193e0eb409b89c90eae045c11e823f062a455c4f084b113ca0d8c4ee925d19922c42258c44b104207442a240ad8392100c4fe856313aa12c41f485a50fd602b22d2c1170af24acc1d689150745158e4fe805f00c201fc040808300ba096c5be8117044617c42088c9118fe4982201c05f00c201fc040808300ba096c5be8e2d0daa045c11189cd0af2274419089831056164488841c98af2017c030807f0102020c02e825b16fa045c11189cd0392324493087cd080627444c18e3b0e4e27f2201c579022e088c4e684030a430fa4940440380be018403f80810106017412d8b7d022e088c0e48c9124c21f3471a8d71049107263f181c913aa13c405689fc8393045c11189cd0af207244e889831c7627f41cbc3e916ed072609b89c90eae0c541688ebb0fc6045c11e823f0b7247f403e839713ca0d8c4ee925d2436026420781c9231e22521cbc1d71042261c2a240ad822e088c4e68579015a02ac43383e9086638ec4ea841113a10de64228c4f10b5096e1bc813713921d8c08b8223139a15e405480ab04ae275418a8bbb072e260c4e891fd2892096a1cbc379026e272412b89d5062a444441889f9002e009c1d6944901c6271212bc117044627342bc8d5109e2095a1bcc39713c904762c18def0d8d045e1bc89c5023a14844f2811713b2273409b89c9029e27a492487cd20d2100c42d89fc8a8b160c008440387d204dc4e48c7713aa0fd41f5825793fa05844e8411d80fe020402f808300ba0184648852113ca2734201825713fa05844e8811d07d20fac2a289d4823b273429089e504ae27f40b089d10642) (ReplayFast.packedGroup 6 0xbec48c437d81a200544838aa506b21da454d849305f6246454f875306fa161248cc0d1144e28fc1a98769153624644178a9d041e4182249c81f0b0616242498010924b241c4178aa1154a1da454d80d1144e2a7498e891981a2289c4178a9d0e921cf453d83c9153d0d6653480d1144e258451f8fdf06b11da641a8eaf0ed22a2c3538e3d154a3d2c51f882f153a30dc8278a69141a41ac6a689468ed31a9c5528f4b147e0344513882f153a0c641078353186e29a41be8a9f0da61cf410a437d81a220bc3a9893923b1034641a8eaf06fa3d2c0448015154a20bc8948a0d0ed203442f28a8b0d8a28fc66e8a688ed30df47a58089002a2a948e18a3f123229a21bec82d154a249449383ad077609c41be8aa5105e210c10f87990ed20c5489784471253103c7984927905a211c5524925986e29a248ec99b1fa524664b08726921f219c4a5878e920f20d475749018146027c34e48f98806232c11a48f78f8e214a47acb43080523c6050809f098a008c124406980d223e2470c1b122d113fe47084fe91d7241415e48e387c63982470c8cf0839235e10583cb21f523264be896d0f9e25c2460d215156922fe9bd833491431e8c3d082bc91372abc54a93ab0caa056c55148999c8228c41a98a48912f20342e0489588ca100a449ca9f189229ea448c4df1165223e0dc81028f371e6c548488d88b20af2445c3e305791f7e3ef82cc826f4c9c211403b8076335a02ec03b026d000e01d805d00051dfe02e877e82170174085488180ba44320b5c03b00ba05aa400c03b00ba20023fec03b00ba1ff243fc03b00ba226206cc03b00ba036243ec03b00ba357a2b3c05d0acd21ee01d805d21b521e602e803b1be9038601d805d01c10ece01d805d0765169e02e803b0b4d21d601d805d11e121c602e803b15ed1a5601d805d0d290d6602e803b06b108e601d805d04710b1602e82c490db00ec02e8f6490bf017401d8f3a878700ec02e83c290a300ec02e8f6280e700ec02e8072843b00ec02e821c8f6f017401d87b68b3f017401d859e907700ec02e9052894700ec02e84a2900b017442f437380ba0dca13dc05d007609ea256c05d095919e601d805d0cf11f8601d805d229d1f1602e803b15a512be01d805d095d1ece02e8b5a8f530174938479580ba268a3bec03b19411dee01d8e6c8eb7017474d405180ba01423a1c05d26791c9e02e803b25d902de02e80b68e17017401d8b5c823f00ec02e811e8e0f00ec02e8dcc8dff017401d88a08dfb00ec02e8cee8ddb017401d90628dd3017401d89848d77017401d91f88d5f00ec02e8e788d53017401d86e88d3300ec832465d8076017484b462d80ba47aa315c03b00ba452a305c05d00762b9a304c03b00ba1822302c03b222517e601d805d15d117be02e8c328bd7017466a45e180ba407a2e1c03b1c8916ee01d8eaa8b4b017475b457980ba3ca22b1c05d00762e322aec05d00763a722abc03b00ba3ba22a2c05d00763bea299c03b00ba32ea290c03b00ba3cfa284c03b1929140601d805d1dad13c601d805d1cc513a601d887c89bf00ec43d44c380762c0224ac05d0076309a232c03b10f1116601d8af0883b00ec02e8ad6880700ec02e889a87c7017401d8896877b00ec02e8880872300ec02e8890812300ec02e809086d7017443f436580ba224a034c05d00d10d8e02e888e85cb017457a42bd80ba31aa154c03b19c10a7602e8cb08533017401d888c852b017458b428b94d6181453340cda25241ac06642838e862f4a134ca2d0aae2b0a132cc9d1d2e28aa131cabb1c2e3f9437c425b8bce381212bd38514bd08fe3fb8b5280ff07642f0807f206104c60e68109026100fe712803e8183017401d832115c638241ff8e83212641fc2ae8e630122031406088d7105635bc1cc82a91e59089e01d85fb1669088601191c88393359c9fd907e82cb0e4c1cc8165032505de2068da682cf164430f85aa80ff162c8d18459226101060ec9016807f21b4008403b8076059a01ec75d09721784643403b9f0a00ec01e8220807701044d8913b007a0164417807f131a01044d8913b133a20bc4d68749007a26241b5803a807b01044d8803f007a178c4c88319029e26341a9834a829f1d6c819404182ce01044d0814f039226b439d873d133a26340bb85df1af6088613986fe829f059c0a7944283e7219c43292c907190726417816782ce26e20c5c7e51d2205e4433416793220d5c37f414f8da63d5a020c03d008224ea0a4c755182104de02e8ccd01fa308442e85fb06823faa058c2990522054c0a5850900f902b604f842281571ec4416814901562b0409b86d3015a214c428861d159e02c42e185370c923abc3c78aaf0b221f9c32c902712320e42058c7b1029202ac09b80ad10a602c43c787951e62059c57f814f077a0af41138edd1805059e416814901562b043698eaf0b2233a452440b1815620b456087b1029204dc0568851159e214c30e84f701623abc8e0859102ce358455786590c01059e3d8882d029202ac09b80ad10a60c4c901808d0b16207c2258f3107d206c43da8bfb18d902c63d88149015604dc056885315fe191c232828b029e182c189801118020ef4601822681571ec405587e30f1e02c4429853702ce37ac57f86410b1a40020b3c7b10fc61e3c05888530a6e11dc3c891c10e6a))) (q (q (ReplayFast.packedGroup 6 0x33406d80d10026006c00c803900b617a44178089002a2ff4067c6270b2220fc13480f905990336009801b0ede006401c805b0bd220fc3a98bed0a4a305469e83e700221cb40228c1105ce174435e8799025e033c85082708073004c894801b905e006c01c80d10b22189c43b801b105e00e406886270b22006400990b50b5211fc3628a64803720bc00c80cd06a203442c8862720b2408c8ab87a50526478c18c80df128a280415e820f0672037434c801a81bf33b437985a8819b20bc50880e3003220fc1a880d1240e3f9a041c47f0e92383200dc21f0ee2416400d8ce923c5006e4b488810a5e16a200cc82f0032006a01cc8af01b5006641f801300320e842f280cd0b1600e404186c70d9e407410394190302068c86b40838bca03343b3883d01060e8404486a51bb60694443917321d5020e2c580a1203a37bc8c18e3880731d9c2c5814f221e26bc2b6910080330e8406880130bca03342c58767235200646bd910f00ae1a1c81f81250022150c5f74019a276164485a826314dd004e41780130105005e6a58e25071a037a009c013026e005c3188c37003209c41dd81771091006601c801914dd05de3cc80870fca07ca041c82f026e004c0ad80d10b22020c51e879b19d1020e0418177105e04dc009815b01a2005c0fd906f0c62351c55a41fb83f62a048358a6e83f7056c068859103f641ac131ca6d220e28e20fdc15b01a2164453f9107147501a6034848282ef05dc009815b01a23ab400b4177826e004c0ad80d10b22280c50991071e3104de09b8b77002504de009875307ae2d8a031c0e31411004e417801280c302f40b181428027004c03080d100c6005400b865910b21f342c886311a1224dc6a392a080c7005c00986310ea6210c10f879900c61f8c809881905ce45f412181fb0f2501861d0827101b624542e44013905e005c009806101b603442c88631026e21dc00b801300c204dc06d80d10b2218c40bb8c3f142505de0098061026e005c03080db01a21644318910716f504de00a80db01a220fc83582690fbe164407cc0270da60f146748a3880c320bc3ac8013002e18c400482710742018425b84b318a61e64043909120261f8c12181fb0a71018675d821e8027005c318882f0026018c10f40138026005c00a801b0742034432c876d0c620c5462891868027018400b801500360e840688659105e1db431880130702015410f8de11ef2477c603893d026d018607c85df002e005400d83a101a2196441781771bc2005432c85df02ee21643e6876d2386098c1c0805500c23de2131c5910c6241e491d4177a386466a07cc5df0eda2b7a009c0170c62004c61b9040802f005c0418a6a802f0d4406880f920d62c6400b40f986a220bc5548a7d01a23acc6a340078512001c07c817704c6033489d904684c7098c07c80070512194c7c7929084c705dc144929f15a105de00380f922760a240a79291152e41ac9ef414fa2360f2207cc28901b605dc2c8882f15762b0c3698ce91495017e0a983a4808f10a42fd841c800f011c1d08271029e1fec2f4800705120022023c14f0ff617a414485e325222a5c4178abb150e001c519874900be333c24b8ac30ea64fdc75d8262800f20bc144804700b203e41a98007214d0d4e483835281f30d4c023814f105e176c07c88af154903e650c8a4b152e03e41448c6915a10d4e0238a19105e3f944714047829e2a1c14485e90bc62a5c948891b029e17a42f1882f1fca4c94031882f008e3d2c2d4414f8ff624941a9814f14650d4e4928a4b105e2a1c55d8749041e249c53a82630ea6404c111835306320a248478ad0924f24943fd837f12fd1a3e34781c4924b1fec4928a330512036c0bb8591105e2aec5438b0b22523d2a492c82f20191fee4178fe514321fec471c0e311c51fee5258a19105e2aec4dd8a33115e20bc50c80e305123f943fd48e38512036c3fdcb3d02ed1da632e82bc8ebf2e8c471468f872222ea144cdb10ea60a2211bc497176d004e009823710aa1da471e4237802a056c009875f0d1d004e32982370ff638f400983a104e22456031800886bf0374072888c86a30e8400dc01b04e108de32989150d1e2f8471e82370516194c48a868f17c2005471e835f04ce0d4406d90131233088c4c149158ebe1dc43b4c82f0b911d7e3b8882f1d66087a347caad1526197c32a801502b603421afc76906be194c0ad80d10caa1d4c3b3875f17c22a4453c8a8f1f1235521afc65306be2454434886508321fc43474915874238f21afc653122a38f43a9835e922b1d4c555815b0ca62f843b3875f155a29f47388add1a01241e41788af80c6011a3b4ce3d0ea6036a054c3150eae02a4395468b882a0ec21accdf90f51094653e8dfb155505d6097817501a5092612489150d1503460688a2704a229a44178a9d041e20b4552893f147d09464168aa502ee0d6455088af04a209c21acc0d1144e20bc54e882d154a4c7441780d102ee289c54e87370e7a0a2454f417782ee09c441a8eaf154a0eec1ac437d966629ea0bbc177075a0d660688a27105e2a7451f820f06320d4c19a4177920e2a943b48a9b002a0344513882f153a28fc1ac81770f3221cc54f8753182a473a0bbc015120e2a941ac8925123205dc1be4919802a241c55283590ed22a6c4928f310fc6103c0e88a9f0896) (ReplayFast.packedGroup 6 0x1d3404e454388220d12280c6d501a21404551453f953a1ce454f4501953a021c62244df83ae375a25bd11d25ca12443ff8010896718742a344a38dee0cc4422448381a22a8c1f9c357147d0d160028a54849b0c54a2241fd802e2a9a0f8c3f3083907ae6338323068d079668985631d3d02ee1d7831b07160344551836903d628fc1f581e503f631cc19b8d5101261c9421780cb049a02ec08981f083d7315c51f41e583ca07ac0688aa306d2295418d83af066e109c55391bd0ce610bc2188f7102d2181405e8f4c83d729540028aa50ca603445518369084e2d8c20d8a3f153e2a8404986db0b6e39aa0f2ca55000a2a940688aa306d20c6c1d7833718e6109c4b081eb1d3e2a9c20d8aa1147e16646a8809318ae0d6c0f280fd02d2326c26f88ba83d729540f585b301a22a8c52a83af06d20c6c63983371db628fc1f58d5101261c942178f0d049a032c05d81f182060c0446e88a883d7034455183af147e0fac190835d084e25845458ed918e60cdc6a88725085e07fc7a3822303ca093406582fb144e0c042518f1d11b21c3c3be889282331b7c232409d953e0c6431080d115462a9c18c9093128629a482c8961096608c404e841d03fa3bd4280409d94d212cc04e896101a22a8c5538483144e0c64849894320b2025c0db8b91104a07c454d83e903d631dc506409d8462088c4b080d115462a9c2418a2712860c6453490590e7e1c4c3888a7b10b620ac24783450c5a16ec2698a0d023206dc04e44b392c203445518aa70906289c18c90931286416464784b317961f644c781b70ab2498439f8a9b172e2a7453d8aa1062a1ebc2ad44b387c610741c882bd03fa22a4a1688431dea14bc696810289070c64849894320b200143a088d7045a34844c7841d118e07f41438ef525c61402230c639198a14bc87b4457958a056c54f444d953a056c55e443986d622044738843079d0f2607f8349078f067466643a1971250b444541f1868a07c442e8b9107c6155c15e942d0dfd07ae18c80e31b3216ac08d824f03d50e0629291b686ff085c3a8916c86a71f8c40e43519b1e3bbc43a433d852e0042176c40910ea23cc69d88bd03850b7e6c78226859b194c43242938e7e33da144c6d3202109a63698bb505be23e2131c74d07ad091e00b87b10fca243c432406989722d52000c00d000201a2103c23307e20d1a0fec62712c218e417241fb87e619fc218418f885e063c21a410b8c7618e44b0882b021621120f5c63b0c7216b419c83370dde07ac1e5888906c5035e1b780e319da035c19e831d08b20f2c15e41af89a6162c53d8589034648b430e8a7b1dc23ae20d1c7990f621f045509195153906061168f6e82d70b94583414f861a20246bc413788261054008843900d64f3209ac4f90c4a1802092c37b1be100963e68855105a009430e8137024a053c09a81d9030205dc6b0909d034a4aa41518313069e24dc22581af148a0fa418c81a2826b00940a781370c3a1f3442a847d026a0c541bd881f089e15d46e44135905a3d0c01287cd026e049430e8135106247c209ac82d1e86215423e92a911920db44188485041e04d43dd900f1d4205aa0a7c1370f9a21545af83d50a7a192468b881f08fa0c5497d4025905a1f3442a814f0f9e081c4298b5f03fa0c54897881f004a15d42c48aa108fa07ec32c9230840f053c3e7882d1e862e740e983dd03f605dc954836d035d053e42a814f03fa2d7c42987c1090a1e649548abf105a420c7a141fd90aa1f1c42983d51a2e4bec23e81d90302401a0a7c82d1e861f3442a831506f62c7c5af87c7103e16240a7847c83f720b442a847d0f9a07ec954831506f6173c58f83e916be14fc0128b6f154107ee4168f4310aa092c0fd87c710a60f5465a8d1683f72d7c42987990f8212146989076835f20b47a187cd10aa07640c081a5126e06bc803922d0f321f042428d31188906be0ec87cf0c9235845af83130896291c1f4927c834b162c8c990308347215446481a5153e068c59741a58f9e2c2452341a3904a16a42d5845708f60d7c37186df157d06063e681811ac21afc96a41818bba179c0ec882d1e86215446487cd0302147c3e3858910a6464440f86cd075a0f5401283150ca6345c6d492a906360db47358d3f066e3ad40f5933f0dc20d7a0c0c8550bce24dc4168f4316be48b43cc87c1090a34c465e817720ea4aa20bbc3152891053e41a86a70f9a215442983d51a2e002418d912f0ec60094698920f105504de42a8b9d0c9611f432387c1090a04d43e78a9f0cb201ac09b8d1719f6447a09bce09148904d63058aa0824b00947a48afe81b71ce489e82ad1661033e3b183151f6e44ba066ca2d1b1628ba044c635078d02062148f1707c500e62d7832d109100863348dae8037038c50a4019851e2f1a009c0190026006c01c805b0042033406787530102161439680db0f320bcc17684611089020600980890042006c00c803900b6033400a87cd0101036e396872b0486008c7ee40cf80260064417801b0072016c01080cd0112005406d80cf01a1037e3c8917b103d03362f48c1503b20dfc09a8837109606bc22688172345008600980190072016c00d882f011200543b780cd01b6034406f80cf06fe430401080f98022160c34191be804307641869445089a47140c1824705de07f40108f3481bf)) (q (ReplayFast.packedGroup 6 0x29a41ae82e9059e0fa4329896109921d146a8835b01263eb407f80fd03d60bcc5138757153e224c87c84a10f5208c43be85511ed90bce0648a691c7e2952127c1c5086107ae7d6881b10421e642ba81eb08b211944418403093a16f426b8825009e093c37b41fd819229a451f841714aa0bcc17491b7153e354c513876310361e643e091471549035e32980c914d22a9c5ec8a3e819f3b0c1b640c9819e034455180c90f32201c1028aa503fa187419d86cd09ba074406b8dd7178a149454e8d31108a1bdc54f91e106561684415433b819e194c19d836d8a362a9a19dcc51019d081640388090f8e2e745af864b03ae112c36682f7036215c400841fd9872032206bc0c9019e034455181d703a22f14292853e8193035c30e80c914f608ac0fe80c914f6162c06787cd283e179c3fc865310b22a9a0fec0d11546289c1b6858b141a015c2698c3f0b6220a46d4846f19da176427a820f0ec22a7206bc33b153e0fcc0648a7b0b1640ec1028aa50456289c0028a5503fa283426980d683fb032453d858b019e1f342ec81fd1b061b1a06bc0d115460db406787cd12c22a2c6d48261197e00cc31c863b01e6217c06b433b819229ec2c580cf0f9a0cea1f9c0c914f6162c1158a27019e1f340688aa30e822a7c19dc7eb0a4a2a9c0e88d830d9908160648a7b0456289c2c5820510a640ec1d683d5141a3e9452a4205819229ec1158a270b16358418988230e6e1d843aa8a9d153e1b4c06787cd19d628fa064c0d11546032454e874507e62a7c369820518ba289a102c0c9040a2a942418a9d087a214c1d683d514aa0cec18d8c7709a60cda19dc0c9040a2a9454e843d10a60f549168315019e0bdc21c825f086e0cec0d88424887b187421e8d95141910e606780c9040a2a942418a9d03a210ec798885308722a821f9c0d115460fcc06787e3154203241028aa5153a10e4429922d075a0f542c48a5524163b1c513443981a22a8c3a289610c3a3584151847f201e325c374425f9bb248b2102c0d115462a743a280cf0f9a1a9c1028aa710b2097c54f87e30a01097e42d819d0e8a1b4c87c8e75012e1bfa102c0cf0fd61f9454f82051541032606780d11546032439b874b0e7e289c54f8315106214944118aa503420d12064c0c91cdd06be18a825e819306bc55080cf0f9a109c35389610906081454f87eb0e9a0a84553818903a2216432980051e6629540d086cd0d9e208c30e83151086211c51387a1079a0b9445b81c7058228342ee8a3f027a0322102c6db019e1f34353800514aa33dc95d871d1516127c0fe885910b6067416e86fe835f1b9c06787cd084e25843b888310fca3cc45528aa703a22164329800514aa103c0d086cd0c3a211c1d683cd079610e4224844b0a3e0c54189918500f9033e0d7850f154a081426f80cf15421ebc002854314a9053e2c587611031033e0a78505153e06bc10284df019e289c2878aa5084e0344551800514aa156c553886b1af24d5435e88ec8ab71d0492f86db012e34846a18d8b033a21d2282c1af040a137c067850f154a1d341508819103607442c48313089201f4002918514a9124616c8490829f143c55281af040a137c5e281d70896053c5538813102a0c343cc8771000a210c52a861d0d9a194c6c58a9f0746376c6e980111b3a1cba26fc50f154a2a7426f8a7b0a0a14062808aa08a0b143c55281af153a001452a82050a0a150e1d18d870f1e02c41d24505835e150c26f8a7b040a1e646eb81d708960c54513820f1dc9137e2a182050a1e2a9424181af0b1635cc513820f000a4c7452a8aa109be141422582fb04b2156c3cc86f71d8a210c41386ee8ab720643aa8a9f045a28fa2a3c0b10f1d14162c581d703a2375c008900100fa141471344df861a23b426f881e8a87034455187450e8e29ec6b98a26840b143c55282050b1247f41a24205875a143c55282050f32150c54e8bc507a60d122a1c0d11546150c51383151ae6208453d875723722a7a2a1c48301a22a8c3a3820f205908161d6850f154a120c0d78819103e1cdc18a8443061a289c6bc8aa7108e187436688450ca644c45458543040a2a722a1c85d0e6e25843b0874d14f62a7c4498d6b1f5a2f2c25088250b36066414e87208a1f3ae40d785230a86151c28786bd102a112a2a3c543035e0344551919310a61e643d88b9d1542075c36a844b062a41dc513454381a22a8c1d683d516be29542c487c7103e0c5480a8a268a47148c5af86490b121f1c3668443103d148e216850f173a20546d6450f8b124644916881726ad10b68c9885309ba2e72058c297052202c400885050a1e10b2248c7850f0e1b84291855511d613f20d7c0d115460fcc0d7443d8c96358432483db13b506be0d78aa5087a160c2068344887b03445518491154e06bc552843d07d21a9c40f87991086187442d885d0ca628fc366831920fe337c6df81d9138621ea0d7c491154e10f41f481af103e464c5ce8bc309b906be1f48a3f035e16245af41af86320344551858b14f6068c8c888530c3a150c54f8b09144e05dc0d745438e9a1d5c54e8a27041e3c12206c40d13ed10f621e82e90b06205c40a80112322103c1a28aa4887b10f4174843f8d1246cc553443d862a289c21f843d01a22a8c21389610d9e1b34360861d154a150c42190590f32200440c8a9d147e) (ReplayFast.packedGroup 6 0xb840d881ab0f5e4fb43f18ebd0f1e029c23b8fed0e1902c617081b10312028432980d1000602745528483010a2a7c2138a9b1546258454e82e9000a29540b4931d041e2a840cf8aa70d36139442e82d32046371442c83650f9a237c47983030812096487d8223075a48bc0584169813a2a940028a55010a2a7c51381690be22a9a0b4c09d154a000c0028a55153a0b840d881890142194c0428a9f1536258442a84e50d36408c6e28859057a1f340b483150eae0b4492e91fd01610ba654e865301a2000c04e8aa5010a2a7c54d8aa312c21d1453d8a3f000a29542f88aa70d36216475e80e115410b863298003033e2a9c350854905d22a74001809d154a2a6c4b0885d10b20b8481184e51b8a0b9420e832b9b7a28fa174c003033e1a842b882e9010a2a7c2608afc833f02745528005010a067c54f42e9800602745528085153e1a6c11bc005033f17c452a409d810a2a7c001809d046e2a2c11f819f0146382a0cfc831010a2a7c04e8237151608fc0688aa300062a741748aa10daa067c350852505e6289c3a3820f20ee1e645d6837c85e70c543ab8dee833f021454f809d046e2a2c11f8aa7033e0bcc18a8ed107aa29547048a3e85e7021454f809d046e2a2c11f8003001229541ea8dda85d3021454f809d046e2a2c11f80030fc61ec475e905d015215a400489e314aa103c1ea8542847f44741c64237813a021454f80030b661a6c1cb80d11546000c0428a9f013a16cc34d8a3f06ae0c641a38223046e10549fe869c846f000c0428a9f013a16cc5bb869a813b28fc0428a9f03fa2a9c04e8a8b00062a6c6de819f12c236a4418805d153902760428a9f03fa2a9c0cf80d11546120c51f8e0914aa0274550885912861f5411b419f8906021454f8653000607f471e8a9b154e198c332819f154208de75c80d11546021454f80031536258436a8237144e28fc18c9093105610742e1820921ce4504269803d14f508de36a820f0e8e3a8437c904b201e1eec985883a83fb44745d790d4833f194c0428a9f0006067c6078e3c833f194c0428a9f181e28fc18c80850ee2194c0018a9b154e02743328a5507fe044a04ec3d5010a2a7c0688aa306320d5c04e819f098212fc058419f86ae175c0768c8f04461cd411f81a7074902c66c383a50746054c14b89e2813b0fa42068beb0fed02160688aa300062a6c4b0809d154a021405883e9082210345538a3f0a920c641ab8347046208cc67d86650c5a4c2c2ab91e71d71057655086db05d102c604e8aa5033e02141ea80d1154600fc0fe865310620e941d18a9d04ee1ce436982e90f62361c42980b102f61e3c0ae87cd046e175a174caa700062a6c3318aa10f9e216c766878b18aa4aec16e845b09fa233c2f741fd833e02745528085007e2a9c1ea80d11546362c55087b11062361c4298a9d074a0e8c0bd8739016205743c787cd1e622edc6ed8bc8833f067c0688aa300060274552808503f638f4545896107d2103451f854906320d5c7cb84a50f51067e001809d154a02140fd8a8b07aa067c1d283a303fa361c79880b120b907f60018a9b154e4f94550419f813a2a9404283d5074a06240688aa300060274552808503f62a9c71e8a8b07aa1c3c4b0819f0896112418a834f1062289c8f88f97153a083c25284a70da61edc10a41fb87aa104443488671f7606ac582418b8e3e1c8c36e84a8810b07f454e808508fe000c54d80d115461b4c39c8a5512c22ccc1088209009e220c44285bb0b4a16a2027c7390da62ccc107847f0316013c1b7903718ca21fa0c5c7390da62ccc1048211188a11fc26c84d50a56126c374835f0c6621fc2d6408594aa0c6c0fe8a9d0da602140688aa300062a6c0fd8aa114f607f454e86d30e72295404e8aa50b66062c55380091cd646046dd81b70b260ef448187b10952330c08b41fb8ee207f452a831b0e1e48740688aa300062a6c0fe8a9d0e72295418d8da903f600fc55341fd813a39ba0fdc7cf0db620ac38e8d8b230236ec0db88f508b907ae16e887483471e3c8be881c813b07ec0018a9b0c62068c4b08847079607ac04e8da883f7000c54d8631108614bc92a809d807e120c3878427013a28fa0f5c82b0b561b7c36e835e834708bc423416b880a2eaa01fc03f19820e3201fd0bb007d05a6550865d10b105261708490828b38243328113a1261aea085cf4b186d035e0cc83c6819f16b419786f88007000c51f40c9997e42642d6852d08f20af4232831f1da5000e18c80d115460324534835d0d4e258405d8a5500062a944188a9d02c22a9c1fa80cf14f6068c23f8ed30e4a21fc06b81450b51033e0648a69017629540b08aa707ea20c454e831901a22a8c1ae80cf12c2162c641872501da2e845458da91fe2179c363861d1ac2213443c852923ee289a001c0c914d20f1418c80d115460d7461b88450c7618e447f85770b460ad4001810a81af320c18c83ad23f610c419b81fb0a3e044c0b4816a819f28fc0678aa701922fd453440cf81ae2a2c0a480cf0ca62ddc6d48892829328fc0688aa3019229a41ae86890b1639440a48a27153e08b46a8816114a9035e51f80c914d21a145fa8aa6819f10fc1f480d11546035c20b8a3f14aa0c840678a7b0b1639440a48a27265a2a7a067c0d11546033c21f80d70d0a2a2c0fe8a9d082e295451f83210192))))) (q (q (q (q (ReplayFast.packedGroup 6 0x210a003c007048d120e0038f4288bb001c3b2443f800e226221ec0071135095e00382568873001c4c54437800e1dfa045c0070115106e0038f8a8397001c0e54417800e24821f9c0071d310f1e0038caa83c3001c0f0439d800e49fa1cbc0071ee50e2600393e0870f001c9704385800e4c1a1bac00706e90df6003932e86db001c2f6435b800e28c21acc007155d0d160038a728687001c563433b800e0e1a195c00707090ca600383888647001c5244303800e2b3217dc00715090bbe0038a9485d3001c2f942d3800e17d214ec007142d09ce0038ac084d7001c55c426984de0dec02c419799ea17ec1f140c78c02181c0cb80c683e73ce430140b38da63c4200cc0190e5500de01b80b302b7001c41940378f6200dc3f2886503e6243a065c4f70c0100de3f280cb006e219a065c70302c2106a01bc16101961c0c3f28c3b022a29bc003815b0006032c3f2924f0e0630ec08a8a910b2e296c5228321158202cc55a8ac312da0fa41da835d006e00440c4884517821e9c3d2882b03031b5c36c8678806f032c3f287031876045452d8ac3076a032c5618037259104560ad8c0f03621a244f382ef185e24d423585388197001c3f2924f0166056c00184c71cb209a43f280b30e060fa42638e590836032c2c581150e6e1ce44108abb14b2290c53682fb06ba38da08ac7e501661c0c1f484c71cb2106c065858b249e056c001811512a229845298a37149e29642cb835d0da62f044158323064a09ac42190490f321e9415e881908b21dac2528a1f101a0602135c4c71cb21c0c08a841b14c2056c3138002822b1f9438184c71cb2106c927815b04d62a5c4fd811484d71f94059870307d2131c72c841b0196056c001859704d61874139829d0c4e31ba14ec58b0bce1b4436381d50d12375c915427382b6000c2cb80b30e0629b46548a3884d709ac1908273177229b2139c32116fe2ee455d426b9496415c42341918ed601542f391328197493c0654115952e2dfc53340cb800e056c001885504d609a40658d9f03223c0c08a41918e1e209c3cd86d312d22cfc1ac4115832204542a58a5083234fec41541158942225a065c007022a04445218a491472415c9008a37147628f43698431094240441698c4b1ab60644194866701961e52135c15b000609ac525894d10f909ae0ad800304d60d745278a6d14ce0c84144426b800e056c001826984ae2a541448ab8822b09cc003830305d209ac5218a49129a28e482b8a37140628ec3698d9f0862128416990111896064408a8d5b1082199c194826919460a72174ca3d05d22a3a181c8290b2e2a5c5298a67076a211c2fe839484d70ba44b4826b14b22a3c333832106b10ba6369882b20364fec190834318962942170c007204d0b4e415854b18924fea15dc70f06320d643cd882a850f35145dc89bc81670a1c3f28b03262a02ca14fd0b524750a1e3f288650fca1ebc3c784f70ca620c40ad80031e9616443004271923a1c32131c5470f2108fe3f98010802708fc0fe4007905a004c00341f982b6000a0fac0e1195d067e0fc82ba82bb23445cb412b8406130a085c31b027e0e52068c27114bd005600a8ace819f13ec27c888c81770da484d409d8d5a0a7c59582bc810b0f141b48c37108a18dc31a87a30d520b9467a83f7033d000e001809d1549000e0688aa3010a29a41b480bb0216000c54d8cf502562a7c0db9149083a231c75c86d302ba1dc413180cf063a08240fa91e7050d033e08580d115460214534826312c2000c54d8cf502562a7c8a48eb90da6356c39c81b7083a0b4c415831f0986114c06742d392c2170a131c10b05a6098c42e42d381a22a8c0958a9f1d721ce40428a6906d2403c0018a9b0216197c0688aa302562a7c75c87390da602145348cf5229206dc20188cb083a0f8c1b4896104b2098c1ef885b057a1c6c2ae8b2b046a0e7418c8c83101a03142784263810a3f7c08542598e721b4c1b491e701b6084418f88570df2130c2298bb682bb0344551812b153e3ae439c800315360214534810b19ea45240db841d118e02ec42a8aa11b161eec65382d702b904ae042810b1fbe04aa082c9770b4a04141e091dc825704ac51f4247822225dc076898a82570344085800315360214534885d0ca62ecc5458c8301da262c08580d115460214534836900062a6c18c8725027a2ecc42d8b9107be33d44b08111001713c400585568177021405d8a6881832e4419080c1001613c2085caa7010a29a405d8a55013a2a9451f83190216000c123812b0daa2a82085caa702162a7c54e823796c6098c5bb410b954e042c11b8319147d08de36d808514d202ec52a812b802e2504545410b813a2a940428a69000602ec52a8aa7048e2a82058c31f08c9027641f8003010a042c5344085810a2a7c058809d16c62a9a04ec483046e000c54d809d154a04ac6e289611542022479982e50656067e0b48663083904ae001809d1e9604ac0428a9f0162027455280030906001452a819f1536371455389611b1e210c4238eef056e0b9420e8237827a28fa095c085153e027455280030fc62a6c28f863509ca210c54e87990e9a04aa0cfc41124a102c604e8aa5010a2a7c0588237154d02c604e8aa5068a000c42a869b013a0b840c48653154a2a6c4b080b1154205a614c8858816302c40428a9f0e9a) (ReplayFast.packedGroup 6 0x20fc2f891ef0f3a1e7c0c9833687d708242bb419381a20ebc1f58b7101ca0af4456809303260e122f8c8310b2216be191841b19d1161e77685c887130fa4225844703b20ca20f1c1770ec60c54382805910060bd413741a7a0220bba070c0e1002a0d0c25581a703c502fe05f85f0842f42d41a241e38b5e07e20d3c0e1002a02fc11b826a81c3161c05f826b0e9a0d0c25580e1034e034410b8bed06b2078c2c88c190712103428081570b0a16fe24885c90a6e365a280c011097a0e9c28042698ca6161435685252311078e135874d042e2fb43cc835923de0e243d187a1081a18c44e785a90b560a7423785bf04e20bec0f1847106bd085e177843d0b1e20ac3b98858834f32d4070c0bf04d6161c2fa835906862dc407081a705de47bc0fa8322834f0fa461e875117da004419183ff01a2085c11e815982b22bb425f81a70356175a10bc751168e1cc425f809b042e056204dc31504d2026a070d1ef01c20c8a2fec43d10b903861ac8b7101c2216a2fbc3270b9117d62c380bf04d61d441a285f506461cb411180948beb21543e685f3872e216a2f8c38906b10bc63b1880310360bdc17883a286fb18c41be45af93de09ca1c4d1ef006b0e2401a4587864602fc2c38405080e09cc1a1835916e247bc3188dc3114206dc1f145878906216a25dc51f09763b322afc389108d153637e8d42833f16f40cf450181d20eaa25dc27723f60e8a0cbcb89032d065639b874d032902fe05f84ab86320c8a0eec85b0fae058a0cfc59b00f90656690827282c733d45c8841c8273027c0cf80ac817f1b9c1e3813901a20d0c05f86d50f322cbc0ca858f05de058c1f4839702430f544e990b9074a16f42cd893d02ae16bc03e910321520c4c00880e9088e112c25d81dd0242175a0b1c343017e00540b184519a8609ca166c3150fba200a0cace7b0685003e20e88cf0daa2c8c640800f08b631545cb873d11f1058e09c8343017e0b341ac861f0b22005432c879f0f3a2dc42d5900302c60dac45985910c02400c3ba80bd0286065443042cd86861b54166843792820bba166c6e7078e04e406880bf0f320b341f4843722460e5c1ea89d3217209fc1d285bd0b3624f4096815700fa440c8548525247910de3cc829d072e0f5421b82fb04fe43341ad42cd8dce0f1c09c80d1017e00541a1879f0f3a1b541ac8799059a0d145b8885b172211443eb81b9057a0e1c8a2445199ea197442d42cd87aa0b3421b82fb04fe3a9c1ad44379dee1404292840d0773055c1d242cd93a616f42cd807d06260f540ff820f22060d6c193827f08ee3794600852484ff0f5423b920b10a61fb487941bf86b20a7421c813b81da25da09cc6e7068602fc00a83c70f3e1e7436a8359063606fc32986590cca198c255834316e204e41c982cd07721da209cc38b06862dc413f8281083a0b940af80e507720e1409c813b0b92124421b859b08a201f428b8d2f0abe4b541c3833689570ffc191441f883a0e662e1882a859b0e643c5813909ee12420dfc343017e0c6c16681be864f161429f801085c33ab414e42cd802a1e7c3ce879906460ffc166877710c10b3619183ff16e2107c43087cd0faa1f5c23b835b087e083c79582e5083a3b7c1cc41bf868602fc00a827322320c8a0dcc1bf0372222a162c39307320b1409f841c817f07e42c883430daa0b3405f82ef002e0b82166c2cd06b207e430f85910f3e1e7436a8b7109560bbc2c3832701a112ae0fc85910f3216cc2558273220e0c8a05fc35903f2187c1a1879f0f3a1b542d9843d0fe61fc400881f90b2e0d0c5b8882b064e32fc2d4900301a202fc34a813903c623a2255c35903f2187c5b18b77120206c4008850116160bea193c32709f61802193c82b20060c9c357425d84ba286208ac7f51eb6045486f4023825a090c3c8879700461ef42b4851483e715342cb84ab120622ac0f98100864b1b6c3e88b56818f34445a08325019e031a2f6c0fd098517a637186e1197e331409a9003017a1412257d37b18ee10fa184c43f08260c241a7907b26f50e064f3838083ab07542a586c8830320940c044a1863212ba063c829018d0d8632f83608473128411c44d589aa3e72131c0b504c5138661684e083f700fc0fd45e580ee1ee22f1c5f70d49177e2fb864e8bb717dc326401f8bee007a28cc5f70a3114562fb85148a3b17dc28e40038c32000a2e4c617000503a607480028a1b143400145bd8c8e000a2dbc60f000505360a680028b5f1834001415182a2000a0abc1570005141e28380028b37191400145858d22000a2b8c6810005157633e80028aa319ec001454b8c86000a2a3c6410005150e31f80028a231444001453f8d1a000a281c5030005144e28980028a17142c0014181904e0602015c02b0ff909ee18d827a8a732f744024051968a0142294c7c5066d04f61ab813c8a37028c6ab425d84ba0c0a0c3c187223d04d62c8813486bf00ac1af436986d2218a056cb850159096e12d84ea805b00b442f450f8eba258a017c02f10751416017877a83f705840fd45018fda2eb227ec74f15c913e63a78996860b01ec18244f58cea00520e5c0370395137e43782ee817302e417d4421884209aa26bd2ef002913569d2801489a738bc00a446788ce3ea2263ce4106b5127e3098002893b185400144918c36000a123ca4b25be)) (q (ReplayFast.packedGroup 6 0x14443c7421f862a11141d686a714964b7c42341b5829204dc3cc86a7048d05261918137149610fc0258387062a4dec1a78a41288a06bc8fe8614826f20c4025412587121444027c55d093d012e025832308424dec21f8387069e0c540278a4d006e1a2c22e8125088e10442098a3700221fc409b90cb149504de0fc9445163e2e7440f853d0bb5013e0278387084e0c8c1b7937b069e012c21f8315288a290409b8b1f1496070c0e681d3036a3cc40a4821e8387196431182de836b108419181f701724dec1a7804b070e10fc18a9445148204dc58f8a4b06620dbc6e2842709ca253481182e5116e070c69d8309036a33ea198c1f701720c8c3a287991bae211422e833122690526191937b069e012c1c3843f062a51145208137163e292c311842109ca25348118dc5057a228c00284270f9a3cc442d885908ba38cc0ce814908110c26210832303ee02e49bd834f00960e1c21f8315288a290409b8b1f1496001451b836f1b8a109c272894d20460b9445b81c31a760af445181b50d6621742fd8575081220740cc8757148a362c6b5845d09be0e8c148829700fa0c9c122c50b093d06d64a683230cca21c423b8a44826f0c8c9bd834f00960e1c21f8315288a290430e804f036a1ad42ba8bf3070e0c8c9bd81d30c3a10fc18a83e9026e2e747424137949633f442d404f869e012c1c38b6b087d012e191842126f610fc1c383ad00961d5c52286d3009e29041b481d9026e135c0bc8a4b210e076467d86530d961b342ee85830d3e103472d417996be0f741ea8b9d2422162496b922b1d9e097a09bd37b070e0764184868902f2160c09b86cc809f0e1c1cf83d5146e07dc05c804f149a02bc0fc404f864607dc05c8a45129a06dc6dd918107c6220c027404b884207dc05c83230e8a4dec1c3843f069e0c5412285f507b615d4484804b095d091621f8387062a0c8c9bd8a4b073e29041b481d9048a103430a439f94960eb41c38c9f08ba00144238845146e1874311879923fa142c0018157073e3cc43c944d9813e028c1f344af88fe13620fbc32326f612bc21f81f7070e181c3e08799048d181e30b870483ef0e1c21f832326f60d3c3b5848f00aa0c5413a81f723be301c3034617891e1dac18a82f50d461fb42874615800a28da2c0c76b062a028c2c090bf0d45181e2478055062a1dac13a81f717e6113c08b912b0c07073429244af86464dec21f8387095e507c41c88e1091d17d618a91170be71f1c5ce8b5f024917c60a8800288db10341d243eb894a11621dac547093d0dc630e90b30a8d094e04786db0ab2155462a8b970f160b5c0f683b507de08d41b88253085d05760ae878a879b03a42e443178b16207c40c82c30ed60c5a03dc07b00ee177a1dcc4bf08d90e262a1854b00f90a869b4825a8507333c17d41a185060bea0c9c499053903862a1854b1b260f32039c1a101c2064c03982a106461e6418c83c70772150c2a591fd00fa0c4c1e6874d0ec609cc1ad822d07120d1a1e6cded104610349ab43b9864601cc0fc8015034203840c982a110620c0c2f983430f320fac1f483cd077206f414e457782ae15c42e443b983b2108c2bb80110ae20ee4366858923f915de02082fb03b20c342da8589200e2eec70985dd0e6e09cc67b82ee8847160c2ae86cc879b01cc0fc801506460fac203840507d206840708193054220c4181834316e21e641d683cd11420f8c2a4842303b223b41dc80108847108c008860f03a20ca4224442383f20c342238329187a0bc21f5c1a1054201cc418830303f200542f9885a878f0c8c21f83550ec60c5414e8ded081a31da15cc6e10aed0a860d08073032603843cc83c70a8e274a0d0c34300e60c8c0708799068a0e1c18c81a1078e09ac20d85470f3a1e7c42983ad1da60c645b882bd07d6078e2dd882a83430e1c03981f9072e00548f6834516e21aa20cac2b9060e108a039c0730be20c0a063c3d510a635841899191104637b40d086c3010f23b400840738b22064c1c5832301c20d0c5b88799010e1e8c31385f5002a078c1ad82170c0e2284456819500e6074415080c680e70d0c19181930716164404387a30c4e17d400a81e306b6181c5b888a1115a065410b80e10f32185415081891a2201cc14e861705de19a4301860102861de403a4617854220fc884861a80e72dc430b807305f5186e20791bf0bba162436581870bbd186620283e28c2f189c4f98c4105dd18561a18323071616443138b71018f031c13946138b16346a303c1e3064610fc18c88ee8be70384043834316e21e643e684830e9a0a8440d881903120c4c2c4865d00fa057c45041e38bea00540438193064603845b887630c0e0bbc0f18483187a2fb400887270c1e0d120f1c60705de021c3b185f5002a064c07081e3187a2fb400885f30c1f1d8c18a81d11776261a0f1c0870ec617d40c980e10f32183418a822b1776200c8fe88ed03c6075c5b3460d8be60052303c5f50686005433486270b220c8c18c87190c0117d60c9816101c1064e0c985068a470d5414e45078606140e00280d088d711ac7c641938326038412b87990bea106c597854710a648b41ee882b0b1e0bbc2a8825f093e172421d85070a063d7438085230fde343a2fac83f23d915de371835e832703440c980050605064e0688345075e0e1c19182570686) (ReplayFast.packedGroup 6 0xa361e48dbf044d09b62a883b484a311c4058c31d016104fe09f83ec849b2d8c3f580490eae2ec41c6891f06164d42024cb7716c601247ea400d801a116c304423ba0e6299a113c0911261000e28582cb000504c65e6866914ce294c548900b1a25007e3348a6714a63b8c1d783ef1cd617fc098401d80fa47ec146801f0746154400e8517093d007e146895b015a007a0fbc3b90a3202842b48d2a83eb2f9452041f18caa196454c41b588fa0942027c50d009d06c61f881f08353006c2d6408381060bea0d3c5470b221dc441885ae82f309cc0bc883105f609ac39d877100e61b6c1f986f482f309cc3b8807300860d6c418887304d505b66748322826f009442c4131a7f60e54529408b8a22127a025c1b5026205b421e813703f2135c21f8387062a022c0fb804b06121dac24786a30476216412484828097012c3e681b5026205b421e813703f2216426b40b9839a0c54411918b0b9e14f40d881a90939012e0da813102da0d6409b81f909ae0bbc5b8808b009610fc1c380b908ba11dc0fa8446817305b409b81f9036a0e1c0558303026210f41ac84d705de2dc404581f70222012c213843f06d21d8c21084e51a4e408c05c8bb282db06d41c3834f087e07dc12681d9026e07e463b8179060605b42a192630846103209bc1b502620e1c09b81a705de165c674804a834f0c0c05591ed083504de098843f070e012c0da8319011607dc0888427026e135c00280d1034e089c0da808b03ee10fc1c3834f049a31dc1e3839b081a15ac20d422785de19a41ac86231b7a089a0d3cf11009504de18a80370d1604dc3b1841b034d04c61c3803f082610fc1c38315036a022c0fb834f061e02ac18182d107620934098881f0b1205b68fe85028263177463b824d062a3cc43f3816d0d0e103c09885d5237e498c16388f1101609b21d8c1b5069e0e1c21f81f70116104c18782d104e602ac18184d716e2012c1ac83b106d21d8c21081b709ca37140b58dbd083a408c17244178a261e3a1b4c31506d220721d8c0ab06b20c0c3e68f310fce00140e6810901a210341d881b302ae196420b43b18ca6105a1b4c0ab06060c548be918b00f215fc2818315081a389c1d88f3085a30c543ab82ab1d760b4473f8352861f104c0da808b03ee10fc1c3834f00e611141558359094609fc181830f095e14943f78d770212103c1938368895f0e1c21f844509461d5c685840d21d2027c68e8158861f073418744a3870e10fc0fb808b088a11dc301804b036a0d3c1c3843f03ee022c22282ab0eae11742098315063211dc411918b0b9e113c292917d24c614f40d881a9107e127470091ee85571d5c18a8c77225e0aac292816d0d0e41c2222c1b5082611140688005088d11460bc8c76888f06d4181845d04e61b6c03982fb106247bc1f99170887710ec96b842510a643cc915444588ba06d413986db09ae120c1c3841305f610fc18a804b063207dc1a7844506060f548f7844f088e42542068b2f092e14fc2e681230bad11160da8273070e01cc22e841305f6022c222826b18a60f1c1ac44458db61cec2514413887e0e1c04582c903ed10462b5840985224ad420685b709cd0f96319862f079e0dac47343db9b220efc36e8464877f364438f871d04662142167c5dd059d0e7e9be80110ae2127a092c5110bca04921b4c15703650d5684880b50f1e1444289850b081a0044198d1fd00bd0c3e3ab83be85bf0b7c3c743098a1e02842c042ed8f1e16e416fc50b00f90b3e8988cf08597055c79882628593185c08b42478a8e214a10fcc211ace10720a4c859198e1ab2045c04b06ae022c1ac8387087e07dc11f9165060502e620284070a41022e1238387087e07dc11f8303069e02e418a842103b231dca22814900d6087c04582c907ca10342d4862708450b260fb834f070e10fc18a823f288a0c0c1e98502843f0c54a22806b029231dc0ec821f05f608fc3cc90070d961b443e591fd03622044381842509b209cc3699170848f0d3c21f81f701720e1c18a821f07e508fe18a85f2843f01543b58909059209d20fbc04b26f6148a0e9c045190d02e602583570f820c0c1a78387087e02e40258355178a0a740e9840d0a05074e0e983150f3235f42224149861e0b2ca2440b9809610fc1c3834f062a1d8c3e08bc50f861ebc05c8149036a0d641aa82ab053906d61ab804a8293135c22e843f0ec60e1c18a804b06ae0d3c1aa829d03a606d40a48bed08a106d61f483ff088a47f406841498d4e17f205cc79903f21fc41ab88210606160c6bb835880970e1c21f834f06464dec02583150ec602e452681f90d1604dc3cc87c10f8605fc209801102920aac52041499aee292a09bc315225e37b411f40b9887e012c3b18387062a07dc4a681371496052435381b501721f3440e8247148a087c874858d03120b4414c845c848f052435381f7036a10fc0258763070e0c5405c87cd103a45f43e7878f08b9087e0da843f00961d8c1c3831501721f3412340b9829204dc21f8387069e02e469b821e848f20742b084e08173216c191937b070e07340fb80b9029204dc525836f084e091c00882cf000a3714176866510b1091e0a4843f00961d8c1238a4517da32bc26f4247836a07dc05c8323029204dc525836f070e109c39f8d89000a371442c819d05da0b74653845d0fce))) (q (q (ReplayFast.packedGroup 6 0x216c8a485ef0b8609649858e530bc10c3e3ed87d90cca215c80783df01b6155a16bd17905a216f41ec81510b9241b419342c78372169435a40fb81f60f8a162c21106bd065e32f879f032e0af215dc73b18550ab641594610df509b618d83af1ffa31ca12bcc970f763b542dd82bc83d7083c2c886d51cf60c7418f87bb0df203a401741db998a1874725885282631f3c39c85911056403c3dd80e902620c7c65380cf113e0b5c591413181d20b7c085c7bb057903a62c886292611024e3cc8b9d0dee1bd40af85f8803f04c42a38b9d109e0544836838d0b91007600f8015072e007441883230632012c3d88771068a03a413981eb01a20ebc0f0835b04ae354404981bd021608cc1c2839303b634fc0a081031ff62354454425781a20c8c18c87b107260c5c13b85710aa507ae13586d306322cbc16341db8cd237cc43082fb0f9a162c3b5881881d31ec41a287e3076a1e44068827716d10076418801f0836007400f8323063203a41778b2f051103a600f939b0645007600f841b003a095c07482ef165e076a074c2571281007600f841b06460c6407482ef165e0072074c3190836250200fc01f03d60a2441880e9149a2b140598abc81d3007c0f5828901d229b451c80b314dd03a600f81eb051203a4025877104da3c046a282ad14861ca452242ad822635b49d683470e361c5c3898591101909b6144804b0f62448489882ad1486253452285910e721b4c136882b07d20fe41fb80971baa100c6b080b1282a11e41878a3a855b012c1fa826d8f62216c3e685b91ac20ec20f5c0e90f62007c3f183b51d7a1e44780827710621a4c39b8757025a1cd424b8067009607ac5368a65144211fc1078ea12042348c6468ec51d6a46d4295835e83d7019c6a28b68822710a408940e9803e03a40f5828904da29345658a63158a16444e3426d906209b2146c7cd029e24da136c1eb01d23c041368a471a862912136c1eb003e0a240748d311ada16446498d1683d703a4780801f03b607ac5268acb14c616446798e4683d720c40ed8d4503d6290c7008a4683d73514025870f1ada41fc84987cd0d763bdc0f58a6d149e16447b041eb86ba1c3c6b68b91085207ac413909317e21aec36a878114b229fc74082c483d70d742c8882b064229745288a5912a21f5c23f8e81228210749c382ad05c9076e2a3855104da17240f5846b03b617320f5cd5d11ed03a600f80e9149a2b2c18c81eb051227bc56241eb81d22b2c4188abd0daa293400f8f11003903a6418801f01d20a2469881eb1e2228e20f5cd31051a290c4a68a47148a16443e7873910b207ac336866f25ce41dc1f1879f0f3a0f0c07282bc851b34c478842898a8e154413685c9282a2ea41cd81db8c22175a074c831003e00740c080e914e2025453640e987ea03a20c0c7331476290c523847f0daa1d142c885ad0df20cbc59740e98e1e012c42d8b9108521f3477b8591063220ac84986bb0e4a3b4c36a8b7d1d0229fa00ec5470aa204c42e4846902a203a400e85890d8e1b342ee81da803f20c400f804b051a0a247808d45057629dc55e8f0315322934562872509ea1b4c1e48c7d03010aee0258d45169e3c045c8885d0ca60c5c5c38a3d1522164415d43178f62151c429858700cd0a261468289157a2a645268ecb15890b1e3d885470006264a144c01f0f62448414682c707d24fcc6ea8d6110a647ec0018289062e1f341f091051a810a261f683f5063229b41448a6687db28ec6f98a3c858f007c146885d10b6194c3e685b9058e2e1c51e879b1e210a3600f87710e1e0ed478081c914ee072c55e91e914c507266a2804b1ada2e440e48a67051a28e20e4cd450096072411382d5212610bc1d78a36876b1f8c3d890910b72358442991fb0b1225ec06fc75701bd007e418801e874718941af40958b222c9200fc3b90746007c1f68547012a162c1da865323350fb6025919b0cd219b44ae8a3d152216441fa82ba876b1b1c366941b0b91007e1da80950eaa162c00f85471ada38443e686531c46206424f87c71ca9007e00f8e10876b02543aa83a30b16118c608801102620ed41f69222876b02542c587551822118c008813107460ed41f6c7cd10b60fd41f043b59822206468e884f1ba604a2098c5470aed025604a8d3102622a649cd8a4c8263012c04a83a323360fb442d83b51a2e04c41d7856287db34c4a0293f307ea215c9f88d9f17a628f21e3ca4d164a2b2a04ac09507732af454c8a4d133e2b2a04ac3a3012a3c047088653003e151c03394710b9102561d1809504ca0ed4a0283f51476290c50e847f268d0ed602583a310b621743e68653076a2e1c7718f1114790ed62a385c902a22e741d8c853075a47ec217858908550e8e5388a6d14ce267c51c4095812a50141fa8a3b148628f434f86e50e8a11fc36a86f9065e250204ac75710b621743e686530e5a006411183b5170e02520f5c8590cda19bc5a0831d194e452447c419d833a07aa1cdc5510b990e562198f41086106065318a7712fa3c0452690ad064206044a042358b1e216c35b939b03d507be0f78234812b025451e438d8aba00421b4c6d706bd0d3e3298fa2861f5184599430b8b1e0172184c01102ae172216fc5911d7d072616f835d03910b7e6b28a3c85a31efc16f42c78a8e0ed4285851323f601f41e681511c41) (ReplayFast.packedGroup 6 0x17ec78b845509fd002e41880310016007441f804b0ee2044c4be8a7715662af4526859102ce187c27a831901ca037429485a90bf20f04240875b057a1a6437b41138226503430584e28227012c3b8865914d62aa4520859106320fd441586d3022500c6418803081b70a1461e8b3a8077198c332862d037100c60188015072e217401883230632012c1cb8015003a0d641a2800b0ca610f433280db0076047c06881e1075e0e4c2178d1305b60a942d39050823f1ec416591fb2692027201dc00b0f6200743f1803b1d7a1e443c780d122fa00243ab8c3d1a3a2074188829a81b7194c12240c9875e079204ec2450b9216f403e4031801600740188a7715662af452680c9158a1b4c1ae84f512fa1dc441f8319062e479c03a900f1056036c38585c30b761d6c29581b1013a15645a540db86ba0c641a3823116120d2410384a123ce0c5c369807510561c2c2e1887f0eb64584452811f111d0326005801d039600ec980403180161dc400e838717e2036c0b18f011a8a00c45358a6d1472293c53786d3068e39ac6dd81b70c5900c60648d6d19ea2e440a287db083a00c4463826c82c7036c00e838717e2002c0b18a6b14da28e4537831902de101420381bf8da61ce40db900f083d06e633186650722024445488df072a07043558fab0b55065e32986650b923eac30e85aa82c7002c06d801d070e2fc40b18cf502de4fcc1fb83f5036e100c20e8a43062e1ce4369900f0b86155c41582110d2e02c20b7c7b110b621743e68653082e02d41e685bd05d9058e5548a4115561b4c1fa914912864e6c43d40db803a0e1c00587b10ee21c3c3f1879104ee00ec7808d6d1c22072406d86530b6629ac51c8a4f0cca07d206dcd45070e35b406d8cf50d7636fc16a8973146d036e5b48a568077002c3d887e30f1e142c20b82cb212202d417691fb074a2e542de83cc806328dc52c895106ba1b4c0b5885d0cc619940b180db08061694018882b0c5a423a018c829006200ea0a2ca4514b60d74190814481932aa45208a5715560d7419086d302d6250483f887a817f0ea42de859b288d01863178200801f1644007400b9062002c00a806109061832030c00b08360d0c00e80bf00c200541cb885d072e163c177826b002a0d641a28653037e448c1f980c904121bea064cb710b860772030c5af0017002c00e8ab3157a2b2c53b897d01923f8c1c38061158a1ce4082c10b0f761b54807810480c3002c00e838714ee2acc0648abd00c204ec7f1897d105221fc544912314360704676811f1f0214ca09dc3c7157903260058abd01922b1439c801d15662b2c36a8a7712fa0e1c80783170f76042c082c5bb10560c7c01785ad065e4a0a064c653001600745598abd15961b5453b897d149a0d74030831910560c5c43f8a890972448c2eb813b1435018600583b8801f16ac03090028017002c007919a818733d4415875f01861acc0e0879481772ab46c58aaa801f003c536800b147229c436a801d14d6255442c85fb1b7a1f54185841d04760e1c18c882b0b86403c10487450e8e372c532803d1441003e005940d0016003c2678fe3017616cc36a8bd910b217ec67a894d0faa0e4420e88a90192280c8918a3b10fe45041fe86e48193041466840bb899e3f8c5f186d510b217ec5ec8cf504761f5434f8ee71056394c06181970f2a31140e0875f0d65003e00e84e30017002c32c801d155a196455486d51e222902005c0c90cc619940058d31017625545388a6d14de1f3c39c871d25764bf416e85ef020621d4007838f05020e62081c62d041902ee00580c9070e02ec55b8ab518f6290a05dcbf11a6202ec42d93f30e72096205dcbf101762afc39c830e8177215c33286630cbe1f3c3eb865d148a107446c835d02de1d1c1ca81c1049d002e05d80c90cca198c32f801d001625545388a6d070e040c42d8a390daa101418c8391077a107441588a91216164c2e18c810412439c0f68d991f560d2a081ca6d14e21b5433286630cbe194c42b87d7072222a451c8cdf00ea03b40dc8102801702ec064801d05162adc1c3800b10b60fd4521400b8cca198c32f865310ae1f5c003831712d2290c2b7872500150a2e05d80c90cca198c329801d05160ab4a02885a855b216c1fb83f507c60e1c5f88317055a448c51d87450217325c08542ada76603b421c428b8e1e02ec06486650cc60e1c1458227027a291a145c8570cca198c32f87d70cba077446c86d517e205bc3a28747072a07041278a3b2246280a127c075063213c20face83018203b40dcc111087102ee064865f15263b8c32f895d151e007414586650cc60e1c18b81b91a26216c9d383e907ee100c1f184bb057a02ec3cf8829016211e415641b985160e1c32f895d0cca198c3eb88570cba0e4420e88d9115205bc3a28747023e0e543558ef50206320c133416f921a325c79785a5057a0b1c0dc857b02de10c2064c0c9003a2ab453581f50b661f543eb86ff03363e42064c01d155a00745468aa90daa03248aa89408193007454686730ce2416c55486d514d6259441f824f070e250418e885b07d20fdc25d839108060f8c48980b1019211e4072863d1989093e00e8a8d0ce619c482d86d514d625943eb865d10ae100c45a838712820c7406490ad01c60cb412742458b36091218bcc0526150966369871d201e)) (q (ReplayFast.packedGroup 6 0xfc0058427107e01940388d31022e1e645ce815f00522b2c559801512fa2af450d8ac506de038c39c886d028e47843dd83370b4239ac1f24029807e004c031806500e2045c5ce815f0f921dac26480b9033e06f403380290126290c9508ae2812735140258b9d02be1e6469880f517e220ac2ca80930e7229140d48a1281eb2aac57d87390b2a1c2a014cd3104d60a741ac8b710496012c1918029035203d20dec00b02a21f742fb41a98632038c0de833921ce0acc37885bb12ce0af208bc00b062a1dac5de8b5f022e200c42991cd05ee3ac207ac24b06b20d0c014859504e6002c5b880f501a2024c16640f58b26165418c83ff068e0d2407a82950cc6446205cc06500e21dac26480b90026018c01f85910496012c0c081e90e722aac5228029142506062c88d31001620ac2b78d45059a051e18f80928173018c05c407180160c543b58bbd16be1ec408b91171e6230047688c0280cb004c01f800b00ca005455e81df14362b1470190371a5a0dbc07186d30b2a1874038406580c60b4c0098181028e069c0098e0300962f5403181a915522ad45218ab7142215bc9508d99037a430c9358ae300c906a60098e0317aa34c4031804b0016070419387dd1a8a019c415900f042a3b542ca85bb042217e408582bd0dea2ab400d862f2101069e698826b05f601cc15d82728303018c1698013028e05e419381c082f31ec400587e926fa45f49a9414780c616440f2860b14fa2c64372406380c6002c0ec823f06f6177484e9007245901c60498e1910a500fe01f800a80c7004c0058043028e05cc69882890b22018c4158799063201c2031c00b0b2220ac2b78d4513a618741b885a908fe018a0b9c00b02f20d0a0a3c00b0086004c18a8147051105860ef91bb1435051e00587b1007a051c798881f0f1e16242c18515175248b475286bf0ba5051e050814502c100f60258825104e05cc071833706e23972009c1810eae002c18a8013007a12e45de8b5f034e1494410814704f1069e6008ed1087102e617083588053038c61f862f0c6616b46cc82110bf200a4078811a80270604005875703ce004c0d3823f0bea09fc23b917d1a8a1f3429280b903522af45658095149906a60d48aa91486265452c41a98b2239ec6c48aac834f079c16981a903ce069a0d4c1a903d32aa47568a10835316440d48f1114823ab450141a78eae30f489b8327097e10e44ff85be8303002c00981a703022af204dc757013638ea0d3c00b008607a40d386a703ce004c41f818112fa2a240ef8acb149a286c3a280e3192e1eec2d68ee1037a164408c41e9801608fc1bd82aa8303069c00583150eae010c02581e7187a2fb4898801103a20b3c0a681811486284407181f303d2019a0f9c00b07aa07b6206844a83d30dc412f820512321cb204dcd990446026a0a6c00b03a2151c2e4825f029a2e720c0c59103523c440c041a98daa2a0c23f81a8834f012c0d38322813707fc04d41a78016079c1a181a70eae0c5461e8bed226200440e886cd04be1624102884f130e1cb425880d104460fa471d41e780161f8c3d8847683cb2aa481c8a108047002c0fe911d03f21fd48b7802327fa00420f0c36f1fed019615980e31d5a002c213883f07ca30fc77a8eef0b6220942c983e308060ef4472892308ca242c1e781e7218e01943d6878883bb102428885e483930c6c76a80e319fe0edc2a241b9a50e382203bc00b07aa01da045c327011501762c78dbd00b9044e09e81be80ef06e4089932701160c9c6ed8fbb00ee45e4168408b81160c220e0c5cd0ba22ea44ff8490823f16cc7048ae307fe194c0fa40719486280c51d80e300e1027667f8a0280ef002c1ea807702a217c404e8511023d044e0dc800b0f7e1f7408985f10a2200420dcc00b0b7a166c3df807d052210420d8c7f7081905ce5098a11220e280a0a2c00b081a375485c8d61028905be201841d08ca0b943128ef482c70d5c33483ff063234442cc80e9026a2184335806d0cf21f541db83b2828b044c19e411982e602da08aca4327362a3a067c0cf0015044e00583d5081e214c1d2814b0f7d033e2b882450b9248b40a687be80db03f4634400b9062002a034c5350a2900ae2c885ab0b523bd40348475005501a62c88ef50b56119406788b11e6d005e0078ef51121002e00b800b006e0d0c03481f904e60c8c18c89ee80d3002c08a801704d62ddc3f5916f03f20d64057806d05f5005e0058037002d01266fc81191055005e00581f910aa045402480690b2234c441580171a8901a67818d3110560e1c2b78319147229044a68a47148a099c39c8fe30209012600581f90092164408a8b770fd62d8c00b824d1c4a45bc6a2832b13ce01a402d882b136e171c2e58f991d52187c91f410f820a291a024c115001601240058115070e044c4138b7716c60fa472c841907ae118c9fe875706da088c923832b00b6043c7cc89bd068e478a089c00b10aa3c0c38781f910560c6451c8a41022628f208ac00b006e045400581f91a6205140b0cd45165d05160058017022a34c400588551e06058472d41158016491400581f90b2204540f48d4505c630ec3f58b6322de194c4f3882b1dc62d244db411f9bb61a72089c65b0c3e16a42d58655209a254c80c859d1f3e132c0f940318c3e007632c85911b1e18ac03085a90c02) (ReplayFast.packedGroup 6 0x28d42698acb0632083c36a8ea11cd6325c01fc3730ded00a6009800f03f200942d9800b0012019c1ea8029007a103429f84c117da118c2e685d705a6048c093844f0626204c0cf89d2807b002c1ea8121074a05445ce402980962fc400991f11a6200f4014882b26160c6408740299052085401492aa807b34c446040298b2616548078ea1020a325c3dd84c3041e18cc37488fd145a3bbc23f84a918a900960258aa914522904556820f0e8e0c6436a8214801f012c00580250b2200f400781fb006e351490e81fd16ee1fac1f484150d3a15242b6861f10563b8c4db904d04462e0c1a38a42801f00f401285910096004c0f8800f157a2a644be8a4d09a6010c18c861f0f6233142948cbf00523e7c23f90ab1e8e0e2c154400f807a0094007838b015100f6012804b00262aa44b28a29151a29043a3820f03d60c6410a8aad201e1b5c81580370f6219ac1d68ab30052214c334838b0c3a005a012c025007a00fc00980af09a6010c30f85911d7a077c2d440af807a00fc0098009015300c45f8800b084e01de32c88590faa17ec5b7861f0b22059c1a890030c02363c68880bd09f62252012c04b007e00f40128771002647c441f8bd500ee2af45268a35158a0c6407482df10e6479c3ad4077807e00f401287710061009600991f1004a010e55e8acb03d628d2012c01323e2002c32c8d8902ce0334242802503d6006a01ec03f0016004c5548a2900862aac0328aad0f6200f43f1909107aa02d4131824303620e92032c74703d5010e2c891ae807b00f455e8ab3146a134c5318dab0c3e164481086eb08e603a477a8eb5005d00f63b880311cf900a62c8801300522af454c897d1566122451a84d314c636ac32a820f0c3e076c65f847f01ca037410a86eb10da0612014c0131cfa003e009800b084e00240078a528043002403340139062004c0058021005200f454c8a3d0e0612dc18c834c807b002c0148021007a165c021807700c707ec25b8d452439010e00580430e06018c0b0403d8052008400981f9089a024c00f8f03007900a6010801300522a6451e81f9006e3b8c7884029804200a403285970016004c05481fb1a8a48740fe8b7705e63f52054c0210052019403bc597027501960058013006e072c3d88ab3158a187c0f89089199e0b2454440298042002c18a801303f2113400a897d156629340258f0300522b2c01e87dd018201940548ac480cb128439c926a807b2b2c36a8e6b14c500a60fc8ab312fa00540e5807708ae298c250823307f638ea010c01300162154014803d00ca010c031804b015e0e2c174801f018a1644698802112ba2a3c54981311521031600583150eae30f406380c1109a047200fc00b07aa007c12340af80ca002c021885500c6012c009803d00523514057895d151e28f45498a531dc629e450587451056319474190c30b22031464b900f0b2609ea057c0af0cd2165c01e806510aa018c6a2882b019e1b544e540cf948e332c50a40af807a215403280630016010c18a80130a8e35141748c990eae30f408e801100e315c40a6406380c6002a007c6690c3e2e1c6c785fb001e0d445c5821e80cb01c401e802900160c5400980650fba02bc54880c101531fb423180a88183002c1ea81f3081a377400840af807a01c405787570b1e02e45548aad0daa33a452040b98cbe336a057cd3127362912032cd4500ce019405780b91dc620aa05ccd4510561b545238be9155902be0dc8a4280cb012c82d869f00ca0ffc4ae8a8f1c1219943318ae321260724060407180e200f43878d310052004c42a8591105615bc39c860b03021dac0da4071807a1c3c698802900262154025807117c602bc06787370ed64ac40da80b92616041454940cf80160f5418a82cd173a21342f8815117fe11b205cc70f10aa06d432f93e5267d02be0258be31052416c34f858f151e424c4a181be80e321546a2806710561a7c032900b15c500f642a800b0f62079c0388a45015e024c7888063007902be00981e70ee22aac9478e0914b600c403b40718016079c3d88029002601c40218e0317aa024c1f680af016705144e985830fce464a057c59100963514033882b13061e6c11986690959024e00587b10a8e091c77c80cf07ba3cc4168407183ce1dc404980290026012c03b8d4500ce01c482d869f00ca25745478e090cca044a038c07700ce002c6a2801303ce1ec418a80710ed62ef41648b5f10a6187414383ff16f501c641586d3250e501a032d05b17d21a7a014c00b0156106c014406383b211440bb402980260c8c9cd82ee802720c40318013007e002c014823f00e234c416480651566005455e8a8903be380c565897d149a0c643dd8b33192e0824374863303c6042a032c063001600a411f82c9015e004c0388e030016009401f883f00ca02cc05c8ab5156e33946a183e9024102e6005802500ca380c0258bd5026e216c33283e90242019c6a28ae3080206fc52240b397aa012c5548aab155a29f456e8a41176e1eec64b900f0632126c1af86e902320cda032cd8900c902be00980710052002c11f82c9034d01c60148063007e01c405980b915662af40578a888173004c031802901661dc404940b380e2002c1bd823f007e0c5403b8179064e09145af844f17e6073421d4093806201965548aab01662902014c0630026)))) (q (q (q (ReplayFast.packedGroup 6 0x28a20f3c1271a42037a0f2ca470ab628720f1cdc5157e291403dcf33011201ea0efc11902e6362c09341a38f5e068a0cecf330579037e6a18d8b033a329a059c7e321221e3c059917d01bd032e065878e83b719746f183e280f70af46de829910b2216c33186188017002c03d41d3801609720e6c00b0bbd07260058c848383002c89341bf80164fd20dec00b15b506e60058aee836b002c5eb41b180163f5a0d6c00b09a906a60059324834f002c82b41a5801643d20bfc00b02fd067e0058886830b002c65940a5801602920c0c00b1f2905e6005839c82e7002c948416d80164afa0b0c00b25d5056e005930e82a3002c9d8414d80163bc20a3c00b25e5051600593768277002c9ac41378016275a09ac00b1bf904c60058978824f002c564412380160c0a090c00b14e904760058a188233002c561411780162ac208ac00b15a1044e0058a86821f002c54b410b80161942082c00b146503ee0058a6081eb002c28340ef852a0f6c42b8346819f0c9c24840c7903e124c2c4916680e33cc440c881b0b0601c2062c1d3004902ce0598818818329ac52083f50d5102fe00c85f0817b002c53a8a6126b20c6c1d78d131d3e25cc1e882d50b4e23643928300816b001403340af8cb202ba059d17d0f1d02be6bb86230f320522055c5970cd244145c486b70bf6089a054c05f002102561f48dac8127075c009408d852e022a041c7e30b161d542e24071861a0042037c591009101b60058a4a80c731546538d4305ba17aa02ec1511bae0b2a028c63908f634b201fc36f20b2456461f9037105611c418e831f016211641b183cb0a72211201ec6b7074100be0178a6701b228f2017c58f285a308435b82e50e0e107409e8a3880532fc443e40258aa21742011c00b02b5007e2a88fcc80270f4c0f6400f82ae15dc8178388801720c4005800f0026007c38187b1012602ac0178029007e008c51591cb0b22009430e92111ac230fc1898a01011a112c964842500ba3b44512941f04823312012c00f01261644005802f00ce1ec4429922d075a147c8078e6b1a7e0cdc36b82c48047002c007801f0e0602ac014802f00ce024c3d88025157a1644011861d2422358461f82a30626290c508808d08964b24212805d1da22a3ca0f8cc5197e29fc23d847106be08944c140238016003c3818abd005e019c05580930f62214c9168023075a147c01e403f801602ac0098737035a47c201ec591063625a473580e91a7e3ad419b8fa106c6080c06e8a1108ca177422f8db5151d009600f800f005e0094033402f80161ec40594025801e002c0558093063600fa011c7b10016214c9168589200e1b1c0e8907d08861e34008401f804609ac20d8025001e01c40b98525003e0344009835b068601cc735858f05de3bdc04140258b2205b2011c00f0026008c00f806700e201440128a2b145e131c4a4803c804b003c01181f900260094226897d15963904841802f0f32091a028c73723e2339c132403d8daa403c12b8e6a804b003c011802900e2151c005802512d22adc0178247040a2e7452181d71afe108c55a8011061a112c1f389e710221cd426e86d1092e171c3298f97151d00be007801f00ce1a9c005883f075a2d7c28f831b1d6a3b5419a8337040602dc1af85331df900a60098e40804b1d1c007801f00ce403c76a820f1d6a34fc82583ad005e3f841234023801e004c0058023004a00a451a81fb096e16448e5921c804b008c007800b157a164403140238026008c0128a2b012a28ba012c0230096002c0078013005225a455b856f0b22009452c83d500a20764476805d151e19a490e803d04ca29fc032cb2f0dc21b8c07481350cd601b486c8679098600b420e8335045201ba028c00f00160f542b7801306522844956921d0086160c3f6842d0ca61a0c8278a8e8087103400881d1089100964b4800f1afe2ad4021803d14fe2cbc37186e107fe00940748eb508f62e9c4c18e8306c60af411480fb08c900f62f3803c808725a4005800f0d4e109c0008a108053008c025800b084e20fc3a380290222010c1c5820f063216445928971042a0b7c074904b066a1a641b982bd055e3b94028405d801607642ee82cf2262160c2b2842c8087012c6a2806514ba00fe10785910e8e403c73582df1d6a0da419c403d80160764020858b0eaa06946b082051e8900a603289bb1429008e00980231439000618d80e30b2230fc31486251d2a16b475a83390af200b445b8fdb000203bc0e382c08047291c0328a42801f20c40078013064609ac01481f90b2200f4011910704e500f600785ae8053003c00580ab001e005413583230632004c1ad80730686106c8a88273086e41d4107874905f6448c6cc829c801f20c400740258b22344474a85ad0b523ad41d1400f8026003c0fc802500421ec400583d5059602fc4e940258052003c0fc804b0026002c213883f004a00f455e897d149a28d42698f0315960c641078cf31ca61b5401f403d8052004c00781f9004a2fc401e8a8f156e290c1c192870b1e33343308115027a117c68880fd1842225201ec013007a1d1c5178a1d133e289201ec04b17e2004c021803d26160412021ca93148e197c02e403da1da083c7504029801e07e400980290042002c16b8929007900a600781f90096004c0058427107e00a455e897d149a) (ReplayFast.packedGroup 6 0x18c4276802e80432fb461e83270022055c2e484910c3a04d429b810b02be210c42382b717e230dc0a88a3900f607aa00ec01d0042259443e8116804300745598965022e008c001874d000a416452b803d00d202340108aac807b045c0028a5720b225943a68031155a0224010ca411e662a3482d813d0079007621380210262045404586590c3e007403b838b029a2172045c021022a04c4213802300061d34045800901f601a40468127021e05cc0d4813718422ecc2fd86b7080621d418c8d1101fa1664232408b822a04c43a68031024e022c03680fb027a0c64044810f035204dc2cc821f015f34442f64089987a0c9c044408b9b76022c047c0b9021d022e08f806c8043109c001870f004201be045897d10f90086011800300de0084034874d011a023c0d28acb1e0616ac42388430f420cb415b82b91055023e21380c317e2023c6c780ae81870d8454940af80f605540b4408fa5be01ec96e408d97da30642068501013e161404440698e9a1f8c14287af06aa1e3c4cd828f0e1a2b54034402180de0082045c6230cb2070c42c85fb1b1e3bbc5e78169044d01be01180030e9a01bc0d281cb18be211c4219059079608bc5658a630f321e8461e8a4d011a00a4045408d92fa3c0c54c8b211a22166433c408b84d20222037c023062a109c3a680af006201bc5f8863118a60d843cc8c3d0292194c0448a9300f628f2044cbed081a00440ab84910b92061c29b810a80df2d440374031862a1d343f187af06a600c41aa80db0e1a136c631406f800a28dc03d8a5c80631d343f181a28007008c00180090062048c00a83590c62157c1ac8123033203443d78359024618c4037803505de17f40618cae80df164432c88590f9a032a01ac05d006a0f4c8fe82ed0a161fa40674035811e07b41868326806300c401a93db022900d60188003006a2aac5358a2922be290201ac0030062002401a803b837205e201ac63102ca0702018c00300461b9c2138031158a0454559897d034a28d4980874120b2210c42382b7075a08bc0468acb01122d0492f88a105ca16ec29988db1ffd00c621380030012008c0188aab022e259452b8a290e8241640f487af10fa29048ea816b1286235c4c7808b07c60af4a168a8c8063000c0048427004600d40b68119020a06dc3a081e70e8206dc09884270ee21ebc018806d00ba0c64116932d1286424c64783e907c610741de83910152236448188a90f9a3efc10e8fb910b21c8c0c585c3099a40dc0cb40358006002421380230dce314c01a8631108e0eb415b8b790dce371404681e30c62211c1178dc5056e3bbc6c784270dce07cc4f781f08037038c00d855b140100d6318884718a60adc7778d8f16f2002450f8e670e82156c6e288810a5e45842d485b1104a038c19990f10a11000e01d8123002a0d6401a83590246008c0378003033301cc6294003862a0d6409187630f5e0c8c18c80c1000610f42fe885901870fa43e680a881831964318814880071ebc04783ad23fa0cd400181ff0a821c32047c05d03da388429f8327049210343f482f880df0d641be81228077008c373803b158a0454559897d034a3c5477a8c3714c629dc82c81b5108e0adc1d6822f011a2b2c36d88a10f662d0445189050b7601bc2c98a4d04620d1c64781990816023c3e9827c811b1dc4440852b0a5e1ab42d486530b2207b201dc08d0076045c05dc965018100ee04680bb02ca00ec08c4061824e06e46a1403b82424524030824b007501860db810f02e606a409b8bdf1f2e333c42c80610e2a030a01dc121229204c42d981b900da217418c83470076320a0b2c0230dce314c3188847075a0adc7778d8f16f20e2c83c9059045e29bc1b08a6702a24d3497e86db0f9e48940ce41518ee200c4440805d0a5614bc71086ad0b62194c06a80e30922281c289889c8177059412586b1017902360468be301762aac08b8a8d20b62904081c6b720b205ac9cd8657074102ee046815107160c5421380230ec61b9c05d81df015e07ca05dcbe30ee21ebc01880bb0232043c0b9813700da2ecc2fd8341095902ee318884702920eb432981ec811b05440468103155a11f44b28117155602ec42d90590a4e3ccc15e8a41063205ac5a085e103eb16ec1188b968207023408b8aab00461ebc520816b128600a4045c5b300ba21ec1f480a90fd20c9c04581fb03d902a602e93ed0f221e3c1768417052e14441e980a8811b16cc18a80230ec61b9c0fa8131023206dc04681270db6362c6a1866500da0c64849810310560ef46538b970b26240c39f84a8811b1dc43d7803100ba023432981ed0b9207ee248853723f9023642c81490f9a1874046879083eb0e2c18a8427015e314c3188799108e05241d6865303da07ce6298631108e0adc7778d8f16f2416411781e303e21b6c3e78d43033b2d0403d819d10ea164c48282d9190107c65bc86311102291c297916102d616c4071850883db0174248851108d905460a88165822e001452b415182ca109c0a880050232049c0a68d4282a3054407d895114b629746c786db00f605a4331819d108e350c06f88fb07c608bc39f82dd211620aa0b2c0230f5e1dc4033831b000a046401881b71b7646041c888b300da05347418ae31a5205920cecdc50112067203dcdc500f507aea02859f14e107a65558aad0ab6)) (q (ReplayFast.packedGroup 6 0x1dc4092839f22422204285851300220a8c89e857100fa0fa46e383cc8063000c2a8811514ee30dc30e85c900ba2b2c52681ad0632168c5a04021958a1a9c373803d1596004c36d8a350e82008454c8f0316820c7418f925f169a00c45448ccf0fc2066c62540319e062a6408a86a7099200fc50d908901c62e0431c80f70a0a1f847cf40218e8200f4565897d0d4e011c01a8a891436038c0268c5924be0c94160811b031a1bb420e84030936170c0588b40803700241c580030046006c0108031006625b408c8abf14de2a441e2942d108a1e8c61086fd0b3d00ce01981310242043c0938f210db64e6c4a0831d063e45246b280630bd602443a08b97119a07ba019c6a70dce01441e28be320b22b8461b914907a2036429880330f9e3ccc6c585670f6622842a6836506d61d04465889f11be22ec12981c513bd00ce5498881006630848ad81110d1d01464aa8a6714e250b436d87cf1e42250418e831f20b23ccc11a82bd07d62e5a018c01b006225b408c8a6f01b22912018c021003600c4093812118f601b2019ca1511020ad41b340318006002400d80210b660e2c3539059233600bc1e28ae122920f445ee887b0dfe07ac42b85550ab21b6c799815d114100be8cd905912aa28e453892fd063204f42938f33168217840fa82bc8043006c004800300461ebc09291210022008408c8a6f186e18742bb40218006008c3d78009024a4484008818900360084353802f026204840878f2122920e441de83e3122624444418031022606fc39f8fd90afa1344238874300d900c609080030046049401d84c90d4e092c0188053023a02940a281bb0a5a18f2017d05917c61ebc0929121002215c402e85c907120a8c01740318b160642010c7af024a01742a885c90922152c1c4851305da0a4479892691a1d006e0048003004600f4009801b12da046455f8a2d00422a442c7942d1842416479986b7057a076c5224021823200f455f896d084e1a9c02380351502284c82c85271e6601ba00dc0230006002401e80130042006c1c5842717c600c42ad8a83152608e40f24031806246b200dc0090046000c01e801300421b9c264803f0036047408781a9020a058409380e30e821b6c0de882b028a316418f82610a5a141200dc0230006002401e8013007e015c01087610b1613241c584270dce006c028874118b2156c5498a150b1e50b465f8b810c3a11bc01984ef01e6125c2828f9704c2194c14684dd178901465f180cd255228948768a2f0ce619c442d81030b5a1b6c43a8b2d05b21e2a01fd41f03b201042ae857107120c14008403d8f5e049420680a91e6215dc2a181dd0711008621380090716000c35380230aa2011c0108035002600f4093811d020a044c026874118aa34d40f0403da0b24c1400d803d066e0f2c02892a9144628bc01f873f0db6250c03a83be80a3156c5418a1500a201be16082e5116e346201fca23145e1cfc36d809701bd00f698288290b56187424f8ba90bae03b401e855b15060ddc50a403d9052209c511803f1401004e0d78763002647f42a58bc501c100d62a881d9237e177436585890b060e248fe840d200900863d780348013002400ec01d0229002607a80030d4e002403b803d010a008201ec023016a0464089810f035203ec0df873f1fb23b5401e8ccf21b219cc07d8131230201bc20e81051d6a0b9203bc009000601dc044812101f604ec06440898d4e02160029395149e296c4a88a53285a070479088450c761c1c15a82b122b60d9c0c791490d1d01de01180b5023206a407d80772776049a03bc7610b161ebc003861303a215c418983890d99002600480b5017a092c01d40098046000c02380770012046408980fb02c2049c36d873f06361c7c111815b00f7011c2a88763062a01ec0ec85dd06f61b2c70f838880f7016408e8c7904dd00260118003008e01dc2138009000a296c50f855b14b900260018023062a01ec3cc8bc503ae002203dc31500461d8c001912f10060bdc17a8c7700b209bc0ff80051a8a33b450240478aa25054023854b178901de01180b5023203ec0378071820a4d9c036406f8f5e1d8c89787cd029a216a023c551282a184c1898388807b0464089810f02c20a4c09340318e7e288a010c1190242044c08780fb027602f40df91811aca25cc39f8f2118e60954376401d800a298a009c315035e47f41788bc503ae108c0094009a142345c1bc40078f5e01c2001c00702460d6400e86230abe007400383590006008c018800901a201a40104031800e00741ac80150246008c001874d062a00843d780c08043048c0398d76803b001c1ac81230c62157c003812306b2008c001801d001203440348198803b048c1ac802300620662003c007022e007405d8ab2800f007400180070042196401e812102ce187c6c780e501ba400c65b8eef02862e2c023403d8e1e188c61b806e800f00740108003000e0074011874d007a023c3a68bed021a06e428d885b0f9a041a01ec003000e007401186b1007a18c461b836114cd00f60868bf124f61e6405981eb00f6021451c4007803a001c010cda50229001e00e802300061d34010808f00060074010824b017a048467a80230e9a16cc5f68c3d00220c9c0ab85c9037201b430e8b9110b60c6477a800709e10086011874d0dce1ac40108dc517e2) (ReplayFast.packedGroup 6 0xcd200bc009002e007c01e8035008e37cc4ac887c808f257443e401f802e109c002800900061a9c01186e7003e0624307840f004e011c08e8131022604140718591187e40dc314847118b2014416040278d0e07442ee8109237e1b2c0d9858902f6073200fc017084e001400480030d4e008c373801f02620464089873f0b2203a4013811d01c640dc238804f020a0b040268c5903c20634028c1c700a202c445c404f8ec6001c0938b41063201b2013c03101f2056c0518026803f00140048003003e011e982887c804f3cc4008840d061a024c5e280c6803f17740ec80f9061a23b42da83ad210e401a00bc003000a0e2c00480230b161d8400f81310232003c0878669004e1ebc003822b029e062408287cd0e823f247dc8261092e005c12d861d08de01040a240278046003c08786690b2204640988161024e009c0828741168236d425384a50f6e035c4304027835e08ac018831523fa2f140eb844b07d2051a007c021001d007e0018023000a002400f8003081e008c30781d10ec2009c8ab83ad0f32112c0a78313239a361c02f821b090e1c3200fc01f006b25b443e401f801e1d8400384c9084e0e2c00f91570f320a348828a930ab6289200fc1af04560c546b991fd178a1f3404a885a801f1d84007801f008e015c03f803523fa11049144047801e17643b0858b09e60afc25a81cd00220c340494035a83e07644769130803f003c2ec81af062a35cc0e681d70aca024a002c0f5003a001401a801f02420ebc09d81190262011c0044005800a00d600f80190011007e00f801c804307442c5804e803f00d400181d1084e062405080090d4e008c37380210636001409881190b22007c0898df3165e043c36f86db0d0e049c07487af00a204742ee81090d9617540058ba904421312028c0e3206e33b419b847b05660b941b288b7118a071c1608212803f00140e8858b009e043c08c8131003e1ebc115814f020a1f3410e806c8043008407d404f8d0e17643674035806a03d2024c8d30245007e07d831b003d011e218842f0b220c6c19b80dd1cd637e436f84c30c0900fe3d78f31029d00f608c810f1be6044a01ac01d007a002401a81310232048407d813b0636061409f8f1723023a7c2ff81410092100a01ec01d0012000c0118035023203ec18d8b2f0db6049c003876300e100d60048033800a00864a8887c803f04640878ec1024d006e1ba8114803315cc07d400f8bb2162c81886c703ae44c45e2830d0c25002600180230012006400a801b003e003c01982ef068a0a7466e8322803703d400cc02300121d34001801b003e00cc00c857102ae00842bb84910c3a152c7f480a7014a211c5e2870d075a0142010c1570ae20284011800f0b1615dc2a1854b07122f14248802100ae020c27c851680431d34188821906a624ac386401980661d3429280210032152c1c48bc5007a011c00840198042149401f801f0e9a157400c40218a4a003c3a6858b00420e2459383070622356423183808043162c01a805709f2008201ad0e923ca1574027823d079900ce007801f0e9a00cc2b88157006a15dc248854b1fd2029c5e2870d0302014675d8138806b073c0ab857101421d342c585e709fa07543648bc50a860e2401a83530a2e1242019c74d0a4a00cc01e8011007e152c1c48bc5008f0c1c40d403f8a4a1d34008801f017e1d345e282eb103500f6007801f0e9a160c2ae801907122c9c01ac2c30329006600c849e8067162c2f384fd0043118c010400f8066103c00740338e9a149401981d7006900ce3a68525006600d65e28819103616246c940338a960f4c2118086806306bc8fe8176803f1d342a88bed003e306401081570aee16fc2a587e30f5e0bb2010c74d0702140200fc74d17da154400f8c3d0022055c2bb84910a960e240538bc52779006e00e80090e1e000c00d8021016a04c4090810f01f604ec05e83af1d3e344c6b2831b12e610c417e85a70c0a1aec45a8031023a166469f8f69025500c63538111004b3b4c0e240218006002400d80230e9a008405a811d024203ec1d7932080431774062401b803602d40878021023a01b40a68de8804302d4011801b021e004c07d8021022606a418d812702621a9c01281050b3239ac76a8eb50dc6436401880b708f616b403680dd1d06260c26180ff04521072018ccbf198a11ec15c402581f6008c0098127021e04c4373824b02ee01b40a683ad1d260c6c2cc8d111a7e0e4c27482a7101d00863a6858b08c6304400881d10ae21b342a58389178a3d1200dc0b501f60534011806d0636007c08985510d4e3a0c4c180ed044600942eb91b700f6177424b87cd0a4a041408e886103121d2c02682290a9e1bb2009c74d0d260a12004c01b02462dc400a8009068a1c9c1914009803609cc00a80090006008c01e83430906004c36d835b00420bbc0d0802105de00f41a180730dce132401f829d0b1e1b6c5a08b8118821e0c18e831f0a5a11542824021807a01cc1a18551006a0a7407186db21921e0c13b84f7093e18742a583890b562f1435c882918f1006e00480030d4e008c373801b158a04544be802114ee0f140188a991e06118461b88450c3a18ec0198acb0db61e8c3d988a116824e6c45388c3122e0c7418f80b1094a3e5c2e0819b020219dc1b38b4d0e82084a019c7990dce))) (q (q (ReplayFast.packedGroup 5 0x412005c09f0e9a2fb416740078e9a2fb42928011067e0f9c25e8f7b24ba1cb4608830d187a0b9c2c4805b178a05fc87f83290bba01140ba40058012002c0918217001609cc00a80050012000c011800f05de19a414181230c4e0bbc0038c410539001e3b0858b04e60054020941f03b200c4003840f035600941a180730906473436d881900d63702012c40f0ec21ebc9f681710e1a122c2438330800f507c2f387610b160bbc2cb8273000e178c1a180730ada13ac23781230c4e00e44f7400f8006002c1398123000a00240118193095627bc1a187af224203e420780268017002c0078009002e00d409881190242043c3348b871e42072442c83f707f2129438a840301622502005c00f0012002c00bc115216a29da005c00f001200bc00580170312003c0048003006a04c409081130b223a040748f172292020420188b511b20af41e0802d023a009401d402da06e09447f7400b801e0024017800300461d842c58017001e00240168121007616440988189001604740368c3f063218a467f882b1bf20f0436f8f17229205ba016c003002e003c00490b50079002e2ec8687039e042402a86c9001600b201ec6870362164461f8a0702122e82016c2bf285204ba00bc00f002e045453b90b50011005e0078009005e00b400b800f0012000c3538035026204840898105229210a404088b51d0203a415e83c105fe082c21a8c5b038900d63138c3712aa21f2016c00f001200bc00b800f0012000c014812102261cfc78b91490852020420188b511b2009408e812108523c5c09881b900da320c42e831901e237e407740258242092c3538111037201b41ca83190049005e0018023001e00140048017005e00d401d8003005a008a01ac03f04961324373803502420474093859101c61b6c61f882b0c4a0c7418f83190b5a452478b84290a0a23e42298b96806b189c2c8829e802f003c0048017005f046485a8a6e802f008c0018009001e005c01d8023000600240078017000a00b6313838b186e28842ad803f2699005e3b0858b107212d40088017005a25b408c8a6f27e61aa2016c061216a00ba00bc7af2419003e00280090006008c00b8ac512fa003c54c802d0c1e28d401e8035151100f62cb81150b161d843138cc5187e11bc50d825b069e507a016ca9912fa0454562802d1512189c8448031146a00d611c8a4c805b04543139089022a189c3b0858b1532507c01885e30ada0a82007c017022a00140048003001e103c013801f8932286a007c0170046000c0048005001e2a2408a86270b2230fc50d81d9006203e407491591dea16a45268a3511da11c418c83ad005a) (ReplayFast.packedGroup 4 0x643e6872d044604b400a879902520eb4422812100da0c64847401b90fa045200cc85b10fa06e200ac74d025a1eac386848d033e04a2008c023000600140048001000e002c3a686871f9a0164007833b06fe027c00887af178a1f0c6e980190f9a202400a82750e1207da00cc14b24ba463c06981830159004602c833b06fe027c00887cd0fc6005425f87b502b100568c7815301a60354075817d035a34dc0d940118e9a2fb492e8d1d02a6463c06980eb030601e428a848d0e1a1e3c09c400f8046000c00280090002001c005801b002200640079267236d003e1118fb51a8a003a008c04901a1003e0d3809c800f008c3a68bed0a4a004419f83e7097a3dec92e872d187a0bac1d3822300b60cac003800f002a2f1404c83aa802b1d3440e846704e1003e6a2800f0f32019c02490a102424bfc08e400f9a8a008c3a6881d08ce1c3403381ff0092074c9ca88be800f1d3492e85dd008a04cc0738bc51035000601180050012000c003800b00020a7424c81228003008c0018009000a001c0058001003e0452000c023000e1a1c0e8809f0e9a2fb4000840d0c1e009c60c80690a3a0ca402183ad07a647f42c4853b001e2f14259400f908e313408e40018046001c01084270d4e1b9c0098033026203ec093800b023a0534036809b0002)) (q (ReplayFast.packedGroup 3 0x443d1802a800f109c005838b000200143878009001e16440038bf10cd22e2405586b7170e17ec6348db5001a21d4057841c801f002c1c58009000216440028003004600c4034800f02462dc4191807306860c6447780118c4e344401583cb1091003e2c880230dce00a4098810f00da041409383190cd2003c089874b00c9003e33483190992010430e85e91281002e011800500260024000801d1a8a1644005812316e20344177832306860eec1ff86270cd21252005c591005204c407d810f00da058c09340078b22043c6698a0a8003008c001800500120004003800b0022003c343874d18323f3404f93050036) (ReplayFast.packedGroup 2 0x4b000200dc0fc80230b22000c036812706322d0411b81188007000401481f8800300240018017000600040048029021e06e45c340038012000400381150c4e4224003811500121644526831911de189c4be800b0716008c0028003006201a45658b2f0dc6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2268766 : (runProg 6 (evenMask 217) (s2268766,get4 s2268766 0) p2268766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  intro h26 h42 h44 h56 h58 h59 h61 h64 h91 h106 h120 h122 h128 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2268766 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2850,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z846,Z4015,Z846,Z846⟩,Z1549,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u7 Z286 7),Z3328,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1022,Z4107,Z1022,Z1022⟩,(R u42 Z1710 42),Z2412⟩,⟨⟨Z495,Z3647,Z495,Z495⟩,(R Z1186 u56 56),(R Z1876 u5 5),(R u122 Z2581 122)⟩,⟨⟨(R u70 Z674 70),Z3939,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1421,(R u120 Z2043 120),Z2713⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u120 Z2910 120) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z897 u90 90),Z4035,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1584,Z2331⟩,⟨⟨(R u71 Z312 71),Z3390,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1056 u69 69),Z4135,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1754,Z2432⟩,⟨⟨Z559,Z3773,Z559,Z559⟩,(R u57 Z1229 57),(R u6 Z1912 6),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u71 Z717 71),Z3959,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1468,(R u42 Z2122 42),Z2761⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3178,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z937,(R Z4069 u91 91),Z937,Z937⟩,Z1624,Z2358⟩,⟨⟨(R u1 Z379 1),Z3489,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1095 70),Z4155,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1789,Z2474⟩,⟨⟨Z599,Z3901,Z599,Z599⟩,Z1334,(R u70 Z1949 70),Z2656⟩,⟨⟨Z758,Z3977,Z758,Z758⟩,(R u26 Z1492 26),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z977 u148 148),Z4088,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u1 Z1658 1),Z2389⟩,⟨⟨(R u42 Z434 42),Z3583,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u7 Z1130 7),Z1833,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z635 6),Z3921,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1384,(R u71 Z1991 71),(R u120 Z2685 120)⟩,⟨⟨Z791,Z3997,Z791,Z791⟩,(R Z1529 u90 90),Z2258,(R Z2831 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u120 Z2889 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u26 Z854 26),Z4020,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1555,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u7 Z294 7),Z3355,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1032,Z4112,Z1032,Z1032⟩,Z1725,Z2416⟩,⟨⟨Z507,Z3666,Z507,Z507⟩,Z1194,Z1884,Z2586⟩,⟨⟨Z686,Z3943,Z686,Z686⟩,(R (R Z1425 u90 90) u91 91),(R u120 Z2051 120),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2928 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z903,Z4040,Z903,Z903⟩,Z1589,(R u42 Z2336 42)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3427,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1065 6),Z4140,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1768,Z2437⟩,⟨⟨Z567,Z3817,Z567,Z567⟩,(R u57 Z1235 57),(R u6 Z1920 6),Z2639⟩,⟨⟨(R u71 Z726 71),Z3963,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1479 u89 89) u125 125),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z950 u91 91),(R Z4074 u91 91),(R Z950 u91 91),(R Z950 u91 91)⟩,(R Z1636 u128 128),Z2369⟩,⟨⟨(R u1 Z386 1),Z3500,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1102 70),Z4160,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1799,Z2483⟩,⟨⟨Z607,Z3905,Z607,Z607⟩,(R (R Z1345 u59 59) u155 155),Z1958,Z2663⟩,⟨⟨Z768,Z3981,Z768,Z768⟩,Z1497,Z2205,(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z994,Z4093,Z994,Z994⟩,(R u65 Z1673 65),Z2394⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3603,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,(R u71 Z1144 71),Z1842,Z2545⟩,⟨⟨(R u6 Z644 6),Z3925,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u26 Z1388 26),(R u71 Z1999 71),(R u120 Z2691 120)⟩,⟨⟨(R u1 Z800 1),Z4001,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1534,Z2268,(R u120 Z2836 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2897 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u26 Z863 26),Z4025,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1564,Z2317⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3376,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1039,Z4126,Z1039,Z1039⟩,(R Z1743 u106 106),Z2421⟩,⟨⟨Z527,Z3696,Z527,Z527⟩,(R u120 Z1202 120),Z1892,Z2598⟩,⟨⟨(R u7 Z695 7),(R Z3949 u91 91),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1440,(R u57 (R u42 Z2070 42) 57),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u122 (R u121 Z2977 121) 122),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z913,Z4045,Z913,Z913⟩,(R (R Z1610 u64 64) u160 160),(R u42 Z2341 42)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3445,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1073 6),Z4145,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1774,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z576,Z3824,Z576,Z576⟩,(R u26 Z1280 26),(R u6 Z1925 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z732 71),Z3967,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1483,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R u120 Z2781 120)⟩⟩,⟨⟨⟨Z163,(R u122 Z3203 122),Z163,Z163⟩,⟨Z957,Z4078,Z957,Z957⟩,Z1640,(R Z2381 u106 106)⟩,⟨⟨(R u65 Z405 65),Z3519,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1116 7),Z4167,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1820 u44 44) u164 164),(R Z2487 u128 128)⟩,⟨⟨Z616,Z3911,Z616,Z616⟩,(R u26 Z1376 26),(R u7 Z1968 7),Z2677⟩,⟨⟨Z775,Z3987,Z775,Z775⟩,Z1509,(R (R Z2219 u105 105) u123 123),Z2818⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3317,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1001,Z4097,Z1001,Z1001⟩,(R u42 Z1695 42),Z2399⟩,⟨⟨Z477,Z3610,Z477,Z477⟩,(R u71 Z1152 71),Z1849,Z2557⟩,⟨⟨(R u6 Z651 6),Z3929,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1392,(R u71 Z2004 71),Z2700⟩,⟨⟨(R u1 Z808 1),Z4005,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1539,(R Z2272 u106 106),(R u120 Z2840 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u120 Z2906 120) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z4030,Z884,Z884⟩,Z1576,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 Z308 71),Z3384,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1048,Z4131,Z1048,Z1048⟩,Z1748,Z2427⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3752,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u57 (R u26 Z1220 26) 57),(R Z1902 u69 69),Z2610⟩,⟨⟨(R u7 Z703 7),Z3953,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2078 57),Z2753⟩⟩,⟨⟨⟨Z88,(R u122 Z3093 122),Z88,Z88⟩,⟨Z924,(R Z4064 u91 91),Z924,Z924⟩,Z1615,(R u42 Z2346 42)⟩,⟨⟨Z368,Z3471,Z368,Z368⟩,⟨(R u70 Z1086 70),Z4150,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1780,Z2463⟩,⟨⟨Z580,Z3896,Z580,Z580⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),(R u70 Z1941 70),Z2649⟩,⟨⟨Z749,Z3973,Z749,Z749⟩,(R u26 Z1487 26),Z2185,Z2785⟩⟩,⟨⟨⟨Z189,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z189,Z189⟩,⟨(R Z973 u148 148),Z4083,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u1 Z1650 1),Z2385⟩,⟨⟨(R u42 Z425 42),Z3545,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u7 Z1124 7),(R (R Z1825 u44 44) u164 164),(R u57 Z2497 57)⟩,⟨⟨Z625,Z3915,Z625,Z625⟩,Z1380,(R u7 Z1976 7),Z2681⟩,⟨⟨Z784,Z3991,Z784,Z784⟩,Z1517,Z2254,Z2823⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3321,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1005,Z4103,Z1005,Z1005⟩,(R u42 Z1701 42),Z2408⟩,⟨⟨Z484,Z3641,Z484,Z484⟩,Z1158,Z1860,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u70 Z667 70),Z3935,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1400,Z2022,Z2706⟩,⟨⟨(R u65 Z824 65),Z4011,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1544,Z2278,Z2845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2858,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u26 Z847 26),(R Z4017 u91 91),(R u26 Z847 26),(R u26 Z847 26)⟩,Z1550,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u7 Z287 7),Z3351,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1025 u5 5),Z4108,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1716,Z2413⟩,⟨⟨Z496,Z3651,Z496,Z496⟩,(R Z1187 u56 56),Z1880,(R u122 Z2582 122)⟩,⟨⟨(R u70 Z676 70),Z3940,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1422 u90 90) u91 91),(R u120 Z2045 120),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R u120 Z2911 120) u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z4036,Z898,Z898⟩,(R Z1585 u91 91),Z2332⟩,⟨⟨(R u71 Z313 71),Z3422,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1057,Z4137,Z1057,Z1057⟩,Z1757,Z2433⟩,⟨⟨Z560,Z3810,Z560,Z560⟩,(R u57 Z1231 57),(R u6 Z1914 6),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u71 Z720 71),Z3960,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1476 u89 89) u125 125),(R u42 Z2124 42),Z2762⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z945 u91 91),(R Z4070 u91 91),(R Z945 u91 91),(R Z945 u91 91)⟩,Z1627,Z2359⟩,⟨⟨(R u1 Z382 1),Z3491,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1097 70),Z4156,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1794,Z2476⟩,⟨⟨(R Z601 u5 5),Z3902,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1336,(R u70 Z1950 70),Z2657⟩,⟨⟨Z760,Z3978,Z760,Z760⟩,(R u26 Z1493 26),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3257,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z982,Z4089,Z982,Z982⟩,(R u1 Z1659 1),Z2390⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3585,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,(R Z1132 u151 151),Z1837,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z638 6),Z3922,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1385,(R u71 Z1993 71),(R u120 Z2686 120)⟩,⟨⟨Z792,Z3998,Z792,Z792⟩,(R Z1530 u90 90),Z2259,(R u120 Z2833 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2891 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z856 26),Z4022,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1558,Z2304⟩,⟨⟨(R u7 Z295 7),Z3372,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1034,Z4123,Z1034,Z1034⟩,Z1731,Z2418⟩,⟨⟨Z513,Z3670,Z513,Z513⟩,(R u120 Z1196 120),Z1886,(R u122 Z2587 122)⟩,⟨⟨(R u7 Z688 7),Z3944,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1428,(R u120 Z2054 120),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z905,Z4041,Z905,Z905⟩,Z1590,Z2337⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3430,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1067 6),Z4141,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1769,Z2439⟩,⟨⟨Z570,Z3818,Z570,Z570⟩,(R u26 Z1274 26),(R u6 Z1921 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z727 71),Z3964,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1480 u89 89) u125 125),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R Z2777 u56 56)⟩⟩,⟨⟨⟨Z141,(R (R (R Z3184 u58 58) u64 64) u190 190),Z141,Z141⟩,⟨Z951,(R Z4075 u91 91),Z951,Z951⟩,(R Z1637 u128 128),Z2371⟩,⟨⟨(R Z391 u137 137),Z3501,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1103 70),Z4161,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1800,(R Z2484 u128 128)⟩,⟨⟨Z609,Z3906,Z609,Z609⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1962 7),Z2667⟩,⟨⟨Z769,Z3982,Z769,Z769⟩,(R u26 Z1499 26),Z2214,Z2804⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3261 u125 125) u128 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z998,Z4094,Z998,Z998⟩,(R u65 Z1679 65),Z2395⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3606,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,(R u71 Z1146 71),Z1846,Z2547⟩,⟨⟨(R u6 Z647 6),Z3926,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u26 Z1389 26),(R u71 Z2000 71),(R u120 Z2692 120)⟩,⟨⟨(R u1 Z802 1),Z4002,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1535,Z2269,(R u120 Z2837 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2898 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z868,Z4026,Z868,Z868⟩,Z1569,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 Z301 71),Z3378,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1041,Z4127,Z1041,Z1041⟩,(R Z1744 u106 106),Z2422⟩,⟨⟨Z528,Z3746,Z528,Z528⟩,(R u120 Z1204 120),Z1895,Z2601⟩,⟨⟨(R u7 Z697 7),(R Z3950 u91 91),(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1450 u61 61) u157 157),(R u57 (R u42 Z2072 42) 57),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u122 (R (R Z2998 u90 90) u106 106) 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z916,Z4046,Z916,Z916⟩,(R (R Z1612 u64 64) u160 160),(R u42 Z2342 42)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3446,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1074 6),Z4146,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1775,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z577,Z3854,Z577,Z577⟩,(R u26 Z1286 26),(R u70 Z1935 70),(R Z2645 u123 123)⟩,⟨⟨Z735,Z3968,Z735,Z735⟩,Z1484,Z2170,(R u120 Z2782 120)⟩⟩,⟨⟨⟨Z164,(R (R Z3208 u125 125) u128 128),Z164,Z164⟩,⟨Z958,Z4080,Z958,Z958⟩,(R u1 Z1644 1),Z2382⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3521,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1118 7),(R (R Z1821 u44 44) u164 164),(R u57 Z2490 57)⟩,⟨⟨Z618,Z3912,Z618,Z618⟩,(R u26 Z1377 26),(R u7 Z1971 7),(R u120 Z2678 120)⟩,⟨⟨Z777,Z3988,Z777,Z777⟩,Z1510,(R (R Z2220 u105 105) u123 123),Z2819⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3318,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1002,Z4099,Z1002,Z1002⟩,Z1696,Z2401⟩,⟨⟨Z478,Z3611,Z478,Z478⟩,(R u71 Z1153 71),Z1850,Z2560⟩,⟨⟨(R u6 Z653 6),Z3930,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1393,Z2005,Z2701⟩,⟨⟨(R u1 Z811 1),Z4006,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1540,(R Z2273 u106 106),(R u120 Z2841 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R u120 Z2907 120) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z892 u90 90),Z4031,(R Z892 u90 90),(R Z892 u90 90)⟩,(R Z1581 u91 91),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 Z309 71),Z3385,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1051 u69 69),Z4132,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1749,Z2429⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3754,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 (R u26 Z1223 26) 57),(R Z1903 u69 69),Z2613⟩,⟨⟨(R u7 Z704 7),Z3954,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1456,(R u57 Z2080 57),Z2758⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u122 Z3094 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,(R Z4065 u91 91),Z925,Z925⟩,Z1616,(R u42 Z2348 42)⟩,⟨⟨(R u1 Z370 1),Z3472,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1089 70),Z4151,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1783,Z2468⟩,⟨⟨Z586,Z3897,Z586,Z586⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),(R u70 Z1944 70),Z2650⟩,⟨⟨Z751,Z3974,Z751,Z751⟩,(R u26 Z1488 26),Z2188,Z2786⟩⟩,⟨⟨⟨Z190,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z190,Z190⟩,⟨(R Z974 u148 148),Z4084,(R Z974 u148 148),(R Z974 u148 148)⟩,(R u1 Z1653 1),Z2386⟩,⟨⟨(R u42 Z428 42),Z3546,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u7 Z1126 7),Z1826,(R u57 Z2499 57)⟩,⟨⟨(R Z627 u69 69),Z3916,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1381,(R u7 Z1977 7),Z2682⟩,⟨⟨Z786,Z3992,Z786,Z786⟩,Z1522,Z2255,Z2824⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3323,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1013,Z4104,Z1013,Z1013⟩,(R u42 Z1704 42),Z2409⟩,⟨⟨Z486,Z3642,Z486,Z486⟩,Z1163,Z1869,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u70 Z668 70),Z3936,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1418,(R Z2034 u56 56),Z2707⟩,⟨⟨(R u65 Z830 65),Z4012,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1545,Z2280,Z2846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z2886 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z849,Z4018,Z849,Z849⟩,Z1552,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u7 Z292 7),Z3352,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1027 u5 5),Z4110,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1720,Z2414⟩,⟨⟨Z500,Z3661,Z500,Z500⟩,Z1191,Z1881,Z2583⟩,⟨⟨(R u70 Z677 70),Z3941,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1423 u90 90) u91 91),Z2048,(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2926 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z900,Z4038,Z900,Z900⟩,(R Z1586 u91 91),(R u42 Z2334 42)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3424,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1060 6),Z4138,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1760,Z2434⟩,⟨⟨Z561,Z3811,Z561,Z561⟩,(R u57 Z1232 57),(R u6 Z1915 6),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u71 Z721 71),Z3961,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1477 u89 89) u125 125),(R u42 Z2126 42),Z2770⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z948 u91 91),(R Z4071 u91 91),(R Z948 u91 91),(R Z948 u91 91)⟩,Z1634,Z2363⟩,⟨⟨(R u1 Z383 1),Z3495,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1099 70),Z4157,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1795,Z2479⟩,⟨⟨(R Z602 u5 5),Z3903,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1339,(R u70 Z1951 70),Z2661⟩,⟨⟨Z761,Z3979,Z761,Z761⟩,(R u26 Z1494 26),(R (R Z2196 u59 59) u171 171),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z983,Z4090,Z983,Z983⟩,(R Z1661 u161 161),Z2392⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3598,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,(R u71 Z1139 71),Z1839,Z2511⟩,⟨⟨(R u6 Z641 6),Z3923,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u26 Z1386 26),(R u71 Z1994 71),Z2688⟩,⟨⟨(R u1 Z795 1),Z3999,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1532 u90 90),Z2266,(R u120 Z2834 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2892 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z858,Z4023,Z858,Z858⟩,Z1562,Z2306⟩,⟨⟨(R u7 Z296 7),Z3373,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1035,Z4124,Z1035,Z1035⟩,(R Z1741 u106 106),Z2419⟩,⟨⟨(R Z521 u91 91),Z3689,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u120 Z1198 120),Z1889,(R Z2590 u113 113)⟩,⟨⟨(R u7 Z691 7),Z3945,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1434,Z2059,Z2742⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u122 (R u121 Z2973 121) 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z907,Z4042,Z907,Z907⟩,(R Z1608 u160 160),Z2339⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3441,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1069 6),Z4142,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1772,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z574,Z3820,Z574,Z574⟩,(R u26 Z1275 26),(R u6 Z1923 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z729 71),Z3965,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1481,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R Z2779 u56 56)⟩⟩,⟨⟨⟨Z161,(R u122 Z3201 122),Z161,Z161⟩,⟨Z952,(R Z4076 u91 91),Z952,Z952⟩,(R Z1638 u128 128),(R Z2377 u106 106)⟩,⟨⟨(R u65 Z396 65),Z3505,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1105,Z4165,Z1105,Z1105⟩,Z1803,(R Z2485 u128 128)⟩,⟨⟨Z610,(R Z3909 u91 91),Z610,Z610⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1965 7),(R u120 Z2674 120)⟩,⟨⟨Z771,(R Z3985 u91 91),Z771,Z771⟩,(R u26 Z1500 26),(R (R Z2217 u105 105) u123 123),Z2806⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3262 u123 123) u128 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z999,Z4095,Z999,Z999⟩,(R (R Z1687 u105 105) u113 113),Z2396⟩,⟨⟨Z474,Z3608,Z474,Z474⟩,(R u71 Z1148 71),Z1847,Z2548⟩,⟨⟨(R u6 Z648 6),Z3927,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u26 Z1390 26),(R u71 Z2002 71),Z2693⟩,⟨⟨(R u1 Z804 1),Z4003,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1537,(R Z2270 u106 106),(R u120 Z2838 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2901 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z872,Z4027,Z872,Z872⟩,Z1570,(R Z2324 u105 105)⟩,⟨⟨(R u71 Z302 71),Z3380,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1043,Z4129,Z1043,Z1043⟩,(R Z1745 u106 106),Z2424⟩,⟨⟨Z532,Z3749,Z532,Z532⟩,(R u120 Z1207 120),(R Z1900 u69 69),Z2606⟩,⟨⟨(R u7 Z700 7),Z3951,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1451 u61 61) u157 157),(R u57 (R u42 Z2074 42) 57),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3052,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z919,Z4047,Z919,Z919⟩,(R (R Z1613 u64 64) u160 160),Z2343⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3469,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1076 6),Z4147,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1777,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z578,Z3866,Z578,Z578⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),(R u70 Z1938 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z739,Z3969,Z739,Z739⟩,Z1485,Z2181,(R u120 Z2783 120)⟩⟩,⟨⟨⟨Z187,Z3211,Z187,Z187⟩,⟨Z963,Z4081,Z963,Z963⟩,(R u1 Z1647 1),Z2383⟩,⟨⟨Z421,Z3522,Z421,Z421⟩,(R u7 Z1120 7),(R (R Z1823 u44 44) u164 164),(R u57 Z2493 57)⟩,⟨⟨Z619,Z3913,Z619,Z619⟩,(R u26 Z1378 26),(R u7 Z1973 7),(R u120 Z2679 120)⟩,⟨⟨Z778,Z3989,Z778,Z778⟩,Z1511,(R Z2221 u123 123),Z2820⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3319,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1003,Z4100,Z1003,Z1003⟩,(R u42 Z1698 42),Z2404⟩,⟨⟨Z480,Z3613,Z480,Z480⟩,(R u71 Z1155 71),Z1851,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u70 Z661 70),Z3933,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1394,Z2011,Z2703⟩,⟨⟨(R Z814 u145 145),Z4009,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1541,(R Z2275 u106 106),Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2908 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z895 u90 90),(R Z4033 u91 91),(R Z895 u90 90),(R Z895 u90 90)⟩,(R Z1582 u91 91),Z2329⟩,⟨⟨(R u71 Z310 71),Z3386,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1053 u69 69),Z4133,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1751,Z2430⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3756,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 (R u26 Z1225 26) 57),(R Z1904 u69 69),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u7 Z706 7),Z3955,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1457,(R u57 Z2081 57),Z2759⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3103 u123 123) u128 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,(R Z4067 u91 91),Z928,Z928⟩,Z1618,Z2353⟩,⟨⟨(R u1 Z373 1),Z3473,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1091 70),Z4152,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1784,Z2470⟩,⟨⟨Z590,Z3898,Z590,Z590⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),(R u70 Z1946 70),Z2651⟩,⟨⟨Z752,Z3975,Z752,Z752⟩,Z1490,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2787⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z975 u148 148),Z4085,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u1 Z1655 1),Z2387⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3548,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,(R u7 Z1127 7),Z1828,(R u57 Z2502 57)⟩,⟨⟨(R Z628 u69 69),Z3919,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1382,(R u7 Z1978 7),Z2683⟩,⟨⟨Z787,Z3995,Z787,Z787⟩,Z1523,Z2256,(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3325,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1017,Z4105,Z1017,Z1017⟩,Z1705,Z2410⟩,⟨⟨Z490,Z3644,Z490,Z490⟩,Z1168,(R Z1874 u5 5),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u70 Z670 70),Z3937,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1419,(R Z2035 u56 56),Z2710⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4013,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1546,Z2283,Z2847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u120 Z2888 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u26 Z850 26),Z4019,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1553,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u7 Z293 7),Z3353,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1028 u5 5),Z4111,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1722,Z2415⟩,⟨⟨Z504,Z3663,Z504,Z504⟩,(R u120 Z1193 120),Z1883,(R u122 Z2584 122)⟩,⟨⟨(R u70 Z679 70),Z3942,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1424 u90 90) u91 91),(R u120 Z2049 120),(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨Z35,(R u57 Z2927 57),Z35,Z35⟩,⟨Z902,Z4039,Z902,Z902⟩,Z1587,(R u42 Z2335 42)⟩,⟨⟨Z315,Z3425,Z315,Z315⟩,⟨(R u6 Z1063 6),Z4139,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1763,Z2435⟩,⟨⟨Z563,Z3816,Z563,Z563⟩,(R u57 Z1234 57),(R u6 Z1918 6),Z2626⟩,⟨⟨(R u71 Z723 71),Z3962,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1478 u125 125),(R u42 Z2135 42),Z2771⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z949 u91 91),(R Z4072 u91 91),(R Z949 u91 91),(R Z949 u91 91)⟩,(R Z1635 u128 128),Z2365⟩,⟨⟨(R u1 Z385 1),Z3498,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1100 70),Z4159,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1798,(R Z2482 u128 128)⟩,⟨⟨(R Z604 u5 5),Z3904,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1344 u59 59) u155 155),Z1952,Z2662⟩,⟨⟨Z763,Z3980,Z763,Z763⟩,Z1496,Z2201,(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z988,Z4092,Z988,Z988⟩,(R u65 Z1670 65),Z2393⟩,⟨⟨Z448,Z3602,Z448,Z448⟩,(R u71 Z1142 71),Z1841,Z2541⟩,⟨⟨(R u6 Z642 6),Z3924,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u26 Z1387 26),(R u71 Z1997 71),(R u120 Z2690 120)⟩,⟨⟨(R u1 Z798 1),Z4000,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1533 u90 90),Z2267,(R u120 Z2835 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2895 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u26 Z860 26),Z4024,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1563,Z2311⟩,⟨⟨(R u7 Z297 7),Z3375,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1037,Z4125,Z1037,Z1037⟩,Z1742,Z2420⟩,⟨⟨(R Z526 u91 91),Z3690,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1200,Z1890,Z2594⟩,⟨⟨(R u7 Z694 7),Z3946,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1439,(R u57 (R u42 Z2067 42) 57),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u122 (R u121 Z2974 121) 122),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z909,Z4043,Z909,Z909⟩,(R (R Z1609 u64 64) u160 160),(R u42 Z2340 42)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3443,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1071 6),Z4144,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1773,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z575,Z3823,Z575,Z575⟩,(R u26 Z1277 26),(R u6 Z1924 6),(R Z2643 u113 113)⟩,⟨⟨(R u71 Z730 71),Z3966,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u26 Z1482 26),(R (R (R u42 Z2142 42) u58 58) u170 170),(R u120 Z2780 120)⟩⟩,⟨⟨⟨Z162,(R u122 Z3202 122),Z162,Z162⟩,⟨Z954,Z4077,Z954,Z954⟩,(R Z1639 u128 128),(R Z2380 u106 106)⟩,⟨⟨(R u65 Z399 65),Z3517,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1110,Z4166,Z1110,Z1110⟩,Z1812,(R Z2486 u128 128)⟩,⟨⟨Z612,(R Z3910 u91 91),Z612,Z612⟩,Z1375,(R u7 Z1967 7),Z2676⟩,⟨⟨Z772,(R Z3986 u91 91),Z772,Z772⟩,Z1505,(R Z2218 u105 105),Z2817⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3263 u123 123) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1000,Z4096,Z1000,Z1000⟩,Z1693,Z2398⟩,⟨⟨Z475,Z3609,Z475,Z475⟩,(R u71 Z1150 71),Z1848,Z2551⟩,⟨⟨(R u6 Z650 6),Z3928,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u26 Z1391 26),(R u71 Z2003 71),Z2697⟩,⟨⟨(R u1 Z806 1),Z4004,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1538,(R Z2271 u106 106),(R u120 Z2839 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2904 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z4029,Z875,Z875⟩,Z1575,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 Z303 71),Z3382,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1045,Z4130,Z1045,Z1045⟩,Z1746,Z2425⟩,⟨⟨Z538,Z3750,Z538,Z538⟩,Z1210,(R Z1901 u69 69),Z2607⟩,⟨⟨(R u7 Z701 7),Z3952,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1453 u61 61) u157 157),(R u57 Z2076 57),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u122 Z3092 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z921,(R Z4063 u91 91),Z921,Z921⟩,Z1614,Z2345⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3470,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1077 6),Z4148,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1778,Z2462⟩,⟨⟨Z579,Z3868,Z579,Z579⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),(R u70 Z1940 70),Z2647⟩,⟨⟨Z746,Z3970,Z746,Z746⟩,(R u26 Z1486 26),Z2183,Z2784⟩⟩,⟨⟨⟨Z188,Z3231,Z188,Z188⟩,⟨(R Z972 u148 148),Z4082,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u1 Z1649 1),Z2384⟩,⟨⟨(R u26 Z424 26),Z3524,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u7 Z1122 7),(R (R Z1824 u44 44) u164 164),(R u57 Z2496 57)⟩,⟨⟨Z622,Z3914,Z622,Z622⟩,(R u26 Z1379 26),(R u7 Z1974 7),(R u120 Z2680 120)⟩,⟨⟨Z781,Z3990,Z781,Z781⟩,Z1516,(R (R Z2222 u105 105) u123 123),Z2821⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3320,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1004,Z4101,Z1004,Z1004⟩,Z1699,Z2406⟩,⟨⟨Z481,Z3632,Z481,Z481⟩,(R u71 Z1156 71),Z1852,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u70 Z664 70),Z3934,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1395,Z2016,Z2704⟩,⟨⟨(R u65 Z821 65),Z4010,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1543,Z2276,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u120 Z2909 120) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z896 u90 90),Z4034,(R Z896 u90 90),(R Z896 u90 90)⟩,(R Z1583 u91 91),(R u42 Z2330 42)⟩,⟨⟨(R u71 Z311 71),Z3388,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1054 u69 69),Z4134,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1752,Z2431⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3757,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u57 (R u26 Z1226 26) 57),Z1905,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u71 Z714 71),Z3956,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1462,(R u57 Z2083 57),Z2760⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3158,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z931,(R Z4068 u91 91),Z931,Z931⟩,Z1621,Z2357⟩,⟨⟨(R u1 Z376 1),Z3488,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1093 70),Z4153,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1786,Z2472⟩,⟨⟨Z596,Z3900,Z596,Z596⟩,Z1333,(R u70 Z1947 70),Z2655⟩,⟨⟨Z755,Z3976,Z755,Z755⟩,Z1491,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2788⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z976 u148 148),Z4087,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u1 Z1656 1),Z2388⟩,⟨⟨(R u26 Z433 26),Z3550,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u7 Z1129 7),Z1830,(R u57 Z2503 57)⟩,⟨⟨Z633,Z3920,Z633,Z633⟩,Z1383,(R u71 Z1988 71),(R u120 Z2684 120)⟩,⟨⟨Z789,Z3996,Z789,Z789⟩,(R Z1528 u90 90),Z2257,(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3327,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1019,Z4106,Z1019,Z1019⟩,(R u42 Z1707 42),Z2411⟩,⟨⟨Z493,Z3645,Z493,Z493⟩,Z1174,(R Z1875 u5 5),(R u122 Z2578 122)⟩,⟨⟨(R u70 Z673 70),Z3938,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1420,(R u120 Z2040 120),Z2712⟩,⟨⟨Z845,Z4014,Z845,Z845⟩,Z1547,Z2289,Z2849⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2268766 ok2268766)
