import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2209013 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 208915598770236) (lf 155653) (lf 155653)) (node (lf 6644129827) (lf 3408255) (lf 6644129827) (lf 6644129827)) (lf 4228341807) (lf 136903762043081)) (node (node (lf 9961593105864873607174) (lf 3277077) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 32438747488291) (lf 15436144742) (lf 32438747488291) (lf 32438747488291)) (lf 55530505183301) (lf 1144036915530023070)) (node (node (lf 47830836371475) (lf 3391803) (lf 47830836371475) (lf 47830836371475)) (node (lf 3288719405) (lf 116560447045686) (lf 3288719405) (lf 3288719405)) (lf 119311039013001) (lf 8121032807)) (node (node (lf 981886983952621714) (lf 3490139) (lf 981886983952621714) (lf 981886983952621714)) (lf 12416639157) (lf 14966972619) (lf 1067481769849749676))) (node (node (node (lf 1089541) (lf 17114587327) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 12080685108) (lf 99517413499043) (lf 99517413499043)) (lf 105015911309471) (lf 190221619118106)) (node (node (lf 1187977) (lf 3277083) (lf 1187977) (lf 1187977)) (node (lf 837765199746654370) (lf 12483436602) (lf 837765199746654370) (lf 837765199746654370)) (lf 8412670172895966150788) (lf 7181459491)) (node (node (lf 7896026202252887867526) (lf 3522881) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33538661834789) (lf 136351925076026) (lf 33538661834789) (lf 33538661834789)) (lf 120410416455883) (lf 15638241481)) (node (node (lf 12684861589) (lf 3539301) (lf 12684861589) (lf 12684861589)) (lf 34638576115755) (lf 114912858317001) (lf 69826438291535))) (node (node (node (lf 1368199) (lf 3293443) (lf 1368199) (lf 1368199)) (node (lf 11745419427) (lf 15436128358) (lf 11745419427) (lf 11745419427)) (lf 4228259873) (lf 139103053717661)) (node (node (lf 1237139) (lf 3227943) (lf 1237139) (lf 1237139)) (node (lf 12684992683) (lf 16644186232) (lf 12684992683) (lf 12684992683)) (lf 127007083520195) (lf 130307766132901)) (node (node (lf 101715094462601) (lf 3293511) (lf 101715094462601) (lf 101715094462601)) (node (lf 846777897163456660) (lf 128657088397396) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436448837) (lf 130307900137643)) (node (node (lf 10805829787) (lf 3342703) (lf 10805829787) (lf 10805829787)) (lf 103366643761306) (lf 22817710148) (lf 7449976913))) (node (node (node (lf 1286289) (lf 3195149) (lf 1286289) (lf 1286289)) (node (lf 15637733513) (lf 12080701492) (lf 15637733513) (lf 15637733513)) (lf 6644392003) (lf 52232909938767)) (node (node (lf 117110136283283) (lf 3277107) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468971) (lf 138548666662936) (lf 7449468971) (lf 7449468971)) (lf 12101532530700077023300) (lf 13208364209916567371814)) (node (node (lf 50031738707987) (lf 3440975) (lf 50031738707987) (lf 50031738707987)) (node (lf 104465954168982) (lf 139652607492186) (lf 104465954168982) (lf 104465954168982)) (lf 5436465227) (lf 7315693645)) (node (node (lf 2214830105) (lf 3424633) (lf 2214830105) (lf 2214830105)) (lf 68723570810909) (lf 1540282755446259734) (lf 2039929)))) (node (node (node (node (lf 548899) (lf 16980353213) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 3539327) (lf 11476983971) (lf 11476983971)) (lf 4228309023) (lf 119311307448473)) (node (node (lf 1302663) (lf 3227927) (lf 1302663) (lf 1302663)) (node (lf 10994520702001000833058) (lf 16644104312) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97926681079912863791333380) (lf 23623090208)) (node (node (lf 84023517438318590189256710) (lf 3178813) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691421747) (lf 126456051843126) (lf 3691421747) (lf 3691421747)) (lf 8560226109437932765320) (lf 7047258185)) (node (node (lf 4093878299) (lf 3408225) (lf 4093878299) (lf 4093878299)) (lf 16711622839) (lf 16040845519) (lf 7449960551))) (node (node (node (lf 565253) (lf 17047716088) (lf 565253) (lf 565253)) (node (lf 15369347237) (lf 12483338298) (lf 15369347237) (lf 15369347237)) (lf 140200551833775) (lf 122610379350171)) (node (node (lf 1204243) (lf 3359007) (lf 1204243) (lf 1204243)) (node (lf 3288703019) (lf 14228267092) (lf 3288703019) (lf 3288703019)) (lf 56629748359235) (lf 59930162520133)) (node (node (lf 18143619768341) (lf 3457347) (lf 18143619768341) (lf 18143619768341)) (node (lf 33538661720085) (lf 117661166649416) (lf 33538661720085) (lf 33538661720085)) (lf 129207314784459) (lf 61030211084387)) (node (node (lf 1302559) (lf 3457383) (lf 1302559) (lf 1302559)) (lf 11584834534455804051498) (lf 114912656949392) (lf 131407411994831))) (node (node (node (lf 9740205138888510980100) (lf 3416479) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15503581351) (lf 16644087928) (lf 15503581351) (lf 15503581351)) (lf 3825606689) (lf 1135028616763637916)) (node (node (lf 46730922074131) (lf 3195179) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906250925) (lf 17046839422) (lf 15906250925) (lf 15906250925)) (lf 127007486173379) (lf 127558718357668)) (node (node (lf 6789122479188201341064) (lf 3424585) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 31339772698647) (lf 119861129461846) (lf 31339772698647) (lf 31339772698647)) (lf 14027432139) (lf 1071986469458493610)) (node (node (lf 10671579287) (lf 3457393) (lf 10671579287) (lf 10671579287)) (lf 4094124077) (lf 14832836821) (lf 7449747505))) (node (node (node (lf 1417349) (lf 3326221) (lf 1417349) (lf 1417349)) (node (lf 828759099600830600) (lf 12483354682) (lf 828759099600830600) (lf 828759099600830600)) (lf 1614019) (lf 69825364451359)) (node (node (lf 117110136348821) (lf 3473717) (lf 117110136348821) (lf 117110136348821)) (node (lf 91277957943850287122169894) (lf 109963242962996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 12101532530700077006856) (lf 13208364209366475784230)) (node (node (lf 10404369013426501148690) (lf 3473749) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1515577) (lf 138553766936676) (lf 1515577) (lf 1515577)) (lf 5302214727) (lf 68726792429645)) (node (node (lf 88521290514576) (lf 3539321) (lf 88521290514576) (lf 88521290514576)) (lf 139100906021045) (lf 1540282755446259734) (lf 206716307046456)))) (node (node (node (node (lf 1597573) (lf 210015244632158) (lf 1597573) (lf 1597573)) (node (lf 55528357404707) (lf 1106053) (lf 55528357404707) (lf 55528357404707)) (lf 34638576148527) (lf 977398781112287384)) (node (node (lf 1695903) (lf 3408153) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 17046757502) (lf 129204361732267) (lf 129204361732267)) (lf 125908377182403) (lf 6913040483)) (node (node (lf 100615985504407) (lf 3277119) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959873587) (lf 139650191573046) (lf 3959873587) (lf 3959873587)) (lf 1663051) (lf 136904835916005)) (node (node (lf 10478020867438799962132) (lf 3514795) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 136901614280857) (lf 5436465229) (lf 8523735143))) (node (node (node (lf 1613957) (lf 3162371) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 14228168788) (lf 1368103) (lf 1368103)) (lf 1144019321196298398) (lf 14967070923)) (node (node (lf 1812127763) (lf 3522851) (lf 1812127763) (lf 1812127763)) (node (lf 4094042157) (lf 14630920282) (lf 4094042157) (lf 4094042157)) (lf 47834057990211) (lf 57731139018789)) (node (node (lf 18143619751945) (lf 3227973) (lf 18143619751945) (lf 18143619751945)) (node (lf 11363464594523139899412) (lf 128656283091016) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 981897982156300482) (lf 13355938164705535475786)) (node (node (lf 6375612447) (lf 3359083) (lf 6375612447) (lf 6375612447)) (lf 11584834533905444192282) (lf 1745043) (lf 140203773452495))) (node (node (node (lf 368657) (lf 3547567) (lf 368657) (lf 368657)) (node (lf 127005875298467) (lf 17046741118) (lf 127005875298467) (lf 127005875298467)) (lf 1441185969377509408) (lf 6376087631)) (node (node (lf 46731190542357) (lf 3391789) (lf 46731190542357) (lf 46731190542357)) (node (lf 8707709976289488486564) (lf 109961363914776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8486430125394151096454) (lf 57731273482311)) (node (node (lf 7969822190145161576584) (lf 3195211) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 34638307581975) (lf 136353804124246) (lf 34638307581975) (lf 34638307581975)) (lf 14027432133) (lf 7315742821)) (node (node (lf 14966579351) (lf 3391859) (lf 14966579351) (lf 14966579351)) (lf 68723570860085) (lf 14832803989) (lf 7047094321))) (node (node (node (lf 1679533) (lf 3260687) (lf 1679533) (lf 1679533)) (node (lf 1044936280432230536) (lf 14228185172) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 1613893) (lf 140202699612375)) (node (node (lf 7822230220957683957892) (lf 3408183) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040468655) (lf 125356405981236) (lf 16040468655) (lf 16040468655)) (lf 114912455614601) (lf 130857454854310)) (node (node (lf 120409073885339) (lf 3408215) (lf 120409073885339) (lf 120409073885339)) (node (lf 3825655833) (lf 138553901154406) (lf 3825655833) (lf 3825655833)) (lf 7449731143) (lf 130307900350669)) (node (node (lf 2617548835) (lf 3391869) (lf 2617548835) (lf 2617548835)) (lf 139100905971869) (lf 14967038151) (lf 16711884985)))) (node (node (node (node (lf 1335443) (lf 1720444884026638398) (lf 1335443) (lf 1335443)) (node (lf 10773348923200854310916) (lf 1187973) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 69823216705567) (lf 52232909840411)) (node (node (lf 139273) (lf 3522841) (lf 139273) (lf 139273)) (node (lf 102816082649251) (lf 12080783412) (lf 102816082649251) (lf 102816082649251)) (lf 125908377247941) (lf 7181492323)) (node (node (lf 118209782145171) (lf 3408193) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959840787) (lf 119859250413626) (lf 3959840787) (lf 3959840787)) (lf 58829979607107) (lf 16712016103)) (node (node (lf 14832345243) (lf 3391845) (lf 14832345243) (lf 14832345243)) (lf 34638710399027) (lf 5436448841) (lf 8523735087))) (node (node (node (lf 319495) (lf 3227907) (lf 319495) (lf 319495)) (node (lf 56628540203047) (lf 14630821978) (lf 56628540203047) (lf 56628540203047)) (lf 4228358193) (lf 139103053766869)) (node (node (lf 10134659219) (lf 3309861) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 15436226662) (lf 7315365933) (lf 7315365933)) (lf 98530627489893313900199942) (lf 13134550210374361710628)) (node (node (lf 10330428900450345582600) (lf 3162439) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 103366442524836) (lf 117661971955796) (lf 103366442524836) (lf 103366442524836)) (lf 1679437) (lf 13355929156955920744490)) (node (node (lf 4228112407) (lf 3506539) (lf 4228112407) (lf 4228112407)) (lf 105015911211163) (lf 1794243) (lf 1076488969238724782))) (node (node (node (lf 368669) (lf 3227913) (lf 368669) (lf 368669)) (node (lf 11208532105) (lf 1187975) (lf 11208532105) (lf 11208532105)) (lf 5033730115) (lf 8523604055)) (node (node (lf 83418980732527781374738436) (lf 3408175) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228259887) (lf 125354526933016) (lf 4228259887) (lf 4228259887)) (lf 44535120453701) (lf 61029808365607)) (node (node (lf 32437673631771) (lf 3375437) (lf 32437673631771) (lf 32437673631771)) (node (lf 11437260579666835849238) (lf 126458467762266) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 15906480325) (lf 68726792478821)) (node (node (lf 2214846493) (lf 3539315) (lf 2214846493) (lf 2214846493)) (lf 4094074909) (lf 990910679573102740) (lf 1657385142991847472))) (node (node (node (lf 647185) (lf 3522835) (lf 647185) (lf 647185)) (node (lf 58827026571307) (lf 14630838362) (lf 58827026571307) (lf 58827026571307)) (lf 46734412128323) (lf 140202699579551)) (node (node (lf 30238650343447) (lf 3522871) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226791) (lf 138550545711156) (lf 12819226791) (lf 12819226791)) (lf 114912455598217) (lf 1908841)) (node (node (lf 120409073868947) (lf 3539287) (lf 120409073868947) (lf 120409073868947)) (node (lf 8120639541) (lf 139653681234026) (lf 8120639541) (lf 8120639541)) (lf 14027448519) (lf 139104127590605)) (node (node (lf 2886000675) (lf 3506557) (lf 2886000675) (lf 2886000675)) (lf 1135011022429847708) (lf 999917878962077846) (lf 25502392428))))) (node (node (node (node (node (lf 286725) (lf 208915598770236) (lf 286725) (lf 286725)) (node (lf 87650737709102135901454371) (lf 3441023) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228341791) (lf 119311441666201)) (node (node (lf 1302673) (lf 3326229) (lf 1302673) (lf 1302673)) (node (lf 58827026554915) (lf 15704342535) (lf 58827026554915) (lf 58827026554915)) (lf 55531042054213) (lf 1144036915261587614)) (node (node (lf 47832446984211) (lf 3440955) (lf 47832446984211) (lf 47832446984211)) (node (lf 401455) (lf 117659958689846) (lf 401455) (lf 401455)) (lf 128107132035209) (lf 7047274569)) (node (node (lf 1286173) (lf 3318163) (lf 1286173) (lf 1286173)) (lf 101717107974297) (lf 16040714443) (lf 1135037413930401964))) (node (node (node (lf 73733) (lf 140203773386943) (lf 73733) (lf 73733)) (node (lf 125905692565667) (lf 12214255621) (lf 125905692565667) (lf 125905692565667)) (lf 140200551866551) (lf 1558297154224209946)) (node (node (lf 1319057) (lf 3440925) (lf 1319057) (lf 1319057)) (node (lf 1053937981860438178) (lf 13422362641) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8412670172896167501956) (lf 106993846205060452603936802)) (node (node (lf 7896026205551489900678) (lf 3547567) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 33538661834773) (lf 138550948364346) (lf 33538661834773) (lf 33538661834773)) (lf 129206509478091) (lf 16712016073)) (node (node (lf 14832345237) (lf 3359079) (lf 14832345237) (lf 14832345237)) (lf 34638576115739) (lf 941365585509941392) (lf 69826438291503))) (node (node (node (lf 1630343) (lf 3318163) (lf 1630343) (lf 1630343)) (node (lf 12282290339) (lf 15704342533) (lf 12282290339) (lf 12282290339)) (lf 4094107697) (lf 1135028616763703500)) (node (node (lf 1269907) (lf 3260711) (lf 1269907) (lf 1269907)) (node (lf 15906218155) (lf 16912449553) (lf 15906218155) (lf 15906218155)) (lf 118211393167559) (lf 128108474179749)) (node (node (lf 119307280507017) (lf 3342663) (lf 119307280507017) (lf 119307280507017)) (node (lf 1499191) (lf 136353669906516) (lf 1499191) (lf 1499191)) (lf 7315529805) (lf 131407411765419)) (node (node (lf 10805829783) (lf 3375473) (lf 10805829783) (lf 10805829783)) (lf 104466155389082) (lf 22817710100) (lf 7449976881))) (node (node (node (lf 1417361) (lf 3244301) (lf 1417361) (lf 1417361)) (node (lf 12416491657) (lf 12214255623) (lf 12416491657) (lf 12416491657)) (lf 11880144576919061954627) (lf 69825364451415)) (node (node (lf 99516339658901) (lf 3375413) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243495) (lf 139648178307096) (lf 4228243495) (lf 4228243495)) (lf 12101424440460528091144) (lf 108202919607636519910162470)) (node (node (lf 10404224882845128286226) (lf 3375445) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 101167352037526) (lf 126459138850916) (lf 101167352037526) (lf 101167352037526)) (lf 5436465223) (lf 7315693613)) (node (node (lf 2214830105) (lf 3449251) (lf 2214830105) (lf 2214830105)) (lf 95509714816837451367415836) (lf 188022797295638) (lf 25233924200)))) (node (node (node (node (lf 9518817198302440767492) (lf 139104127525053) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 93469629776035) (lf 57349) (lf 93469629776035) (lf 93469629776035)) (lf 8523341879) (lf 136903762026649)) (node (node (lf 1433735) (lf 3277079) (lf 1433735) (lf 1433735)) (node (lf 10994736874783114616866) (lf 16912449543) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 117111478853827) (lf 193520355377184)) (node (node (lf 84023517546404981246148614) (lf 3277117) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3959857203) (lf 128655075131446) (lf 3959857203) (lf 3959857203)) (lf 8560262138234951729288) (lf 66527500738633)) (node (node (lf 2214830101) (lf 3440993) (lf 2214830101) (lf 2214830101)) (lf 136901614297241) (lf 8781650092566125297862) (lf 8523735147))) (node (node (node (lf 1122437) (lf 2081020) (lf 1122437) (lf 1122437)) (node (lf 15369412773) (lf 13422362629) (lf 15369412773) (lf 15369412773)) (lf 140200551833759) (lf 14832853195)) (node (node (lf 1543675923) (lf 3408159) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 14362001425) (lf 3020251173) (lf 3020251173)) (lf 47834058006599) (lf 59930162520101)) (node (node (lf 13745439023113) (lf 3490115) (lf 13745439023113) (lf 13745439023113)) (node (lf 11363464596172608782372) (lf 119860189937736) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129206509461699) (lf 59930565173323)) (node (node (lf 2214846491) (lf 3506535) (lf 2214846491) (lf 2214846491)) (lf 11584834534455804051482) (lf 1761493) (lf 131407411994799))) (node (node (node (lf 13490135177) (lf 3449251) (lf 13490135177) (lf 13490135177)) (node (lf 15503646887) (lf 16912449541) (lf 15503646887) (lf 15503646887)) (lf 1441185969646010416) (lf 1135028616360984732)) (node (node (lf 46731190509587) (lf 3244331) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992677) (lf 98966247473176) (lf 12684992677) (lf 12684992677)) (lf 127008023044291) (lf 129757741613220)) (node (node (lf 7969714099905612644488) (lf 3457353) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638307680295) (lf 125358687682646) (lf 34638307680295) (lf 34638307680295)) (lf 13758980293) (lf 129758144315562)) (node (node (lf 12819095707) (lf 3482023) (lf 12819095707) (lf 12819095707)) (lf 4094124061) (lf 14564368581) (lf 7315726417))) (node (node (node (lf 1679493) (lf 3162383) (lf 1679493) (lf 1679493)) (node (lf 1044936280432230564) (lf 13422362631) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 13624729795) (lf 69825364418639)) (node (node (lf 6641530511650192507012) (lf 3506485) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702699) (lf 116560312827956) (lf 11879702699) (lf 11879702699)) (lf 119310502125765) (lf 131407277777095)) (node (node (lf 102815008792731) (lf 3490133) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825655861) (lf 139653278580836) (lf 3825655861) (lf 3825655861)) (lf 6375989323) (lf 68726792429613)) (node (node (lf 88521290481808) (lf 3187075) (lf 88521290481808) (lf 88521290481808)) (lf 139100906021037) (lf 14967054551) (lf 206716307046456)))) (node (node (node (node (lf 1204359) (lf 210015244632126) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 139269) (lf 55528894275619) (lf 55528894275619)) (lf 34638576148511) (lf 1117012018962530456)) (node (node (lf 1695919) (lf 3424537) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 10200743953) (lf 102815948431523) (lf 102815948431523)) (lf 117111747322053) (lf 7181475939)) (node (node (lf 118208171548823) (lf 3309887) (lf 118208171548823) (lf 118208171548823)) (node (lf 3691405347) (lf 109963645616186) (lf 3691405347) (lf 3691405347)) (lf 58829040083011) (lf 128108608659657)) (node (node (lf 10805813403) (lf 3539297) (lf 10805813403) (lf 10805813403)) (lf 16711622809) (lf 5436465225) (lf 7449927759))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 30239724199971) (lf 14362001413) (lf 30239724199971) (lf 30239724199971)) (lf 1144019321196232862) (lf 14967070875)) (node (node (lf 3422740499) (lf 3178789) (lf 3422740499) (lf 3422740499)) (node (lf 7315267629) (lf 15301640209) (lf 7315267629) (lf 7315267629)) (lf 56630151012419) (lf 59930162274341)) (node (node (lf 10330428900450345598996) (lf 3260741) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11363464596172608667668) (lf 136352864600136) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1053955576194228418) (lf 13355938164705535475754)) (node (node (lf 2080595991) (lf 3391851) (lf 2080595991) (lf 2080595991)) (lf 105016045559979) (lf 1794263) (lf 140203773452463))) (node (node (node (lf 630801) (lf 3383707) (lf 630801) (lf 630801)) (node (lf 127005875364007) (lf 139271) (lf 127005875364007) (lf 127005875364007)) (lf 1441184869865881632) (lf 8523604059)) (node (node (lf 46732801155093) (lf 3440941) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 116558433779736) (lf 1433647) (lf 1433647)) (lf 8486466154191170060422) (lf 57731273482279)) (node (node (lf 7969822190145161560200) (lf 3244363) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11437260579666835947558) (lf 138552827412566) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14832771277) (lf 8389501035)) (node (node (lf 14966841503) (lf 3424627) (lf 14966841503) (lf 14966841503)) (lf 68723570860077) (lf 14295802005) (lf 1657385143260479568))) (node (node (node (lf 918828892453732484) (lf 3293455) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1044936280432214152) (lf 14362001415) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 42336097181763) (lf 140202699612367)) (node (node (lf 1237015) (lf 3424567) (lf 1237015) (lf 1237015)) (node (lf 11745452199) (lf 126455917625396) (lf 11745452199) (lf 11745452199)) (lf 128107668906183) (lf 127558852591782)) (node (node (lf 102815008776339) (lf 3424599) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639543) (lf 139653412798566) (lf 8120639543) (lf 8120639543)) (lf 7449862223) (lf 130307900350637)) (node (node (lf 2885984291) (lf 3416479) (lf 2885984291) (lf 2885984291)) (lf 851282596235411612) (lf 14967038103) (lf 136904835801273)))) (node (node (node (node (lf 1597587) (lf 1720444884026638398) (lf 1597587) (lf 1597587)) (node (lf 11611185315) (lf 10200743941) (lf 11611185315) (lf 11611185315)) (lf 69823216672799) (lf 190221820584010)) (node (node (lf 270353) (lf 3162395) (lf 270353) (lf 270353)) (node (lf 129204361715875) (lf 12214255633) (lf 129204361715875) (lf 129204361715875)) (lf 7822338331541218279556) (lf 6913024067)) (node (node (lf 118209782210711) (lf 3440961) (lf 118209782210711) (lf 118209782210711)) (node (lf 92484965266054652776169490) (lf 125356808634426) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 12175256455500821782594) (lf 15638257865)) (node (node (lf 10805813397) (lf 3424613) (lf 10805813397) (lf 10805813397)) (lf 34638710399003) (lf 5436448841) (lf 69826438324327))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (node (lf 10846928735012479320070) (lf 15301640197) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 4228358177) (lf 139103053766861)) (node (node (lf 10403094675) (lf 3326245) (lf 10403094675) (lf 10403094675)) (node (lf 90673421238059478307651620) (lf 15704342545) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 98531217785703672605851654) (lf 13134568224772871192612)) (node (node (lf 84122774184073) (lf 3211591) (lf 84122774184073) (lf 84122774184073)) (node (lf 103366442524820) (lf 119860995244116) (lf 103366442524820) (lf 103366442524820)) (lf 5436448843) (lf 13355938164155175485482)) (node (node (lf 6375596055) (lf 3539307) (lf 6375596055) (lf 6375596055)) (lf 104466222637226) (lf 1794195) (lf 1144045712696787118))) (node (node (node (lf 630813) (lf 3260681) (lf 630813) (lf 630813)) (node (lf 15637733541) (lf 10200743943) (lf 15637733541) (lf 15637733541)) (lf 6644342851) (lf 6376054815)) (node (node (lf 99516071190675) (lf 3440943) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 126454038577176) (lf 7449485359) (lf 7449485359)) (lf 57729259987013) (lf 56631493189671)) (node (node (lf 32437539397651) (lf 3391821) (lf 32437539397651) (lf 32437539397651)) (node (lf 11437260579116744491030) (lf 128657491050586) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 15906611405) (lf 59930565189709)) (node (node (lf 2214846489) (lf 3252619) (lf 2214846489) (lf 2214846489)) (lf 8389107765) (lf 1761367) (lf 1657384043480219696))) (node (node (node (lf 385055) (lf 3178773) (lf 385055) (lf 385055)) (node (lf 32438613270563) (lf 15301640199) (lf 32438613270563) (lf 32438613270563)) (lf 55530505150531) (lf 1144036915530088654)) (node (node (lf 47830836387863) (lf 3178809) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452263) (lf 139650057355316) (lf 16040452263) (lf 16040452263)) (lf 128107668906181) (lf 7047274597)) (node (node (lf 837756402579759250) (lf 3359067) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279119897) (lf 138555109113976) (lf 66524279119897) (lf 66524279119897)) (lf 14966989007) (lf 139104127590573)) (node (node (lf 3422871587) (lf 3539325) (lf 3422871587) (lf 3422871587)) (lf 1135011022027194524) (lf 119311441764553) (lf 208915598770236))))) (node (node (node (node (node (lf 286739) (lf 16980484317) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 3473791) (lf 11208532131) (lf 11208532131)) (lf 8523341883) (lf 136903762043033)) (node (node (lf 1433745) (lf 3162391) (lf 1433745) (lf 1433745)) (node (lf 58827831894059) (lf 15704580202) (lf 58827831894059) (lf 58827831894059)) (lf 55531042086981) (lf 6376005665)) (node (node (lf 47832447049751) (lf 3473723) (lf 47832447049751) (lf 47832447049751)) (node (lf 401453) (lf 119858981978166) (lf 401453) (lf 401453)) (lf 8560262142083443769540) (lf 66527500755017)) (node (node (lf 2214830107) (lf 3342687) (lf 2214830107) (lf 2214830107)) (lf 136901614297269) (lf 14966972615) (lf 1135037413527748780))) (node (node (node (lf 172037) (lf 140203706269886) (lf 172037) (lf 172037)) (node (lf 125906229436579) (lf 12214902838) (lf 125906229436579) (lf 125906229436579)) (lf 140200551866543) (lf 14967087323)) (node (node (lf 1450129) (lf 3490077) (lf 1450129) (lf 1450129)) (node (lf 1053944579064430763) (lf 13422960712) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1630279) (lf 1876069)) (node (node (lf 7896026205551422750854) (lf 3391811) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 29140480991253) (lf 139650460008506) (lf 29140480991253) (lf 29140480991253)) (lf 120410282221763) (lf 1117020816129425608)) (node (node (lf 14832607389) (lf 3408231) (lf 14832607389) (lf 14832607389)) (lf 32439015923739) (lf 114912791199888) (lf 110621361574202983892762670))) (node (node (node (lf 1122313) (lf 3326211) (lf 1122313) (lf 1122313)) (node (lf 15503515811) (lf 15704563818) (lf 15503515811) (lf 15503515811)) (lf 4094107681) (lf 995415378645057692)) (node (node (lf 1220629) (lf 3309863) (lf 1220629) (lf 1220629)) (node (lf 11879686309) (lf 16912621692) (lf 11879686309) (lf 11879686309)) (lf 127007486189767) (lf 129757943210180)) (node (node (lf 119309428007063) (lf 3375433) (lf 119309428007063) (lf 119309428007063)) (node (lf 31339772796967) (lf 138552693194836) (lf 31339772796967) (lf 31339772796967)) (lf 7315497029) (lf 130857723322570)) (node (node (lf 12819112095) (lf 3408241) (lf 12819112095) (lf 12819112095)) (lf 1548349) (lf 186922681532436) (lf 7449944145))) (node (node (node (lf 1679505) (lf 3260685) (lf 1679505) (lf 1679505)) (node (lf 15637880997) (lf 12214919222) (lf 15637880997) (lf 15637880997)) (lf 13356277955) (lf 52232909938719)) (node (node (lf 117108525703317) (lf 3391797) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468967) (lf 100067638165556) (lf 7449468967) (lf 7449468967)) (lf 12101532526851584983048) (lf 13208337187768711561254)) (node (node (lf 10404368998033204142098) (lf 3391829) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 855785096552431766) (lf 128658162139236) (lf 855785096552431766) (lf 855785096552431766)) (lf 6376005711) (lf 8389501005)) (node (node (lf 270365) (lf 3473785) (lf 270365) (lf 270365)) (lf 103916399665325) (lf 188022327394326) (lf 206716307046456)))) (node (node (node (node (lf 1204357) (lf 139104060407996) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 1105925) (lf 1351717) (lf 1351717)) (lf 8523341871) (lf 136903761928345)) (node (node (lf 1695879) (lf 3326231) (lf 1695879) (lf 1695879)) (node (lf 10994736881380318609451) (lf 16912539772) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 125907571876035) (lf 193520355377184)) (node (node (lf 84023517546408279781031942) (lf 3309885) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557187619) (lf 136351656640566) (lf 3557187619) (lf 3557187619)) (lf 8560262142083443769480) (lf 8121032777)) (node (node (lf 4093911069) (lf 3473761) (lf 4093911069) (lf 4093911069)) (lf 12416622745) (lf 1712209) (lf 7449960527))) (node (node (node (lf 1220741) (lf 2081016) (lf 1220741) (lf 1220741)) (node (lf 125906229502117) (lf 13422862408) (lf 125906229502117) (lf 125906229502117)) (lf 860289795624386718) (lf 14832853147)) (node (node (lf 1812111379) (lf 3391779) (lf 1812111379) (lf 1812111379)) (node (lf 7315234859) (lf 14362484822) (lf 7315234859) (lf 7315234859)) (lf 56630151028807) (lf 55531981545509)) (node (node (lf 31337759301653) (lf 3178821) (lf 31337759301653) (lf 31337759301653)) (node (lf 11363464596172608782356) (lf 125357748158536) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129207314800843) (lf 61030076801099)) (node (node (lf 2214846487) (lf 3539303) (lf 2214846487) (lf 2214846487)) (lf 11584834534455803985946) (lf 1794261) (lf 140203773485263))) (node (node (node (lf 7379382255801213173892) (lf 3482023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617059360931) (lf 16912523388) (lf 100617059360931) (lf 100617059360931)) (lf 1441185969646010400) (lf 1826911)) (node (node (lf 46732801122323) (lf 3260715) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218149) (lf 100065759117336) (lf 15906218149) (lf 15906218149)) (lf 127008023109831) (lf 1062977070777794724)) (node (node (lf 7969822190145161576596) (lf 3490121) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638307680279) (lf 126458199326806) (lf 34638307680279) (lf 34638307680279)) (lf 14832738507) (lf 130857655943338)) (node (node (lf 14966579355) (lf 3506545) (lf 14966579355) (lf 14966579355)) (lf 8389107771) (lf 14564368533) (lf 7315726385))) (node (node (node (lf 1417373) (lf 3211535) (lf 1417373) (lf 1417373)) (node (lf 1044931881714614408) (lf 13422878792) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 1630403) (lf 69825364418591)) (node (node (lf 7822122132367603810436) (lf 3522869) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702695) (lf 117659824472116) (lf 11879702695) (lf 11879702695)) (lf 128106595147973) (lf 131407277777063)) (node (node (lf 120407194837147) (lf 3539285) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339772813337) (lf 128658296356966) (lf 31339772813337) (lf 31339772813337)) (lf 7449731147) (lf 110016824868412175078228012)) (node (node (lf 88521156264080) (lf 3219847) (lf 88521156264080) (lf 88521156264080)) (lf 139100906021021) (lf 14564384967) (lf 16712016089)))) (node (node (node (node (lf 1335431) (lf 210015244501054) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 1187845) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705591) (lf 1117012018962432152)) (node (node (lf 927837191354318982) (lf 3473689) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204227498147) (lf 10201735192) (lf 129204227498147) (lf 129204227498147)) (lf 125907840344261) (lf 6778806339)) (node (node (lf 118209782161559) (lf 3350935) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691405331) (lf 116560715481146) (lf 3691405331) (lf 3691405331)) (lf 58829979623499) (lf 15638257893)) (node (node (lf 10537361557) (lf 3309923) (lf 10537361557) (lf 10537361557)) (lf 1116994424628740248) (lf 5436465225) (lf 7449927727))) (node (node (node (lf 73735) (lf 3195139) (lf 73735) (lf 73735)) (node (lf 56628003266595) (lf 14362386518) (lf 56628003266595) (lf 56628003266595)) (lf 1144019320927797406) (lf 14698504347)) (node (node (lf 3422773267) (lf 3195173) (lf 3422773267) (lf 3422773267)) (node (lf 4094009381) (lf 15302008932) (lf 4094009381) (lf 4094009381)) (lf 56630687883331) (lf 13134568226422340206660)) (node (node (lf 10330428896601853558792) (lf 3293509) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103916265447573) (lf 138551887888456) (lf 103916265447573) (lf 103916265447573)) (lf 1053962173263995074) (lf 109411845445267746617638954)) (node (node (lf 4228112411) (lf 3441003) (lf 4228112411) (lf 4228112411)) (lf 105016045559963) (lf 1761475) (lf 1144045712696983758))) (node (node (node (lf 237573) (lf 3178761) (lf 237573) (lf 237573)) (node (lf 8486322024707295297670) (lf 1187847) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1597507) (lf 6376087583)) (node (node (lf 46732801187861) (lf 3457325) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719403) (lf 117657945423896) (lf 3288719403) (lf 3288719403)) (lf 8486466157489704943750) (lf 57731273252903)) (node (node (lf 1269787) (lf 3260747) (lf 1269787) (lf 1269787)) (node (lf 11437260579666835947542) (lf 139652339056726) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 15906513101) (lf 7315742797)) (node (node (lf 8191210140627843104918) (lf 3473779) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860061) (lf 119311307415701) (lf 1657385143260479536))) (node (node (node (lf 253969) (lf 3326223) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 14362402902) (lf 1400875) (lf 1400875)) (lf 46734143692867) (lf 140202699612319)) (node (node (lf 30238247673875) (lf 3473719) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226795) (lf 128654940913716) (lf 12819226795) (lf 12819226795)) (lf 119310502125705) (lf 1071984270166769830)) (node (node (lf 120407194820755) (lf 3473751) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279136281) (lf 136355146301546) (lf 66524279136281) (lf 66524279136281)) (lf 100949364644900102929465414) (lf 139104127639757)) (node (node (lf 3422855203) (lf 3441021) (lf 3422855203) (lf 3422855203)) (lf 1135011022429913260) (lf 14430036119) (lf 136904768684216)))) (node (node (node (node (lf 1597603) (lf 17114718431) (lf 1597603) (lf 1597603)) (node (lf 12148056227) (lf 10201636888) (lf 12148056227) (lf 12148056227)) (lf 96114251522628260181950494) (lf 1558297154224209946)) (node (node (lf 401425) (lf 3195163) (lf 401425) (lf 401425)) (node (lf 129205167055019) (lf 12215001142) (lf 129205167055019) (lf 129205167055019)) (lf 8412634141899923931268) (lf 6913024035)) (node (node (lf 6715326495144419672198) (lf 3473729) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1482805) (lf 126456320278586) (lf 1482805) (lf 1482805)) (lf 12175328513094859710530) (lf 136904835899593)) (node (node (lf 12684894365) (lf 3457381) (lf 12684894365) (lf 12684894365)) (lf 33539064487963) (lf 663629) (lf 61030076833871))) (node (node (node (lf 1122439) (lf 3260675) (lf 1122439) (lf 1122439)) (node (lf 10847144907794593103878) (lf 15301910628) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 4228325425) (lf 139103053766813)) (node (node (lf 1220755) (lf 3162407) (lf 1220755) (lf 1220755)) (node (lf 11879686315) (lf 15704662122) (lf 11879686315) (lf 11879686315)) (lf 98531217821735768159698950) (lf 13134568226422339960868)) (node (node (lf 119307280507029) (lf 3227975) (lf 119307280507029) (lf 119307280507029)) (node (lf 101167217803412) (lf 125358553464916) (lf 101167217803412) (lf 101167217803412)) (lf 5167996997) (lf 131407546245323)) (node (node (lf 6375858207) (lf 3309933) (lf 6375858207) (lf 6375858207)) (lf 104466222637210) (lf 981902380739608722) (lf 1144045712428351662))) (node (node (node (lf 630829) (lf 3326217) (lf 630829) (lf 630829)) (node (lf 12416508041) (lf 10201653272) (lf 12416508041) (lf 12416508041)) (lf 5033746499) (lf 8523604047)) (node (node (lf 117108257235091) (lf 3457327) (lf 117108257235091) (lf 117108257235091)) (node (lf 3154468903) (lf 128653061865496) (lf 3154468903) (lf 3154468903)) (lf 40136939708425) (lf 61029808136231)) (node (node (lf 50031738724379) (lf 3440973) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642742935) (lf 136354072559706) (lf 105015642742935) (lf 105015642742935)) (lf 8707854109071898132676) (lf 59930565189677)) (node (node (lf 2214846489) (lf 3375481) (lf 2214846489) (lf 2214846489)) (lf 8389107757) (lf 52232641372183) (lf 811059))) (node (node (node (lf 647199) (lf 3195157) (lf 647199) (lf 647199)) (node (lf 58826892337187) (lf 15301927012) (lf 58826892337187) (lf 58826892337187)) (lf 55531042021443) (lf 1004422578034032798)) (node (node (lf 47832447000599) (lf 3211577) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040583343) (lf 102266795671606) (lf 16040583343) (lf 16040583343)) (lf 119310502109321) (lf 66527500755045)) (node (node (lf 981871590655615122) (lf 3391835) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120639513) (lf 139654620758136) (lf 8120639513) (lf 8120639513)) (lf 16040730831) (lf 1135037413930598604)) (node (node (lf 6644097059) (lf 3359103) (lf 6644097059) (lf 6644097059)) (lf 1564735) (lf 136903762043093) (lf 25502392380))))) (node (node (node (node (node (lf 548883) (lf 16980484285) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 3506559) (lf 11476967587) (lf 11476967587)) (lf 4228309039) (lf 136903762026697)) (node (node (lf 1695889) (lf 3211543) (lf 1695889) (lf 1695889)) (node (lf 58827831861283) (lf 16643981319) (lf 58827831861283) (lf 58827831861283)) (lf 97926090784102505085681668) (lf 23623090256)) (node (node (lf 84022336846697872777953286) (lf 3522875) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97318457409680) (lf 125356540198966) (lf 97318457409680) (lf 97318457409680)) (lf 7969930299079227113608) (lf 8121032805)) (node (node (lf 1946378261) (lf 3375457) (lf 1946378261) (lf 1946378261)) (lf 12416639129) (lf 16040714439) (lf 1957999))) (node (node (node (lf 303109) (lf 17114833145) (lf 303109) (lf 303109)) (node (lf 12148121765) (lf 12482723845) (lf 12148121765) (lf 12148121765)) (lf 140200551866527) (lf 122610379350219)) (node (node (lf 1712273) (lf 3522845) (lf 1712273) (lf 1712273)) (node (lf 1417261) (lf 14227767313) (lf 1417261) (lf 1417261)) (lf 47833655337027) (lf 57731139264549)) (node (node (lf 1253401) (lf 3424579) (lf 1253401) (lf 1253401)) (node (lf 31339638464533) (lf 116561655005256) (lf 31339638464533) (lf 31339638464533)) (lf 129206375243971) (lf 1925227)) (node (node (lf 8117414157133615939732) (lf 3424615) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 94902964506261946789871642) (lf 114912791167120) (lf 140203773485287))) (node (node (node (lf 9739988966106397196292) (lf 3350935) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282355879) (lf 16643981317) (lf 12282355879) (lf 12282355879)) (lf 4094042145) (lf 1135028616763703452)) (node (node (lf 29138736029715) (lf 3162411) (lf 29138736029715) (lf 29138736029715)) (node (lf 12685025453) (lf 17046683665) (lf 12685025453) (lf 12685025453)) (lf 127008023060679) (lf 129757943210148)) (node (node (lf 119307280490633) (lf 3408201) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339772796951) (lf 139652204838996) (lf 31339772796951) (lf 31339772796951)) (lf 12249124497688531386436) (lf 130857723322538)) (node (node (lf 14966595743) (lf 3441009) (lf 14966595743) (lf 14966595743)) (lf 4094124085) (lf 186922681532436) (lf 7449944113))) (node (node (node (lf 1286277) (lf 3293453) (lf 1286277) (lf 1286277)) (node (lf 15637717129) (lf 12482723847) (lf 15637717129) (lf 15637717129)) (lf 13624713411) (lf 69825364451407)) (node (node (lf 117110136316053) (lf 3424565) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449600047) (lf 102266661453876) (lf 7449600047) (lf 7449600047)) (lf 12101532530700077023240) (lf 13208364209916567142438)) (node (node (lf 10404369013426501156891) (lf 3424597) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 104465886920854) (lf 136354743648356) (lf 104465886920854) (lf 104465886920854)) (lf 7449747535) (lf 8389500973)) (node (node (lf 270361) (lf 3506553) (lf 270361) (lf 270361)) (lf 103916399665309) (lf 1540282755446259734) (lf 25233924152)))) (node (node (node (node (lf 1335429) (lf 2089087) (lf 1335429) (lf 1335429)) (node (lf 29140078338083) (lf 1089543) (lf 29140078338083) (lf 29140078338083)) (lf 8523341855) (lf 1117012018962530504)) (node (node (lf 1433759) (lf 3375385) (lf 1433759) (lf 1433759)) (node (lf 10994736881380184383522) (lf 17046683655) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 125907840311491) (lf 23622975520)) (node (node (lf 100615582834835) (lf 3244351) (lf 100615582834835) (lf 100615582834835)) (node (lf 3557187603) (lf 138550679928886) (lf 3557187603) (lf 3557187603)) (lf 8560262142083443753096) (lf 13282196222757368004680)) (node (node (lf 4093878293) (lf 3490145) (lf 4093878293) (lf 4093878293)) (lf 16711622837) (lf 5436465229) (lf 7449960495))) (node (node (node (lf 1351813) (lf 2064632) (lf 1351813) (lf 1351813)) (node (lf 8412526040113556504708) (lf 14227767301) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1144019321196298414) (lf 121510733373595)) (node (node (lf 3422724115) (lf 3457315) (lf 3422724115) (lf 3422724115)) (node (lf 3288703013) (lf 14630469649) (lf 3288703013) (lf 3288703013)) (lf 56630687899719) (lf 59930430971973)) (node (node (lf 31338296188951) (lf 3195205) (lf 31338296188951) (lf 31338296188951)) (node (lf 11363446580124630417428) (lf 126457259802696) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129207314768067) (lf 58830516477995)) (node (node (lf 4228128799) (lf 3211625) (lf 4228128799) (lf 4228128799)) (lf 11584825526706189451290) (lf 1745091) (lf 140203773485231))) (node (node (node (lf 237585) (lf 3514795) (lf 237585) (lf 237585)) (node (lf 127005338427555) (lf 17046683653) (lf 127005338427555) (lf 127005338427555)) (lf 1441185969645944864) (lf 6376087639)) (node (node (lf 29139004497941) (lf 3309867) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906349229) (lf 102264782405656) (lf 15906349229) (lf 15906349229)) (lf 7896134315035445444742) (lf 1892455)) (node (node (lf 7969822186296669536392) (lf 3162443) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 30239992635415) (lf 128657222615126) (lf 30239992635415) (lf 30239992635415)) (lf 15906480331) (lf 1941613)) (node (node (lf 12819095703) (lf 3359091) (lf 12819095703) (lf 12819095703)) (lf 33539064504349) (lf 14832804037) (lf 7315529777))) (node (node (node (lf 1679517) (lf 3244303) (lf 1679517) (lf 1679517)) (node (lf 1044936279761125512) (lf 14227767303) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 1663171) (lf 105785658223678075989245982)) (node (node (lf 7822230218758660702340) (lf 3359031) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819243183) (lf 119858847760436) (lf 12819243183) (lf 12819243183)) (lf 110514274869385) (lf 130857454854342)) (node (node (lf 102814874558611) (lf 3359063) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524279136309) (lf 136354877866086) (lf 66524279136309) (lf 66524279136309)) (lf 6375989319) (lf 139104127639781)) (node (node (lf 1335331) (lf 3375485) (lf 1335331) (lf 1335331)) (lf 139100905971885) (lf 14564384919) (lf 16712016057)))) (node (node (node (node (lf 1597575) (lf 1720444884026638398) (lf 1597575) (lf 1597575)) (node (lf 10773132750418740527108) (lf 1089553) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 69823216705583) (lf 1794139)) (node (node (lf 1187857) (lf 3490073) (lf 1187857) (lf 1187857)) (node (lf 129205167038635) (lf 12080021521) (lf 129205167038635) (lf 129205167038635)) (lf 125908377215173) (lf 6778806307)) (node (node (lf 100615985488019) (lf 3375425) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959840803) (lf 117660227125306) (lf 3959840803) (lf 3959840803)) (lf 58829979639883) (lf 136904835915977)) (node (node (lf 12684861595) (lf 3375461) (lf 12684861595) (lf 12684861595)) (lf 1531963) (lf 663631) (lf 8523735119))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (node (lf 56628540137507) (lf 14630469637) (lf 56628540137507) (lf 56628540137507)) (lf 4228358201) (lf 999920078253801626)) (node (node (lf 10109040946669330530323) (lf 3227941) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 7315234853) (lf 15435874321) (lf 7315234853) (lf 7315234853)) (lf 56630687948871) (lf 13134568226422340206628)) (node (node (lf 10330428900450345598984) (lf 3342661) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103915996881045) (lf 139651399532616) (lf 103915996881045) (lf 103915996881045)) (lf 1053962173398212802) (lf 13355938164705535279146)) (node (node (lf 6375596059) (lf 3457387) (lf 6375596059) (lf 6375596059)) (lf 103916399583387) (lf 1761427) (lf 1144045712696983726))) (node (node (node (lf 368645) (lf 3211529) (lf 368645) (lf 368645)) (node (lf 12416508069) (lf 1105937) (lf 12416508069) (lf 12416508069)) (lf 4765294659) (lf 6376054863)) (node (node (lf 83417800140907063963435012) (lf 3522861) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719399) (lf 119856968712216) (lf 3288719399) (lf 3288719399)) (lf 1646665) (lf 61029808365639)) (node (node (lf 17044376608787) (lf 3342667) (lf 17044376608787) (lf 17044376608787)) (node (lf 11437233557518980268054) (lf 125358956118106) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14832738501) (lf 7315742765)) (node (node (lf 1318945) (lf 3506547) (lf 1318945) (lf 1318945)) (lf 4094074925) (lf 121510330671253) (lf 1657385143260282928))) (node (node (node (lf 385041) (lf 3391763) (lf 385041) (lf 385041)) (node (lf 32438747504683) (lf 14630469639) (lf 32438747504683) (lf 32438747504683)) (lf 55530236715075) (lf 140202699579599)) (node (node (lf 47830433718291) (lf 3506487) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452267) (lf 136351522422836) (lf 16040452267) (lf 16040452267)) (lf 128107132035269) (lf 130857387475110)) (node (node (lf 120409073901723) (lf 3490135) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825639449) (lf 138554169589866) (lf 3825639449) (lf 3825639449)) (lf 14027448523) (lf 139104127639725)) (node (node (lf 6644080675) (lf 3473789) (lf 6644080675) (lf 6644080675)) (lf 1135011022429913244) (lf 122609976533143) (lf 2072701)))) (node (node (node (node (lf 873787397950718084) (lf 17114718399) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15369281699) (lf 12080021509) (lf 15369281699) (lf 15369281699)) (lf 105015911309487) (lf 190221820583962)) (node (node (lf 663569) (lf 3244315) (lf 663569) (lf 663569)) (node (lf 129205167022243) (lf 12482723857) (lf 129205167022243) (lf 129205167022243)) (lf 8412670170696942895236) (lf 7181459523)) (node (node (lf 7895918115861830975622) (lf 3506497) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339638579221) (lf 128655343566906) (lf 31339638579221) (lf 31339638579221)) (lf 12175328519692063703115) (lf 16712016101)) (node (node (lf 14832378013) (lf 3506533) (lf 14832378013) (lf 14832378013)) (lf 33539064422427) (lf 663625) (lf 61030076833839))) (node (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (node (lf 10847144912193109417990) (lf 15435874309) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 4228325409) (lf 139103053717709)) (node (node (lf 10403111059) (lf 3211559) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 16643981329) (lf 11611234469) (lf 11611234469)) (lf 118210990497987) (lf 130307766132933)) (node (node (lf 119307817394327) (lf 3260743) (lf 119307817394327) (lf 119307817394327)) (node (lf 103366241058964) (lf 126458065109076) (lf 103366241058964) (lf 103366241058964)) (lf 7315497035) (lf 131407546245291)) (node (node (lf 86441664369572614550798358) (lf 3285391) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 855787295844155546) (lf 1744981) (lf 7449976937))) (node (node (node (lf 9887797121271134814212) (lf 3178765) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15637880999) (lf 12080021511) (lf 15637880999) (lf 15637880999)) (lf 6644359235) (lf 8523603999)) (node (node (lf 99516339626131) (lf 3227955) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243499) (lf 136349643374616) (lf 4228243499) (lf 4228243499)) (lf 57729259986953) (lf 13208364209916567371846)) (node (node (lf 50031738740763) (lf 3490125) (lf 50031738740763) (lf 50031738740763)) (node (lf 104465954168998) (lf 138553095848026) (lf 104465954168998) (lf 104465954168998)) (lf 1695823) (lf 8389501029)) (node (node (lf 270367) (lf 3408249) (lf 270367) (lf 270367)) (lf 8389107741) (lf 188022797295686) (lf 24831082546))) (node (node (node (lf 647215) (lf 3227925) (lf 647215) (lf 647215)) (node (lf 58827831877675) (lf 15435874311) (lf 58827831877675) (lf 58827831877675)) (lf 46734412161093) (lf 1144036915530088606)) (node (node (lf 30238650327059) (lf 3359035) (lf 30238650327059) (lf 30238650327059)) (node (lf 1450033) (lf 109963377180726) (lf 1450033) (lf 1450033)) (lf 128106595131529) (lf 57731273498697)) (node (node (lf 981886983818403986) (lf 3440987) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11511308765289750364184) (lf 139654889193596) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 13893198023) (lf 1135037413930598572)) (node (node (lf 3422904355) (lf 3383707) (lf 3422904355) (lf 3422904355)) (lf 4228341815) (lf 119311441764505) (lf 208915598770236))))))
set_option maxRecDepth 524288 in
private def p2209013 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x8c0f38139112233be4248ced92ca171a675c5ab146533a60f381389997311c4cb4cbb947e09445d04c9d8666326e1cd87fc987b317460d400383ce000c65d8a46985b1d3c3fd410d8052009c61e4055892e1b12001c1e7021a03f451180f300060ff46458055143d0e6e5d288e680ab0ff40aa837719aa0f141cd8c9a8007043407e8a2303ce06cc079800300aa293a44dc89b095e30b44d54055993a28545068021104e292c1bb8a1f1846322c1258243048e10ac2118a3f012a289c2af83cd00aa214c4b789a3113631345098a2f0c0e28ac25785df17b6193c51b4a13999631da44ecba512cd015602a8a130002282c48b8987089e0c0c040886d106e22740b28ce78c9e1a22001c0f30366079c08680fd0006288a672c79119c71a4436f489b8df208c412587230e3e28fc5158a3b095e0a3e34886e4800732741bb8a1f1846322c66e824b147e08c450f836900ae284c0018a0b13fa280450188531092212c48b89871202269c147889b089e196418187910d1a165c3e880810dc221b43ee8699106e0ea4464828a986b31dc51749098fee2336407882a91370f1419c822b147620fe348879108871bec370428f93fa214c48b8055142600045058a2702c630d444d889d1142157c4198837107e242443688cd01021e8c1478303089d0a3e502884d11ba27f44298997143e0da402b80550052009c00183c508860f8c19c82e904560a3c51d86990eb21aea64ec025004604e4447889310a6212c4fe891b1939338612586f099bf108c1de4cdd8cb2205264ec155089a114466e8a4f104e292c64e83cd0846289a66ec055142600045058815102619ac33182db193104360868cdb83ce32ea664c4c70ddd32ee1be8025004632ea650c24b18c9043602a81b30002282c6508343021a221c41b889d02c6079c0798a4719920ff41cd8c8b143e0ddc66a4cd99022335e623898699ab009c012802302720ccc669ccc3112133265238055036600045058ca1068604344438837113a05940b18cc91465334617c8094999f259c3478ccd9096262a664c029004a33245278827149616ac1e68a2f0b8e332e4b587fd109e27e2664c029004a16ac5178653102a171c5efcbdf13f9331e6618918998b225c42789e70fcd330e4f988e4998300a401186f9197f167c2744cbd93e6266265dc7e70272279c65cc991112d32de5ce8791189132866508a32996b125c3644cb3898e17e2658c79b0dd132be4778cad93fe245a655c84b13c132a64f5889a994f27844f1891a994b1c8c6264ca194460dc40f380250046328409c4ca3902a15cc4094ca1912221244b28c9f805200942e285ab145d32761e283cd19370ef45134c99810205944368c9793da227264ac75f0df63062649c5df0ae22042648c85313fa2052647c3e9077932361c4836099170e141b04c89879a1ff2643c77b00e532163fe8c8393be32064f989f098ff21244f887fc98fb17f43fa4c7b871231e6125836298ef00a401285c498eb2f044714c7393321b8442489a498c31a446304c718ca62052635cc6b065523b642888ec98d331a44b24c6f90a627f44094c6d865e31ae4728c699092319e4ef87e698cb0e041b14c63909e25aa630c029004e1ae462fc997139f214c4e787de98bb171462dc99d139625a262cc32f18af25ac62ac99111d5314e4a38c5193e62592627c79109d2204c6238944989b0e3c3fa4c4b97d223a2624c81313ba311e4ff89fc988b1b7c621cc1d13b931064f089e3138d30fe25686de987b1a4435c4c3b9296272c4f24c3993b6230261bc85311fd30d650a8a0d0842107c04a4c33861630c60138025065d30be24b850e985b13944a6c84f129930ae25b85df0ae61b7a614c97313c6280a49ec9db1279309e3308c25896e177a5fbcbf711c9308e1c28362984322844df88cc983f0c2c1e8832a983b27fc4d14c1b89061ae260cc6910d6d305e18489fd1406214c42588e3122e23cc196844d02520d5260ac2d50511304e22c853d0a361224608c94f13d624b2607c6c90d8e156424d4c018b0e3002606c7b30b0e0252605c29f0e99302634987510e65301e12287190de5301634987590e61300e4f789b193fe26c2600c2fd01292ffe118820a97fb0d9c1af838b023d2fee23885c097f326645fbc9f313bd2fd6082810317592fce47a8bf1939626a25f7c9c70fa52fb606285c297d7109c33c882497d321344ce4be781fa0d525f2c4830b812f8e5ef896e97c320d40054bdf90a6258a5eec71f0d892f1e0058215178d2f6e2dd85b9003d2f6631d807297af0fb45da4bd58e8e1d34167854f00e52f4e106820a97a321b45e7c05f106e21825e6c7890dc12f2e418800a9793002c5e3c05f10622f164f5885e97871fa41a989dd178327fc4774bbf8e0e1ada5dec96f10a62eee4ee87e2977312942ef4bb793461b7a5dac7770eea01ca5d9c41510252ec63af8baf87b61fea5d6c23704722eae0058081106a27b44364ba990da02025d3c7f9174b212c4fa4ba388ce1d125d0c5b50b6e007a5cfc2450de52e7638087e49737092c3794b998e0e1f925cbc5af0b62039c00f8b95843a0cf25c9c3730fcd2e463f3837316122e3e38087e2971b08ac3644b8b8e022bca5c4cb8304562e125c3c701167d2e161b4833917070dcc1bc8ae497032e045b386fb16dd2e06383870116c5) (ReplayFast.packedGroup 6 0x295404b886d117e24ec040823b097210240828d8586120d526c1c73b0e6614fc28d4d8183be10242284d7f871e09ca6bec0cf065935ee06985c49af3079c3464d77878e11326baca55142a025c1a9835903ea0c5407c8baa9ae7079c09b4d7194aa285404b80f501f22eb26b7c255003a13526b6c78704621b826b5c37906160f1c1954d6997ea2a726b3c71b0ddd359642f805e9ac70f6c1bc8d618ffa357e64187e69abb2e9c4f04d5b93be356642489f11a31355e138824b1539355613983690fcd354e06985c29aa31c2c6a7c4830d6935365cb86b49a97277c3f14d4986f61f9a6a3c2e10511317662e86b4979720cc5e54d45895e177a6a0cd4113cd350e4fc8d4198c6170a69fc0d3065934f62848aa49a77120c35a8c5b0b8134e613f82870c3e186c0ae81610a3214545e44817880a205a4a7c9eb129d0fde233854b09410fd61fb806d07e934de12582709a6b2d9c3848b81098e2cca699c557093534c62ab84a09a5f2d2c37d8b4c9a5b1b2451e4d2b96aa17f45a34bd98c7a2f62694c8011a4f273c4f74d25898a1bba68fc3790fcd2e5e5fc87e2942700045098b971a3d31861218362972f00045098b97145e31dc4b2884913be1f8c630800101e631941258701147d348e5018d2199561f8a4a5c9cb12952e5e0008a13172e347e1bc8a1e989331243f14b9786d2000c50d8a0d00422e5a630c3731445284e0008c611a3e00045098a1f18da288c07985ab14661f9c4ee89df10a621244fe88e51866289c1b083fd084633745274d1f8002284c50f8c6d1446000c1c38a1a9a3b1d3c3624d1b84621bda634cc6918ed3416128836299db129437b4cbb84620d4a64fc41519b9327616d845098e731444ef4c6992d61f9442789e698c328bc6348c769427284c00080031436283401087e713be21244b28c77172e28ba627c04b029d30d632686889427000c1c68a1a9417102c40948fb8dca21361188362887b214c4b785de868f201c3634001989e291c00083470df21c7c38c8723147628fc515810d1332266c424884b138a27d45d88a4b104e293c3c8859f0fb210f4426434786d2000c50d834714661fd4305860d186a28bc51589651092262447d8a4b104e293c2cf8cbb0cb210fc34648fb87b6284a44dcc4713dd0d1e0018a1b021718143fa4001943e313c523800106d231cc3f680f30216288c61187ed1135042e37c83490e3e1c646528a3b147e28ac34884af021a33ac3724001948e313c1b48a1f18e6000c0008a0b068e042c442883311f60dfa1a3c6f9068e1c7c38c8a3b18c228fa639c00314361fd43028d05146530d63058c34989f291c64f8c4f143e000c50d8027004a31cc305860d145e28ac63b8ced193a25ac4248a4b109e262441388eb149e0ccc2cf8cbb0cb210ec3464c7398e6288c68d8c4f143e1fd468e8827149e03cc1b083fd1099347664e8a4a98e7346c6278a1f004e0094184832f11c6239c429884b13fa27d46788a4f104e292c3fa8bb118e5346e0018393143533c632c8d16993f291c0018a1b1466181464f85ab145e33b442489470052008c3fa86f90e4633c2676c029004a33b264ec3db004e009464e4c9f8006286c6278a1f004e00941c58a2306120cbc475884f12d6327a68cc3db0ff9345e20588149a2b12bc689c65919ba344661485de9a1f278c4b94d0d97c6177a685c9ff12dd33062cf8967199a1a1a627cc4f1a0a1fb437c871f0e32329451d8a3f1456043465e8cc09a0b000c50d83910052008c3fa860b0c1a28bc5158c770b3e259442489471312138c2ee86869977182c5178c7717be3372627ca330006286c1c886050fea313c52788270b56292c5178c7712ce212c4fa87f90ebe31ce38f8a3a989f28cc0018a1b072218143fa80f3141a00846398a231916308c1fe87231456313c65d4c738df21c7c38c884d147628fc1a886910f2231cc0864ceb983a265a4cecceb147d213637c871f0e3228ec51f810d0f222674409884d140933ae0868a3a922321c44df891099b71a643808cd5895e1b7a636c027004a0c2463640038006336c52348758052008c3868cbe908f0204423887491ff2064097c4510f921a32001cceb01fa288c00180f319aa04bc47f8d049a07167c34648ff9a06322c611823106d2049c1258a3f07fa23fc5258827149e337462789fd1456214c3038963186923fe1fe87ed142a28340108d0b144e0f345098a2f0c0e013451584af1a1a214c47f89a307561f7438186e49a1b00a40118917128a113c27282ff0dfe09cc1158a3a9a170ff42118a4f0cb2342666e8d0793fa214c4c386889a07340c682c377143d340e1b487f51846226e37c80290046329438c8a2b113628fa680c9a313fe251266acceb01fa03cc66a4cfb8c9e187a66aca2319aa1fc40f38023004a04e4449884b1236223c42989fd06c20ff42268cdd149e209c2118a4b079a289a66ac1e70046009409c88931096246c447885313fa288c67d8a1f19aa0f6c5258827149e196440a8cff87fa323267dcc8b18460e141fe87f5089a0f1412d833899d728cc0798cfb19d5333e66785c699fb25944f98988989f00a4011859f0e06313a67dca0d00420dc41bb8a23143e308c1218ba09983251c6604cf98f42204267bc309065d33c665f8a2a99d733ac6788a2e99eb19343464cf3870a1fd2678c029004a)) (q (ReplayFast.packedGroup 6 0x38a63c888109c4f180471149a7934e212c712ca031021388e3918e2187121fd270fc7110f7938763868e11199a1f8a70dc0a70142131c38b86010a1938663918e178c021fd270ac1e70d11384e069832e9c23167c3434e0f8816345c1a98e0d940623ce4f188f29c17280c704c9e3134d381e5038c630b8138160698d410fd1380e1b98a9c9c030f1c1d5484f9b4a213c4e64dff92ee264447b4dfd92e227cc4e84dfb895e120c6fcc5df17c617026fbc0a301420da41be8151152937d66a087e69be70df40f387e70d12333666689e09a1b34342e14df184560cf26f7c0a30142020c52c811f024a0e0c0a9462580ca018431286449bdb342c4ee4deb810601846f4c0c302f9379e07e85e29bcb14345524de380c2286405e80f09bc3029405083891a6d377e4138ac49bbb1e2c4084ddb8b7605ea6ecc4a50a11375e1fe88149bab0e241b14dd38e0e1a4c3f189df109226646e8c7510d6d373e1e2880c9aaf0294050836906ea355a6e6cb970d6d372e38387eb17f21ada6e4c8271581371e12886f69b8b09443794dc383ce340a6e0c37d0fcd36fe2028c709b7b10146ddc1e7089924861be87e890a321444904db98f361b7a6dbc78b1b6136d65648db18cb220426d5cdb50b85055e55e8693041a055c42489a51aaa2b046d88daa9b6b22744004db383ce2a526d8cd550fe22b026d7c483197d36b618883549b570294050826904e608c437c8719179a2ae25d2cba5133536a61c283389b4f167c3e94da58b3e1f6a6d1c0a501420e241394d5582ae21244ef8d549b431bf43f14d9f895e1b926cec79b0dc1355610680a501421f8c37c8d549b37120435a4d9988ee129c2724d9783ce04ca6cac0fd1b270ffc1aa4d918eb21fe26c5c74f101935d63ac87fa8eb71a4c3ad84850d69351e47789ff111d2e8618887de90870f1419c4157841a029405088431572055c56087190fe209ca472c6010bfa2a942418aa882af055c55e89991065230640383ba912f1e1c37748338d261d4438386b482af210c55c8999041a2af43498a55142a029405080970d621acc0ab8a9d049609b4134871b06d20e041c38aa50fd62a6454a8d51090211dc4ee89e113ce084c10a8aa910a6212c427896f1236225c2d58aad118220dc02f885f106620c400580c70bca137409a48c194aa285404b80f301ee002c418883310be017c0f083d9089a20ee1fe836682af1acc3588471157226643498a55142a1f8c4f0884b138e055c41d88c106d22e845528d5108ee167c55487db0fa617fc472878f152a07c411e80f517c3002c45f883593da20d25d0c0a701421c6c263850891cb0abc35887e313c2212c4e3898b13ba214c47786b30d26295450a80971aa2120423b859f15521f4c2ff878d0f161e3c54a8ac91aea03e41fe808110d620cc42f805f03c63662460c20d014a028452c8a1904d209145d0483b8d621f8c4f3884f112e278442589c71236277442988ef0d662ae44d98999041a1a4c52a8a15014a028441d88c104e61c6c5528d510b3e2aa43ed85ff055e2a541ba83570612351a460ca55142a0da41ab83091532351c1c682b5055e22a654a81e708a520ee35986b11572083452a8a15014a028404b823103e209b4134871b06d22a946a884810b3e2aa43ed87d30bfe0abc16d8a95047a22f4419885f1166017c10b8837819e078c09941578d621f8c4f0884b138e277442988a90d662ae41068a55142a02940508097155a239411881f104da1c6c552848108ee167c3ed87d3055e0b6c3c6823d117a22fc4608833106e20ec42f883510de017c005808103ca040c0ab865b081206fa472caad0d621f8c4ee885312de23bc23887e1041a029405180a11b1603cc07e8a9511ca0da41b7827302922a6438d80e70c1d2396556820d08e21acc35887e313ba214c477896f1b1603f454a8103020a03cc4f0884b138e262c48d87e1136623943498a55142a025c6c8835307fa364c1c68a99042608542058407159236546cb84411b321f4c2cf8597154a0204304886d155220dc23e8be09b331e1c67ac7c919ea20926cbc7d50fb6114c3c6854103ca2f465e880809b2b0ff421c843b0faa1e1c61acc351049364e05280a3014209cc0a4871b018a2a94307859f01ce1f6c54c84390659364652a8a1506120d346a38d8f856a3636157844a9b172ab46c58a950bc6193c5588d8d06d20e341ab83091531363605280a114b22864134824517b5362e55687e1014e028409386150e3614246c4c4a50bc92f1602f8bc51179351e0fa8311062a085c45988331062231c00584590e62351c39c4d87856a0abc2294d7181fa0d5a421cabd0d261d443c488429adf340427048438df626641068a55142a029405080970d6a35bc56087e313ba27844f388531096213c4d189c7112e1b8436f87d30faa08c40f884570a8213642b182af04d2361c1b48a99042e0e341c088b3116a22e454a8a9d106620dc4218d711062215c49a800b0092121c06481349adf11c437d86cf1ade2a942418aa90bfa2ab45dbc4af0b3e1f4c4e189ff176d35be05380a50142021c0428a590c021c8c13682730a120e246b74d8792ca295450a80a50142025c3f189dd13c2214c42588ef1346271c37086df0fa61f5411884570a8213642b1826906d2361c41b883510c224bc005805f090e032c2e14d8785ae) (ReplayFast.packedGroup 6 0x126c4b38973130e171c30685e30d1204a454a4ef790162ae43c88db11ddd36ce55c8abd0f12209c5648659102227f44ff89871d961a24552860d1b652e9e1848be693371ad45d3899a9deb2ae437c870309162a92731c0a7014212942578e629c831bec35a4de5888e1a3a6dac33b15312ff638e850f0a1a123426a480b9096209c6f285c91096286452c8bdb0c5618b44058aa11b6a18e403285b9094216ec7778ef70bb6020c56486591a7a327c40a8a9d07fa09445fe4d3d814e028450189fd13c627fc4b989870bbe38442528d3c90170a7c3a5880b078136d66f28ef70b923bbc50c8a591c822b1431c876f15521b1436384710b82258c4ff89fd1dea1e1c3d38db49deb3bd43784e418b92018403287f71c813b1e3038ec69e071d7c7814f07913a1702782c9e312cd3c0e2418f018b823bfe5d389669dfb27d43fc4ef79dee212a77dc7d31df321244e24ef78e2e2a943888ab51dde172431c8aa9090617044b289f31312209c765cac90cb238426f2c719157a3b2c6f2884a9deb08145ed4de59dde029c050882715921e2c32c8811140627f44f189ff12e6261c2ef8e11094a3792779c7091de61fe2765cecb10953bce5d286b69de3278c4cd4ecb9dde1fb455e8085010e209c56487bb0cb21e2c76586ee9ddf17242d98aac9127278c4494ee79dce2812776c0d31dd7350c68c494993c62522774c9f511e60d5247cc92311f13b9e5f886de9dcb1f844174ee38f921142770c6910ebe353a76fc75f0ff13b763c387d29db7120c2e34e85817e0ef271fc3fd07fe214c550498f8b3e19260f3868e8b93018403286450c922ad42e48ab1014e028c050898f15821c1c2d58aad0c9e38743f18e85154a277454a89ff12de177c2f184a501e638fa76cc4af1c5b177c36f8df797e225d2245c0a701422964043850d0a1e122c26a491d9d8224724c7ceab1bee2ac44138ac90ca620242e4898f1c5a280c4f189731c222a945dc8ed89c5b33746f58e2c931f194c4c4898f13e626444be8a070c3e33740aa8e2c9db3029c0508ed78e46143276ac7190fe93b4e3af87f913ea278c4f087070fc53b460a58a949d9f1c646f7c2450de1192603080651bde1922744c6f90e0a3a22766c7110de13b2e40884a51a213b264f189730bbd3b1e38e8c2e9d8b1be43868e89985e2a92716c3fd080a38b26f7cdef154a172403080650c8a1c846174def9d122b042e48ab100c201946f78644985f029c0508c2e9d131c7c7444ec3940a1f64760c9cb13913a260308065100a3a2275fc7031d7b12bc75dc59f09c13a2674486c49d73209c3dd4eb78e1a3ad63f18eb398e617026f7c5ab1bdd3a262e786449bdf1c34556864f1d121fac68f8def15313ac63278eaf895e3844756ce650bbd3aae2d58aac9d53125c753c7210d893a960438065003a081c298874a9d4708ac62ac7150d9125ae4b58c5506593a8620288129d3f1e4474ec4af1d3734444084e9981fa0dc46f3840b1bfe0d522dec019003a16f26aacabd0ea2355474bc6930d6d3a5638a86c49d270d545fa835290df21bc0404e919aba1f8a747c0fd1d1b12bc2f24e8b81e605222e4c06100ca17243224e8993c2278c743c98b1c2133363868ccd1c213a164f089e313163a0e3278e149d03079c3448ccd999a1faa73fc68f1ceb26444c74e6f8ea61fe2731c507154939062d6864a9c73300c3994849909238e2429c853077a18b46f54c839906200a71cc9f10ff1214e404884b80ca018432586298b5a1922312c08314b219343128e391c8239bc560884b153a18a41c28e531042322c429811f13120384424833b13e239d2314c84b153a3904731806500c601841fd8e7f1542337c31486489cff398c562884b153a39bc56086250c9a32244f8884913121a1c344859f03ce2a9454a86071cf70e2c735c7230fe9212e3128e6f1582398c7208e39155a19340438083104219f43148ac51096214c4c4884913e239aa729c0a301420e443058e5290a7028c05086870d12167c0f38aa5152a181c1c88e5290972b1405380a301422a641ed830906d639ec3fe89ef13e227d44298849109625bc4c488e70d0e1a24196859f03ce03145528a950c0e14340a584a501e6179a73dc3db1cf539f664d832a9cf71c7c38c8723156a2ae4552875f095e200c21e89ee9cf3079c6f38e779cca1a2273ac3c51cc61ff45624e3f9c7e052a739c3d10ff939c607985e29cdf39bc4f8884913be39c468f8a989ce339bc4f8884913be38e4312864d1c3a37cc3f38aa5152a18246f74df780ca01843244def86e60df46fb8a9d152a043c0738dee9cdf398c5628e410c4a021c0328c8915421fe43fe874f0ea60f1455e85ad1cde1d142d785309cdf208c736cdeb077939ae6448aa1077a39a61e287fc9ccf1be43f14e659a16261a731ce390c4a021c04186390cf939865cc8e5f8ebe357272ecc1d13dd396e3ee86e09cb31f4c72bc9fd1cab27fc4e14e5381ce054a728c7e71581393e3c887011c9b348c4084e419c8220aa725c6891c931ff4723cc811311391605180a1022a390e1c581509c83189404380830c721a0271fc5d70a0d38f63c48e3b8d321b7a71cc5ab0c4938de184832a9c6b055430f484f909e263a719c0a301420da41b9837d153a2a5408a85ff02a138c621d86889c5f11c42834e2d877a2a82715c7871021))) (q (q (ReplayFast.packedGroup 6 0x29c2d344d580861352267c043099d134e02184d289a3010c268449f8062127a2d4c0a70b51168e05385a28b4b029c2d240eb805a03aa077c02d01dd03b601680ec81e300b407841eb814607aa0f6c0a303d9013601e804c982b0aa460a4c018086300208ec03f0239047e01f811e824700fc0914121807e0482092c03f0249126e018849a860f029418341e9814607a212ac04104a9128601884a0893b00c424e44a38062128a117c02f045d3d860168f6097fb152c5fe43f780620fda4b7c71f0fe923be07e87e713ba27fc477896f1f6b0d641188d890de93ece10e8227054520c6348869b0d3a002c10c883113d622ca7d8c7dd0626085c35b4faf857a0c1a7d6c1e706ee11327d5c1a50c963ea603883fa9f4f133437b4fa58a5a1d127d1c6f304620d4c70688129f4314b43d487449f3f379c56949e19406278c4f08da09f3b14b42c54f9b99ae1a324dbc9cb136d3e6602581529f2f129437948e793c6239a4d9c9f313653e564f189e10fcd3e4e24a86cc9f231dc43a2854b0d893e3e64187e69f1b07341de4f8b852e0eea435c86b01013e2616182a29c7712bc71d4f8787c21ff27c2c2e705ca0d4a7c1c41b1f03197c40a4f7f819e0f84196486780be260c4334f7d8cc6177a7bdcd21138d3de63a987fa9eef11c42704f75808a0bfc13949c99392272c4c64f73861203f41b683571bfe179a799cf330fa53dc644d8e6e9edf08c407983569edb1a4459e4911922202027b5c857106b20d40054935930624d2498c9db12613da616c82d706a53d9e14e83ba9ecb0f141dd492f93da24ba7b1c75116813d8605d819501e13d7e103822e9ebb012c0a44f5b84120eea7acc2a307753d5e3c38f55894a1bba7a9ce570fa93d46025860d02a13d3e07e8ad29e9b08c41354f4b9852379a7a4c89b0ff527c64f989f10ff53d1e3c388249c9b19647264f45846e1a743704f438ca63d063cd88109e7f0a7c1dd4f3d891a1b1279dc2ff1e7308c41344f3798861f8a72ac7d3134739544d14f358faa3cce3fd8f3199022712797c4950d893cb61e183bb032e2f52795c08110d62152794c74f0fb51dfe3b787468efb1df4038877e927327ac49c4f2784960d7a792c311082a0eaa791c25106cd10c6037806d0f0110be218808f085d32b61b881e71bce1134656896e9e4339645d94de987760f042108de89e3f2fdc1954f1d8c8218fc039426384ca098c2874f1b8cae1a3478cc5630bbd3c5e037807107e53c560e984329e27167c3c487030ea61f4a788c6fd0fca310c3724f0f867a0ce40d080ec9e1b0f3458f4c0f981e00c43644d3b8d2234ea785c3111def0ffc1a949d193a21f7a71fc21f0d8d33460208cd09bfb0c2c1848afc9b6b2a2404a4db38c6e11bc2994d698d221a4c5b64ba1974237f46f3486b93d621aa5fec4670a6526a65ae86071655266636f8ceb0d6925963ef8dfd0bbd212e15a884a90c31c1c56042b590162b0455a82b50e0e202c56085c915723bbc31c8aa90bb6029c0508eb510c211c42418613154a1c6c287486195723bbc2e486391552202c56080a7014602843f18eb513be2774238848313e627fc552899912ca25bc2e180c51352196456488610a0e2f6e0a584a51b6526a65528ab9014e02842ef84a510db1c6c28448618b92202c5608d550f4e217e402862b0e890ad677785c90c722aa42ed880b15822ad452a8097142a1bf43488bfd0c26049c15a8da11d6a277c4f289dd08fa27cc4e589ff12ca26a44b785c30dbe30ac37285e50bbe0b945fa80ab0cb61896040810710e226fc44542b590162b0455a86fd177a3bbc40585c90c72176c554862515822ff43098ab50dfa3ad424280a11b42277c4f989650b8635a456480c513ba27fc47789e113c6262c48d89e5139626a44e48999096a12dc3488a55014a025c50a8e3f0bc6196c15a86e1046221845ed8269041a1adc3b1805f10be27ac435808106061f64342886c97b7295404b8a15070e0e3454e8a99019a2eb2436c2310d221bf452a80a50142025c50a8269041a1adc3b187cf00be217c4f5886b01020b8c228844f06f20f146da4861846202940508a1914b2035454c838d04d208745ed42b5818a36844f089e31316246c4f289cb1392277c4f989990dfa295404b8a150f0e1e54040886d13da218477b868f0f821f2460c820d056a017c0c780d508a62a641b4833c856b0ad42278f0987fa209277bc097142a1a140f2805f0ec60c143ed4e3f818a3bbc25a84b714aa028c0508097142a03cc2ee80ab02921a241b48387071a077c54e8a9906122eb471f83529ad303145608ab51b4227944e589a9096a12dc34886fd14aa028c0508097142a19642f180f302921e441c38d690dc13b5e185832a9d97170462d86b897fb2ad45fe8aa89b6703cc2f24bfd8dfa1b3c2ed80a7014229640438eb508e2120c55285070b7213524b3c42306cd202e4058ab917fa259c77785c9109618e455a8aa91b663ab64138ac89b671bec34880a7014219643c88dfb154a38b42528ed697fb259c777880b1572176c05380a114b2021c5fe8aa5095e36cc5648ecb0cb23ab26d9c8271095259e425882712cd34f637d848318a713844fecc530b8125ce3b186b692cf3bbc405884b0b9218e45548db3010a2864043806515921ef432c88050fda3bdc50189fd1a7a278c4ff84711746) (ReplayFast.packedGroup 6 0x1a1a823c69f124d41161e3832ca0871634343504190d624b281fc20d1ad540f62cc8686a07704541b05039927224b281bc59f166140d62cf901c9ff7280c5038f051a1e3fec46e503399fa1702818c43d13b940be73a8686a05b240c4bf8d39075140ae3c88cd91c2140a624480d7110624da813c83d111540967328e10a04730a4408502190a2282280fc6991db14076388871d165d406e20a8354a0331a643cd8927202f2804408501590f60362809c587099d404638886eea01f1d5c5e7500d81b220f4440500b81e60d82804c1611791401e41a8887020d40162cf84e6a007027c04d868ca003249430f8fef0c353ffe3488693163a1e9c58f4ffd9696193c5ab4ab19562005c009801512b13fee73a85df1fd21a1a7fcc489001624da7f4c45f0ac6170c2e080cd09b215047f44ff78d221a4c59f87a716813fd6348869316b21e9c5ad4ff38616249a7f8c923136234e43994fef8bbe178c7f581b3124e058c1868fed9072227a7f5c6910d2e3f827f4c489125a24e45e5869d09753f9e444886e9fcb29c47f1c92714013f7e34b86950d2200ec2e085c3090603347ef4fe1807615a47efc4bb1fbb002c4a14fdb890a17027ecc691124d3f5e493869116993f56577864f15d93f4e59d864f16713f465a787a716993f3e782897e9f9b325c5d44fcb975221f406b4fc997523f1e494851c9f873f0c7e2c6530cb22d227e1cb550c9e2d827e0c31106a51d2614887489f7f19dc33c80168af715ec2c2850c9f7b0a7c7964fbb8b3a165c5e84fb9969e2d343c487329f6303f42f34faf839a05f27afc4990d95367617b82fb0415355612786f699cb2b6c7898ad0952315ec2d34a8d8d32367253eca7d1513101440a4a858f121cc2540cd690eb21ad253ecd1715f929e64be895d14eb1a4c35a4a71882a2052536cb1d16120c4420a83a894d316243de8a65811e1a0a33fc02f005a0cf233dc67f012219ea530c08d01121a0a52ec1d1023d29660e8812494af1d4c3af8b64949b2b5c07e8b04947304641b04a199ce61fe43af8af094230e6c3fd4a0d80de05ea4ffc04300821bda4f9c74513ae1e124f6cb0d130608241af49eb8c0e278e38b87f493b7181c4ecc71d0fe9275e3a282c30e9927561848fb093a71c1c6aa49d18df6339200fca35003d26fe51889be932b28944ca4991949a26424c1ca4913052606528898092fb29144be497b945a25ea4bbca2112ed258650e896092bf29044af495d947a25724adca2912b5256651c8958812b286404a4955943225524a8ca1712a100f6015803c8067283c0194915804224524e5c02f1ebd0bae1758fae809b00ac02640478132011a024c0990091011e01a8046809300d402440959422025200bc0170129005600a80948027004c04a401f94ea007a4dfca71003d2656532801e93232a3400f49839512007a4c0ca91003d25f6542801e92f729b400f497794c2007a4b0ca5d003d257e540801e92bb29f400f495b94d2007a4acca79003d255652c801e92a3295c00f408b8116007a044c089003d010e021801e8083010400f403d807a007a019c033003d2456506801e811b023400f403f807e007a02fc91500bd002e48a800a9177245445d488d922a223242ec91510b9220e48a88828103260c0404841930621024a0c983128121964df8864908b26fc422483d937e20f249fc9bf12a924ce4df893e925726fc49948c3937e230a42dc9bf10b522be4ed88ae9073276c41c48b793b622da444c9db111121fe4ed887e90b3276c42c492993da2542464c9ed119122d64f688b490fb27b443e48c793d6231a45ec9eb117922164f5888491bb278c46e48d193c62342493c9f313a123664f988d891a727cc46948a593e6229243cc9f310f102de4f980b6924b27cc4be490193e62402491c9ff12f50aee49182ba90ef248c43b419192460642434c92310d1241e49189069133248c44c48d79322235a458c991116121ce4c8887291df26444c048e1932225da231c9cb08c50ba64e582e8914f272c45342039396080a3efc9d90fbd237e4eb87de91bb274c3ef48db93aa1f7a351c9950d4515d64b085748a8f25642a348d992b6151a46bc95f0a8d23564ae854688c724a423148d3924a118a468c92708c522c649584628637238418d48af91be0c6a174c8dd05d122b646c82e89157236c17442bb91ae0aea453c8d50575229646882ba9147234c15d4203915e080a43cc8ad040521de4588202837f22ac0df4191914e0642439c8a5032121c64518190816f21dc05b486990f202da040c87301012196438808080bf21a402f486390c6017a422c86500bd002e422800a90832104005483d907a002a41cc83900150dd61ba88ee982f0db460b4ef38ebe3bca4ccc691133134ee37f8d3a97eb00dc5fa4bad80722eb2770c7031dc138161bd8e049063009c4184f118d223c4241bc377106d336e3c48cda99631a646584f5187263d42636c36f18d930360218c0c821300dc08440d9804a036210bc027042d08660138218820f00dc083423d807208f211dc039047508fe01c823e897300ec25c44bd807612f225dc03b097512260148488982700a460944878052121a023c023008d0126011804881af009406b4fb78e3a385a7afc2bf1ebd3ebe0528fae9c8b18147224d33806234ca6f0c7191bc134c60188d308b4f)) (q (ReplayFast.packedGroup 6 0x483e0f1868ea41b1f9c4c1520b81e648260eb8148a40f178c51a520583ce113448d8cab1b81480e4a6891ea403019c016802b02a6053c08981e8a3ff1a5434b8bcaa3fb1fb48fdc069005600bc8fcc26f04e60bb418351f78e4625ea855c02d005642aa8fac37712c147ce1c98a1ca3e31a5c5e451ef8c0a47b61c987f4a3d7284419651e9895e38f28f3c153029e070c0f451e599ae38428bac71922e9478e0f38d5319fa1a228f0c8271321477e38b84cea3bb209c52851db93f239d432451d987b61a3c7238802a3af27e473a8e14a3ab44a470851d398ae17028e8d0a3042a084c06a91cf890a11f45e451cd8e3e1b228e5c74f0ebe1b2c51e4be39bce2f8c6a951c982921fc40a551c7a23211328e2c1c703d1470e0f48148a383196453e476b8ed646fe1ee88029d2f085474b51bd8ee61dc403951bb81ce0cea8dcc3c5067d37de2f28df70dc9340668084e6a36f12d425b8baaa36b0fbc1f88072a36723e43ef51b18c9a177a8d7c0d312d617128d6c46509a946ae25284af0a162cda8d4c3bd05820f0a8d3c7d3234b31043f251a385ba07e414451a1877a0f0417a8f88a33f08ac3634ee988160c247748baea33b32f44e2519b86aa45e4204886aa3333bc447386b7232f1f741955195870a308c1af80b90842047a8c9c4230775464629e8486a31f317c35a518d84561dcc3b88339067a0684039518b8d2e0c3446e4bc784262f1a8c2c697061a249a77cc75f0d221bec3c8918b10263be436f89a51c1232044e387fb08721f5277cc75f1df246128c4c38506bd461e01d9188a30b1e448c588110ade461c01d8813230a06f437d86910ebe45044238943133615bc22b86590971462e3af88491401461e8c3875f1df146265e7917ca30f1e4437d86910ebe1f4c26c899aa30b1e4437d875f05c60b6441f89a30fa9460e1e8907aa30319dc3d88824a2ff072408e517d8ade45ee0de8ba8a2f30d541718356a2ef129c2f2517584960e241375173818e0c3c19651718e4245be025850a979b1a645e6516d802a005c01f516b805a00c42ec5169813e02642748aa2a2cf034c6a48bf797ee0cb28b2c1f305560a2a74dc79709563a6a8b1c1f70431458638687e2a2bf37b43f34c6f98de27ba8aec0cd107142a60128023000230c48548a1aa2b722644bc51598ebe1f4a8abca031a1e178a8aac9ef1246186a8a9c90713f545460b0815d01b1453e63188dea29b0c0c2254d3f86ee34fa8a5c46b0afe133a8a4cd0f1a89451e4088ddd0f222db28a2c3a920e21f928a1cec10fa5450604f809d0fb1321e3bc8c86a27f11fc270513d8ede00bc01886caa27700ec01b85e4a2731a6449351378d2644d63a886b4a2671fdc4155131a25e44c46b287650ff144c61ea87fca25f0f4c3b387faa25b343c78285e30252170a895cf051a1e39d42e190c30bc544a672387f8a24f0c641d5512583ce1142891c7630fa9448685c8e72a23f12bc270511d8ec21d8c88dc85910c544664288992a1f743ec27051178d0e44560d8868ea22716742a287d2a2231a7c41c510f894e177a886c1e50d11442e0558108a21318344ec439b873639ca883d0af167544161cd832ca20716ac2d68fc29dcf1e842568ee719f1440637c87f4a1ff39cc7238686a1fb027c7dd50fb9a16251283fc37720fd43e60a78151033607a287bc717199143d649d84b893c718344f14e43822a181472150f39246261a878cbb90de521fe43f80d8a1df03542e150ed8b3a1a1a875cb750d262d9a874ca0910a2439e20290e5878e3eb2871c59b0eaa1f4a870c2750751437e1e28d8aa1bb057430f50db924a188a86cc2530ded435e126835ea1ab1bbc5a65005807600d48028a6aa1a71c4c6644c9986160cb41d583a9019a06dc64c50d18ede2032867c37b1a92034c4ef8cc3208935f63b786ca879f0c2c1e78d7ca0ff0c2c83f50cd808e139a865c2750e8d43262c984ab09cd406e188901aa18f0f346dd50c59532004c00b801512ed430e094868894a714744ab805f14a6002a860c1b30162059285fc1bd0cae2ea285ecc9702c942ee00a898298db31b451150b993f239d434450b78156178a85ac79b16dd42ce2c9868ca16300940118003026942be2d98b38a15b125c36650ab822a053a854c8eb197204d2853c0b10bc542966548d64a14703342e150a197e2236a649c66b1925427e2b885dea13b19ac6888cf8a1371a4c57a50998f222bca84bc86b175237d42e0848508fa35940658834a12b120c272509389063ad2848c9291751423e34b86951069423632c85e2a11706ec1aa508988e21b22843d0110996303a842c86b10de20e48398d64a10708241505081907206cc44f8164a0ff0f1c831507d87fe2c4283dc96b0b8541de3f389df18a241da83cc45b124d171e4358d65090a171a83bc86b10de3594839883920eb03346fa507388f21702838ccab12053f9e1aa8f851fce0422837c0cd0b89391654e8a951c8a2ab2836c4830d7930860b28c21051541ae3c58b64a0d31a4c5a750678b3a1a2a832c69f11b9418e0698fad198e0cb2830c2950e8d417e1e3905d83be113282dc30b079e416606a832ca0af005c0098040a0ab1ccc29f873aa0a71dcc36550518ec216743e9504f90fa036264cc2e1193141364838a08912b252c44a4c5981a631646a9504b956e29fc5e8504989b2) (q (ReplayFast.packedGroup 6 0x23c512836b063a01a40338031005a00ac008800f001a00bc0a581d7238a07140e085f9094a328c52888250f0e49b46bb8f8312b60f0c1de85f305461cfc1fd89e50f4e1b2c8ee8bf112be28f45c08ce2a4db17ac6a48a1d022600ac016814b038a019c8e28ca314a220940068011001e07040478a2506d60c7448d8919195632042f98a291ce62644413920c8be701a40338011001e00341e183bd05460fec3d388270be6257a7c1ca2506d60044007800d089a35dc1e2926c9947352450e85eb022616ac518800d0022003c015802d029616cc4ac81d703522894184836b141e008420586531a2e280c5008a0911ce23cc46e892510a241641aa835303fa186c30f8d7708c202c47f681628bd70044007800d0bd616ac4df488b944a102c6a4836b111517ae51285eb14a2102c6a4836b111600340078011144a17ac528840b00ce07a46a48a1d06120dac016802b2509222e2ed8a1d0612285c5078011001e003430289830fce41d44ee8c4717823e0c4098ca31fcd17ae6a48a1d00ce07a42f5888aa50f0ef4939c82707f517ce5ce89828bd700b401585eb0be6052a445d28700ce07a494683c524e64a2c1ec83d71a9228742d58a310bb62894184836b005a00ac008800f001a4a443f3844713ba2f041aa835301e6052c3018a2d11164982949d11b008d222e3f389e71cea27944a589df18a241d4344865511154a462ed8d49143a2894184836b005a00ac3f389df13ca27744f389e918a2252c5e08e7510a20d541a9845101e6077c0a58603145a41d44454933916e0862445ca17141e0084084888711162f3c42d89330b3240f423f9073008e20d427182370ade12f2946ca25250e019c0f48d49143a0c241b58a0f0022003c010800d24020ff4203840923ba49cc412898310121e1c910895f1a5a2e744ef89e519863b045f8832b065a3d14946916b14624164066928f0faa1f6415b90fca51f2e744f38e7513ca2fc450b8a0f004211041828fbb20ee20c4346856f0dbd4a365ce8603145a167c91452019a922874512830906d600b40158011001e0034900835501e6052c30289830fce27a44289288a4030044007800d11f227a4906860507264802945c82714914a26512836b089a077c22585db1a922874184802d00560044007800d01e6052c30286030bfe260c5168a310fce41d44ef89dd0212330c5e0888706560d4c45a82af03e249e48498218a50f019c0f48d49143a289418e80690022003c006899107f649cc94386051306356c5c952879a922874512830906d600b40158011001e0034942d201029603cc8f9898306aa23e44f48b92a3e735248f952218f624882939ca2500d20044007800d07fa0ffc4ad83bb24e62092941cd5912314a0661c823ca4ff0bf421a527d853a10941e1527b86120dac204810506a941661ec9058a2ef283c010835103e245da93cc2ff046200ac01786f904d9329e3f38ca7089919ae33592778956177a93ac1d7029535de1b583ff1aed49ce17b80950f5a0a8a938c78b102549be51285db06120dac008800f001a03cc09281c906aa073c1ff926d877a256a935c6a70fc9070e016802b001a053c0a981c3024945de8bb8834a4bb11f441c4d49801a003c008925d130637cc6a489bf0b5a256432792698b56007a6a4c011001e003492e89831a92499e92b89dea4bf193c6f3525d944a0c241b58011001e003492e899124c6497c4df526387b6034c929525f944a497c2048407001a003c008925d13220f6c0f3836b0c5216ac3038a35145a498c4c5921ea4c703f41848a17141e008447388f31a1e45cc195835722ee07c441a90bf175212ac7d8525f801a003c008925d13220f6c0f38a2506120dac831844d137e246c2d588f317ce28d292eca2506d60034008800f24ba007c2d58a3123ba0c2483183d907ae209c52880d303ce497c07c80f524c64996344865324c1498e512830906d6285c50780211316261c4c98f0511ce23cc6238851065e0d4c651845103e20c0c84252618b6625628eed1dd1449497e0068011001e497400f85ab1462034c0f38a2506120dac099888f17820d548eec40b23b9497651283090022003c006925d137e16b44ac864f1d32477292eca2501fa079c1b580d324b704cc92cc89124af31446a9525587ae461a4b5c0d312d6354a929c32d11ce49464fa8d18a49f1d7c401462980ce01ac314916aa49b1e2c604441b88360d540dd8814a49702b40b15249883603e41aa52478fce37b66f685e4a48b194c40a861f07fa05541de490b908a242a921c69112c931d61aa8c750659490622c851aa47f24f425d523d820a178a696c6f9006200bc3838d2ca307034c8c1523b939e277291cc3c51f1d485e018802b0022003c00686f90e06485a91bc3fd240f1934412505f8806417a7c0c0f3022a481a20cc4191f010636228818d089548d61818f850fb148ce2a085c0a46348bc226818b0b8548be0c785c2a45b08c4034802b005e0b4c11c830714821c6c13650dfa1be112a915c7210d9148a64f38e7513ca3b043ec84410d1d489e1818f850fa93a6e3358e9aa44b0f343fd52238c9e3842910c7b30129487e2cf868e9abb35743f351cb806200bc8e5521d842a0f5c195521b870e287290cc40b06a5485e284897aa42b320490887f8a427273c35685c4a423314449386a90b81) (ReplayFast.packedGroup 6 0x19c016802b001a07a409284350296052417782f90be61fc45168a2503862944205806b094d17ce0358a350386294432c8a250816352450e830906d600ac008800f001a00bc30689830fce09b44ee871b188e2f04685895f10320d4c36e85de894f129c30741c380d6352450e831d005a00ac008800f001a070c4ad888b194617cc213917694b3167c3ec45f3863a0034008800f0386256c4458ca31a922874016802b23924804047916b11f227a40068011001e070c4ad806b144a0dac18e8a59039217cc4125201863a0034008800f0386256c4458ca300d6352450e802d005645de09291c8a2d70c740068011001e070c4ad888b1946352450e802d00564724445806b146a0c74034806724e649ba651c06900ce07a40e281c1250d222e0068011001e28940358a351a9228741b5802d0056260c3f389e71cea328c8bb89bf22d6052c0eb888b0d1145ae651800d0022003c8bb89bf22d6260c512806b146a0dac3f389dd17820c74034806724de20241fd5177801a004400781c3130628940358a3506d61f9c4ee8bc113d2214465185eb245a342c4ef8cc318a20c2450b8a0f0042416490b83570bc6179490090bf0b8603342e0917708fe4954195521780d628d40068011001e070c4ad8983144a0dac3f389dd178227a44288ca30bd648b44f38e751a922874016802b01e6040c1a8814b242e075c34445eb944a352450e830906d6019c016802b06aa03cc2f5814aa45b28946a48a1d06120dac016802b080e3da48bc845101e649d2651c06b1946183c5128011001e00344c1836b0fce27745e0830924da101c9168352a4db28941b5830900d628d4008800f001a260c3f389df1986328c51890590c1e27745e0927b13d221440e1895b00d200ac017926d06aa0d4c08182311b1a4a040f88237065629041e2871b04da0bac1839285884a0eea940c7e713ba342c50b8a0f004241dc32b85df236e49e6258927797c208f26c6c3d71b1a0caa936c06b1946183c26b8a2506d60c2451a8011001e00344c187e7146227745e0927b13ce39d468581c312b6285c50780212402040c1a892170bbe1294936895f24ee46da43bc87707ae0a3293bc011001e00344c187e713be1a74493526d806200ac38d9043a0861422910c2490de9485e1fe87e713ca2fc44ef8c51142e283c0348011001e0034326864f0bba42fc4ac85c1242e290441292210f661e9c0bb82a30785485e5078021242e1a7422d8834a42f3d1c3745201944a0dac184806b146a1f9c4ef8cc320b227745e0927b13d2342c6288a17141e00841ab85e30bca193c85f8657192e21bc0b3893d23ba170422b8bad097547760668868994728940358a350022003c006898306d61f9c4ee8bc124f6342c6a48a1d0612285c5078609145a129c2038ca3000a040c1ab85e30bca195c25790c9a50221ba651c7e713ce39d44ee8d0b13be330c50b8a0f194642fc93b8ba8994716fc43e921f03ca10ec06c832c9117193c42dc5ad12b1129e5128011001e00344c1836b0b46129a2f5c1d703d207140e08f828b470f640f28ca6894f01ac51a8a2506120dac3f389dd17820d5408183530b7e49ec4f38e751a16285c5078011001e008400685a307ae16b44ac864f207a177c5e788630956129c5d482331071168e0358a35144a0c241b587e713ba2f041aa810306a649ec4f4885113ca252c4ef8cc31a92285c507832d0bd6112a0e1ca2500d628d46a48a1d06120dac50b8a0f0022003c00683ff078e070c4df85a30c1618244c18a2d0fce329c4ef89e513ba27a40f281df1986252c5e08851065a3f041aa844b015617ae93c8f6901b221ec440886b10b6011c86445a3801a004400781c3137e168c2f589828b47209c31441c380d6352450e85a3038617ac1c98a488bd70c740348067072e0fcc1e38a2507fe01ac51a8d49143a0dac016802b0fce329c4ee81d7178249bc0a545a38022003c00685a31a3e292444588f1190217aa445cd49143a01ac51a85a31a3e29243068a2d144a0ffc184836b0022003c0068fc106aa040c8f083c7142e283c0108e7313ea27bc4fd8f0511ce237461b88512462170476b81fd075211fc23a82ab1791168e008800f001a277c64085a30bd7209c73989908b4728941b583c713be330c76b806b146a0ffc4ee8bc11f8207c4118927b061241644f488511a1616fc50b8a0f005600440078021001a00bc4c1860f08960bfc1578f6920ee195c13685df0e3612dc4af406b9a922874512836b0022003c0068ca30c0a260c3f389e910a201ac51483ff078e35dc0eb920080d72894008800f001a352450e8ca30c0a260c2f585ab14620dac3f389df18a2180c516808f063a01a4033803100d600bc2d181cb02ee19142e08483147a222c1fd91c5900e1b2a445c069001e0eec15190d1105d168e2f585ab1462328c2d18427111629422d1c5eb011e2894034800f07860ef415183c5238a102c2d18a50a38b352450e8a2506d60c24008800f001a328c30289830fce27a442889dd17823e0c1aa81d72511168e6a48a1d0bd6044c2d58a31144a0dac1848011001e0034651860513061f9c4ef8cc3065a0334195905913d221444ee8bc113ca2fc4760809100d6180c2d18a2d035219e441281d50f0e1e9c0eb895f09a2485c2cf8f8308a63d1491a928e9947352450e85eb0226))))) (q (q (q (ReplayFast.packedGroup 6 0x33bc0188a3d142e00840f0c48509062f3c42b804919d102560698031147a285c01085c5090a120c23e809510aa359402481e1027142ae1eb821506653e062578c9d8c9e177a528c011001e0034934800d0022003c2d68959005601ac1c389610712260c3278df29223244420e4a2d81f619942f14a29993a1b8250ec9dd188e31c2507c11b06cd0f861f080cf06652136687908c8cff1e6c4094095941e0084187830d179500ae01591fa80d31634284406785fe112a017c0f3109900b633185e2805700b4017925514920044007800d0cfe260c37c87eb13ba342c4f28bf100ce28c4018806b145a257c392802b24ea0d7c0188a3d0d2201ac0068231048e1b8441f878714a2209432681d11f02025433b8a5c80570044006800f145a257c4f4885113ca2fc40188a3d00d601a4016802b005e0ff490b826904620d7441f8a51084628a418583c722ce113450e81d71eb928b60358069005600bc939467f801e0034008867f12ee00c451e8067146242ac52891cb143a47d43068a2d0906209c4c883db0b823c144fa924ea39742ac528800f001a004433f897700d6019c5188a4901a6079c8e5836101e6496a8e5c06b07fa108c83f8a28a15742ac50e91fd23e942ae8558a350cb2019c5188011001e003433f91e312ed470e18190fca1570044007800d0cfe25dc0358067146229240188a3d2156258406981e72386262c4498e09026603cc1b18231107e45d452051c38022003400790ab12c2079c008800f001a4992314ce471a31019e008800f001a019c3148a51238625842d58a3503ce19642d689590d1201ac4c589871a1e311c2f1885b01e60ff41b046298022003400780672386258433f897723c21fdc1ed86290c0e28b48e591f783ce27e473a921e90b7198c40a406780220034007898300ce258433f8977149201ac42d87e713d221441b083fd21ca256c211882c90b70034008800f24d203cc007800d002229243f389dd1a16216a033c00f001a004433f8977005a00ac8fa85ff146a347c4ee8d0b00ce0524079885b90b604fe32785e280cf01ac033813f03d207141b051f580ce00b401591e694930044007800d06d229244df91f5130619fc90051f586d20044007800d0cfe25dc8fa91c380ce00b4015860b23cd42ae855806a94930da4008800f001a19fc4bb91f514922944940897123ee470a855c605215547de1b4806b00ce00b4015928924dd470e1b4806b06c203cc08a908d14692926007800d00220da49368a490cfe25dc1bb8a1d22ea257c8e19287251a47da8e1c06b00ce00b4015842b24de0d748e1526f80d200ac017926ea51b00c451e86ff0d2201ac1b0835f01e604541188a35251712bc6fb528986ba05240e281e8a50349b45248369250247ea943c36923f54a060188a3d00220034007917512be1a446288cbd06d21be43918a2d0906306c33f8977064e17128bac06b005600bc8ba527586c201aa939c24b1e4e49be90b8268a4db0da4016802f06f2495619e8a20a45b1eb43398824a42f0bbc183520186f225da89ecd5f175d3a2e0f380d3026500c60188a4900d60e2438f91fa9a5b320448c4c9d84620d9a522ce8b0bc900c6007800d002229144bb837900612916035802d005e14ee1c0833c80630044006800f193a257c016802f0fce277c4f289dd13662fc401883c5067e25dc1ed83d707b20f1c4c8913d148a1a6469687890dc20044006800f12be291434c895b188e480429d81fb139d14ee03583430a7622fc11d520180d601a400782d305c60a8c409919314a114ee50b802111922f3c8d19054806300c4017853b0e9e1b2a734c2e31cd147ce0fd81f106552f165e2823a9cd30b5c2254ca387020d7a29dc7e713ca2fc476089df1366330c008800d001e32744af806b0686285c0158021005e34b47c78991227a29143c48699234e1f5439887330dc20bfc181830503f208c411d8269187214ec1c383811196218c4b08977079e468a64ec031005e3152512cdff0bc9070e18a8926838311d45e4406b8022003c00681c11306327451281c300d62884016802b005e2e4c4ee89e91782214465183c50896113417f81d703ce28741c6814904d203cc1188358993b0034008800f144a0ffc4ad806b144232740e0898313222e4c4ef8c81005a00bc734833ea397472c40151778d1e3ed63e784529f0723cc6878fb49a930ff42264ca380d62884016802f067d3276016802f11170fa419f45eb9072129e23e85c0838701ac51083690cfd07060358a21005a00bc1c7833c80d728940e18a510816070403591f3141221442f5406b80d628d40e18a5122ee28920e0c06b146a070c5288659144a102c6a48a1d06120dac50b8a0f005a00ac0108ca31116347c524860b0c1a28c451681c111e223dc4798c511986238473a891b140648c42f1866b207a363440c80f3020a2f3c0a48ba903ae32720e0ca250612352450e8ca303862944253840b06d6019c016802b06aa03cc0a481d703d207048f98a0910a23e0a8f9ca2500d628d40e18cf114a1222e51281c314a201ac4458a34994701ac51a81c314a228941b58011001e00348f98ca2a2ef23cc8b5ca0319e1129e25381c51a922874015802d039e05240358a35144a070c528836b0022003c00683931947260c3f3888b93ba17ce6238cf0894f01ac0e18d49143a) (ReplayFast.packedGroup 6 0x20341e2844aa5e30d9c12f8360a5df1f8c5fc86b8a5db08c413652eb8c721722974c0a70142125c2844f379e6e336a973c64d1c21380e05180a106d205240878e02a5cb1f8c560499b8ebe266a780c7531e014b8e6858c9c9ba30e3c1384157957a055c6e852e19a5a113296fc1e71a0d4b76391850ea5b71c246a752d984aa09b296bcf13138a3204737519d8b3e120c3e9919d0d694b56241899aa5a739d470852478e063b62762c92711e22f9a429cfe310b51ac69628ac9010e021404185db06864b441c690c506d21ac476283db158a0f1c55083d907ae0f143f289dd178249ec184885325a61d3c92352d390962032429c3c506d2491c3a786c7101a095c429881f0de1491e3f289dd178227947608a55142a489c87e91a70fb61e1c21c8f6f99761bc2762c7e513ba2f044ef8cc30612029405180a114a20cb410680c504da3dbc0a546b1810e021404185db06864b441c690c506120da405180a1248e03cc0a580c50d622aa43838ec515691ac63f389df18a2330c768832f08e21ac410686c915694b4605180a101064b2a923c0a701420da43868aa50a1a129492352cf8e2630ba18dc83d06354b3623886c49da3028c05085c5018a034c76852cb82a6054405c8124a59311c468e87f8a58f12bc21e52c58fc2203c41652c380ca177c73192c188d2128295fc3e907754af63a88730a5770a7c3a552b3867a0ce40d092b2a5730ce495bc3e507ce01ca95ac33d06721b1c36481a10ab24ace16780729383211c4e052b18e3231326a7c7511a9d4abe2dd85b913294ab62ad81a500e515b6492861b0c3e20542b681b5015a061c173886510de2ea44508839211e058c18b8926a55709243784d9b8ed2366a954ca9d002a004c00b8994a54f00a401386bca54b070c1898838a5471aac8cb52a197322fe44194d1b882a2ecc1a987871a354a7e06a910d253b33f42e1493f8a3a24fc450529b8182297294cca95002a005c0098960a4870c24921529786120dac1a952958b3a2882948c35f06c6073c08f40ef817a03ba947c78915e94a36031806108460fca944c33d017a3c3a943c0a5014209b43f98268a5031a9415a837d03ce2e644f488511b9e113293ac30517a149ce22b85dea4df021404180870b5a177c3278ab0a4db021404180870b5a2ac43278e80a36b0f1422951b186d21be43f589df18a2354c54a838724da2a72454c6a506d20c7405280a1115246c455c86910dfa368478889df13ca08c465e8bf104da1b7c10689cb0f0e30643a7874713a546c61b48b9913be277465e8bc11a16274c3d38cc90de233845568231153a0c241a983fd23622092454c369094a22a455c8b9913be32f44e987a70ddd22a605080a7094a142423886a5056a0da405280650d221bf46d089df13ca27a465e8bf110a21ad435c874f041a055c13682310dc21e1c3e18ba30942203430483c51151003600691b4a2db00348b64c87801a321a8dec00d23794636006918ca0af003482b4fbd801a3ef2045c00d011529860068a6081130034044403f801a00fa046c00d0119010600680408087003402149ff801a27fa78ec00d1e393cb60068f2c9e1f00347874bd9801a2f62039c00d00e52f560068bd4976b00345da4bd7801a2f5a936cd1f13ba0c2438d8ab924d31a444e7526590ae012292dc71b157149560d28199077d47468e885c2a437156424e501f8f12407a906c663102148163499201a4761f8a8fec71b0de547ee304814aa3eb152c29851e1870e0522163c2c7060d472e66189df1a3d45ee1be9204a2eb065c0bd4f1f8ebe3062677c2bf054133a60cc817c94a30dbc1848f1f0fc929062b2917a946b00343b7895d146a260c4aa8bb507e229445208b9894931e9c37b4a41801a27745e089e51d82277c65e876f12ba28d44c1870712aa2ed40c1874f0066254448a8c73132a29248d387d520a2165c18183051aca219c52088b913aa466a639c00d008200fc6324a5186d20df419d80e312c129260068a3513061dbc4ae8955176a1d3c0068373173227a442889e71972277c6288cbd0f0e0fc438381830082010c0198951122a1bdc4af8c190f26083419f80c501c603a44b089bf03ce361c3ca813301f2171a520c00d06e62e644f28ec10e0e060c01f803d006624548d387d50b3e0c144bd90fd01f204144b0801f071a038c301814e946b209c51a4a3d871e0cea51ac00d007e0104611899512aa2ed41f887770e9e0224045803d130210d4183838f06760654647827112b61be438c872312be25ec3c8859f1e4128c6336840f1031288632c8686942f121423e8bc6873730ac25a851f116101ae2f2856f0bc500c607d85e3036204ca015c00d008200fc184830b132a259c4ad402181fa04ca008cc730b89003e1cd8c1e801b01ac015921b005601ac0068381144100360068011001e28c45208a49006200824acc1c9023d00864c5800d0022003c01089bf0b5a25642d58e83146907863318ddc812b27d45d74031995645d4906402181a600c451e8a49004242ac66189df01290086524809513be279c65c8020812b0044007800d00d600ac1c4898314921f9a010c0d3006228f450b802118a2330c04a905903c233ba518c00d0022003c035802b070225dc1c48983070e25845288a31006228f45248da113be31444f38cb91986034c855809520b2)) (q (ReplayFast.packedGroup 6 0x2b244878157154a386c5568de1153a03f4413935d158a21244b84dd1814e028403286ef1992130430984a10a1d3246648850e837b055c55281bd049638ba0dec1bd158202140418087153a4d4c6e889dd1a1616ac2d68aad027e2ac26e8c3710fcd212e1848356837b122c5648157154a209c56289eb06d206f40428083010e37841c78a9d218a4d4c5d8830913ea23cc1ab41578d4a212c2458ac900c6019426b87090b3e374456081e70e32378454e8371121e377c5628785266a2af4349933f155216ac55680fd268e1bbc3c387d3138e3bc444981570266031424e5347810e16bc267533f8906266a99ac08700ca1e9c3a286ef08d6133c742c5b30a61377e6e88ac109163ab26e8c59f03ce1c241be87eb1cfe279a0decdd1154a1c240de4be18b564d624e0c69703e21ada0decdd1154a167c0de898b0c911e964e087a4921f122c564875f1bbd159638c86f0837b08c42b286f1037a2a741b88cab17321c64560456589162b240de8a9d06e2374455282310d4a021c3c387a7157a167c34987510fa6271c7788cab25b62e645548ac10e3216ac379933f003a133a0dec1bd268d08fe5f0823a837b021c0428083266a43142458ac906fa3744552870b068608c43678a55012e28540f387eb13be27944f389e919863b044a58cb91cea21449b0836701e620dc74282e3047e22fc4628c39121e1a240de841d010235ac2b9856f0aca361c2709113179d3a162458ac926c2079c093808300c243942268aa1078a0ef4742817d0b66047a9b0c3fd08464394550533586fa08c4632838101e60d7c1fe8b9903ce279c4f48cb910a204cc22690c9818a0f1419d4dd18462374454e8e2f9bc22b0499a848b159237845608b9913be27744f48cbd1a162144717935d01e60d9c1fe8423154243946328a989c5f122c56480a701421bdc3d38abd13a638bc4194dd184620dc48648dd111ee23e447089e917322b0438b935d0de5432611880fd26c137462458ac906e208c405380a121920c2454c8dd115822e644ef89dd197a342c9ae86f70f4e2af44e98e2f25414d7625284c70bca2ab26e8c7171ba14d56238850e9ba302940508dd0a19308c4367917906aa0ff49ae8ac126aa2e644ee8d0b21924d8655691fd898e47f29afc7510fa943260f88a55012e178c035865b21914d762458ac91c361c5c55686f10de61e9c2528abd0bca1a4c9adc92712e14d669378aaca6af342c937535589162b245cc89dd1a16374c55e87a7104a1bdc32684a5098e3ec4556535381fa3aaa9a8c20d1b9912762ec85af09394b16471832a9d17382c40c4c918a1a1194250448b99224b14745879109154d3e15982b908a5150e2a1868ea69b0e1c1b050b38cba42ca9a5c71b19914d2637c8ce08917122c962d2c51581122e6488de109161bec55c53479bc22b02745cde11571393607981151d162a52245c48b15821f8c4ee8c471c994b0e34886e09c9b021404180871c9a4b0a245c48b19220ff41a193491406281c6878e75268e42340798c8ca693021404180871b624b0e55685b325854d1e5568e4503ce4d22961cab11893194c408448ba68e2ae43488c4915824d2c55686591032280c7828d0f1c1235143708231154a2ab455c92c31552181c391848aa5872a9432c8c910d4a021404180870b7e423407992c3184618348628d5315294d2e6248ac119220d0c2ed8e4503ce204c5038e752693021404180870b662ac43298688a68f32446f08c4915814d163ac86931aea1adc1e2820d06714d0e3b18d64a68316ec2dc8954a67f0294050806304da09c41c7822ea67b02940508273040a09c299dc27304e2081411753398ca6345a968c46b09a13246407882d101e029405180a1010a018c043880b19222aa49689339152a0e4c302815326463134652882b0df21c645528ab90f7a1e44348919d0e9e1d4455e8747101a0cdc1f4908304d14ce69688a9d010a020c04393390ca616cc558533986e2079c2058097142a345c5018a0714123bc44798e7510a24434346844d08a216742cb82b10f9e4c743e88863249222dc4ea48ff881625e468788511316280c47f52d1953a2ab432c92d1152a45ae6f38d0f22d54b466488aa9155a2a74205839325a2183455284832672258c2e053398cb2311c68588191a8a177c3c38ab9094a4cde38c86ee99232a7499b8aa50b3e16ac5568c91152a182c1c992d09923196420581e71922261c3465337953a102c05380a1010a020c0438607194a1c8c862850d0fea0dac18484a507262a54755865917ce37fc7d853358e36355a999c0c5065a039c54c533187b60c24196532f85ca2ea2996c6631a894cae04380650b5a16c42d7853118162552994c1b90bc54c9e1ef87fca64b11fc2e0532381460284030815302a202e4078532187161fd298fc37306b14c7652a8097142a49d61819274a6371d9c18287d4a6331d3c3a2466d81f619b42f1509f8ae6427a649cd0b188e324a98bc225067d4c5622b85e4a627280c50093119e0a4c3e64092c9a592170268ec4711a394c362db80ed067d4c2e2b285730fa54c261068c18a60f102c5f3530585421d325cdc71517354c0e37b825f0ddd362e1f48d8aa60311246d252ff9f6a1a3297ec86310b2012297dc33d01723c3a0eec1dd0d114be63e1844ea5ef0df46dd52f58566112a979c74f0f86) (ReplayFast.packedGroup 6 0xad454e80a3115202844728149022a2ab456088610fc6277468580f301060214043813f156216b46a08aa891cb2b04043808501060cdc45488610fc627746858157152a028c0508de311ca16b42d5815115622ab454cc0f3027d23962e68de2866f22a456088610fc6277c6288157152a0cdc19e80c501ce23924e9d0830e8d0cde4e982b5153a055c54a8ac1115221843f189dd1a16028c05080850106021c19b814901e60454556813f1a9e2ac24e9c157152a2b0445488610fc6277c628833b23760314472c5c315510ad64178ac106e622a443087e313ba2f044ef8cbd13a62a844728231056a0d4c94b8d8b153208341f48338856b274c55088a9105e0ff415a8a9907d236bc19c42b5905e102420388e504622b041b988a910c21f8c4ee8bc113ca3b044ef8cc30d4a0ad40ab8a9514aa028c0508097142a0c241ab80f302920314855832d078a0f6421c8fbb1e522032472c9d3154222a456088610fc6277c65e86a5014a02840428083010e09a41068d8b11ca0ff46d790c513963d945284daf915220bc041806107d20874647833b01764d040be4d8b905e1a9415a88610fba0c2435b8d8b153132461f4880c91cb028405288a904d2083413889d3154220bc560837310c21f8c4ee8bc113be330c6288cbd0d4a0ad40ab8a9501460d540798149018a0cbc54c83e901ce23924e9c82f15820dcc45488610fc627745e089df1986314465e86a5056a055c54a80a5014602841ff831106a60d5411880f304e209a40a4820d018a35ac54c80e7066e23964068aa90e9e3b6c60c925b154922a656088610fc627a442889dd1782277c6618157152a029405180a1010a020c043836913a62a846488a9d06220ffc1a98355046203cc1c690c51ad60f1c6bb820d04260cb473481e504da0314055814b1b5e22a44728aa49b5f055c54a86a515520364304887b0e4a22f4367823c9923055c1c38a9493a7055c54a89d3070e2a724e9c157152a274c1c68a989217242c1f149d386d22b0443087e313be330c62889dd0d4a0c244e98aa920b236bc4728aa519221c6c55c8e6d1cc6377a736c69106122b0443087e313be330c82c89dd178227945f88c5102ae2a5452a80a30142025c50a87610ec6377c4318d65018a03340a580f306ae466c11b8793107212ce25986de9923029c05080651921239656089e51296277c6288cbd10c2055c04b8a150906167c27488e5223a011a6d7c309158221843f189df19860da482c89e5129631444ee8157012e28546ef8e630ec21d8c5e78857008e22a46d78aa49153122c564882f158246c445449d386860c241b48ac110c21f8c4ee8bc113ca252c76089df198632f40ab8a9514aa025c73683c514a24ccc74289d30bfe18245568aa524f6167c91a8f6b0d66138427484ab227b3cac0234e85814602840418e8502953dae4f28ec110c2055c54a8609154a167c3e98787265539b6031848b159220bc03286a5056a20343c08e6d103e4caa736c5ad1cd93c7e5d790c49d570a7c3a34e858b6216ac0924e6394aa025c50a80cd1c5e121423e8a1714a237341eb91f09c5f31442e04ddfa4260cba6e8c24306bd372600c80f09b5b0ffc6d64d4f867a08749a048e582ae295450a8d511db61a5c34a81bd808e03347b54157837a2fa44f2815709162b2435288e5104e2e0497248e5837a2fa44fb8edf1589202e862837b2279127605280a1010a1c8c6d192d8837b055c55c86fb1a9e2b143af86910d6a20bc4728087037a055c55c86fb1a9e2b143af8f1f0d221ad441788e5155a202c238820d024e029c0508dd1093a08c46e48da30a122a7455280fd2515372623886910fda1c8c7318aa50dca120c4d58dc91551374609380a501420e3c1398269067a1fb411880bd1cc61b9478789ab1b9323845f048e588e2055c55c8691014e028447285ab15524b5496e8aa49a9f122c5648d4f1b91127635280a501420184032826d250e1c8c552848315521274075c5b101d5353e1be8d4f02ae2ae437d926d1d55353e0428083010e2aa49608157157236846a7878713d221444f38e750d4a0ad418e8dd10e9e20341e281e722ed37460ab8ab90df636844f28bf10d221b7c25292c315523b043f08127014e028460c8d510d6a1f4c3ea89c1154a11c423e8597055e085c28388b30c2624e42ed84b89a9f2aa40ab8ab90fc21a9415a86fb0d22049c05380a100c237446ef8a991a9e38bc60c86b5041a11c4283861313a63a14403930c9d0b0214031808700ca20343a3874507d20a8400e8e849c5f1a9415a8127010a018c3a78751101a2af41f4874715420a849408019040e0ffc78783811539353e0ab8ab90fc21a9415a86fb0d220294050808500c62a943928d4f1aa2306c55e874f041a1d1c40683e9210609b26efd267155137465548157157236844f28bf10df61a440428083010e129437286df04621e2455e8dd11c5e377c960d0c524cf055c55c92671b4138be55c8691010e2a9496893191aa1377e2458ac9010a020c0438065097e16cc2db85f50be214c44aa8c65104a302c2164dd1810e06f623684d482af055c552871b0379355e2db85b512a906f66ef8ac1037a055c552848b1592049c35280a70142355c6e887a7157a2e644ef8cbd13a64d544194ddf82ae2a9438b81bd0d4a029c05080651bbe4b042844ddf8916))) (q (q (ReplayFast.packedGroup 6 0xf1466d8ab90e2a1b1c8cf820d218a347c52889e5153a252c1258f9709c1336e2cf8a4508e2336c5568e518b5638ce52284d700ca399a66dc70d19b5362e38a86c69abf167c5228471012e2ad43a78d5f0d7e2af47288ac10e1a396473687e31c6627946c5894b0f0e1e242708f55157139b604b8ab5148a124426b8087155a133c7364cdb99b612bc6b74e6d8e1a167c79b87e3157227943778ec11db939665608d5f157a025c55a8a450d7e1d3c522806509ae126c232870d0b3e45844f28ec10fa61e1c3c48e589ca3019452284d71cce357c042808700c601943c188270f762af43a7859f148a135c04b8ab5092216ac2e58aad099e39448088ef49ccf11a424d4e638ea6037272cc6ef1571394e9758aa9148a11c475b4d8b8e9e167c8d34d579ef61f4a522c097156a29143648d8b155a025c55a821f1aad378e3028daf87221fd26c5c4d7148a176c6c58ab9012e2ad46f1806300ca1b146af8783010e36bc04b8ab5010a021c75c90109bc7025c55a8a450d8a167c6c58ab909ae2b043868de29ca32b243c58e591b6d391604385b10b5e133c4aa8e03840a1bca6f1cac10e9e176c04387e313ca3b043e987870dde36be23684ce9b17291404b8ab50d8a1d3c6af8abd183f167c38187891caa47a2522c097156a36bc04b8ab50e2a29125ddc46f0a6129165228aad0df2025c55a8ab9183e2eec60e91e9157a1b2c6afc097156a1d3c3b78d8a983f025c55a822b1abe291455686f9157212bc2cf8087010a020c04b8ab5045643143f189e51296139c4ef8cc31e6e2af4132825b0d8208346f18ac9183e2a746f58d6b154137ae211835e983f021c0428083218a1f8c4f38e7513be330c3f08a5106120f141978c1f07b62b1260fc097156a43442e486390d1e307c0988a949bc719643f592c713b9378608a838306c5291604b8ab5148a36be38f8ac0948b1be46908a449b1703745624a458fc220b4522874f0bb63bbc37c8097156a0214041806300c2021c772880d0d960f1410685b31aae37ac1128207218a0fcc52883c3251a2a72522c9c70b3e1be406e87d3158a025c55a87870e2a2ae43c48abd0ede1d1c36582071aad1fce0438085010643144ef8c5113ba342c4f28bf10b7e1f844c5897f1236025c55a80dd158a018c2ed8d530b82170c54a847101aa1fcc5508c1f0ede2af452286c9043e4d041518ab11bd6193c09f861f0c360f0c1e08687036614542b083fd078a4c742254c1f812e2ad436286cb0e4209943079322948b025c55a87210e2a2a9466d8ab88fe7330c18583c7124e0c2c2388097156a0cac10686c90d961dbc55e86990e2a2ae219bc9f5225627e206ec3370ff227d46558e51056a037219bc0dd0ff20da404b8ab5014a02844fa8cab056a2b041158e6704e5037606e8aa9014602840428083010e431419b83690fe60dac5d78377153a27d454a8e451bc23c1468793230c1a170c55c8aa5018a12bc52247f3810e021404190c506f22b0219bceff1dfa307c5508d5d1582021c0428083218a037455488e71a1e362c6a985c30b822a5406284711b5e2ab40438085010643143fb80a30142018c03093410b761fcc19b814901e64234564842307f63d6c1af47f3812e2ad405180a101060e2c54e812507b60c240a5832b0fe6377e10686c89b5f2ab405180a1010a020c0438ab1027e03cc8e44d8b810e021404190c501ba2aa46a98d5d1582037454a86051151307e6ae8ac1010e021404190c501ba2aa41e8880113ea3c144738c1f041a025c55a8d7f8b8211c48e64d5f810e021404183792189122e1e891ea866f018407880a30142020c99183370291037604b8ab501ba2b042d58aad09162ae47638aa5095e021c0428083056a43149378cf99ab225c250ac71f0bd50ad604b8ab50e3e029405088e481bb037404380850106285415a49d38cba33e206ec097156a16bc4e9821f12aa03747018d5e93a7274c1b48d5f9abe021c0428083142a3c7a4e9c0a50142274c1394d4f81ce29561c6833c942b025c55a8a1509162ae47448e90942b025c55a822b142a175419e833f06d248e250ac097156a08ac36489d38df23a42245c5af0916025c55a8715010e16c42d58955099e2e7a472c22b1afd21861e887fa90170f347c745eb8c1647b2245c097156a021404180871d8e4b3c24b8ac10c123a8c15ac80b1529055e2059296812f0ad44fb8ec113ea3bc404b88e509162b244138ac510c21a9403180650f0a17ac0ab8a95014a028404283930fea1be43918719154a2ae42cf8c191e261f4c1068abd0f0e09a499589d2856b021c042808302ae2a5404b88e51ca60ad486248e589162b2404b8827158a21842f58157152a2aa447283910fea1be43918719154a2ae4487c69125a923962458ac9012e209c562886102ae2a54454c3932645218604b8157152a182c3068aa91e062a922f5c90f012d0cde3028124856b122c564882717622b1204bc083010a021c0ab8a951152028c05088e5158221843f189dd1a16052407982b5153a0454556813f15620cdc86289df18a2295404b8a150b5a4d0455481ef1a9e03540668d8b0ec21d8c2f588629b17021c0428083066e43140ab8a951152028c05082b5153a052408a8aad01e62b0443087e313ba342c2f2806b13be314465e8a55012e28547178fdf23a21ada6a7c157152a) (ReplayFast.packedGroup 6 0x3aee2418eba9dd32bac5798ee115d13b7602a801322d93b667638b3e9da31a447204ec795e6354c56d4eb9a51e2bca278c4ef09e2157275bc20d04620bfc1354eb38aee15242d24ead83ae3d42752d0a11c793a5e123835e9b2f034c1bb8d96989f07a40f5819b189d21de1b583090df61a4492187df11b6249c74484b7096a23b45f8897107fe101c20485e310de02040818bf51072233c96182130f1221dc1954e919bce2b82744c9650fbe12dc25a88f91d253a1613a874c9d030dac18480fd01a6079c5f38d47026539b602a8015002e004c4c84e678a1614342a884a09cc70bbc1384e4d839e3002722c20d192938ce02582729c37012c1384de985f601826dccaa115a9018602a80609b47015433c8fbf002a004c9548041007e0d9a668d13b19a1346e1888d1a921f1bfc4874d2586f6459a677c5ab26192e9e1b89306956b1c4455a4a818e4e2a023dbc36d174d1d763ae8e968f6b01540ca80728c8f1ed404987b68c87190c037864699a3429c7f74c9b8fba4a92635c7092339315e3af8f34985f1c2499f4a17804e285a5f0c03b236d2f6e3828ed895931c1479b4ac58616460a560c36b1dd12ad68699086955b28fc8254aa986fa3a02552c69325792a861bb9262953b11747f04a9588c23faa520c6991b71256638191e88fe71a4c96d46b1813e29022fac03b22f9172622c9190856b0bcc84140dd840e33ba053c0bf22fd029628585790a1d028e02a80150026005c4af40a19e062bfa04bcd250109021e05f8958810b01540098017002a27fa041c24b16dd019602a8cd080c3005482b405580ca2a9404b8ab50e42021c0428083056a4314052805506f20ddc5608e63152901560528065154a025c55a80611582015455683891f6d015604b8ab500aa2b140308ac1010e021404182b5218a01945528ec7155202947318a95104e2b24031c65923c50186043808501060ad48628065154a025c55a806115524ba42528d1f13ba342c5f04061810e021404182b5218a037405280a3014217d4031830b0fce2a844ef89dd13ce330c6858cb900c20ccc06280d3152a172455680a723c20214041808701e60514846813f15922ac46f582052681029e0328aa5014e028c0508bdb0a191726043808501060ad48628065154a028c0508e4d0c06052a031c087010a020c15a90c501ba31ac030c6b1014a021c0428083056a43141e38aa100aa2b141e28097156a018c03093410b9237a486882a28d6317d404b821f156917d63f389df18a2025c55a849d97f61b22091c65b26510376052812301ba2b02091c20d1b45037604b8ab500ca2a941068e330d910296043808501060ad48628a9d06d6037456087e713be314424e8aa917f6021c0428083056a431454e836b01ba2b0409187e700ca2a9424e8aa9014a180c5568cab012e2ad4362874f0fe51276043808501060ad48628a9d06d6037456087e713ba342c0328aa5012e2ad497484a517c1029615a80dd072a2a5404380850106431454e836b15821f9c4ef8cc3061202940508e13041a09ca091c0dd1582021c0428083056a431454e836b00ca2a9404b8ab5014e0284287850d185e11c455487e713be314424e84c7155a1ac40918ed0893b037404b8ab500ca2a9461780a70142143c54e8087010a020c15a90c506d62b043f389df1986143418480a5014601848d68e45072a17d40a580c501e20cbc00c820d25b1037615a8065154a025c55a8ec7093a037454a48ff826622a644c896c893b2a7402a8ac5010e021404182b5218a0dac24e88ff1559127604b8ab5153a22a410686c700aa2b14043808501060ad48628065154a3b1c55480a50142386c24e8827100e09b41048ac9086a0eec205907f154122a604b8ab5010e021404182b5218a01945528ec715520c241b588a918b22a52454c2b5012e2ad40328aa51d8e037630688a880ab021c0428083056a431404b8ab501ba0f6c3a786c7041a015454e8c9b1489015606e874f00aa2aa404b8ab50d8e083462b8a95010e021404182b5218a398c6b18ac09cc701945528097156a39661c5910898af021c0428083056a43141ed837701a60ccc62b8d529ca311c43664e45812e2ad40328aa50e420294050808504e24cf412a405580ca2a9404b805515690ad615a836900ca2a9404b8ab5014a0284115872104e538de20a8fc09c6711c424b8aa912ab3acc3f348ff9d5a03f40f3865911fe423215ac2b5012e2ad40328aa5092e16c42d78955044a48aa15ac097156a01945528721056a2b045548097156a1f9c4ef8c510b8211c45c64d5fa59a170266dc019044a3c3a55cc3db148b0dac71b4065812e2ad471980651abe135c4168a450e221b1c2d58e44948b38cc0328ac90b3e29142388ab90e0616ac5568abd8cb212bc270843d1289019652284d700ca399c6af8e511582209c04b8ab519b62af42cf8a4500c601840438065092216b42d8853112aa4aec1fc8e589ca71c7c3634e519abe336c55e8e531572167c52284710e1a38cc7288aad095e13849ab89449cb300740428083010e01942d585ad0b9e174c5568ab10a623a94406833f0c9e4aec56290c521fe2a82729ca4509ae021c03287a717461d1424d85ad0a61336e6af8e63158a209c5608cdb1ca6203266dcd5f1cc62b144138ac10e1a025c55a859f148a11c40428083010e)) (q (ReplayFast.packedGroup 6 0x277c6408cb516a64da4249466787760f04213817c892716b42d885ab0b5e007c9b089df1902124c5a58667196a2d4c9b186cb0932174c9b98b4f0ea63de45d783c526ad4dce14f874725761eb42985363844a34645764cb58b56124c5a5936113ca3b042d885af003e087c2d593630b6216bc00f820b26aa32d49b753718e26025a9b7c6cb0932173c9b6c80d26cb0fb41f58072996b16ac2d885af003e1d3c3b78cb5169e1e241228b4ca6c716ac2d885af003e0a7c103829304122d3c78e8f5f07da20343a79355196a1e1c3c48b4d26b31c543784cb58b561f4c2cf8b290e4232d29aac5ab26a9199e2d5936113ba311c5aa8667169e440c6ee53558df21c349b14faf8a2a2f427afc073190e3d7a333c5ab16aa16b42498b4b26c2277462385b10b5e007c14f866707fa204c3c3879118161d1c5a6877110d2091437b4667803e0a7c1dd83c31e5a0f140cb817d237a024404781c925761ef48fa8f230d961b14581820d044a1be45288aec89274d844ee8c4713ca3b044ef89b3072e16ac2d885af003e07bc2d68b49155629cc352936509262d543838faf0cce2d3c9aa878710260ff41e1819702fa024404781c90f7a3c8c334c40b1605199e34987511bba1e2c39986690cce1f5416a8ba9119230529aacc0b0e8e2f5c167854f0f093ebe2d585ad16aa16c42d7801f07820eec0e583fd02fa204c03787870f161e445a78b4d181621a437b8d5504a210d272fd1031029124e2d58e5f16a64d949b089e517e216c42d7801f0e0e124c3a78751169e1d1c3c387af0f5a3f4400a92c3103e08c41dd83c3257e082c1e281c915da08341b38a511605124e2d5870726ca397c5a9936113ca3b0465585ad14e628cc2d8935507760f0c95f83c507da0fac0aa8aed00e63ebc0be8f1d104a06a43c387d30faa167c1828303165243f424981e510e2031406785d90c122b529aac5ab0e0e4d9472f8b5326c227a442889dd1782279476089df124a330c65e93590b6216bc00f8aab14e628cc1fe8423084e109458180150abe4d541e283ed07d20fac226844b00e62bb4182853906120cb41aa818b035a45fa9aac5ab0b6216bc00f84270d4a16b45a49355078220340aa817d0862207c60585110c41397e72f9360a6d711c42ec53698e9e1fe29b2d36113be32042d585b10b5e007c14f8b4f26ca4d9e6c88b52a6cb16ac2d885af003e0a7c5a7827526c2277c4d98c090b5616c42d7801f053e2d3c349936113ba16b45a489cf05263c749b28b55041209d44ef89b303de2aac5398a330f0e4da45818309062a2bb464893670e9e15cc39c85190f1e19545d55369884637ac4128367070e29729b3c5ab0b6216bc00f820707d20ce41c68df315a94d962d585b10b5e007c14f8b4f26c22774623878b101e440c4085363996a2ca29b0d3590fcd4d763d888250b0a1bda9acc5ab26b20dcc58153598b564d641bc8aeca6b30da42d585b10b5e007c12183632522039c9995357867e2bb297ac2b925e94ab60be807303960fac14983ba80ab015495652b380aa4aca95cc05525714ad602a92b4801b0154006516d80aa45b2643c055190d46f602a91bca31b01548c64fbd80aa3ef200ac0550029004e02a8012802f015400b4f1d80aa3c72796c0551e592f6602a8bd8981b0154606404d80aa0132600c055180101ce02a807297ab01545ea4bb580aa2ed25ebc05517ad4d561e083bb19d3072c6745353a4761f9a9a3c6fd042a306415c832aa683131437a533f80aa01840098017002a010c37a533d8d221bf435a533586060b843eb53338b5e16c419e821d007d4cae0ce91baa6530de45ce532386160de498ed23b17394c36165822ea60f0f0c975c19702f94ba61c3903aa177015400b90ba9b6b015433986751b694b966f48366a5b7015411592b4a5b31f741ab52d58b6e047295bc055256d4b460d283f8a173077c32d90b8a59f01545da8746a58f01541f683eb076a01cc5ec85290c6d393602a83630de6393437852c19e621f4a95ec7f7105d4a9621283bb05ee20927c6c1d31f1943ee87d85e4a51f206470592c29d171e44745883ea51b102c40c4e998cb23a62945c0550026005c51a52878e961d1417b82a0a2470c14891528180aa0054009801712b549be1ff926d86e63a4a933c87d110d498e17a82a0a4b72fc450287911b61492e32c8e9e90d315fc23585308a57007429582a282b72f3c41a80cb02b621a2921c11906cd48e610f8d9ca46b1ecc412522b879a2b9a909c7130de10e761ce861ea3e32bdc1b98ae4a3c31a4c91d51cd8b2e1f4a8e4c217047646de45e88b2a36308dc10b519d87ba4646182844aa307166c24084e0a2ff3594431886b116e2754913517d8a0a14248b3c04b0c2544ae310861b036e492a168c27505a14476188923aa1430e4c7cc50878cea4312841c1df21f9415e13a8732a0970914137481b924e280440d48739b2227dc4db8c09180a27bc4918ec113ea3bc44fc87590d26266c3ad86b70fa61f5423e81f30556165c16a90fd175223244948835182a146c0b080cb21ba0f5434288729fdf226c5444feb95122b9a7f0d1df0de13efe573831115c93eee32786869b270dac6c94f7b8d223dae3af8f659a4e1fe2325c06d0c953cde3af8b1a9e53079c1b881369e3f2b945658ae71dfb0dc41ff90c69deb34645784eef8e12) (q (ReplayFast.packedGroup 6 0x1a6459f53fba7f6024c0488433284a4fec048801d0032508ca14c17b00de509e390849aa84b4fec0498091003a006425083f700de05ec21994238ce618daa10cb6516962d8c59684af1481332e5ba8b6716de2dec33f8ccb150142d6a09942128464bbc85a8b74a8472d943cd8b62a843204c5018ef119561ae43f18b66a7f716b49fd4fd1871e3f42a0fc38f0671507632c8b4aa82f19645a653fba7f61c7ca0b541b895e2d3aa0cd25b12b133966728adca82f4fec00e94158e46127aa09cd6916ca1a645b1541196ea3c045a1540f8cb22d42a06cd231029502e66586b4a7f74fec416540995422b62a03c339067e0e3407654058d264bbaa00cb51169620cc5a753fb8ce65004417871f0b5a007433983f7103e4feaa01cb391e022d3aa00d3ff0a424db29ffc637076a20329fecaff16163c4c58453f9a7f22bda9fdc5ad0942127c2a884ed0b154fe65728af515e20dcc95053f787da01ca9fac36906de0d8c95453f3975a0d4a9f8cef912b94fbe0e781c907854fb60e480bf02494fae3a88693231d4fa625784e1129a237a209c6fd2586310c3f244118822104c5d453b5802a4ed2752c6991d494f9e2418e2ea097087482553e58632273a9f1c7a710494f8638a86eea7bf1e9c66453dd8e2a4f6e10f8c0ea52711c47514d1d9d82252c3e98d1d09c1244e0f281e725251076489841ca107420c22851a5a34a3692804c15d20114e4e2639392a7870fdc28453c181ca201c0d34da3a78619dc410881d1b4617de1298367278217dc6aa53c38b6e4f6c41293c31e4616d40208366a7b710a4215881f274a02142da808ca7b30d7437b53d793ee2eba430c3d110c24f568a983aaa7a7239c45153d1848e0d9a9e7c4290856005a9e6c24706c94f161c393c4a7971c6c9a053c9a0fe2b6a9e3c42b022e0d9a9a0c7b126814f16215811106c94f0e08d938ca783283c1b39243271a4ee401f4a0f8856283a9dfc3db08994ef638a86f2a77724f443153b989961bda9dbc5110c354ed6009801713014ece2c481d305fa00525e9c27517a54ec62db85b513014ebe45b8862a75b046c2158f230b6a16dc04453ab8a5e4a1a9d4d05707754e9e1c08f26a74b094400a87b11f4d4e8e00b8013002a007a9d0c3cb21f94e7e3e88452a73b21ac42a804898ff0f348638c7f12314e6e5fc87f2a73309c413782c5060d4e5e3d68824a72b0e0474b53938e361bd22bcc579099d4e46112833ca71f094c214835ea71b1ec43d98edca36f108c412513f83e20b7415591b699b333643454e31a46644fa5edc79b0d322f6a6f6cded0fc53426071833a886f19649c687fd086e1f9c4ee89e7188e39d47188cdc886f196421b84451a114e3632c89f513de27e46558c471cea1f9c66e843f0d114e2e1ed8e69065636348dbc23d236e08629c4c8f311ba1a6c74953878e9a275c15a53858b7216ec4af53838896331c1954f8b87d63e2a9c0c7230c0e38829bdc38125654dce1be837315994d8e1be8adca28b2d4456f8b5d16422c341ff864f1959404e948824300813f5e24190331f752f26105833905820a921eac42924690f4e1d883ad062e0c641ea83d317912a3610f86c8934f1e6c4d38a8c9fa3087419c4ee59b7a408499c4a1d8de2404c379413182623b92249c29b002904c69bd85ab02622d2c3838493162e16c42d7801f1fa22d5450e8aed06160de41e39363228a09d41054a1d8b56124c58b8fd116aa10149bd813116961c1c2d68b4926e628743f24fd1a6f616ac0988b4b09262c5c2d885af1fa22bb47eb93738b564dca7ebc5ab0b5e16c42498b1702622d2c9bd8fd115da1c1c00f87e513be27744808bc11fae4e0c1ff9380a70708c47e0938184862c0a935c1d708993f5e2d58b170b6216bc00f85ad04163f5c1e28cb5067e174440682c3176a0a94049808f1b3a0bd433e88249faf16ac2d885af003e082c13a8ca307520c445818381067a039c9484ca387fa0ffc6518b029fa31c1c00f830b06f20f1c7eb820b04ea49ac3f2890313be0ea449383fd0d221a4c5a68b4f1fa24d74524937f8de24df638d84cea6f716ac0988b4b09262c5c106937b15da0de46b58cc313be2e629bdc5ab0b6216bc10e801ea6f3240c1d44fd786161f944ef82451fad4dde11083ef067d4dce1b4837d067a039c56a526b9956239c18583791ad649ac46e41318b5616c42d7801f043e04c29b4c9df198635aa98ec699263904c62d58493162e4d84576830b02624da43b78b4f26e62d3434c89cf26eb27745c753738b5604c49b4877b092616c42d7801f26aa0914105535584124d541525369901a173c3655355812636747afc6f70de21c4c2674131900e04c22fac699264504c62d58493162e4d845768f5f26aa0de40368183078a0c2c2d68b490b6216bc00f81ef155629cc51985bf0d961b1c238849716524da41058275228a2d542cf87eb13be27944f38cc31202252c73a832d07520ebc27484e108020584252813109522d3452486f70f660a92098cbcb106a21ec2fa80d902621a328a2c40522893d7e2d5936115da124c58b85b10b5e007c6438f5f0d8e0b04105936986f208c437c87eb13ba2f041218b0307fe4a5a9b1c379046210143f2824313ba2c0c5e09296a6c34d841f783f11ebd4d8619f8cb50ba2321c40653578782072c0be4cb581d20cfa249c5ab26c2) (ReplayFast.packedGroup 6 0x11c437c8673103a07a478b94d12826535ca6580ed066a529c96554d796422d9c5ba8db50ea24e548c794d586222c32a65c6f90fc6277c4ee89e713d232f46858e7510a250042f180f302964bc4a388cbd2826532ca69c311124d53460428d5513fd533e11c94cd82062f825fbcbf70fc951c6a388afc817302e401f54cba6e62c245838acd267a079c97f54c98e36127aa63c17b0926162431b54c58e8a0bdc3a554c38f222c745388b08a7e3004c73680a3002a4fc49da4b97972e530a3a4c7af0e91530e0098e6d014600544ae875f2679530610d820aa97f023c3de42918f5e0a443a3516da2da5186123835f06ce0e1ca3054bd8f66092437b54bb844e0ce2a5ccef9160d2ff62c18bfca96f277ca5ac901074d52ce2058afca963124c3a354af852a1d2a0bac1c902ea0d9c1048088a95b50dc19f54ab96a62dc46a28b349f7f37f47df529b86ce0d7c1c1929aa9532d3ca4e8cdca94f0d841af803f049a3b72a52c4b50bbd45b6009916d00c20d9aa51c37328862b92a50c4051635527e2028b1ca93b101458f549b8c7234c2838c7e320e20ebaa4cc7910f162db289bc829226e2cf45a18833168144de414895f1d6a44dc5ba5497852e1d2a834d06916953e7633987ad1f395256a2282970e8e1d2c29687bca927073c76e549186160ec2a47cc850fc552367088b26a9172d1ca44cafb23c62b8aa43d1e5102952165948b4f25ae2d321dac5b90769520e7378af4a9030cfc19c838301d906960d181a5067d51b658b80fd159d352e5bb8b3516a625645b843b58b5a352c1da94658e4234caa06ceb516294ffe1c1833ca2a70f4473991530751387e6448b1a9a9716b470f4823a7fe352c6658822a7ff2d9c4cd8b7a9c3f0ed45edc5b91a61257e59e8eb516cd20a64cf8be918c627943f185c11685208e65e8c810ff244d21dac5ad0769148686883eb07da0ecc039854b0e950ed65ed852107fa1be4411895f0b760ed438e848d10510ed64af81d3076a2f6ca2288230a420ff437c947d0e8a162400b8e1f27fd208e1da895f104618c43a2495f92be0ed45ed940d0e4251f25edc5ad17b550a61b987e497b7257c1da852107fa0fdca2085bb281a50a43a288230b12005c32686f9093e02345ed87170f7950a617e8ba30115503631b83b90e954ffe009882892bf16b41da895f0a4216e43908a0c9c1716ec0444a0da8fa283424d495f8a420ed42d683f72882257ca2e83f7002e1284506c071250d257e17e8744876b1484506946d285251541da880d07d60fb4039854b092a123c2dd93ff008200fc3268821086a0d8c3f7895e876b16b41da48299302193441443b5941a1c7c1da4d239c1619fa1dac521141a0ed4a144bdb930650344c04829902a348c4c143b58df21b0c35283b51051257e2d985bb13060234a3f8981003e25f44bd8bdb12bd0ed6a368471084a0ed43398db5002e004c9c5ceb5137d0ed6211842528da0ff423885bb28ca517431b92a9002e39b485d83b506e626fc4be87e313be27744f4801119862f0442880c5067e431418483db252e44e48f9938aa8eb2dd4a3a8b7aa8ff1eec042547d8a96119c24d547b8f222c72a14d46d0a4250a4a2a8432a8f32c8457b830b075551de5bc8b3716aa407c5b9547596664b5c5b74a419c162902a39d0b1143550a62d68821285151c658b8de7159d51be4df8eb5130551b60488bfd288138061858e00a8d72bcc57492d715e9433e18590ce986730cc51354298a4250a42dc85bb28aa02242165469812610b2a14ca0d0a4210ac2dc85bb28ca50a431b5467844e507a506c5ad141951965fe84670119518e2768465099d518605f811ea8b32c7c58d92a1164129e61c6833a941b28341fb8a7927fe208429085b90b6616ec5304a79a8b2148453c545f9402205253cc3f7288211c437c945d002e004c736849f12fa25743ac8a7917d227943f187232175510e1bc836b161928361fb94410a42516421983f7288251745069442a8bb16e42dd808c941b005c0098a0d0941516e5b58b4716f22cdc5bf8693185d51662909454a8af08341345437817650daa08d41116f551562dc85bb011544d65b4913516ed514e52b87fa89ef3c146a944a389ee1544251545180de01c41fc544f89da119424f544b87b62bc285ac38d237514862d685209997295ca258b688a43148400e90b519961b0ca1f944f002a05dc0e9863717fa14a414f849b0e8e1c4c3de544f85f2513614c820aa87f10942138014999742d4290801d08e20fdc24f84ed19961c8ca1f544b8ea22ddaa1fc1d3002a10944164ccba5760ff49ff863702ee0ee400a806505fa10941058d55041a1c8c66550b58a4250fc39090b4a89320544098791282d511e5908b151a4a2b3aa22c2fd05ea1d1a85ac521003a12841fb944100de00640bd8637288a16cc3414ccb8df2504c66592ef2169332e6658b7ca16b42d45b55445803205eca21c8210c6d50fe00e849f09361b0c2a5943f2883074c0e58636a87f0054032943d85ea082aa1dc42b08520052a1cc091012610caa1bc19502f550d65798aed15f6496c9fd5433843a082a6cfcb5516e6367c59b45218b5a1482a13c959284b268c78953fb95e62bb457a895915d1148600e942527f61484a13401180221f8aa18c14f02a2066c078542f8d321b82a16cb1d15e6439456d542b9682)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16b4a7f8bdb01e1542632b8bf4aa0f101483e55058c5a46a2a81c08b0f7154062cf8b26a9ff1c842d680f10aae53fa9c5d0bb002a4e2aa7fc5b9093553ee5ba8eb516812ff64738ab889a7191c269858b276a005405193a3293225ec4be869917f953e63488cd4a9cf525c31791a8a993010c01f85f8a95b2c4c7578b1c81e316e407852ef99964bbaa4ec5890f754bbe5bb8b35168a4bbc5b4547587020ceaa37d175295935c65808d7115a5513e1ff8b1aa82b527440853f58ea24bbe349878b18d53de67bc8b30a35f2bd45a08d9715b9407e6ee8f529ef32db46a28b4e9ea7345c5854ec39d86204271ccb4b16d6496ca104d4d96da2de45988b4f29322ff692d8cd4876f0edc3a54ba584860d7c132820a95032dd45bd8a8116cd2e5e2058b0a92c3101c435495f82ee0f0a411cddd0f163d4a251c5850b121bda250c293041503c62d680f1282a1c7c07843b5a4962cc219ac7531c723de2078c33509462034a3785ad12c20fdc2dd80f10e8a1d2ca7b881d203d03c6416847117fa16ec4b0946f066a128c4119413101a0f142d684a100de03c424f84fb07ee0ed437c94f9174a07a41e18633104a1e1c4af820b041a09946f58f9927f2510c5cb92ef14a22c1a4afc6f90462097c1218f9927f2510c4af8b9796862b7c5868309235d257ea0987e313ca2fc43708b6325422db2411c98312ee010401f808b12ba0234044897d27ea4a82251d46f0b5a2584a2783f7094616ec5fe833508e21be44af94f71045257e2d683f70b7611c44af92bb298a3e745cb898292bf11c4a0985ad12be2dec5b38af716ea0f6c540495f999635344af546f92c216b4a6448239046257aa26c08b011a0224a3f49618b6616b44b084fb0c1d5046888886e98d331a4517540388162c224b0c71512c123fe07e88fea03f0edc31b4d6f87b63de24b0c5bb0b5a11c437c946f0b6616b44b0941128fa0cd423886f9257651d43f189df13ca31444a594e729e2500c75a8b3f15922c9a4b0c5ad17fa16eca08849b00de03c423886f91ade260c01e89bf12ee00fc044801101a607a40a589609adf504436185ad28fa0cd495d85b3101a2ff42dd849b00de03c41da84710df220b45d294f903d20f0c10586330462097c130882502a61e1c6b787e313be2794628894b17e24fec80f942f167e35ec56d5411866a12549b6882e9aeb0a7c1e14bfd8b5a2ff2698c21d048a51325fec335076a11c437c8bfd0aae34c469992b70d861c741dd83bd067e05e43da829328dd090600a824128992ff6a7f849f0e4653ea5d2c1770cea2ff2411d41110461f8c34989df18a2539a540ca81174a35d25cbc089172d53fe38f94faa9f30edc14c8bfd284653e2a7ecb3f1e022db2a7dc335192220baa26d44d002953e633a8014a9ef4aec0468745298a1ef2a6fd4df161929960498a64a7e3022c046808927e10cd62d68334a9eb0ffc5844335866a505438f833498a72c4c58e8b1518a62c5aa32c9691e0a252c4fa94f329e11bb619f8339072203b219ac3350dda20bc31c9464a9c70fbca714fef9fde3222a79c7fd079a346457354f196e22d4c75e8b34a9df0f341ed8ae6a9db1ff43fc87531e19538e2dd94808ddb1bb44164bb39766538c40854eb880a2c4aa73c5c11681527640a94e7293953a60308edd06c9539e3cd949ea9cb03140994cbf8b7632fa05fc0bf007d41f683e8b24a9970744a6554e38cb22c0aa07d40f16f9532e0e48636a987530c408547186f22beaa0dc3810671407e5b68b31206e506c2704b91875e0ea40da8164941b01341ca82688ddb0cd4417880d0d860ed423886f90b5a16cc2dd86ed141a45d45fe864d0ce62074a3194d10e42126c78b94cb17222dd45998b6f203e2d425c8cb9113be277468594470022537c0628a5528e20c446dd89270d3253865a68de715b536ee5a78de715b932fe1b38061298e01025fec82517fa18da506c5ad066a0ed4916872114191bb619a882f0b6616b42dd880d078a1b0c1da84710df2023c33a86ed01120b1c9f18721093651f478b874b0c6e09d4104815502ea32fc5908b3316de2d4458683110b3e12bc1ff84e1074e30dc4a24cbf972227944ee89e91296342c4288dbb14aa0e3406282690022011465f8b269b774dcca708b1715aa328c6dd54e1a23e3ad45938b3f1d1e2b4a159c7d905661f4a145c3af07560b7c14553558e860a5431b816d00e5314e2cf84af18a535be5998b6f16a2167c2578d6f0dcd1bb633a808f01221b0c2d685b30b76209404487b90e261bb424d820b00e24d52a6fcaff16122c2c5648b02a9bb30c450f511f95fe2c0c2cf911ea9b72bfc6a28b08a23f2bfc88f8b08a98f09341b3549b86222592a23cb3f167235145934d9d9b3a5152506d47d141a531400a4335866a20b2a06d44715cd0cd619a808f105e16b41fb94c70e9603742dd8089041209d4a4d84a1093e13fc40683c50b660ed423886f90cea18dc78b82c702aa05d41348369071a50345908b5115be2c3418883ff074e2f9c4798902a81b503483883111d6a2c02a6cd3af042d535e1ff8b00a98f16b424f8335105a023c04883b50cea209438d87b8866b16b4250807100de0fdc2dd882f29360cd43a2874b298e4a1aa65c381294d0cd6416882f0b5a0fdca4d85bb094201bc0bd86370c9a127c27f84fb101a0f14a2785b3076a) (ReplayFast.packedGroup 6 0x27944ee89e718a224047608bf11a1632e49c590a5103e5784af89609035202240f7821d01be2ed4a0380f12a860f141f782c70a5254ec31b874b0b1a140c0aa8275056a09a41b4838d28e641c43ee8311075a2c0454d82b308020ffc6518b09160e298c6159096ac130054945880d2a860fc42948ddaabe31e1c58d8a27163a2a7c7ff9281162e256c57e92c30dbe06a40f7823903862f82af0c5b307025784abb50a58df220b44178e850f5a1ebc2d685b327161f8c4f28bf113be16ec2dc87870c2e5854b0b8fbf29464294b04880d2be22ed2b04cfbf0fc627a442889df1202330c3938617078a249cb0483a92c26465c1d582ab2c1942963f189df198653744f4885113ba2f044f28ec1218a0054b0392a92c2225444ae89bf20b241446c68d93214a4302b0bc7ad2c2e2ed439e863702da207c8b656178f5e1eb4406881f1e2e4bc476e803f26aa2e92b0acc510f0e2c6c58e8b151ffe2b9c94092c3124e08c46a98dfd278a2b3a9c5c5ad0fc6277c66185bb0b722f6431e862b0eee1d2ca5780dd0582256c0448915280e43149c58d6aac231f944ef8901218a581c700560d86562fdc0f980ad030e3086225844d05aa06ac61055fd8dc22d8a9c5c7e313be314400b938b12ba254401995fcab3f2c045728d5315993a16416882f0b5a1c9437c85b90b76209442f8e8528ae2ed451a821d01bd515eaa190e18a521d12742c85f0fc6277c48083fd28ae3efca51960521c21d3c5da88071d0943864068747078a4382a2bc85f0fc6277c65e83fd0b7616cc2dc8429085658343a78bb50eee201c0c192172c223a141b483792aee2bc4579804b0d22515a742c1830fc627a442889df18a232f44ee95451d0a1f7418b830b15e2297c5758a1f0d6e1ad47ed8d8f2b3d3a1648089271d0a584e578869115e5584658d8a67163a2a7c58a8ae70d2256641bc960f861e4d4aa2bcaf112ee1adc12194569d0b0f1c2268bf703ae03140d381550c6a3a141d3560d901a1d1c7d2849305820a82b05caf115e6085c60c5609ac0a0ffc5849603160d581e1ff92a8ac0b2c6c58e96038d224d4a168c30b1ad60f1cab1820d07520bfc168560197b22024113941aabff0c0c83b55fda3a226faafdc383023d57e62dd858328ba18dc112946eabef51bc6ce86370b061ee2afac091011e1ee2af9cb1d16262c5c5648b1e9f4b1eb47d255f18e7a05b431b50538452414aaf7c69b0d3a20d45f090bf0bbd57b67378b6c950b1a6454255eb8a5a275aaf4d1bd2ba1579e72e92c293e714b44f955e5896e578e25a8bf4a4df0c4493755e1a9d2044497855df97aa0b041fc55dd838a073c0a855db8ebe4892aecc7f90ffa0f3479b55d7802600543af895cabab3b7c5b155d380de156c6ed55d1a88a573e3a380dd0d95573632d8baca1970f346408901244a0ea43a790caab971f8c58f911d1615572655b955b1545571e00a801712b957163c391b6ab7b56f459655c38dca0d3c4e755c196962c1cad88ad8ab7f2c3c5a995b115c156cead98b4eab7b2d8c6a28b4aab7755bc57455b9a3a235aaadbcb1d162e351458955b5967e2ce4a7c8b26ab672b7458595b183ce0082ad7c4251f7a022aad6c013002e569aad5cbc106b1554eaa98b34ab532d4c6448b16ab4f55444c855a5884e50fc00b8013137d568e1e287fd1cd956865f88ec10f2a4b0c16b87d4ab3f11f4ab9439b87362f2a88bc7950f82445c5d4559d917a21ac93d823aab37033450b4fdd9fba12e2accc6911832285c35a559784ea2ffaacacae706f62b3a80bcff3202d564e20690fcab23090c134558f8cb24a32ac6c52926c9562e3488dcc94173a845058afcab132ed4406558786f22bcaac2c5b32aed037e2dc806f2a860fc419c833f04be037c0ca8a350c6e1d041055581ab022032ac1c3e91922560653c957f81c62ed2abec3fd257d55ee6f38b10aaf30c9435c55778b7216ec809436f86de3612abac29f041506760cd819d067555ce6b293e5a7ca2f2a5c8c005062e07cc5c8557185ea0ef2ab7c30b139d55b62888636a0af26c482b4ddb9bb618daab5c01901d955a65ec8627292d559e0f380d6aacb0f1c700844f03ca0592ab1c3c706f2112aab0cb1706162bb2aafc6591651557604f809b0d1d556e04f8099155612bc2735559895e3ec21f2c3e529754eae00e93aaaaaf011c274555599122c72aa9cc8916255546644895aaa9f14a495d554d8426425aaa5c29717b155263d084b70dbd551e18c8be0aa8b026c04e8450aa83158c36f53f7aa823e2c9fb5543801a2032aa0c3bd077605c4a9fc29700e554f601d80390dc954ee294855ca0bb2f3c485905d17511da624287690d6954e60f2868eaa6f15ac9205345997a32049a2553581e604daa99c59f166d54c69b49328aa5f54bc1168bd921a154be165876f044a00342949286aa5b2f64406552ba06e1f4aa94cea115cd549e3428452aa4b03cc1b1518d845646343655523821e00faa90c0e30681547e34d86dea19b2164866551d95d60dbc580551b992e4302a8cc3d106160ea235fc6bf01e1450e2cf9142aa2f205440887912805545603691a907ca05e4a405513966a12bc5a954e785965254a7390d0aa23108420f8014aa1f32441168bd8a177004c85d464b80e2192aa86c3bd07820bd4151550b85960feaa7fca59166d2f6e778898a81e3)) (q (ReplayFast.packedGroup 6 0x1e242d98bd316a2087c71d86cb1c121d3c5f74c7382f6037c3908b33105a2e945908b750d7e2dbc37c85b32a9a2d4457b84af06163a925d2c0df0d7e05ec417876f0d96414c10f8463a75616ec4c1415981560f343fe89f51e0a27bc1858d5301aa273c34e8839106a227c431888702ca1d9c11f810681bf118c0bd8b6716422dbc55f8a470df2185c06f8b752bea05642d685b30b762f4c5a18b5103de2e9463a8c7315ed31d63a886910616315cab78ea50802100c4b190a317c12e962dd85ad174a2c8206fc17b08c62d9c3928b2116de20b43d687af105e16e42d685b30b762d0c5a88983194631d410e881f01be57845da9407161a03c4aa183c5058e0c441ff85292a761d2c31b850304ea08240aa8269074e0da41c6890315be23cc5f34c75930607bc5a887af0f5a42ec0d487870d222c8455f8a87148e1be457b830b078e585c586944307fe31d462f8be10dbe26944d68cbd198623e4522905b252e0834acc82310e9e082c4068f1726a9328e5ec862b0eee52ba63ac3030472112c9618c1d122d2f261ff907e88c705ec5b3846316ea1d445b7878916421a4441686f90c2e056478485b90b5a16ec4c18ba518ae2bdc5e4821d161a0c4449388db134a26dc37095971811315e18587df11b6241c4db8e01150a0554ab64ba596862d9c5ba87510d222afc5438bd90c7a202489b821b280e2bdcab7899712c63064540c5c3120b0354acd48bb92ae218645d82168d831f544d889c282b32d9c5ba875116de1e243488abf150e291c5bd9225079a315c4fa89f715020cd411183051de23b044db8287192a1f4c542854108b2158492089571176017c423800b042e100c0ac830f10c1118e392817b16de20b437c882f0b5a16e42dd885f1306118ca2b821d01be2ed2231c82507fa16e42dd89830b662d4442f8b4316ce1a445908abf150e291c57b830b078e41fc56f804b120a2e94586944318be118c63a86c1176931d662f8691101a418478b80730d83060c360446383de1a4430b874f0ec61d8440687470e8a4184a588f1704ea144403981a90306218c6b28ca9107211f42314c5f8206033463a4463907205942314905812614b4af59469060e1d349c3838701ba09a2414c8292b31118e1d384b508c624125d2d5f12c1a42ea360cc5f2b3108fe18883cd244a0ffc9ea422386061e5462b417b905e328c0bd86bf047e57d45e9822317b21b04afc82251b3a1ee2360c82f105a328c0bd86bf047e2f4c1118bd90b6616e4adc806f2b9618dc0aa8197101a207c3608d9d054a1be43908ba523a1088e3bd82230d9508fe417882d194605ec35f823f2a9b348441285bb0b722f2411594690d961de4403954d1b6534865ec8805045a1b2a11fc82d105e328c2d986f90fc627945f889df198620941fe817b0d7e1c8411f8d212be64fecadc81551ad601bc0368db3041a024ca2e9469054a090c10543a187424d4ab04cd6b15e957de58a8ae71b2e2b3aae5c5830a6555364068c870d825532adccc87101a1b2c16583f2aa9b065419f5503969e2f9c56e54a383ce2b729c5cb1d16262c7c8f48b16a3a357cca6f83ff1a4145d6115853a9a431f8c69089e52be6240c5f88e0127f508fe5ec877b0d7e08a4365417b994620bc41686f90b7616cc2d685b922ea05ec3c395f5047e2f4c639c21d2bed2f4e2dd85b928ba540a11fc7e313be504c11f8fbf124d08fe3f189df13662774a098343047e31ccab78af112ee30246e9824317a531ce3f189e910a2277468589e517e2277c6618c51197a504c5b28b6d15762a0c5218af516822d3c4be830b27160de482f8c2b03de10049a3909682f716b42d985bb22ea1f8c4f28bf113be26cc2dc9413104a0ff40bd8bc918e6572c493831116122c1c9578789179a302410e959698e71f8c4f4885113be32f458d8b1f15fa587c41983731b1e58525e4d60d18e60e0410e8243179105eea09817b1f7e528a0bdc7e313be26cc1a1817b047e18dc28895b92c1145d65ec863d054e45d411383ef280d45d689b87e313be31444ee941322ea47441a1954d2ade3ae2aa6c7e313ca2fc44ef8cc318a232f401489dd282608fcaa695b915e22bcc52f8aeb258611f46e9875103e2582c9f288b2ab7358443f1554d80522d9455d8a8315ea56e45a0538b86161f8c4f4885113ba342c4f28bf113be330c628941316ca2db455d8a8314862d045a7938b06f235ac6c68c2b0606417caa6561f9ba62c6ab0ec3731615586e3c48b4cab632bf458b95b1159d42965a590a5169958563f189dd1a1627945f889df18a200a4a098b1b14ce2c7454f8b15163e2bf458b875108fa1e247a295a1179a30ac84b8bf50cb6178aae5d4132b9545d67df961482f757c4061917502f610c44065619967e29bc5538b391d262c02b0ad4132947528c9a95469812251a2b08c9dd282655bab06c429104958265788af51d722a92af8c42b104947460148b1b14ce2a7c58a8b1f15ce47446e9535f95e23ae49af538baac62bd2852c789154908fe58d8a2714ce2c7458a8b1f15ce1e2499487511ba60de44ef89e52b4238bc109841320ea11f411f50718596065c0394e85a18a35ac9404ca3905e1be465186bf0ede414c36593ab041a08ac10f87e313be330c2dd895b1ad625da651c82d1d0a1ebc3d687870e4a20bc37c85b90b5a16cc2dd87e313be) (ReplayFast.packedGroup 6 0x237274dca19162a2cfc1e6875f0ff627d47788c95041a16ec7874a199dd23a6cb2893ab2c92286474d565187263ba250cc3892ca22b9c78f8d2d143159467df96512ca72a8456756519f7e1a44b27cd271ce559261c996229d372c5459e8aeb17620e241c989fb29ae3a6c5695623963a2cfc579963b15b53ba62d98ee8a7572c6c578963b15b13ba62458ee9163a2cfc5b18af306162a849d58adb2c8e2cba774c48b2c923ba43ee86912c262a8456c86172c8e588cb26c70316593ba6245964929e627e473a89f51c12343c7828ef12c623ba458d8ae7192a592e19285c29dd30f34185831706322bc450f8a5f152e3ba457687f50df618342e0822318562b2c23e81e7106a1a2432d8ba8ac932c5459e8aeb0d222ec41858d26ac8f18343fa564587262b82b08d611151141c6b20833b067a514483856438b7616e49488a411e1d590605d819501d958fe5f6833aac7b2f842ef563b86162a82984caed26122be2b1ccacf29e658de44e8d52ac6b034c76d5633a3c62b82b18cd2729e558be571907f15f5018e0318aceac5b1a44241920aa61319647f7448b8b5a037a095cb17167241fc56a40df81be122c413812a9d372144872441595e21d4457a412b81be1c7c2d9930902563efc06f86f90e46502458e8a3f14fe2adc59f8b7316c62c245798b4d165e105464f8e9b140628145048ef11e0a239c47988dd1d8221441e3836b1fb648c46c6927b254645fa984c5b3261158ae58d8af116d62cf456c840520fd579657d8b37168e2b8c24193e98b3e034c0f38ccea613037c39193e926122d8a9f4c0df0e460e2409586f927d22c7459f8b7315e62d34a0b8b2f0906167ca4f8a8920fe280c5038adb174b3c144a48d0f1cea17145d284e8a7d31be43488abd164a2bec5aa8b37168e0c2c241859f27d12af6348879124b65794a1284830b3e2af458b96219d4258467f98a00abcb2bb49bd8ae8a84b2c4caaf9016a4b72ce492d95b4a417453c2e0412b81be1be40958723071e16cca048b1d167e2dcc5b18b09165e2d34a0b84150906167c66e8a03140e3c144a48d0f1cea171427494e1174b423434680c5008a482a095c0df0df20e145d28b1d167e2dcc5b184050e4616cc5978b4d282e5124241859f1406281c78289491a1e39d42e284e9211a1a34062804501e604ac0eb814915b55026a048b2d16d6507474f8b4aa81350245aa8b371a7a2d1aa04c7911c722c5ca128b129c731e443488ea114063bc44a48d0f1c125724ada86df0dc2043471c955f16522bfc88fd5e50bc538e64a48483223e0c4446e4ba581be1c8c37c85b3174a3536b0594131c7235343a896111a4603cca048ea114063bc46878e092b6a1fccaaf85e31651584659b8c6b168d2e962d980df0e4616e424f8ba526132cb45b594a11a2a2d2a5d2c48b01be58041c787230df22e949849409962e2c54589937b8cb237ea5d2c69116aa2cdc5a38483095e167c87d8ba501e600341f88c8b0a525022984c6912c021e447508a031de238243708231184646240e784330126169ca9d874f0eea4c249bd553baa76550aa12d25b29f15026a208ddaa7ab280c7788c18891716b406f871f01be122c5b18723165e4eae59f8f0316e1122e06f871f0915466657493fb284a2bd2245c5ad09153ce63af8691244a27d479c830b11b93ce64fa8ef1192a08344fb8ec11c1225243af869115d2167c6d284af09ce0bfc37280451e712f1e257925b13a1122e2d980df0e465844b1593d51f7e037c37c861709162bc459e962307265022245d62b27aa1be42458b1527562c4a245c6912c420f343af8fbf145e2a9c5378aeb16022c9c5d8836b047e27d48c79199091602b40c3847709022f1ab15c0df27aa185c2d99624ac53004c4ae56258e465892b13c4012bdd589637c83892c22588eb118a3b14f62acc59e8b1b165a2bc45a58e1f095e0c2c75789f50cb63c144a48d0f11ba170c71885e50d360562b11d1d11e761d7cb10890f162558863af8691244a27d44f78ef11dc256ea79dcf3b1629585e17c8254ac2b1e445b554bf812252fa774cee915e1156e2ad8784ac232da4ab68b4492d72d1c4b58ae2a7ab16b49ea560ba9321e245bc53d581be1c7c9ea542796822c9ca138b389a03340436f4d239846322c11883fd1a462f32af0cd0f167219646a255c7807e308a9eac5b327a956e62418b36ab2f3b7461153d581be4f545b48b450e4655b65a98b351a7b12bc2cf8d3caa9b4b5c5b253d581be1be43919061162a2c4c58d93ab8906314a830c38f20c22cb459e8b4b095e167c70f89f513f23c144a48d0f1cea170c27385e50d1e031402280f30256075c0a48ad8a6ab004cae35061871e41848e8cb2916721d7c4875061a0a63cee593859f0ebe12bc91289f513ee3bc44a48e091d823254273828f1b4a08340228f3aa0a757644fa8ef11e0a3dc664a85c318e70834062833c987b2d945a58f711b6d2fbe2e0889d2aa92e96241833b067203141068c3c94830814020479b965a1e6c2578b4a8f372d945208b65294219fa0bdcb410f362d1a0adc3110d22236c3ef918f17e2121423e86df0dc23d1425b823917ea056c5d440df905e05ec5d280df0d7e1be43908b330b3e2fbc6394c758b3e2dbc3c48abf148e2d4471d84af135638244a68e75138e139c87182b312261a3a5f7cb6f16ea))) (q (q (ReplayFast.packedGroup 6 0x2c5c5738afd0cb221dab39d49928263efcb38cfe31d41056ea098fbf16d62d545a38b73164a293c5478ac716f22bec83e8b112c161bec3a8836b1d12196c0ad5623889220145ec848b2c4659be11486c6ac475594a0985b32c4525ae4b58afaacdb2dac5aa8b731a7a2cdab2ccb3f168e05ec59e86fb24b5595e58a8b1f162659263a88c6aac473efc74c96632a0e249c4e78a0112c651242e18ae301a62bea74ccb17164a2b3c74c8afcaacb209c224412b82562bb2a32d0e5195e1eda9fecca902c93d3e7a78b38a2372d1488d8af8889316cc22453358a9e1b1295ac2252569454e8a98adca14318348505199963e454e32c9018a02736344184a1986d60dc4565444989162864224901323322d4c5919649161e454c472c3ff03ce03f41b88d9511ee23cc65c891b026e114402282ff11c94666b3893fca2a75984570501388922c8c57c8b451432122c88d87f51d262b8430685b9181e16ec10f8990942341ec22580cd14213f36b2b85c09d270f1c18580d306ee41ea5f7c70307fe0dac1e3830b20f63abc06a86570cb62fbc48d844b060a0c0c5d48bcf08fe51942e04bef9e0a23cc2e084751d2528460b283031f99112650c848b0c2e284459f8b4d17de555423889f91cea404c5978e110b3e195c32d8b8d2aaa27e473a868f13ea3c144fd885113de30dc4fb8ec117de11c458e8ab714fe2bcc18590a30d8a59643a7843f0892454cab293351f99404e508955513ea23cc5a68b1d1432404cb248b091b2a598456d5013a4ca588a508ca111055314e36286c728fa08a410f9286942328642458a1118a60e1496d4c5389162864809966f2332289c54f8b1715ce2c4c257859f0e06314c238847f0d8a1d3c5d789f513ee27e44a48ec11cea139c6d296730d1d546625794f32caa27d423f84751e0a343c2e181599a8a17940dd8158a3332864809966f2a32049ca7989f91cea27d468789491e0a27bc4fb83cd0916185c8cc966d0b7616e49ed801eacdb1c9c63b8ec10d4a170489d84710d8a1d3c8de81832cea31dc61b8ae92b760c2c851869b0d3a20f40058841114224dc467848900ba150414590ff036e0592b35c1070d3a409a8ccd4f313ea343ca4291990616237489d869915762cc481b966caa33122c809966b1423284450c95190722122c96d5675895e167c381932509ce1f6c34795c92ce70c14489566984565756782849caa332844809848b27fb18446264a11a026286424593fd15ce2c4c57e83db0e06314c23886c90d8a08343a78a1114894ff6b3790131432122caea812727fa185c39383cd29e627d44f789fb1e0a239c4798c3710a259a45818aed06d60ffc8518a4520b6363c7e08e012a3208dc6105669a9e627d47828c770b8211c436486c5041a1d3ca7989f51a1e44ec4fc8e7513ee3b044738fbf2cd22a5c5728ae91c220ffc2cf87030cae1a3c9809388acd30f345228a9b15fe167cb3653fd879a3efca4291990ffa27d44fb8f051a1e23747608c7722761a649fe8abb206e0ffcb3455d5acde575450c567187224b6ab37d0131432122c2dc966f181d5316a6280dd0e9559be10f85bb137d59b638184af29e643fc4fa89f70cae196c4a48d1d09ce1e5489e566b8c223882b34c36b061653cc87f89f50cae4e226d7c60d1b5d404e809882aaccf18348f656658d322372b31cb39168e2bacb2fcad3080a58e6873902119b9404e50c90132c72597cb30c3912211597e50c85bb0b72256c1c78cdaac73404c58a8a1915ce597c72c9638acbf404c5738b1514323efc550965da4ca2b3a948ca4107124a42b24c3852212590a809d6491432404c1c489d8a027592430685bb0b721fc4809565ba1fa1a3ab24ca19275659244ec838f07265752b2cc00f2caa595e1069088acab3c1ca795651a8d22092b24ca192756122c30687f125b6575624583cd0b7616e409096492baa0ff4412922d0f5e581c044821f0d8e46f439e816d0c6e067c0ea55d5879a592407785b90b7657547df83f507520eac13a81552ca2209491687af2caa4a6483f90c4acab3efcaea83cd07560554090848b03aa02240f6819f0c6e1cf471f5651903e1d343a3862b237a069c0e281eaac933efc3fe89f513f6239c46e88510d323c7c69f8adcac8b0ffc56655d5920e27eca7953aba18e49961c99108a18f535c5808ad306e22ce45808ad3218e32bc6cac31106e2365270fc4a50b1a141250cca19168a387c88d838f15f1446e591964520fe0ffc1c48b0e9c3f28645b48b451646122c3fa8e9b15c2387c2d990612c862c3a830c37107fe0c445b881e71586292c5a9956d17ce03f426b905391e223dc4798c511972246c7ed8137089a48c402483c922353a6e5b886050c1a55b270fcb2315f20f1c1858b4520fe034c1bb83fd07fe0cb458788eb1972402c6cb4a1994320e3c50c848b0fea3a6c5b18b1b1c3e18143068b2d0e06418270fce1f13f621444fc8e7516362b640f38efd0d1e2c1c2cf926516593a6e50c848b0fea3a6c30693ab20a63c0c59753ab89161fd43068605167e2ce437d8f3a9d3728642458e9b163a575456d81e713f227ec73a88510d1e3bf42cf8b09165e499670b96429ee32c5c79b8a67144e0dc407e81e7121e1bec34895d913363d944fa847d062a0c4c4498f0f906a499409b4e9b9d3657644fa8f051de23dc450c4ee98d22) (ReplayFast.packedGroup 6 0x281c68788dd120239d4846869b0d3a51e488690c1214e3fb23cfc79f047250ba3cdc6591e81056e2d9815a8893335c75041bda9d62ba483f8ad082b75594224815b09161e6c6d788fb037a314c58e8b3f169a527ca0b8b2f16c63d2c2cf94490e12120c1c88a03174a281a629c44902b655943cd8daf091623ec0de8c531e96414cb0085b92b02127c403800d07e254ec2948ddb0122169a829cc531c721c0ca044e39965a1bec71c4f4b8892056cab2879b1b5e122c47d81bd0fc2590c8264c53962a2c5c589937b163506f662981272a523aec51f8a7f167e2bcca4f9417165e2d8ca24859f09061c245018f051292343c8c585c509d2443c0de4ebbaa525794a0e8e9f1659314e308962b1c42314a6d7c48b1d7636bc245844902b63aec6a6879b2aca1f84b21904d163a2c5c5678afd0f2219647a5928ca09b541c80b9449282e2c245018d0f29c1405e3c88ea11406405c5818b4b06223ba280bc7912c453aee3cd95650892056c2458ebb2cce018e03190172cc642643c884052791018e58a8063162d405e3b786c50d8e08342468471202e16ec9485017acc63a84a838a0302563c144738d0f195a35ec5668f75878e291275dc48b2cce1e6cab2962b2aee314e7df8e992a0e51245018a0911ba2144348942c8f3755940ad844909161e6c6a693e7091611240ad879b1a9a135c6d78c529a9b1dbca9786c698a75594571879b168e2d545b596431423079c5638a4f164a41f45888d9506e203f4829479baaca11240ad848b202e599c3cd88fb8ede314a3cdd5650916405cb338b370b3e2d545b984af0e060e4c5a38b6b28121a442418ebb21f625140798c1d11f5056e245815b23de056c0939565091628441c587f50c1a29b4a4c879b2c8e504c6a68b63167e2db4b248b2e9a9b3dd4a4c94132cb235345a78b4b2c922ca26a6d4991d42280c70483b512b22cb437d8d4c8f3755940ad812714220e2c24587f50c1a29b4a4c94350f362c741858ea114022af4b26479b82b628441c5848b0fea1834ab2812714da2af43cd4f75962e2c7ca0c8b129a031014750904d1c012af62dd85b92356290410f803f06c51e6ea1a9499282650943818abd0f3529b65aa8b73151e2b1c5bc8b370f121a6438184af12b2167ca3b8d011c12195c32d89c729fe0c0c89e4a11aaca056c2458a11072229b4a4c8f75163a2c24750831114025934b32d2b527095936a0989269eeb056c50883911eea44247ba848b1422591e11591ab8b72303a8ccc3912bc244245934f75891655940ad9647142129b61c88b5516e62de43c4869914da46644e3822b2cc22cdc38184af0b3e53fc7ba8d00a3330e44704895922122cda536cb2516220c445b98b790d322d545b586fb0ea2463ca048ea508e2183402591aa9423559430b8fbf1422466430b956514225264b3995071d421a945018a0111ce23cc480964d15e62c241e39297148a44fc536564d8c2e559450894991d4228047df964d22722d3ab26c15b2aca185c50894991d42280c7df96732cca49941da4f4d91e63efc5758b012bc2364c6bb8b2701e63ab2508cfbf16aa2d1c5b98b25149e2a3c5638b7920fa2c4457d869906d60f1c744956f0fbe195c32d8963122e241c9188a110755056e2d9815a8cdb1294034415baaee55940ad964d1649056eab2815b2a0e19b4a248a0910a23d34095967d2cef0f14b38c22b283d3d36ab284492a0e19b4a248a031a1e23cc0ad848b1e9a59c41888d9522a62b6ab38c65929b608ac1c7966d86723e4e4038f9300193d36a83866d2892280c4798a0910a2343ca4c8fbf285a32b4b3691530d321edc5854cad95962b9407e908c8cdb2d545b98ae316f22c4434c967682b716ccb38964308925594b38941302b6122cb3c94992c9a3a846568a0300e223ccaa182cd059219b45838ad91b2a2d2a336cea114063824502866d169a20fc1c78f4c8cdb343c336564d962e2b3c57e8b1f0cb23d2c6db4cadaaca504cb3c94992a0e3a845018a051412343c428964d078a59f4656866d8cda505cb3fd4e1161132b65838ad9283a32b2336cec10df64504336567d96062b541b88dbc8cdb38244e8803b0df63bc40868d0f096e12d446e8311062e0c645668b0b106a19b43a895a1175159ee59c8ad31b2a2c02b26c4492ce2056c406964d0c6e590451e567996aa2c945718b112cef0c44b3ad1b31b2959c62d995652826405ca4c966d2aef0e24abb5199963a466458b566da02e3efcb388e98ac9b153c3c056478722591ca0486fb2c99595e11686c682b7056c224880928ce2f62b21c3852c85588e7508a071cea280c7048d0f0cb2423451090030d12177c000859703ce441e56d8acd15b21becaf192c282b7056c224880517b2122cb375017968e21dc592415b82b655942459413220e16cc1c587f50c1a50d49f394992cb2509480b8b1d1636579637d8abcaa532d346978abd1695405e18590172416120ca0e53e7acda2d1a883d5652c56504c0ad848b0c2e0e243fa95290bb61804af294992cae5264a09910727ce10546358ae8a7cf0c2c1e38ea1140628044738d3f27ce2b42a94d529162a2c5c592806380c62b9aa94d66310ee5264b118aed159654a432c92deac47504cb10487795c63a4c57d415b88922f6415388052aca122cb11966f0726042c0ad9673144e2a7c58e8a671636)) (q (ReplayFast.packedGroup 6 0x56634e869b0d321a443ee831d0c2e05645f78a3314e656a41e389f513de27ec6fe88e711e630dc4288b03148a364c6bb83ff06d6363c0f283312b5d2fbe30b81590d220c74890911b16d24424ad38beea2431a446dcc31d29e6595487f89f500523c146878fe90bbd05663ee96192cf20b4c6dc869d0d361a44b1d912121fe2a4c52d8a1b03be07940ac90fcac334a645508e6c94bb1a443268b15167a2974b398b392c3254045939447095e1c0c4b889751902252c5d784e10e9e58462388bdc94bb209c52e8b4494db0fcc5368b1d0c9a5894b088b72ac4b2c74a0c9621904e2dc2abdd57b15c53a6600980172cb937f61c595a913f239d47088b290c1a3964b1287f494db0fcc326831d2c8e29b458b8e992b0a2c946fe838b2c42442474f8b12ac432c94b418eba9bfb1e4454f8a271bfa2bf4205836b251a280c4798d0f24f60d4c1aa85df047208dca665585904e2c8a74cd6471646209c74c8f4d8712561274ccdfd1d3129b61f98f4d2c8e1934b40964f2c425a0c536961116a929b6b1081272c222cdc5368dfb16d61c7c47d56838c1a012c391857b0d0607440e38f50ac430c7443b87912c415a061f98f4d2c8e193433986752d025a0cb45c82716a55a1e3c49648ad075a0cb43838b1cb2209cad356898ede5742ad3ce6d295610a44b890d7190216ec2dc95a6ad0f209c5f7c31d14962b0c88d8a8b161e44245f78b34ad0b004c00b801512f55a0e18e882722362da46fd8e9b1cd62cd2b40c3f32c8e3d344139678acfb0ddc56656799d262b827a6c64d063a59e45a38a892cc6280c50495e110a22c9c7a6860d1cf559e6b239673904e2d12b2ec015137d40361b58a45065a084c80656598f122d02b27d61116fd591ea0c8b172c872c54326929f07b6590ca5691e32cb9590e54f8a671e6e2c6c3fe86fb13ea3bc4782963da1465662b13c4af12c9588e2aa85a494bb19d433990c70b762974b1180152876531ab11c9bf002e4f3c123838906c9586672c93aa9fdf3fbc5aa560b896a2592afcc84b0db61792af2c9b711b50cc645b8331107156be44f88cb21820a2a0acd12f13ea343c782805d0b86428c2e08bcb125a12242578158aa3335944318bcb116e0cc6066821906611ace2018e0087e7056c5b783f30d322dd43488b21150e2afc5238b511686037c18e86170d662ccca8c95aeabaf3f6c69e90ef179d34f63b1821518310fce0ad8b212832056c5b78b5116420c743598b331686037c5bd83f31a7a56be5bd88fb16cd14863b7852082ff00640bf49138136244a2fbc4290bed53e63bb9496a7e71bfca7c51dd861e47728bfc355020a040c9f9505da54e45fa64cd54520b915b6012856c8ae715cc64c4c578136315aad0ca2f2c31538e03694e2a55b0244afc506386ee418a7f4c03b1fd105fe956817ea13b12dc84e49d5a54e2752111c6fb0445566e37d95a0a8c3023ca304175839605d2489c023122517de3d985f6a34b1c348d242358d3a08d2abbc0172bad32fe2dc8cbea7bb00749ee5565870e05328c1c70923054a2e00a928a9b270c246c945a386f2168a8e0c397238154de3d795aeaa531b3cb055507872e541aa52c53d2a6d14ae049852aa48314f492051f588ce47d202ac2cf00a951de5e78d65175208d45e554198616593aa0bcd6520ee2f2c32d94a4a7cf444c24450978ec600145c789e910a2279c73a89dd1a16279476089df18a242dc32d9117212e100418187d90d0a11429a3c2af056e361c34287da994f100c0ef8ca689671c049a3959904261d8483b8d650f2612cc5e553c98136027422952918ede1b1a6d7cd1f13be50ac7f946b39b5e056c2458617148e2a1c55f8b6f16862d4457b8ba506160f1c7498adf07e64a449bd86b30d221a6c34e8b670ede1b1c362820d08e20cac47188eb198630dc6858c631232171482f80cd107a22840b2962728f14dee06a907aa5232bdc1b494430096414c89ec5bb0b72260a829cdd1048610a49cc4c5783be1a14b1e4bff8cb620a60ef8688846b1e5411a86e08d671c9c30b86b30ede1b1c362848d0b76087c4c146b3878e0c2c5a18b5116de2afc5438a4717022d9c41480cd065a23a447188eb19862fa45f88d0b18c6246461585c520be1acc60c876311a2171a359c2150d6656842e34829878e20a447488e311d6330c5f48bf11a16318c48c959918563f6c82f87631aca21ac468c7951cd21b82414c3c706160cb476b82150426566c4688761105123461e38d65179e253c5e584b511a2246c82f851f13561b9436f8e6911631e4c5d4451f91c222c42ef86570a3d234625a8d0f1c122344615851e87e7056c5a18af716de2dd434c956f12c60fcc877913c87e7185c0ad8ba515ee2ffca21836916ea2dbc34c83f30e9e321c31e8c5707fa3c246e88bd287e7414c10f822917b2203478b83f3032e51746d9513d96de1a64ab78963132e428c7a54bff82b62d0c5a88af706162dd45b7869911b62fc4ab788e3132e23744da891b0f120f1c30b8ba5157e291c82f832d20b63b5c066820d1e96414c3a78c870e6618f413a8285050e315c5f08f090dd22ffc5e9505389161b1a7a5cb6f157e2a1c5c08b670ea256626d7c15b105d0e6e0668fdb268e084cacd805f1aca255c1cd4c53881a1e8c40c4ba5948e2a1c5b78b5115ee2df4a07830b078e10145448a031402) (q (ReplayFast.packedGroup 6 0x314468589890bc6177c5ff8689096a079c8034a118b860314472c33d043a44f22bbc8df12ca238425285e301e60d8c1b082f90856207c0308f9d0aee4e1a231caf716862d445238abf150e2d9c1f98b0d16ea1e2471684b7096a0e042318319062e2f2c41c887b12a644dc9208aa5136a26e47828e750b864434ab3868888c7237c46d88e117e2178c0178bcc87e70c4446f88db2c16259463188e11cea2fa45f884b71fb6178c886810502062fd4a3b92c30ec61e5460c821117c1056e95e806382b619340ac861708c6018c53f8b3f147e2adc5a68b1d15e60fcc5328b731e2a2a245018a01140e343c4808e75211a177c94a910d01e6117c6458b090206239480b8b6291cb1a5c8ff88391aca227c1e490c11e490fce32686730cea028c1698827156e29fc5b8955513ea27e47828d0f1cea170c2f1910d17fe1a1c34480ab0b2e079c7e5406388c6056c32681590d221a640318b1715ce2c5458d8b1f07e62c943c88e9f10222c4c38e8d4d26262c8a1f9c15b0c9a3dc471c8afc80c7118c34c869102b619340ac83f314ca3c54031882b11ca1c7c6a68b4f16f250545018d0f211a03cc645901691cb299478a864d167a2d2c5b594a1151234545018b2d1a1e42340798c8b1421018e0ad8afb174a584c57a871f11f65a0c03143f382b619343398675209a209c0ad86750ce61a4432683f316962d4cad490cb13f227ec5818e7510a2384477e838f12de2ca43068ad487e723941f990c721970e142dd85b9294e01942149596a18f1a648308b0f16ee3cec57083912cc252ac59a8975095e167c381894b09c211c48c650618d3a1a6c34883cd0ffa27d44fc8f051a1e39d42e08c770b86351489d85e30d0e02ac9198ff887e73a641f98b4491cb1a4459e8b69156628ec47282d326a9413650f8a9715da2bac86282d311ca209c57c48e58d3a0f343fe89f513f23c146878e750b86178c2ef8bff01562f82231c15b0c9a05642318b4d163a2bcc4728a6516e63c545448a031402343c84680f31916534c58448e5967e2c740ad864d169a3cacb10446382b619340ac8463162e2b9c4728f7114ca2c9478a8791191603cc811908c9ee3056c339867514d24a02472cb1702b6193457e88e5164a1e4420588191406343c6f395b72d062b3a472cafd02b6193458b88e51c7352b473c9661159d239658b8b15163637ec5898ca5104e18345918f71159d118e0ad864d02b2118c4728a651e2a38e48268aed16aa0e148c48c8b080a2a243c8823103a23b745018e8b1c122d2c37086f9256a5172826c8e502b6299478a83891ba2413464581d128ba3b72826ca651e2a0e243268afb1fd6280c687900b211921364268a029c73056423188e502b638e45768b55202e34bc8269683281138e60ac815b08c623948308e39202f0e3c0ad8a650e3e08ac95a825504d60b1c19c4e3982b2056c23188e5142250243818e39166d284626b9683202e2b8c5088b6aa0c3193457d8fbf1fc63faa472c82711c93fbe56c8f3b160d3dde5fa8bcc9e77379c6ff8d9491cb056c33a86730c9a239479d8af914d239b279dc15b0c9a19cc33a88e51e762bb453493a29e77056c3268f2b991227d44fc8f051a1e237473a8c770b82170c89d927306320c5c88686891796079c6fec87b01ad36e61c488211d2e53a2472cdb916a62b0c5458af91cda2c3c16988e529562cd44ba89791a1e12bc2cf8703129623e44c58e2d09ce1a346ca8793008e077c79548e596a61c8c652860d15c223948308b689b7336e46fe8b292b523aee7238e109bfb37f41888eaf15fd37f64e7896513de12bcaa94db99b7232943068dfd159a475c6444dfd8622273c4f78c889b733efcb184d3fa59a2daa5d2d30915f5118e0ad864d02b22bac2318a65168e2a2450195e1164e3c545d28b3d1a7e0e1472c8c8b04564bea69fc8f3233259ea5d2ca651e2a2d1c202864d1d162e941189188974b2d1c32686a51512280caf08b272d064132231d67302b619d43398e9908c62cf41f9cba50f5e0fcc1c28bef8e3e4b6a1f9cb3929ae2c041f983110e3e08ac593950121961b242578703128e3dda5d2d42714d24eaa231c15b0cea19cc74c846314d310a49ca44638df62ce486383f3071a3cea1f9d0c70c1a3292148caa50eb6146a0acc15916de29a434c8b750d222d9c5908b4316a20fcc326831d0c2e2e9433986751b6a1ebc5f7876f29620a442314bef964236e45bd4a6982b22c841f98617063a2e946da864d16862d445b78b2114d20c2c46f88e10bc603cc7498adf104229b61c393cc94d30c2c5438abf148e2c34a2183ff1d1129765b5876f16f10ed669f8ae2866334fc56c415987e6193430b8a6d0fba056453f8b3f147e2d3458e8331078e209c5b9949f15124a7c5018a011a1e240484685df07560ea422f90a7218208047f6433182b22d3459f864d16e22c7451f8d1913ea43fc6dc8f051a1e177c2b18fde82b3056434887dd0c9a0c7419883b514ce2c5c5138b250f223fec40843b582b2299434c86910c9a29a41da8fef16962d3c5a9871f10ef1dbc94880dd0e8d0ed60ac831d06621a6434887dd0c9a20ac43b968314ba1c7c47d83b516f1297675d8b6a90ef0c7443b962b0e3e3a7c0de80631d26454a198cb1516722d1cb3184052d0634545934159904e297433a86730c9a056458b96431645) (ReplayFast.packedGroup 6 0x271c3ec92590cbe1974a9c9274a4b3280c4e3898b24b21a3292dc48323333c142e04df79af602546fb918c9f6b4fdcaa7925a9bef2d545949199140649f432e89c71316246c5a6879114e62aac95e81e507b21a3c8268ad506ee3ed46fb52bd96aa197432f8b4d0df61e448288a73155628cc93a87d90faa1a143b190fd209a103456a837708a149f65a68e2916a9496e2dd801ea3332ca439196671b3f13dc56a4d7ba31a02546cf8b730cb24a7c53f8a3f2332167c3848d7b1316271c50192950d1a077c92c87990f2e2ab418287631b49496640c84410fb135ee2418ef11e0a25246878d7b0b8a13a488780cd008e21548ff8bcb0426306a8cccb730cb22cbc8268adb22b603f407991991611474663b8c5b0219441ea9c8bce9b3f1a448c686fb1136025488391d11316367c32c8791253e37ec8018a2b1461367e34886fb1136293c5638b371bf645dc32b865b128e251465e8c51183a575c6cf932f27e5474637d86911de225246878e09021a57246159177166e42344e8883f01e612d41188bf51baa2bfa8bbc4af1ddd441e348918d0df6226c04a87e109ae441c48d898b138e41348bb86590f224a7c8018a310002456c50d51778d221bec44d8a4f158e2b8c069837703ce474432b865b22ee1e545d4886b10aa012409c889124af32f462895d6a2ef195c0f383770d221bec44d90511bee1d8c92b83d922ed495e0f3837701a62f3c42b804924b204e26fbc3770df61f541818df6a3a32b8c8ad80f301fa2c448cccdd50b72090c2dd8040a2b7365c8ad85e2a20f1bec7788d0f021a41348cc8659211a1e440798d0f0d221bec7048c2b0dbe4b0c1188dd5220e400c4e49140a20f382427b9106a33313dc571518d812a1f840318b39167e2cf45a386fb0f22496c3c886590df61a445538a2f0e464484501889311e638244e89549107e12d4118912316020e243fa835f06c6183420f80f315a64e641bb915383ce44d60228136a2470c24205836b22fd4486946881916020ff41c485b906c237442dd803e812b209c04a48ff83ce2ffc87e80d111fe170a85cc0fd1de2224c6878e090d6a00846f3806b258611f406495cc9bef079c06992570d1222446cb813903764e72675c3030fa9226e01d8037007237da04ac7e100c602545798aed15d62bc457c8ef915f6226c297900718a6431244dcaf30df6287c52f8a9715ea520c75c90b910e5025604a882a864f346444d8db0812b1f8403183970c2e02545a98b71168a292c5458ac316d21a4437d956d1d362ddc66583270f1226d44e390510faa1f4c18283030b2e446c32d929f1c5a219c02f84b5119e255c28d87350512468c00286e119d6566288dc5970f121bec3488ba921fa232449480d5253e43bc62e94a512c61cd460e91a317993a6e803852f1cda314e2138f70864f38247828ef116d22dc437d869116ee44d471e84711aa612943918ae11d3645ba04ac7e100c6185c629809516960f6c8658a5716ca2ebc78089f5064e36aa865d00721950c9e5b28d6f13ee27e476089b71cea2ffc19350cb9cf63dc49aa852f8a5e05e493e4f7182ee35d48634e7b884a50fc21380172c510c9e6878b63156628eca098f1511ba01fc32b830d1ee10256629809514fe2adc1ed875f100627d478288e70b823b1c2e18483120a2cbc522860d1cf62c2204ac75f064e0252863c5b91c150c9e7828d53064e474456a904d8c1a405e39191ec864f343c7828ef10b8643bc851913b064d314e3f08063167e314c59e452f8f5e0a74a9b852f0e99401e29687ad1fcb302ca2e4fcb8df61a4436f86e11b7212dcace892c9f3b1094ad24f718bbe42dc5f04db98df61a4466a86df20a212d42434c538df61a445d889f51c1238e45808423071237ac11886e1179a1e1c5a091b7245a19d46dc4a318d221bec71684b71316271c501929518a628c443591231ac93c565b28a571e26304c542432787b61d7c37d924f192a56644fd832710a24f22693c3091a4d192e325855a9c730c2446e49779f7a16e44bb4d4786d623cc687927b252e0d54a6785de9a43205440883fd0f0e3ef268ac90506552e96a5c8b0e95230414a664a118e3e467a4c1c71f189923961888fe481bf3144987406380c6037c416415b8456056695a874881bf018c0ac8af716de2d440ad86910d322d9c5ba80df08c71dbca978d4d07e71afc36540df96de1a445b38b2116862dec8308c890c9a27d406f966882b7018c0ac8af702b62dec1f988e50456506c006880708c6037c36684952355239647286f909161afc3908b331522348463a8b750ede54ea472cb21161a0c445a88d4d16ea2394b3a8ade91cb2dbc115838d256a1d240258b330e0631d23a4c27304de0bb412a462783ce0dc46ca8d47004115de3138bd9100a1d221f9c06302b22bdc5a1815b16f62d441f985770702018c5a18b5102b22bdc326857713065804472498396a2196c32b8b7517022d9c5a18b6f150e2afc30b913708fa260c4b48a1093071d443c48be9136e566c84882908aef2c84586831111be1f7c63188f91b2a2b7c1c68a1088c720849ca8db487e7185c0ac806316de2c8457b8b4317022d445238abf150e2d9c1f98b0d08c60e045868ba50aed23962dc88e51a2a50dc31b85bb0a5a260ca1d94a69a2b44f42158dd0974b2c8418b8319150e291c5a18a1112c6))))) (q (q (q (ReplayFast.packedGroup 6 0x25b4685889922763c6c6cb8031027203cc04c804910aa21ac181845107fa10346468b10957b079c1bb80d301fa00848ad888f1782342c55e85e4995b02544b08a031c252af636a85dd10950d4604a871f02d2258450189f5138e246c65684d7157a1844718882712de0da41c48f0f12c625b460e889928e60d42787c827095e1c7c63b90ef22e20d4666a83510fba2b345508b0e9c6336c438f8d711aa6258c60e8f0f22412af6257871f0fc2018c1c98abd104e38c44b18969183a342c21e894b261e1b9c85885e50cae556c0008bf49c6312bc63b90ef231a0dac1a889ab135a253447088f92ab638c489d8d4524f6347632b8df686a312bc98786e71a3a35142f2865706a255145fa518da1de31dc25790b122e326ac4a688e12ab638c489d8d450cae196c6fbc59f1bed42c625786e7046237ac68c8b0e957b36c438f8abd21622c444b18c1d1e1d42c68778db1095e135c38f8abd16223c3c4d589ad129a238447c8e311a8a49ec32b8ac7151e293c93a94fe9e1f2b1c52784af261e1b9c68e8d452a12179268ec9750b3e347255ec39309ae1c7c55e4cad8fc2018c04a816912c227d45018cad1bbe384e7098db1273d384eac7939c9bef49d43ec4ddf904e499468c8b34995b32b46b880d306ee079c6ef896312da3074685889911da4c3c89d90b11b2e04e407b804910aa2f2c34e830d0dc207c47094ddf9aa635c65718659251a37da656c6a5104e35c44b8897518a22fc47a68d5314b632b26b8c8271ae235ee4b688991af535c64138d71135632e46bdcd191bbd35c6413913b0d4a3d346a98cada61e31dc5708acd1af617047a290a31ff1258668780951ae2258457d8659211a35142ef80f315d2129438e91711e9a32b24b0cd0f1e1e1c0c37c8d71012a25841c99313273e196484685df01e612948c691718726012c3068f5122e214346278495012216929cfcb371cb22c42989c30906d64c4c9ced265166d25860b48f0f0e0635c47828961265f354c6fb49619a1e44ec184836b26262b1c4b08ae2a627343c479865924321b542ef530f896a547a93ed5c91cb22a6a787c1691e0a31dc6b88e091a1e252478784af1a8a3354746955b0dce195c32c869b01e608c45fa8dd516213c3e04a81691ae23c3c1c9871f24fa4c2672c8abca4fb02540b48d711e1e49f495ed04d15fd49f67828c771c1225241848f4524ca572459b86590816351a787cf051aa63c3a890cf4d16213c3e7828c771a1e23cc5718a930cb2177c25b84b5224637de7a68acc9ae305a404a8d71152e297c6fb870315d2499456589611e9a2b924b0c1e71a1e23cc4498a1901fa379c2f2806b026e196c36a804906b2258442a4df79c123c144138af90b82448423885c30e3e37dc9328ae90b3e1b143a78efa9bef287c52f8d0f1596079c0648f4d15ca03f47468e09112628647a280fd1e1d35c63f08063012a209c44981691ae237dc3818b3524ca377a6fbcac31496382468789491126377c1c99265166a52aca7884af1d1a195c89086e717ea08c46f58b0e9bbf2b8406983771b2e56fc0798423191935c604a81691e0a17042388df70df21c0c6ef839324ca35c48c6cabd15fd377e7828ddf1ae30f6c6b84df79e0a17046a98c7707b637da890c4b508b61b7a6fbc4711e0a428c38f8df7072649946b88abd1a1e44ec70494db15fe196c66a8e8d08ea59aa6fbc71f1e0a35c46efcf4d2b3d35c64738ddf1489095670a8aca82d31f840318b3f15d605a44fa8a031ae21e4412a8b469ae336c45a38aeb04ab209c5a28df7175d05a604a8b3f15d623cc4a48d0f02d21e445a382550e062c9c9328d7084ab1f84031871f167e1e445a38789168214bc6b8839324ca2c9ca8084af09ce1384022847127321b241028abd04a935c63c38ad306ee3d345808d71061248dc5f34d7195a62c041848fb10dba35c27cec08f189d215e9328ad28fa34134569440f86ee079c34687d108a611441eb83d9081e564a0b4c0950fc2018c59f8169168e5784593904d0cb22b4c0f38689130e311c890416995d60e5c30b8827168a37dc42b81690e062c9c9328ad306ee079c7c387d123b13e1e1ed8453146324646408bae82d3196c32b88e714de2a9c517816915a61c7c9328b272a0212bc68e93d682d328c41ed837703ce45cc48e830324ea2ea47c380cf192e27ec0b48190923b1f5448e845290af209c6fb8b4507b6215c3818b2724ca2b4c1bb81e7175e27e44fd8e7510a24e7c3464f358b3a1a1c7238bae9bef2d143a787531e69215e6878d45104e2d141ed8df710ae0794344898919022ebc6b7874f1e6b2d042978fa51e633e747b88e989bef0c143b38f3490af0f6c42b8d7b8eca28c62ce87d31e622eba42bcb2711262a9c51786a5179e219c42b88b9009228c458084231cb20e24569836106ee079ca9a4a319c12239c5228f450431025604a8d7b152e297c50f8af315da2bc4b098afb0df6426432c8e2d1bee262c8868a309bef12d425b8a1f152e343c704908d107e03cc1188bf51baa2b926bdc095231a35ec5b58b63283a58546fb8a03251a206458383fd071237442dc85bb12b937de5a58ab314762d8c4798d0f2b7a177c39184b7096a448c58383890fea18348f18ad883c7078c3444d7ba31a02546bd8a33155629cc5a68b550d221bec3c88df70b3e31ac3b0925b1316) (ReplayFast.packedGroup 6 0x474444d8d7b0e46329430688ff0f0e1e245bb8add29462c2c40183711cf227ec32688511a92209247fc6fb11fe200c4fa89f71de238247608c9525863adc3ea48ff8df6226c8e88ac3161e2b841b881e7123a42e41818305131623fc3474d7b8df634ec6bd8aa316624d143c4898917fe21ca78ac31510713c3e6658b63160e2da45b28e1310063c0465289f70c1a3b044db8ad9150a3c542b58e789d371f840318423272a3a6c15182bf2a293a6e3f080630846322c1e193ef28ba45b2709cb6316d2553459644d39056134c3f080631c2600c2269c82b0b7600c46cf8a5d0fc2018c1f4838f283e0cec1138bd90cfe5434648854f2c8215543f0806302ee16e4a2a93850c66257437d904d09a5367e52e87e100c600c46cf852f0b72209c74d90cb200e3c6c863801300c255dc74c80a3007a243c7874f1b8a5e0054a1f8f709e1f25ec1c787232731367e52e87e100c600c46cf882b1c270fa47e84d9f8fc2018c0188d9f0b7216ec9f84d9f9b3e0fa4787888b06720e447094f0f9b3e0fa41c7822706762f64ac18e13ac82323c2dc94551c1610d26cfc5bb0b720104ae34d7180de35c26bdcb35183e2dda6b8c06d0f052976206803094b32cfca138b448cff4adc03981712a1918be11586cc881b1c7c1c792da82d34adc95c833b045a038c03940f18ede543c04ac6cb01e21b1a018c7e100c602540188b3915da05a44138b53081a2c0c1848aa115aa0c9c9329484864f14bc1938427200e4e8a206c82716a6108c1938b4f290a35bc72c8d9f13e90c9e297922d1ee24e8a0b4c03115da2d3404a8b5502d21e445a98b391a3227d47828d5315aa27bc6238a73155628cc40888130cbe1974205840d0b762ea45818e5921462ca42dc85c1003e11d40f7883482d300c45aa809516722bb45a68a73155628cc3f08063072e2974193840b06120dac0b48b4f0d3219fc5018a011412239c47990651366070c4289059252e363411c82371072232c431828920a90efe31783be864f00c4193809494631c0c52c43279ae22c0a0b4c76f0b7205a47da949517b105a63b785b921a216ecac694f6806302543f0806302d200c451f8a7f156e2bcc193882716e20f6c5188b6d0ffa27d44fc8f0511ce39d476390a317fe35ec3c3878f0f1a2ea47098b090612291446e906503ee20d2709ce59236e4b9c5974d7b80621f84031809502d22bcc193882716e20f6c5188b6d0ffa27d478285c108e227dc76088e71af61d4c5848a45041a1b2437c90350fa528c62978a31084e028c3d68dab8a5a302c9c24d7b95e6209c5b883db156e29fc51f842314622db4a7e8d6f0ea627d44fb89f91b563c147608e7501aa3b1c72c8b2f17fe38442cf847f0cae49d43eb4c938cae196c437884712ae490439b873104024442518c52f245a3dc405143278fc2018c5b9832714622dc468c89ef188e324c66e82e71c2528c63c394990ede1d143a38529052e35ea193cb7314620c9c5b84a3196e628c4323876f0b7216eca7b862b0a524db2518c65914fe28fc3528a3116da36dc5018a071e0a343c73a92950b82428c7088ffb24e6377e1868ff894631dbc3a3829f27091efe184836b24f6273c196886f0d361a748ae40318fc2018c04a803114ba05a478787bf1bbd25de0308edd12ce4aa23dfc7e100c61e1c35287890f7e25dc57a852f146219cc8434a318a5e20942138e31218925de3c987950f0e0f6c1b592511e0a23cc6878977013e026c9e491190d1d25de89d927b0b820c241ed836b20f60334012937b10de24c44bb864d104a0ff494b8237210a1d9c518919c92ef3abc93984890a8a3cd23dfc7890fc2018c3c387bf15ea2b9421185bb12ed1efe9288f051292354c8518f1b013e026c54991d90f7e49f278dd2511a1e44ec78287930f2a1e1c78d85e30bca193425791b72b3e499457f4f1b87b618940ef8bff037226244c98c8110a24be45d74ddf95162b0c5258af90f0e1e243ca879316ee3c6c587830906d6377c4798d0f24f64e2446e86d72bde040c2f24ddf95f22ddc78d8b0f1fca2b845458ac31496262c5ff886f10b2377a858c3d721f9377e4fa8fe506d60c246ef90b1008e12bc381859f0c9a139c4128947128a0ff44938bc10d3645fa858c9f51316377c381859f095e3514346897503be42a64a590cd10dd3f9607e8e81246e456a78dc4230b7616e47de89909e1f1f840318095006229744154e138cb234648f189f513de27e47828d0f188e39d4851913b211a345c5ff90030c49297641387870d4a1e243c8952914ba384c3a2947d17b938c62968fe49c271dbc413871d25221b1424a94e71af74d94a964d718e3e0e249848f4c9a3b46a41514abd991a43f24b0cd1916fd0d4640683c525fd00c64b08a03138e262c0188a9714be287c55e8ae906a2209c57c87030b3e1f4c3478bff1c221d940f28d1c957b00c450f8a5f02d225844fa898b1236025455e882724ca2be456581e70d1e3d345728a19191a23fc656c767237d3236203830308a12af6018896114060d466d88afa80630d44381835102d225844fa898b123602543f080630062377c41387e1191a0c241b58abd2152296c5498ae107b62ebc9bd8bff0f961f343b387650d0e112c5e78657080e2ea2646c8271af64cba018c35112c2280c4c5891b02d232b46b88abd03ce0ddc0698d5312c6)) (q (ReplayFast.packedGroup 6 0x16cc7d4820907ce462431e94ff268952e60bb842714c1257e018871912bd355600e8015099e1ecc6aa495f83a652e4339803112be16eca7854ff8722278aa7ec38f2929257e00a943f0f66257aa78c1d3297219cc01894f129ef1ecc95554f1802e0102a5cc1d3006253442dd8719297106760ce81e8a9cf1a4cb2454d1884a48d2a5cd4b9002a00c4a67c245273d52e60e98031295b0104a2d8c3d246a005aa2dc7b109921bba9f8c7190061477e4798d8494c3023c68e496b8ebe4752120c5df1605074e120803127e216ec530801d0b6618cca2d808f03a635d43dd895f23be25aa530c5bb048216e42d98a60a94f15e45a054a196d61c2459b545b802a0a641e18c3d05fa1c5c2678d549a3b34741e1544d85e20bb437842f385e60bdc37853f1848200c42c28589266d4bbe5788b4b160e1edc56c4fab8f162cc27d4cfab1b663ade0378fa88c9714b43d48c0a8483090475b80310c96024c048843504a21c649cf463b8c7618da926c5830afe371a31dc63b17b24d94149c29307813adea2e864b8c9620aa70dc5b90b76010261ed3d700ca3004378464b80621c6412080310c9630f475b8e1b0de13ade17e87ba9c3700c4122864a987b4b1c651829f101a0f040b88bb48c9716ec38c85b9008118f609081ed03a9010602080430de515e69f88b64848316cc31e80310482131470d42418c7a090401885790c9651fc2dd8ccb28b64bbc3fc8c3d13ee27bc4db8c471d6e1324021862d077a0f0c7d582750412462480f955f1e0649345a04eb78062386e2dd85b9180e0232325cfa1077e192a2bcc63d048200c42dd8e1b0b72023424f944d0efa528475b85790afe157495b8fd0a9430904018863d1c361df42dc849f0b76023475b85790afe157431b817100e60a4c1dd950b048a1282a26c0310c7a16ec120808d093e51342bc857f1c261c64a5054a595e20c2458354a1a73e201c7ad544d8b7618f40468eb7980e00c270dc5bb0f5216e47de808c8c7b18f441542fb8de61bbc17d87ba9a631e2c5a0495f8de2093c104895f267d25ae37b94d10412257a31ed47f12d50efe31d936517b218f45da8297077d25ae018948527da1c642dd83b70b7251346038245094a1bc43c387bb011e47446ce82f11a620eec1068e1b078a52541b494a11d6e25ac1848afb28122bb24b5c96b28122bb462c8ad49d6f2c0c5888ae516162b3475b8db6a9432ce45a38b0128131964a0454958fea13d413843b7a7ee1dd4294880d076e18daa42c3891e4d4fb69f68030a8ff54145ec542796022bfc5858b070d2631aaa04cd112b1d4fc67778b30a7db16ec2dc9344a7af1bcc6f486eea68b1c642678c07268909062d9824110554e262679389181d0906018871104824eae9cf824528b94ea62c1857f0ddd4e7e37885870de54db69ee945c848300c4388824126d94e7699a8171190e1b149ce880c848335249cf933502ee0904a3f539f8ede4344362939d892a4d929c4ca410de54cd631b8db30a964cd29b6c03126cf1c449ee85bb0b724d1626780410de54cbe50c967c9c371c8c1c98e1aa31b4c248c65313810e0d828c6cedd23194c261c48e5aa5cf1a643994241811e024ca2a821f04814a3e1848fe29c831a4462d8e40a4fb38fca2e525d9ae20b3a928c2c704e53d267a48814845f0b3411751d9878647462dd8299237f16e4045518d871237540328360a2e31b2416686c4974b2c445d28b08a2bb0c241b59252a2b70e4c4b75157ac820cfa8a7d5330d0d1e16037806d0f0905ee0bd8b3ea26b290c5418abb17a1448651d8a7b15662f42888c97b25ae25f2866d5710781432e08d8edca18f2c1c56c8af106122a822d2cd1915c91546286850b0aa2169285ccad315d6439458a508791660862832cfad15a540d639191ee9fcb2b4c1b88b009f6b1c7c1c7815a837b06f45894f71964a41f4b178b469e9b36145754f1b878e246c4c5905f089640f488692749e1f01849cc4eb789ee280a74dd4a3206e1a326bdcd7b168d3a5e3a788072751396e20f8e969c2720342ae93649b0b0dac6c24d9f960e1d445854d7ba8262dcc5b58b372d0e2de26a5c68d19ae3d02669ccd31b2d352631e8bd9190e59ba018c5b300610fee1788270859f0b3c1fd4bdf822a318252ec03f00820d8a1dfc3bf292d22ee8a78d528cff0ff494744d397be170a193d1571e8100c63f080630c2e00c418e867f16722d342698a5d1a5e2d2c3488327169e209c665961b16a64d9c77d89f513ee266c2ce85971de23b044db847d192a4c6c5428c090a3607cc45d4c25841a1aea52cc3710211247678288dd0b820c54189925c9137396c1a948038a365294612467f89a600c43f08063071e226c33f8fd1100623fe2118dd0913700c41c78d9f14ba134c4138ccb167e2cf45a08b4514b21bec3c48723194a4d143068891134a27145698bcd1e9a1f540f3823116020bfc1388f4f06e244d233fc031071e367c52e87e100c6134c4138e9b1006507c19d820d044e19fca86806f02ee4fb4b2081e91ea2384c19d80c50b86258c4b48f05183a2fa44fa8d4b1cde32545b648038c2e00c46cf8a5d2826134c4138ccb078a3c3c4018a3f14fe2adc5b68b0916e253f46c8848308fa27d44fc89fb1eca2cbc6878e7510a20c541898ca50c1a53845ff883915b6195c437837103ce3232401c38f0df6) (q (ReplayFast.packedGroup 6 0x2f6c599922114d22c32910c3112441093eb418daf0c661ecc33886750ce6573458b9681049e593ab40c7e313be41a4a698b0308524e9aae6c64d2b9959562cf84ab1b4a56bead7868cab9b1f8c4ee8d0b2ae7177c25294bc849f484c12794549b5f16b433896551b5e4d7e3198062a0df12d425b836b233608dc93d892d17c24f9c83751d98f121a6471684b5096e2afc5238971134a178c5e680f304622fd41b38b0c9e972d9c3a88b6f0f122afc5238cbd13663d2c3ae875b000a017c4338957119e0a248ec50c1979e411691986869b5f19c4b2a86331b5e2d345a78b170bea2bb26d7c5ad0ce259543198a810c2e1934b4084d707361a946d78b8b0e0228fc53f8b6d2b0e2c741e38d1f194e0c2c74989df13ba27a44938cc31a16214434f86a1232e0cb42f180cd179620d445988870432041c1ff8d8c9b5f18ccb2a85ad150219343f189df13ca27744f38c5112022fc46858e7518ee177c2f1913b200603cc6d78af51d722bcc987942f096e08c45fa965115c936be3268d0b0bc62f0416990ef1b5e2db458f8379078e12dc25a830b1d26329c5fb926f019a18926d7c64d1a16178c07986171b5e1a645e684b7096a55bc1188bf52ca22bf26d7d587163a0f1c653830b2ade3a4c5fb845f0d42033441a8839110e227c08390c107fe5732540caeb1b5e2c521cdc2d317025a4c3f189e71cea400c4f28bf11d82277c65e89dd28260e6c57a8a5f143e3ae420a8ae715e62bc4576935f0dc24144987910d060a2704ab9439b8fc6279c73a900313ba342c4f28bf113be330c6288cbd28262a045a08a4315062d3c5b28b6d163e58248778379078e0c2c1cd8bf695031f8c4f38e75200627745e089e517e23b04a09968f150255bc58d4a818fc6277c6618c51197a27746e98833150229cc58b890506160de48224a819a1644ec540569385a61094b48c7e313ce39d480189dd1a1627945f88ec113be32f4a09969115ea297c50f8eb9082a2bcc5788aed26be1b84828930f087a443425b85e3060a49d44e08d6502022f2ab48c7e313ce39d480189dd1a16277c6288cbd2d222d045218a83169e2d945b690ef0bbe178c69e84b71fb612d46b29135020246145e556918fc6279c73a900313ba342c5e089e517e23b04b47969114762d2c5b185df0bc62f3425b84b501e62fd41188367160d5a463f189e71cea27945f889df197a1d44419875d0eb64a9c23e85c7169a586c71e8d57221a165c6b289390971171e6e982130fc6277c65e8751254e1d6c3ae8833072e277468589b318a244ec2ef85e3120a43bc50b8d650202231c4a785c705121e348ec568f94de2ce459e8b3f06f2374c950878904263f2a910d22112c95956b2a9680a443129438d9220ad0316b4338864d0c665a0403195a52be61f8c4ee8d0b1ef2387459786992b755a3638a94f6ad071be4a7b55718fc644dc4f38e7520061a1c81b95012ae25a343499682ad1b1d44ab856839c3a2ba43f189e51296277c6289571200a2a046e64bdb96ea2d9c5a18e1117b61fcab40c6730ce219d4b27cd5528a9476639b964f14e918ce212863323b147a659c8b2723d22cfab3ecad32a0235e261ec08f012630f49f142bd857a09b2b3cc24306cd4d061259340aceb109c412516f8c1245bab39c04b04d9531e21494c6a3f7012c8fd4bf997f21f8ab35cb6919c62dc272ece5d051d59a63c39228a3e3510c8f84a8d8e422a329e8c42927a1599e3138adea2e31c4c8b85625abea5892942c2250d9547468e89284a353109c0bb91a8a8a709d439b4c038e62300ca295663a94a2c1c5b1926d0f124c3ab2ec75313ee26dc542402183ce0dc401056558f664aaab28c42906cd30462e48c112481593e2b49240ac931a4cab756478a821a1a955c71b2555590e5bb869316d158ee3838af0ac633c5c406562f8f122f343ea82af2361314e62990baac532c4c58d93f3162d58960e58824ac3322dc8d842d78b3e0acc51886910826414436f82d71aca12b4435560b8d36582ab0ac82106cd44be8978d2d233958061c18360abc357845b655ef8dba1382728c22d1ca157865a78b3127e62d92ae6caf31c022c72ad2c7012b4957266438073101a0b2c36355c7884a2092adfc21f0d9556de70e8b2eab5f077c93a55a99b422fe65fc933cab4f0e3496d55a58e1a2cbaacecb63179a2d92acbd3730fcd564e3868b2cab1f1c245b3558d8ea644a26abc7511aad560e3398675010955de1249358aae32d9c70e8b2caadb59145675337aaaa16e42679336aacf0794226555f83ce2b62aadc46b0ddd55563d89650aaa705dc31e51eb86120f6c8f5554f84964e628d6d1ad0aa155360438366aa930e244b7553b8ce619d400b515d87b64572882c3db175e0c241b59104aa6b1c8c2a855339de23252a96c013002e00f2a8fc59f13121a3a731d60725010fee7878de907f50196a34842d00ca398a4f8c9f111e1519658783ff28c954560268fb4aa1f181c652550b9cca1a32a82cfbf13ea27ec47388512a0a3c7aa32cb23161e2b8457c946516a50f961c783e4995f0d5465793beaa13246c4fa8baf1e3d54161ed832a9cab395466a47ab8f564aaa4f9c7a913e553c626793d6a973092c1c48e4d9c9a3c9a8c4d3a908d64f5a7d4c74f0d8a332a4afc03103a6257c0488675084e05dc9f188270b7652e400e83bd0786) (ReplayFast.packedGroup 6 0x1f8c4f38e75200627a442889dd1a16178c07994c721b212dc8df92f306d24f32979c34305a64d7c82f92f2a6bf37cc31252f381e603ec5368acaa37f02a48df50d98fc6277468585e301e62bcc7498a6d15b536e63f189e71cea400c4f4885113ba342c4f28bf113be330c65e85df169a28cc53984b395da44341bc83c7061635ac82f8bf7041a03342598b4b07e71dbc1f9929089671a442594631849e16b43388249087a0904326852f00c61f8c4ee8d0b162e178c07994c70b7216ec4ad45778d3a273a120c2410b5a193433882d3049e14bc03187e313ba342c4f38e75200618cc4f488511782277c65e87af0c622d345198b03221a0dcc1ff8fc1046e1b6c9918aed08c615dc5a594570e9e36e2318c03b0b5a193433882d3049e14bc03187e313ba342c4f38e75200618cc5e089df18a21ebc33a867318ee436425b84b524de4abc24986310e9949e62f18fbf17062b941e38d25065a417c85b8624a1b31f8c4f38e750c9a44344ee8d0b0bc6277c6288c77007627a44288bc113ca3b0466187af0a5e0b4c584837307fe0c447e08103020a36bc57984630aee2d8ca2b8fdb0e9e5954af185970ae2469a6d7c03b078e36348f9927920ed09062d6864d0ce20b4c127852f00c61f8c4ee8d0b13ce39d4801863313d221445e089e517e2277c6618cbd0bbe09045a68a3314e60dcc1ff83111f820d5488682371b5e2bb42318b4b0d221b7c6dc857725e536e660c8ed11b1e591ca6c4daf86220ffc1b983c7148a0cb482f8d8d015641dc41887930dbd18ce5138b1d162e2bf42ef85e306e6040c0828be10d3a0c4c9a9443d849e14bc33885ad0492018c59f8b870b5a19341698671167214bc58a8253049a1f8c4ef89dd13d236bc6618d0b10a210f2126c57708521ebc3389457253616ec2dc824d146910f62578b27154e28bc5758379078e0c2c6b5832d20be083485b8be104262cf4390929084a72a9c5178b0129ae0dcc18887eb13ba2f047e08355046e040c0828be108790926129824f0b5a2d0c33887af0c9a18cc4a294bd094a1eac12493590e362d9c7778b328c67342cab98b5084a7093c129935f0fc5094e6dc89e51296093c33887af0a5e19cc86c8b1729ee2c0c12986330ded53de33889dd178227944a5867306e60ffc7e08231149218ce3788633094a2d2c777871b165143664ee8d0b0c9a55ca6dcc5ad049e4d7c2978b150fc627745e090d9094a36e29afc6f90f5543663d78a4921b208c458094d706e63f026dcc5ad0ce236be59c864d206118ce90985b9099d12768308f2a849f16b412780310e3253da127c6710b5a093c9af8671049e36bc2d6864d1b7218cc5a68a33155629cc59c8b4f2c362e3c38089e513ce3b045f88e751c7a4dd45948b4d171e277c628822b0e4212729bad10d0b3e40f451884ad2b5d18ce6dc8671049e36bc32686330df21c043868b2f14d205661158b0906e61f9c4ee8d0b2cfe0e3402581588c6736bc6dc86a5049e0c742d682d30c9a18cc5a087e315062aec5b689dd13ce342c73a85e30bbe351488680f3096e12d471993d1161538ce3f189e71cea27746858de7020a040c5d4887d125e035c0089647091118ce6dc8671049e36bc169864d26ea1f8c4ef89e513ba279c6288ec11a1639d463b85e30bbe44ec80195cd0c661a6458481051c6656daae6c7e313ba342c2f180f327a118ce338824f26ea19343f189dd1a16178c4f38e752006177c4ef8c5118ee27945f88ec11b721a946d7831d05a6537c26b95cd16124434b27863315f9593e25a87890fc62774685913b13be314463b89e51d82249c18c831717962f8443d892d01f6035c9f38010ab9b1f8c4ee8d0b0bbe178c4ef8c5118ee27945f895cd1c67135c3f189e71cea277468589e51d820c74b3f910d2bc6165c3c687d905fe08ac390838d1c65578e3f189dd1a16178c08181051bce44ec2ef8ba910de21f449e80d7097649cc00854dfa276177c2f194df020a56dcae6cc2b2bc62f32adbd10d165e40f425596550eae2ab29bac24f0b5a193459f92219ef212dc25a87e3154e28bc4f289dd17e2342c5e682310bc603cc5fa965116013de621e93749b7319c412785ad0c9a2e04a0987e313be27944f38cbd1d822fc473a90031b722d345198b39169e586c5a594012d0e443471e8d5720a21d4423e85970faa12e418293ba9b7316b4326824f17021f8c4f38e752006277468589e517e2277c62894131b5e0c74169886118ee177c2f1913b1b722db45b2910d18563f6c7bb8a6916153dde25a8105020651dc5f08763042237326dcc24f170216b43f189dd1a1619346d7831d10c2178c07985df13be314463b89e71cea400c4f28bf1282636e45b18c2b096a2f345fa82312ca22c1a6dcc24f170216b43f189dd1a1619346d7831d10c2178c07989df18a231dc4f38e75200627945f88cbd2826185c3ad8751106611f431993d1100744ec4d98bdb124e0c64188831700162c244ab880315092f6e58e8afd18563dda430c7e313ca2fc476089df197a2d0459f8b3d0ea2374c4198789179a36e43ea89c1126e0c144304bc58fc6279c73a900313ba342c4f28bf11d82277c65e94132b7a56dc7bc810d23d2177c2f1910d0eb630ac25a87510f122f343ea89c117ea0c145e2424fad1a16b412786711b5e18cc5908b7516ce1a4c5a887b30c9a)))) (q (q (ReplayFast.packedGroup 6 0x2db458e8b6310661d44b26831106322c24b0695cd0f0e324a3dfc2f50ce20b4c04982410c2e14bc21287bf16de2dd47a58af7178a31d4381904298eb14bc2ed809316ea3f2c63a8b32a0873f2c5994bc596de1e2455f8a87148e0e5c5c08b670ea22f1432d86571752495c4e290510fa61f541829275223643bc63189b8978b2e045b786990f120e5c7168bc523b13d2e1f491d0978b31445c090ef1e951efe2978671012609045e287bf0e021c3493c47bf978a109412095c705ee4afc3c382f50a5e19c43f189df13ca27746288ec11a1631dc89d904325561f8c4ee8d0b2276277c6288c7713ca2fc47608cc3084a4afc29785db05a6023c049914126be2bd432d865721de45b457a837916161efc7a283d720ed4d7e3f189e51d8245045f8930f13ba342c89d86a505a61a6471d8c2b25e7196c423893727ce3ad2955c093156e2db4579865b0cae43bc91092799f962cba910d0e31bed410e33882f50fc62774685913b13be314463b89e71cea2f044f28bf1178a109412095c705ee4afc3c3852f05a6178c2ef900301e64884821927916162bd493d8f45299949e62ed82f50fc6279c73a86710a5e10944ef89e517e2314463b89dd1a16178c2ef900304822f14ae3809305ee4afc89d80f32442410c76082d30d323f2ca6f50438fc6279c73a900313ba2f045798b0924f6410a910c08f012632fa821c7e313ce39d45b689df18a231dc4f28ec105a6024c7e595b6978b0bd4212852f0bb619c42d682d3011e024c30b8b8128261f8c4ef89e513ba32f46288bf11a1631dc89d90430f0e0bdc95f8bc517a230ac66a85dd22db45b41e14cd595762d9457a865b2bae2ea22eed4130fc627945f889df197a314463b89dd1a1644ec5e886e119aa1b7c615865b17061f8c4ee8d0b2276277c6288c7713ca3b0465e914101022ea443788b90bba2c1caeb8ae48bbb1f8c4f28ec1228217745f8930f13ba342c89d89df18a231dc5e08f45193646fc8378af0a37f1f8c4f4885113ca3b044ef8c51197a374caeb9347042d2f4655b8b6d16c61d6c5e85043884a3de612088248f7f2f0458587bf15e92f465b68b6315e6196c32b875d21de2f425e2c5db05a62f1426b969285eb16b48218b150ce209042458f790cae2cfc5378aa7145e2d0c5c382f524422d048df87890852438458052218b5a2c543d78d4d25225834575820d16020f1c52851bf8b5a2d0c5c38b15167e29bc5538a2f16822a043c490e1272a2c02870c3730fd627944ee8bf117824c3c9374d998f121f8c4ef89e513662fc471e930f1b06249c143954685eb16b45a18671170e410c58a824109163de432b8aa705a629bc32d886f10b22cfc51785db01262cf43f18bf913ca27743d7894b17825834580967b1b2a49bc02384551b321354593804b2182209417a874ca1833acc9e1504385a616b43388b3f168609042978bf90b5a14bc5a0809315922c9c7e5c7211a924e725fccb3f16821e245a18b8714de2a9c59e87e310c2374c3a889e513ba084c5fc8ec117e22f047e54f799ef219c42d68b3f1686176c1698241170e10f4b0687af24422d027bcc6710b5a2cfc5a18b870a5e2d047bc8425154e28bc5a187e313ca27745f88d0b179a08c488f8b011ce20d9a820c9df13d231444288fdb1eef48c46da46758cae196c1b987e713be27744f48c5112022f04685885118ee44ec918954510ca2ea443588a102ca19d41888fc11c6636546dc8d649c670f2422582a9074d36e643288810fce277c6618c5100ba37d484280d703e235aa6dad54524ea2f3c1e4844a8ceb1f9c4f4885113ca3b044ef8c5116361c1c7ed908f179e4d1c3b18dcc8ce70f245e74671848248d42ed82f90f66024c37b85b92556133a120c5ad0c9a19cc33a82411d3254ec0308013002a00f40218671006229244be8db526aa36e47368e6f1e063c044fc968508e239d438b90429b73209c3384db58e224f5a338c6750ce6090400a953b0026254448a80330ce24e8c2d68e990c9a36d46dc80a31eee39b47198977250241843128f2a9c6716b474c80a3002a004c0218951122a00cc01e8373172637d44ef89e513ba279c6288bf11a1639d42e085e31a8a177c85b910d0d0e2ffc23892732c8e5a1425b858d0a121be47198ff9091208d4820462586164a7c68f8379078e277c4ee89e713d2329c6928c511986342c73a8851065a178c2ef80cd096e18940838401110e36348604f77848236d46dc86730cea028c33986751eee3b740309614a1b331948624f778ce619d4954953b0cea19cc00980150e0216b474c8b8f13ca2fc44a889150ce24e8c32689dd1a16178c08185df096e12d40828bad179a25f44f38e75178200cc886926f250238cc9aa876f2ad220349b2881d21c138ce08184b7096a04145d68b8f13ca2fc44ef8c510e021a447ed8f770f2a4b0a6dcc241103a560a127c0370c49090612782410b5a00c4548c7190f5518c65c789dd1a16177c25a89e517e21c0461585e31eee38ca259c9df13ba249c685869d0bbe2a442f14241848220ba21ecb39170e094c58a4249896e12d493792788483093c12487af0cea19cc1208b81049b1dbca589454848310f41248631049e090412685ad0c9a14bc33880630fc6279c73a900313d221444f28bf113be330c65e82d31b7200ec86c8b4d146612ca86cc03b0852) (ReplayFast.packedGroup 6 0x450443a84831dde37dc2559400a0b74614244486d8f621e1c85d8c0d002e00544bb93552a5a0dcc4be875125421c1c8d384710b1a21b2746c0170e2a53c23d9c7b31b5f36bcac78b328f6744dc01481a905ee30f43f18b832ae227746aa8bc10f66075c34281d5234e48a4079836f082935566cf9426987b2ccc2418b668f671f8c1b989df13ca279c4f48c51129639d442890050d1e32342cf90fd21de2ba217bcb43168254046ab8b3c849b3a6400b80152d0a4d54a73897c80cb16cc12085ad00ca00c491a82f90b5a00c43d9808f0126515437887171aa909262528eee80cb092403285b316a1092641785b3048230f417b8249049a2e042d687af2c1a019459c8b1716062d2c5a687e306220ffc1b989df13ba27a465e8bc110a20d4c7469454a0070fdc75990c122ce1412746c3ff0d220dcc5558a33011e024c24994b1259e1d3c0c18ed11b9a12146c793232c32218a61ec24104921ebc91a8c3d05f216e437b85b31d193dde5748eef15e13d2e58a8b1b1dde2c4a746c09326f909262d982489b5f1c1cac94c9397061f9c4ef8cbd120214bc7008bdb95d21fcc578452f96261fcc58d424985ee01940478241169e2c5c2978b4d171e1c044f28bf1179a08c45ed84290bea09245764bdb969a2d3c5c789df0d32534c581452f962e024c91a87b308520be458185b906e60c447af87e720d248ea17bc82f084a090429791b705ee0f0c2d994608a5f16cc1208f4b17062f6c03294d119261f9c4f38e7513ba2f044f28bf11d82277c661852f05a6024c5198aab14e62d3c5768b030d32586c38083090dbe41646ce8b4b1f962ca42cf937521c612b41599187211648826cec7010fce277c65e875120ea5662649c24129a201942d98b4c97b716b403290ae97a3012c0ad46d78cae1c0434d869d106a040c7468ded0dae4bca3dfd2f3223d19c632d923c80cb019441742f58fc62774685913b13be314463b8cbd156e2db45b18af317a2171a032c06505ea093604780930f5e093217ac5ad0bb619c417a87bf00c60194352824105a6324c5c789df19862f6c6cc8d9d041a08acb044d9d848251546ce882505f250f26cccb8f13ba342c89d89e71cea27945f88ec10e021a643c48ac90bea38f4615930f22824bcc2f1910d2c9d2f6e2d685db0ce20bd40318b8f13ba342c89d89df18a231dc4f28bf11d821c0435282d3153e4e2c58f84d70d321e245e68c2b261e08c497985e301e659445ed4c9389160b4c51f8a7f16da2c74649870d165e36641158f9328362c241b986330fcd366653f8a3f05a6023c049958715e61f9c749863315b62c241c3804b07f65832649cb6d14fe28fc2ed82d3011e024c3f189df13ca27744f48cc31d8221441cd863322362c22319c9dd1782277c1b983ff06223bdc1aa892702061a7c3509276873729fc55b8a3f2b0e2bcc18583c720be55bc6b58bf70d3e1a8410680cd106a1b1c5d4874f0b2e1e343e942498b76410a032c5ad0bb619c43df806317021f8c4f38e752aba185c16985ad0bb619c417a87bf0482122c0318b8107361ebcb068727049215c43f189dd1a1644ec4ef8c5118ee27a44288bc113ca252c4f3808f0c66196c32b884710de255c63a8675160e3f6c8bb8aff104a0ff4401836926e6012c03246758cae0ffc93780070ce931d66288c7716362bf43488fdb06e658140e1851f8626326c5f0847d0a3d18ce16985ad0bb619c417a806304821ebcb0687e313ba342c89d89df18a231dc4f38e75178227947608cbd0916177c8868633094a12d425b926f160e536c3488fdb17fe2ea493a8bcf0ec61ad43ed84710b1a45f22b8c7e313ba342c89d89e910a22f044f28ec113be314455b8b1d16c62c247ed837307fe0c446ca8ef706aa2b6c1188105020619d42ef88030b2e12ac2b887d9165e0bfc025838d04e1200e63b8f77175109263f189df18a231dc4f4885113ce39d44ee8d0b1782330c31882491006026c54b8a9b1aee2a7a401c6570cb62e0c7df87e313ba342c89d89df18a231dc5d4960510062bc46498ae490072ea43f189e910a227745e089e51d82277c661905b1ad6495c9a38b0720ee08dc77b4249a276176c80185df049218ca318cb831f7e2adc58e8b0915e60ffc77b927b078e416c62f86751b5e177a1cdc671282616b42ed82f50f7e018c5c087e313ba342c89d89e517e2252c4ef8c5105a6023c04982410c2e31d4615880315762c7c5b28fdb22ee0e6c318865b1752366488dd60d0b7637a4214904386be57ec1b34d9993be314463b961d1616324e1ff90408c630c7455d89dd1a1644ec4ef8c5118ee279c73a82d3011e024c2f1910d0c6203cc585960d08524b921cdc5db17021f8c4f28bf1282627746858c2b2276277c6288c77197a0b4c66a839a90070bd42d685db0ce21efc0318b810fc627945f8941313ba342c30b824118ea30ac89d89df18a231dc7608cbd05a61e245e6914119260c74401865b0102211c45c88c512ae366458d961f0ea22704b17823a90071f8c4f28ec10f1245045f88e3d096a2f34a0989df18a231dc4ee8d0b197a178cae6911f1b3e2c1c35a875b1005324e2ed8b810fc62794760878922822fc44ac941313ba342c615913b13be314463b82d30736196c4238ba912ae366458d925715cd31d63f189dd1a1644ec4ef8c5118ee26cc65e82d3156e)) (q (ReplayFast.packedGroup 6 0x157c3f389e910a2277468589df1202314465e8c7722762f6c88dc24b27952f6e6d78bdb21c7551418583c720be3804ab1956f17ee02b4181869f0d422eaa857c7e713ba2d0459e8dd3041a5924575813b9942092c29d941b07024bec09d82c704d1422e3f389e910a255144ee8d0b13be314465e8b15144e299c58b8b1f16365164b0f8fdb246237b43f9847d1b1e017c32d89430976177a499c7e713ba018476e8c65126521d64358bcb020601aa17bc12505ee0904032955510ea3a360098015295a1c4c74648759aa21c546a4919f10ea4cd26a8c7151a924cd40b68c872c62572243ac16d190d1ece89f83a885ef16b409282412aaa1b3c03282f7148e2a1c55f90bb16862d445ba8b0d16ce2c840d483110d261d443ef88df11b623e46318be91b2a3f6c3f98adf16661ecc1b4944315ee012c38d904b1c351ece18888dd136a237c4708c630fbe214447c83ff06aa420408187330e620a141438a9d10061cd632b85de85ef16b409282412aaa019417b87350f6606a46a88a8315762d3c58f8b0b16ca58741ff83110e0e1f9c4ef89e513ba27a465e8c511d82252c5e08d0b10a23f6c1a99503246208c484088751662012c38d838d2731420618883ff1f0a427c4014f618e0e48126a8c2f700ca3d841b4937306e6367c58387070d26374c3f1820d13be32f46a88aff0672012c38d92509ec3019412095550f6606a417b831d0d9e185c3f389df13ba27a46288901178221447b0878721162d2c58d8a7b160e28ec62e9080a1171f9c4f28ec113be26cc38387511ba64a846ab914119261f542cb82af060621bc42388b712ae085c92081f30e6d3d863f389e910a227745e089df1202314403282412aaa1ecc3678617104a0ff47b08b4b163629ec5838a3b210348c4188835506a618cc9a98103050a08cc34f908107613d861fe87e713be32f40d487070fe6324c6f68579165137b63f389e910a2374c6c789df197a1c1c3a892a70eb655144ee8d0b13ca3b0462892311d022f3c3c7909f17511ece9548013002e0054940935506220dcc3f391e112f91cd658a8b4116022cf42bac31106e647845cc42f78b5a0904aaa86cf00ca185c5c187e713ba0bdc3d987870aea24cc0d487350e3637b239acb831f7e277c66194dd13ba2f044f28ec115da2b9c20a8af514be2b94b1d87349bdb2e0c7df87e713be330ca6e89e910a227745e089e51d8232f482c8ded1b1a3d8458f8b0b2a065824ab18fc10096083417f92ec9ec327a4428908b0e0e2d2c58d8a7b1ec1422e4f4885113ca3b046498e8116962c6c7b0cb072ac60c0c3194e818ea2355c8e187d49bdb31743838c9313fe355658f83ff1615324e01d80371bda29ca62ed44f160d27fe3a88d570eba1f5416c90fc9267004c00b801525024d54862964912f915d617b8b830fce277c65e8d55049a06a42ba83ff0a5e2c7a3d9c5ad00ca090430b882507fa10b40d485790ae91cd691386328af31c6c6f78e1a8aeb0bdc6d7857515d24fe42418af08aeb2e0c3f389e5129640144f4885113be3144aa28575169e2c7c2bc8b651662558c2558fdb0606200a2bacb830fce277c6618fbf20b227a442895451b1a27944a5900529ba240465e852f1926558c1e38d6b06060ea419690fd050e033483b81650f1a227c6ab893285ef2e0c3f389dd162a2d0459e964915d5049612085ad00ca04941a191b708461e1c3d88977035205dc6478cdf078634749b2880704ea081c1048f230c7614e42a58deb01e6044436583690a220bdc38d9003094a15d45a18b7516ce2bdc56f875109ee26d439b45758fce277c4ee8c511a16179459c8aed1aa62b5217bcdaf05ee1ecc6d782f70fd6277c4f289e7195632f462889b31d82252c65c91af200a1cdc2ba90ef0829049603285ad0e6a109c092881f010a4dc49b6486d8b3e079c56841258e6a109c032812513fe1ec4009886c93ff1cd421389ff024929863aa8757121527fe032871b012d049639a842700ca16b409287870f620936009824c83d3244c2744125824a019439a842727564cfa092c5ad0c1e1cd421380650df204941f489ff03d20f047d9888b067203141b4838d14c21f8c5ba8b67187a1a4c3a88c5c94c3277c4f38cbd197256ccae087f316522bfc0108ad083d305c40bc81e9280e0994133833b259659024ffc3e916862ce45a08b01167a1f8c6e989e7041a32e42d1c88b067203141c6802115a5049612086f90b5a183c39a842707fa01942d185b90b76021409289ff048a1bdc252857f0c7605c47b083b903d2082c1068265029a29845a88b0d15ee3a0456f4a618fc627944ee894b1782529c6e992ee8b472d0c5178aa714de2ce474c8b4116022cf4593951d15d61f8c2af87512542168c4ee91a509022f0493d92748e6b090441287b10e6a2984389947f2739298639a85bb04822094032886d02ee29848d483c3077a0c1c103820907da554c38d96728e6b16ec2dc8241104a1ec403285ad0e6a4e2435f8e8d02ee29841e183bd040e471239ac241104a1ec42dc84cf0b761e1c2d68065049a05dc530863b191e0f0c288853304ea082429c86f30df20bdc39a87b396ea2ccca738b668e6b0bdc0d487e313be27946558cbd13663b044a590050aea01643d94575a2821cd45a58a3b165a167c6fb8657095615d239ac87516621a4c3a8873490eb) (q (ReplayFast.packedGroup 6 0x279c73a92f30d12077c394457387d22e242d68c690fd6277c4f289dd1a16279c65c82f713d221447608c51063a0e5c3fb806504822adc58485730ce2157c6098ded246217743aa8757121649d42254ded87d20ff44998c8f030605e4115940698271fac4ee8d0b0ce22adc5e083e9063a09043c3878f175221bc43e8c39104a0ff42d1823d04560c4c19c8be7071a2b6a2d1c7eb13be31444f48851246227745e0835306b20c5407e80d71be90bde1f48b010456168a17ac249024a324c2d6831d10c2504c1f482f50abe0bdc1b98b851b3e4d4458342f78fc6277c6288c7713ba342c4f28bf11d8232f4a09831d05ee2b243c48bcd1342367c5838dcb2b361f544e08305239126863c49141179a4c3c71e86711e8a08e488f8ba9054a4bca17bc7e313be314463b861707d21fdc5b18dd305ee08341fe888b191e06540bc940685eb1f8c4ef8c5118ee277468589e517e23b0430b94130fee019412087b90ae659d43c48e3d179a30ac95493552282447c1b98f4504720bdc85f82a5916a46fa124c125170609043f389e517e227745e08249054a342c4ff89df18a231dc35289e910a226cc66180650c2e0bd437c87010e1a2e2c58490ef0ce20c242b9855f13422fe41fe92971b1a37b473482dd078a17042388c130e6e1d3c40686cd04522f626f6cab70fce279c73a89e51d82277c6619077155a43f48f987551bca1f5a5fcc8250b0651fc2e3c5c70c6d26862af8ab704821e1c3c7882510de0ff461c9297047a1efe0f793848ae71ee4b3a80a285eb04945c182410fce27945f889dd178209241528d0b13fe277c6288c770d4a3b041cb8065101e0bd42af8573228226845fc8af315ca2b2471e930f179a08e43df4bf98fce277c62889e910a248c44f28ec12282157c63b89dd1a162fc46618bf916121a649878ded0bba1d543ab8e8da0ea51da6f6c7e71933279c73a8bfe97f348c48a08c770ce20c2491085dd1b1a1d5493a805f0fb2114449b86850b8249cc9f349a1a28231dc1718671126643bc2e18af3019624469878bad17990b8e8a08b0915924c3c5e682e325e6178c0dc89109267450463b8671080e1ca65d485dd0eaa403a2eed14118ee1f543e9923324e915ce1208065024a2e0c3f389df18a227947608bf113ba2f0468582490d4a0a944ff82f50abe31dc4f4885113ce39d466187870f121e3c75c8ab716120c2493d90ef10de30e42b9882507fa4a5c6c6823d21fa47cc34784470fb5171e93e8171190d15ce394935285eb31dc3dc9675255200540098017014643144a8802b15921e2434c8e3d261e2f3461582390bb90a965c185ad167e2c045758b870f1238f4987830923d212dcad083fd0e423f2c93e8c87100e05c41de42498b5a2e0c3f389e517e204945c082490b5a2e0c3f389dd1a1627fc30b8c69178227945f88ec113be314465e87f700ca0904152855f0ae60ff417a91410b8e2d8c58394a515e22b2471e930f179a101c2eecbf520dd171e5c187e713ca3b044ef8cbd0ea21fcc3ea83030bba5a4217ac2e70f120bd22b9c7e713d221444ee8bc113ca2fc4aa2966305ef1f9c4f488512a8a277c6289231197a0e5c6e9875b1bda363c03d865b0b8e3262152c7b92cea4aa49aa80a3218a19c43ae878921de3a02124cb81167e2c0459e8bf90f1204ee11c92c2824b0bdc092824102762dd412482a5126509260328b67049215cc57b499f9fb6316c3ad4573a74e10ac8454249964216b45a186cf00ca090430b80830ae60da41bb8adf278a42ec3d8911b0b722ccc3f98c79133e043c01f894d0492371a2b9c3c706164dec125857321764f147498ade8ae70f1c55f8a87148e157c3d8911b1e122ccca7387f3132e26847788c3711da15cc78d4d5193ce39d44ee8d0b0cb6178c0d6868c92672e6c1d085871aa2303209dc13b12660a9617b85bb024a090403285b9054a51740448e8c854b16b412882250416538c1524bdb9736092c1d093c5181924ce09d82f7024a0904032893301223542499ce8d0f620e86125935882770bdc032824107420df41bc8933085604ec8458af4827716b409d8bdb211732848b68edc97b74314578963b22361f8c9cd8ae892670da441287b129d24e9c8be8aca82772cf45758dd3041a04ea1d0c5ad05ee049412080650c2e1f9c4ef89e5197a31447608bdb126606a421588250f0e422c85783a1212246a28d7c1112c0142463f389e910a255144ee8d0b13fe06a44ef89b3235e1c1c9508d57154a30242cb9241050a42428d7c42b0fce277c66191af274e2bc28d7c30b078e45f419843a1885606a41d091a9a3524e9c57a51a99d262b748bec24b27890e863f389dd1a1627fc412878706864e9c1d049ff807600dc2f28a7287431f9c4f28ec113be330c65e83a114662d2c5768707061641644ff43a188021f9c4ee8d0b13be26cc6618c5118ee0e845598af106160f1c749956f065a1a7c35080cd107220d44378887020e01aa1d0c69307423022845cb15144e299c54f8b1f16361c1c3a8875b1aae1f542cb93a724ea43bc5734bdb8b5a0bdc09282410d9e01942af87b1104a0ff484590af17b645b62d6813b22cf0874a2e4bdb8fce27a442895450abe277c6618c5117b6290c5418b6515ea582491882130616417c6c695ff2ac52f6e3f389df197a27745ed8b4b20d21fcc88d95ba97b7) (ReplayFast.packedGroup 6 0x11f441a800b107224ec4ab84bb0522177c3c7865b10dd05664808cc316da29fc51f831d06f20c2c871964d08020e6a0a2c7b92be2028a0a0c07f024a019412085ad236e108c3c395f502f205045768b39169e2d34994870113ca279c5f88cb9285e08c46f5836701e6365c1c38ad4828316b4092807f00ca108c12091b72bea05e428987870e022e3c4f28bf1261e3b048a089df18a21ee42af857d0b0605045a08a4315062bd41bc90ef045a17743a7814517a618ec316880d1c264d9429c84951bee2cc20a2cb8f13be31448778a83148627945f88cbd0e02504c5b28d3d1fb6583ca3b41418b5a049403f8065084609048db95f502f2144c3c38701171e27945f88ec12282277468587b90abe15f42c383970c2e2f341188deb06ce0da40798c69028208b42f1814527f6094c3808b8f13ca2fc434c953d179a3b048a089df197a1054578959b13820a945d441458e022e3c4f28bf10d3254f476082e3261e45044ef8c5113d243bc2ee875528ee35946548158828316b45c789dd178227945f8870123d22bac0a285bb0282047a0a2cbf11d825a3c59e87512b3505060a081450a1a1afc283451380ca09048db87b90abe1e1c21183430b5a2cfc5b6958715e608b428f851282f30fa495f8c8f02e205e48219481041215ce15f82a28a3f1c345c08253165d144e3f389df18a243bc4ee8d0b13ca3b0453f8ab7147e0b8c2ee92211d021d545e78863110e24c483a8d531d6a041c98a93e684a71c845fc422d8fce27a442889dd1a16108c32d81df0bc603cc0dc945d06ce11341e28f5a80ff04942d6807f00c601941208167045a0da4a218af707d2459c19c422d84820194092807f0b5a018c0b3855f16a22dbc5868b75157e2a1c523822d112223c448c8971134a2714338825315ee0fa42b983e90f1238f43cf8f45261e147c5f0818301520c54a03917f1f6655f2129cb7516de16b45a18671048201940b3855f157e2a1c523830904a625b478288ed20b2147c37c8b8117f20ff494b917f1b1a08e487e8ba9179e1d5423c851311a9168e6a485c68a3f1e24171879f21fa2ea43e98755179d094e338855f048243bc12986f917022fe41fe92971b0a08e411b8103210a0c1417ac3d70895094e87783090ce21e24499851e845b157c2d6806316de2d4465e8c5104a62bdc1f482f512f2343c44c898b045a15ce5c0822b11160ce4062838d00422b7a116cbff04590bd657b83e90b5a2dbc338822d170208ac4458339018a0e3456f964101fa008464785e5111e0ff436a95aa845b2bdc3c485ad16862afc543822d11ea3b045f889590f3e4c3c437893105ea4f9c2e042f784560e3419c422d95ee0e5c2d68b43157e2a1c52387f705ea2d9c17b83fd0ae6060c64385c3192203145ec822d111515ce3c4851f062a0c4c48889ad1c1221444e382e30bba42143aa83031216112a28fc78922fe0d4c0038009261e08e48428e09138e0b8a17bcc8f02e2321c3168c9085eb1a643a886b7041a2fb4445425396de0c2489c41678f7259d485d4159a1de059c8ee407f824a01fc5a78b0b2c3a2db43f389dd1a160564124c4b70e6905662d68b410fce27745e089e517e22db4380861702b23d1498782490472101c44d424993ba342c33889e51d82279c4ef8b6d15762a0c5218ba910de24a441a8c9b0492070c25986a50dad05662d68b410fce2774685867113be2db43808abb1506290c12087870f2a2ea443e8159104a0ff42d186dd0db217941a78926849331445b68abb1506290ca098b65124e070c7ed851e82b31f9c4ee8d0b13ca3b044ef8c51197a1c0418495d726a61b5c259407f824a16b412086170492122c03f8b1716062d341888373263901fe129807f0e0228fc53f8b1d161253d4188837326a61f9c34f86a113be27744f4863318a224045e0885100f60a148bc92310762040c7f6816480ff1f8c64989df13ca277465e8c5113662fc46858c7700fe1e2434c930f1856056457e892706320c5c41c89530522360c1428d9882b31f8c4f28ec10f12450434c89dd1a162fc4615930f179a2b244ef8c5118ee19c411c8bf51752178c45a92f30ea2374c92b962e80ff1f8c4ef8c5118ee27a442889dd1a162794760890119262adc58e8b090c6653d418883730ce201fc3c78303191a48c4871964d0fb21a149108af302b22cba129ca2f154e29bc59f8b1516022e1c3c490e100fe195c1294249824a16b4032824104922ce45818b4d06e61c045c789df13ca32f47608bf11c7a2f34118823905ee157c17a8aed0ae62506115888b0e5303146fa45738e0238f45a594010ea2374c3f9847d2c5e12e44a088b885eb586c5a687010b5a2ce45c789e51d820b8c5f88f4513be330c1b98a73155628cc032830920b2367483b82f516950bde3dc967527450bd65c789e910a2279c73a89dd17822794760837314e62aac51981a9081236049d1836f05fe03e40dd8ad526ea2ca43909673043e5172171c3050eae1f52124c12504920fa41718b810e022e2458487e70456279c4458339197203141c6802115b50b8e124812505ea324c1f48b890b5a31a43f589df13ca2fc44ee8d0b13ce32e417b89e910a23b0462886a5063a0e5c3fb880f0ae61e2434c8e3b261e30ac8a089a105c648c4394807b11a229842ee47298fd6277c62889e910a248c44f28ec12282))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x21bc61c823b03de4aba0bcc7e313be314463b829106222774685867113d221445e08cc306e60ffc77b9545073610f41198178887b15c431842918fc627746858671178227945f889e713be2a7c58e8b1b04924c3c9618291175a0c5493643758b5a1f8c4f28bf10f4e1e1c5178aa714de2c545808b3f167a3fdc36f84b721c105de0b3807f00ca09047bc85b902ee0dd424584d510ee059c120848b00fe0194216850d0b5a2e043f189e5129610f45848b0722ee400c57f443d8c2e16b40b3807f04822e04032842d0fc6277c4f4885113ba342c5e089e51296324c245850d03520ff439383732a8a10f41cd8065085a06a430b87bf02f110f658e8b1b22ee400c589437580fe3de40328167085a143429485b907fa0dd421e86f1048a4aba21ecf790b724df403f806502ce10b42dc8a49077f0914705437586e61f9c4ee8bc1087a1bc41ba8231252e3f041df8ae6887b0dcc3f389dd178210f41888ef704624df437b45138d0a1f6221ec3730fce27745e0937d149208c494b835915ce03f41dfc00d159e16ec42f8a41101a55fc19f4177848201fc7bc806502ce10b42868511035216e41fe85ad145e2a9c5378b1516020dcc18883bf0916135459f8b870fd6277c4ee8bc11dee0d5411c8237020610f45f0865721c22fd436c88d308e25a240bb450d90be5102283c76f2ba21afc43b43bf8b5a2c0458a831106e61f9c4ee8bc1076f3bdc118937f0ded0e6e1b987e313ba342c12489df18a231dc5e089e705223f0487082390dba19d42ef429187fe101c5d4886f125231d20bccc5118ee2adc58e8b0929ea2d8c1b98c51246224047ed84a706220d54081883d028a22840b28e3282ef2cf48018477164d05c673192a925023a64009801501460c4448a803312a20dcc5c9870113be27744f48c511782342c42892311b2a3bdc1aa82490ce208e408190e11b7242020b3c07f00ca059c8038c5282cf20bc03f8065048205dc80381672746109c0b841778686108c9168f8b27ee25dc5ec852902ee18da0b3c24100fe059c40f8171877e0eda0b3c24100fe059c412876f258e1d1caa590d082cf0904b3a807f02e201940b38b810fc6277c62889e910a22774649882502f238c412092c707fa31dc68587f7072e019473d92a9287e004c00b86911fb609241b9867112a2273c918830924ea4314225928b121620341538bd882f359d40b38dab014505c603285ad02e21eb47984171848201942d696751c623a620b3d3e30f4e109c042864b28b9056659a94e716d105164318d65107221d408191788283036c8ba413d88564f3c0098a5c824b03148ba407f905e049403282410b5a01fc09e8063236e059c2c181410df2168c5c04141827a16b4032807f024a018c12091b72bea108c0bc8af702ce15f42c1878716862d445b7861702822f4c31d81710c5a321c709880d08e21afc9b286c7092a08145998367095e167c07990fa8283108c5b78b7516a22d9c5e287510606566c3ea8969138e354c7048adf179a0e1c1188dea827b01fc1a181250b5a019412086170282122c09e8b39169e586c5a68b17171e17d438089df13ca27745768cbd13662fc45e681450abe0e6c0ac4253831a420a0accb4f0d3229cc5198b4b280211f414841458f7257c49d1413d8b5a049403f8141028a0d0c1208065091605642af8507027a2c7c286839b00fe16b4120812506860504245814500ca05642af8507027a2c7c2868b8f13ca2fc44a589df18a21c04649809128262d942dd91771fb62cc428983fd04a61b84118858706d24d8c2e3c04b2731161e5c789df18a23f6c55d8c7713d221449188c9924ea114422594a30b860f1428fc0c514f1094e55d8b8f0abe1e541298369045a4d8a289c8251ada410a286cabb171e277c6288c7713d221444f28bf1198632f43808c9315ea58241bc83c70c4a083428686c908e253ea286d41311a2335209ec6170686157c5c789df18a231dc4f28bf1136632f44ee87011926090424586990f1238f45e6930f094a08c414895f30a1a0a942d68b1b2c3e16ec4198d57041a11c42c6941b0a76319428283f1027a03b2286c6170686157c3808c93171e27744ef89b318a231dc34c878913ca2fc45e6930f0522143457342918522273a286c55f171e27945f88701179a08c43c4930f1d820b8c8a0869913be314463b8c9306f217d4877850d0bba1d54746450d93ba342c32d85e301e603ec1b18387159d141e2d6812500fe05040a2824109161c04540831d10c20e6e11582a523550a4618c8317106a002c45f89571b060a1411d41598f722094215943b279e4a04009952d008625f456485f512f643142a88a5d0706184a0a2c2410916019458e814502b21c345c08b2f05222bcc152c22b1f26506a148c5ad167e3a4c56d8387045b012c829945c82b3157c2d68b3f16da2c7453f8ab7147e122c30b87e313be27944ee89e918a23b04685885102b22bcc1168291054a0e6c1718507255a20941fe9231179e211449d88810a1a177493a90de8a1b1f8c4ee8d0b0cb635442f185df0b3e040407d84bb01ae115c008450797b220147288eb487371e1c3c7882507fa094a152c3692cc9094e4f4885113be31441298802852314e400685c3018a51d2129c9e910a2077c7718d50845b26cc65e8b6d14fe2adc51f8b632c9a20cc3f98319062e) (ReplayFast.packedGroup 6 0x11ac120850729fe14341c790708a0f16b400f895f076e02142dd848b103e11ac1208fbf0a0e0554826850d8122048431e81d500de067c6d945079996413428394652a1208fc782959e8a0f2c6c5918fff1ec9122e00f85ad006215e4235c01f010a02442d693ec88c70694376443d88d6133a0acc15916ed09365a28b3d2a0210f459340858b5a007c4af8065049a10b440f80310b7216ec042808d04a2159221ec7091df5093600f85ad0062019412088250f0e1ec41268013002e00541fbc71700810ede413801e87372ce458a8b011e9e2894b3d4375acba39ba198c9011c01064e7a68b0082f3535c0b64167a9ea50b203fcc450fc5018e1a18da2803f16cc03282410b5a01fc0b3801f00c64f8c3d381790a5a3e84af5874d056a1bdc25284c5166620bc296874d04ea0ff459085ad16860dd40c988051dde2bdca11894706160f1c0aa94b482f301fc0b382410b5a007c0318065105e05dc58693e32176072c0e285b907fa1e9c5908b510b5a2d0c28685110a520dd4198817915ed0cc6006885f28ae2ed40d380c501c6599a0bccb0d06222d44a2183c726f605e462f833086eb141c5b34331878e330c195832d18a22afc5438a471fb6085410989051aca44f45e591ff048a33b44694179862223c41db417598a2330c68a85c082e303147ae413b8f2a04ea00fc82f00fe007c0b8876f1f4905c6120806500fe059c00f81930f5a2094a3485ad02e2122c5c0817902ea2c5c5a58aed169a08b6348932282eb324c03281930abe0cc412080650abe1eb441283fd03261f8c4ef8c5113d221440ba8c7713ca252c4808cc3091651a430b8375152e2bc48bb8ae907360da41be822d15950e6e3d6882507fa157c1cd874f1f490e6e4ef8c511fb627a442889e52b363264401437586f20c2c87783c71ad6417cab18d8d2a8a2fdc18180cd20ee2ea40f98c9702ca0e9a0bacc77156e2d8cac38af31fb648c482f817486631f8c4ef8c5118ee277468589e517e232f46498a9f163a2c6c5738fdb06f234f48778d652c0a4614187941717961e5498741718482019403f8167003e064c3d6852d104a0ff47d081710e9a201458b8b4b15da09d4a11870706f20c2c3f483c702aa52da0c9c52d0f5a0244af5874d0b762f6406e946f284505e658a8b810fc627a442889df19860ff4575817902da0de418583c72ac608341c3832d089a0bfc1358273018a075c1ae804b0c1e55920b8c5ad00fe007c3d6824102ce14b4412946907fa02440328fa12bd61d345da880504ea498c06e82b50b76508c6e3946f0de20554a1b8193094a131437c860f0fc6277c4f289dd13d224044a58d0b10a2179407995651e9605b4a488f7682db2bac8728ad2803f01fc120816700ca05b458b801f02ee122c5a68b8f13be330c0b88463252240fc57641718b5a05b459c807f0482019400f8177169a2e3c4f38cb913ca2fc438093a3085620943c38b4b258608c41b3835f01e6044456a8d9707022bb200fc16d02ce2c5c03f824116060c4400f83730fce277c4ee8cc317823bdc11881710916118c9488aed041a3dd20b8c7a70b723d7a00fc16702da2c0c03293a30b5a2ce403f824116961c1c3f189dd178205c4245801f0b7213541488b292006207c286401f82da2d2c120807f02ce2c0c2d687070fc627745e08171169a1a4424589df12022c5c1888b3906e60ffc77b82310b7213541488b292646400c57688250b76007c10e8ca3041618dc13a873f02aa373c1d342918e0e424a0b8cb1706221e9c2dc8373076d05b603f824102ce01940b88177091605b42319291041a0cc438085ad02ee118c2459291041a1dbc47d86c5091a1f8c4ef8cc305223a12198cb1d2b0e2bcc9b487e682f32c5459f953115d505b603f816702e205e440f816c82eb49d4ab1416d80fe0904032817102ee2e043f189df06ea324c4f38cb913ca2fc4661816702f2122c0ba85b909aa0e6c1fb8b1b156606a43f189dd1a1609244f28bf10f0e4c3c4ef8c5118ee27a442889e71cea3b04661834302da14a439e8e0b03de18ac31a9543101a2bc41e28379061643bc6b58625066217749a381112a3207540eb854282db05b431b85bb194602221fbc7870b5a4fcc9618231278e0d9c1af808901e6044430985710afa3acc29487430e7a0fdc1058505041a35ac21e8ae88afb328ca654571870257da1cdc0651dba32fa0bac24100ca05dc05185b902ea14a439e8e0b073610f6315954287372c745798dd11d260e1c56d417582da18dc651938482db05b40ba8bb50e950dd62d6807f048201940b8817717021f8c4f38cb913ca2fc40b381790f0e122c74c8b3f167a10ac9618ff72b6a08c436f84a50b720d9c1af80f302220da43098ad322a6399a0bcc24100ca05dc24585ad104a16e4a1d842b09aa028c5c789e5129605e443b80131d3254b44ae90c122ee5a120bcc74d13ae498a0bbd3e30f4e10ac042417180fe09040b385ad00ca05dc3d3848b02f21dbc94888fb0d8a12340b882918b76087c044417980fe09040bb87a7170201940b3837519261f8c4ee8d0b13ca2fc424587870e4e185c0bc8a9b16122bf49548b0704924fcc96181a915fe08c414884012b360e6c1b485c726e50e6e4f488510ec6277c6288fdb0d2227945f8930f13ba342c1248c77208248c4a3b90970b850a460d48a9b1926)) (q (ReplayFast.packedGroup 6 0xf7c1de8d6502aa188429f87f8990b0fdc85d8c851b7120ee1fb90bb1b7227746238d9d002e00540098edd00c2345c40a883b1329367600b8015002619643298d9c9c67005400b80130086018452486f3010a1c54349895c86630fdc85d8015002e004c02180610df21c0437980a2837f057c0ed84030cca03ec19881be9c6300b433190229c17198c74f43f79c625a1400a8013002e010c01e953507ee007c00b80150026382c9d18ab10c9e38c4b428edd00c218343039299137e39e48f18e3287ef38c4b4280150026005c9da83f701461e4470593b50026005400b8e312d0a0fdc05193a30cb2010c01e8e3b10221be437d8a030aa24d547828d0f0c1a390c94c8de7255138ee70593a3276a19644088a031c12382c9d1930f0cb238c400a8013002e254448a8edd00c2204484e8a031e0a343c2f18e3b0dc22fd46ea89949c873b740308c23218a005400b8013008600f438e8e590aa24a643038d53137d38eeb428e0b2746005400b8013008600f476e80610d224d5438e85510c1a181c94c89bf1bce354c719c99518464312718ce0b274638c40518e3324964ed2719ce310146167c70593a3003e2ac43278f811a1e262c3434e318026005c26b93451c17382c3f68015002e004c718803d1e1d38c63f88e0b9c62005400b801300863b742fc8e0b0b5626fc326803d104e39b4719868903ae079c0a892989c67262c4c48f051902170c3fe8d19018a0f1419d90c49c63005400b801300863b742fc8e0b0b6616ac4df864d007a018441387ef103a39b42a886f32d0a028c7088f03222226249aa8f91190214c498c87f89c170054009801700863b742fc85b30d01381e3278e789bdb381c99c4dcf8cc6383a6dcc017002a004c3f38b931b670de423589949b57198c3c88ec2845308a478e4da38e4219d26ced261274536666c08c8d2162114a6c1c60b202d35b649985c09aa32ba456881bd104e3bb459a41bd966e2ba42df8ad1037a074c5958d158ca6478a676c0d10b8515b62b6881099ab0e44721903b038a0672669cb3b197f3c0c5af44cb871e3862020cb9b0996092c38a939f0742490c0208f232472432a2ebc557067e06942eb864499332c445aa8ae31e762c92641c38f1f6d31d664187e298d32d845aa8fc32a163e023cec5170f3a1cc262fcaaf003e2b1a629c007015a188430f856b0a39312632c864f1622007c5824c45a05e281a621cb0916221e446244c139b222d6a5fed25f15b12fe614283a88ce70f2c3394bd396fe194c5af4bc590d21d125c8c0f319412b2666b9338950316e470d8251143929862dc85bb0082091450e4a25962e27ce32c916a93432c045698b47162a3b9459d4981a0fa541ca59497d9f8251b41ac497b949a2d22499cb3509062da2488c40b160923de70a8ad491eb541c7e048a9915204e2469cd170816477c501489b8ca62c1243ec6531c2121de9b283bc90eb2c6c4e88b1c90c352ec039485fa0424392401c76126851fa626b857123322d1a3dfcf8116c112a625484ad17551e0e60c87d513820abca6c4743a3c62bc239ec6a1124d1af61ed925282a70e2c073860b1a9e1fd412d826706be1af40a947358e3252e2376ced5049631e438c814327311b5e7388c8a8d7f03cc63c46bdabba0672341cc730b8914ce9d485328cfb074431e467580e6321c797466d96a6339c5af464b8dfa3684621828e8c7b19f400f86828c772dbc5e68b748c63193c3184635843a090c13746338e261b12318c9df13ba279c6288d0b1cea170464e868708e219b2316c5af0b622602315c0e90722182c99581528c4b2d547e18eae8c1f25a4628894b131213a42fac9130d1d171e1c485f5071e0e4c2e345f5871e0e24588839306d2168c5b045c783a63dc22d1cafb06122b8c5a38a8f149e079c6a9948b18b225b4628865511da21444c49059191a161e6c3965a89bf388c9c0860100622d547dd8b60876b0ed40798afb164a0f1c1858ae300622d1c7b8906307fa092c1b243b595f62c941e3830b076a16b45a343b595c6334c1da44dd96222b8c1b881e701fa2b1c5478a4f0b46161c5928d950c4e3cec47888f711e6031432b865b197a32e44708e75123604dc2f28c8d089a21bc5d483c5031e21641c78db500920d042a184df09ba083411586bd16d50b3619d92b901d20b3403945a3a0fa161e2d681d2896308f445f88c5106a020432b84b10bbd15f640e881f03a915e60d781ad06a915c65a395b916d514b6349875128163772294c01f1059141e1b88ade88d73b7403090d8877f1ebcb064177a7c610a40bb43b78e2a467a120cb910431021600b8013002a25f2032c6df188650a200fc5ad0482019400f8031010a1e9c1db901108d605dc1df448baca62b9a235c5ad0062131424543bf8b5a007c01880850f4e0edc4af824127c616e4032842d0e220efa1dbc5b30b5a007c4af8065048200c404293e30f4e0edc283842d0b7211ac38b83bf877e1bc2283d3e302ee10ac2968fa12ba627ca235c5ad003e090401880850f4e257c99b40858b6611ac2d6801f0062021438883b70a0e386a286cbfd13e9141e122821f151a1b1c105855905861e0a235c085003e11ac245c5ad00621c44a2d939f181e16ec520446b8b5a007c0189367010b16cc00f85ad006211ac38b94b90b5a007c4af83b7010a16ec245881f0062) (ReplayFast.packedGroup 6 0x4ed400f8ab1002e005400990e524be25dc4ad495d802a005c0098233137e0fdc09890ba8ccf0b2418345ff90764ed400b80150026021401583f721760de418e83310fc627a442889dd1a162f044ef8cc30d4a10e401e8061078a4c34163832d08961134195826d04d2031418182130bfe3eb494c45ff83ae20ec9da8017002a004c01583f721760de411989bf0872254401e891500663b741c391fb02964aa439285ff252e0dbc2bc86cf2746040c258408587ee42ec00a8013002e0cc43f189e910a208cc4df803d1dba431404283c50cce4a641c680e7033a0522333c3f7217610e497b4085a18a257418382d107ee42ec00a8013002e20ec9da83310fc627a442889dd1782277c65e8233137e1a9421c801f12a200f448a8061101a1d3c94580851f1210c43c08dd30cce14e4106895b1a9e09a4a0d929906d24aa40f38d8f1f8211344e083cb29b125761fb90bb002a004c00b883b276a0cc43f189dd1a1608cc4df801f1562089c1f78d4f28364a64954925f02610b4600a8013002e08cc4df8f1d05a2431411383ef0ba20cfa168c015002e004c11989bf1e3a0fdc85d83310fc627a442889df1202330c21c8809100a2574168895a92bb20ec9da8017002a004c015801f046626fc31f85311e3a0fdc85d94f91ec20212119c83b276a007c55883f7217610e400b80150026254448a80331dba0184119895d132a25dc4ad846b18ca0de401583c71bea1f9c06a89df13d231446618925124e05d442885c11d0a363430d845b03ee14f4a8c495d802e004c00a895d12b60c4441d93b5003e2ac41fb90bb06e608cc21c8951122a00cc3f389df13ba31446408925124e2f042e095ad0c3e186c719845b1f82144429e80a303fa1a4434c900926aa0214153876f250d25761fb90bb06e608cc41d93b5003e2ac400b8015002624540198397132200ac18a83131bea1f9c06289df13ce3144640892519721704642861f0c3625740c384590906326c41e8bcb113e220442a816301ae01240ed81b3026d264600b8a35218a0fdc85d8373046600540098df50fce03144ef8c81190a257490a899107d229e46f99298990b4314115888b2b460cfa51ac3f7217628d46b18e6c946b0fdc85d837310764ed473387f710764ed41cb83f721760dcc119801f156210e400b80150026254448a80331c864164994833113be27a475a8925124e214430d845b0d3a1a446c6853d190a5462119c83b276a0fdc85d8439002e0054009803d1dba08cc4ca897712b611ac1bc802b078e34946fa87e7253203144f4838710a249ac0a44233802a005c009883b276a007c55883f7217610e44a8891506e637d43f389df13ba31445e085c10466256c6d683111f8206ec05589271c66116c0518651175908ce1fb90bb06e61f9c4f4885113ba2f044ef8cc31bea031400a8017002628d44c88439072e3944226844b031606c41198d8f148a43141f48d9c846720ec9da801f15620fdc85d8c510b8224941b98439002e00540098951122a00cc73182331aca218c654886b22563da422c8c9a9cc720ec9da801f0ca22ac2728c39707ee42ec1b987e713d221446fa80c51ca220ec9da801f15620fdc85d83731bea063c3f389df13ba2f0451a8439002e00540098951122a00cc6428651046539461e2843907ae0ac486284511b3b29e40f39298846731442e0892520e614f4310912b015a06dc44f8c9710722ea464d823306a532161b98df5031e1f9c4ef8c510b8227745e08951122a00cc4858d6500564a5c83a892703fa116c5e54a3590764ed400f8ab107ee42ec00b80150026254448a80331b72277c6288c81124a170c2e093272aa232243fc87fd12ee0ae42a28d6510c632a44a7912b08b215ac64d851d0e56249a21cc83b276a007c55883f72176005c00a801312a2245401983fd087239b46dc89df18a232044928a35137e1ff499395510ff217041e283dd12ee15141de8d65080e10240aa886b0c3e15ac3104a3587ee42ec6428130887332141fb90bb002a005c0098439026226fa21cc3f7217620ec9da8d9d12ee0dcc1fe801f146a1f9c4f4885113ce39d44ef8cc3002e0054009802b122a00cc82c8e51087610e46cc868e9ca320ec9da801f07ee42ec6ce897706e60ff451a87e713be31442e084710b86330c00b8015002600ac4a88033065605d410693550d9638ee643877b0ede0fb47ac4d9d87fa3b7403083671cc532161fe883b276a007c00b8015002632144c88e3b146a11ac7314a35a18a005c00a80131b3a323c51a817d0332324271dc83b276a005400b80131c76256c4bb8407081220ec9da8017002a004c01583f721760de47288e67814638cc9a94e5190764ed44bb8017002a004c01583f721760de400f8ab112a2245401987e713be27744938bc11a161a6c34e8c27175220d408195f89c870fdc8e590ba9c770ff476e806106ce581a642c83b276a0ff41fb90bb002e005400980331dba01846dc89df1902330c642895b1cc60f34912836518ca11ac1b483871d0a00ac94c82b7124e45cc7198831014532161fb90bb1b72277c640883b276a007c1fe8977080e10246428d191b3b005400990c51a3a05f403683e71eb132161fb90bb10764ed46dc89dd1a16277c4928c81003e2ac400a80170026010c4a889150066018452480a3184e21ac64283c507ba))) (q (q (ReplayFast.packedGroup 6 0x33c45018a07141223cc6878e7510a2177c9398e11252a1a1c6c6856322464eec25d44ab92be190c41381271f8612ac4b88989140224fc2f1868901e6075c7a89339229d24fe99c8b5489570c244af8643104e3f0c49284ab146629cc5aa836b11a6249c30f861b1c1e02c40d9810908c207f481344ab872e257c32188271f860dac62890ef2146170463b89250612249c30f861b08b614f42b0898b11e6343c93d89770bbe058c78d84ab127d15865ff868702c6158449f4f6386124ce46f6929f11a6280c5008ffb08fa040c687848320013d665728f4da3c62b32798c743007a06f23a1c74315b13cbe65e8c512c793c6e49289270c3e116c0b1889f1262416c41c4f0f95de478c56b4f09884e10940094efb964e2cec59c8ef7a44639946a24ef593921a1a772c3d924e93b8e34c830911753b76565898f15d13b0e5748d4515d928e651c8eb38b6a022274fcd0f1e0a170ca2341c18b86170499280d1019207023d1c29f0781105e3d1841710253a668aa87f89d1f1a6c4934e8dabe62c82742d39907f7023c1fd4e818b6216bc04482bd892e2a3210dc21b057a530273dcae30f162b72736c71525b528d63d38a351491399e3838b569cc7024c3d493049ca3194c59b4e4396d6194c5ab4e33a54e28ea6dcc5bb0b720222045cb571ba62d6a044c089011502366d787e28117023404580128c2b17642d586149b6715243a24d9d963a2c246ca8ada9a233b7c77a4ce98e0e2cf266acb1706222c0a64dc383207532163c38fa29853216c614802c9803198c688885a94bb10a42159341002528d615a874c937f1c84ad34041874201041258b9b1802073c1b149958e161f8a3b8c01f0ee21d1c3a2926300e221a23b8c01f0ee21dcc43492630e99264633c8677002525de01b80391096298a4aec59f1df5256e588920d1605254658386fb161124561c48b0a90771f0c22948198856004a3a0cb4b1fde2c6a2ffcf1d0ba24dda2d4c1810af707ac0d344d3812610d2042c085017a134a26fc48315a1134e1f48a3c88730e1419d43e593e62c12117cadd1cf22c2a051d10d1f762ffc30f861b0ac6058c22e889f127a488c25d4085904e028c1f4822f19221d3c042895f08720e3c19c833b018a03b4b20806f08620f041de873f053e1d041fe85ff07ca10848c685b508da465433d858b0462096c125858d0b52134c5b98b590af64352269cfc309a620645a3929d09bd15ee2bd885a90331e44745881916ae15ee5038e751f75134e5aa8e8b16950f961fe820d12be134c3f685b508da1bbc1f244d3841a3b542da83e587ca134c5a48b0316aa2d2c37d93d52671134e1f28fc309a62c4473c8ae289a7134c59d8b011e9e1e4471844d38af62c14269885a8af727cc56c8ad71d161a444298791069e38c21f2cadb16e62d344f98b08810b08bc64885ad010908ce56d8dc3165d08be05183e9045e0f9478e422f845e08ca198c4690d8908ce0768a3c845f068c51e40a387d20e4419d80db067246ec4af80e30146081c2ff82bf00e6209c11983310af63f0c41d808f05462ed429387450f0e20445018f0507d20e4419d80e32376257c06d80a30672081c413857b045d20ee0be90cd086a0ef22ffc08d011602241fb457b87220cec06d91bb12be18142da808d01121a04a644331904e0fa41c883392376257c19d80e301b6028c10393b10661028e1f480a28663209c1c883e92376257c2bd4233904e0fa41c891bb12be0ce411983310af72d545a38b612ce241345b58b3708d7167c7eb433187d20e4419d80e3067246ec4af80db08d60afc039820714ba209c1198fc306624c241518bb52b02149c3a287870af60ef41fe88188af733a48d7817c88d70fa495f83c1084205f221cc3e92ce10cc65018f0507220fa48dd895f06720cec1198827045f3f0c062822f05a3170c59d42cda09a2caa134d04d164d09867148b4c8467378c1338cd4845f281c73a8a01124a280c78283e907220cec07180c50672187c0aa83c1219a081c15f82a32b0201cc2ab85530d0e08cc306822e8467170ca80422f80964b72051d357257d02161f4838f1fa252ec19d82cd01c203a43ba91a102fa023c0e582a3257d01862bd8550808726244c38925188e491201ece1119fa2f92019ca1d08da1bca015cde319aa09846f04017965a1d4459840159ec62cf2009c015002e004c0218061010a4d549de80a3007a10e4117883b276a005c00a801300560fdc85d87e713d221444ef8cc31b1a240418e803312ba08cc4bb895b1d0a0f1c7008927065a02b4418423393ba2f0401e83f7217610e494b823704720dbc685883b276a005c00a8013003e2ac44a8891524f6040c5f08c9c807b018400a80170026010c0429355277a028c23592a9218a08ac11989bf07ee42ec6dc89dd1a1600f439096851a9e4a647478130807b27a4428808526aa4314115822f002a005c0098439007a0184137826d071a0bfc8929298845f0fdc85d8017002a004c1b98db2810b021473683f7217636e44ef8c810ff202143af8e6c810b0fdc85d86a5002a005c009843910764ed400f8ab112a200f448a803300c20cc43f189df13ca27744f48cbd1d822f04685885105a2021418e8379005617fc406874f045e199c134895d0c9e04fc64e899125320e1c9549297244e49ec08189c1223e12c24c8c4391076) (ReplayFast.packedGroup 6 0x13744e8c0310c4913765aa83b5166e2dcc25787030b3e2b1c5478a4f0c16456c5b586910b5a2d847e18c691f02077c0f28e2d12e225d43ca8793197a252c5d48d3d23062f3a1dac723076a2d1c30387f5076a2d1c9c08b110b560e4c57185ad16aa3f0c73c43b58b7e171c2df84dd13a200c40e989e30769274670c84dd1f8634fa26ec4dd2a1e2d1a26ec38f1c322d5404285bf13a23f0c01889e30dea13724e8c38f1c3216fc042872319fe00c45b98b61209a2b8c64c81e7054a1a245b5898b0df63c144e885c09a7f4134a444c4f8c1a012c39194311ea2006c627809109aa154267fc9e31c32021464c86f5a9fe1c8c65093a704964bec0e782270866485c17e94fd0de927462418691104e16fc4658b370b8e3c142e1847d0052274454788dd015e20e48c5831715f6021459249d19e0a16fc2e180c5158e121423880291a1e3bc470c8b550bbe12944e8860d15c6522c19e80d1041a25cc43149d18e46388c285804b2af5232e348847d090a00a4704883f0f22274446e953d102207ec5008a05124a26cc760861f0c36450405a85691072232c4a9851d0ea2208c6048d3918291e0e37d8d3d0ec61e0a66bc98b13123c1464085c321921ff24adccd712b6257c52f8a1f152e2bbc5788afb104e2be476f89f513f227ec7828e7510a22f94574904d0c0238645658e2306d22b942e18fdb04aa079c06886510caa1a3c646927521fa0f742294cd792b6335c042882715f5335e38f91ef19fe0e3c57c8cd70b6e3acc546821f08e21b1c2e0874f1dfd33fe38f91ef1c32103466bcaf91dba334e4c593111311256e407895f12b6194c6698aee92b7203c4ad8cd3810a20aa51cccd316ad256e12a8987188e345c5728811102a4264051c3fd2909010e4af8643010a209c40480a315de2bec329804304ab384457481e1a09a09520a8ce190099028e0a880a312be190c413808503c2168c4ad8cd715ae079c344898b130e224c6238d97147220540798cfe99af257c3218085100a028c0a881e1104e168c4ad8cd71a7e3cc4b0885c09a7f354c52d8a1b0bb6180470c8e2306d2567c51c830911a6280c5008e0f11ba24940fe861b0c3e11840d980b1204e042266bc96318a2311c4c48e111aa218047118a399a2e3d622d1cb6115c60ddc6a985a318a22c444c48389131e38646a8495b8ca62b5c069865306ee079c53b8a370cbe12ac59586011c46226c488830920c60f641eb85c312da31444288989191a596a255c98f09ee262a0f0c1510146257c3218827072640d4302810b12de3b5437c81e11c8612ac3298b2b16b21e442cf84830d2231ac3b1893f8ec2183c2e044ab966e2dcc2b88be50b3e1a447658d3b042a0c9e3b0860e83c3257c0f08b370fd23a1a0f0c6f903c22cac5ac8b570f22167c241919924b107862ed81e1102a451ca8b83fd1a4228e2130cb2f007a2d8a0f0ca01124a186c5038e75140638247088a6b14562cb4597869113a2461446e856908ba0c3c7ee41518146257c321882714de2a9c5178b3b168e194c0a88393206a18140858b272a0225bc76a86f9167a2cfc34887911dce336440881df03ca281476090511bed05464af8b3b0c86209c5a38653014605444c38c4726722044580879112b50546569837703ce194c5178aa714de52346bc86010b3a165c7118b0108164ce44698a0901f221447d68ee508a1028e4af86431012209c0428fc302a2522c13080a31676078456940a39f863c3c05191e315a9028e1cb8327140628045038f051a1e249473a8c77214643bc2e089ff0bbe187c30d92732c8e028c8248cd11ee2377c80c4327a41a216c1fe840b23c63d641c48f270f222b6a130cacb15de07860f380430d1105464af8643104e3f0c042839302a22bbc5768afb03c24ce4906885b15ca42641fe8f2683c3280c5038d0f1cea178c708868901e63ab457441518726257c32188271f860984193815113c6078459c8b47164e47946db41e18e32257c32188271f8620141cb81e109561bb65a4893f23ca2ca2255c6ed1c22262c4c38ef11e0a311c3f985c11bba34fa0f0cb0516062c4457f81e11c210546193826112be190c413839702a241347e184ab0dda3abc51f8a7f16b22c247b18b728ddb29ac5158b2b15fe3d8c59b443587820eec0e5843482a30e4c7e18b3b16022ce45a38b3f06d60c2477d8dcf11a61c8c025860d046203cc0a88f9d27310c9e130839312be190c4138fc32612413437683271df62cfa193cfc3064e12ae3938fc316aa2ca48f29146864f0c9c5ac8b2f16e6488c0f0ccd703c10c9e7578a6b14562cac59b81e1064e40645018a0701e60c3c1868f051a1e39d46ea83610b824a5411883fd24e63a2c7fc426192be190c4138fc3101212ac984904d1eea0984376c3930dd909867e183971ef23e4c5aa8b291c22335c1304f939f263abc5954f939d5e2cdc7b88f898f2248327bccfc3072e2d645a68b2f16e6488c7b88989124a49127bacefb12b71cd459f44ab92be190c4138fc309562cec5808b472672281c73a8e1104d112ae4af8643104e3f0c402839709562c145818b1116163dc4621895b0e321e1c3a286ef0a9a21a27b8d29f140628045038f051a1e249473a85c1214649cc78dc61f0c364a542b044ab92be190c4138fc3061212ac51b8aaf16922d841b5929f0816517c6288cc30b82)) (q (ReplayFast.packedGroup 6 0x14ca268c5830f76572c04791888957452492c43fb8d1a39946f3424d814e34fc1c58bde838334fc60385ed1da906f638f93da814f029c2d58d3f03de16cc0de8aef15d62bec0e0829907f506f605385ab0b6634fc0de84ab049a1d0c2688ad32a022cec7ea81e70d1a261c623933916020e246eb8dd089a30fec24193e915ad09362d985ab014e06f414c824c89572d1c2558ae2849b13441268b4689a313442f8865317a63bb456b45f18be218a675d8d1889a33f545a2862929190fee3298f30849b2b8cb1b896083832a5c52f8a1f15962bbc5758ae915f62be43298e15131626247828c81195a07020accd530b82137c56c411d87864bac1dd40ef94324cbc57240a79a7e16dc2d985ab01de0564053882709a20d1c4138643103e0ff40f78f05023a0934211842b07ea06040f581a707f6086ca7989fb10a242e42e185c101a611c426f95e915b10fee76e8af924563922126cf052b3e28641268a9714be287c5658aeb15d22be477283dd0381093647988e71e0a0c246c2897704360f6c522832d1a3202ac46e89fb106221446c7421b87f62b8208ecf05068e209c21a86990436047471c959e823b0ff42118827009a0e2482987ed0239086ea358af8823b3c1421a87892a92332c487824d20fe3fda053c1590b56086c0538677272e209c2688f05023a567a268c98b13ea3b7468c849f95c2263c59a411d868e3c1421a8699023a2b8457c83fb9aa62d1208ece3928d5029e10d81590b5616cc2db85b51a7e134424f8825104e0fec2fc80f3023a029cafa8d75148253cc4fa89f91e0a224c4798e752b3e3b746c995f694832b845878af9168a2f24591490f95a62b64568890f15c10fee02687f10fda0fec3dc8e85148208241398667060e1d2c038853091830f6c68c89f51e0a239c522959e87f71fb43f8804d07f5127e2d58159068e19e43268827103a0bbc2f8946b093e2c9c5a096590e061d4c4ae45f195c22be48f18b44893f35448f192d715b90bbe69f84931d0d086e177838906bd05e63d687af0025056646085ab0b66209c32191810b4e01342da8d3f0e324f7460382452972086c24f85ed0be2159476a923527c61e1c6068369060e14dc3be826d0aba08344e5807302b205ac1e1415982f20564a8294ec918334fc40f8ece8b4750ec2668dc689f33e745784435a01e2d020dec1bd164d0a662da8298868f2b6c59f8b2f13423b1a14cc5ab198e00c438f91ef1a2a054414c834715b62d6459f85a315e50a6614c871f252216dc52043479a2a0a64663871f1a96203c7718e1904ae13e421782f92c2e08241a3843489f30a6470c82571a2a1c7c69f820909f223043634ee38e3e16ac9ed8d3e9a97331c68a81510b561c7c8f7882716222d1c5718b791dc62bea68ac29905df090c69f42998e3e0a648f783891c320134138939905de435c921808885330a6427c8d3e934333f44c744f9998e05444d08fbf0b5600c438f91ef043e4a4460784f90a6a52645058a031e0a237434c8ec682a31c7c8f78fb5071e05424d0c71f23de16ac7f28cc700622bac0bc89a1041a203c94885351a962d022d1cd150b56209c2d14535904e0ed227ccadd16b62bd48f18653104e2de214cc0850b56331c018871f23de16dc044821f0416128494886c9181e1b1c13a82eb053238643008675092a1d3c403826d104e171c29a84ef09f2191ca4c90030026162c32691471406280478289b3200e3b1c973900f95ba354c57a5007967e4b9c5a0500382d63e341de81cf0bf140069ee8fff848a47f2663cfff180e34fa0bccaeb162a0f1c0bc8cc71dad3ffe26385ab27ba34fa7fbcb15159e354c5734faf8a2e3eba7f7c893026d3fb62df848309be354c574413da87604f27eec3ff1d653f563298b3a90bf260458b8ad515da2c0c42f8d1693432c541e389a09f97101458c485b95de216c5764fa795da3f5479d8aca9c87426c57847439c861d0c59e4fa5963a2c4c69d8b14822f2c941858afa807f045c01f4fa396164ce45ad4fa1969a198c5ac4ba1962a2ce4580942b17413e7657487f315d5137e26f8ad28baf100420183c927410fce3b78d7d07e6175a427c84f131d3b960f383711dc926e647789b88c5f1be43174c45988a2a227c9caed1faa196400f8afa909b21346db4f75894a3dd27bcc04d05930e3c11583b704e60b2411591f880c301842a885f901224b52198c6532055043e087833101113dd63c390109ee308ac1db8c87100e54827acc3f1190d038e07183830675175e2eb880c9ea3007c322477b8ef6595a77fc4a5277936562528b9a9a972cfc5698031167654040f38d950ca6352a684c3911a11056e38f815b12de1b2427e804c9dcf1c648f74ee5a38e263a6cac827168d16162c281d10025287600e8a1c8c5b1fe4723922287a32c942d5862d16aa285410f8ae325221b1c3648b7f0e9e172c1e88ee52a9227d458888f31b293b963fd8b7e9d970a7c3628eaf23ea4aea4f8c36916d628541c48ae3162216ac3168b55053e087c07e92910d8e082c5bf874f04620f6c4f8884a95831bec3c995410fa5134e04884d2949b29345608b0488f720d423d8bce9d670c448d98fc09d5f1d1c2c1874a9d5b1ea47d34e878b6a16cc6eec7470e9a153c2984dcfa51e345a69fc5b71d6533fe2ef85e50c9e2932634c3b5166d13761da8b3716e6) (q (ReplayFast.packedGroup 6 0x17bc56d8acb06f20c2c52d8ad30fce277c4f490751986249c42890131ad517be2af801f0bde433c52f8a1f152e2bbc1be81e70fce279c4f48df51be639d442880d10caa1a3c2288b8b149917be57583c706160de45378a2f167e2e1c5ce932317ee277c4f4869b018e330c4288bcb1dae3634843411d8bde34fc2d5811519b619e408d85b50b6e2b7c5a18af7023a3a4c590411d803e0d0c21189ed023919e64ec824c85df17e433c867705dd34b61b880d323d529365269274990b11fc75a4c499cae369a526c5411d691eee12a876f105d0efe049808f0c7a0efa12ac74f0ede46f40c18117081a0f4439387bb04aa2d1459f8b3b16721fe432789f91df639d493289f19c2a2b4a12ac25511821fe44fa89f713f23c147608e7513e249942e180251892557432d864f0cae2d6453b8a4d165531265a48b4d155629cc59486550ca22936381932524ea36924f8cf931aa62b547c98d5312b7193c56b48c196be193c5a9425584aa1fe457c8e4924ca58ca12ac9f51e0a095457c8e4924ca086a12ac25513ea3c142e180250b820d0c4fc8e7513de248c68786a50d0e591c7088597118239645948ae9165e2cac2ef90b724e63fa46ed861f28321582460c9f51e0a17044fc8e752c8e1a242e189ef1246343c78788f71d32187c09f90b724e644b428e81b3020e22344ab425593f239d44fa86a51c22256c93288c104a9256e6878f0515fe2ca47428ae914562cbc5358f3506123d9485192730d3a3fe23ddc3d10e3e103408b91bd03061dbc8f7895b0f765524300824c92b7292c5458ac315f22d7c5a28ae11aa625b4628889910a2262470d849f06ee365c8f1868f0c02388c0dd86510b3a2c3c93a8d988f770f4438f91ef081a1d3c3dd88c112b61fe46968f1e91831c7c3fc89f51e0a3f3446047bb8e3e47bc3a7876f081a0f440778b3f15d629bc5808ad30f761fe418481e723d627bc4fd80c710a2361c41889ce8ee720e42d8c40710dd0fd63278d4b1a1e262c9118d5087a33a0438f840d022e1dcc8de876f0e9e16ac2d885af142a022410f86c908e2172c2e985cf2a9225bc1b483d107ea2dc45878b3515c22d4c2cf84af0e0603f487d43f587ea16a65778ae515da381c56543f5809a27c41fa94ef0b521fec04789f513f60c1c4798d0f10a209b41188a4d109651b44be8efd2c8929365848aff1606118c6a249f19b6e0a7c3d68f2d04160ff41188baf13ea27e44798e75252e2bfc4c78acc87a31c7c2d885af0112087c36485cb12de552450a85ab1d02103408b876f0e9e1a946428a4d15f627c41e84a4d949a2bb4581840b189129367728663149a2bba772d5171406343c6a54ecf90222a24a3d4c49975e0f6c4f78f49188e204c2d58c489d0b3a147674ee38b822ce26dbc019003a54dc1fb943f1b6d14365778b5f160a14345d747bb968a2bac3dd8b009d9f2dc45798b3f1e0e2eba742cefb1c9217044b18f051a1627d45d78ec29c932dc45af8b531d622cd270dc1e715c1376e74c8dd79a8a2caa6dbc16b1ae935465958ad11c0e2bfa6a5d67f29b6178c6a280fd15a135261ff8c7e9a2b2d4c59c8d430ff134165a28b1518fe2b4a663d469272d32b62d885af011119a63318668990b2dfc5a98b7116be382c59a4c498f223e8260ac7ab012d045e3b7811697b34e7c7424bd3964a2c4c9258b16979340c43f343d187a22bea04bc0130f52025a51ac9d714692e5649c84ba950303149044a658b5e18fc78e8777295e0a547578530921f039c9ff47bb87b60c2473e47438e2e131c6428cc88c6f0e2c2ddc1151a0a34fa2dcc92d126e231c435805f182a195486e452f83ca1a3227bc40b15f513be56589f315d9118e6248b0287df182c1c98ed483a703b408bc01f105503b60768bd903a6045c1f7946683a703b42d680310e22352208bc1170b5a00c400f81d30e3213bc23194b91f7d13be00f8b4715c60ed459b8afb0ae24fa2231c117003e16b40e98463163e2c545678ae709ee16cc5018db7162d118e08b801f0b5a074c20285b32c5613bc5008a09124e21443498e4321ca2b7208bc0ed17b2045c1f785ad08c513e65948b4b27ea2d3a231c5b90b76118c1108088822f41342d68031003e074c27c85ed022e1c445404117822e18dc297890e8c6f2ce4a8087bb162914be08b852f165a2c6ca0e85658b3e3112297c78b0d26539ca128ae8822f2de408b856489f303b482685ad00621b3c00f81d31dce1c646a48637003e243c7df898124e2280c77884f90e8614bc58a474393021d0c9388a0311e64a5c500890111ce0f1c52283a914ca44fa2f6cee7006103b607685ad00623b9c2f64a6593021a4c7f184ee921f2c7c81b8b4f0f7719646224743960e2c049fa8afe8c6f2de45928b11062215922f6c0ed0b5a00c4826871914c11596a508b6b0ae24faa299cacf144a2bf2277d271295113461c48ed481db16ec07685ad00621c4400f8e1b0e2200749ed821f299e09146038a8d0aca13bc3dd944d04d903b62d6803101da007c2688431101a065c31b85b30b722994044949d1d9d134607685ad00621c6400f81d30b66134470d94cf048a1eec2b2452580de10c4aa144d1803e023c5328dda81db16b4018801f03a614cc40685ed09a201bc2928f1701da02242f8c38f172917b62d693f08a6716b4018801f0a9e1c64268c4d12ab6) (ReplayFast.packedGroup 6 0x2c4c2cf88fb104e2c9451085f3130d23ee1108b15164620ac00f8b190c9e0ae243aca2504422c5458b91ed0c1a2c4c43a859f16363f5c2418b190b82007c6288995164921d61108b15162e21d45918a2714ce23ec076882716323f0c7b18b2490eb0c2418e8221162a2a7c533887516363cdca77836b1762441473e89f5120a4662512c39303820cc24cac989144121d6184831d04422c54a77836b0ffa174673e89f5041a5752110c3310ba21c4443a8acf04420a6458b8ee115fa4e0412583a1071201345ec4221964608845738d1913f239d42e88875159e263c7408b128ba308842e88b2329de2b9c43a8acf066234644fd88511f5a26549c08afd1302007c58c8e071e3d26565918b1b1e6e26522e8c331104e28942b3c73515f9088619883ef04410b2e2b38451191a114c2058ba907ba1e945e7854114e908861c7833113d62c4c2cf8acf04422bf438c92b10bfa2c5c5e98b25144219644c589871a1e311c7d88f571b61088611085d306620e144f583ef009a0cec19e82cb0e324e9c90b8d3684430e142e8860b01ce08842ec4809995a0e141288abc8ba3314c1984221995a174419d833d101208849684c53870a16ac6568d57157b0d7c611811f839e047a512cb2506620fbc512487587de0cc2285c7090b3e49d46fb87db0f3221ac40143f58e2223ea198c50b06621c741fa803116322c543528875159e079c6588b25157a262c4c48f051902209c6294abd87ea00c458c8875159e079c6588b250a160cc438e8a2714ce3a0c344868f0fea19541b488271646320c4b68f0510a227d4a7993270ffa33cc1ee8abd15f9320e1fa8031163221d456781e70d12193c58b850b0662320c7fb4cb18ca6341c796433186622c4c1fa850b10ea2c54567898f13163c147fb8125824a170a198ccb107ea0cc443a8ff686632c741fa803116322c4c1988b2519622b9c78289f51a325612658c87519610ae6708898b13123c146408925057132c6a8a850a87eb3c7c65883f507262b3c57e8ee193e62c945e9c01f1c0e2c621fac50b0e3e31f458b850b13b632c42ed8bd3003e2c6450a83f497a7176c5e98b1c9963142c38f954907124e042fe8b13162e3b842fe8b17164a196458e8b13095e142c0178b1f07a2172c362402f9e82280c6878e090bce00bc6584ee1963a007c7588b188a17142c00f8f4b163621d4567882716463b8476f8ae713f2543c73a898f16253e263278e779cee3e02285c50b1e622c62512c5ab144a2b3a285cb250ca62c743c88811140638246878f4b0a162b3c2d58b172c52379c9c08afc9e9700c458c8f4b164a3e84567865303ce1a244c38c471d9d232e32986fb1f12280c78288cb0b813e867a5850a9f3b193c19bc3371dbd3d2e0188b19104e2c8c7a58b1b1f3a57644fc8e75194a3a0e3068601159e3a0c58b4f9d80623b845734f4bab0a2c6c79b8fa4812b531404a4e538c161fd243ace53104e21d2729cb231e9627d47294f4b9e622c6458e8f051a1e3d2c58d904d16263e045f28b170b562c527a5c71f24ca47bc79acb131f022c5a729d4f30ff25764115874f1ca521d65928f3116322c747968a031a1e142c14c8b171f024134589450b963a2c947988b191e5a280c7048791163621d441f84a50462142c81a85ab1626496c58a450b87262c74b14804b0c1a1c8c28591ad01264e62798c5ad00613cb63298ece9dc32c743528b231e6e0f6c5d8822313ea27dc4fd8ef11e0a239c7048ec110a23b84826867907b60c7437d8a27153e299c5678ff706ee3eb48b9938115fa3efc2048f7f1582376c5d44ee1963a2c8c5d889f51de2343c5898ee1162a2c647c08f1f8b562c5a4cacb1315ce2c8c5d789f51956265459089f91cea25241ed86a50e32167c3848f330f0e1bbc2528f4b07de19245674f0784960d9a772c59f1b4e1f6c98582db10d538be38484830ec60c1471789c51b493a4e018871913d93a1610e8d3e8573289c2e187fd031e17043fc8545153e0ae46b2894f1952186c22c8e6f00f9314e58d92c9164501f630f861b18a6058c03e851c9caf4d8472ac225195939263b183d7042a465c5df41dd8cbe0772197c30f019a0cba462c8c50479376e84786b70d6a084c23d4db78e0e2c1a5fcc7370e721e3c3c6941088230c4441c883510de10445fc44d989b217026cccb63165e2dc46178b3e9aaf094465648a99152170a16bc6fd05ad352ea9e94768f0701743c1485f901e217a601c72718051bd69c086f482cf059c58e4caf861232ba69ecc771fbd328e2ed8d4a95831a445604bb78e062eda630c7031ca902363f0808c88871a4422148f5868623d2532c1cd2c4929863838d56946b1e9c51a4a4d83a614a20dec01d03791e7634c879c93db16cc53046798df634f20bec17d14c904ee37d813a8bdf1e9c3a2417d994636e2070c01f1fe90226070808882df05bc044417382e6022208cc1190111036e06d80888187030c04440bd817a022205dc0bb011103060608088815302a4044401b803605f2090c01b0241006600c817c830300640c0411f8032047a0a0c1410111047669f811d18c1130e26186030bf116de3dd8eae823b34fc2db801f023604742118deb04124c1c7ad411d823a34fc2d5811519b61a942f79595159e2b9c58a80d31be917be08d81151a7e374469f81ef0b560ff4214943b274a))))) (q (q (q (ReplayFast.packedGroup 6 0x167c5a98b4f1a320f6c1b5830913f239f461a8e75041a2ce43438f011e0642247fe4bd996a62ca45a783911ca62ce47808f0308e23a8c5a545a98f0e01f441d8a43104e007c2d48bd9166a2d7c460859f1b7e40442528cf599ea177a6dfcb691fae0fbc5a24cf596be343c4c5922297b301f45218c2f003e1b3c5ec8b3114562bfc5958753156b193c3fc8ab51d3227d418a83131a1e2a742ef4bd98f0e01f4521801f185e293441385a917b22d6c1f7875316763c04781847116ae1b24751820d0a192f6632792231316343c7aa85de8b53290c00f8c2f107629344138bd91aa216a467a86111a321fd41c7948297b32cd458788c115c2386c5ec45a9809a293403e883b148630bc00f8d5119ea34642d4838f209632b267ac01f13f239d49118cf49a63178c91b8f8299eb320456b81e72a3d30d65a78b2916a639bc4fc8e75131e0fbc56a4c2f80fa1e1c55e438b8716394a521ca430c6e2cdc41d859f00fa1e1c1f78ae303ce2af458881d315772d547e183fa948718dc59b883b16aa167c03e8787168e20ac0768b611f86488c7eb898b16d6343c5dc9010922b263c56c483b80fa29343c38def1a7d1e666288f05131227d43fc849e80fb18dc617807d104e3a0a03ec7990c6e30bc00f8a4d00fa20ec2f58dff209a2454766407d8f1218dc6178a4d00fa30d456e85eb0c6e30bc03e8789186a2b74521904d1661290e31b8c2f003e01f46ff8789186a2b7448acf371e0618148ad8f2c80fb18dc6178789003e293403e8add0722378c3fa8f370c1a2cc203ec637185e1e24093807d03ce1e1c34786890f921f0432687f9236e20944fd8b0b07fa21441b8845090771e2456e8637185e007c03e898f1662528c5ad80611e1a1ff44fd868910a2193c77e8b4f122a386203ec7891312320476f8f2d1326214452694a31a323ae43fc807d1e1a20ec1b492da80fb18dc617801f0f121e544c58d0f131232045ad8d191d721fe43b38765124a3c1455d8a430f260e5c67a8b4f0b5637fc99385c30b8244d46b286551952253c30d845900f933d600f8b5b0c9e08bc09f83850846402a3ccc637185e007c5b68b590ea633d456d879903ce2d343278e070d122c244c48c81124a48943ff861f163a0f140aa8cde99eb33d468c89f9072639d4698904d1d9934c631b8c2f149a007c5ac8b6d2446042cb0d4cf596da1d4c31b8c2f003e2d645268eb90722378c3fa8b4d0ff2183432789f925a63b323ccc7530f1229348f78adb0f320e3c70c87f923ee3b323ccca4d23de2b6c31b8c2f149a1e1c0938c350f323ae4ac68cc91db91e6661a87991cdd30d657a8b979a321e661bb89f913f639d4428878707b6079c9df845307fa33d23cbc3fd1cea30d23c5d0e91b7d18de466878b2932203c3c386370f2e39ec55e8b0b13e63b823cbd49907de18de0768f1f0f2e1e643c594990f0e34c47a58637169e2e5c15c8fab206e488c7eb898b20d6343c80884a51ef92e5e3298abb15063e8c5858b97140628045038ded1852343c4928e752c8e49cc0828fc90c3518de0768f1f29323d2c329878b0f0e18dc87b8fa323ca3eaa7a5c0ed1e3e1e2ca4c94a30ca61a244c38c470e6a3d4a526ca4d0e32526278fc78b16b51a0e65e8c510d061ae26ffd659167d2f9e5778acb15ca497c6ff8be6949b3c7c4138a4c9e6f1e245ad8eb1169d3cb65b1878916c93c7e38c8c2e9b33497c57f4a4d8e322932315c3910c55293638f8a4c985f54a45b94a4d8e462934a098ccb1d9a3a0c6cc878916ca2d6c3fc8c2f13ea59646878f811dc316ac5a74d999d063b34665941316b236643fc89f91cea488c2d58b4c9d9b2cbc3c48b309d072dc43c48b769c431c443624db1931e2cda6abc78b154934b63808bbd1a8933e638d8d36990705543104665803e44ca330c6610cca21ba629c51d0c35283637b83670f6220622c7c64f218604fa2c3c763177d0e56328858f0d0d08b6acb83c717060e5c7df89df13ba279c4f48cc3178239d442894dd1ad60cb44bb822d159a033c7d6905f03ce10042c3422d93be330c6b5820d170627745e083971f7e0f1c19689e910a21f841ca83ff1b2635dc7859563025208c417f826b141a1c6c390942d045a2b6261fd59716192f662cf83fa97a72dfc5b58b730ae21a444cd4b25832a17ca458c79511610bf617e949296472b5c0698b3a957b1c646704ab59d321cb47b24a278dca0b9436f4a25870646ea510d2e10ff9265667c85de91f7383464f487581a622a239ec3130e7916ee1c385ba8f432e7c69f47719ffa56f2315c0e70c1618ac8f345f38be6072400c45f3817e072400d45678f261f0488391168a671e8461f4331894a327215cc38b13c5018619880610acd01061c4804084431804710406186621c64030882b0a66018459185f3159e088458a82b916363cdc7818d2d1626132c57342b984422c5400f8b190a66018459185f3066221d49ef87a7162640447668ab5057208143268771104921d61108b15159e0cc458f87531e0234b42388ea315cd14ce2f98533159d01862f98acf00c214ce7708b1680c314cc2f98343066221d430084c700c209748fe48758be614cc5678b13131e262c7828221162a0a641c78b1b2c6a2b9a299c5f3159e0d0c3fa8827164a14cc3008b13131e261c62393390b662c622f9c33110ea2b9c6f194ff162e) (ReplayFast.packedGroup 6 0x27446958aa70e32026c04f8f031566334c3474d2b966e2afc62f871907de31f45498aab1c0e2af454d49d1813a01e403b807500a6013c04f80510f0e1e9c89a87530fae27444e64b478e021e248d34ab7894a12bc9de8ab6966f2d1c59b87e6998b1c1c3a891a697a705bc0394b7f86be3d2c1b34b738272034c2d58aa696d7193c32c8c5e96ab331409b4b4786f22a5c1b98a9b06fa2a4c03c807700ea014c0278051166e2d1c5aa8aaa968f2d1c1bc8a9706e62a6c1b4809b013e1964346898d15c61c343838aa315762aca5a3cb3706e62a6c1bc8a9700f201dc03a80530136013c04f805118be2dac555864f0d1a262c687813f01e632845a34b6b966e0de454b837315360df4549807900ee01d4029804f00a22d566f0824b168f2e3c5564b3793a2279a571cec1129645043c38099013e1e4455b824b0dee3384252871b09ce2a8a55dc72125b527b66a789d7843a32b24e8ce752ab921d604c809b10ea2a9a4b0c3db27911fa64138ac68b5344a4aae40f1a52203c43bd876f0d8a53145e2854b28fa3c74aa140f181e254ba2b8cd3f08da133c2bf89d71cc5137638287e2876b265c4f786b70ff608341e2941e859713742b882cb07de134457185ab162220ac0f383b5166e167c4f642cb8ae20b2c2d48b6b0e3e1efe1e886c70b8f087c65645a98b522dcc2b886910df620ac1da8b370b5a2d54257859f151e2b1c5b08fc312c23e0471681df03ce25d43ca8793215116a62d5857189ba2d1c2e387bf16e6456c5b586fb0b520ed459b85710b3e2f94193cd3b1c5e0c9a2d4c7bf16e613742e385a922b62dac37d83931c322f4a2d4c7bf13a216a459b47bf8b8e0e4c26e8ed48b8f2b8c3df84dd0b8e1fd23dfc71f0e462cdc3f4898b1b6113763f887bf05962a4426e8607166e167c3058ae303ce1c6402685fd2a9e2c444f6c5ad15751efe26e860b15c6079c5b98607166e16fc69585fd0f7e25865b08fc31ced1efe2d684dd89ba16a61da882a89bb2d1c26e8afb1d260e3c4c58f050b5218443df8cd716fd1efe14c85710b822d1a2d4c4dd1d26262c6878f0515f60e3c59b8b470c0a2d543df882b0b823dc42b844dd9f6218142d4898b13ea25845aa8b3709ba1c642cf8fbb13da2d822d4cb55166e2d1c7828d0f0fd21efc8998b7f05961dbc2d485c09f633ec43084e93966e3f243028b551d26488c5b04fc9966e263c5714fb1863a029a7d5c69116952eae5438a4717553e9614387389f430adc9d78fa09f4732047394fa18d56458a7c1c01f14ed3d8e22d861b0bbe14f454a85691eab122481c84ba9ea71f8c4ef8c5121463ad487791ce9e970e1c0434f378646170a78fc5970ca21a1a786c4590a3931063f18c410fb53b863a786329d231e1c11892129d0712ec81c8486905319544144e7b897215a42b7861a9bbf1a5c6bdc317139d29862cb878d14c134de45c8218915727a44288cab060639a4200878f050a22aa68ac84510c6228441c8459225531be00e8a4c8cd320444098669122131a62e084710d0e387c2ef4c35940e39d45018d0f1e0a170463b929524e6428c6ef8ffa978b4a443b794c50d8a47d424a848d012603745264b979dbe54cc4fa43f592be00c41fa80ec8f7f2dcc01887be93a327445b94b79818a10e23e2c5af195a0a7c5268eaf0f892ad60e58018949f32b414f8bd50f4529363a3874b0b0614c23e2ceb7083d18de3c38637178a1bba20fc3bb0842107c0094625881631bc6b742cb83a644cc5bf82cb16f218945b9869901da2d1c03e83b50b562cdc5aa8fc3248d18963128b468f2f03ec07b8baa8c4b1c6407683b50b560fbc59b804d16aa3f0c571859f03ce0fec588838905e32af469b82f12a9d0b2e1da82cb16e616fc59b8d7b05321892165cb7900fa0b2c5b583b5166e0a642cf8b61158e293c5478b551f86488c4c58989131a3c1468789251d8217042e1861b0c3e11c423f8517030e38843a78da70fae136c93a81b30bc116a62388e208597539c634407d907618dc3cb8b552d161e5c41d863716aa16a403e8a4d0596394c58142cb90761e5c31b85a900fa41345aa801f16922d3c3a987f714e628cc55586cf15aa079c1b88ab52a1e2ce43fc8f0113ea27e44fd8d1508e23bc473a885101a23a8c34788f716961f243e2865505952ad65cb8aec8f2f2f8c3fb882b149a01f42d48e53003e2f8c26b883b0d9e1e1c8268c35156a193c56b83710f2d394e52e94848f2f007c07e81e71c0e2d6c73789f513f21e5c7c14d319a1e34c255ac22f1cf21d4c50d8ab515ad36fe049808f0c7a534261acb0b08c62b348eb8e6e97c716a441d807d0c6e293461a8be31b7e209c9c08dff85722b844608b4523c62be46f7ca5d274d36fe31b85a9076a2dfa61ac01f01da2dfa617c82716bd2f8e5f185a90c6e14d25f1c787149a01f441d85a909ae2ddc5258a8b161e2d7c4608be30d4a404490984a5185e2d142ef8d0d12e2314449285c10c3e186c29e80ad0a321cb47fc831312c930be24b8cad040a1b225f1c83b118201f42d4964317c62c3c6178309124e41344b88e90985f543c57c4be396be2c3c5a28be315f253fc7038ae097c72c3c5f18bd9a09a2b82521cb2916a62ce47818b4a8b53293403e883b148630bc413801f0b522ca45818b53186a2bb45ec804d15aa263c4c48c811dbe0b245a54c359652)) (q (ReplayFast.packedGroup 6 0xa3c37286e714f61a643c38a8304aa4edc3a2451f803e2a3c32c851f1a1e280c714451f803e2a3c32c80370076179a282cbbd227511561898f1487f71164497892909121d6428e42f1884e0eec14b83bd02d601cc29c8f3f02e6115404f81c902aa3e349f1801f03521c9c5da87450f0e209c17883fb1e3a154c2ab81691a7e1f8c4ef89dd13ce24946858e750a0a2d645a692231e3e193c64e84bb0c3a3f1c49d450582d23cfc69f87e313be24941de81550a0a2cec67d8b388a0b05a479f8d3f0fc6277468589df18a20ef40aa85c10b860314282888b0676147c1c086130456098c3b8848309be2cac6cc8b288a0b1f8c4ef8c510b8200a44f38e7513ba342c5e089e517e22494282934d009e2e0c649857119f62bb458190a306123d1478f8bad0ee60d4a2b8c04f160a2bbc5a48f4521460c2412488390b6249b2282c7e313be31442e189250a0a33ec5918aee8a0b2bb47028ad487f705acac442f1884e0ef41dd809f1e7e05cc0b58bb50e8a3e344138787052e07240aa93e3003e06a45ae880d16de2ed403984550e4e3c742a98557168634fc2368b511d622ccc0b482f1161a4d341b383610c26097c28242f1809e3ac4599864f148e2a1c03985391b462d9c3488e2d096e0bc409d92c317522fd449485e30a3a436c4b842f1809e193c4d289ab1c1231444928e75138e187488685dd0a3a253c40141698df21b145c0409f853e0a5c0b9816b0a4e01ca04dc09b148502764ab851c80f301e458740998cd2257c5054075813201d41c987190f4e1bc412286ef13c615c204cc0750e321e9c1c98a91157a1bc41228d3f07de209c00f86ef094a278c04c8f9102d221a42f7874f013e0834050809d0a1902865a988c119ea2cd204fc6c908ca303a04ec719003e1e9c55e8a910de2091469f807507de209c1c989e301323e440b486ef10d217bc3a7809d094a1fe44fa8d0f193902765818b3915da1fe41b5830907b6174204cc01f0f4e1bbc25280991486007c04e8b3b164e2cf4327896a813b1e9c37882450dde129400f809b0c9a3ff49f1842700264ea4a2d874d076602f453c809d0b8225a4782894b13ea2ec47bb409d8906193c595409b8bbe25c46878c811316384476f8b2c81332d4c4608b45126637e203cc0a1160d01d638c87a7104e2af437882451a7e007c03a807916a62d7c7038b0e80f301d438c87a7157a1bbc25286f10462091469f801f00f22d244bd8b0506e2026c57780991a6227d204dc1e71ee60bc432683fd27c5026620680978ff21d7c5ab407980ea1c643d38abd0de2091469f807908c6079c34489891902249430d85110ff21d3c2f7407980ea0dc438c87a70de22a441228d3f1c0e01e447b864d27c60ff44c78b29012e109c63f806080f3381c38c898919023464576838f25b601de76f8b4a80eb1c643d38abd0dde129437882451a7e209c00f8ad515ae2b843278075132a2b2a03acad70c9e129438c92b119fe25c46878c8113163b7c7088ad915a213d4164405396be2c3c5708e0716a5014603882b48047013c01192fc809f2cdc55f8099009e3cc4557404f8c1e027456185a9155601d403b805100f2013c0298099155a2cdc55f809b013e2dac1fd868b1536262c4c48f891e0a32045519381154e1ff46a985c3078a2de454b460f952616a4555807500ee014403c804f00a602645568b37157e026c307904d1f122a8a307caaf003e20ac04ec60f013a16b4557409d966e2afc3f488751526183c59b8abf0b522aac03a807700a201e4027805301322ab47058663013a2a8c37d860727022acc54d898301fa234c54b48758c1e2cdc55f83930c1621d45639101013921d659b8827157d02762d48aab00ea01dc0288079009e014c04c8aad013a027c6d5460f966e2afc3078a97010a02640188aaf013632c43f4460f966e2afc04c8031155e2a9c03a807700a201e40278053155a16a4555809f063a183c0698a9307262dac7dd8eb113162a8c6878e71189d183e59b8abf013200c455785a9154e2aac04f929d1f7516a659b8abf0b520da41c78393152e2a4c2d588748b5316ac59b8abf154e183c55185a92aba2acc4c5898905323c146408ac30b861ff468c80c5078a28f454b460f966e386455f45a9890601d403b805100f2013c0298099155a1bfc04f860f17c90bc61b58cae8133026446685a8813316a459b8abf013a01e403b807500a6026c027805112c20bc45538099152e021454f8405112a2aac14c8e190e6a3b9c8908aa315362a4c241870906e245a49018450912b026c04f8b6b1f36337204ccb37157e25841788aa71daa16a404d809f01320ddc1b58a9315364134302824b15462aac5b5868d131626346878ae30bbe1c2455b8ab285e316a459b8abf0e320fbc2d589eb15262aac02689f305e22a6a04cc9610b52026c04f809915562dac346898b1326343c428908d2a8a03cc2058c791535026659b8abf013201e403b807500a6026c027805105323864773912115462a4c241870901a645a444a813892c316a459b8abf013a026404d8369071e0e4c1c48a9715262a6c205830908a2246c44988f3174e2dcc55545a9966e2afc56385a9104e2b0a2d4c5a9166e2afc1b4838f152e4a0c4b045a998be2cdc55f8ac70e3227445518e531c322a6c5558e070b522a4c3af92651565274659b8abf158e) (q (ReplayFast.packedGroup 6 0x19ce02786728baf00d42eb4803809e200a53dc035009e3cba23dc04f006a11ea254c035009e12a22b6c035009e15b23d2c04f006a1e9253bc035009e473a258c035009e12c216bc04f006a0b5a259c04f096529ce027911e828b00d4027814494df00d46da4175809e00d40ba4253806a094a535c035009e43822eec0350bb9299e01a804f2441093e027824e94c7013c6a34a5f806a013ca8c4a5b806a013c6fb4a17806a4032505c04f1a9527fe01a8ff8881f00d4207491d806a24724e8c035009e49d24d6c03527c924160278035120926ae02780352b310f4e027803507a525de01a804f201125ae01a91fe92c3013c01a8e8890e7013c01a8872929b013c01a905c9217013c4854945806a013c7f848e1806a013c50b46b1806a1ac244ac04f006a466a447c04f226121d60278be090df013c8c3486b806a423a433c035009e41da432c035009e4212431c03521f9213601a804f1fcd210601a8840801700d4005483d806a20f241ac0351069211e0278035205920e601a8838908b00d45e5483f806a013c5d4483b806a013c4374831809e00d443547e9806a013c4234773806a013c4324081806a013c0404771809e2112385c04f10cd017e027805e8dcf013c4314663809e2f3a325c04f1ac918b601a8ffa8c1f00d441845e9806a013c69c45e7809e2fd22e8c04f175916eea958b6d0e062cc22d8c9f315a115c67048d0f2ab24fcc56c451f895e343218dc0350635138e95d854d18dd06060e58180823f0d8c08f835e8573535459041578e9a16046ee413596422f2458b40418e36305201cc7130d8d00de3868da6806b00d40208a87006e0de41be8a5f13da296a01bc03500822a1c098915f227500d60208a87006a296c1be8570806b04d401a8a8f00822a1c0ab8a7f007200dc4ee8bc11a1627fc2dd8a6308164c7a09ac041150e055c53f916114d600ec64987e70e0e29ec1b48041150e0de455d8a5e806b00d4539815714fe04d401d8a6a826b0104543870d0a3d00ee38d85b2806b0104543803514c60dcc2ed8041150e457c4ff40358bb6010454389ff11c2279c3f38a6f06d20104543815714fe0df41bc8a5b14be00d49d38a6b271e446c09e40358bb6010454389ff12ea252c0ab8a7f006a00ec5ed8a7b0e164252020c1351a1601044ff4135911e27bc09a8a6b008229cc0ab8a7f007200dc15c8a6309c6296ca7f8a5f06120dac1ab88f3140616c46788a8e8b63209c68c8a8a89c700d401b8f288573055c53f813514d61c5c15c8a5f070a394c41580850de90ae62718a6f111e04d4535815714fe00dc6cb82b914b5138e09a938114d504d609a815714fe138c1f78a5a89c7138c547804114e619640208a7309ae00dc01d85e712ea252c2d88a5f200a1c242e88a7a8b6300ec0208a7300723dcc531803b008229cc2718a8f006e179c6878a0312ea252c26b815714fe40143848a7b1c560e82271c13509ae01045398035006e00ec00f8a770c9e17844ba897912962264802870914f6174450a8a5f14b60ddc6b9413594de138c09a8a7a89c7055c53f804114e600d401b803b0b3e16c427184711c4217a4547882b109a1dbc54145e982ae29fc01d804114e6167c01a85b109c611c4710874f09ae007c4138a770c5a02822d8c037128a252c685898d211a3eec7c18a8e89cb1c44ad3413589060104539803500761c2427289451a1644ea020c1350b62209c547815714fe00dc329864b008229ac265860f14bd01062d88827151e194c0208a7b007a17a2325c5b1104e2a3c329804114f617f43008a6f007a29aa307c8d309a2298a2d8c15714fe1c642d88a6b0b67131c3d045b19516055c53f804114f61d7c384895d107616a603a882a808316a40208a8b0b6229dc5318037104e2a3c2d9865311a6297a020c04106d216cc52f89771ab223c22f4c5ab14dd16ce1c780408b6301041c78299151601041b48a5f12ee23c47d180610b56257a09ac5b314ed01060ab8a7f0e22042c52d8c7d14de3edc5358035006e16c44b4896d129622642e88a5f01a604d41b6804114c517460ab8a7f006a00ec2cf929309c516c60ab8a7f1aa617049498a5e8b53055c0208a7e8ae300d401b81e716a9147e26b916118764012282c38717bd055e0ab8a870e02055c543850514c60dcc2b845058a0a29cc28f8a5f0b5229ec2e88a5b22ea03140ab85b1150e00d401b81351972279c6e045d187022f7c69f45b186d2047441645a982ae2a1c01c803b0c9515c60ab8a87007200dc3f289e513ba2fc45e092d92a79147e0ab8a870e0214145398157150e00e401d83791e221f9453d89df13ca32044a58bf12a7a1b9c34c8787150634fc68c8a8b0efe081c94887212009055e2828a73007200ec28f8a7b0ae22a3c2d4883f135626b44a688f902ae298c2d5838914de38647778a6a8b53297c2b88a8f0a3e29ec01c8ef90f2220fc5458bf1010a28147508a668ae3147c53d80390076209c54586fb1cba3b7a2a9cbd5053e577a28fc50514e60a6454591330a0a29cc38f91ef14b60a6454586cf006a00dc0f3851f14be34641bb8fef13e9147e0a8838f0239141601b803b0a3e29dc28285530c9e17a4687898b0df6384453d8a6b24ca385452d4553950e1c042824229845242b2282c51f14ee1b3c01c803700761414543864f0bd225c44ba892517e2) (ReplayFast.packedGroup 6 0x3b9c2e08fc3198108460518b571c5e167c38484830d221e4449f8c6a83bb0774577821116be02141c780a316ae0cdc76a88270596112459586010dea0f945a44449890640cc4c7433783ba2bbc1088b5f010a01841c78b59066e2d2470c8b2b0ed20b2c3c88449131d1da61088c2e866f0cdc1088b5f0bb61b5e4138fc2866f2d640ee8aef04222d7c0428061066e280c4138a8905950cde0518b570df61a440ee8aef071e3bc47828337169238645958c1b18e63b6a19bce091a1e3c1477886fb0d2228dc2e085c30bc63f6c615847d018a032406880fb067a282c10689728423077457780a316ae251c5958ca50c022d2419b897b16b21a441088e791c2a3cac582898b00c2108c68786d684231bec3af81e7146e196c108898b138e27d43478ae3249e1dac1ef88628423195c32d86fb0d221d7c0938a371de23c146878e091da230643b485c308fa083406280c901a214ec5058b0519fe08444edc13b10e925ee0ee8aef128e2cac6528723066e079c3008b4901462d5c51b80751bde2d6c0a68b050d2627d44fd83711cf22474428865b0cae323441d433783ba2bbc4a38b2b194a18045a480a316ae3f0c19b494781462d5c3fb8cbe83bb034c0518b5703ba2cac4d08eda83bb3bb45af80d3063a049c0518b5706ee354c4b68c5111da21444c490ab03ba209c7e18f0e83bb0ddc51b85351c3207741c481e7160a2444646868f154e218a04bc0a3012d1f16b3087bf8e3a32941c7822b2a1e336c17684fd0d91028e051840d15dd18f60de822b13060bb4026814714a918de38f80750f7d04de302915a814718dc165882716be0f6c0518b050c7a27d44738a45041a3c1409b8d7f167504de09b8a1515ad1d9e3c392068c7b18dc16588271a322d7a09bc0a3160a18dc165882716be0f6c093863d12f61ff431b82cb03ce0c241b5882716be0f6c4fa89fb1126239c4798851026e29141ab8453008a083411882ff0e3e09b231ec6370596209c5af80a3160a0c2455085ab1675028e31b82cb104e2d7c0518b4907a22b5c63c8eed16750f463029548814718f459d80a3092e0f4431e8b3b0146125c59584710c6e0b2c4138b5f16b21c0c75e8d59128d0f463888bac814718f459d86370596209c5af83d10e2238841c5874f15ae2ebc1bb81e713f6214405193be87a318f459d85db063a18dc165882716b20f443b38b2b0712276a3b3c7030ecd0f463c3807d077e0f443e295ce8ecf18dc165859f104e2d7c1ed8f330e9e2f7231ec6370596209c5af8a371a3227d44fb89f91e0a3b0473a8d5321de2ffc56b8e5916564c94708865713a22f6c5ac8703146236943b3856685db08ac38f838f04de09cc17682c9058e36a43a44637919a18dc0428fcb05322d2466e8a031c121c7c1c7822b2cda1c7c115929116b60e3c5a48b2b12b22d647b88f788c6f0a6431e8b590e222adc3c3807d1f221dbc31b4ab78c7a2d644078fc316922bbc55b8b0512220c241b5928d2812280c25288f319764ef255bc711297118f657787e10f222d244078fc30c7a2c14aa48ab71c4a2b5c8a489a923c62cea55bc63d160a1e445a4880f1f86396474e8b2a8c7b1e44367880f1f862d244f9928d15ae280c9328d0f156d024ea858d44811f024c047863c9a1b1e3c5414cf583460fc419d41ff83f607fc1744cf1907630e411d4189983a342c0c441e3a1ba43cc0f14cd3850a09fc5414bf996b22db4327875317f132be12293589927017c49b4c798bfa552262fc8210b152ff61c88bfc97972f2c28e4433a97e10ca627c70b137a1db24e4c9c91b4d31263a895e094cf07940ef8a669877100c5414c3598923d0a114c721045117fe2ff8cac982b087429d4c0f8846553466f4bfd81ce4e446564bf98b3e3bd46d34bf595aa370c5944be196ae2ff45834229900a08a2277c4ef15c92f7e7d38ae4829f039c1c6860900964ccc0a74bcf8ce620fa5e5c929107d2ef64f98e070596007c5ab4bad995a16ac12880329757039c1c68df0975328746564ba795b62d647038b0897074ce47069218943b091450e45d584564ac41c78ea30baa0cf240cc42910312de6a6286ca96e7271c4c5870d1a062d546d24afb9fd62bea072c0e5034d2dae70a8ad896ab077c4e84b379062040608088449647004c2108d1c829b295c3fc414b829a09740a5467f86c60d84118867e95c71e546754ac78572273a561cb51281e193c00f8b5c957f07940ef93fd0c951d967a2887519c50626ae185e4813b24946408e6f0ff21ff430f861b0ece1d940c4845d0ad2017c04e4abb907220ea559c7e105963f0ca8b8a0311e6343c78286ed0bc6000407988dd140e39d455994470bbe2adc9118f1f15d2280c7828d3d0c592ade6eb8b588ddb3f0c1658b3915da354c2058d8515aa1bb40798ab38726313a557cd9d169916c62d88b2885eb274417a4aad88c22aae41e88a0954f0f64ab34aa39eda2cfa54fcfab16992a6e422864a90a720c432546b98daa46c435c44558d22214a01ac03508a9013e0278baa952f013c7d04a93806a013c7a94a91806a013c68a4661806a013c3304a8f806a30d23cbc035009e1e5a2b3c04f006a159a458c035009e22c22dcc035009e16e2545c035009e3b92208c035009e1042543c04f006a2fe2541c04f006a3eba285c035009e142a53fc04f006a376a3c1c04f0f05)))) (q (q (ReplayFast.packedGroup 6 0x59ac33c826684370fbc59a8b45014201d45b48b7700fa539a050c21b014218f457c40a18e3e02848f78ae104362d146a98c511312127a050c01f166a23040509025295502865a9801f1182025c10d8b45166a1c7c03a814716ee2f8c9118af9131626244c691e3253e3c1447989251d822b842e0861b17b611c428b8b0f1f52028493d85dc84371c7c1f0801f0b562d4c4608b352956343c4c5801f2446025a050cfa9014101261bb84d7003e025c5a291e301a6354c46086510caa22a44b68e19009221441c48855161e323441840a195f21be459a870316e20f845a280a11dce1e6410d40a1803e2cd44608e1113163c142e084db01410f8665693dd0b5628721efc4c927c10b7e23386c4812b045c04a40bb8cca025c32780ba84e7065c2f940bb817619941398ffd0e3e0b7c1ef8255233e1b147c984711a3227d478288e71572118caa485cb1dc50f7e16f8665012e194432a8a33017609cc7fe87690c721d4c3fc89f513ee239c76089b71e262a145948515209a2b541ef87c51f250f7e0f383771f0e0f844e842df8cca09cc7fe871f017608341ee86390ea6199405d82731ffa1c7c10683dd0c7201f404b86510caa1da43fc8a3313ee27ec76089b710a22a1497381f31e2614541558b290432413445988b915aa20c438581e706060b7c1ef844e87bb0954363427381761da433280970d2209cc7c9875f0df62ec41ed89f513ee27bc1118ef11c123b047688c95021a4c2c1098655107e0f7471c876919e21b921eec457106a0d6e18789ce84e702ec3b48273041a2e5a157c2af08710d5e1e283cd08720184157c42319be2c9464542738cca025c327831d01761da434886a50cca025c7e187f70c9a195432880770ebe1bec5cb89f513ee27bc7788e091d8230dc4918ae3107622dc49e827308c636a429d83c503420abc10b800903ea27040f983570f0e257473d86e286af46dc412806105930ff41d442af8fee0a9c98d95c507f109ce33280970ca219547e1875f01761da437d86a50fee01dc4fb8ec115c620ec45b888913f621444fa8e0911e63bc45cb86910c9a09cc3c3882507fa0b241ee82af0fb61a1422742c9842e27548d8800506b629641a942738dc24c6c8d840bb8cca0d5c0a380bb1ff9051e11582c88177199404b871906ae31341c7864d1f860d9423180750c7201f435287591b2219644fa80611e0a36fc05d8339067a0b1c5f68273028e0134a878fd2817719947e180750c721d6404b869300fa1e7c6c889f7136e1ccc13a89f91cea27d4778864d06ca118c352865900c21fdc3be851106ae0e3c106821d044e1aec23880bb256e193c7798b292a1e413432188430b1a1572421c64915a902eea8680bb06751e7e1ab864d0cca3f0c1b2846300ea18e403e80970fee1e7c10e822704563ff466586590d2601846018dbf078a3ecc51e950d01770eec0ca80bb084e006a3cfc357071e19947e180750c7201f43fb82c91ffa332c349884318050b2638c8c4d05921b242ea84fd0c790d5e32686651f860d9423180750c7201f438c86cf1f261d4c1ed8d1913ea27dc47388f3136e0dac55c9331061230c43cf8aa50e621cdc89f869f0d420aac1ab821901562114459479f841a18e433280970fee145c28c8d290d261a847fe86c90d8e35c42ac8073054e08644598845015622523b5c9d108a5134606680d515350d9638c838907aa092c2688e532a9e01340a18abd103e0d923b4c56b1699196e42088c48cb30f347fe8693047e18646014639969e15ae32c864f0596007c04b450da58248921f2c79f10e90dee6d089e71cea2794ad4959b2c8e121c59b892c866f167c597429395ae2c641bd83ce82ff18fc78e863926ca05fc14942cd8c7e3c7431c829518dd0b161c3952306c501de03b8b5284e3006c05d426f8f122a1497390510faa16e42e4421184de0b1413841dd9eae177a067c04710b220ea051c5f11959025e0ee8b3b01462d5c04b8b5f0b56209c5a482cb019e2b5c1c983ef066e2f1c5ac40cf83ba2cec0518b5713e62c141c48337178e1cd45ac409783ba2cec1088aef0146033c5ac809713f621444fc8e7513ee26dc4fa88e707de2b5c5ab875f0fee28dc1ed837703ce263c4158fad08a62cac03a8303060a4e045ad807d160a14343498335180a0c2477e840904260a247bf8863119e35e42b58080819f028c5ab875f04222bbc0ee8b3b0fc228dc37d83db175e27d44fb89fb19023bc44738e091d82214433c8c951da22b8c10982cd165626a419b901727020da456b8b05266245cc7d680cf08f61024560883e859b028c5ab8a37059a16ac5a443378fc22cac4d48e6a859b1bec348951f1b364fcc0ef81e504cf198c458421183ba2cec2d58b4903ba2ceca878b2b0b3e08445af8085104e01841658fc3188908460518b570fee077459d821116b20fbc56b950f1656079c415951f00ea3204609421183ba2ceca878b2b0b3e0e3c0518b57146e1a445e382cb104e2d7c3af91d518c2196c45882110fea0b3456b862b01ce099c52a42cd8ebe1c240f3884f2a3e0c1465e8c811b36493c1ef86628423028c5ab81dd1676543c5958bc70596209c5af875f0e120e3c30587ed15ae01340f3884f2a3e0bfc65e8e4504e507760ee8ad7059a08442df80a3147108460ee8ad701462d5c8268b2b0906209c165821116b2) (ReplayFast.packedGroup 6 0x27d44f789f91e0a248c73a8c770b86170430d861f0d1223dc0c280ad0a7a116489681ed13fe1a7456d44358d4a05643f887ed2266046414085bf0c22135c05d801f012e0fec4fa83571e0a20021fdc7fd29e60f14211931319bd0d5e2df89f513de3c14687892318ee170c2e08ed9086a186c30f80ad0a7a11642448699030e27fc49688dd19520c3418b8acb15da28b40b1428182b244cc306828107f6007c1ab83db15d10fee08c81590c1a0a045948b2f024e02ec1a19133003e025c2df87fd1c9627d44fb89ef1e0a343c74f89230b82178c12490b70c3614f422c81ad020e093c443892f07f6566c2444281823202ec14083359d761ff2140c1590c1a046405d9133003e025c2df83c51c22262c4c48e9f124a031430f843902aa337ca7741ed8ffa392c4fa89ef13f23c144918e7518ee170c2e0861b0c3e3c7cb238e11015a11640d5848913fe24b4654894f106219b428e878f05020cd20acc1592266046405d801f012e0f140f685b529de512c66f81550c3e248c4f78ede8b6b007c1ab41ed878a44cc05d801f012e07b44c4818512c6248c30f815519be0f3403041ed878a007c04b8c81124a1fe430d861f0e9e14440aa8cdf29de53b46798da90d862de20c2c3c5017638441ed8e150b86031421c8ae91cb22b2a0acd133023202ec00f80970ffa27d44f789f91e0a343c4918e750c3e38440ac8185139e02d42da81ed070a25ba2dac6a50176354c18685b518ee1704939964713fd06160ac86a52266046400f80970ffa27e473a80bb1c2227d46878f05030a07b46a981ff0b6b2b5472c8b2883ff177c63b8fe91f7507b65768ae90e3a31a20c2d133003e025c08c80bb0ffa27bc491861b08c227e473a8e110c3e27d478285bf070a33cc4ec901d1d3e2ca434c8e4b0b82591c056818b20c215820acc11901761ff44fa8d0f1e0a05640c29613153e33cc2f185c301e6031429d825b1ba90616899801f012e046405d87fd13de273c0ac87fd13de248c30f80b50c3627e473a89f51e0a27dc7258c770b86170478f9647030a06ac22c86e313a221ec654894f10622114336851d0f1e10040ff4159a266007c04b811901761ff44f789230c3e186c4fc8e7513ea343c7828e1103da50640308423071205620f6ca9f0bbe31dc7dd90a7152a3fa20acc36101e61ff472589f513de27e47788f051a1e38244918e7518ee170485190ef027e186c30f8f1f2c8e116454f8b4d169634bc0d58679141504662fc8e230bf214143e285bf023207b40ac889d1a3104661c487f52266007c1ab87fd13ea3c142e180c50a76305412d8c230b6a04622fcd1330fe21414300804d0fda414c69f45058a0a34fa177c2ef103a17e2400c5c104aa4b323e2d1330f3f0e2408e4759841a0f72371c9f513de27e478289231cea170c30f8e15221a02b406b46bb940e39d47088b29151e2ba204ac03112be0252336c0ad030e058a332caff17ca2c1a32cc165192e20fa31cc65315962b945648e148c572b2c5768ae501be25c46f341178d221d7c4b189691e0a273c5f489f5192a0c844004095822e0254a3e8e208b37194c6838a7083db2b2c5748aeb08922bc20cdc19b03d9151e23f859b0a2a151a2e5c9b1139e1cc439983170adb146428a827f1535119e4b88d0f18a2280c2e085c308fa15b20b9c17307790f86500892514063c142e18327830e187a133c8fb203508863038e6a8437134c6ee4093815a187a029c98b130e343c6238f7d1eea4832024c82b003e024c029821b161e01244608b5324ca39e457040498b56014c049860104360c9c80b815115c2386c0248af88437086c049822101264e0404980531cb22b8400f88c11c362d1433691e313162be4096cf050249014e10d809300a6088404980532702024c10d832700a618e45708b5316e2007c04b88c11c360f843c98b6914962d1433691e31316264c57c8f051a1e21442e18fdb0bc628b406280d113a204b48da8a3c80a7024c587846715c2014c300826680a7119c570821b0126007c70d8c4d15f201242d5805287c3024c5ec85cb0c56049c70d80930436385c1c783e115f118ae587826784ce2d4a2e5cb69064e2dc437d86910436024c00f80970b961d8c3b0862b0c722b849c08b531182292c5a28e2d096e12d470a898b1e0a343c70485c3145a03440648a0a8c731834990462b8436088404945cb864e2da45b886fb0d22024c31586010b9518ae71180928b970c9c5b88b53003e230404980970c0e18347168b4515c212dc70a898b131a3c146878ec10b8628b406885dc89b71bec4d289c519c63d14560883521e9127e37d8691124e236c46f918f134a27144db959b11de3d1456082e304dd119e8268092864f024c8268093064e543c049821b064e132c00f8dff00a50c9e70d8ae101262be419383e18b560122193c01f0436024c729805284cf007c703809684371c8c04940a188463ef2049c267166a086c2cf801f1c36024c10d80a10b562d1424f8cfd1ad9024e460809316a5099e59a821b01422da43848ae10b3e099c03e8ccb0fa6273473a898e84cf01d45b8421b84362dc459a8267168a167c0508b350e062da46b68933064d099e2d58b3504362dc4381859f003e025c4608b532a26024c7c081e503be25c44ba8d0f197a252c5f8898b09ce40f4022862b15f202845b88a4b16d2)) (q (ReplayFast.packedGroup 6 0xcd64c48c811a322bccaf682df84aa2842117c30922f106f62ce8648835b145430d419d8dfa4bd46c7958a82df0a7c79f8eb718dd056e28e81219072254a08cd3a90879045e055835481bf01f4af3814c813b035c41e888080f301e404e8d3f1fa217c41e280c51a861ff204dc51d225501e605d807900c2045c04d88f71c8e322204dc1172266007c04b811901be02ec03c806102421d0404d8f9d06223dec56d4121813a0e3c08b811901be08ac0ad4117a09a037c04e80bb00f2018418e85bf0c7a16fc3fb8261093a290a04dcb071f3a2b3203cc5bf022e1fdc04e91330232037c05d801f012e0e3c31e8cd704c2384478f88291486026c03c8a2b165a12d476f875f1ef600d44fb959b1075045e04e812102de598408b85c3018a0e3c6f8416f80fa046406f80bb2266007c04b904d029a27e473a89f51a1e3c14b3f835711ee31dc41486fb10e608ba090c09d226602ec00f80970e4e05bc8268121033a170c0628a3c833b0464899801f12c63c1468589f503373b7c1ab416f8b7e44cc00f809d0b7a1c9c0cd87f701be02ec32180972cc21c7412a8f910242595c3a2807305be2eec05e816f012215ea0cdd133033a1ebc3d68013084e16fc00f809d0b7a1c9c08c80bb012e41340908f8d017228f2090c397078a4adc3fe853913ea27bc4fc8f051a1e248c73a85c30b82186c30f88f7221a42dc22c85608173066cb2081d5024202e20cec7f7013a44cc08c80df0176007c04b85bf0c8657d40d6860d2cc20e443be814d14ae1fd40ce89f51d324b2c782851109fe140c2ae92b72c7d06b63c3809d0176037c08b85c318ee03141c78a3d067a0f141158e4b03ce077ca518adb15b21bec43941378d0e23dc2c68dd90bbd045e05d8c511e0a26244fa86891cde528a04ec117013a04dc0d6811915ca037c5798a1f022e1a9404e9133003e025c0de84d7066a2bd4a41869906ea3c044f789cf0a2a1464189831513fd0cd638e83dd04fb087c69f41bd835a045c06f946b04aa3b744c5871f1e0a357a0d6c117013a04dc0d68117023216fc0de8d1913ea1c7c18480df1e0a239c46e8d5315721a6410683dd15b906f62d2889d2b3d06b608b809d01be04645848309154204dc56d4117a266007c04b811901be02742ed81ad066a045c5848a3f06123b7c781875f07b60dac8ae8aa11ed627d44fc8b2f1cfa031406a80cd15b61a5c34a8ef111e639d43538215214229fc26881d704fa419a08bd133003e025c08c80df013a176c0d683350b7e1a440de87230c023dac184830f12a22e5c08b899b041a567c47083930096060c3a48dc923cd0cd65b18a3b160e5294688836b22ba2a844fa89ef13f6033447988dd1246214434d869d106a20e4443889f04fa187c19a857908124efa19ac1091b2619b213ec8870ca2195441f810922f106f6348827d1e0a23741848664835b02742ed80df023244cc00f809715ca2bcc50f961315e23b7c781875f0df62e5c4fa89f719023d944cd81f51c123b04acd831508fa121400588351582136c4ab883f0f12195428e8e98813b037c08c9133003e025c3fb80bb013a06f40d68ae515e6287cb098af11dbe1d7c37d89f513ee27bc74c8d0f123a566c0c485690ce220ea0d6cd1913ea27bc4fc8f051a1e248c73a8c770b861704851813f0c36187c708868924e60cd40d688dd283219b41868aaa866b177c8518a9503fd06f65818aed00ee2a7c693409d813a2bb40de80bb07b60cd40f6d04d1651027621c80bb0d4a44cc00f80971dd6265468c83db004a02744fa81ed12e2262478281fe887306f406f9133003e025c5798eb1086b413457441bd823202ec0de843515ca39e457644359dda06f21abcbe1169506f608c80df159a2b6c5658309037a3dec56c427d93ea3b7a0decacb02322b341848ad501be2b6c05d9133003e025c352871f01de265468c83db095e39f43ac835681bf037c0de80bb023244cc00f80970e3209f435281470c563bb468c8acd15aa27d44fc83091e0a343c73a81ff11b909f6899807501be06f405d8119003e025c52b8435063a01f40a68e9913ea27dc4f789f91e0a343c4db89231cea31dc2e185c10c3e23dc886964708b21b8c056822f17c221ec4408c09108a09f43b84435a26601d406f85bf037a02ec08c90c7029a27d44fc8f0511ce39d42e185c12b3e38545658905157106f606f8119226601d40de8a57055e10d40e0c38f038110d63fb87990b823fb486342af8e3216ca0dec7190b6616fc0de8d3e81bf413438c913300ea44cc3678119003e025c8f780bb086a051c15780df12e226247088aff14562ba45988d191dd60c243a98f0113de42dc7b289231ec510d63678a57029a026c21a8e9913f21b8c2b4845d1cea21ec7088b94886b16fc3fb809b148601e425283090dde1e9c52b814d1d323d944fa89f90ad23c146878e751a7a07fa157c0bb165218a4576409b8b7e1fdc04d4119a266046415783fb903a2af2157d13306ca0462140c5f7132106163d393e302b3168c69f4119868644cc00f8097023202ec140818502b227d44fb89ef13f23c1468789231cea170c30f868911ee3c7c05681ab225a178c1278adb15b21d7cacd4159830a05643f8913302320a0400f95d90ffa0fec1e282ae830b10d40c296770ff9061635281592266046414085bf0c22135c05d801f012e) (q (ReplayFast.packedGroup 6 0x2d841ff8b05074e0ff42d989e910a2025c5ae837908a6090432686852cd220922bdc441060a0972120c5b313be16440b283ff160a0e5c7e58b610802100c04b8b5d198635ac1bc830b078e0cb44f4885113ca3b04480845303ce2b5c0c586a5146e2f6c5ac8241056e0aac3ea83af0af622c2120c8630fb21f6c21b8c97116a09022c8c1650802100c04b8b5d06f20c2c1e385b313be330c1968d6b13ce39d44f28ec1146e2d5c10a825d0316110443187db0d56249a12eca370357443412e4165878e025c5ae83790b6627a4428844d0616277c661832d0316112c6c68d6b120228dc1d48e0103e606ac05682d51842059444f88a1116e1dc43b982190b221e3466245b3812e347c5ae41b7878e0c2c48d891911ce240419683a91c020b840db80ad030e19621d3c09716ba1c043868e6716b22cac7408bdb1676349456b40f78bb6193458c83c7012e2d741bc8fc31a3e329c32b89df13d2330c4808851074e0ff41ff8b05104a1e1c07b845303ce1a1456b92290e02399c5ed8b5881ef2c641ff8b050802025c5ae837906160f1c68f89df19860cb406289e71cea31446538305088203dc0c190ef05262cec34783870b3e2cac025860923cd03de51b80f6874f025c5ae837906160f1c1968d6b154e363422590e506060e9c0568e00874f1dcc450883110f60c2c04b8b5d146e03640b2886703e60e9a2bdc0ad217913ae181841c89171a7441c439b812e1f9c5ae436d88fa1ab401a89ce845b025c7698b5c839f277468589e51d82427c9858f19234d04d640f8134829703bc6828a4100f20db209ac71307fa3a0466493590dde55dc9b88231048a13040e781c5084e02f411681350096052a116c4a51d021c4c5c689bf25b611c41b4839b0b82258c6288bc113be25f42bd414b8292052c12b84eb0d9104d621386ef094a007c1fe80ef0916209c095813517be0f1c1164135826a193c58c422d9f7e503411691448917109c00f83fd09150db607794ef1ac20db2245c0ef1a0a122c03c804889173efc520848b06da358c5ef42f385e60a8a2d2c5ad02621f9c4ee8d0b0bbe179407e895a8b071d2c3a394bf0b0637a22d1c463159a014c6f98b0c883b020420e457b80a630fa2b2c78f107d0fd63a791bd1f1e03a48dc425d90c61a32085c3c901ef218c347405380a62b341fa8b0308c6042c38c8565161e15ec57f85a30442543c303882715ca2c442d285ad160a03dc020809104ba12947be8d0f195a280c690425d8aa2097437940f78aca2c3c2bd8aff0b46209c588810b00a62b341fa8b032a1e2b942d68b051d022c1c23186cf14462c2c03e901f1c62280c50080f71a1e462c4d98f7d153a2a922d2cb1115fa2604b1c45a380a62b342b28b0f07ea2c0c23185a315ca02144138afd16224b7c8e045a396020fd423180531e9915ee0298acd0216079c1fa846309ae167c346898b1e0a15ec30892b12b3d15ee085871907ea135c5d445658af6014c2b2457b80f22c0408585d500a60fd42318ae5159a079c1ed8e4a87eb042c1fa81c115c90fd60298acd03ce16ac5808079161e0a6458380d307ea2bfc2cf8483199d0fd6157810b87ea16ac08543f580a62b340f383f5161e042c2318b030d12262c4c48d0f1902328ca8785a487eb014c566810b0b56118c0f38689130e311c4138c430b5a025a085c053159a2c040188079160a2c3c1fa8aff02162b948f186530a69042e1fa8aff160200c458280790216014c56681e7161e31340428601104e32c42318c9887eb2c0403c8b0f104e168a085c053159a1c7c3918aff13421992029c10b0fde014c305871f04423b545838aff161215ec58788270b562c445e38b02821717ac029cb0100f22c3c41380530b464af2029cb0100f22c3c4138b1100a60e4c4f18aff0b3e042c44d868719fa1992085c393160201e44f18aff161e209c4af8afd0bda2c442cf84631889014e1c98b0100f22c3c8848aff104e2c442d1871102162c0c1fa8b0500a6488a2d1cb11161200c444d902a8af71a9457f807916021fdc2bd8b09174a007c5828edf13ea343c7c085ab160515ee57f87090ebe1fdc4ae85a900f9159656681e700f22c045838edf13f239d42d584630d1114a63ce826e8a0727d44f78c371246187c30d815f02c2146428b88dd0d42104227fc8dd108d136e1c68f991eba180c079813f16a1127611c840706a510f64f4885113ba2f042048579089910e65ce89e910a227945f889df19861c04528832b232e0c34468823b0dc110de3e188b1035f112c0d7845286db2c3456f8b2116862bdc1b68ac4825b10e45b78437025a1f9c4ee8c4718e214a45ac4439acc22ff40188b2f167e2d6403c865316e202142b28b1c886f04b4a01949f08722dc421b8b6f17fa01e459f4437825a500ca4f83fd193610e45b88437169910e61c1808507d22dbc512833b0e522cfa096c49d087204b45ac83fd280610fc21e8653193605545a6861f21e6339a24ecbab167e0da45b8807916de0dcc584822b28364b6c1e284598df2523a21ec3fd191e527a096cbab167e10e45ac8653025a2dbcb309487165d04b61b98c71161204b45014439975600c4294436f86e60c244ef8cc3065a27a442889dd178236341b78fad0dce02ac43f4335866a0dd659f80792c410cd650a8adb104e2dc40f38079167e0cd434485ab0175) (ReplayFast.packedGroup 6 0x5343fc87fd1a321d3c1e28aef262e08942e986ca82af025c5ae813101ca2d6c0be8b61220606044ee81568303311c685879b102a178c5ac83fd122203cc791417d82fa279c65c89df197a025c5ae813101ca2d6c2df81c515de395c5ab8e6701161d445308833041a06045ac806b160a073444580c501ce008456b41cd96b6025c5ae85751631071604b8b5d02fa279c73a89dd1a162f044f28ec113be330c65e813101ca2d6c2df801d01ee0de458c817f038a20349b28539039a2d5c733808b0ea229844198e49041a11c40c08b5900d60914582820b0ce20ecc4a6935d03ca14dc347858d1c25073604b8b5d01ee2c640bf817d038a20341f583ed078a4dbc2fc820d040e08145288b05084616520e2c09716ba27945f88ec1026203945ad81c50e9e071c5ac8959057a2caa0e3c09716ba3a0459580370f0e32ba0e2c09716ba03dc58c837913d221444f38e7513ba342c5e089e51d82277c4d98cc3197a04c40728b5b0b7e28dc5ab8e6701161d4453088331c9208340c08b5900d60914582820b09420c24338922704ea1e04418883f0a72192c49483d903ca490422987370f921a3a0c0c9e517e2277c4d98789285e25641188c1128a6082a0bfc64102fd05f604b815716b9039604b8b5d01ca055e3f38d1f038e2bba072c9dd0302055c0728b5902fa2bbc07b8b19053e50fc21185b7160a2d5c184926882fb06840be809716ba055c1fe89ed15ae45ec1e2821d038a20320e3c09716ba0df44f68ad6838b2ed44038cb48343025c417418182ae0ff40728b59012e2d745b0818116be116465b418196c2055c1fe818113ba311c72f4181830203945ac809716ba36843f18b570df21dbc765418181ca2d6404b8b5d163206845ab89e102ae0ff45b0809716ba3374098415783022d5c0ab822d16bd055e1ea81d1039a0a5478e81c515de071c58c818116ae03945ac809716ba16ac6d089e910a2277468589e517e22d240ab86910dfa07bc51b9397104a124c3c3873f185606a49618a6b101a0f144688cf083a30da42da8dd1160907360e28aef03022d5c0728b5902ae025c5ae8da113ca2fc437e88250f0e4b0c1189432838f0a7c95f41c581ca2d640c08b570d22025c5ae86fd03de28dc07b837926522c644f289dd13d23ef479f8bf110a216ac3c38179078a338c5a481a911a20d6c43a418181ca2d640e38b1901ee2bbc0c082250b562d240e6876f0389073604b8b5d16be11641fa87e70d962794238849712963af459541c7803a3cfc6ba8197237a14ac24c95be83432d8407281a116be1eec2fb81c5859a0894aa184991af9068604b8b5d08b2319c22c809716ba03945ac8a37190206043f289dd188e10644e984171062223a0c0c0e516b2025c3808b5c82af055c072881d0b1252fc3404157803a055c1038fbd163206042c0874503422ed44038cb50bed06863a78b19012e2d745af8459101506060c085ab0cf506067de8b19003a055c104829b002607441b38b05062207340e382070c9a26445a481810e8a47d4298806f0a9a0684ac48f171e76353c56b41a181ca2d6404b8b5d16be11643f389df0d963f645ab4181812e2d743a7818116be11646ae4181852a05f43ba8bb5100e06840d340e5803a0f543d380e527c6055c104829b052a292437884a3132210a42678f5f28c617bc27982c50bb220142ad40e5812e20bc1ea87a70b56107c214874d0536302c0c085ef094a01ac582809716ba16d40be8bb5100e10b42d281c501c910a61ea87a7003a15fc4348ddd099e47d42a682090de20b1427985d8883f04f41eac09710590b161628b1900d62c14062809716ba03dc57780e715ae189c09842c58f4e3ef4605943f0afe04f61228a48811f2d7422c8d5b0fcd01ae0358281011e04f4125836703a216149c686f6827b2084035c24b012e2d740358b1901ee2bbc214836906fa107c1ea8363027a2b5c08a87b109920b1410e890f0b7910a60358b19012e03dc577839b0c1a209421484c9103218a4524882f0afe17bc3a6880701ba506a264d3cf09921bda314c06b163203dc57789dd13d2342c428860d104a0ff43148ad71bc20e0c5a4836301e6548c6c48dc68c53025c5ae80f715de079c22683c50742506c106808a8c1b03dc57787b110324e9a035c09716ba28dca688423236e1ec400981a9275a2d241258deb06ce0da407981c90222337c56b83c5105e079c1f4936515de14e43f389dd13ce27a46858cb910a201ac41b876a8b2b05941b341db8b2a1e4c3e940f983b603e409945f9812e2d7437c870d0cea2caa0cac195111517de07b8aee802355e400845b3a56e126472a86ca83431ed40d080e90f4616ca2f6ccad0b5e091437886f709464df22f2d6411115107e04b8b5d06e60de458293a715dd09ce20f8273078516ce57780f71631164604b8b5d0e1a1c0459591fd16b114aea9f8a4c813f0a7414b809f0026148c2958bd28aab15546d94459812e2d742d98591045a2d5c115809716ba506c1e2837d15ae1164ad345b5812e0dcc5ae45b386e62c122c8c09716ba0de4577457b820621d21d3c409107d0a4e4e0831306a509061c6872117a105961dd83c307da17ca07bc39702ca0ffc58284010806025c5ae85b313be330c4f38e75146e090422083050af603dc5a4868f10c61414149424186160f1c1cb81651f96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39a44328657261616445a441a9812e2d741bc8b570736279c73a89dd17822794760806b160a0f5c0b2859d02fa1a3c595843b088e4a5c74887d682cb025c0dc8b5c82af03945ac8b5716c2023c5af815702ca14e40d483d7037506a604b8b5d06f20e6c4ef8cc300d62c14522820d1b15059607b8b1902ca06a49b2880d040632b47a84203901a06641e0415796c2025c5ae80e516b201ac5ab816516b604841bc839b13ca3b044ef8cc318a22c141848a3703de071c2de8b3b124e1a7c0e881570b8211c423f86331655074604b8b5d06f20c148d281d082af0de482c81571535048604b8b5d06f203945ac8b5716c20e6c4ef8cc300d62c141848a370e9e04840b28b5b0eae1d540dd81ef029a249c59d869f20b22a6a0ddc09716ba05945ad81b986f20e6c4ee8d0b1782277c661806b160a0c2404b8b5d06f228dc69f8cad16921cf459d904724f641640a241a9835234fc6df41a9854601c403683eb057e203436585cf1ea105963d385ef27c221a438a8f9082432d5c3a7809716ba055c59d8121029a02a20abc37920e904862488e9481cb023c5af809716ba0de45b080e50d32055c3808b9d0f121d544ef89e513662fc471e8bcd04624c7407b8b19146e0c341878309160a108c1b3816504ea1cec2b4845d0242146a0abc09716ba0de451b81a9061e055a0d4c09716ba0de498e41578d321c045ce8789168e277c4f2859d0b2e26cc5f88a850e6638f45e6845d0a3607e409040e5812e2d7407b8b1906f22d8451b81bb0e022e744ef89e513ba27a46618ec11782214457180e507fa108c5538b050612361494b8d8d046e055c493869b0db221143e9859d0c95055e5ce89dd0e0203fc4e788630db2469a072cb61012e2d740478b5f16b61c040dd8379173a277c65e81a9058a039415e876f16ae1a4435b8321124d0396162809716ba03dc58c870106f22e744f28ec115c627a442889dd1a1628dc072830d061e0c2458291b702ae19345a485df0bc621d40ef81b908990396162809716ba0de45ce89df198632f43808bf70406039459d80cd13562d5c3b782288407025c5ae80f716320de40c19059176a2cec40683bb052e3c720d4cb61012e2d7407b8b19011e2d7c5ad870103760de45ce89e51d822b8c4f4885117e2277c6618cbd146e0f149b2853904061e1c0bc80370fa61f540d48597060a274441f883b154e22d44978c39083a10e41848f450432416434886b520f2121a101c0f716320fb49b28bd716c2025c5ae80f716323ef429c83c50e020de45ce89e51d822b8c4ee8d0b17e2277c6618c51146e2f543a28275053a148c2938013015206a45f58b49104a193407281cf0bbe2cec43a84b521de0c3434e91f30406083c50541bb811e2d8414d8b2b012e2d7407b8b1906f228dc3808b9d13ca27744f48bf1178221440dd827307fa109421384231f5a2a9c225844d25ea2ac458283030f86077c2af83091e8a361441f886717ee02ac82742738376025c5ae8379173a27a442889e517e21c045ad8b5f146e0b34139878702f206a416b87dd061a0c3c18488d10dc21b7c582823110ea283c5a442d7812e2d7407b8b1916be4d9429c89df19862d6c1bc8a3706560b5c0728b3a85af0adc4ef8cc313ba41649348c4e84e72d7c5ad81bb059a09cc41281bb012e2d741bc8b9d13be330c19582b70e022fdc07b8b1916be4d9429c89e71cea27746858b5b146e193416b8b492c1642dc88686e7189e084c41c42d781ee2c641f68991053a4b3a139c09716ba03dc58c8379173a27a442889e71cea277468589e517e21c043ee830d061e0c244688b05236e193416b89910cee0a7413993d085af28dc5a485df25fe077c43a42cd812e2d741bc8b9d13d221444f38e7513ca2fc4380874f01ee2c6451b880d058a0eec14b8f1d167641d411487dd061a0c244688b05236e055c3268b4917922ffc43a422981ee2c6411483ba858b03dc1628b1883771d3c5ad8b5f01ee2c641e281bb057a0b161788178857b0f1404b8b5d01ee2c644068379173a277c62883bb052e3c7459d8f3704531d1404b8b5d01ee2c6414e8f3f06f22e744ee8bc1146e027c66f8825160a19344c8849d09662d220ddc3d907ae0f1404b8b5d06f22e744f4885113ce39d44ee8bc10e022d6c5af80f716320ff42118b050612361424e8425084e2ac42af8423160a28dc1148663107e06ec0ef8d810f9e1a2a114c09716ba15143b08b5721a208a475a8b3a8537025c5ae80f716320de45b08a370e0a1f9c4f289dd13ce3b044a58bc11cea0a6c1eb859f0d1e0af421d8447084628c45828567252e1514af742bd8b3e1a1c347864d088e3d1c518429b812e2d741bc87e713ce39d44f2894b0e0a0af414d85990a8a150c324868709d213840ef84af0ade19bc4c2885d008d0af604b8b5d06f21f9c4f38e7503ca487a14dc09716ba0de43f389e910a2279476089df19861c1407b8a370b3e0a6c97a8305056e0acc0d78a450f2a1e4c20e429b8b3e1f9c4f4885113ce39d44f28bf11d821c2c33189bd086e1db416b91151c3908b60728b5a844b0c3c41c408f812e023a0e8c03b165507363d484cd1d5a1bbc11886f9178503960728cac838b13349ec41819a7e0a7c757417d8b3e45848d289e7088e39fa0abd193236e0a744c8414d812e2d740ab8b5f08b21f9c4ef8c8101ca) (ReplayFast.packedGroup 6 0x3b044e0852883a30b2c035865300fa02140e888111406281c73a822d049a080a116c2cb0ca60e2482687231c2e1a2447b912d11962b62114d20d1406281c7828d0f1cea17042388136840701e4024807d010a0e5c3f0806b1f8613e4718920d0002280c50083e11e0a343c49286bb0b822f9430f861b08fa334457441d180fa2bcc32991e315b607443528e5907a21aec40841d1a3c62b6c8268260838f28ec37d810c83730094013833281d7185c0dc80eb0b56071a075c80d07da4d941f5807d0fc205940428a031402281470489b31d8216ac984952b0fa63f0c163858d01d60fbca0994210e6214b428884710ab903ae1c487e102ca013439a933b01d650843f6936b0a5906e603e86170b56071c5018a01140a38244d98ec12a5606e42d58fc3100e10c403e87e102ca0fbc305941328421ccc74b852d04ea108423883c10bb22ad413841c78c2e1f840b28fc30e6a451a0dcca051d8201f43ea82ff1406382477887e102ca013439a83892826508435b820d2b2232b20d4c9d106d6114c64683d710a506860308b2082cb0b2c5be414d8a32145454d4141841a35f209cc379243904863c78cea822f0f6419640f9895a299c34740e38e021e4c8e640e190624052047c08f10f6025c06b818f2acd025e0578116811f2214418910b05ca0d62035c06b101e0f52045c00d01c62182035c1a1011e2bbc0358b5701162c64070800d0ef214e41e2809716ba28dc07c8ad706fa079c1cd89e902722144582844d07fa395c115919f07024bec97840f996c2023c577806b16ae022c58c80e101f2003429c83c5012e2d7451b8e5702422c141b98b9302730c441ff89df13ba27a44808bc110a236b41d483ab089a112c15480b1157d04861c1811d0b7a050207cc00d0ef2123c11586ca81c3038404b8b5d146e0df40f3822b067e506c1f980c5160a2d6c31383ff16920e6c4f289dd13ce27a45f88bc1197221447858dad027203e46468451046203d402282ff0b2209b438a872116b22cac11b84a91c79022e0478aef00d62d5c5b083e91cae022c66f81bb2c8245d2045c08f15de01ac5ab83e90116038617b8ad68117025c5ae806b16ae023c57783e91cae2cec5828b9313d221445c483970fee28dc09381e701c2022c158845107fa0ef4b20822b111503860f38127012e2d745828b9313d221445c4844d07fa0ef4115915681172e4c0f389e71cea277c628868f0b3a48bc485406b80d6025c5ae812115ae0df47308b5e80d703dc59d809716ba048456b8dc113d221444f38e75197227945f881e706fa023c5778b61146e022c1e283e9001a114c2268b190a720b641fe840307fe2c140358b590dfa1a44182838106c20d7c079823102661b9412e80d110dd022e352809716ba399c3fb80f7012e2d740908ad71b8227a442889e71cea277c62881e706fa023c51b808b0ec24d3c34787cf08a611442eb814d1215022e07b8b3b012e2d740908ad706fa023c577808b041a1ca419f408b81ee2cec04b8b5d02422b5c6e089dd1782277c65e837d0d4a2d84ac5906d1b9a022c5ac8b2b0fba03840358b050e3601047b782f107fe2c62090c09716ba03dc0478aef024205940d48c7516be06e458c83e9071a025c5ae8b3b0fc6277c628963e83770e0c21180e319be17cc1b041b9824203dc59d809716ba05940d4808f15de1f8c4f4885113ba2f044ef890118a232f45b08a3703722c140358b592b1608349ff80c505a106e61b9831107fe36b4226844b07560ea414981e501620aa4610875b157d06a604b870716b9059607b8b3b16c2025c5ae81650dfa1abc5ac806b160a0dcc4aa4165812e2d7407b8b3b0fc6277c0b287dd242105960b280f7012e2d7459d87e313d221444f38e7513ba342c4f28bf113be3144090808f15de2d8451b892703522c140e183130376101c3b181b903ca443475a868f08fa20d435841bb889a4bd40f281b994ee3ad20d4c09716ba3f6c51b806b07062d640d48b491bc2326c11883fd1032104c226844b25ea157c0ef81e505b6214a0d4c06b16b2025c5ae8fdb146e30ac0d481b907fa0d841af80f30462178c3b384128373112c97a92310c9620c473482db082506a60ef81230899059607b809716ba2cec3f189e910a2279c73a89dd1a1627945f889df18a20484093808f15de2d8451b836908b20dcc5af8b0500d62d6434885c10b86249c23e963f015e0fa42828b191692377c0ab8bff185620d443d883f01ae10040f2868f0f9e113a0abc6831bbe055a090c09716ba03dc59d808f15de2d841e2812106e62c140358a7916b203146a08da082af11f44d6414da45e2cea090c0f71676025c5ae87e713be314404783c517da29e457740f7829a32b2072d647090d023e5b0809716ba28dc1bc80e516b201ac5828309011e03dc5cc8b3b13ba273c349822c81ef0de43f389df198632f43838e49230a2a4a047cb6101ca2d640478b5f012e2d741bc8b5707362794760812102ae03dc0e385bd02ca3ffc595416589ae4f7207bccad16ae321c0c1876f16b6025c5ae837901ee2c641cd89e910a2279c73a89dd1782279476089df198631440358b0506122cec0d4843d037205946c681d107fa36fc71d41b9812e2d741848379065a033402e859d0d0e1a3c32681b9252e0ff422088250f0e1f5a0dcc09716ba0de451b823123e6)) (q (ReplayFast.packedGroup 6 0x862049c093064e066c6bc81e70b3a165c0d4419b81b221ec78f8830832f2bac1b58193154e025c7d680d924ce04220a1c57908122882053c06f009201e402a8a2f12be01ac0218053072e02ec59c80a715d60c2468c83db06d645744fa89ef1cfa23cc46e892324f607dc30f861b015a2ab433640a780aa257c035806f0092029c1e287fd13f239d402180790176014c59c8e7915a6488c13440a780aa01bc024807912be02ec0218053167239e456983910b7a03dc0358d090676036c236846908de065c4f789230c3e05541e083bd052e050c05380730aaa317a0cbc0f700de012403c805512be190c3fc874f292e1d1403987ad0aba169c76f9109167903de415806f80de34fc07b411792be01ac0218053072e1f845038e75022e18e4708843481ef209c0cb80f700aa257c035804300a60e5c3f082cb022f0c241b58d1711a6373c7078a03140200040fe88e7124a187c30d80b10366118441c889f0cda045c0b1419781ee01544af808500d61c9c0218053072e2bac5768827059613dc42d8c01185237b45008a0707c2040c22b89251cea3c6a0b7c82702c903de02a895f0dad021e36782cb010e3a3c500951681d73f8426a40a78f5a050a043cfc30596014c559951701de280c782889311e6343c76c94730dda48642f1909d0bcd01be02a895f0086007414f806f17ae2ed479f87a302d6209c043821a80df01544af806b104e0b2c329805512be01ac14f882705964aec2888eaf1d5616f40428d211402249431181551aea51149d982fd0f7a3b9c053860119650156021806f02de1e1c2d585ad01ee32b479f8d75032e055402a8827176a0b2c88192bb0cd2144486d8a0080ab01bc65685ad01d601bc6568f3f0b56012405d85ad01ee35d40aa83c500aa1d3c3fd89ef1246187a02accad009201542e685f080ab01bc6568d7502aa16b407b85ab01764aec288862311de27e44bf8d0f1e7e065c00c809123ea01542d980430bb2039c0cd40eb9aea3cfc0cb80ea83d715f40bc41cb9696488c596416f80de3ef465640bfa6b6178a037ccad017e0ee42d685af156a01bc52681cb0086021c6ee84d3104e07aa05fc5ad195a0a7c05f8c6f25763aaca228eaf00e2152c2a4943f242e1ef42d5801d180e091438c84cf292a55d43038262817f32b43d18bd70e9e0f142d580bf07fa0b3c0b781eb8c6e1e120b7c04901763d241654055853e01542714143884e10941fb40bf8b5a01ac042804907fa010c65685ab0f460f141f38a4f0f0e021c21382cb102628046408925017e4aec28880bb0c3502fe6168048810f05e493f4043808616b4035816f0092021c211838906c203cc02188ff0b5e16ac05f95230176337c1e287fd13ea050c4fc416f904e021a075c2cf02dd021e0218cad0086090c04385ab0712285408f40878e6a090c0219133009205fc03582cb0b564e041c48fc306be047c0f595110716280c50086f91c122494075829f1c6a021a075c0490596010c03e80eb189250820f5cd21228d07465018a070287343c73a813f11ed04de11488f6821f262c4c38d0f188e3df47ab8810807b2d2c59c803d1651021e7578bd70781010e4af83892612074404280430e6a209c09b82710fda021c14c8e1923de01340879589101a01b4333933a821f0fac163933a810f074439a895f104e04dc13887ed021e050c04385bd0f763cf4060408783a2043c8268143010e03cc021873512be209c09b82710fda09740429309071201ac0f583fd1ba23e2c1de830726764d945eb84fd0a0209cc70983f70a4e00fa0f5c2cb289230a45018a07169a069e73a822c82870744087904d00861cd4413895f1f8604dc13887ed00d60974165808526120e241b083fd084251248c681eb140628047828925028609cc5da8bd70b86187c0628155034d09ce40683eb26ca0b1c99d85a10a4613f4709410f83a2010c39a882712be3f0c09b82710fda0974165808526120e24308810f06c209cc0a1c7bb0a421b12087c1432732090c1ae8f8b060e4cec3dd810e84e3074439a882704ba257c165838912de388c1388fc304e603cc0358261053740ac3c88e31165109ce1c48dd506c208c41fe94491406343cade8e8b04c109c6042824c84bb1cd459f81d1010a2bac021838912be0b2c7ea87911022280c5028a091c123b04428825d12de1fd47118b3d0df22c9c221867f1b4e4fcc118874f16720d7c406811507fa0f14832425d9faa2cfc3c88811140e39d41c487ed04ba38648f7967c84bb3f5459f87911022281c73a8a031a1e511c82689f083a3012403c81d1167a1d7c3fc89f51a1e3824415804900f2074459e8423290a2cfc34886fb0712108c1b080f3290a2cfc6f582312612257c03586e10f0e46dc4c8813f16710746024807912be01ac1c487e103a21ff44fa8d0f119a0594211879f06c22a6459c41d180f20f141ed967115d504de03582cb010a01f432381d10d4a552414c871f0b7a3f0c33d91471406281c5048d0f1cea214409b8aeb145e2d0459f9447167241347188ad301e6103c6ea8231134d04de5038e75140224945018d0f1e0a4c24035861f0c36170434386bb02aa1444238858d209a2c8c09b84f50b15080e25a89fe83a301f403582cb0ca6074459e8a2f16822cfc00a86fb1e8230d44d388230a5a280c5008a052b360c1477889251366) (ReplayFast.packedGroup 6 0x541848117093d037e0a880931672015459f8005168228bc4af806b010e35a4352804300a6012452b807d0df63f4c737811710923a6424f899b01be27dc4f78919138a145c189834b068a08e44db8923233a09ba08bc4d70126257c03580870d4a11ac11440938366021c352800500fa024c0a886fb043608b408b8b291b4e09744e14117810a05443039017022d09760218151045a00140e9807d0fc2311c334816e845b054410d8a33000a2d3c04380930d4a074c37d81b300d601f42df80551ad2012403b884913ea27dc4f7895d01be266c4e28ef1136e566c49189c1263614a210dc087012600140e986fb036601ac03e85bf00aa35a4021815100a6086c02480bb045a543c1da8d0b13da328a116c6fb0ff227d44fb89ef1de238248a488dd1d8226dcacd8923021a3b447a2830926362b041378af48437021404386a5000a074c03581b300fa024c2df80551ad2010c0298bb7043641345988ae9145608b210dc08502a2045a0d9c0870d4a0014665809302a21f843a88b4f043605ba049c05501261f840b2808704ba2cbc38481b284bb1f840498165003e01540a88b4d0086181c80b8ba68367007c02a8151000a01f45a68b2f17f201ba049c05502a21da4043800516da1d4403e8b4d0086014c8a389f3140a2b6c760904d0bd62cbc37c8da6810f01543f0808702ca024c12e87e1010e05940a88005104e012413881b3169e1d4c42489c51e263a0459441b38fc2021c0b2801f04ba209c024827102a202ec02a804300a62854740804d1f6a35442578995036509c60a8800500fa0154021805328262d2c52b8bb7177a2cb46c18ad884bb1f84043816504ba098e03c806e84bb01543f0808702ca024c59e8151003e3f4c59c804300a63bec73c885681270cd45b1408780aa010c0a8800500a6203c2058909009203b404294491f86280c78288f31a1e097437685e301262acc0438ec71e9d024e12e89090092021402180530612024c575425d82a2015400289090086014c2058049289228244288a0311e603b44078fc300fa1f8412e83091b0a00041b58263169a2d2c24e8aa7142a2b547d6924903ce0f5c4318cd884c7010c0298909009209740a880550816512450188f30f6e098c02a8b63142a2b6a131c04300a60014484804900aa05442059449140209741848a051d8201f410d913916ca3a042dd425d810a0014407815100aa50d47408af084370214002880f02a2015410d84151d0250d210dc00501da054402a804300a6102ca248a0311e6203c7e187e106124a5c6c282370002298a0a8c5ab0436054459e8055167e00145a08a2f12be01ac021805300fa005411484d70c023294575822d8612127a114c005002a01f459e8055167e2c9c37f822915d6257404280488453010c0298309167a015459f8b270dfe0014a09807d2a0200543e988dd138d086e03c80490433209c04982ca82a316ac02a80050086014c14c8151009201e45a0942b15d60c241ed87531a5104d61848a1680ab015400283ef026a021495885d52a1e01242fe8a57017621240cdc989028d04d602a85ab0269051e343886d0d1104d600281d3028e01541f7819b000a010c029804914ae1fe44fc8e7513ea02ec09a81b395da39e456541358612343c035835711ee343c09a414780aa1c640a3419b80aa0fbc38c85ab022e051e7408ba8822f010c02980ef104e0b2c002807d01da19a450188f309de0c2490c8a0910a228044d98d0f11ce01ac1ab8117026b497c46e869315b9045e1848c31169e2b546048d5708163634553924905ba2a0a07bcb4f16962ca45fa87510e122722053c07d15b22b7456886930ea21c248a188da80ab015403c8049104e0b2c02a809392be01e40248085000a01f402180530816204c0358653022d01564af806b000a010c0298b4100aa0124042807d15d60c241b5809305963f545c18231014e2cf43498dce814f0a649de8b39094a5022049c05500df209c0244055800a2d04021805300aa01f43a9895d164e0abc59c80bb1cf21f4202ac04300a6015457583090df21fdc0028b4112be01ac3f0807d1ade18944fa89ef13f205944738e75157208340378b3d0d8e1b246b8925d0ab201cc1618075164e488c4c78b391dce2b4a03ac135077501be0028b410d26273a02ac0051682010c0298147167a1c247378b2713ea0abca7f8d0f167202ec7cf400580de012403c805501ee001403a8b3e800b024c1e2800500aa01bc0248079014e010c3678151167a2e5c106941e8127001402a806f009201e405380430ffa27dc760819b02a22cfc59e875f0df62e5c106809306d23f9419c903507ce2c9c6d387870aa634fa049c06f009201e402a80050086029c0cd8151167a2cfc02987fd13ee3b044fa8e090ebe2b047788ed1172e1bec09d8a2f01260c4c18a81b308120d2c41d828f08ae00d20d9c7fd13f621445108d8f03be079423d883e833701d407b409380aa01bc02480790ffa27d400280a700861b3c0a88ee91679001602a806f009201e407b80a70bb628bc4af806b0086014c1cb8aeb061234641ed836b22ba27d44fb89ef13f227ec73e88f31d82248c73a885100ea2cfc24e8143032e0ff4049864d0ca2209441d883f0f0e22dc64b866d000a237431081f708c220e2002c8f306d60c2400280ab11ba212c34886d32636))) (q (q (ReplayFast.packedGroup 6 0x38647628b4c812700b4044802f16da2b6c5b18a3f2826001403083852a1e3864018876900d638544c3807d0ea22512017c09300d600bc087838500f20124035802d000a38644138fc305963b3c50181a7140d043e044809300d600bc03c804900fa00b4a09800500c2014c18888dd14060e3c70c882717660b2a049c02d2a1e00c2017c093070a185c044802d000a0184a878e1916822cf406f882716723f4c165817b1c6200bc2028e8b01e61b5469140938c2e02240168005071e543c70c8ad31fa62e82044c02d000a018404980890062043c0298311010a04dc08b815102522b4ca6b8aa31d8a132c59c4129805a0224018806b02a2024c0878085000a01840298311104e0b2c4c0865311ca166c40a8a03140e3c144798e750b8631dc2e088f5203615e478f80970252116c2e88ada82a300b40448031026e024c0878085022e014c035800500c20da47f28e19104e0b2c7e188e50e82119c34894e0810b012404280791fc9051e32982ca821f043c09bc005005a0224049840d0146209c02480792bb22b4ca8091da814700c403582cb0ca6001476780a3140d043e1c28005005a0224018806b0126037c087882705963f0c76781d101e631946458247287210cc9448227056a160c3ba8bbb0e99045e002871d1789043e1c28e1881bf012470c8079000a018464489f91cea2b4c0f380bb0d110226a8785ab000a022441382cb012600b48818ecf140e39d4119802d0112024c41380df000a0b2c1c78bef2206039ca758b2d1d1608c408f8cac81cf3b3c5018a07229239d45fa40df800a0b2c026802d00a63ed44c085b12892280c5028a07141223cc7608e7510a22abc3c8870301be15c45fa40df800a01842b5865d0cbe50745198ad520a2037a044c82b071e275c04440a39cea051a044c33d067203a400f800528a20fe42d792b3058231bc0444093812641340518727104e039a075cb3f1fa63bea073c00500c2007c035802d009201e459f8a2f164e0f3464489f513ee27bc4fc8ef11a1e3b0461b8e751f022ce46f186050df2260ca808b3d1546325411191590ebe266c6cd87870f26369423b80b90d16193432a8825107e27441fe88c902ba45941e940b983ca2d52051c0a3005a0b7a051c00500c20b2c0168f31209a01ac329802b00a629f45038e750126239404ccaa31c2209843488b2c8127039c051403d807a01aa015c02d1e6201ac826802b02a600f61658653000a3b3c01e8a031a1e511cade88cb04c1021e076801710fa01aa016c1c1005900ce3998cd30e6100b60168033000a0184519838f0e32209c16580871672024ca7f86f515aa014c21781e706e2029c3268fc50cba197c0768d4d00822d2c0488099191a36f406f883f078a167424287611fa21a3c66780b9131603241a08ef110d6309204cc05305960014030891b122e23cc62388f50132346c1188787098203aa06fc37103ce32345e78dbc814f079c6838d16812700b4043803325621844272803d0e32287441382cb1b723f12043c7192a1e2ea2019c02d000a018402480790066021c59c80bb07de2fd44c48c812bb617545a540878e32012403c800500c2378c39a838f18fa2b4ca6b8fe518fd02160248079000a0184a6b8d048067132ca7f804900f200b4002806116722b544f58369070a3524029402d800a01842ed8087012601ac016804900f232244fa89f911e639d49118b2729fe20ac042967a805b176c0438033005a1c443bd8c4d0c2219d41f89670805b021c019856b000a0184053802d15a63cec0298385104e1bd2016c0a70e2e313426b800500c2024c035856b0d9e1f8408780df071e13d444b882705961bd4233802d1022014c0008103140223946f689251ec5043e049806b006615ac3f08ad91c2a043c0b740df812601ac01987e102de1c5c2b585db08ce043c0ee8136814f176c04380330c224ac2019c09300d615ac00280610fc2209c165873500a6260454488e5180230a45018a01140e117c25280010206041447989011cea1a2438c86f3046238dc01982fb0abe111494a83111e4a0ea4100883912ee09dc41d4033a9fe024c03588270596176c0028735130230a4079856b00c22a245038e750d121c645008901140623cc60084a500a610bc33d81d7000a018401986ef04621ea46f48e3703aa05542228f24812715ac00f82cb000a01845448a031a1e36e42ef84a5180d021e2d685d50126014c035800507de15ac2ed8061010e209c1658c9f140628045028a071a1e24947608e7506ae497c86e8a1b2a1e16c481e866b0ce2142a043c5a9010d024e1f785db1011021e1f7808701e632843f08087000201ac2b5800500c2014c07e8add014e012472b8092814f0c441e687530a061ffa049c00500c2014c188950f014d021e035856b0fc204fc4b88d0f1902262c501950f00fa3a6c9068165104e39bc024408587f60d9203bcfa300dd01561a18085003e001402a82550e3e0f7436294c523ea160466340558b562ca43818a33000a018400f806b153e2d2c413804900ee1d7c4cd89f7047e01542408ec102be05743c989d11b4902162d58b29169e0014030807d0e06167c41380490ea6143202ac95d0091010e1038572800b001403c804901260862002c09312be01ac0a880870d4a0154002804300a628bc5a08b3f1672037c042807d15d6) (ReplayFast.packedGroup 6 0x16b404a904d0255019e0178053007a0dac01580051f7e23cc90c823111ce000403083c707fe00c4538885f141202244288066800300bc029803d06d6001403083c707fe00ac7df87e10ad6327c1338a010002383c48083a903f2021664f8a0910a20dac1e38e691406343c1338103020a0ffc04240898e3e0014030839304d6083476b403d806200bc029802b000a01847c98089143202648268af115d228542cf8aeb00f20124413803c811300bc029802b00622bb47c9800500c20ffc7df808915e2028c1658afb09de383c501904d0462343c76185df1dfe2bca051c02b00622bb4002802f1f7e007c5f38a1504c62baa04cc02f00a600ac0188aed1f26001450c904d15d2167c384809905962bec5e38a03140a281c57989491d8239d41f7868d15d64c04241903d0ec607a204cc02b209a2ba42cf803115da007c04c806a811300ac0188aed005e014c002806107fe3efc3f0808902ca007c0358be7209a2ba42cf80999fae2bac1f780e715e50226017802b00623e4c00284ef1fd6413450392d315d1021653184b080ef01dc48c4031806216ac017871f053247bc04240318062209c00280610b5600bc02985db0056012403c94ef0ffa535c57589f513f60dac8ae88f310a2417c0cb4031800a16ac05186cf006201ac017808900563efc165865314fa280c5038e7501322372051c5ab011200ac0518031167e0d1c035860522b60dd40a3826081470014030802b005e014c04485ab01460b2c4c080bb00923b9c07780a7053258ac0758ae908922b2a075c00500c200ac01780531f7e02242d580a30596260405d80491dce03bc05382992c561c641e3907f15a2137c6f6806b03a61c9c0758a03140228244738901230a214419690591b1a38041d480cd184103ae00280611d42225c25289fd1ddd029e5758b2702da2b4c1e3891f03ce029c3c58c171cea42cc06fc1b71d4102ee01780530596001403089810b56176c0158fbf00f253bc575836b1f461af447889191402106c0cb40a38b5600bc4138ee70109022600280610112203c2ed802b005e3efc0298535009201e4a7787fd13ea27ec47388f310a216aca6b8aeb06d60cb40a18196811316ac0178005130200ac81a80a30112052c14c962a814700bc015800500a60b2c81a80ef13023efc3a14089800a00ac01782cb13023efc018806b0ca6530c504885102ce1e44348881a805f00bc713802f00560932017c02f0e6a00c404480a316723f4c1348b3f006202ea051c02f0e6a0224002806101461da41ba82cb188a413419b40a380f2012401787350062028c06f882705963f0c81540df83da0222051c079009200bc39a803100d6001403080a30fc215ac0b78eb11512232c5474089805e00140308735006201ac051830b0fc2037c1658fc301ee2a240448a03140e074446e8e7500021a4431688f681bf00bc1c480eb2a92184441380de81d700bc051800500c203ec56a8b3906ee03aa07dc00500c2028c1e3802f0e6a00c4035830b0ad6098c5178b3f15a62a8c59e81e706ee06fc3ef88db11ba1bec4288be917e2262c4688679035503deb2f8b3881d70c2c56a80d3078e41ea051c02f00562bac03c8049104e00ac7c98aed000a01841658a891406281c6878e75211a03cc63d8af303c23b0a017c02b27021cd401780a315da3e4c57487030b3e039c16590990955039e0158aed1f26007c05dcef700d5028e0028061061600bc39a9381014617ac50a86f901760b2c2d6806b1f8a2a245018a051de2343c7048ec1038e039c7c094eb08aa2cb2073c79116522a7c5a58d010a6641440af815d0a1502ee05185eb0df228540179381071200ac0028061003e01ac413804901763e8c7398989138a27d40e58ef10d223ce4086875f13362ca46d281db0902167c05c868a81474e04051802f0e6a4e0407385ad00d5039e00280610596194c073878b15a1028e0028061104e012405d8fa3033500be39a802b15e64e043f080870e6a1da459780890b3e00bc0b24089800a01845a68adb293e58e2043c00500c20fbc3b48b2f0b3e00bc01ecc45059500be0028061104e43fc024402d92ee188a015c02f209a00b4051803100d6022403e802f000a01843f0802b1bc603ac03c8049104e0b2c01e8fc3102204b42028c4505361a948158a03140240dc2ce800116523c1489c8d130b820c5c18c820280571be438f802f01f6167c04480a3005a00c403580f700fa00140308827059600ac329881700a6281c7908e75010d03ee04480a301ee209c01680a300620224a09806b005e001403082cb00563944472805281ef01f40248ccb00f2257459340a393da00be07b85ab005a0224017811700fa028c59f8b272a022d045698b3d0c921bfc3a889c8814700b401780f704c616ac05140f7811200b40878005059603b4a0a8a071cea280c687802f00fa074c035811701ee2cbc5968b29002e1bec07d40f781ee4cb41194117871e00bc026871f256a0bb2076c0bb1f8a03b4024410f871e00bc044802d104e012405d8bef199621244c489c51c2a339207dd413063a0014030856b1c5a12bc25a8ad114562cc459681e301f60c5c18c88410b9622e44cb89c30d6e0b8c10b40fb817e237407d89b50065024e00f806a805f1efc044802d000a0184a09802f15b6024c02994f506e200140308311071e)) (q (ReplayFast.packedGroup 6 0x9a427384e101de0acc135d1130be909a604980a515d22bcc0d980a303561fac4ee8d0b1f022bb44f38e7513ca3b04256826901df3ae43dd80ee84d3167c0518a1f0fb216ac5758c8504cb02e434741738b3e1a3481e80b881df024c0528ae915e606cc05181ab0fd627746858f8115da1e1c75c80ef04fa1b2a077c745026251f2052c1b3014a03bc0498265014606ac02587211596079c3f589dd13ce342c73a817315da3e4c64e8e1f0d1903be05281b304ca012c0b98e8101dd05ce5468d3e814b024c0d980a304ca06ac5798a1f014a1fac4f289e713d22fc473a88510e4209a430185fb15962bac0f38df510522aa478f868f01a219342c6859d0a12274425284bf08a2114c71e83fd0bae0f1457a882515ce05e479f817284d3279c73a89dd1a162bb47c98c9d0c62129457585090c1216346bc8aca84cf42dc81440a58366099457980a30356024c3908e8115d62e7431880a515d909960518471092e3ad457540a58e420294287962304fa1b3202cce3d133226947048cbd124a26cc4e386b70e6230243ce90510faa17240f98058815b1a8434f8c51124a170c2e081ad0c3e02b40f44263846205ba130c7e70145097607581a102863aca12dc2511c99089e6f082f9193507fe32781fe80b30b54113405780b2015a12ac0532b81093602995b083131f740c440319d5600c2123c7b107bd08fe30b86448033185c00c401b8c2e006a119c6170b7908b630b85308453185c29b40558fba0152012c0251521089e15485b884471a4435c405780ae1e0a0bac17520f508869538a7e820b04142bd41bb86f2392200fc01f0375086e3aa8546830b0a040c242198dfa562a108c02509a1080e22b8e828007000c3cb41f9871a3dc20f6c02914ed07a601489fe81170e0c04541e38b5617b20f0c71b1bdd009e0138a9683bb0e0431a41db8e36297204fc29f013d075663680f683a736dc07541d199d2029a0e3d63b01450706b0e80ec83734d8c07641b7970e029a0d9cb8b014506ae1bc806a834f012c0d3406b82d20da41be8acb03663e4c0d58ae9009601aca3881a71c9e561a0d3c71b034d01ae0d58ae902d20da40358af30e362974793406b836605a4576806b1f260da45c789dd1a1654942f141ab836606ac57641b386fa2b2c28281688357176c7c98d2d15e606ac4ee9160835705a41b48d0b0d7e178a035c5db1f2605a4125958700d634b4574406b82d2092cac385db1f2601ac727947080d7007c035816904960df4565804b2b0e0da45c789df13ba279c6288d0b1cea04fc0798361085643e43048aeb0b862a0467341a7849633e410892171e4d066e222868882f7025451880de82df1c04370416d822a29b2000c00109b505a600091f082cf0004561415380022b1a0a8c0010c29052e00082b8809f00040274147800205a20a1c00121d504de0008e8c825b000431d412b800230f2094c0011b5d04660009136822f0004a3c410f80025162086c0012801020e000808281f7000469a40f78002291a077c0010c2503b60008b7481d7000458640e780022dea06fc001166502ee0008b50814f00045a140a380022bda04cc00115bd02560008b6e81130004392408780022d9a042c001170101f628e862080f3178c05990a711be23bc30f407783ce5392037c1190ddd019e1e081550c4214443a64061932220847b340558d2a1a5c0a2405380024dcc2838b0c809311a4365404584b609946f5403d82761d92018c747013e1d12017c001105d00ae0008a4716422dd40b0815d0299003e000882c800b582c34880bf124e237c4b0920b020a0d244d288ef090a04ec5e68bcb0c350006018802f00a61f840008165001e00141c98827009201e459c83ef044201545a64005801e00c40028061005e1f840008165007a0f1c02983ff15aa01dc7d6400f805e014c01e836b000a018402288f300561f84000816507fe3efc3db83550206019c0378adb104e0124897800f0c1e2372037c067000a0184017805307fe00f41b5804511e63f043f0800102ca00ac0188fbf072601bc46e86db06ea0884043406f8ad63b22033c00500c200bc02983ff007a0dac02288f31f8208c42b58d0f0e3243c2022c00500c21f840008165007a0f1c4fa87fd00dd00060178053007a001403083c707fe00c40158fbf0002240c48d8a030752439ca248cdd1d4209d456a87190f0e01f444b839313c604643a64001807a00bc029836b000a01841e383ff0062019c00086530cba011456a8fad182e037a022c0310002203c7e1865f0cba194c033802f00a6001403083ff11e600f41b5802b1f7e0f1c473832d012e406c09385ad109a442c59c8d01110e4164a8d40018062019c0178053007a0dac01580051f7e23cc90c823100c2406c0798001078e239c76b8213042a08341ff832d012e03140dc894914e2217c5048c170726214482f8aa71aee112c734910b10c6075c17f904d110e05241358b2908f6011437c84e880cf00f4000802f00a60dac0028061078e239c76b821311e600ac7df9219037215ac0424001800200bc029803d06d6001403083c707fe00c40158fbf1696507451d89f3193e099c7078ad91406280450481050206343c4808851075239a40fc904d165a45242584001805e014c002806107fe00040448a7100ce280a044c031101e00ac0028fc301da) (q (ReplayFast.packedGroup 6 0x2d9438381fb0fc627746858b91027d056640c87b102b105ce0338031020220643d8855f01261d440f08ca1074204a400b80f3147605cc0e28b4a82e7167c327813f12ea343c760898b0d1a077c0b9425381da1d3c3a883b7010d088e0768751010d07ee5a787511695071e67e8e14835b04fc56a4177823e03041b14101a74e019a052c281230248d49d6801280db1d4c076403180ce1d3c3d38051084600c4647802e80a31e9c3a385ef012600bc0c2846f00da20640bb822d00a24a6a036c7a70e8e17bc2c093970a4649349319543195a01b47a8406b916622dc41886610bc649cc080406780d60294574871b035a019c05181ab0fce277c0e38e43124d071e03580a515d2028c0d580930f4e4f7c13086ef15da277425292e28363158c25d8943111a041c853861e835b024c03580a3014a2ba43898e8115d606ac3f389e71cea06b470a8acb0076012c3188aec835b0294574806b00763e4a052c0a515ea028c0d5806b0d9e024c66680a30e1a1fac4f38e7513ca252c760859f143e1954328864f035a2a2c0908855107624f44c781d9008e145446b84e708e612f20d6c6510caa028c38687eb13ce39d44f28ec10b3e287c0bec68f02e71d5c3aa81e514ce198c2b240a5814606ac03586cf143e024c40787270e1a167c3f589df13ce27a46288e7510a200bc3fb80a50c9a19543288f9327c60ff405b92f50b562bac5f28c850d1e079462740b78e1a1fac4f28ec1234a00dc18187a4814b028c0d58ccc80cf00bc05280a3035601ac367809304c2277c4ee89e718a2249405b8d0b1cea05f45788173035a2bac6fa85c108fa02bc0d887a70126061469f8fbf1d560a7c5eb80668363028c6fa8aed1f262f242c7910d01af12ec06b8883128506b60b9806b014606ac13089df016e1e9c4ee8d0b124a1b3c50f80930b5604c46568f93027e32740f780b3094a2a746e386231f7e05547558bd70f4505ce0be81c715e2028c0d5826113be27a442889e71cea277468589e51d8231440528a1f01262f942cf8aeb0b5604c46568f93027e07bc0b9910f04e202cc422826b05ce1f620bec06b014606ac13089df016e1e9c4f38e7518a2024c3b7877f0e8a07ec574859f02fa2bac2d5871500dd05f62df8fbb28fa2bb436582071a7d02de57a80a5014606ac035809318a224944d980b702fa1d3c0d681b115d207ee740863317f62baa0d8cccd014506b60358f930b5634fc57585c108e218cc9ee417d814a1f7405181ab00d6024c0be8aeb1bea1f9c2e089e71cea06c40d6851508fe3e4c3988ae90f0e434a0d8c4710d4a028c50f81d915d21c4c8b886750d9207ec0c18f93036107ee38984c71c0634fa0d8c0af1be6186c06b8519110224ac244417d814606ac74085ab15d23e4c66640b795ea2bc40e3841501462e644f28ec1024227a442889e71cea32f43ee86b703ea4a844d98925143e05f40d8883b107e24c44648223016e07ec30d8739268e0a22111c92518a202d405785c30c4207ee28a85c903b3167c13291a48363028c5cc89e910a2279c73a87dd143e077c32a8d870d16187c14d81b504a505f65cc89e910a2279c73a92a1124a240418c80b7031e146428a8839001620ec49b81b102fa121a0c7c9b3124a1f7439c83a50c4102de23e88291575029605181ab014a3e544bf40a5851e2bc40498651014606ac0358e1d0c362ba428b85690e262bd49ef8bc915d901ae14b827d016e029457880a303b22e644f4885113ca3b044ef892518a232f403587f70e4e2bcc37e9613143e024c0fd82231b96566c35a87db08e216342a082a308a2114c6c383fd07320f14573890b1f160eec1de8183031e01cc04f8bb50b86157431f8aea854715040ef8685107e186c4948f0c844707ec13e80a515e2028c0ec8b9913d221444f28bf11d82277c492806b0fee2bcc37e9613143e024c3b0876304460794331870b121a077c0f2883f116223443ec83e30d0a0e72111c0b7014a2bc43b187610e9e09f405181d9173227a442889df18a201ac3fb8a1f08a2114c1fe8399078a2b9c4858f8b031e20342e18f1d15d507ee13e80a515e2028c0ec8b9913ca2fc44ef8cbd15e61bf4b098a1f01260c14181829b0ec21f0c3e780b90826338c0fd82a3107633c445b83150ba2115c11142a3814a2bc405181d91732279c73a80930caa1a3214dc303060a028c5cc89e71cea372c0fa8217116620a4418426b831a09aa138c59f1a0605cc29781df04e10396458892f01ca4cf43e0868685332e644f38e7513ca2fc437e8df51d6a11f441484b904e6250c49c80cb0fd2200cacd4297814a2bc4147c0a303b22e644f38e751e3e024a13ec0a515e2028c0ec8b9913be584c4934273897224ec4a18835046a1fa2138c83104d7200c6d241f1a4762e62035c0a300d602945788af91cc2028a05bc093014a076457a80a315e62bc4b098a1f1d7210545cc84131b96277c4f289dd03e232f44d98ec12b362f0402b8aa518121e7410b8519116622f44638831108a08ec144815f08060c5404b80ff016d076603580a28363100c0af83ad0756112c22682a9050e0c640ec81b1029a188a134cd3f03023c2479f41b38b3e1f6418180ef095a05cc32a883b10b21a3c05c81e72226555a077c59f0566139c13584e0814b06cc05181ab014a2ba43f589e71cea27944a58ec10b3e) (ReplayFast.packedGroup 6 0x277c65e8e3313ce39d465c89dd1a16249465585bf02a203141268255021a04c40e7864f193a328cb2390dd0d9e2dcc101410d82521fac4f38e7513be32f453a810d0c9e3a6a059c5ab001e203472b8165055e42d409487eb13ce32e43a7809302a2031412a81290fd6277c65e8e3313d221444f38e7513ba342c1cb831d195a04c40f7813f0c9e3a6c3498a751b9a480493980b3108a0c6c459834d1b1e2752080ca69020105960b282438702090a037c5ef0f4e01ba0a8c15108d2486a0b2c9ed04e2059404980eb013216ac05d816724be25e479d8899034200841f480c50563275c19f411f823e32b2157c2af06d2090e2d58cad13da047e121811e855f27b402940d9812e0362154c655107d0a7620383a685370de44f48851154e0dba14bcd0b0c9e29ca02cd41301ee021c0768009012a1e2402c42958e4e002407b87310ada1cca147d647040500ae0d080ed00121ccc142873101ee00cc28b802b0796449c0274289814e2cf45518dcc800b12dc0024281853a1ebc3a3427d9e8a08e434d883884733d1437086df047212a20b8c5e30b8603cc0b842539a821f8a123c8451005087e3c3874483f71f8c6e995a913be27941098215124a26cc760959b0a51056669f80ba81f335ec4d6406dac8255aca8640098e9e0564043800900da3aa406f40a59246238a036c00900da029407c41878b5602ea07cc0ed012a1a642d584d700e50026076806d012a029400480df0147167c381878901ee44e47528989138a03e202fc1151a7e130ca6387b910322092004c4d704e205940ac80a5012603b403680950d321d5c3aa80e70bb6029c3a79139134a1a6446e89b511be23bc4e789630f1203dc90585c3016a1954328805f000e002428c84570c421cec374818705ba219202fc471010e03dc244892d126e24e402f84b901aa38f431780a2816b186c30f85190169039e053809501ee02ec0b388dd2416582c4bf89cf00e6187c4b184d70b8602d62448187192501ce0b380df2c4e02ea036c159010e09c40b2874f00da00fe38a8e3f0742092c5cd86c50f6211946068819007e0d9a036c27102ca01b407382530146056404380a501da1d3c07587151c7e07ec36386c505e60834238816900e606841e380b51d02029c8e98ed6816b1d3c38a80a30d8a06841ff84710d8e08343aa875701be167c1e393831dae1f344748cc3129624642748913089901d624d8d332c6101ce38a86c50d8e08340fd8e3f00ea037c05a880d1e3a34cc2ab824700e63c2492a40b5878a0cac05a92d311d501d624a936500e907ee38a966e829314e40a49054838f071c2e040b59a7e059a052c00f016a0564043874f014a03ac0a58309014608ac03680e71cae32441f4888b034a3d44b20956b00e25432052c1fb0c9a087c05a809903ce1f740ac85ab014e09f41858d530342258c4b68c51084646dc60e8899131202943c38d970d1e025407987cb145109f604380a304c30e0408e41fb843e16ac05a809902b2021c05381fb018a034c8ba80a2843f024c05a809902b2021c3a780bb02ce087c05381fb018a034c70380a322ea03aa10fc02f04fa081e656821f26dd02d60ac80870e9e02d40538261001e00bc13e8093084632b49b7817f040a081c406836707860fb4088801884fb06841858e570145098605a80a702b2021c07583090146395c03680e6848309040b440b5816a003a0a4c27526ca0eea05ac261016a056404380e70292028c1858309034203ac132c42325d10526093814b0706047205ac159010e059c13080e704ca028c1388165016a3c142e180c522ea052c093c3e905ed02d604980a3024e03b407b891b12fe262c30f861b221a20a405a851904fa06840a48311062e0e8c97a883511fa0dfa13ec0b501ee0e5c1f48163003e227c01a80ea84e3203c007426582ce03b407b929f04ca09ae3ab87550c9509960b3929f061e0c3407680f7108a1d5c187830d02ce02ec07b82650126003a132c14d0c3625fc7828d0f24e61702130c7f7005d09661e090cd0085088e1f48c8f2c8251d20fdd29d1c2907160f281df10a506e61d483b10ce605ce0af883e82b31a94111414983420c5c015411b896a11f46fc4031924a249c30f831712ed00b61c189df13ba314468585c30bc6031407993ff06c609640a4401780620054033808503f600b408d8381002d046e11187eb1242046c56c402d844602141c187e3002f0214a09809313be27944ee8bf11a1604fc0798a1306c60d8411888190846157c00b8f2d2bf9005e6858c9d027e249432787510ec61d844938b6d163e02cc25a8ddf21ba294c016401580ce29a40188067005e176c3a78093020205643c387b90abe05cc2d580150446504c04287e313be279c65e8c511cea267400b84d70372046c3a88b6d053201fa0dcc08504461f8c4ef8cbd133a279c73a89e517e2314400a941316ca2d8c56c87570eaa38f489c88290b863ad406880af08ae282a00bc015002e2f9448a4173903e326a0acc74f0202088c4c88085104a20640ac81151bc216ac2618231002a005c04689df13ca31445f88be52b3905660ac83f10b5634fcab58c1482b33a14a0d411b8ea206e2080c10102f2207c08d838106c104064c88825236e20647578d3f0e8a037414a852300e60694aa140318202019c018874f02e60edc12981590126))))) (q (q (q (ReplayFast.packedGroup 6 0x36140558410803b00340d5800f0fce2774685801d195a04c402cc093193a04fc25280f3298e06b200ec00d001e019c0d580190fce277c6618c3313ba342c5e086cf012616fc7df801d16962c6c62e8b65160e0f1c09f929711561cf482381030cb5007638387e713be330c61989dd1a16249400e92011ec21a54327813f163e2c2c6f3810321ba0f1c09a401d83e22c0a00cc00d001e019c04985ab195a02cc00c801d01ee021c05d816700b2025407e816901d60c2412381ef017e177c4b88d0f197a262c33c8122817f0c241238691020a02fa02cc7a71f7a109c020401d803232b40f7800f012600340d581310fce277c4ee8cbd124a2f04685801d010a267407e805916c62c1ca52813f193a127408240fd884602846ba8179039259e202cc00f026200340d587e713ba342c0498c9d001a32b400c800f016604c40d587e713be32f4492801d010a267403380930fce27a442889e71cea277468589e517e23b044ef8cc3197a135c0bf81ef0b7e06ec327813f00b22c243488c2701ca12d4828837b0e9e04bc40681c5078a234202cc7e703de277c4f28bf113ba2f04685813f0c9e249426b927b0206276c54e861a803b0a7c04987a7259e302c1f685110f4605543278622803302cc26b85ab001e003403385bf003202ec02c800f012600640a185ab02ce02cc656801d001a019c6df80fd0df2533c12282290de612940e786f9195a091437994cf00263c240bf85ab001a047c7918b7f181e4fbc43b82c7139607ea07ec5ab001e36fc0498019028600240b38087016632b40bf801d001a019c07e84a5098a3c241148013039e09447918585022207249f791b7181e21dc4e582eb0dd607ee40384f104d9073e05d80eb0612259207ec0fd0e36371207ec0bb01d60c2405f918f01fa11c438d916f01310066656800f012600340d581310fce27746858c9d094a006437c8b9f010900662d5800d03561f9c4ee8d0b0262003c0498cad027e284c0798c9d13ce39d45e089e517e2277c65e80b309ae019c2df82430032073c5b18b65294a44e20e7c1cf03f50066049842306ce08247ad83c307da299400c41cf8c9e0c247b08b6d096a073a121c1ab0fce27746858093193a129409f8a1301e6193c4f38e751782277c26b839700ce1b3c6df81ad04aa2d940bb824284ab024c03381ab0fce27746858c9d094a193c12a860900961c6ca67855084ab342c2d183091ec236ea0d6c251141902ce65685ab001e024c0d680b30176037c75880950f4e04f48a58c0a816732b40d685ab001e04a40068093035604c43f289dd1a163274252813d01661f944ee8d0b012604fc50980f3193a193c2df8ccd165e0394209823114e6259c57f41ad8b56003c0498255035a02ec06f8eb1012906b612a94130b56003c094800d00ce024c0d581310fca277c4ee8cbd1a162674059864f035909562d5800f025232b400680671b7e095407b80bb02ce037c00480ed0286167c122826f1316271c81e868d1b4a369c3c680b884df024c68788dd027e177c18480f3094a28340754255801e024c00681ab026209bc12a8b2c84df00340d5800f02521f944f38e7513ba342c09886cf012616fc3278c9d199a2cc49508a61051d096e04982558c9e3332126c1c50d1d091e09d8bf3093908ee907868d0cc60aa2001cae30005016604380950d22021404980f7001203b402c8789096e12d411d913911b623748c789a5138a2fa44db959b12fe04b417189c104dd08ee07680950f12002434880f706120c3418780eb108a20d4211892d117e091c4d289c5025a048411d4247997a26cc53a8149090d04be3a7835082471a243438f1f0b3a0712072c7e713ba342c2ef84b513d221444f38e7513be32f4072812303be04ba0fdc0851616367c0fd8b088487249458394a524f6040c101c73d208e2a7441c8623113e058a0f8c30916961c1c834920083bb0da40b480831bd5073e93d810301ca00f20d6c7e513ce39d44ee8d0b13be024c2df8c9d027e05dc8c28927061e333459781a7984e12d4123837a82ef079467341658a32145c02741518a4e1d120a7c387034d047e37c838704b503a62a59364801b27b42d5800c809b0784042400d801a0e0408f40218b261944346400d8042003472b853907d20f140b282af001e024c2d580e918ba55b4acb870713ba342c0268463155103a6acb89dd13ce27a45e08d0b19722144a39844b089a0c140f381df03ca557c5668ad5035a0154383897d069e4802026c3ff009900862ff8020809b2b3c92f8b1680430084ac480e905610086026814f00420ac2035cc9d1c7a2d3a010c5ff0b562034121800f009a059472b85a309ae0abc2df8151018a05dc3a79413010a1fac4ef89e713d232e442882551b9a0084126831103e1008604980c5282602143a78cbd1c66342c01086b5178226c418e81cf07fa3c24149855f1b1e085c45c89350b92429439c873105c201aa0e7c74f257e0ef413a8155039d008656e8021169d073e49189b119f63ee20a8c71b195a05441228f9682ef2774acb41518b4a168a086c5d106a501362ff804d2b12434440680e913da0542059cb2d16963e045b1404d816628942d5804c81130834a0d404d9cae0134656810d01120772086ccad003a09441c08176816716ac059800f101a395c0498165055e27b43a781290fd6) (ReplayFast.packedGroup 6 0x11f491f41118d262efa00cc3e911160ce41c68018820f22144188407020d03d61b98f0a819f20c4041c9d110061f52037cb9913d221444ef8c511fb619cc537844d031637d200cd56b2c824682006c0191d0216ac0068019001e020c03780950ede033a037c76f00dd033e06f80bb02ce35144ba894b1d7e11c42e386ca81070034076800901be020c04a8c1f030d003600c8e8101ea003400780670356006408881172b4a1f944ee8d0b026616acad287e513be330c61989e910a227746858901012604d41e38d6b01c604f45fb820d1afa11c40678b2f1652193c64e90b70262249a067c7e513ce39d44f2894b0b3e096c27484e1169a12b44c780ce826b3cd458e413380ce024c18585ab163a2c4c7c09560822f0064088876f001e01be2d5871500dd044607a800d001e019c0d581110b5656943f289df198630cc4f4885113ba342c4808093026e0c2c1e380e3027a2fdc08b864f04b6327485b8927165e04c634e8874822f56945948b4d0fca279c73a89e512963b04049825b03661e245a7411181ea003400780670356006435286cf0b5632b40988d1f13ba342c02c8fbf0fce277c6618c3313ba2f0448080930b7e044412d8b13166202cc57f4111962e2c0c1e38d6b07fe1ecc7e040b387fe02ca07ac0191d020064006800f00ce024c07a876f0222207c6568131053e1d2c6ba8d1f0c9e14440aa90db13bd04463b78eab195903d6007800d035600640418207072e019c07a825b026103d63a78a2b165e2cc438093291d9a1a645a389df13ca16744d98ec117e20b8c0638bcc810700642d580831959031e3a78c870e66060c8d188c70c95020e38a8a1c806f031c07a8132803b0c341124019803a021c01b80950d2200340078067003206841e3830b012603dc04285ab0176059c49388df11ba236c4d289c511de240c5f490dd01c619e40418401144e1e5411a8117096a41444bb40838d22249c4d28082820b03dc00480ed0f1200ca071c15f0d65036604a8691078e0c2c07b80bb02ce249c46f88db123226944778be920be04f486e86790107218c04187611006198c41888b1096e338a041c69111be23bc49389c5134a463c56087db13a214f430d4037801a003c033801d003206841e380930d9e00dc1b4816906ee16ac04180990176059c0a7812901be02fc0888a491206129468786bf0bc102fe2cf80870012050c05f8989138a4c0434640bf81da002407b8cbd120224944d986b70eba43740718213017d00de0078019003a021c006803711e224644b880d902861a5c34a81050b56059c05d86cf01062ee452441058342019c1e3813d0d9e03dc0758dad1e16196c081818681b30074006800f00ce00640d080371232417c4c483c701b216ac09e813511d2238c61b8923020a04463d385ab00ce0c2c1258ce10222292438d89cb22961d32082c9b717d20f1c043800901da041410a830504fe229a082c0ed0012024c0b390dd01ee04145418fa4826b06841e3813d0b56059c82f830b010e0cac10a81350d0d04f6200914c826b03dc2cf886301be0f3c08fc14f0131036600e800d001e019c00c81a1006e246482f897111e20f1c185809301d60ffc6bb8fad08962a9c0eb80990606047c3d380d911c630dc08b83a902aa09d43a392cf100a4f0206cc6cf0616021c2df832d0656084c0758eb301b208f44618880823f0c0c18281a101d60ffc1e3808701ee0024076811f11d2238c5f489b7186e00cc08b878d0f8e0584097c221107d047e36781a1078e0c2c043832d0656084c2d581a101d60ffc07b80bb04ba025c25840378d9e00340078067003a00640d083c70616021c65e8cc3120224944d9832b041a085410980370b56020c0888143020904463d38cad03c6082c9f1810f84ea0b22082c0930176059c86e808701ee002407680e3017e04a40a781db2236026478381bf0cfa3d1c01940e380f61e3c01940bf81da437407b80bf02c2380461d8622817f03b400480f7052a0534110878d02e6188a01bc00d001e019c00e80870032068418583c719860cac10982151202024c07b80eb07fe045c1d48275006e050c34a92a30d5a1e9c4bb874d0b3a144446c4037801a003c033801d00323fcc0d0401d803200340078067012616fc0d5801d006e2c6c5b1830b078e02143f28bf713be27944ee89e9198624047608d0b10a235ac82f9323017e363c6c382b7055610040f380e3075e1dcc4409150817f35ac04985ab1696193c85b860e806f007400681ab0032003c03380930b7e00dc39380850fca277c4ee89e7197a330c4808d0b1cea2674082830b078e043c09c832d0d2e02fc055813f0b562a7a082c00d001e019c00c81ab003a02143f289df197a26744f38e7513ba342c58e81050fca277c7ec8b1c820b024c2df830d061e16ac58b864f193a04fc0bb8f81034d00de0339413020a277c6618c33006e043e7f98066806f024c2df8b1f163a1bf43f289df13ca32f449289b31d822fc43ae80370ea227045e640378dfa2c7c08787510f122b8c01b8528820b02143f240fd90821a8a05fc69512d6210443d88cf017e0a2a010c59f03ce3234010823a803b0074006800f03561f9c4ee8d0b012632b40988c9d094a04f205fc977037a454200ec5ab003902ce1e387e713be27744f3843d0536330c480873d208e2f0473a8395065a)) (q (ReplayFast.packedGroup 6 0x28ec59e8b0718ba2c6c0c583730622277c4ee89e71bea249c6288bc11cea025c2e08fc110523c7c03f907903fa03f201ac029001e005c18e800d007a003c04982910316277c4f289dd13ce31445f88d0b1cea31dc2e085c3105211f401a81d315fe2bf478f8ddf00ca176c03e8b090d22249c18c883504e622c4671407d8f4e4d2a032c463160637cc88690b7013900d600780930316277c62885c113ce39d441485c318ee27a442889dd1782279476089010e4e019478f807d0d2200d203ec37308fa2f0458e80f51b5a0ffc0f18ddf03f602ac1e481ec80cb0dcc0078093105231442e185c118ee3f6c65e8727101e1b3c3838f1f006a1f7435486ad244e02bc41887a50196020a01acc510b8211f42e18c771fb624944938311006a227c4a9866d00f9018692f8c9d027e05dc08180d6807b024c51781d116022c543f1837307fe0c444ef89e513ba279cb0189011d82252c5e08d0b1cea2cfc07a8f1f0f4e08c452484a5193a2ce40e693931d0e2c9c13a80ef23063e140dc4029801e005c18e8093001a0fa41788179005228ec59e8b0703160dcc4ef89e513ba279c4f48df518a22fc45e08d0b1cea21442e088291e3e00f42ed8061003220940428b6307fa025c03f806508ae09cc4c7808f047101fe3ee845b021901961b9809700ca1b9404785d103ce33b423c89d108a100f62e083731bea072c5a584d70c9e497c0bb9273208a099a014c03d001e005c049829107d20bc40bc80ad0bb6018400c92a5104a021400983fd0fc63ad42af89df13ca27744f389e90052121465e8c511d822f0473a88510b860314445833b041a0da441480e516120a643488219033a159c03f40e5818a0cec1b480970abe02bc3a78268815f1adc3ee886b041102b601e800f002e024c14883e90e4e203c0c589df13ca27744f38cbd18a23b045f88d0b1cea3f6c63b85c10b8620a423e80c511160cec1068369015a0214057846316062c2478f910d216e1a442c38a0a815f02142e0847d18ee3f6c6858bc1052202bc35480e502223c7c3b182990ace0192088cd0b193a3eec14b87c1082503961488b4d1e3e1d8c3278c9d172a061a057c08510521adc10c87dd153e489c0bb8f1f0f4a1772056c00f07d20bc40bc809300da2ca4198930280db0fa400782f1008100f61f4800f002e0bc40068b01007a0034007801703a21f8c4f38e7501263c7c4f4885113ba2f044f28bf113be32f41b98a2f07d20bc40bc831d00c220941fe8019167e04ec0ce81230caa20c4459806d0ec2200c12687cf031901b61448293042d00661f482f100c24a940098019176a09a201ec1d10fc6279c73a89dd1a1627945f88b0106e628bc0498b390c9e19c4708813f291a040c0208b3f01ca00f200cc3e91d5a34fc10281950f45005e007800d0032007c18e8093002e01b451d8b3d16ca2c6c04689df13ca279c6288ec11cea170403789272826018c0e58b4b09ae193c056406f9e3e0c640c783170a2a14640f488390e1a01c2036c31d002e01b404689df197a01bc3838253018a14ec106820680df0c74036808d0126277c349892718a231dc4f38e7513ca3b044d98cbd13ba0c7400b834300de377c18c8829031e146428b8835107e0a143c7873280df1c1c0888a6104a601c40fa80af115d01b600b8b4103a22c543f189e51d8204844ef8cbd1066279c73a89dd14c228bc0498f611bbe0c640c785150a3220d4005883f126e19540ef8d03090d007e007800d07d2108c00f82228033003c049800d003228ec59e8b65160e062c1b989df13ca27744f389e91bea3144480892513661cf47608bc11cea21442e088291e3e01b462e8b1b03c63f0404b83112272411c0fd8835108a0f2441f826b029a1e3c142873680db024c78f882906e637d40628b6514760fa4445825902aa188430f85150a3219349528043257e0ff404b81e90e1a167c0be81d88033003c04987070fc6279c73a89dd1782279476089df18a2006463b806d072e377c78f81a5161607046aa8829062201bc9088209a44e20fa0d2c7071d6a11f478f87511ec20c6441c807080db003c04987070fc6277c628801918ee3f6c4f38e7513ba2f044f28ec1124a01b458581c1163e094c41483e9018a3ad478f888b08fa09640aa86210a3a255c4a987e9006a4844913406d801e024c38387e313be314400c8c7713ce39d44f28ec1197a27746e98751106601b457e8a6106da01c60908829107501b600c8dd3041a0fa44458b850e51006600687070fc62d0458086931ba6083400c911d16290066006800f07d2222c19c8019192206947a88071071a01b200cc00d08620062103c707177e41b4a0981e116610236046804d0fc507ee188813d0756058432d41f198a2428c62885c108fa461455581c483c707941e5844c806b129c01a41db924a186c0e28519003a227a0e2cc51038907563f38b932b2e090458484dd15fd073e56989bf164d072606d833c838732f43ae8c510d264614493830f03da171419294048313277c49389e517e227740c481c30e7a0f920e2c9250b8619b430f41bf86124d4a0bfc75b02fd06f601d8b26835b44844e882b307ae549a0d3c1d5143d062e3f18b9303a5061e88690ed0c9505fe3ae864a82e71464027413788ae09ca09ac721054904ce37c8cc9010904c641f88310cc6200c2428ed0822f) (q (ReplayFast.packedGroup 6 0x3144782894b13123bbc274868f094a244c51a87610a222352002c01701da00340538087000a000a014c65105510016002803b01bd00165f28c5b0fe5000e0068017014e02ec0028167000645d409a8035018a037c28f80948007005c00680a7010e02ec007809302ce00a404a8dfb01be1a4408d8005003e068407b8381009a019439380030132022c29c877500da44343448f1f00d6075c4018031129e25fc629406d863a262c4c489871e0a343c49281570b8601e486e8dfc80d7003c049800d014e03dc3448f1f03ae02e4018897f138e186c3ea8511043d00c67828d0f02e1000e348811b038e3854242898b131226344c38d0f00623b046ef813f04921d8c001406581da002404380931bf6037c34880f7009a1e244cf8e2d128a12dc4c389c31052443409080ce8053005c0028087001e003405380bb0126078423580de800b005c05d800f012603ac0b38e7901320014014876f076e025475889bf01bd00a600b80bb000a00a40a580eb02ce39e404c80ed00ca025434c89bf00e5019600b80bb000a03ac0b38e7903f20262014c01701d602ec0b38e79024e0262002c017010e02ec0078093001a029c07581671cf2026407b8029012a1a44032808500d206840a583ff000a526a034c38d001e024c00683e900c20bc4ac08a7906721d3c0bc8cf5047e08740a880da80cb005c04380950d22003c04980eb1cf2026407b800901da01840d0814b02a60ffc27f898703362582030c017012a0e34043800d014e0fa453c8339010a010e062820d0b86316c60c4029802e02ec007809301d6059c73c8099010e00a406f804b071a1c6c82580430f4e01043d586f11ace024426081c900da03749c387470a9e08b2021c0170176003c049800d014e03ac0b38e790132021c01480df00960e3438d904b0286010c0d0814b2936249c90584a5131211c40348fba80870e341f48dbf14f20ce406d804328b63c2495f4029802e003c049800d014e11ac05d4017801e024c0068017005201843b78101046645d4115804901790186030807d002e01944ef8c5100a2279c73a89e512963b040078029002e0184049800d145e2cfc0db9659036601aa032c06100ca01f601480170fc604d4ad240658052019400b89df18a2049203bc9e71cea277468589df124a31445a6806f905200f2032c0610052005c0068b3f00ca1374035c135164d01960078017001a024c59c864f005201844ee8d0b026a511a030c029006a005a01ec5c10b86193c64e813f1f76163c93984d9036100d61c08e6c805300a400b8035007a03c437c8eb508e208ac6be403d80ee00a6006800f002e00d43b783b7012628bc58081b7167e0dcc5ce89e513ba279c760894b178239d4014803d01e22c5407a822b0e4235f4a808b2708e2138436e81b2807b0fa4134403580c2005c01a95970fc626fcad2403580fa018400780350bb6024c01e89df13ca27744f389e91d82252c5f88bc11cea214462885c30b8231dc0328b0b03822c7c6aa8b6d10523c7c7858311012e41e42e8406598a2170463b882900d60dcc032406b95fa2c243c487011e3e38f489c81b308ae0c64139406580ca44e418a87890e023c7c71e81b3026d019658e94f500ca03d2028c5c10b8611c40628d3f262e3d64942403580fa01840078093007a005c352831d03aa277c62885c118ee279c73a89dd1a162794760803516162bf42318b0316121a6489c806f221a49cc07c826a806b279c73a882913be314463b89e910a227746858bc113ca2fc41b98051006a2d3c58f870100d60a5c07a403593be314463b913919aa1c0401a407d807a01de00b83e917122502030c017007a01844ef81f92b2d018662892930b81014662885c30b8231dc03083ff06223c2c0f18097124e41e40fe805101f9018658b864f1e3e488c9398060807b003c00b8093001a2d0458083730fce277c4f289e717e232e401e802d167e44e40068b3f06222c541f481b7179a0d3c11582f7111601dc569406583c60146188904713662494480873d124e07ec1e4805102c2057c4bb839f029a1d5454340518c421cbc1d8403d86e61f9c4f4885113ce39d44ee8d0b13be24946558a2f16721cf43278671193a04fc0bb8cfb0d0e186c08185630a32053441a883d107e0a7497a8d8f04f2228418088a30792058a01ac699031100b600690011a7d00a60068017001e024c58083730fce27746858b3924be096c0e74017801e003400b8029005a2cf404689df18a2170c0628035001a003c014802d167a02344f38e7501262d2c3278ce700a22daa016c029001e005c01e808d13be31442e180c5005a00d6080880728e900b601e800f0126005c014808d13be279c73a89dd13ca2fc4760801f068600d4042802d1bbe3c7c62885c108fa170c63b8fdb1a162494148882900ca1a444d68927063220d441f88b1144e020c0bb8272805b277c62885c313ce39d44ee8d0b162e193c673858f03ae00b45674065969a193c64e813f1f76163c0d8405183ae00b201ec029003e003c00b8727063a024c00681d1162a1f8c4ef89dd13ce249473a803d030a00540808b3f0432201c044403d9e3e342c5178b391bbe193c64e8cfb0d0e186c0b0859d08ba056a01ac00f077e007c049800d0f4e0144119877705421d3423780c1194100a600780170e4e024c0068029006a) (ReplayFast.packedGroup 6 0x2d8c8778c7716ca3cb4a09956f263a2f340ed91131e6e39a40d64011803e00040d58019001e019c04987e713be314487789e71cea330c0428df5105241d42e088e11ad600840198139002100ce62885c108fa3f6c8778c77124a00740f8889f12a6194404d402198a243bc0e1401f801a2cf400c8b3f0dfa2a8c00081ab0fce27a442889e71cea27945f880030686003c0338093101e007c0f28aa707b21a2478f88d10caa4c8c20e401f801a003c0008067035600643f389df13ce39d459e8093197a28bc59f86fd198606ec551892726460c3c41489df230a279c73a89e51d8232f400f8761072a2b8c097401f93ca2fc44ef89250c96198c65488451162058c671845d0c4100660018343000206ac00780930d9e006400f87e713be27744f38c51124a342c73a8829007a018c5a5401f8032003c00180010356019c00f87a72692019c0d587e713be330c65e81bb00231f9c4ef8c5121de32f4010918524020c3c0f68010803f024c3f389df18a231dc4f38e7513ba342c4928cc3197a1b3c1a18707037637d441485c11526241401e81ef1ba634fc5a74019801a000c59e800d000206ac00787e713ba342c0498019049629242528c9d030a2ce200ccd0b00ce2d04349956f162a018c211824b167236fc5bf80591a39000e000800f001a00640d5806701261f9c0d389df13ba279c5e08e750006007c01994a5160e2d8c4148f1f093a41d441d8e8f0916249a019c033003f1f9c4ef8b0115460c2449340038f4e019c049880f003e000a021cf1f0b82193c64e922324e641147aa401f83561b3c00f87e713be314487789e910a2279c73a89dd178224944f281a70e4e00cca528b071052249c83a85c11e3e010402181330251010e22d8ec12226274452d81a90fb207a415181fd0402101c17440419f0a1e92019c7e713be330c65e91850042249c18481d303762a4a00fc7e7003e0084016c9e71cea277468589df18a207fc5a540218fba1f9c02689de800706ac0d38b01167a074403383090d9e1f9c4f4885113ba2f044ef89010126249c8c286950042000c58a40218126019c3f389dd1782342c4f38e7513be330c1848139005a2ce43d3880f17d60104a809539164e54043f389dd1782342c4f38e7513be330c1848139005a2ce44f4885113ca252c01980210caa40f2019c7e713ba2f0468589e71cea277c6618309027200b459c86cf13d221444f2894b0e4e540459380210ec20e5405b4021861204e432586e7004225ac42c8033012e02ac1fe884b1f7a08c49dc80a8806733dc02386ad09d100b6327927b02ee43b402a4019801e024c006800100ce00b400c80330bb6010a00cc1ab003206ac3f389df2826249ca52830916162c242318d1f0dfa4a7c0e189de805b003c049802d0066176c0008067008706ac3f381a713be314487780430fce279c73a89dd1782277c628805116ca2c1c6fa8d531052411c39e8f1f20ea20e441a883b110e442c11740518fce277c493804d9986314434b86951fb604e41088df480871f9c4ef94a50612074c0e18b0a806700040d5800f00ce003400c402d8d9e00040d5800f00ce024c0068019003e41a40d587e7034e277c4ee89e7197a31446618bc11a1639d487781ff0d263f6c58586710376015200fc7e713be27744f38c51124a249c6858e75061201bc581401996822c0459e8693037d005e18580f711ba273c48189b512c6038c8778032800b08541eb8a4480070f1c1ff81fb1e150006007800300020984002401588e20502002c0170032000400280f10ede005404a80eb03420ffc0a5800d014e08ac3908d7d01be51f4238859f0e961d142e082750f0e258c4b48c51186e3b044c483a91bca28c200cc017002a02540078093000a06840a5800d014e0004352800901da1a6489c89cf2416236c4c48963136e20a42e18789020a028c542873300b6032c28c828703d1005600b8001001a029c0018051002e003c000809318a22624414896d10a203ac00281a107fe03dc1db81f9190e0264029818303ce1134646810a800b005c000800f00060fa40168095000a1dbc1344005802e002407686990f120fa40068017014e000411582f711160314b2085c30782415c4b140018006003c0068017014e0c74043800100c6005400f8085012a068400c8101100e001200cc093012a34ec06f869101ee03b43c4899f003207941e580430132089c4c8805e803300644c489871366251432a8032803320a478f80188087057467680d100573c14438401980662744360400587020cec021941a8003003c049800d002e029c04380030bb603dc0758005012a1a4400c8727010a00ac0d0814b07fe236cb16920b11ba249c4e78be917e2037c242847d1206246c4c5897112c604ec4148f1f0b861fa4040883f037203140268943119e19cc00084b922ca075c67192f9183100ae00c8003000a00340348d3f07d21e8c10e85e48033005c0438005012a1a44075800f0126003405380ed0032052c0a9913911b61f7c9058997130e270c4d289b7120e11f4414802a809b03ac07b809900a603242e88fdc805706841ff80ed010e02543488085025a1e2411b80570055006600b80050012000c03083e91a7e08744458cef03461492002c017001e00340538003000a00643d3934b006b021c06f812b02522f942cf8e2f12d2)))) (q (q (ReplayFast.packedGroup 6 0x9a459c4029a2722cfa011c001001e019c1bc87e713d221444f38e7513ba342c4f28bf112963b044ef89b318a20014049880f0fba0c24185830d004643bc6fa8d5318ee20a419180391e3e00a41818e6908960ff4173816f15b64ba403b403990522c2478f80290e02234201bc05f2b49008e007800100ce0c2c18487dd0006024c0068b3f036e2c0458a8423006e2d043b7828100462ce409f80f306ce0d8412b825f252100de007800100ce0c240068b0106162c542118a2f0fba000c049878905c62f340a481b30462031c593836701e604fc59c8d3f0e4238fa011cd3f03020284009878704c6283a002c023001e018c1a180930002019c1bc87e713be314400289e71cea277468589250d9e000c6a98829007a2f6c56a40358006003c3b7803e8067221c41f8109045d008e00780930002019c1bc87e713be31440028c7721de279c73a89e51d82000c352880f1bea20a406685c108e2009c0118b0b1e3e00cc82389270d4220d4422883f04d60c0c3c791a50fae16740f44033801e024c000806706f21f9c4f38e751e3e277c62885c11bea03344148c7721de27a442889e51d8226cc492880f0fba3efc185830d1e6e076c01483030f1e114c225868507fa1f5c0a48757004900a6433841d2321008e6fa80cd0fce277c62890ef13ce39d44ee8d0b17821a94184801d0045009e001876f1d29008e3f389df18a217044f38e75105231dc4ee8d0b1782279476086cf0d4a010c78f8b4f0082008c386803b1661008e238911313a2296c3ea8ee116610076184882918a2354c63b90470e7a249c41a883903fe221c44f81091b2645e401481c4800b0034000800f00ce0de43f389dd1a16000c049800500c62ce43278d950bbd00160068001001e019c1bc87e713ce39d44ef8cc300062c04184800500422d0400e818303ca0f64643868f0656540410680388043000c007800d0ede1e9c2f790d328fa3a5200ec06701262c0418483790fce277c8238a2f13ba2f04367873d003a01ec204819306a603fc32d401d861228bc059801d0e1a06f200ec7e713be0c2449389e71cea27947608cc3003a19441ca85970f1a1a348d387d9004e111c195401d8fce277c184892713ce39d44f28ec1124a007430d86890a2a1cb439580b90fa9007618487e713d221444ee8bc113ca3b044ef8cc3004200741eb9347065500867b48c8d1f0a144a00ec7e713ce39d44ef8925107e20c44318a83192e09ac3478c412256111c5fb401183ce00dc6468839106a20ec01485970d190016007800100ce0c240068a2f06f21f9c4f38e7513ba342c5e089df124a000c36780931672193c0bb825b24f604fc2ef8b270206129438986ef0de61e9c1188b4101ea080a001c003010e00440078093001a029c0008067010a001400e836906ee02640108971131226942828f1f1052025401a869101ee02ec0b38d4502364a7c34480df03ae05c44b48be90cf201e450540218006003c0008067003a00340438011012a1a440538c510b860c7c493401d801a003c049800100ce000c0438011010a00141a180a7101e007448c8971131226944e288291e3e008401181e5154e0f6400f8453061613aa011c0931052025401a80330046141404c40358ec212147208fda8047079c0698c59089222a46c380228067024c78f834301ee203c18581a1006646dc32689910d0e0b4c2ce841d05ea048a019c0f70f0e4b0c828823113a2283c3ea81790011008604980bb02ce03648f1813f03420264079842326990076007800d012600040338003010e00440428005012a029c07b8cbd18a2330c33c90ef1fb6428c2e086e714f6238423e801d0e9e002419583c5078e068400cccdf23260bc404f81790e89001604a80a701ee03ac0b48309048e007c00c898910523c7c41880050c9604c462d8fda800b19e462580048033029c184801f048e1a4407b8cbd18a244e40ba8a7b0cf2428c2e083c7100607b447088c7046e0a3443c4011801e024c0068003014e000403386cf002207740b483770342018c04c8167029e037c0948035017d00460078003001a00040338093014e004447889711312271400c80630176059c91191e3023e037a00cc093014e021c0758309003e006437c8129004203ec3d0402181d60c2400f882901ee02ec0b38de71f76177c04c858d0b3a1294025850908e217044b688ed000a0154905401f81aa0f6483d401981d6024c0538f1f1052006418486cf010e03dc407801f0e4e1e9c020905114b6020c06f88312726101c65d401f8612021c07b800901da050c9138831139e265c0bf401981d60c240498f1f10521b3c04380f7101e02ec0b38de71f7604fc2ef859d0206129400c8727149201041188083020e4a5a00cc0a70176488c78f8087001203b408c811700e100460438c5121de354c5f290a30b82026406f814f010e330c0758005230a07b2001c00f000206ac00c801f0006019c00880210fcd00b678f85c10c9e04fc6a29273208a093c11a81e880432794760809313be314463b90ef16c6279c73a882920ea17040428f1f001627a44288bf113ba008401987270059002e34d869d106a002c45889372226296c244403398a2354c56c932304ca2c6a016c9df18a2170487789e71cea27746858925169600b43278cfb24e64c8c82285610c3500860428c510b82) (ReplayFast.packedGroup 6 0x347422683691cb500563508093003e09d414183c31506320a009c09301da002407b83c507b20f5c66f919302aa09d40098989105200541cb809301da002407b80210d321a7c350809500c6006a010c8db136e007e3998d0d0e710056187830d064605342e18fcf0c41004e1cb8093124a26cc008861f0d421934ae28732801700140078093001a029c07b800100ce03ac0b483090016004c0d083c707fe41ec00a906311e224644c48dad20be04f42258f1f107620c41828889030e193c88540138016000c3b7800f0002019c049800d000a029c075830902d2007c07b83970502009c83d80d3019a026400a88f1123225c44c489c510523c7c016805d054e0c140d4844b03ae0ff4203829d192e24a40b18033004226449cb882500261e1c089857d02f605ac6d1403380ba024c78f872701d603dc05d816724463eec2ef80df094a00cc04a8c57096a083c28e8a45014a1872019c7a71acd00b6002800f012600340538f1f10521c9c00080670612007c07b80030d4a1fdc01685db0066198c29c9365006d0056007800d000a029c001800100ce314466185c1002a2912013c00b000205a400280eb004e23c44c489c5001e000403383d7078a00de002800f0126003405380030ede1c9c00080670612007c35287f704d200b607b80bb02ce488c7dd81230b3a3da47c2849d0cc6313c3ea89af0e1d009e001800f0002019c002800b0ede0f5c1cb8727001a029c075830902d2007c07b86a50fee314485185c10b8611c41948027028e025401680df08fe11d4331870b189e1b9c10888cf0d3a08dc43c828d00f622c46d389a304f900b6001876f1d4d002e007800100ce024c0068005014e03ac1848169003e03dc076800b03420f1c1ff907b20c6033401488f11232262482f813d08963c7c41d8831060a22240c3864f0212364a014c3c718a2240449280e3075209fc14382850bd21944432400b800a003c00080670126003405380eb02d2000c1cb800a8047053400e80230b3a11e483980259e0a2352011c6630ee220fc450878f02c61cc44dc8620803b03b400480f71072013c37383030f1e16743eb401198a2170c2e090a3124a00a48398024801703b418480f70d4a002c83d80d3019a004434c869f0d42025441c8835113e0074478898910523c7c33680330bb6006a00ecc51198617045228471041a315200dc0f70176059c67d801d12fe25c44c48f0503fd004618480ed001641ec066800901ee236c46e87df003626dc48d898b11da20a478f8a451b1a0aac107840702e62a1a005c309003e03dc1eb801b0d3e1a8401185db005222444788919131220a478f80110016428c4b1896d124623b4197802d0b3a14543478621087602c41aa402d8e1634da014cc51124a428c2e18839029a227c89540238612007c07b80bb02ce008c4148e650ce1008e184801d11e225c44c481450b3a3eea00ecc51038a428c555401b8612007c07b88dd11be1f7c90588bb12fe262c63188f910523c7c85185c30036176c0198c970cc61454895401b8b8603dc05d81672446411405a400b906a00ca002c00d0002003c03383790fce279c73a89dd1a1627945f889df1986314400280030d4a024c011801b1bea354c41480cd0b8211c40058343003a1dbc6be81470d8a08346b5832b078a4344014802d008a2c5c5bc8acf022a153411f8199033e07acae8874702da0372014c023001e000403383790fce277c661800318a2024c00d85c108e200746be820d06560f146b5876f00160d0c002807704d22c7200ec00f0002019c1bc87e713be3144049801b0b8237d406689e71cea20a466190ef004653744f28ec100061a9478f80290002003c03383790fce279c73a8093003600144ef80231e3e002c1a18df5019a20a46288d53198643bca6e89e51d822db456d8077208e249c3508839108a20ec13582d300e2264401b400b8002003c03383790fce277c6288093003617042388df5019a279c73a8829198643bc01194dd13ca3b0400280030d4a203c00e87270ede35f40a3820d06560f5c78f800b0fce279c73a8f1f13be31442e08df5019a354c4ee8d0b178227947608b090086010401991130cc500763f389df18a217046fa80cd13ce39d441490ef13ba342c5e089e51d823c7c00e80298e02002e0058926803b2db400e8b0880370004006800f00ce0de43f389df1986008ca6e89e71cea27944a58ec1000a000c0498b3f036e00a401c876f00360cac1068d7d252200ec01e872100e900f65d1848d0f0e06cc593403b80064a446be876f001e108c024803b1e7e03a495d403b81824bc200dc003001e00040338093001a0f141e390d1162a108c66f82f11e7e030c0cc801a8073003459f9139168100a6002800d036e2cfc000800f00ce0de43f389df1986008ca6e89e910a2279c73a8cb913ba342c5e089e512963b040018093160212740148b410ede00e45fb832b087a0834948803d03ee35f434d801115a600ec0cb803f07fe0a0458a403b82ee00ea01fcb0101262ce40cb899107fa20943c381790366044c59384ed09f60bba01ec00d000a008c0db92008073003c0008067001a0f1c01c8b148077193c613925f216e038201cc003001a003c049800100ce00141bc87e713be279c73a8023198653744ee8bc1167e12740148b410ede0f141eb81230c9e)) (q (ReplayFast.packedGroup 5 0x16742a2853f0a863eec34385c103ae079c05d864d12c6026408a8c37124618840aa81eb0e8e043c4124015814e068418580f700360ddc04c80150032048a00dc3c7061603dc83d813d01a6048c04c80198a0a059a00bc3c703ca43bc06a815d0055005604a83030f2a2b8c3eb85050b3a02ec07386d119390046007800100ce00140058007001206841e3809300061dbc00680a718a2330c49285c108e22de46be8511041a186c76b816706d20472004c035012a000c3b7800f001a024c2118f8b00320fb400486c50cea51f406f92bb1d620562004c00f008a00ea003c00f0126003400280a7001603dc001800100ce0024076800703420c2c1e3801300220c1413f80171232262400a8f1f20f604f441f80cd003620d410793d30655006e04980ed00121a7c28c95e50e71005e13f8305078e0c2c07b8c51120226cc45290a30752083c2008165150d004e41480e3186e261a008c00f0002019c002800703420f1c18580ed0012024c00680a7001603dc00180111232262478f8025002a41ec09e801301a6218c09186a1050e0264126864d02ce007c03189b100be086c06f40158126019c1bb809917b6025434c8789002d004e78f83c7061603dc83d813d019a2a0c4318865009e005412640118616024c07b8c51124a26cc87790a3005210045418a850c3602540318166800f003c049800501da002400680a700160d0c00186a50002019c40783970026004448c8971131220a478f8025003a001c182844b083a0b9c13c802120f6033401186a1072e024c076800901ee008c34c869f012a20f403188a102c6006a011d5e50e6500863ee8733136a26ec782964b05750076211806701260da41bb836101324ba4079813f0175001e003800d001e024c0008067000a029c0058397000600444e2898910523c7c3528013004a009c076800901ee1a8401089cf03e64b12003c00d001e024c0008067000a029c0058397000600444e2898910523c7c3528013004a009c21180ed01ee007400380cd214641ec4b1896d03ba26c447686990f12052452f401d81da007434f8022804f1f74187830d0045009604980ed0012079487780d5221a258c4b68167136206440318619150a0252011c0ed001203dc011401588f20092008c6a5014e004c076809318a2354c2e1809900220c14013831f002a06bc88c8828802b0c341cb80ed012603dc0ed86510029009e5ed9139012900560498c510b86428c4d9839701da002407b87dd064a076c452864d04f246dc02787870a321cc2008c09318a243bc4d989250026108c1cb80ed001203dc00881ef002a19540ef88290c3e264c0aa81b510a2) (q (ReplayFast.packedGroup 3 0x15dc00b4013800a1fdc006800f0002000c352800b000e1dbc01a8009002224644b88989138a0054182805d0126029c78f80670342004c04a801906d20ddc04c811d0176059c00d9223193a1a24496892f01be10fc41888b100d609dc36a88ac80370014007800100ce003404980a70016001c01a809500120684008891912e226243fb80030d4a1dbc4e2801500320ddc04c836900ba0c2c05d816724463274b0580df091201ac368920a80330c141e3830b20f604f4225845301a603341fe8099002e09ec10793d31dad005e07b801725d202ea00bcc571f7500560498067014e068400b83c706161c9c07b8015189e) (ReplayFast.packedGroup 2 0x17800d000a029c00186a5001e000403380930fee002c003876f006a00240d0830b078e004448c89711312271400a8013056e0ab400b836906ee026408e80bb02ce488c34480df03ae10fc0189378802f0c1404981a1078e0c2c04a907b027a112c2298c591dae03341fe809911c6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2209013 : (runProg 6 (evenMask 217) (s2209013,get4 s2209013 0) p2209013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h46 h48 h56 h58 h59 h61 h84 h105 h120 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2209013 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3183 u46 46) u58 58) u61 61),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z811 1),Z3882,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1536 32),Z2257⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3417,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1015,Z3968,Z1015,Z1015⟩,Z1705,(R Z2432 u112 112)⟩,⟨⟨Z487,Z3591,Z487,Z487⟩,⟨(R u32 Z1165 32),Z4066,(R u32 Z1165 32),(R u32 Z1165 32)⟩,Z1843,(R u56 Z2652 56)⟩,⟨⟨(R Z632 u69 69),Z3739,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u84 Z1403 84),(R u71 Z1999 71),(R Z2802 u120 120)⟩⟩,⟨⟨⟨Z35,(R u128 Z3247 128),Z35,Z35⟩,⟨Z876,Z3908,Z876,Z876⟩,Z1572,(R (R (R Z2301 u41 41) u46 46) u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3446,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1051 u69 69),Z3988,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1744,(R u57 Z2506 57)⟩,⟨⟨Z524,Z3619,Z524,Z524⟩,⟨Z1274,Z4087,Z1274,Z1274⟩,Z1880,(R u84 Z2689 84)⟩,⟨⟨(R u70 Z676 70),Z3783,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1439,Z2038,Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3325,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z925 84),Z3928,(R u84 Z925 84),(R u84 Z925 84)⟩,(R u32 Z1595 32),Z2374⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3501,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u70 Z1091 70),Z4010,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1775,Z2580⟩,⟨⟨Z561,Z3649,Z561,Z561⟩,⟨(R Z1321 u122 122),Z4118,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1918 6),Z2736⟩,⟨⟨(R u71 Z714 71),Z3825,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1479 u89 89) u125 125),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),(R u56 Z2862 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3373,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u84 Z987 84),Z3948,(R u84 Z987 84),(R u84 Z987 84)⟩,(R u1 Z1659 1),Z2393⟩,⟨⟨Z457,Z3559,Z457,Z457⟩,⟨(R u7 Z1126 7),Z4030,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1820 u44 44),(R Z2616 u59 59)⟩,⟨⟨Z599,Z3683,Z599,Z599⟩,⟨(R (R Z1371 u89 89) u123 123),Z4139,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1962 7),(R u56 Z2765 56)⟩,⟨⟨(R u32 Z751 32),Z3860,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1500,(R (R Z2192 u41 41) u44 44),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z3200 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z830 65),Z3886,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1540 32),Z2264⟩,⟨⟨(R u71 Z308 71),Z3425,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1025 u5 5),Z3974,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1716,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z496,Z3598,Z496,Z496⟩,⟨(R u57 Z1220 57),Z4071,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1848,(R u56 Z2659 56)⟩,⟨⟨(R u6 Z641 6),Z3759,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u84 Z1410 84),(R u71 Z2004 71),(R u56 Z2807 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u128 (R (R Z3312 u96 96) u120 120) 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z884 84),Z3912,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1578,Z2306⟩,⟨⟨Z368,Z3460,Z368,Z368⟩,⟨(R u6 Z1060 6),Z3994,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1749,Z2547⟩,⟨⟨Z528,Z3627,Z528,Z528⟩,⟨Z1286,Z4103,Z1286,Z1286⟩,Z1886,Z2701⟩,⟨⟨Z686,Z3789,Z686,Z686⟩,(R Z1450 u61 61),(R (R Z2063 u112 112) u120 120),Z2844⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3331,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z931 84),Z3934,(R u84 Z931 84),(R u84 Z931 84)⟩,(R u32 Z1604 32),(R Z2379 u112 112)⟩,⟨⟨Z425,Z3519,Z425,Z425⟩,⟨(R u70 Z1099 70),Z4014,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1784,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z574,Z3654,Z574,Z574⟩,⟨Z1330,Z4123,Z1330,Z1330⟩,(R u70 Z1935 70),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z723 71),Z3829,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1483 32),(R u105 Z2144 105),(R u56 Z2869 56)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3380,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u84 Z998 84),Z3952,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u105 (R u65 Z1675 65) 105),Z2398⟩,⟨⟨Z466,Z3568,Z466,Z466⟩,⟨Z1132,Z4051,Z1132,Z1132⟩,(R Z1825 u44 44),(R Z2620 u59 59)⟩,⟨⟨(R Z606 u5 5),Z3712,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨Z1375,Z4151,Z1375,Z1375⟩,(R u7 Z1971 7),Z2770⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3864,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1514,(R (R Z2196 u41 41) u59 59),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z852,Z3898,Z852,Z852⟩,Z1545,(R Z2271 u112 112)⟩,⟨⟨(R u71 Z312 71),Z3433,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1034,Z3978,Z1034,Z1034⟩,Z1727,(R u57 Z2490 57)⟩,⟨⟨Z506,Z3610,Z506,Z506⟩,⟨(R u57 Z1229 57),Z4076,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1852,Z2675⟩,⟨⟨(R Z656 u46 46),Z3763,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1417,(R u56 Z2014 56),(R u56 Z2811 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3317,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z3918,Z898,Z898⟩,(R Z1583 u96 96),(R u105 Z2313 105)⟩,⟨⟨(R u1 Z379 1),Z3486,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1071 6),Z3998,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1757,Z2557⟩,⟨⟨Z538,Z3635,Z538,Z538⟩,⟨(R Z1294 u58 58),Z4108,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1900 u69 69),(R Z2721 u61 61)⟩,⟨⟨(R u7 Z695 7),Z3801,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1454 u61 61),(R u121 (R u105 Z2100 105) 121),Z2849⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3339,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z939,Z3938,Z939,Z939⟩,(R (R u32 Z1612 32) u64 64),(R u48 Z2384 48)⟩,⟨⟨Z434,Z3528,Z434,Z434⟩,⟨Z1105,Z4020,Z1105,Z1105⟩,Z1795,Z2597⟩,⟨⟨Z578,Z3663,Z578,Z578⟩,⟨Z1339,Z4129,Z1339,Z1339⟩,(R u70 Z1944 70),(R u56 Z2754 56)⟩,⟨⟨(R u71 Z730 71),Z3835,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1488,(R u105 Z2150 105),(R u56 Z2878 56)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3386,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u84 Z1002 84),Z3958,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1693,Z2420⟩,⟨⟨Z472,Z3574,Z472,Z472⟩,⟨(R u71 Z1146 71),Z4056,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1832,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z616,Z3718,Z616,Z616⟩,⟨(R u32 Z1381 32),Z4156,(R u32 Z1381 32),(R u32 Z1381 32)⟩,(R u7 Z1977 7),Z2785⟩,⟨⟨(R u1 Z795 1),Z3874,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1526,(R u105 Z2207 105),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3236 u59 59) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z868 u20 20),Z3902,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1550,Z2291⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3439,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1041,Z3984,Z1041,Z1041⟩,Z1736,(R u57 Z2499 57)⟩,⟨⟨Z516,Z3615,Z516,Z516⟩,⟨(R u57 Z1235 57),Z4081,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1869,(R u84 Z2682 84)⟩,⟨⟨(R u70 Z668 70),Z3776,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1429,(R u48 Z2022 48),(R u56 Z2815 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3321,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z916,Z3922,Z916,Z916⟩,(R u32 Z1589 32),Z2361⟩,⟨⟨(R u65 Z396 65),Z3495,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1077 6),Z4004,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1768,(R Z2565 u58 58)⟩,⟨⟨(R Z553 u44 44),Z3642,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4113,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1905,(R Z2725 u61 61)⟩,⟨⟨(R u7 Z703 7),Z3808,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1468,(R u121 (R u105 Z2107 105) 121),(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3353,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u84 Z980 84),Z3942,(R u84 Z980 84),(R u84 Z980 84)⟩,(R u1 Z1647 1),(R u48 Z2388 48)⟩,⟨⟨Z443,Z3538,Z443,Z443⟩,⟨(R u7 Z1118 7),Z4025,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1800,Z2607⟩,⟨⟨Z583,Z3671,Z583,Z583⟩,⟨(R Z1347 u59 59),Z4134,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1950 70),Z2758⟩,⟨⟨(R u32 Z742 32),Z3841,(R u32 Z742 32),(R u32 Z742 32)⟩,(R u32 Z1493 32),(R Z2169 u122 122),(R (R u56 Z2884 56) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3410,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1008,Z3962,Z1008,Z1008⟩,Z1698,Z2427⟩,⟨⟨Z480,Z3579,Z480,Z480⟩,⟨(R u71 Z1153 71),Z4061,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1838,Z2647⟩,⟨⟨Z625,Z3724,Z625,Z625⟩,⟨(R u32 Z1388 32),Z4161,(R u32 Z1388 32),(R u32 Z1388 32)⟩,(R u71 Z1991 71),Z2796⟩,⟨⟨(R u1 Z804 1),Z3878,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1531 u96 96),(R Z2221 u123 123),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3184 u46 46) u58 58) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z814,Z3883,Z814,Z814⟩,(R u32 Z1537 32),Z2258⟩,⟨⟨(R u71 Z301 71),Z3420,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1017,Z3969,Z1017,Z1017⟩,Z1707,(R Z2433 u112 112)⟩,⟨⟨Z490,Z3593,Z490,Z490⟩,⟨(R u56 (R u32 Z1172 32) 56),Z4067,(R u56 (R u32 Z1172 32) 56),(R u56 (R u32 Z1172 32) 56)⟩,Z1844,(R u56 Z2653 56)⟩,⟨⟨Z633,Z3756,Z633,Z633⟩,Z1404,(R u71 Z2000 71),(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3257,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z878,Z3909,Z878,Z878⟩,Z1573,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3454,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1053 u69 69),Z3991,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1745,Z2511⟩,⟨⟨Z525,Z3620,Z525,Z525⟩,⟨Z1275,Z4088,Z1275,Z1275⟩,Z1881,(R u84 Z2693 84)⟩,⟨⟨(R u70 Z677 70),Z3784,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1440,(R Z2059 u112 112),Z2824⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3326,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z926 84),Z3929,(R u84 Z926 84),(R u84 Z926 84)⟩,(R u32 Z1598 32),(R Z2376 u112 112)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3503,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u70 Z1093 70),Z4011,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1777,Z2583⟩,⟨⟨Z562,Z3651,Z562,Z562⟩,⟨Z1322,Z4120,Z1322,Z1322⟩,(R u6 Z1921 6),Z2742⟩,⟨⟨(R u71 Z717 71),Z3826,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1480 u89 89) u125 125),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),(R u56 Z2863 56)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3375,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u84 Z991 84),Z3949,(R u84 Z991 84),(R u84 Z991 84)⟩,(R Z1661 u41 41),Z2394⟩,⟨⟨Z459,Z3563,Z459,Z459⟩,⟨(R u7 Z1127 7),Z4031,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1821 u44 44),Z2617⟩,⟨⟨(R Z601 u5 5),Z3707,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4147,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1965 7),(R u56 Z2766 56)⟩,⟨⟨(R u48 Z752 48),Z3861,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1506,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3204,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z840 u89 89) u113 113),Z3895,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1541 32),Z2265⟩,⟨⟨(R u71 Z309 71),Z3427,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1027 u5 5),Z3975,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1721,(R (R u48 (R Z2459 u46 46) 48) u64 64)⟩,⟨⟨Z498,Z3602,Z498,Z498⟩,⟨(R u57 Z1223 57),Z4072,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1849,Z2661⟩,⟨⟨(R u6 Z644 6),Z3760,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1411,Z2005,(R u56 Z2808 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z886 84),Z3915,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1579,(R u105 Z2307 105)⟩,⟨⟨(R u1 Z370 1),Z3462,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),Z3995,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1751,Z2548⟩,⟨⟨Z529,Z3629,Z529,Z529⟩,⟨(R Z1291 u58 58),Z4104,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1890,Z2706⟩,⟨⟨(R u7 Z688 7),Z3791,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1451 u61 61),(R u121 (R u105 Z2093 105) 121),Z2845⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3333,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z933 84),Z3935,(R u84 Z933 84),(R u84 Z933 84)⟩,(R (R u32 Z1609 32) u64 64),(R Z2381 u112 112)⟩,⟨⟨Z428,Z3521,Z428,Z428⟩,⟨(R u70 Z1100 70),Z4016,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1786,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z575,Z3656,Z575,Z575⟩,⟨Z1333,Z4125,Z1333,Z1333⟩,(R u70 Z1938 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z726 71),Z3830,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1484 32),(R u105 Z2145 105),(R u56 Z2871 56)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3382,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u84 Z999 84),Z3955,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u65 Z1679 65),Z2399⟩,⟨⟨Z468,Z3569,Z468,Z468⟩,⟨(R u71 Z1139 71),Z4052,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1827,Z2626⟩,⟨⟨Z609,Z3713,Z609,Z609⟩,⟨(R u32 Z1376 32),Z4152,(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R u7 Z1973 7),Z2771⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3866,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1516,(R u105 Z2197 105),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z854,Z3899,Z854,Z854⟩,Z1546,(R Z2272 u112 112)⟩,⟨⟨(R u71 Z313 71),Z3434,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1035,Z3979,Z1035,Z1035⟩,Z1730,(R u57 Z2493 57)⟩,⟨⟨Z507,Z3611,Z507,Z507⟩,⟨(R u57 Z1231 57),Z4078,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1858,Z2676⟩,⟨⟨(R u70 Z661 70),Z3764,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u84 Z1421 84),(R u48 Z2016 48),(R u56 Z2812 56)⟩⟩,⟨⟨⟨Z88,Z3318,Z88,Z88⟩,⟨Z909,Z3919,Z909,Z909⟩,(R Z1584 u96 96),(R u105 Z2315 105)⟩,⟨⟨(R u1 Z382 1),Z3488,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1073 6),Z4001,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1758,Z2560⟩,⟨⟨(R Z550 u44 44),Z3637,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1295 u58 58),Z4110,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1901 u69 69),(R Z2722 u61 61)⟩,⟨⟨(R u7 Z697 7),Z3803,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1456,(R u121 (R u105 Z2102 105) 121),Z2850⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3341,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z942,Z3939,Z942,Z942⟩,(R (R u32 Z1613 32) u64 64),(R u48 Z2385 48)⟩,⟨⟨Z437,Z3530,Z437,Z437⟩,⟨Z1110,Z4021,Z1110,Z1110⟩,Z1796,Z2598⟩,⟨⟨Z579,Z3665,Z579,Z579⟩,⟨(R Z1344 u59 59),Z4130,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1946 70),(R u56 Z2755 56)⟩,⟨⟨(R u71 Z732 71),Z3837,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1490,(R u105 Z2152 105),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3388,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u84 Z1003 84),Z3959,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1694,Z2422⟩,⟨⟨Z474,Z3575,Z474,Z474⟩,⟨(R u71 Z1148 71),Z4057,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1833,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z618,Z3719,Z618,Z618⟩,⟨(R u32 Z1382 32),Z4157,(R u32 Z1382 32),(R u32 Z1382 32)⟩,(R u7 Z1978 7),Z2786⟩,⟨⟨(R u1 Z798 1),Z3875,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1528 u96 96),(R u105 Z2209 105),Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3237 u59 59) u61 61),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z872 84),Z3903,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1553,(R (R (R Z2297 u41 41) u46 46) u61 61)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3441,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1043,Z3985,Z1043,Z1043⟩,Z1741,(R u57 Z2502 57)⟩,⟨⟨Z519,Z3616,Z519,Z519⟩,⟨Z1237,Z4083,Z1237,Z1237⟩,(R Z1874 u5 5),(R u84 Z2683 84)⟩,⟨⟨(R u70 Z670 70),Z3778,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1431,(R u56 Z2023 56),Z2817⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3322,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z919 u20 20),Z3925,(R Z919 u20 20),(R Z919 u20 20)⟩,(R u32 Z1590 32),Z2363⟩,⟨⟨(R u65 Z399 65),Z3496,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1079,Z4005,Z1079,Z1079⟩,Z1769,(R Z2566 u58 58)⟩,⟨⟨Z555,Z3644,Z555,Z555⟩,⟨(R (R Z1318 u89 89) u122 122),Z4114,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1909 6),(R Z2726 u61 61)⟩,⟨⟨(R u7 Z704 7),Z3809,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1476 u89 89) u125 125),(R u121 (R u105 Z2109 105) 121),(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3355,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u84 Z981 84),Z3943,(R u84 Z981 84),(R u84 Z981 84)⟩,(R u1 Z1650 1),(R u48 Z2389 48)⟩,⟨⟨Z450,Z3539,Z450,Z450⟩,⟨(R u7 Z1120 7),Z4026,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1802,Z2610⟩,⟨⟨Z586,Z3672,Z586,Z586⟩,⟨(R Z1348 u59 59),Z4135,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1951 70),Z2759⟩,⟨⟨(R u32 Z745 32),Z3854,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1494 32),Z2170,(R (R u56 Z2885 56) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3412,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1009,Z3965,Z1009,Z1009⟩,Z1699,(R Z2429 u112 112)⟩,⟨⟨Z481,Z3581,Z481,Z481⟩,⟨(R u71 Z1155 71),Z4062,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1839,(R u56 Z2648 56)⟩,⟨⟨(R Z627 u69 69),Z3733,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1391,Z4165,Z1391,Z1391⟩,(R u71 Z1993 71),Z2797⟩,⟨⟨(R u1 Z806 1),Z3879,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1533 u96 96),Z2251,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3198 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z821 65),Z3884,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1538 32),Z2259⟩,⟨⟨(R u71 Z302 71),Z3422,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1019,Z3970,Z1019,Z1019⟩,Z1710,(R u48 Z2444 48)⟩,⟨⟨Z493,Z3594,Z493,Z493⟩,⟨(R u56 (R u32 Z1178 32) 56),Z4068,(R u56 (R u32 Z1178 32) 56),(R u56 (R u32 Z1178 32) 56)⟩,Z1846,Z2655⟩,⟨⟨(R u6 Z635 6),Z3757,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1405,(R u71 Z2002 71),(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3263 u123 123) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z880,Z3910,Z880,Z880⟩,Z1575,(R u105 Z2303 105)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3456,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1054 u69 69),Z3992,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1746,Z2541⟩,⟨⟨Z526,Z3623,Z526,Z526⟩,⟨Z1277,Z4089,Z1277,Z1277⟩,Z1883,(R Z2694 u120 120)⟩,⟨⟨(R u70 Z679 70),Z3786,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1445,(R (R Z2061 u112 112) u120 120),Z2832⟩⟩,⟨⟨⟨Z141,Z3327,Z141,Z141⟩,⟨(R u84 Z928 84),Z3930,(R u84 Z928 84),(R u84 Z928 84)⟩,(R u32 Z1599 32),(R Z2377 u112 112)⟩,⟨⟨Z421,Z3505,Z421,Z421⟩,⟨(R u70 Z1095 70),Z4012,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1778,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z563,Z3652,Z563,Z563⟩,⟨Z1324,Z4121,Z1324,Z1324⟩,(R u6 Z1924 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z720 71),Z3827,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1481,(R (R (R Z2141 u41 41) u44 44) u58 58),(R u56 Z2865 56)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3376,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u84 Z992 84),Z3950,(R u84 Z992 84),(R u84 Z992 84)⟩,(R u65 Z1670 65),Z2395⟩,⟨⟨Z460,Z3564,Z460,Z460⟩,⟨(R u7 Z1129 7),Z4048,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1823 u44 44),(R Z2618 u59 59)⟩,⟨⟨(R Z602 u5 5),Z3708,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1373 u123 123),Z4148,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1967 7),(R u56 Z2767 56)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3862,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1512,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3209 u122 122) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z845,Z3896,Z845,Z845⟩,(R u32 Z1543 32),Z2269⟩,⟨⟨(R u71 Z310 71),Z3430,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1028 u5 5),Z3976,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1722,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z500,Z3603,Z500,Z500⟩,⟨(R u57 Z1225 57),Z4074,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1850,(R u56 Z2664 56)⟩,⟨⟨(R u6 Z647 6),Z3761,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u84 Z1415 84),Z2011,(R u56 Z2809 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z889,Z3916,Z889,Z889⟩,(R Z1581 u96 96),(R u105 Z2309 105)⟩,⟨⟨(R u1 Z373 1),Z3479,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1067 6),Z3996,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1752,Z2551⟩,⟨⟨Z530,Z3632,Z530,Z530⟩,⟨(R Z1292 u58 58),Z4106,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1892,Z2712⟩,⟨⟨(R u7 Z691 7),Z3792,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1452 u61 61),(R u121 (R u105 Z2096 105) 121),Z2846⟩⟩,⟨⟨⟨Z189,Z3335,Z189,Z189⟩,⟨Z935,Z3936,Z935,Z935⟩,(R (R u32 Z1610 32) u64 64),Z2382⟩,⟨⟨Z431,Z3522,Z431,Z431⟩,⟨(R u70 Z1102 70),Z4017,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1789,(R Z2593 u122 122)⟩,⟨⟨Z576,Z3658,Z576,Z576⟩,⟨Z1334,Z4126,Z1334,Z1334⟩,(R u70 Z1940 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z727 71),Z3831,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1485 32),(R u105 Z2147 105),(R u56 Z2872 56)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3384,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u84 Z1000 84),Z3956,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u105 (R u65 Z1681 65) 105),Z2401⟩,⟨⟨Z469,Z3570,Z469,Z469⟩,⟨(R u71 Z1142 71),Z4053,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1828,Z2627⟩,⟨⟨Z610,Z3715,Z610,Z610⟩,⟨Z1378,Z4153,Z1378,Z1378⟩,(R u7 Z1974 7),Z2778⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3868,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1517,(R u105 Z2198 105),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z3900,Z863,Z863⟩,Z1547,(R Z2274 u112 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3436,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1037,Z3980,Z1037,Z1037⟩,Z1731,(R u57 Z2496 57)⟩,⟨⟨Z510,Z3613,Z510,Z510⟩,⟨(R u57 Z1232 57),Z4079,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1860,(R u84 Z2677 84)⟩,⟨⟨(R u70 Z664 70),Z3773,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1424 u96 96),(R u56 Z2017 56),(R u56 Z2813 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3319,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z911,Z3920,Z911,Z911⟩,(R Z1585 u96 96),(R u105 Z2320 105)⟩,⟨⟨(R u1 Z385 1),Z3489,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1074 6),Z4002,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1760,(R Z2562 u58 58)⟩,⟨⟨(R Z551 u44 44),Z3639,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1307,Z4111,Z1307,Z1307⟩,(R Z1903 u69 69),Z2723⟩,⟨⟨(R u7 Z700 7),Z3805,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1457,(R u121 (R u105 Z2104 105) 121),(R Z2853 u120 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3351,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z950,Z3940,Z950,Z950⟩,Z1640,(R u48 Z2386 48)⟩,⟨⟨Z440,Z3531,Z440,Z440⟩,⟨(R u7 Z1113 7),Z4022,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1798,Z2604⟩,⟨⟨Z580,Z3666,Z580,Z580⟩,⟨(R Z1345 u59 59),Z4131,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1947 70),(R u56 Z2756 56)⟩,⟨⟨Z735,Z3839,Z735,Z735⟩,Z1491,Z2158,(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3390,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z3960,Z1004,Z1004⟩,Z1695,Z2424⟩,⟨⟨Z477,Z3577,Z477,Z477⟩,⟨(R u71 Z1150 71),Z4058,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1834,(R Z2645 u123 123)⟩,⟨⟨Z619,Z3721,Z619,Z619⟩,⟨Z1385,Z4159,Z1385,Z1385⟩,Z1979,Z2787⟩,⟨⟨(R u1 Z800 1),Z3876,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1529 u96 96),(R u105 Z2211 105),(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u128 Z3245 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z873 84),Z3904,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1560,(R (R Z2298 u41 41) u46 46)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3443,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1045,Z3986,Z1045,Z1045⟩,Z1742,(R u57 Z2503 57)⟩,⟨⟨Z521,Z3617,Z521,Z521⟩,⟨Z1269,Z4084,Z1269,Z1269⟩,(R Z1875 u5 5),Z2687⟩,⟨⟨(R u70 Z673 70),Z3780,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1434,(R u56 (R u48 Z2025 48) 56),Z2818⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3323,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z921 u20 20),Z3926,(R Z921 u20 20),(R Z921 u20 20)⟩,(R u32 Z1592 32),Z2365⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3498,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u70 Z1086 70),Z4006,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1772,(R Z2567 u58 58)⟩,⟨⟨Z557,Z3645,Z557,Z557⟩,⟨(R (R Z1319 u89 89) u122 122),Z4116,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1912 6),Z2729⟩,⟨⟨(R u7 Z706 7),Z3816,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1477 u89 89) u125 125),(R u105 Z2112 105),(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3359,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u84 Z985 84),Z3944,(R u84 Z985 84),(R u84 Z985 84)⟩,(R u1 Z1653 1),(R u48 Z2390 48)⟩,⟨⟨Z451,Z3540,Z451,Z451⟩,⟨(R u7 Z1122 7),Z4027,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1803,Z2613⟩,⟨⟨Z590,Z3674,Z590,Z590⟩,⟨Z1365,Z4137,Z1365,Z1365⟩,Z1952,Z2760⟩,⟨⟨(R u48 Z746 48),Z3858,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1496 32),Z2188,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3413,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1011,Z3966,Z1011,Z1011⟩,Z1701,(R Z2430 u112 112)⟩,⟨⟨Z484,Z3582,Z484,Z484⟩,⟨(R u71 Z1156 71),Z4063,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1840,Z2649⟩,⟨⟨(R Z628 u69 69),Z3735,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u32 Z1394 32),Z4166,(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R u71 Z1994 71),(R Z2800 u120 120)⟩,⟨⟨(R u1 Z808 1),Z3880,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1534,Z2252,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z3199 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z824 65),Z3885,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1539 32),Z2263⟩,⟨⟨(R u71 Z303 71),Z3424,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1022,Z3973,Z1022,Z1022⟩,Z1715,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z495,Z3596,Z495,Z495⟩,⟨(R (R Z1213 u96 96) u120 120),Z4070,(R (R Z1213 u96 96) u120 120),(R (R Z1213 u96 96) u120 120)⟩,Z1847,(R u56 Z2658 56)⟩,⟨⟨(R u6 Z638 6),Z3758,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u84 Z1409 84),(R u71 Z2003 71),Z2806⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u128 Z3291 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z882 84),Z3911,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1576,Z2304⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3458,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1057,Z3993,Z1057,Z1057⟩,Z1748,Z2545⟩,⟨⟨Z527,Z3625,Z527,Z527⟩,⟨Z1283,Z4102,Z1283,Z1283⟩,Z1884,Z2700⟩,⟨⟨Z682,Z3787,Z682,Z682⟩,Z1449,(R (R Z2062 u112 112) u120 120),Z2843⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3328,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z929 84),Z3933,(R u84 Z929 84),(R u84 Z929 84)⟩,(R u32 Z1601 32),(R Z2378 u112 112)⟩,⟨⟨Z424,Z3517,Z424,Z424⟩,⟨(R u70 Z1097 70),Z4013,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1780,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z568,Z3653,Z568,Z568⟩,⟨Z1325,Z4122,Z1325,Z1325⟩,(R Z1926 u46 46),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z721 71),Z3828,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1482 32),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u56 Z2866 56)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3378,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u84 Z993 84),Z3951,(R u84 Z993 84),(R u84 Z993 84)⟩,(R u65 Z1673 65),Z2396⟩,⟨⟨Z463,Z3566,Z463,Z463⟩,⟨(R u7 Z1130 7),Z4049,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1824 u44 44),(R Z2619 u59 59)⟩,⟨⟨(R Z604 u5 5),Z3710,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4150,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1968 7),(R u56 Z2768 56)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3863,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1513,(R (R Z2195 u44 44) u59 59),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3211,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z850,Z3897,Z850,Z850⟩,(R u32 Z1544 32),(R Z2270 u112 112)⟩,⟨⟨(R u71 Z311 71),Z3432,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1029 u5 5),Z3977,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1725,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z503,Z3609,Z503,Z503⟩,⟨(R u57 Z1226 57),Z4075,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1851,(R Z2671 u20 20)⟩,⟨⟨(R u6 Z650 6),Z3762,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u84 Z1416 84),(R u48 Z2013 48),(R u56 Z2810 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z896,Z3917,Z896,Z896⟩,(R Z1582 u96 96),Z2311⟩,⟨⟨(R u1 Z376 1),Z3483,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1069 6),Z3997,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1754,Z2553⟩,⟨⟨Z533,Z3633,Z533,Z533⟩,⟨(R Z1293 u58 58),Z4107,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1895,Z2719⟩,⟨⟨(R u7 Z694 7),Z3794,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1453 u61 61),(R u121 (R u105 Z2098 105) 121),Z2847⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3337,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z937,Z3937,Z937,Z937⟩,(R (R u32 Z1611 32) u64 64),(R u48 Z2383 48)⟩,⟨⟨Z433,Z3524,Z433,Z433⟩,⟨(R u70 Z1103 70),Z4018,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1794,Z2594⟩,⟨⟨Z577,Z3661,Z577,Z577⟩,⟨Z1336,Z4127,Z1336,Z1336⟩,(R u70 Z1941 70),Z2753⟩,⟨⟨(R u71 Z729 71),Z3833,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1487,(R u105 Z2148 105),(R u56 Z2875 56)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3385,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u84 Z1001 84),Z3957,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u105 (R u65 Z1684 65) 105),Z2408⟩,⟨⟨Z471,Z3572,Z471,Z471⟩,⟨(R u71 Z1144 71),Z4054,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1829,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z612,Z3716,Z612,Z612⟩,⟨Z1379,Z4155,Z1379,Z1379⟩,(R u7 Z1976 7),Z2784⟩,⟨⟨Z792,Z3873,Z792,Z792⟩,Z1525,(R u105 Z2200 105),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3235 u61 61) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z866 u20 20),Z3901,(R Z866 u20 20),(R Z866 u20 20)⟩,Z1549,Z2276⟩,⟨⟨Z315,Z3437,Z315,Z315⟩,⟨Z1039,Z3983,Z1039,Z1039⟩,Z1733,(R u57 Z2497 57)⟩,⟨⟨Z512,Z3614,Z512,Z512⟩,⟨(R u57 Z1234 57),Z4080,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1866,Z2681⟩,⟨⟨(R u70 Z667 70),Z3775,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1428,(R u56 (R u48 Z2019 48) 56),(R u56 Z2814 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3320,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z913,Z3921,Z913,Z913⟩,(R u32 Z1588 32),(R Z2326 u125 125)⟩,⟨⟨(R Z391 u41 41),Z3491,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u6 Z1076 6),Z4003,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1763,(R Z2563 u58 58)⟩,⟨⟨(R Z552 u44 44),Z3641,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1312,Z4112,Z1312,Z1312⟩,(R Z1904 u69 69),(R Z2724 u61 61)⟩,⟨⟨(R u7 Z701 7),Z3806,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1462,(R u121 (R u105 Z2106 105) 121),(R Z2854 u120 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3352,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u84 Z979 84),Z3941,(R u84 Z979 84),(R u84 Z979 84)⟩,(R u1 Z1644 1),(R u48 Z2387 48)⟩,⟨⟨Z442,Z3534,Z442,Z442⟩,⟨(R u7 Z1116 7),Z4023,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1799,Z2606⟩,⟨⟨Z581,Z3670,Z581,Z581⟩,⟨(R Z1346 u59 59),Z4133,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1949 70),(R u56 Z2757 56)⟩,⟨⟨Z739,Z3840,Z739,Z739⟩,(R u32 Z1492 32),Z2161,(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3403,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1006,Z3961,Z1006,Z1006⟩,Z1696,Z2425⟩,⟨⟨Z478,Z3578,Z478,Z478⟩,⟨(R u71 Z1152 71),Z4060,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1837,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z622,Z3722,Z622,Z622⟩,⟨(R u32 Z1387 32),Z4160,(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R u71 Z1988 71),Z2788⟩,⟨⟨(R u1 Z802 1),Z3877,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1530 u96 96),Z2214,Z3158⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u128 Z3246 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z875 84),Z3907,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1571,(R (R (R Z2299 u41 41) u46 46) u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3445,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1048,Z3987,Z1048,Z1048⟩,Z1743,(R u57 Z2505 57)⟩,⟨⟨Z522,Z3618,Z522,Z522⟩,⟨Z1272,Z4085,Z1272,Z1272⟩,(R Z1876 u5 5),(R u84 Z2688 84)⟩,⟨⟨(R u70 Z674 70),Z3782,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1436,(R u56 (R u48 Z2028 48) 56),Z2819⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3324,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z923 u20 20),Z3927,(R Z923 u20 20),(R Z923 u20 20)⟩,(R u32 Z1593 32),Z2372⟩,⟨⟨(R u65 Z405 65),Z3500,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z4009,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1774,Z2579⟩,⟨⟨Z560,Z3647,Z560,Z560⟩,⟨(R (R Z1320 u89 89) u122 122),Z4117,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1915 6),Z2730⟩,⟨⟨Z709,Z3823,Z709,Z709⟩,(R Z1478 u125 125),Z2117,(R u56 Z2860 56)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3372,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u84 Z986 84),Z3947,(R u84 Z986 84),(R u84 Z986 84)⟩,(R u1 Z1656 1),(R u48 Z2392 48)⟩,⟨⟨Z453,Z3557,Z453,Z453⟩,⟨(R u7 Z1124 7),Z4029,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1809,(R Z2615 u59 59)⟩,⟨⟨Z596,Z3677,Z596,Z596⟩,⟨(R (R Z1370 u89 89) u123 123),Z4138,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1958,(R u56 Z2764 56)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3859,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1497 32),(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3415,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1013,Z3967,Z1013,Z1013⟩,Z1704,(R Z2431 u112 112)⟩,⟨⟨Z486,Z3589,Z486,Z486⟩,⟨Z1163,Z4065,Z1163,Z1163⟩,Z1841,Z2650⟩,⟨⟨(R Z631 u69 69),Z3737,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1399 u20 20),Z4167,(R Z1399 u20 20),(R Z1399 u20 20)⟩,(R u71 Z1997 71),(R Z2801 u120 120)⟩,⟨⟨(R u1 Z809 1),Z3881,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1535 32),Z2253,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2209013 ok2209013)
