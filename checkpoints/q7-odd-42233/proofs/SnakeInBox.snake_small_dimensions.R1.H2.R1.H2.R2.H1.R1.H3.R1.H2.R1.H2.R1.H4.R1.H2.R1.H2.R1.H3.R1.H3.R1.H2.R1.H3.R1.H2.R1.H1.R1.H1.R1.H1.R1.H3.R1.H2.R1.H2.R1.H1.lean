import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (lf 101716168335525) (lf 5436448837) (lf 974899)) (node (node (lf 1695919) (lf 15704580202) (lf 1695919) (lf 1695919)) (lf 3288703017) (lf 122060287918278) (lf 1153060609606910172)) (node (node (lf 7969822186296669536392) (lf 125356540198966) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614280873) (lf 1859779) (lf 3211535)) (node (lf 2885984291) (lf 175926021685296) (lf 59930565189677) (lf 3547567))) (node (node (node (lf 565253) (lf 3441023) (lf 565253) (lf 565253)) (lf 129204361715875) (lf 7449731147) (lf 8121147447)) (node (node (lf 1812127763) (lf 12215001142) (lf 1812127763) (lf 1812127763)) (lf 12282405043) (lf 138003676373211) (lf 141304358985967)) (node (node (lf 2214830107) (lf 136354072559706) (lf 2214830107) (lf 2214830107)) (lf 11585104751532353863706) (lf 1062977070778040484) (lf 3490073)) (node (lf 29139809902627) (lf 15235342531) (lf 139104127639725) (lf 3342673))) (node (node (node (lf 684626317392527492) (lf 1089608) (lf 684626317392527492) (lf 684626317392527492)) (lf 12684992683) (lf 5436465229) (lf 1153058409375531192)) (node (node (lf 3556974613) (lf 17046839422) (lf 3556974613) (lf 3556974613)) (lf 846777897163571364) (lf 1826911) (lf 141304359002353)) (node (node (lf 8117414157133615939732) (lf 139654620758136) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570810925) (lf 16175145189) (lf 3522857)) (node (lf 125905692598437) (lf 1026932878448541828) (lf 16175194347) (lf 3440993))) (node (node (node (lf 1679533) (lf 1187975) (lf 1679533) (lf 1679533)) (lf 7449468967) (lf 5570600981) (lf 17114816731)) (node (node (lf 12282175639) (lf 128654135607336) (lf 12282175639) (lf 12282175639)) (lf 101717107859607) (lf 193520355377184) (lf 3416479)) (node (lf 14966579355) (lf 8523341855) (lf 61030076801099) (lf 3408183)) (node (lf 12282306727) (lf 58829979639883) (lf 9372026984762365821102) (lf 3309933)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (lf 6789194545579406164104) (lf 13758980293) (lf 811091)) (node (node (lf 270353) (lf 16644104312) (lf 270353) (lf 270353)) (lf 797232803100295312) (lf 122059885166742) (lf 1153060608667254972)) (node (node (lf 2080612379) (lf 138550679928886) (lf 2080612379) (lf 2080612379)) (lf 1116994424628740264) (lf 1876069) (lf 3326223)) (node (lf 6644097059) (lf 175925887369248) (lf 68726792429613) (lf 3408201))) (node (node (node (lf 1613957) (lf 1106053) (lf 1613957) (lf 1613957)) (lf 3288703019) (lf 100949364644900102929465414) (lf 25233924214)) (node (node (lf 12013707411) (lf 14630920282) (lf 12013707411) (lf 12013707411)) (lf 12282388627) (lf 9224371956933029675210) (lf 141304358887615)) (node (node (lf 4093911069) (lf 16107995236) (lf 4093911069) (lf 4093911069)) (lf 499741) (lf 15638225095) (lf 3244315)) (node (lf 55528357437477) (lf 4899512387) (lf 139104396091597) (lf 3473749))) (node (node (node (lf 630801) (lf 15301910628) (lf 630801) (lf 630801)) (lf 15906250925) (lf 114912791199888) (lf 8389615707)) (node (node (lf 99516339626131) (lf 10201137176) (lf 99516339626131) (lf 99516339626131)) (lf 846777897163456660) (lf 8523604047) (lf 141304291885296)) (node (lf 4228128799) (lf 103915929829532) (lf 16175145129) (lf 3522861)) (node (lf 8412490009117514285188) (lf 13893165251) (lf 17114734831) (lf 3375461))) (node (node (node (lf 647185) (lf 11275395112) (lf 647185) (lf 647185)) (lf 12819243183) (lf 186922480205844) (lf 208915598884972)) (node (node (lf 12282224791) (lf 139649252048936) (lf 12282224791) (lf 12282224791)) (lf 855785096552530086) (lf 1859683) (lf 3547567)) (node (lf 8191210140627843104918) (lf 69823216672815) (lf 109412288167125515646877738) (lf 3359035)) (node (lf 6715398561535624495238) (lf 120410416455883) (lf 141303419363505) (lf 3342703)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (lf 8560118009301034107016) (lf 14832771277) (lf 2056419)) (node (node (lf 1319057) (lf 17046757502) (lf 1319057) (lf 1319057)) (lf 434227) (lf 52232909905947) (lf 69826975096895)) (node (node (lf 10404368998033204142098) (lf 15704342600) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4094058523) (lf 1603340847750594628) (lf 3162391)) (node (lf 11476967587) (lf 6644342851) (lf 132507057873125) (lf 3539273))) (node (node (node (lf 581639) (lf 10200743941) (lf 581639) (lf 581639)) (lf 4094042157) (lf 16040730831) (lf 141303956185305)) (node (node (lf 12013756563) (lf 15704662122) (lf 12013756563) (lf 12013756563)) (lf 1387141674136125476) (lf 9224362949183415074970) (lf 140204578693311)) (node (node (lf 12684861595) (lf 16108044394) (lf 12684861595) (lf 12684861595)) (lf 8389107765) (lf 16040878279) (lf 3195173)) (node (lf 88255274378863047984037892) (lf 5167980613) (lf 8855504637150434525356) (lf 3391835))) (node (node (node (lf 1286289) (lf 1966213) (lf 1286289) (lf 1286289)) (lf 8707709976289488486564) (lf 679955) (lf 1040507)) (node (node (lf 1237015) (lf 16107372568) (lf 1237015) (lf 1237015)) (lf 11437512784544503578662) (lf 17114587355) (lf 3187075)) (node (lf 6375596059) (lf 1564735) (lf 136904835899561) (lf 3309873)) (node (lf 30239724216359) (lf 44535120437257) (lf 140203907735727) (lf 3506533))) (node (node (node (lf 1302673) (lf 12214919222) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 14564352151) (lf 1711436586065690684)) (node (node (lf 18143619768329) (lf 125356405981236) (lf 18143619768329) (lf 18143619768329)) (lf 855784546461073558) (lf 7181459523) (lf 3260681)) (node (lf 2214830105) (lf 105015575691422) (lf 9224444023324234498218) (lf 3506491)) (node (lf 26940786663433) (lf 129207314800843) (lf 9445818464107210014896) (lf 3424627)))) (node (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (lf 7181000739) (lf 15906611405) (lf 1859763)) (node (node (lf 1543675923) (lf 11275477032) (lf 1543675923) (lf 1543675923)) (lf 3691405347) (lf 12765696389844702937114) (lf 14093884496544902398014)) (node (node (lf 120407194820755) (lf 17046683720) (lf 120407194820755) (lf 120407194820755)) (lf 11585104751533025017898) (lf 1603340847750348836) (lf 3293463)) (node (lf 12013887651) (lf 13624713411) (lf 139104127639781) (lf 3408207))) (node (node (node (lf 1630343) (lf 12080021509) (lf 1630343) (lf 1630343)) (lf 7315365933) (lf 14966972615) (lf 140754200363224)) (node (node (lf 1677893651) (lf 16644186232) (lf 1677893651) (lf 1677893651)) (lf 1387141674136010772) (lf 138553297944780) (lf 1153061709118423230)) (node (node (lf 14832378013) (lf 16644964472) (lf 14832378013) (lf 14832378013)) (lf 4094074909) (lf 130857454813350) (lf 3309863)) (node (lf 99517413499043) (lf 125907840311491) (lf 1957999) (lf 3277151))) (node (node (node (lf 1417349) (lf 16912523388) (lf 1417349) (lf 1417349)) (lf 7449485359) (lf 1728707) (lf 17114833147)) (node (node (lf 10256632915856606773254) (lf 98967321215016) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 93696104730988573316399126) (lf 17114587295) (lf 3260675)) (node (lf 12819112095) (lf 1040447) (lf 61030211084363) (lf 3473717)) (node (lf 10846928735012479320070) (lf 1477224663142154248) (lf 140203773485263) (lf 3441003))) (node (node (node (lf 1433735) (lf 14630838362) (lf 1433735) (lf 1433735)) (lf 8781505959783715651750) (lf 14967005383) (lf 141304224768189)) (node (node (lf 1261025489527668744) (lf 138550545711156) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 101717107875993) (lf 15772459235) (lf 3260685)) (node (lf 88521290514576) (lf 1144019320927797406) (lf 9224444022773874507946) (lf 3408193)) (node (lf 1333088032240467976) (lf 1053962173398221003) (lf 9445818463007429755056) (lf 3252619))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473785) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716705222823) (lf 7315529805) (lf 1007715)) (node (node (lf 927837191354318982) (lf 1966087) (lf 927837191354318982) (lf 927837191354318982)) (lf 11215841098488869093392) (lf 122060287918230) (lf 1153060609606910140)) (node (node (lf 7969822190145161576584) (lf 128655075131446) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614280857) (lf 1859747) (lf 3244303)) (node (lf 6644080675) (lf 175926021685280) (lf 68726792478797) (lf 3490115))) (node (node (node (lf 1122437) (lf 3506559) (lf 1122437) (lf 1122437)) (lf 95669055742114) (lf 6375989319) (lf 8523800631)) (node (node (lf 5570224147) (lf 589841) (lf 5570224147) (lf 5570224147)) (lf 12148170915) (lf 121510733439179) (lf 141304358985951)) (node (node (lf 1946378261) (lf 138553095848026) (lf 1946378261) (lf 1946378261)) (lf 1548349) (lf 1044961022799544484) (lf 3522841)) (node (lf 55528088969251) (lf 15235375299) (lf 139104396091621) (lf 3375445))) (node (node (node (lf 756683911430455428) (lf 14630469637) (lf 756683911430455428) (lf 756683911430455428)) (lf 15906218155) (lf 5436465225) (lf 2056315)) (node (node (lf 3557007381) (lf 92369177608216) (lf 3557007381) (lf 3557007381)) (lf 846777897163571348) (lf 6376087631) (lf 141304358969585)) (node (node (lf 1302559) (lf 139654889193596) (lf 1302559) (lf 1302559)) (lf 68723570810909) (lf 16712016101) (lf 3244331)) (node (lf 125906229469349) (lf 125358017388676) (lf 140203907735787) (lf 3490145))) (node (node (node (lf 918828892453732484) (lf 10200743943) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449600047) (lf 22817685572) (lf 16846250203)) (node (node (lf 100615985488019) (lf 16107503656) (lf 100615985488019) (lf 100615985488019)) (lf 105015642841239) (lf 23623090208) (lf 3449251)) (node (lf 12819095703) (lf 8523341879) (lf 61030076801067) (lf 3424567)) (node (lf 11745419427) (lf 58829979607107) (lf 141303419363565) (lf 3342701)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (lf 8560081976655523119240) (lf 14832738507) (lf 811059)) (node (node (lf 401425) (lf 16912449543) (lf 401425) (lf 401425)) (lf 1080961229026328720) (lf 16711884953) (lf 2089087)) (node (node (lf 6107144219) (lf 139650191573046) (lf 6107144219) (lf 6107144219)) (lf 1116994424628641944) (lf 59930162520133) (lf 3227925)) (node (lf 6644129827) (lf 1597507) (lf 13429720636300764741676) (lf 3424585))) (node (node (node (lf 73735) (lf 1187845) (lf 73735) (lf 73735)) (lf 3020251173) (lf 14027448523) (lf 25233924214)) (node (node (lf 14161191059) (lf 15301640209) (lf 14161191059) (lf 14161191059)) (lf 819754100241744018) (lf 8191345281055680184474) (lf 141304358756543)) (node (node (lf 4093878293) (lf 136354743648356) (lf 4093878293) (lf 4093878293)) (lf 1024061) (lf 15638225063) (lf 3277083)) (node (lf 55528894308389) (lf 55530236715075) (lf 139104396091565) (lf 3490133))) (node (node (node (lf 368669) (lf 15704342533) (lf 368669) (lf 368669)) (lf 12684992677) (lf 1728595) (lf 1024123)) (node (node (lf 99516339658901) (lf 119856968712216) (lf 99516339658901) (lf 99516339658901)) (lf 1499191) (lf 8523603999) (lf 141304291852528)) (node (lf 6375612447) (lf 138551150149804) (lf 16712016041) (lf 3178801)) (node (lf 8412526040113556504708) (lf 13893165251) (lf 16175194319) (lf 3391845))) (node (node (node (lf 385031) (lf 12080021511) (lf 385031) (lf 385031)) (lf 16040468655) (lf 22817570836) (lf 1711436586065690684)) (node (node (lf 6715326495144419672198) (lf 100067638165556) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 855785096552530070) (lf 7181475939) (lf 3383707)) (node (lf 1318945) (lf 69823216672799) (lf 109412288176132714901618730) (lf 3391803)) (node (lf 1384489) (lf 120410282221763) (lf 141303419347177) (lf 3482023)))) (node (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 15906513101) (lf 2056403)) (node (node (lf 1450129) (lf 10200743953) (lf 1450129) (lf 1450129)) (lf 3557187619) (lf 50033349713947) (lf 69826438225983)) (node (node (lf 87421711769747) (lf 1966152) (lf 87421711769747) (lf 87421711769747)) (lf 4228276251) (lf 1603340847750594596) (lf 3211543)) (node (lf 12013838499) (lf 6644392003) (lf 139104396091627) (lf 3195211))) (node (node (node (lf 1122439) (lf 10201636888) (lf 1122439) (lf 1122439)) (lf 7315267629) (lf 13893198023) (lf 141303956185273)) (node (node (lf 7748434236364146507923) (lf 1966097) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1387141674136125460) (lf 9224371956382669815962) (lf 140203773386943)) (node (node (lf 14832345243) (lf 136355146301546) (lf 14832345243) (lf 14832345243)) (lf 8389107757) (lf 15235342503) (lf 3162407)) (node (lf 95119098552483) (lf 55530505183301) (lf 9298240007368015970476) (lf 3440987))) (node (node (node (lf 1417361) (lf 16643981317) (lf 1417361) (lf 1417361)) (lf 1433647) (lf 6107586627) (lf 8255266907)) (node (node (lf 30238247673875) (lf 136349643374616) (lf 30238247673875) (lf 30238247673875)) (lf 11437512784544503578646) (lf 14967070879) (lf 3195139)) (node (lf 6375596055) (lf 516151) (lf 136905372803241) (lf 3375413)) (node (lf 88858040197222780681601030) (lf 1477224663142154308) (lf 17114718443) (lf 3539301))) (node (node (node (lf 1433745) (lf 589831) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 14967054535) (lf 208915598770236)) (node (node (lf 1261025489527685140) (lf 128654940913716) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 101717107974313) (lf 7181459491) (lf 3178765)) (node (lf 2214830105) (lf 139650796011694) (lf 8781713157805590528170) (lf 3522875)) (node (lf 26940786647049) (lf 129207314768067) (lf 8892402629997261095088) (lf 3473779)))) (node (node (node (node (lf 73733) (lf 3359103) (lf 73733) (lf 73733)) (lf 10994736874783114616866) (lf 5436465227) (lf 1728691)) (node (node (lf 1812111379) (lf 12080021521) (lf 1812111379) (lf 1812111379)) (lf 3691405331) (lf 12765696388194831515674) (lf 14093884496544365527102)) (node (node (lf 86871888846994) (lf 125358956118106) (lf 86871888846994) (lf 86871888846994)) (lf 11585104751533025017882) (lf 128108474425541) (lf 3375385)) (node (lf 15235113123) (lf 14161584323) (lf 130307900350669) (lf 3178833))) (node (node (node (lf 40134926082057) (lf 12080685108) (lf 40134926082057) (lf 40134926082057)) (lf 90673421238059478307651620) (lf 16040714439) (lf 140754200363192)) (node (node (lf 1946329107) (lf 16912449553) (lf 1946329107) (lf 1946329107)) (lf 103916265447603) (lf 121510666272924) (lf 1153061708313116862)) (node (node (lf 12684861589) (lf 16913399932) (lf 12684861589) (lf 12684861589)) (lf 8389107765) (lf 127558517047462) (lf 3408169)) (node (lf 125905692565667) (lf 112163408068740) (lf 69826438324303) (lf 3318163))) (node (node (node (lf 1679493) (lf 17046683653) (lf 1679493) (lf 1679493)) (lf 3154468903) (lf 1728659) (lf 16980599019)) (node (node (lf 100615582834835) (lf 100066832859176) (lf 100615582834835) (lf 100615582834835)) (lf 105015777091763) (lf 1144036915530023070) (lf 3293443)) (node (lf 14966595743) (lf 4228309023) (lf 61030211084331) (lf 3506485)) (node (lf 100616656707747) (lf 1477224663142137864) (lf 140203773485231) (lf 3457387))) (node (node (node (lf 1695879) (lf 15301640199) (lf 1695879) (lf 1695879)) (lf 1450033) (lf 14967005335) (lf 141304224653533)) (node (node (lf 101715094462613) (lf 139650057355316) (lf 101715094462613) (lf 101715094462613)) (lf 136901614297257) (lf 15369789635) (lf 3293453)) (node (lf 88521156264080) (lf 4228259873) (lf 1941613) (lf 3440961)) (node (lf 1333091880732508168) (lf 1679437) (lf 1007735) (lf 3375481))))) (node (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (lf 128104447402121) (lf 7315497029) (lf 1007699)) (node (node (lf 1187857) (lf 1966215) (lf 1187857) (lf 1187857)) (lf 132503030849705) (lf 118761350283414) (lf 1153060609606779068)) (node (node (lf 7969822190145161560200) (lf 16107618358) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614182553) (lf 15772442819) (lf 3260687)) (node (lf 2886000675) (lf 1441185969645944864) (lf 68726792478765) (lf 3260743))) (node (node (node (lf 1220741) (lf 3539327) (lf 1220741) (lf 1220741)) (lf 128654538801323) (lf 7449731143) (lf 2039929)) (node (node (lf 10134659219) (lf 1187912) (lf 10134659219) (lf 10134659219)) (lf 12148170899) (lf 121510733373595) (lf 141304358985919)) (node (node (lf 4093878299) (lf 139652607492186) (lf 4093878299) (lf 4093878299)) (lf 499765) (lf 1062975421309026468) (lf 3162395)) (node (lf 55528894275619) (lf 8338874188302428700867) (lf 132507057823949) (lf 3391829))) (node (node (node (lf 237585) (lf 14630821978) (lf 237585) (lf 237585)) (lf 11879686309) (lf 5436448841) (lf 8523849851)) (node (node (lf 83417800140907063963435012) (lf 98966247473176) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 828761849185206420) (lf 8523604059) (lf 141304224751857)) (node (lf 2214846491) (lf 139100905971885) (lf 15638241449) (lf 3260715)) (node (lf 125906229502117) (lf 1630279) (lf 132507192090831) (lf 3514795))) (node (node (node (lf 253969) (lf 10201653272) (lf 253969) (lf 253969)) (lf 11879702699) (lf 22817685524) (lf 1144052860663447770)) (node (node (lf 10671546515) (lf 136350717116456) (lf 10671546515) (lf 10671546515)) (lf 100617327796375) (lf 193520355377184) (lf 3482023)) (node (lf 14966579351) (lf 8523341871) (lf 109412288176133265261609034) (lf 3473719)) (node (lf 12282290339) (lf 12175256455500821782594) (lf 132507192107185) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (lf 8560118005452542083208) (lf 15906480331) (lf 679987)) (node (node (lf 663569) (lf 16912539772) (lf 663569) (lf 663569)) (lf 1466419) (lf 16644776088) (lf 69827243663455)) (node (node (lf 6107160603) (lf 14630469704) (lf 6107160603) (lf 6107160603)) (lf 1116994424494424216) (lf 55531981545509) (lf 3277077)) (node (lf 87650737709102135901454371) (lf 5033730115) (lf 13429788191944845393964) (lf 3457353))) (node (node (node (lf 188423) (lf 1089553) (lf 188423) (lf 188423)) (lf 4094009387) (lf 14027448519) (lf 25233924214)) (node (node (lf 10403111059) (lf 15302008932) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 9224371956933029675162) (lf 140204578824415)) (node (node (lf 10805813403) (lf 138553766936676) (lf 10805813403) (lf 10805813403)) (lf 4094074925) (lf 16040927431) (lf 3457315)) (node (lf 55528894341157) (lf 5167947843) (lf 139104127590605) (lf 3539285))) (node (node (node (lf 630829) (lf 15704563818) (lf 630829) (lf 630829)) (lf 15906218149) (lf 745555) (lf 8523833451)) (node (node (lf 702645114753925252) (lf 125354526933016) (lf 702645114753925252) (lf 702645114753925252)) (lf 34638307680295) (lf 12913288357382577569822) (lf 141304157634800)) (node (lf 2080595991) (lf 138551150149788) (lf 136905372803301) (lf 3244337)) (node (lf 1368103) (lf 1630403) (lf 16175194287) (lf 3424613))) (node (node (node (lf 647215) (lf 12080701492) (lf 647215) (lf 647215)) (lf 11745452199) (lf 14967054547) (lf 208915598884924)) (node (node (lf 1253401) (lf 12080185396) (lf 1253401) (lf 1253401)) (lf 828762948696850582) (lf 6778806339) (lf 3178761)) (node (lf 2214846489) (lf 140200551833775) (lf 131407546245323) (lf 3440955)) (node (lf 26940786663461) (lf 129207314784459) (lf 141303419314353) (lf 3359091)))) (node (node (node (node (lf 1597603) (lf 3473789) (lf 1597603) (lf 1597603)) (lf 7181017131) (lf 14832738501) (lf 2056371)) (node (node (lf 1712273) (lf 10201735192) (lf 1712273) (lf 1712273)) (lf 3557187603) (lf 12765696389844703002698) (lf 14093884496544902529118)) (node (node (lf 120407194837147) (lf 16643981384) (lf 120407194837147) (lf 120407194837147)) (lf 3422904347) (lf 1603336999258325028) (lf 3227927)) (node (lf 15235063971) (lf 97322144410151951708749891) (lf 132507057873101) (lf 3244363))) (node (node (node (lf 1237127) (lf 11274616837) (lf 1237127) (lf 1237127)) (lf 4094009381) (lf 14966972619) (lf 141303956054201)) (node (node (lf 1220629) (lf 1966225) (lf 1220629) (lf 1220629)) (lf 1387137825643986964) (lf 139103053766861) (lf 1153061709118554334)) (node (node (lf 10805813397) (lf 138554169589866) (lf 10805813397) (lf 10805813397)) (lf 8389107741) (lf 16040648871) (lf 3211559)) (node (lf 99517145063587) (lf 6778593349) (lf 9298226494919463764140) (lf 3490139))) (node (node (node (lf 1679505) (lf 16644087928) (lf 1679505) (lf 1679505)) (lf 3288719403) (lf 6107586579) (lf 1007723)) (node (node (lf 30238650343447) (lf 138548666662936) (lf 30238650343447) (lf 30238650343447)) (lf 11437512780695877238806) (lf 140202699612367) (lf 3219847)) (node (lf 10805829787) (lf 516143) (lf 1117024664621449384) (lf 3391797)) (node (lf 10846892702916925472774) (lf 12101424440460528091144) (lf 16040943823) (lf 3359083))) (node (node (node (lf 1695889) (lf 1105992) (lf 1695889) (lf 1695889)) (lf 16040452263) (lf 14967054487) (lf 141304224768237)) (node (node (lf 1261021641035644936) (lf 16107601972) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 101717107974297) (lf 13060772240729089523746) (lf 3195149)) (node (lf 270365) (lf 139650796011678) (lf 9224444023324234301610) (lf 3350935)) (node (lf 10920688686960707141640) (lf 981897982156300482) (lf 9445818464107209818288) (lf 3506547)))) (node (node (node (node (lf 172037) (lf 3383707) (lf 172037) (lf 172037)) (lf 129204361732267) (lf 6376005711) (lf 137454121795762)) (node (node (lf 3422724115) (lf 12080783412) (lf 3422724115) (lf 3422724115)) (lf 417827) (lf 122610379350227) (lf 14093884494345342271550)) (node (node (lf 119857371906203) (lf 128657491050586) (lf 119857371906203) (lf 119857371906203)) (lf 11585104751533024952346) (lf 128108474179749) (lf 3408153)) (node (lf 8338730055520019054755) (lf 15235326147) (lf 130307900350637) (lf 3211601))) (node (node (node (lf 79790579942186610048679940) (lf 12214255621) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879686315) (lf 16040845519) (lf 140754200232120)) (node (node (lf 3556941843) (lf 16912621692) (lf 3556941843) (lf 3556941843)) (lf 103915996995749) (lf 138553297944732) (lf 1148555359906676926)) (node (node (lf 14832345237) (lf 17047617662) (lf 14832345237) (lf 14832345237)) (lf 8389107757) (lf 130857454583974) (lf 3424553)) (node (lf 125906229436579) (lf 1026932878448541828) (lf 69826438324271) (lf 3375457))) (node (node (node (lf 1417373) (lf 17046741118) (lf 1417373) (lf 1417373)) (lf 7449468971) (lf 14698569923) (lf 16980599003)) (node (node (lf 10268893331) (lf 119858042454056) (lf 10268893331) (lf 10268893331)) (lf 101717107957927) (lf 6376005665) (lf 3326211)) (node (lf 10671579287) (lf 8523341879) (lf 59930565173323) (lf 3522869)) (node (lf 11342766243) (lf 1663051) (lf 17114718415) (lf 3539307))) (node (node (node (lf 1433759) (lf 15301927012) (lf 1433759) (lf 1433759)) (lf 26941189365801) (lf 14161600663) (lf 141304224522429)) (node (node (lf 6789122479188201341064) (lf 12214403126) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297241) (lf 15369789603) (lf 3326221)) (node (lf 1335331) (lf 4094042145) (lf 68726792478821) (lf 3506497)) (node (lf 1333091880732491784) (lf 5436448843) (lf 974947) (lf 3408249))))) (node (node (node (node (node (lf 1335429) (lf 3539321) (lf 1335429) (lf 1335429)) (lf 101716705222821) (lf 14027432139) (lf 1007667)) (node (node (lf 139273) (lf 16643981319) (lf 139273) (lf 139273)) (lf 132503030833321) (lf 122060287819926) (lf 1139548160517701820)) (node (node (lf 1269787) (lf 136351656640566) (lf 1269787) (lf 1269787)) (lf 833265998702641304) (lf 15772442787) (lf 3293455)) (node (lf 3422871587) (lf 175926021586976) (lf 68726792429645) (lf 3375433))) (node (node (node (lf 1351813) (lf 1089543) (lf 1351813) (lf 1351813)) (lf 1417261) (lf 7449862223) (lf 25233924214)) (node (node (lf 10403094675) (lf 14630469649) (lf 10403094675) (lf 10403094675)) (lf 12282388643) (lf 122610245066955) (lf 141304358887647)) (node (node (lf 2214830101) (lf 128658162139236) (lf 2214830101) (lf 2214830101)) (lf 499757) (lf 1062977070777794724) (lf 3195163)) (node (lf 29140078370853) (lf 1613893) (lf 132507057823917) (lf 3424597))) (node (node (node (lf 368657) (lf 15301640197) (lf 368657) (lf 368657)) (lf 12685025453) (lf 12396576851988690042896) (lf 8389615723)) (node (node (lf 99516071190675) (lf 100065759117336) (lf 99516071190675) (lf 99516071190675)) (lf 846776247694688404) (lf 6376087583) (lf 141304291885304)) (node (lf 2214846487) (lf 139100905971869) (lf 16712081641) (lf 3309867)) (node (lf 6641602578041397330052) (lf 1468216364241534982) (lf 132507192090799) (lf 3309923))) (node (node (node (lf 385041) (lf 11274616839) (lf 385041) (lf 385041)) (lf 11879702695) (lf 186922480205844) (lf 2072701)) (node (node (lf 12282159251) (lf 138549740404776) (lf 12282159251) (lf 12282159251)) (lf 105015642742935) (lf 23622975520) (lf 3514795)) (node (lf 14966841503) (lf 8523341855) (lf 109412288176133265261609002) (lf 3522871)) (node (lf 12282355879) (lf 12175328513094859710530) (lf 141303419363561) (lf 3309935)))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (lf 8560118009301034123400) (lf 14027432133) (lf 13651140118577370775602)) (node (node (lf 1187977) (lf 17046683655) (lf 1187977) (lf 1187977)) (lf 3691421747) (lf 1794139) (lf 69826975227999)) (node (node (lf 6107127827) (lf 15301640264) (lf 6107127827) (lf 6107127827)) (lf 4228358171) (lf 59930162274341) (lf 3326229)) (node (lf 11208532131) (lf 5570601027) (lf 13429788191944442740780) (lf 3490121))) (node (node (node (lf 319495) (lf 1187973) (lf 319495) (lf 319495)) (lf 3288703013) (lf 14966989007) (lf 3080313)) (node (node (lf 12013723795) (lf 15704342545) (lf 12013723795) (lf 12013723795)) (lf 29140480991253) (lf 9224371956933029609626) (lf 140204578824383)) (node (node (lf 10537361557) (lf 139653278580836) (lf 10537361557) (lf 10537361557)) (lf 4094074909) (lf 15637995687) (lf 3178789)) (node (lf 88253503491431971867082756) (lf 6778560579) (lf 139104127590573) (lf 3359067))) (node (node (node (lf 9887797121271134814212) (lf 1966085) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906349229) (lf 680003) (lf 8523833435)) (node (node (lf 810733704834072708) (lf 128653061865496) (lf 810733704834072708) (lf 810733704834072708)) (lf 11437260579116744491030) (lf 14967070927) (lf 3162371)) (node (lf 4228112411) (lf 138551150084252) (lf 132506789388457) (lf 3260721)) (node (lf 30239321546787) (lf 1695943) (lf 140203907735759) (lf 3457381))) (node (node (node (lf 9961593105864873607174) (lf 12214255623) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226795) (lf 14564352199) (lf 1711436586065690684)) (node (node (lf 18143619768341) (lf 119858847760436) (lf 18143619768341) (lf 18143619768341)) (lf 855785096552431766) (lf 6778806307) (lf 3211529)) (node (lf 270367) (lf 140200551833759) (lf 9224444023324234498250) (lf 3473723)) (node (lf 22542605918217) (lf 120410416439491) (lf 9445818464107210014928) (lf 3391859)))) (node (node (node (node (lf 873787397950718084) (lf 3506557) (lf 873787397950718084) (lf 873787397950718084)) (lf 7181033515) (lf 15906480325) (lf 1859795)) (node (node (lf 1204243) (lf 11274616849) (lf 1204243) (lf 1204243)) (lf 450611) (lf 12765696389844703002650) (lf 14093884496544902529086)) (node (node (lf 120407060603027) (lf 16912449608) (lf 120407060603027) (lf 120407060603027)) (lf 11584834534455200006170) (lf 13134568224772871192612) (lf 3277079)) (node (lf 11476983971) (lf 13356277955) (lf 132507057873069) (lf 3342667))) (node (node (node (lf 1368199) (lf 11275378728) (lf 1368199) (lf 1368199)) (lf 7315234853) (lf 16040714443) (lf 136904835801273)) (node (node (lf 29138736029715) (lf 16643981329) (lf 29138736029715) (lf 29138736029715)) (lf 11363464594523139899412) (lf 139103053766813) (lf 1153061709118554302)) (node (node (lf 12684894365) (lf 139653681234026) (lf 12684894365) (lf 12684894365)) (lf 4094074925) (lf 130857454813382) (lf 3227943)) (node (lf 125905424130211) (lf 6778626117) (lf 9298240007367613317292) (lf 3211615))) (node (node (node (lf 1286277) (lf 16912449541) (lf 1286277) (lf 1286277)) (lf 3288719399) (lf 1794259) (lf 1007707)) (node (node (lf 10256524826167014998022) (lf 139648178307096) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 11437512784544503480342) (lf 17114587343) (lf 3227907)) (node (lf 10805829783) (lf 516127) (lf 1925227) (lf 3424565)) (node (lf 10846928735012546469894) (lf 1477220814650114056) (lf 16040943791) (lf 3391851))) (node (node (node (lf 1302663) (lf 14630469639) (lf 1302663) (lf 1302663)) (lf 16040583343) (lf 14564253847) (lf 141304224768221)) (node (node (lf 1261025489527685128) (lf 136351522422836) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 136901614297269) (lf 1876195) (lf 3244301)) (node (lf 270361) (lf 139650795946142) (lf 9224435015574619766954) (lf 3375425)) (node (lf 1333091880732508196) (lf 1053955576194228418) (lf 9445818464106941382832) (lf 3539315)))) (node (node (node (node (lf 303109) (lf 3408255) (lf 303109) (lf 303109)) (lf 129204227498147) (lf 7449747535) (lf 8523817079)) (node (node (lf 5570207763) (lf 12214255633) (lf 5570207763) (lf 5570207763)) (lf 417811) (lf 122610379350219) (lf 115457101795695841518534718)) (node (node (lf 1286173) (lf 16107913306) (lf 1286173) (lf 1286173)) (lf 11585104750432842235930) (lf 1062977070778040516) (lf 3424537)) (node (lf 1351717) (lf 13624729795) (lf 139104127639757) (lf 3244369))) (node (node (node (lf 79791760605864921497911300) (lf 12214902838) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11611234469) (lf 1712209) (lf 136904768684216)) (node (node (lf 1946361877) (lf 17046683665) (lf 1946361877) (lf 1946361877)) (lf 101716973625493) (lf 138553297830044) (lf 141304359002361)) (node (node (lf 14832607389) (lf 138555109113976) (lf 14832607389) (lf 14832607389)) (lf 8389107741) (lf 130857051930790) (lf 3457321)) (node (lf 99517413531813) (lf 125357547602052) (lf 1648378493627121710) (lf 3408225))) (node (node (node (lf 1679517) (lf 1187847) (lf 1679517) (lf 1679517)) (lf 4228243495) (lf 14698569875) (lf 17114816747)) (node (node (lf 10671562903) (lf 125355600674856) (lf 10671562903) (lf 10671562903)) (lf 105015777091751) (lf 23623090256) (lf 3350935)) (node (lf 12819095707) (lf 8523341871) (lf 59930564976683) (lf 3359031)) (node (lf 11745435815) (lf 58829979623499) (lf 17114718383) (lf 3178861))) (node (node (node (lf 1695903) (lf 15704342535) (lf 1695903) (lf 1695903)) (lf 3288719401) (lf 14966907031) (lf 139104127525053)) (node (node (lf 7969714099905612644488) (lf 119858981978166) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973658265) (lf 1925347) (lf 3162383)) (node (lf 2617548835) (lf 1441185969645944864) (lf 59930565189709) (lf 3522881)) (node (lf 97318121824421) (lf 7315497035) (lf 974931) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f2c57688b095df0c8c5774aed81da06ac44e81a30352067c576832315e22bbc571c861105e02d457182c507160a8c152801695e313ac2bf83b70a212bbe0bb862f0ffe201437186e70ef61c841c481f301f12bb6028882f05820b2415280cc95d313ac288846b08c615fc5744aeb8f9622c42758ae10a222b7e2bd857d117a2b7c45a4ae9889e2b8a573c5470d8a18ea572c75f103a1c6a55bc095012615ec55b4ae390be20ac04280b9017e258256fc09501261b142a385f893eb067c049808f13ea22e42a5820b042207340f086350602228444e828f15be22d2570c3b511492b7e4588509012a024c4cc85f7118216e4326862306ba2b7616887630dc6208434b49f5833e024c0478add041607340f0850915ba22d44cc88c11142188431587fb0dd61d7c4fa4add8a9222d256dc0030e6a2b6640586d295af2afc452496792ce01ba4ccc0950126015402985c913322b562da85f295a708d4117838895a30a3c1694acf8ad6159c1ff83e4959b0c041084acb864a0e0a564c291158f0c941584999812a024c3608998958b0d4c1684ac38de6013a55ec4c1098a2af24a6c94d0ffd2b060608464957f0ed42884abd895222a255dc9bf0a21259636889649573189c0608ab5956a201255bc5f911692ad64e0846495670cec3364ab181820aca557c511137a118a4f4c66308ae27a23f3c06f0b7e1c1c3dd87e6955b085410c8497092a042c08783e307be25821e0c5fd03560f04555c9b10a252aa61ac869a8783180406081ab05690d361cc840907810d2e1a6805d06952a9e27585c112652a96322866d101a1bac40d8956954702bc0754aa183c2083a54fc413081e147a54ec5cd03c614e254dc97707e929fe1e78a7e953310541dd4a9788b20f3454a8537091217342e580e901052a5600a83cd0a6e14ec2e681e8952717342fb4a9189ee148a547c03b01f12a3632c865d128213144904a8b88ae12cc2548489015a12dc08d496b896e25aa544c5c90a6d2a1e30f8626950b29cc2334a8381a228824e2c9c510792a06327870883b7076c176478d8fd61e3253fc5cb0a6d29f62bd851e94f716e453cc9af0d2929de3fd862894eb07941764a7394de18ba538c259070d29be4da87fc94db13042714a6b8496018a534c4e9039a14e2533c3030c791eae3ad86e70f56119a532c3030c75298e010801d08cd298627f853694bf07341764a5d8cd2296e4d6880c94b3122c31f4a578b8625f2384c6230e11295627c861c8eab1d54529c6e114a31ff431749c5803e0074310828f1389283620e8a0c949f008400e846a8e130d8c34c46df80de1b7c3844a4d86620c6a525c2a31493140c30e4a47943211aa522c7a510221efa521c6630c392906010801d003605dc07c871d147f1b843d2846a947b0bdc31f4a3b82ee03e251cc5a500c528de40381f90e831ba43a0473d90021cf251ac27306ed28ce516866c9463152c4d94a2f937e262a502c5a9140928b64a587569457252c3d34a2983c214e2513ca070e75289626b8a238bba1ad2510c1e11385287e402862e943b26b43de4a1b84e6020a50cc7a709ce285e37187c0942b1b843bc83829427151c31c4a1185ee18f2507ca0b0ef1283620f8694941720443aa4a09935a1a5a4f7c9ef0ea5281e40887ca940b16ac0314a03900a28063e2872093ff1b8c3ff472590121c924fec7ff10021dea4fdc6e30ffe18a24fcc6210c5527de34c84270d2d27d61ae89cc93e7184c241470180de0444380872790161c9a4f8c06f0e021b5439384c5022127be375881b0d3127b615082f705d527ae195866c8e7f1b9439f49e9899e0fc425949e78b5e018a4f2c5c90d6d278e1e6848893c31ff44efc811101d277627b85430a6d276e4d687529337008400e899a93b3150c31f49d785a227562d0875293a7197425649d1898a1a624e7c4c10905273614b82d0935326a439f49cb89a612224e4c3f309651d76374875c938f168c2fc49af935e18aa4e2c62d0ffa20443aa82b493870a8417982ec93831b9c3d549bf88ce26f63e787eb0f5126ee15a89b98f561f143ad49b78f1226d640887a493670c0431f49b192de1d624cfc99f07ad26be3fd89ad903a206a4b9c51512e618b24d5c4d1091126a63f58802934f0aa415380168e6f1fe439b47698dd61da24d2c2911347007c00e82b49343150c31c478f8dce1e3a4cfc78d0dca200c317499d8b32196c341499b889a119a4ccc5c90bed265e316897192e21d524cac2a105ee0bb24c9c72b0e8b1f943a249918522263e19882b0931b1054031498b876a14524bbc40b12ed26262918521082e169c03149878a46148420b83ba92ff10ec4bf49858bbe10ec041498383ba152c29d49818c3e1a5a3eac81d0fa925fe13b808292fb1b0c35a497b8a06005a4bcc4eb0ad525de206868092eb173c36086b492e71f2c4b8c8110ff9254e4a9800292df1b943e7496d89fe18724afc003035a257a4b5c4b500c525a62b88579049e103403149678e021bd602786d50de92596367800292c714141f9857692c3000c4afc04f0d9e2024379495d8ff6168640e875e8b3f16842cf806292b70fc426a84a892b318644a249578c460d8c34b4955867619aa4a9c06f0da6202c38049518e0201ba4a7c107016a02ca4a6c66912971b8c4094949873a0e642b7494781c212124a2c1e10a75) (q (ReplayFast.packedGroup 6 0x197422b897b079a269c30e4b7d81c22d6c3128457013e12342404b7b916a027c5ac8b7696f3004c0568afa96ef2d3445e4b75968e1ff25b9c64d0d2d2dc6038805116df02c408d49a7905e21844d34b6d864a26c25b5c62509192da622b848901ce19741538a8b07e6005a171c07300ea187417282e30a7e1ae42f04b6789ee2d8a5b2c013079a03ac2444b63854218725b0c36311412d7e14b86ce96bb174c35a4b5b80a2015425d4b598d8217245a14b57855618725aaca1311692d4e04a80930af615f42f985c111612d462a58b4f83ba14e25a6cb25169727843174b4996662c9a5a3c811101e2c925a2c5430a712d0e32c86b4968313dc28f4a6f8c4e29bc2314b3f8b46025404986c5167b15342fc4b3b89ee070c2a28522967329cc2324b3786b21a5a59ac5450a3d1c0e381806e966727843134b318a82147a597c5a315d92cb62e486b4943b28742714b2b96320b4a594c1770de6138a3e1c7c50f852c9e3258ab2964b192c4f54b238c0a19b2590c8b10b8617d207dc07110c203ec05280ea963f20643ae82b095c3296c33649c789c619b43ffc9df0f7d1f2e048808f01c21e9617e81028de71f04371c6e30ffe18ba370c28f0561066e27b861c813f0154028809f09a212ea04fcb110982015402884bb093e128445a819b013d1b4624588948337164c04a8093033617042fa43c18916299a0cdc3c10b2601cc02985e70aea15bc0cd82228783170440d409f91820f0404f88b087830254049861f0c4622e445086c50a8e18e431d85f914a6122c17b857b0b46226444a889d078222b204fc8c10c9a217c4158085013e1a5434c85b904c616ec37588b90c4e1ff43ff86e10dc61e943e587c109c6052403786ff0da21bcc40d8541115a22942758af1076a262c55f846b046e049c027481b812a024c2fb867b0be51bae04a80930d8a1b962a385f6813f0254049881b103e1bac37087c90ff6189c45c86c5013e22b42a689c6813f151c27585570dca18e404f8ae10a2d285e50b8626963b05dc2714b1b81820ad258cc8210ec720043b149b183560ac44d8898a962f208c4e08462956b2ad43164a7794ee1bac40d8b12962b13fc2b74b1386b21a62588c05500a212fa587c053105e064c0e3497b90c220bc280897a942f285c3ff4b0d816a0304161889c9617025404985c30b2617d2584c6e511692ade1da846294a7024c04782fb15411f3e22f811a8dcb15f455b86c511791a263448895091622e4458837f016a13ac45283b513161f2c3e786e10dca1ff43d484670bfe189a344c68914a52c1e180863a960b1844581c1e50a7d2c060f2853a95ff206c37587c90a252bf631587fd0dc21f2c28946e989d6144a344c6e901da22c403a805500a220bc2bd857d117a22d457688c10c9a1a2436288b90c3e05dc31587fb0ffe1bac371881b0f822be434384bb09c6033422b84c10026029c57dc3f709652be632e88a915df0d644e846898dd215ec458857d117a015402886830d12197425d4aed8cb21b0434146e99162025404983230dd222e4529857b0afa22f445a862f0ffe1b8c3bd8aeb11821b042e485f495d70d64574c17707052b7e32c86c10d0129b632c868094a71ba445c837f116213ac289877f94a61f2a374c0b506fe22c42758ae10dd2145c390c7cf0dca1ea423546e995be22c2373c6e90efd0dfe04f86e10e3a1d843bc86e711721c84536837e929728ac338437f833e252c44c81ab113a0dfc05a8ae38916229444a8ad782ee2a3a1bfc19f0122023c16282c9051a0a8419188a106a60b4c16880d103da03f41bf8177112929b639086e71172027c37087890ef21d8438e819f0c6e29b444e830105ee0c0c44c88a1112a0d4c14b82d1039a07b40f78ae1114a0f5c0bb83c506fe03e429d8323016a18641634a6d8c6e067c049808f0356226417d820b114207341478ac493eb0a5c169494b8126023c2a582108f6f252c3e64721916a1b9c45c809f0dc21e2438e819f09162b84452889502ee1c842a98637113206ac0d481a3007622741ed89f501f11c8637388b90a12122c44a8177114a2b8404f86e10f121c740cf872111421edc44c81ab0352068c01d889d07b603e417b89f5888a2b8a3dbc093011e0bec10847218c46266446046e794a6027a36ac2d10da707b41c046cf86a60b4a04fc9f511322bac45c81ab113a068c0d487cb0f4a22c42758aed0dce0bd456b88a5114215fc287862f0ffe1b8c3bd87c110be20ac042846b08c6027c227844d00061b3c36986d10daa1bcc3db804f02ea04ac27384e30706110c1ae835b09991b9e40788b10dce22f4388c6470afa19a2373c7cb13ea22640d481a315d6225445c87a5116201d402a8051105e1b9c05a80cd0026025c05580a707ee2bc442f882b010a18bc3ff86e30f822ba41d780030d9e1b44379804f02e6119422688a90cba29b425946e791621f2c57588b913ea22640cf81ab03522bb45788895113a217c41580850c5e1ffc40286e30dce1dec3908af906462bbc18580b9017e05dc165804f07060e24379835703e61b4407b871101b12be616382a106152bd6323857d0cd52bb64fa889915d622e40d5889d0f4a067c5768895114a0ed457a80b508d52bde227845112c12bd6048808f01fa0b1406880e1051a2284310835315e718b44ae82d295db27d444c8aeb1172) (ReplayFast.packedGroup 6 0x19445894bd3843a15d25e8c4d709b2003a5e7c35306560e025e6c9030afa24025e5c27104ea06725e4c1e30a7d2f1e2ca856e978b020421a85790486088a5e1c439086a0e925e0c039006a12125c2cb85177f24dc2be892e977b1c244824bbb82c2046a5c2c937152e24ba344c68911592d962be8510952f13ac2884a95926215f44944891804e2e12446c027004a0b12444c507110b0a8c30e48818a0214da3b2c2a30c3a06541604033811e00ca0c6c29709d6073c0d1821905aa06343b2487d800a001c15548798c9619a243ac0e705d521c602f811a90db009c01282c890d300e401b853e90cb15bc12185b68ff306443fc4861918a0bf4475485983562642422c90105fa2332414c2c50586092c0e4481d852220460d582b090170d4c1c0480987e60e92121c56f048615e2400c17707111fe611f81c68fef140454b47f58a022a523f9c45916c9005e42880168fe320fc3f847ef90b21fba3f6c8550fd91fae42e87ea8fcb21343f247c790821f1a3e2c83b0f891eee41987ba8f6b21243da47b1906e1ec23d7c8450f5d020e41780828eeb20bc3ba4033804600ca020c0230081006e043801a807f021c01f401b8056006a01fc02b007d020e4148082801f003c041400d801a020a005c00b0105005e44280168fe321c400b47ef911a005a3f6c889002d1fae44880168fcb220400b47c790ea005a3e2c86d002d1eee43280168f6b21f400b47b190d2005a3d7c879002d1dd6430801680f301e400b407780ee005a01cc039002d00de01b801680f701ec00b4035806a005a027c775009d000e3ba80028e1f1dd4387406f8f7601ba36dc7bb0db51c663dd87188df31f9437c46dd8fca1b7236cc7e50db11e163f287848e9f1f943a746f18fca1bc236bc7f90dad1c563fc87148e171fe4385479390161e4a398c80b0e611cce40487328e0f2004383479990221fba3c1c8110f611dae408876a8e0b20743824781903a1eba11dc78104751dce3c087728e471e0439143958f8a0e523a4c7c50f6906363f5818c8c1f1fdc307472d8fea183a383c7f10c1d1c163f6860e8dfb1fcc30744f58f8e13d2214c79908510e563c1839484771d2411d418d8e5a0632037c70700dd1be6382806e809f1bf402746f78dee013a36ec6f9009d000e36e80028db71b6c00146d98db2000a36bc6d700052ab632a8aac952f003c54b4af98c862be2545c65d15152a560078a9496cb003c5b24bab8c462eaa407c4f9101d2e563288aa8953b0a9c5ca49858a062a724c1c0391309035e01680d68507022c14149578ca2255a0d7c01f035d06c600f81b081b300b406c41d5805e07520e9c02f03a5075e01781d683b300bc0ec43c780620f1a4bac65912e9256e331895a807b140c4c1401b803600f2223c08d088d00fe00d803e818b00740624b0b8cbe25b2209c09508251f2e24587ca94af197c52b4a998d822c2a529c02915310efe2a58a52808700a41df40338066010a224c0950891033601280cc819f0094067428981260a220bdc09102f50106019804092ff00e44bf40eb806a03aa0f4c03703d10eee01483ba8517024c1454179812205e24b1c66312c50ef601483bc878700a41e141cb804e072a0e4c0270391071e01381c6937b10244de434d80520d325dcc5510c7d2ede1e7853e886317c421885f8976b0fc427f85d50add2ece22b84808fb71fac3ed45978b2e18aa5d8c2b10eaf20043ab47d790221f5a407c59b0ade102428f4597901e1ff22cac5950b2e018a37fc6ff00dd2ebe20a8524975b098c13082d097570dac5d4c4cb0d311bee02787bb0df52e9e304851095b32b640014ba58c9219a2407c811101e19aa5d1c19f05612e8613d81cd041d2e7e26886bc973b115c30e4a398b4e28e25cdc6630ae12e660f082e8972f0a5c1b1831a972b07941784b9380be01742d843758952093c098897700c50dce1ba807d06e52c062818b00972305dc0794b8f8bf6181c315897105612e3602f806106912e2e0b3837697131b0c31c4b87858a0b0409d80cc930f261c5c2c0290a45104e209844897070a5c5624b818aa62c1a557c44d155d1fbe3f7860e96ff0ed44864b7d836e14824dbc463136e0f5a5abcb7d16ae196436185c916b2284c2a386b709b211cc29e8a1b806e286a5bec65909ae25d25bcc44d156d149e2a6852696d3115c2564b5b848e0d225abc5c90dd52c460b184889547004c00a8b568dff202437f49bd87320fda40dc29105611f3623189bd0a291e9e35f8b428ebf191433442e590021e9a171c8010f99027e5ad809f00e220bc43084570ebe22e4588865d16fa122c40d848916f2187455182e516d214ec318854705c52de604f8b5b08ae206c2448b110cba01d402a8b7912f5206e40d8b108e3f200438f4b7d813e2d6c22b8b11103612025bdc36305a527d61b189f496f313fc5bc49f5851e27d45594b7782ee2c941958359142b2854407478b90021e2a3afc75f16ed2d8604a80930af617d42fc85c10a8222c42be88ac93eb204c3b182d28ebf2d6c5bd88c108ae027c5be88a1103612240688b610c3e18ac3fd881d0ebe27d23b3c7810ecd206e45a8b5b0cba115c04f807300a601d402a83cd103618745b884b307ee164c2e085710332088a5becb5b0cba22d422b809f16fa12241e689a70c3a206e294853110352df60738b7d16b6))) (q (q (ReplayFast.packedGroup 6 0x5bc1c1432d865a0a441158359063101b6410875718862094373881f0ed60a441ac832517b60e0418d82b300da026c088872b0e9e0a0a621c29118830cbc06182b297b72094373881f0ed620843ab829106b20c9418d831905660e0404d811104aa2f6a61fc00f001600da61cc4f70b2230e261ec03b07b530ee27b8c398a821482602c3cd0a7d2fb60d5899710352f5e0d5851890c3048c380c25d0e010dd632e86850d020dd425647b38b3e1a0a3cac435137905ce5f3817311f620e4435889b11f223bc3ca88f70f6623c431388ef089a13143fe87fb0f0626b424b84950d321a5418985b90f3230142b088f28f67113426286270ffa1fec3c189ad092e1a64086836506262f5a3cac8ef089a13143ca88f1186a208c5f687c3052e138c3d9863b02ee218261acaef11dd2fb641082e50e0e118c27483a70f66147c2d188f48f67153447a4795889a131443588390f2a2fb434c8313092e1ecc172846318670ed44764bed853e0a742268821103e208c17287830f86118c24a84df075e0edc1da841b12ca1e6c2234795898a21ac41c8b13089a208440f882305ca1c1c3c187c308c613b427784eb092e125426f83b7021e106c3ca4bd98b8214da1fec773104905ce1488be702e6216c44788bf11d2250c492844d07fa250431587fd136a282c3cc846309d22f644978ac9074e067c29285a312792f660d58bde87fb113447488bf111e216c1488bd9125e30c446b80c10e862b041fe819f0f461eb426087050e4613a448c803b01ea03442a18523130e11641cb848887fb11341488743158206840d387a3136a1e0438287bf092e125426f810b021e0e4c1fe896097b30a440d5874311ae060e24586390a8e24f20b9c29117ce2f640b98a77098a132c264884310ee229c4918bed123618ac3fe87fb136a282c4d68c330e0630d43cc846308ca0e4405e86d703062b2261bc291180d30d643b8843089e114436b81a1159130b6222890c97db18ac3fe8a0b140e189414881ab17da275615a827d8c12118428a417397ce05cc491893f098a2c4c262844d10420b9456088d5091627bc49686390a9a24ea0b9c29117ce09f461684c5099613244218877114e24844ea891b1866254438186ff0e2a30c446580c102e61d0c56081a70f521eb43c6875d05660cbc561890d00760ec422283da82e7132c262844f08a221dc4218ad903421c9c453829101820ad43a9875b0ed22704500890d08d62a3c01d83b102e603d437a811101b20cb45cb4c3386ca1a5c2dc85bd180a2472618c48b134130be0d081a715ed275626288a710ee210c26484cb052206ac4ea87431196122c31e82fd11fe2cdc1ac881d064a1d4c2d087690e0a0b4c5d6831b09da13bc4a880a115b1275626284c10522112c61788cb091618f424182fd01a223fc1ac82d313aa2072617c1ab01820ad43ad89c116fe11aa616cbe71625302e4dc846a93770ed417284628e8703044dd8ac084fb207c3c1882105221d0c4298887116e248422684c50e0e125c24a84e90216043c08683dd13de24ac11d89330cb630142cc86830d0215dc09f824104e212ec11184150322149211dc393103e1e0c4128aad09e60f7c1f0855d15b225945618951065a069c13e823a8e8720843a184c51816246c2a188a710ee210c3ab82e5052218e424588cb121a030415a82b30342069c1978ac108d621141d88ac2981720845ffc75710391d0e3a189ef1236229c43b884310461f0c410875705ca0a444d0848b1196243406082b50566067c0d081a7065e3044561884508ce0e9c2a18a90908b113c22889648e8727bc42288250dce207c3c1876b10421d5c1488359064a0c6c40d83190702268c08781a1034e09fc10d8743089a125438383930dae21ec43f88830a9a2ffa422c8250dce207c3c1876b10421d8c3ab829106b20c9457483190702206c4d1808b03da0b44422848b10c6113455648458c7218f42a1884497b30a4447388dd098a30b447289af0d2a16e45ec88df11c613dc2a08a7f153e302a5ecc4c5089a2f62616c8dd089a1314433883505220d6419286991042207c41287630e0e1dac3c186e706360c6424a8ae9021e04340c5839311862b6424587130c7a035c17e82d311b530ae50988f49853131453b4c278e061c5406c458d8b1a013c3f14c258c522392611c03b184305dc07b4c1f8ffa3076505881c983703842414c1989e2114c3cc4c17864a0aca60ac43f09bd304e0cf8ac89823111426f4c0f874e3036291851f049a071a605c5a30bdd2a7e54f8448981303841754c07865a069c158445588aa114c0868952980b13e432d85990ade1a04341897717f9300e3b687b318032ab418c4bff89f2196c2cc86810d06147c20a8bfd827e12ea5fdc44312cd2fe6385872897ef10b42244bf58a8e18ea5f9c2fd0c792fc6087896097df023404484e4915322a4007800b001a1eba5f6c84310ee229c46e8921035618ac5ef87fc97d71e043ea8aad0acd2fa617e863a97cf194432b892497cb1c543814be38e122f863cc881e97bf0a444da8a0b0f320ad440d84ed09de030c05e832d12ca2b0c5eec3b708c51e561f386d70f2927be1ac89ef10392f6e393895097b3219c41a88970c3e1a641b383650c4e2f5e3fe8805136a1e0c3cc87c308ca125c24a84ed09de137c04d841b12a52076192881c97ab) (ReplayFast.packedGroup 6 0x13b456c406d852205cc036894318e223541ac86d49907113c2288ad89903028406c475b8eb627043ac896f18a931fe27c852098fb13dc4ee8c7b879a261a63cc6ff0e061b5c1968ac298ef065c1114c718ca2239c148848f18e224fc1ac8c75103a30c44964c758ea6282c4d686990982115c2458483139e038448449cf8ec2207c169869901a2273a638c6511176222c31587fd14160d640c1cb5b159101b60b9806d0ca2195449b88e90c060c94148885d1182197448c89b1125e26742cc84f9171a1a044b582410496258c1dd852480db01b41488c710306235c36ac325189d060e47486d503062502639c353121531c647486d512820a44192835312162fcc46b80c102ee0acc3ad8a01151e24625f9c48b17e51b5645f888f10b60a44247862b0ffa201c4da8a0b0ed61b9c6218c37064a2b2415981a1017a316436a8c4502220c6a62cc7290e561b5c19686dc8dab18ac3fe8a0b052222fc447885b0daa24bc19282b31592068461b8c43100a1f0c401878d06aa0d5c57d8c591232110c26f4c6f854e0aa43f54c5988ae067c46088bf111e2174260841d08460dd44b589190b5e11841e98c590f3131b622b8c6703ca12242678c3e98cf07941e78c3e98cb281c4da8c5498af021c04581fc98ab0ed4231860913152fb612c826103ed2bee31587fd136a2bea5adc62b0ff626b434c84c909961a5c3fe8a0b18861dac4da81a1003e0a441d68b5b089e118c5efc3910f312d6e36c86d70e561c0c088825d06412bee37f870315860cb41d686d68dab282c5038291035627545ef43ad88a202f455a432d889e0eb4231406d80da0cb462a84c90996130424789a30cba0a441ac83250d2e313c36a8b5b17da20744698c69120e1d4c22b80e10ed2122418d8939079a0f3c08385930b522bea5adc65d18ae314a36ac29106b20c94247806d065a268c34b85b918aa132426584c10cba1b5440d87530eba282c3b488070ef20c6c18c83830702041c090825d011209ec140862b1272214c44385f50dfe115c56184b307f6319a36ac48f00da0cb462a84cb09920d644d186970daa067c260865d0d061a045c684b716b6319236ac291064a313c36a862718d30a4444388b718d21d4c2d0876905a631ae5f280a1063531a61488c43056602f463446d58ff6201c2d086e70da931a644388b717ca31a43b04be585a62eb45f280d698cb0a441ac8325189e31ac3ae88070c56234c632890698d70a441ac8325189e123c62182b3017a31b4632890710de227c6354c6d91a6224c4318c6b8c561ff4634c76b06361c0418c4c658b720c941ac829118ca1d4c3ae8769100e0c6c31581071272115c2fa84b318cf10ac2244c65835616e419283590522123c62182b3017a317c3b6877b06360c641c1811104ba022439586f910f6220c631c5410be1317e0d582e50f1627fc3158887116e24ac22b80e109120f1448a84610e0e31762318c5989d20e9c2924461803e30bc230844507a5315624789a31625283650684de934720843ab8c3718860a444d188250dce207c3b589ff06b20c94622838106360c6440d82b304fe060405e86270222221c628c7290e561b5c3a284f104350cb6148848f112e219c4728359064a0cb431586970d321ff426584c914161dac62182b306360c6405e8700988f22843e5889496e312b45b8861c96d320843ab881a80db01b46288c470cba0a4462b8c5909821a4c62f8c550eda1dec62e868506460c6c0838b6898bb16e425a84b7064a2ba4631885118ba25aa631ca051066122c5094c5f8cba315c2dc86830d020c8c5c684b710360d2450582470ef2317c2dc8c5c98c313fc5cd4c5d95d2317262fc5470be131660368c4718aa20845894c49876a1462623cc470356197458984c118ae314c6244c5780a2014c04f83490d09314e6298c590b5e25ac62b4c5998a6115c1ba84b7140a24a2624c65d0d061a045c684b70692197434182470d0212dc04f83230d2613040d585b918b2282c3bc8ae91891316632e8683048e1a0425b809f064606ac2dc829105660304624cc4918b231724c9c1111326086a62ec059189a234262cc54d0be1312602c8c4d1199311e6248367188d314e42485a310a131262478c490992314a628cc5118b22cda62dc3b508d531664108c558eae2b22628cb3700da314426484cb18a70d644108757188606ac2478c5518a5315e22b837498ab20943738325070602245ed887b0b46220a629c8210eae310c40f876b03561974148848f0d061a04191809f096e0acc18d8349017a044402c8727104a1b9c0cf83830702022413f895110f6220c27b85431311314634a88250dce31441b38c4498a3123c03686951893208440f876b104a1b9c3ab8c430522268c3b18359064a27bc574838110360acc18d831904fe0a040f681a1017a04444e687290e561d1410d84f10dae21bc431887b11060bf42a6863a89e3113c278870680db226441b8c490982115c1ba896b096e12d4148806d0b721a4c1928c4d1186313e0608ae9141e0aca626c4570cba122c241848101be037408d84b308660e7c1fb8bc10b3e312e283821f173501b644c88371892130422b837512d6089c2658867112e123c1ac806d0d2d31261ac8699065b2094373881f0ed620843ab832506b2219c44b848f10363114196806c988f20943738c45864a)) (q (ReplayFast.packedGroup 6 0x31423d2c0e109161e92628c7570ca20a44441884f06b20c9462283810566206c18d8319186e09fc04d81a118a22caa63ec48f0ca20a4444188b311a20d6419286990d2e27dc26084570e8a122c48289cf14161dac621870095df150c63e4a178ef632f24d1c65115de247a11dca17095101ae036806b0cce1b1a0c1c5910a3d01ae03589af116e221c429893f11ca207c3c188210eae0b9432882911886268c0c18921089a1e6424a849709d20f74087810d047627bc499892b0cb616642bb87f90a4a0e9c23149a380d626bc4728651091e268a662c45f05521872661c54109ee168c2904cc18d9601b265fc93309d624aa65ec35919770c945744cb9854e141c30e4cb78216125a642c03b07ad31a60b080b2942f058425849a587ba15ba46dc76b0ef11c0614882b306360c6405e81510e0101ae328806b1626060e2628877114e23744908359030520d62cc868686cb0f141ec88a286230c9418d406b86222f5414884cb099201ac44b883510ce239446d862b06c6255c1d687fd0ff626d450585a117ca27345d680c11582254415a817f190501ae50b848f01823214035890706c62d6a035c4c9099626941b2806a942f285c26484cb091e194465b890706c6255c1928c68996f0a4431587fb0b420d640c1802d005e0b6443741838c561ff4505865103050c466578310982f03043fe8a0b182d32d627f85990a4932be1ac8b5b85221b52035c0c10992132c32882910c5a26943fe806b14162d6c15a4c85811a022404384e701f21c7c3e04c61891a120a4d2c0c1052218b442c87fd100a26d45058a01134a0ad40d08c85005a00ac07a43118ca20c444728b1310ce20d444b86510522132c26483590d2e0c941d6862b0ffa26d4505876b1592310c18c81810456097463c43118ca20c445894c5f84262e6a188c65100da0d6434b8311142f023404488b7142e139a61ac45718350c46188875718860c444ff862b11a624fc3ab84c10ca20a44192881d0d96206c159892b033e168c62f43118b72130432882910eda0c44197817306320c6c49f88d30426041c32e845701c212b425984890cf612d41cf843318c20fda188c77b0eda1324265848f0ca20a44192838107060c6c13f84dd0622221c4a8872702222cac4dc8a0c8623123c1d6862b0222200c395878d0df200c401583d910e505ce3158971188501b6036864b02e60c4447d4b7b852e2dea2aec35919550f9e18c831d053e0442188c89b107232bc47784c5089a30d4410881f1046277c3c187c310f219b424b849504720ffc19a8311009e1c1c3cb83930aba0f9c20d84de99672d1c40f4333866619b2658c4c10e8932be57b88f706b22c94406881913be26b43738699098232466488cab118932b61d4846299570cac5744c9188ae1d1424588eb052e273a5bac89d0016003c00687c495ef2dd4313456398aa0ed42c381a315ee118a0b9c06d0ac605cc036864b05220cc41ac8ca910ee229c593880d0ed226b418c86970d3227dc12e84cb192132a62628b2714b61a62653c14d01420442652c7570ed92a1e40989ff150d328e007800b194300343d84c9f801a1fb264ec8170f86138a64dc44309c932662218950880f101c2244c9781c2040264ac3db1145324e40d8c37132f06844b04859932e30da0b9c06d02e6158e4748b27102627fc3ab82910662189c1598859128203044978c3111ad086e1d8891882e701b4325835902e5062e1488813101a1d5c383876906360c640c585630436012c0d38111017a0ada648c3310df21cac59387298522204c40687570ed22cac18d417385220cc4593880d0ed226b418c86970d3209743948172984b158c10d4729964e20344d686990992132c34b833105221da418c825d0636205c3e188130eae0b944ef848f149e2834394889710ce1be44a8872b0222030c15b84650302320a504c0c3056d1d1622b848b18351ca61728a0d0d32132c260869704ba1d5c24782911036310c61b82b31656068406087290e5628243a284570916086c4e7848309e2038443786d682e7132c593881313fe05cc6124c4d92a21c9c595c29118860acc05e8110941b114405e846482e72c9c40982e5149e205c3e1880d135a27fc3ab82910662189c40d8c43186e0acc44388b7034202f40b94a099126218c0b9cc7901771324506406d82e601b447d88f9017623dc1ac865114121a6441187c3165630ae58e88c497e713ac4794b2b891630aa504c65d0ca2227441d84c108ae0dd425b896b165623140bb8c4d0eee2fcc5044c4d913a20ec1c1832311ea28143414bf38b722fcc3418323048e0e0c3be87c309ce10fc2fa88f497e716ac47a4b2b913a20ec22b837512d612dc25a8bf30916313447584830b720a5c4ab80d11655323e05f80f8991b10c42244c538cba1a1434185af12d502ee32888f9113621ac41c88d906b2314c31387fd10061fec40389b50f1a16844d686e70d2e1a6421384c10996115c63281a3035202ec13f8261070e273426e88eb1912322e0bb88c4991303844768489076a0f141e940bb8dfe25446418ab508c60edc1d78ac301762b62632cc6511d9321e1da83d698c70ed46418a6e98a7197444e883b11e218ac3fd89ad0d2e1a642dc84c118a61a0c340896b048e318c47a4c858dfe25446428c831569321605f80b915860cb456c4c7189de) (ReplayFast.packedGroup 6 0x1ec418187bb007618d4150883f00b2016c53f844919da0f141eb8787135a33bc2fb853904ce0a22677c5b90b92255c42e4ced8c3233ae29b853b0b9a07a2670cce10c721c8441d82a1107e0d4c0048007000a0a3430d88110d8a1b0c3f7885d0c96188c5a389ce902300240038005002d055e02b80250046055a390c005000e002440887ef0e421b1400b475b83561d6c15a4ce9841a0844133828a8e43338431c8009000a001c24587bb0c7618644488849018221041da872119d220dc15682fb055533a6420828d19cf06ac1da898b056a18243d54ce58916338e182863c90232044670c009000e00142a38016992f00940118c9699bf1824233481190221d5c66ec8131649336e27684ef12c1204630c889110920a340048007000a336c0608833091618fc18287b10676204266dc28d06760aca0abc1050202055c0bc4cd98b2615ba66bca4509c533561da81ab0f99334e1db83af12c133460af8370999f056435c415b82b605e2374c1ad0dd1166e2ce859b00c533361a2834700c526363418681068a0d1c4c64a6b8d061a04290813f14d5332e1698cc98ece183a660c9b508cd32c60e18520992b0b8c3ab85130c160ac23d9c3b5089a1ecc2884c9185261c1a4afc1a512bd2f6627f8bd899130d042c4866a98cb13bc149879898bb0bdc1744c598662313615989b908c930de26b85dd0d7903ae0ae80ea985f0b4c12f82d497b7078417d820c816f02dc14a82b2975f003400780349657170429c4ab5811a021c64a4a8f889a125a4b8c0c10c5a25c41594a778ca21db441083190ab61a5a504c80d0f0212524f3c773103125264e0872c90b3093c1a447ff89d626c23d9c96f0df91d16015802f10f61ca60d581f88cef030454744618b5a279a20dc4eb0e090e4632d87b283e70a441978a0882e70304233406d82e623ec32881f300da0d6419a84c1098a23bc592881913be1b9c648433586b219446598698863f0cd4336406d83e6199c363806c83e705cc03688f903e61b1447a421b82ee0e1a0f9c17311f223ec328889b10d620e446c806d11ee086c31387fd10061fec40288070f1a16844d687c30dce1b2c1ac8a7713ee260426284cb11de115c32e831f118a0dec0f988ea86f70a5c1698be508a2026455a41f38b72130441d80e109120f141e6837b11e20ed46328c8907ae13740f9838686f713dc2a0861d0a720a9c1548036863f0d640bb8aeb070e0ca4193827f12a21bd422284e6843723b40b9c06b02e628b45a48941164e204c3b18291066223a455888d70c960dec260831f05ca0a4415980bd188622fc447885b08c61c1c1c8821b19250dee42d88e913220684593881305ca310c45f8c37111e0cc414882b3017a316440c86e70c961ffc230816f06f60e041aa8c79088624621bdc80d0f02204c172827f06f631e4394841b089a1252230cc9d164d05ce035806d128605cc362893c8883150c290431f88961134492848b0e8a120c48580d10d9d05ce03588e9128218a43fe8a0b02e62074497417380d6250c47489410c52200c3c687fd0ed6282c4da81730ff60a440368441098233042d1832515922ac4159819f11ae216433b8949126e195459585a3033e19dc4a489370caa19f419288c1117e223c42e829108961134492896b063e13ec27e87eb01ba12241e28460863f149429085ed04a2294c1098399063e041c259494989f22ebc4a44859833e168c1488859126e19545ed8679165602f40d08325098222fc447885b0522112c226844f124a1b5c256810706360d541ab870308461186230891890b3168c32d8c4d1015110603588e9128218a440287c30ffa1dac50589b50ff622fc447885b00da1b2c2d18ac9033e30bc33b84e309be05bc220865517ce24dc25a894888830a4419282b3017a05cc42c8ac9034231640cf8440985f2b240cf85a3185e190c32a8687126e31365c68948985f216c1488325056602f40b988bf10b2223c56481a118b2067c2d184e309be05bc220c44116573174382444195920684192817310b20a442268c2f1656110418d835515f5252627c85250a42179c4a483ba97b71a1c308865d0a4a24941d389a3889a118a41ac17509c5202e32d883480d7194414889a3066201ac44b8867164e204c40687570ed226b41ac8ca906360c6434c89f70d2e054412e8c4c8317277c3b0406b93460cc4035865105220d646548cc7164e204c40688190ec61da44d686e706361a644fb869702a213045ed818b0116202c6584cc786620a4463e4bdb805a00bc43b886305b2331a0c5c291101a1da418c825d0636204c3ab8bdb00de1be44a887470e56062c2288c83022206845044a2d945a2c9a663c74510dd32c645388930e8a227a63ec0c1164e31d651682b298a3151c31f4bdb803a007c15b47ff964e1ffc26f49a380d601b44d188e70d8a238a4f7c101020604d40bc49a380d61944148806d1346222c45d86c906b20c945ad88d513de131426584c9124631d422b8cb10916310c4848bdb12ae273c3b5870093df0d645ad88d5064a19444f78699125a2084412854d0eae1d8c373881b070207b44e6890905fa29624d1c6c518a21944148891f1106213c45989a3098a11341ac8325103e27bc3cc876b0f0624a42748319155a1254109893107ba196c2cc857698a3123c6578c7d1042207c412876b0dce)))) (q (q (q (ReplayFast.packedGroup 6 0x9c31283c70c5609ec1be87fb0b420b4c16880d1039a03f4184884103d6082c19687af08ae108a196c62b100a1f0c401878d0ffa26d41d684e3098e0cb2211c0d1024218742948488878f18946838833107e0a3c1568025004618ac3fe88030ff6201440389b50f1a16843e186e705a60e1c068816f01fa0c2442081eb075a0cb6416801901ae1c4c38b86f50de21e142228c1107620cb400d83d508460f1a579c83f0ce6020c02b81791a0a1f966838833107e0a3c01280230012001c0028af305a6034407f848b0fda18ac40386e70fc92bce0048007000a1d9c40387870012001c0028b57002d020e310885501061e9a3f2c83f070605bc1c08d0710660a3c1568827004a008c00480070032001406880ff01fa122c18487ed108207ac310862b075a1ff43fd80d71416168438982b105a21cc4117817f18c606c2339c05702f2341c419883f051e20b40048007003200143f7833b1a0a1f9424587ed108218844fc87fd0ff6201c1d689b513be282c2d086e7156619cc1588c4105a60e0c302823702de118c06b83b114af1bd438947e59a0e20cc41f828f004a008c0048007000a055c07f80d10fca1fb43108af28fcb0cec6838833107e00240038005060a1ec43698ab30c8e1f9452b80168da70a3c40988190eae1d8c37382b10da60b3a62cc05702f2341c419883f051e00940118009000e001432186590fde0cec6828c5915662154409881909161d5c3b186e702ae03fc1588381060a03443d881ed059d344e41286e71595344619d835d051e208441287570ec61b9c15882d11a1f07b46854d0d8cb625b2685c33b0701265e0d3899695970d4c5654c7d867631f2684c7e514ae2142683cb5b1a0b0d4c41f475b81821d6a572c0f515ca0b52681cc750cd534060f4853e99ff16ec37f436b8c460dac16981530d3133f62c3866899f3188c1b580d505a50dee32883630c4620b4413862b0ff626b42d089710d2e27dc1bd4cf58a92082a679c54b0c7d31162268c4499e3184c35a4c598c422d22622c0c118b1020e2ef8082975318a438287fa883700240038005089a106a041c5dd010504860048007000a048400b435786ae31124b8c65106cf0d9c5d4487d82ea0ca41c147218ca21c222f4c6510d31106e26887ae85bb2d2c33442bb817a0aca0c0c009000e00142f441218012001c00287210fda0a3415d82dd10ba18ac3fe87fb136a168420d8849030220fc1ae82d312e2048443e84510132119c2f4c3b50f8d048616e885d024200140038009030220fc1ae82bb0e421fb431587fb0b420a3416881cd0c32008c01381cf106e152410585e90a7125c620d88490576002400380050e421fb431587fb05ba2174146844f09da1944382487d85ba217400280070012060441f835d05761c843f6862b0ff616844d6828d105a209c00c8ad910fa2eac4c089f7175a25420c0c005000e002416e885d05421f14192818090fb0b74328885c90db06b419b82b086d30da45d6898085bb33c43fe89df0242001400380090d820b7215dc1210012001c00287210fda17ec30f862110ba1fc436082a10fde1f145a58ab28243002400380050e421fb430a812119f20aec30f862110ba1fc416d86b6857721b40048007000a1ff44ef82bb05bb2c943f742bb824233e430a82dd10ba1adc16d86b500ae016c268887d057612ec342441b8c3200a40138cf285bb1864014802719ea048443687fb0b4226b43fe8a0b051a20b441382dd12e220fc1ae82d30ca22f544ab89f702a62eb44a886df0fd216845d682d1104e00240038019000a15243d881cf0b7e320c20d49718012001c00287210fda0a3415087c5064a207441b897105f220ca16ec12110da1fec2d082dd19f2186429c42dd851a073416e883f19f70d741684cf98012001c00287210fda172442e861f0c52002400380050e421fb42e4885d0c3e16e467bc7fb135a2cde3288b3699eb2124679c5410a45142e4da87990a16118a678c009000e00143908ccf8c5e1fb263cc64515652bf62e784d70d6927ee2758afc90db002400380050e421e1e31487ec82430024003800502421f141928007000a002409087c50e421fb414687870f7603043aa82b28f0f001c002800902421f140c0885d0c2a015c012802302ae1e1c07e815b199e05e23c3c61508ea037c40886b4830319441ac8009000e001439087ed0c3e0a344168827003218ac3fe87fb100e26d4505876b135a1b9c15982b118860c6418d89810d3227dc1c080bd030208bc12e815118f10486150886d107e0c8c3c389fb10ba33c40048007000a1c843f686510c420a344168827003218ac3fe87fb100e26d43b589ad0b421b9c5cb8319130227dc4e682d307060e040a8825d030a0284090822918f133c60048007000a1c843f6883f19df1884676cbd5165b1b8c41049fb8f0e002400380050e421fb4150883f0c4221b41918057004a008c596815b13f620cc07e847502ad27ee0048007000a1c843f68177070627ec3bd4b2d8c2a2cb2408c5d10b9e020a3c3c2a1107e185467847218e4220ec3c3886d102233bc6764cf186a20d8c42e86b70d7217442e784d9010533be02c80570d8a0d3a676c8110f0e2fd2670c8450e5e06ba3c3c009000e00143c3801691231e3c3be478799c2210430c8637112221241da8009000e0014390883b0602) (ReplayFast.packedGroup 6 0x174c29f402785860b1c18081c880470edc1d7895e803306a40d18960801303043774007945a2642002c0050012001c014884900b6008c00c883305ea1f1417c87b103560bf43f6862f0ffa282c564401982ee0062012c5d30d6d0066011805b003220ec1bd8009000e001417b87ed0c5e201c373838306b2217442880570cb2006441d8121004a009c1638009000e0014011805b05ee1fb431788070dce172413e82b98d821ada02bc01900ae20ea149cc8906822e3a0c0c64b12a900fe2a48a288033030401488490012001c0028019066e0ae450587790ffa00fc3d88281100100660148849003206043d6875d1039060606080190526060423346ef876a26fc3c34293805221240d5860d056a1d644b78ce71081060601481811091006641b803f0ffa20145008018807f0024003800500b6008c17d8cce803303040148849105a00644da8a0b0526310451f83b7076a1bd4377803f14750a4e0608029109220b400c860d08ce0edc1da83af05261bb4561803f02e203e215cc337035a0ae2413c4d3090507de14081a903ed204607482f08f0f06ac673860b13151bc61d584ed0a290a4e4138019052a0a4c4b240238242009401388410f0e27c40048007000a20443f6805b0046009c31787fd140e26d441786f1106d297e0688a5e93e3048401280270f0e0024003800510221fb431787fd136a281c42889f10a9220da4f8c009000e00143e3882f805221240d58c54902320444178832902327c442e8007000a002440887c500b60484060817715e60bac06880f30e3a26d444687ef0d7e196431e84750d7127c60038005001220443e2805b024220bc3dd89f105d62bce1a88b5a93e305dc06080d101e61c7c50b488d98fa183456048558dc61dea426c62f100e1b9c65d483f8cb21b0435c482f80b6122c64b4811824222323f2c54b17b51e1e162883a8f0b0784176477d895210f42b747778bb2135435e414b8292052c34c474d8a6a122239bc2e709111bc60f0820c8a3319ac1d9c9df0ef10dee003800500120484012802706460b1c19287c484fb0c8c1a88ae883e3097c0f84187830e05fc15841f184ae0e0202dc05b109200a64288029004e049e2a08a9080b70024003800500b61f1a078c29b08a21e6202dcd05107e0024003800506f61fb4310862b100e1b9c37883810ffa281c02d827d04ae03c409383b30a3205fc0f681d505061cdc3a640f18012001c002837b0fda1bc413e81cd1a0a20fc310862b100e1b9c1c0827b10a2008c013828119ea20da02dcd05107e0024003800506f61fb4310862b100e1b9c378838104660e0c3fd85a110061e3402d883b02420094013827d024e0ecc20183db03e220dc16282ff052e1eec07882d284fb20fc0048007000a0dec3f686210c561fec2d08d051399049e0048007000a0dec3f68d05107e188431588070dce1bc41c187fb0b421ff44da8a07105a209c00c83b508d6118c093860d08a2113c13e86f705a205fc36b46f180b620ec0908025004e0c8c163405989ce107422340578242016402b8025004e0d3c163467387522582211c3b519be2afa1bdc009000e001400b837b10ba016c41d8121004a009c1638005000e0024328883f052e0d7431182c506061eec18087b1064620b4413884102ee00ec575877b0ef21ddc38f87630ed626b407b80f9139a0dac18d89f70d32034c05f81d113e10dee41f835300120014003805b107604840128027058a0c0c3dd82c706462d5c3f7817706f60e0a20dc3af08c50f1e324866c875b1b14509437b8efa1f0c3bc89df0012001c002866d09c6191432384c11a122172196c44d08c905ae19b82b1010708bc1c0405b9a0e20cc41f8009000e001402d848b0fda188431588070dce0d4c192837b15962d2442e816b0fca1fba02dcd071066016c06f883f004a008c07f816b1596016c683883301be008c01280ff02b2015c0ad89f30106217435c80050012001c41f877b0ef227fc4ef8b270fde1afc4fc87ec8107341c419805b01be0014004800700ae008c01280ff02b6120c22b87af02d620fc32784c51a261c2202dc05b10ba194404141578a9214e2041c83f00b621741ae8d07010600140038009107e016c42e835d0c46015c0bc8d0710660a3c012802301fe03441698767100e1e1c683883302ae217441f8623055a0c1403540838c4620cc147882d104e0024003800509161fb431583ad0ff626b42d08bab0d2e27dc5f2405b907e0a3c41688270012001c00c800500b6130426887af0106190c32c865f0fde213419d8ab306a6203420d87690f023002041cd071066015c0bc805b065a0014004800709a21ebc41f828f0242187427483c709161fb4310862b08361ff43cc88510c92020c3f743c78242341c419805702f2016c196861d000a002400384d10f5e130441f828f105a209c01280230032055c07f80d108360f1c2fd862110aa0c1458584f70f6221344248353064a2ffc60143c7800a0024003805b09a21ebc20d84e9107e0a3c1a9865719950cb6012802308da11ec07f40838cb2015c0bc883f0012001c0028b570d8220443f686b70c420d4419287e480b7341c4198673107e020c62c805702f220bc02d8af306463414196885509161afc3d386b90d0a25fc5d984ba865b0ce419b8d07106620fc14782ad004a008c0048007000a)) (q (ReplayFast.packedGroup 6 0x1c444c85b516ea0b2c0bb862f0ffa201c50586e71976097c0eb87330e960c94564838915a60a0a2dac1cd13860bcc06882e906a218bc0bb8805100e280437380f3070602d419182c2877f2e9c23143ad8bfa26c21bfcae10d2d08c62da8231077e22642da82cb0462311c1d685b90c56229401d83b506fe0f5c1e288b50a8e14da1bfc5b5059608c462381770d1601cc03887910e4603e407b80c101a22af444e435f8806139a118c8b90c3e0eb42dc85b50d1601cc03880750c52200c403873f0dce0dfc118835f0b7a096445a88b1070e31640bb8549112a22640708bed17562662118c8b906fe187c2da8629100e1b9c4028a010ff626b442f808500e601c403a83590ca21a644fb84c10996131403788a90ea2115c61a8483112a03440bb80f7114a0e1c1c1803b04620a0a1bfc8b90b6a22944fd889501c20dfc1ac83b50c3e18a43fe89b508d60ed430f86290ff626b43fe8a070b6a217c048808f010a01cc038882b00ea02d407e82f505f22dd444c81ab017a25cc378860309de1a644fb86d709961c0a1bfc9fb112a22e430f85b5075a16e431488070dce200c39f868b06be096445a837f0a9222643758bed0702067c0d58323113a0bd416049fb9172229430f85b5075a16e431488070dce20143e18a010ff626b4165868b02ee22d41bf8549113200ec07c80f7013225c45b889fb06be29c25b8c4c9193527ee42f8085184d0dfe45c8095012617cc62c857b11620dfc4fd43ad8b6a0b2c345807300e20eb4300861f1172311c62a837716e13156039807100ea0a846578b7496e316d41658c47114a0efc44c803b02ee14240298c5501a203dc38f877b16e232f457582e103ca227419181c905813156039807100ea27b43ad8b74875b0d641d64b718d1601cc0388377197a227457fc2a118b92be667b8628875b2cdc410881f13fe277c31488b9075a22f43228669116a151c5a943ad966e20844ff8629075a22e2375c2a100d916d6450862315f2315457c85b51142188c1ae83ad916a025404986eb0a8e1b141d685c10bf20dfc458857b09d62bfc5b94af98b6a228431185b915f220844ff862911721bac45a4af9914216d404f862315f21944038807300ea2a045b888a88b6b1a2c04a8093117a16d4631857d116a319c4584c638b6a22f432288a10c460d7445a8c6314bb297434b4c638d16025404985b918c5319e2e08c638be617d42a386c68b6b22f4284805300aa16d4450809f00e201cc03a857b18c622a43318645065619ac40689ad16e31c24260845716e1318e5408a5b0ebd314e038805118a601cc0298222950313145404c59812a024c2fb85f30b261b1a62ac8b9135e255c4504c538022046a1d8c3b108c530fe048808f00a2041408180a5019d1b9604a80930b921b92600c5430c752ffe0de82c694fb208440f82e513be118c33483a714f92fae515832c96e318ac5b84bc7867a0e025e0c3f3095125162a28944957b0ddc4f6499983562dd2315c4f7115a22941da862b133222e427f88b1157a22f404f84e910be021441588b50c5e1ff43fd8805140e26b43e18af10a2215ec2c08adf1182187c32688350d321a54561835f06c233fa4bdc77f157d18ae3158abd117a027c2608bc111822d6445a4689876a25ca315c4f709fe1a244568999117213a4048808f00e601c403a8bc7112a25ec07e862b0c02188445082f905ea22645ba8b6d114918ae27b84ff115a0dfc4cc88b909d218ac3fe8a07131622925e3c99901da12325aac2c5014a1fb2584c23307012b562be851292f703744bd4abd933222e427f84f7116222b4323857d05b926665e388b50a122d5404f84e900ea015427f85010a8e22c41bf899915aa0fdc58488c10b7219344528513076a1f244d68abd0d2a17fc3e64ad5812a024c02980550dd62b525e3c4f711592d565aa809f09ee22b445a86c50d8623044528bc1076a2f1a5edc17714392f1e45e8645115a0254049805300aa13fc2a388b10b6a2c242f9875f0b72204c40682e5135a118c2ff86949783185c308807300e201d402a84c10902120c2628abd074222a41fb84ad0a0e02b43ba4abd8c2e184455e4b21812a024c2bd857d16412ebe19d8d029757024404782f502052e3e28a860b05692aae0d58aab10392e1e2a982fb0c75009632f80249667181455b4ac5858a0b0409d824f00c529ae13b837900fe178251fc4fd0a4928ee2268ba89473196c1a083470d0928162a489f183be14e2094cc1109be138c221812912cd26fe3298bea931b2284006800b001e1fc24c4c4eb0b0208542b4831d0ee61f724b5cb330cd925a634b89f7029609644a8495f958a24222c5c04f0fc6162a3ddc895001a003c00587ba90d30a3c1684293835a0a4a002c005131921760028ccc90a300145d74461800a11822cdc0050b350e460028390909300145354375800a0dd2420c00518a520ee0028c66906f001461f4833800a31b203cc00500f120be0028bc680ef001403b4035800a00d203dc00500f500de0028036905b00145e04039800a00e2400c0051471165600285948fdb00145c347b1800a28123c3c00512d5167e002898880c70014031437b800a25a21a0c0050b3d09f620483f48483090411141a98262046a0d1c61709110486002886880b708fc1114057800a00dc01c807900f6178429f402989fe) (ReplayFast.packedGroup 6 0x83a450c16312fd227613a809580a2025244cc05109b22f44006800b131a00dc01a82f0912b07ac44a406b855a01aa43ac6231a211ba62c086e8897b0aa443a44b98972017c25e48958d1601b200cc01f0031008e00f802290bf0ab403648378c9632a2035c68b00d520ae3288bbc8eef19544c4473d85223112368c62319f50c7e325831e8ce3195c65b462b8ca630622dac43d17890eae2e68a048737198c3bb425f8a062f22120c651172d075e3318bb483330534640410584da31da07dc1990481016e0c8805a81d702b407540b780a2002c007800d0241027e0288a1a812b003441b40858c5e1ff44da89df1646118a028c051114901d619286e080e7067c00340718cba2e7202ac011037a1fb2028c0b7115a18ac45a808500aa22f402888b90a9a041429086c3033e230403888a100e622742da82f70542226403a81770076097c049c71f0e7a03dc52f81f880eb014445c8071188d01ce02a88bd00e2014445c807500e6311c3008c7c80eb015445e833b00a222e445a80850c5602dc456854d0a42067c5b4407180a222e445a8085020a1b0c460862300e601c440f407380a222e445a8085020a1b0c4608093012a02dc456854d0be616e459b407180aa2d1c45e4051916a021405b88ad012a024c02885410be501460eb8055117a189402888b50d8e2d8202ac8b5010a0154460809f15bd01561d580b7115a22d459f88b9010a03ec315807300e201d402a861f0c521fec4d6809f0ca22c4c59b84c1098a16e4454839b0952274c4de8c530ae10e6e1cd83ba875702dc45688b5167e22e4039807100ea190c32c865d118222a430f8c2883ef19e43644105816e22b404a8093167903ee07d80b7115a18ac28f8085116903fe237863881f702dc45685411169023e15080e105ea0bb2042c0b7115a15ec2d180511179014e543875e80a321e440989ff00a218bc45c405190f2204c38f808501fe199c04788a105ee16d444c805300a2311c4528177007603e41a78b0c811f02dc45680850cce03fc43c88130e3e205c3e188190dce023c0de89df0c5607dc30e864301f62304311835d052e0cac57586d1139d03ee05b88ad06a632ac45a889501571534048c48b1711023e0298051069e16d444c862b00a20b04163830305ee02d406680fb112a02ac0bb861d09c6130457189f2810b0eac45c807500e601c45ba80ff0c560244047864b06620a44338881305ca1d5c15980b501822254415808508961134454848b0c3a0414330830500d62302415c5ff010b0a4419882b3017a26440cf8c43016e22b4315885f010a20ac23183a70a461544452889907620ea464943ab80ea01cc03888b081ff01d4039807101fe22e41d588b196ea1f2e3258b4b12a90eae15088a10c9625344fc41d38c962eba07fc28d00e601c403a81d30022004c05480af054a2dd432583310ce2204c3ab80ff1562225207fc0b7115a18ac048808f00a603f407f83050c6e071c4c341d3816e22b42a181d307562254369c30314b1074e45880b7115a18ac039807100ea2dd458786d3112a03040e98523074e302c369889500ea01cc0388b75051a0cc455846d380a2033c458807500e601c45ba88990122023c3e5833b03021b4c24580fe8da7228406883530da522c632588b0856f030419882b6916301d403980710b6a2dd405b88ad0aa20a3419d895510261d5c458830518fa2252458c28d0126023c5d182108b6b02dc45685510126023c2da477586762c7a2dac1c31599158e311806c84bf1dec2ae4231860a33ca05bc5b5046223044588563117a16d43ba807500e601c44bd8b7504be02dc44a8c3f060a226419d818103563254409497b8b6a02dc1e088948ac716d411888c116ae22d212fc09f046223042bd897b0ac6097a4bdc5b504622304458c6c311691dd605b8895091616d611888c10b6a1dd436088b48eeb22f45a688b88ea311ac372c0b5059116d645c85b50dca22f2378c45713551b9631785630c5b1ff44ef8878877f26d450383be8b6b22e445a82311182229404980950b9217d42bd8a99116213ac4bd45638462230459088b4875705dc15088a10c960cac1a98a150cd50b562a5863a816f02dc45241f788b611643ba40d3851e0b5205bc8b50462230406988b907561b0445e862f0ffa26d44ef80b7113215245a98b330cd102de1d582311182034c45c862f100a2804401873f0ffa277c4da8a0702ee1b0445e80b7007607dc07c885f010a20ac05f8b330ac619a21d5c2311182034c45c877f0126025411888c10b9217d42bd8abf0126025411888c10b9217d42bd80d31172180c2fe84eb0c5a22c43fe8a9913be19a445e40d38d861b9205bc0b7114222940e6862b0b6a14fc29c83c5116a15242a388991172073c0e8803b0c4218b440188050f1a28041ec83d708860eac610885f010a20ac06a80d312a50f4e1da83d28dd713bc0bf85128b6b08c40eb88c084bf29b445e40b78462230405b81d78b9222d205bc0b711720734315853903a7151c45a40b7914a02dc01d82311182073404f81770c5e1ff440288071416280437380f701a2074c178835107060c8c19588bd116a1964360868483a701cc0388075054220745ba40b78596217c0398071105601d40eb82a1134e2dd41c583250c5e1ff44038a0b0dce02dc0c381f115b6074a0ebc07500e6))) (q (q (ReplayFast.packedGroup 6 0x28840da8163117209a41044c9781060a040fe4c8f8c3e043c0c8899f079a18943f580e708b631820b8c171191d267e087899f16d6121a4cfc61f03220b840b1899f12793206073845b0911267e07382e71902317429f42e18c3e064408788d705420b844cf8c9701ce317430e80e718ba03a422c87eb03ca14fc640893c992f2a742448c9588b611643f5499f976e23a41e283cd123200ec64a8a9d0fd6116c5b3899f125d325615080e708fa317430e499f876a267a649c5d70baa22e2640c5cb0b9a22e2170c61f0322043c46b8bb711d20a8417082f101a231de48c8a03807627ce317880514023082170c8d713e6184c5db88e9054207345c882e114060b140cf8c551231280e06888e911ae02d4501891893e7184c5db88e9054203a41788489039a0f14297853513e62462636c5f70bde092414449f38076189431788030e7e1e340fd83d904f610fc49e85f70be619d43634191854206441b780e905e227cc636836f09b2189463386cd0d7531b6150836f01d20bc426c86590d7a319e26c80e906de01f454e85351832122422d807698c720042f949f38322043c1b784d901d218942e486bd091a27ca5b0c32b16c1314e1f9867e976f0a841798b98973f0f341e7800b00711cce0f28503001a17745db4191973e0db40c88c530d521aac0d183cf1832122430b845b0e6614fa0d1cbb5016e14a40d14c5383222e7c1b68c53188e25fc2ee85c91832002c62cc00d002d314e5cf836d021e130426b8b290f75311e35a8cf10c2212241e780b6973f0a840c882f1173e079c611c4d701292e7e150819105e2079c04a85dd0d7a184c5c8c1e71076122206cc09901b12d963308b9e921f0cac655877913be0f1a2f6c13d01990836107820d048a0a2a0c8c0e701a2043c15086251786311c62e85390a7e0f341e7847f006a22e45e4836d157a0bcc35d865918b2197c33086590c4a15542f68279032218bc5c887fd100a02d44ef8a01058e0c8c4878b651846314a5b2cb6511cd243e487891715ea244262ec5030a0200d2623cbc301ce034408782a105c20b9c0f381e103ca214441d8035186e135c32c86610cbe1aec62e8829016a2e423f6c7ed019a01740e44b919722314c501862f121e245c48689110ffa15f46234c53919a235446588cf0afa314a501c03b0c5e280c07a4b919186237c47088e711ba15f45d28b910e46206262ec8810c4a31662a086cc98ab00ec51bca370c5d314e31787fd188f277c5d24c458c2214fa087c0e1021d30fe0f3836d05d12f0e2ee85df1171043e5e1810f05ea0a8417682eb03ce07941b78037013e30d61e58c1898531b3435a4c27936a119260ccbc508b212225e1c2f50542036c17682eb021e0dbc04f836d08b620ec26b8488821f0bd41508c09011e03840f381e5021e00dc22d80c70166057c1bb410f8c3e078447481e701c2223c45f85ff0bfa17ec1c58501079a116424484c102ce027c419843d1786249444083a708c61e8c3d4878112de2a3c338810f127a150449783c30a2a0fec00c472f8b7a33fa0d8c33b03e20e04158816b03da075439781b0981719145e8c8131565283e1c08a0f05612f261b681e7157a18541744b098d0a1a042d4885c8443088400649818bbe1ada3f3c61f130227dc3f341cf84722c22041c2350105014614c81cf0da10016028800490bb014442e485180a22142230c05108c1166e028859a90930144424437580a20dd2420c051108120ee028883a90670144419482f80a220ba006c0510019002e028800a801f01440074bc580a22f42400c0511001165602885948fef01443fb47b180a21ec23c3c0510f0d260e02889828b3f01442cf404180a201024bfc05112fd018e028806286f701441bd434180a20d025dac051012a002c007800d007214f25d5c6590cba24920ecc62103b1042637b81090e052b562758ad4841301440208208974f0be46044ba380a22174341824d058d2e76028800f193d2c1621c843d16092e5e331856e97131adc44e82f0958b01440e18cb10a46105c5624b7186ba24f257bc62115ed2da6127824d05912d9630f88e90cc223745b0cb4b078d2d4e02886b70d6a28940b3836d19452cfe02883410ae12cf6028800f1941228602882ed0a76228429c4b2388ae12cc37884a9164304cc4a643b3876632aa58fc27503d12c3e1548011132a0bdc0528828961b2c344a1864912492c36322864f124519fe2bb856f04e2088a283c56f0a0e15d21c8c0510c8628e41c88be7161a19fc42e840b09fe174c2b745078a0e09bc1114b0d8c8628e41c886830b262b8e32b891e8723014425a84b710ba0e4251cc05114721a02570c433073e0fd256dc54b0a712b4e07382f0959b06dc5e54abd8bbe1af24a6c15d12992a662a2806c94e3059c5384a878a8214e2538c15f13a51cce0f2807a8e5f1ccc3974a6d86de0db45ba42518426094252fc0e500ed0ece1d98b24885710ac20342d986c60a5c16c4a1b877e1efa502c5c912f927ee0f3853893f31e6440f869e935726b43c086990d2a125413184210fcd269e2758b6493330a5c475499188160fda4c4c16306e125ee25984a90266046a4aac05d097d2536056811a918323ac46288bd86a632aa45cc0510016214245ac17719ae2b02458c0c1172122b626b85d90d691fbe028800d001e002c3f748a584d2) (ReplayFast.packedGroup 6 0x541de805f02362adc1bc8b4b099e12ba5a5c613160a12aa55bc66109aa12ba4d3c9331256269c49f4a898c8a193449a4a6d86020b02516c6450c8e24da4a7c4eb12e52266297819c905f103c1dd481180c60fb441742d98c460b622bac6110a8e2a222b9c5750c2215ca3f8c66308ba2f020b6c16d09c6054c07b41d9801a07623f0c3450b561a0a132c5f50bde099411e854f05111f1614f87048d5b174c35647558c3a0a8c15280388d630304475462188b603942444129831e1482087c621021e04a448241b789ee15140db89868d5f1aec3e286bc8d5b197c35e46a38a7e14f427b85548c3f13dc2a28538861b042c5f842e189b2308a094c129021e188448088fd0c5e1ff44da82b98bfe2ada0fec53f18ba1bc2094c10f09ee150453f861f0c42242c2e4853911fa21bc44f883d0bf607f426084d9016e027c12982b90c5e24243fe880513be1f0c27186690cda05bc11c812883fb043c27b854114fe187c310890b0b9214e45ac890903fa027c5b28b6111fd07f6087861f0c42242c2e484f70a8214dc1e6853903fa1fc40c7898683fb1884087861f1216172403e84f70a8214dc1e68539002207a417081fd11d50b862a084f70386261a0fec621021e187c48584f70a8229fc1d5898d09b22d644848a2d0c42043c30f890b0b9213dc2a08a7f0756263426c8b5912120cac29b83cd0c020ac40cf8986821f0b840fe810f0c421f8430886130c2a0c3435186a506da0dbc3578c470e660b9c3aa46a58d7621341788c6717211a8e30884d909ae1ac435686fb016d0c360fe8621021e0b843f086150c4a1a9435188111132079c5e482f101c20c32408c1fd0c42043c17087e10d46198432c86150c2618440748209091214bc1e68811129e18bc3fe8a0b1592239c0cf81ab130e24b24a7cb4b021e07f417086210fc219643308b2710212266310810f03fa0b843f086a30c261ccc5cf8489090203845b5481191de2d8447c47e19022136426b87e10d561a9c37d88990c3202da37dc4d909ae21440f386fb0c320a9c4cf853e8df7079c17886fb08fe097a428c2a90016079c56947e19022135c26c87e101ce0aa4005836d17111f8640884d709b2214435b8b5306da29b44a78733016e13dc3f087b490a3204426c85df0b922f1439980169023214440886b50b92301a428c011190221441b6836f173d214664082a90d7a14d4569481190221af455e884d153a267c2448c190c3600dc178481186da0dbc3548733173e214403d850110220b9c29f485190a2068a603ca250d72253c1b6836f0e66002c00b4a0393ce0c6a4dfc2a700ed0ae632c85d10571253e1b6836f001d1f1632c86cc8eab082437d836d0d5e253a170c1fd0c4a07843e282e10a061d5437d42e183fa043c17081e102ae23d24a7cb9f0a7d1f1608782e103fa0aa415387c5079a253a3f5cc8109b21faa408cc35001d1d561b7836d0e662e7c3f586190ea9055e2e4815685c307f440881e1054e0824399836d0bbe2d9428183ab05c2247a4d8c0c11a050b86170881183fa2044154894f133f0f3401c494f855218640f089590a7e15242ef884d1832005a426c0e9178520460f081fd0c4a082437d836d173e1fac3aa853b0a7e15242ee800f002d1fae64084d700151d56280861703c2317441682ed05f2123237dc20905e22b4c5e18c5d180a00d2170c1e103fa0a9c28182090e660db41788ba70bbe14fc23f8abd0c5e19643fe89df14160c9430083c70566030446a420986de20420fec10f0c3e18042ff88fb03fa186c64a81e505c20bb4192820911d20be446b83d981823132104c10f0c3e23ec0fe83251232116430085fd136224bc31787fd1416082456442e18c3e03a40fe8c9503ca11f41ec893c83fb187c08788fb03fa038446b8601182e18ba0fec7550c3e07f42418485079a31bc17082f102ce0f3c08788fb109a1fac37d86e30ed92136281800d04de304c0ce46fb86a218042fd83250566253c18d42e18c3e07f424283cd18de120c0f381e510761fac0b080b30c5e02d43fe89b505c107f6087861f03fa1bec47d88e90c5e1ff450583cd103a2b244978209927a067c10446fb8c3e07f41e68c6f08ee043c47d81e10f0a0bc417c8351109a235a0fec61f0df6034407080e711ae31744cf88e903c207f429d499f8c3e31da37dc61f0df624bc244899f11d226fc0fec549127906d60da81fc937f0784580853d12b207f4178499f821e187c47d87e1983e18ba37dc61f0912130408788fb0c02142427b894511d2246431787fd0ff620144ef8a0b0f86301c6208c11127a150453f8bd90a6e24dc2dc86fb113a14ea37dc85b117e1bec3f084c1111e17fc2fe85fb09a62494559858f137d251627b894487b3140c29f85cb0b9a0032170c5ff08c9082627b8541130d06660738c5c832309a42fa410f8c3e043c0c888d70332130459441fd82ce10f413b81d98016003c3f541b5887a059c13b800c8333064430f899f1232043c46b82e1079e323c0da88e90076140c0f283c506a222fc42d82a10c4218042fd862f0ffa200c403876b0e7e1e343738a0307ae0f6464b84010412050c0ec819d04260c8418c8199024a295a0ecc62f10061cfc01d817d0c3e223c45f819f18aa07f412b81d90e72110c03742098c3e140c48c83cf001a09bc0ce81bd076a24ba0dac1e505e6)) (q (ReplayFast.packedGroup 6 0x133c269800f127224f431381e714f61a8a313c93d135e34622fac51b081e15041d386630cc21dfc260839d072e133c269800f0b9a14fc0f38626881f134428d839908ba0e743be823b156e103c2608c23073a0e5c2aa893d099e10be00781df0a7e16e464f8a791271103e28d845d073208ec1ce84b100262eec02e83970a921b1c21780810b9a103c2fa4ab780260e6422e84b1047606a41ce851d0a82151455b8b67194117d62fa82670a7d346664d86989a230d744834cf78e122402217c00f051210bc21e85f48efb117411d877d1a12003a66fc35d120516d62da88e699372dc448248118b86204263bcc9b0c4631dc4848cf711d52d4e30a8b52993720ac693882105c62a5c03588f0983f079c174451b8a362f4e2a18042832b0a8417b8c5d0c3a06544144bcb858e0b0418180cc96a7186c258823b16dd146e529851a86f3186c1bc4899964a296c59b451b8086150468c851b0cba344228dc0430a82146a419c09511720bba28dc89917a6346402188330776115c28e851b069e151455bcbb31952308c49c893d00da18a43fd89ad1626130425589a70c2a0a8c64d483391322f4c68c804308ae147428d80851066039c01a82a7156e26f460f8bcb024211fc5a948339a4620cc60f8cdf05e134a603588f49a4f01ac4794d25815a00d2691ca9d03ce01e415482f09397115c4e5415d82ca057244cc04317a622620aec15d0955226603f89bd0a3a146c1dd807d00c2089422b823b0c2a134c255811902ba01dc44c848897a7010c28d81d717a504b60968b6e9a430cc44ab88ea8efb198c1f8877c9a3f2f540ec4bd38cc62ecc5e984570475347630183109a370c2407e4d1988ae34625e9cbb317a634240064d198cc213445d984a89a2f0d4c4824d15852e241a090c0b704be0482689c0a500690c2e18588289a231b2c3404d098ade09c42bb4d0792ae2402682c1b30339340e08c8076937f0aa44df4cf78f6e0602313cca90c4d312e21b89bc87fb0d645ea865107fa0c725c2c11502322e140314161895205842584b85989601da4d3cb05058d2666148899882c3058458246278c4e241c1b189a68c4f32a431387fd134e281c5c28ccf86c624225c2c363199d1dfe4a0877f170933d6497893712862e143db8710999f24044818bcd152d16d60d588f8869b058c45c4085810a333c28d834d0cc6301c67a8663002a311c2da8167001d279e325832b13ce2c9a623c45d188d335e30e8889054a01da623c66300260fcc66b482d91f622d446b434d999e33d41cb834d0a36311a1bcc2a3054a20b21a6cccf010a33d4009801508ba0e641cb8cf70a860d34259866106f129ae59388f486f3146c24481631a0629ac1bc809f0a7d340e5a584889a0312fc67fc13d027e0b1a1bcc07f06f133ee1798c5c99ef15046674cf594a60212678c16302be01dc15480b293cf279c18c419184ee06421bcc08106f1339e274853e99bf0a9c154807a99af0d342594c4782ce311c13982770a7d333e04283bd882a0f0a1a6c13302be046a042c0850cc60d3428d8c07077a333c0b385b5001e2f4a667c0850cc60d3428d83bd0fe22f4a666c15f00ee117c2564bd397660eec030867e836309dc5e98506830f061c0d84ccb8ab60c6265bc4890902122c0754cab953232a60878a891281307e2f080b69783250c03588f8976710241cc83ba969703840738035091a0e5c5d94895928624fc473810f112902165e0834d0a360ef45a5837306ee020460f89bd010a197434384b10262046c1548070810b0d342a18084994723e45ad88d484d3043c036408596962f041bb826904ee02040424b55819202ca042c40f0d8e17d4042893a94830a845aa82ec810b0e9c49c832b010920c65208830969713445a54bc180fe26f45e0431185220c42650c06d193f043c49c4b4b877a19845a58c9f08ba117c60f807706e1327e25684a902be26f4647c08106e12d2e330834d0a360ef41b78c9b08ba117c6478b4a9937187425684a90162323e4de839900f531de2fe86230a22240262ec2a10589165e087857d0b2d19ae195866a988b074c47a4c1785fe0b0a207c40f08912f162a58d00934f28b45e28b850d3220844ff8629134d0d361a6815f10e10d3660b834d188a12aa623c4cf001d31160b384cf001e010a61ac6510caa24da60bcc17077a30d2582c0a7160930d660f807d069a21c42584c238c96195449a4c1f88ba117c03c4c1784e609dc60b8c448cd72a543354c19821e189a5c2cb85128521c602183c3002621c21a7c05f00c20d3a60bc3970085304e54a893a97131f244d686990c462412544c10f0c46241a516ca2d15110ef61de8b88980f09dc137857097e3115c2584a899512250a5e2c7c912de26b440186990c5225025c4c01500860eec27e851d00be10245c48bc182ce057c255c4ab0c2612ba5c4c00d013e2e24137861503392e26008800d013e046c13784b10c3606725b5c36f06da0032582c12f02352ade153808100fe00440eb81e50c3a0674582822500ba046c2558433086e2c0a526c29114990ef600a83bd07d20eea067c101020604d406744d591ea2d6c46843bd877a020403f84d5156e0de25a9c01500222d2e22b84ab0236017c1dd4ab7854e147427e8081002a075c0f283bb033a018411244d58cc2135422b84a8877b020403f834d0022) (ReplayFast.packedGroup 6 0x15441808ac49ae7149404285209ae3057469a4d6f8c9619444a14be38ca20a5c5f1418389f2060a6b6c17702ea031264ec177193919062a986409ad72ac446b4d69956223326b3c5f70827104c2f84a5b94b61c823e3c00b001e00343e34d6589f216446034d63864a0a44558881d1185351e36285531a8d0aae009801505550aee56182bb12c9350e061846495f7043c57d496b821e25aa37dc36d0df5274608789d0964719845914a398cb628e2569c2a915a5312e2e98c4b09fe197c0128a250d6a136404f853f016e09bc2bc8c07081a2b82670c6511a851c0621387009357193c4d54c038ca6300a4e7c623139d2ea60878ba89477043c51d4969811625a24f3c29113cd333600f8ce0929f043c4a746fb8bbe1bea623c10f00d5068e45c81a2974701845d14973821e25ca537c10f14dd2dee0b38ccc9023197c40841b7802a06da4e8c64f13a12c8e2688b2283a70a440e946cf851e1b3a344c10f0d112d260878b489573043c55c4b3f988e1fc2526c64b14992c0e2268ac0959b140c58148ad89fa2b3241dc65f11591ace32d8b3e8733188c5bd415583ce20ea096c155025906d635981b484fb0e6413e4d618112022c1c44c7f8b3231fa6afc16f09c5357614183849ab70d644768b5b1191352627c85990a3e3524290477d8cba13e42cc877d0a41356620685b09aaf0d6426a4d5591ae2d6c47d4d53925223d446889130eb6238a6a0cd41125d323664685f88dab23ac36a88c68e4b1c940884cc791f6250c66388d69aa3198c27c8b629a9f105428f4641860a19026a6c0c70585352e0de89869a932ecc684cd0900b615da6a3c3050c75351664786bc9a630bdc31d49939a6223ea1a7c12f05860b141a789928497092c031412f814e04bc0664d4382ee0d643bd87c110422bac1c380bb09ce25c459b83270652096422289669a6331f446b4a2b94562232420c65d108234c442e4d4191f62464474875b11ad34fe478892f195e233269ec94908c534ee478806b125d2da61268b691a760b023f0c65d0d8a1f843c38b089a7702a40664d399a5224f2683c9ad1a0d34de4a188d5195e23e269ac4190b6d221627e88849a0f341c4974b6f82662dba02ac2a300a934ce1da8918993f002c64f4a2f833e02d462e46e5876a28bc14687050f921e8c4c586e508cd28be1da82c3058202d40cf8a2e8f6f063c01b47118e221edc54b4d318b5a12d43404b2189522c842594d2f86a62d6a011c0c30045280e14b864b065621e41a98a029a5b10dc1fb4cfb838633ea647c07f191d0fbe03f801307de046c2594993849609560988062828b0e041c18255028a264a695c8eb1582231a693c353131909461488ac9064a2e5c0cf831904f60942691c32511e91f1610c87c49a3710ec21b83a500f5258e11f89628c4f0fcc3f88627155134662cd8caa90cb0fc44324d1182b2058c08144af80be10642574d0186622dd2655c4f9180e15c402d852499431b042e18b42894316542504c5f8656192c4ef876b10f20c642bd8c5e8f9f19543e74c9f801a003c3da4c7786da1ada629cb25122d312e33084d10d69202622e88089883037401a4023817a008a5ebc60d18812f1e09a813705852eee59288d4973b114406247c5958621143e289648f9f0a4438244af89521f3c25749d5940e282c4ea8798972f0c941c04425811a0224273441f884a107c1e94b4b855e119a59ec5b915492ade03d83f68dcb067c3724aa98cc600542828c5294f70224045838694f3002c59e495590ba1a1a404c50510110a061408bc686870d0c3364871876e161c288480b86720e0a3bfc1ab15a91df63be81c50f0e202a3bec24b0b3213e40de885d07da19fa314c9571209189e25981330b35036e06d80348beb045c25645c58e5e2b0a28ecd111281146e0058b9c89430fc42e28b9683530fbc007415d80c22552042c15d082a072404281a909421ab433086bd189614b459144a182ba147428d8397096e197422e81a9073212cc4a68013094114760ae85f50c2a0ef42a08c9f0a82151428e8415127a340469445f58352057420a8bb30776004c22e8397096604cc4a684a19396046a24ec33b11ed10be1ac8c72878700cc68d439d926e31e447941a98352057420a81c98a860f0a0d4c4d102ba12840d481c9082a0f0c2a28ca10d96001216ec27104da14fa0d4c1a902ba128424e84c103921344516839d182624e416e893a873b327c49e854500da2d9c415882113fe18a449c41c982ba10542a083c28353146c1ce815d093e06a44d7415d8a36004c22e8399072e057421781c90956150c2fa8870881f1dfc47c41c989a2103c260851b07320e74313815d072e005400989af0a860e9c1e1805f16a6152c611893d00c2017c0e4834f179629e43be81e70a7e16e45544a79982631dc49e49af899e134c00749a7887a17823bfc91711ce24b43ad88d48efb304c41082e312521a8e3518a9711e51a8e54b8bd711c1189e331877c881f151c0ae41a98cc634220aec51b081e0e6422e84ab072e06a4244815d10e106a61cc845d0952198430a80150956004c1cb851d09122d2c0ae8cab0352269a2fac15d1395103e28d839908ba004c207842f8cba12c411d81a90d0d103e28d840f0c86198433185f50c4e0e9c260839d072e15543bf84cf09a610ba313c6610c8613041cb8545193e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf3c2ee86f104a21fac17381fc84a3134408c81578cc2351208cc11909a204b422b8c2904a2198435685d309fe293459f816302b2057c6e98483096612b424683ed097e04f466b8c23078607340ab425189a204b408c8ca108ae30a433086ad0ba613fc6258351167e29c43c384b50cfa19ec1dd8cd7195630643fe8807136a282c3b586e7122623d44948b3304a10466268812d08ae30a44e58119114b198445249cb88ae19840b1815f1bb21bc208cc4d1025a115c6148b65023214c64268c670de22a74569899e823304b45b284d1107e198422b8c2913962c844c886f1020e0464298899f18b230643fe876b11ea24c432a8d17062131661518070939704b4268845718520f344e5848101be1232614c00b1b31308e087899918321ff43fd89df0b422c944af4b05832e07a2526c6ad0ba613fc1b780b6929b112c3cc48a58d7a1ae42e486cc8f8b140c41445db83c2187a2dbc353120107be00581ee862f0ed4542426f922a0ed449541ef801e3162096c4d10cc204b455e85df04de25f43d386b508ae07bc27f8ddf180e15e42a186311ae210342db8483095a01744a641ef825a134422b866100fa177c55e82731bca1ad43d3836d06a2020459089910906041c5828631091618d46d780410c3213dc28188a51052103c592880d10321da43738a4d118105fe49d8a03120904b60f784d10cc20c5c1b6812d03de24fc33084d1062e2c9440687690656192c13b8c290d6a0d4448382970636041c0bf866108ae09cc13b807d010237944c843178d721af42e886cc83df04b42688b59127104b62688661025a176c3e28b650d6a05fe27f8ddf0bd6301a096c66109a204b43e285d116ca09cc1a88d810102115c03e8de5164226443788107078a2a1c611810f18321ff440187fb100e277c3b5878d0b421b9c5928c531116242449683111baa0ed414b83170d121e641eb895f02fe07bc6664a8789ee2a1a3e2c4d10cc204b46e645f5837e0b1a096c66109a22d6409685db157a13fc5a1835104de2cfc3598b9b0bea01e425b857b0b32115c44484ad1832041c3fe8a070ed623d468e8de0825b115c087807d010213443308abd0bbe0d441b682731bca2c844c886f10906041c582848d025a24a44598883109e24c4482891309d61a2432a829718321ff43fd8807140e1dac3cc86e715e20c6c190844f01060ca43e2412d89ee187c30e8755025a0f0a0e0c59f0382018a2fac45f0be90c5e193838104520c5a6f3c3270de9379600985011bca14fa2fac4ff0ae21acc33d85f49bcb11741cf897a93e3150c27b8da48c8f13fc2a589f08b2f191c2cb4de385ee0a8461f4d9d84f636726f0c913157e24a242cc68510b21a026efc07d01021ab427f8dae9bb337642594ddd8cc233126edc07f07e225ea6ecc433073e264208dc05f07d601dc08d4a3f837a28fa6ebc93b066223d26eac93509d624b25c2cb8d0d0d1fc6280850300f116563f884a9095a0fb408a85951709374e3308c2899032a7c2f941bb89fa06ec2904859972621620d4c4d10cc202041e78d45190206a26e8c4f71b4626f428f8d7712cd373e280850300ed37362ef8c288cd7308c4ef866b12752fee2228bfa879714041e54dcb926624ac2be893e96432c841fb899100be25320efc1df0a7937260ba83829b8f198435e815f132212cc6e2c39f11012f1603e86610d7a057c4c884b3002a14041cf8bc49a8b17746a24bf58d862fd26d9c5010c392ade1538a48835325ec0d48db3156d36061b686bc9af7360444e8d7a914b323c1b8809f1149263e4cc881310321d5c373898f118136d62a38db49b870a9430e49f18bae27c2432c6630baa21926e0c987181a071c03083ba9b7f078417d88a1173107266d1839f1b4902160e480848fdb1fb44144dbd8af6147c6094dbb8bae15e26dcc9cd120936d62e48bb4978f36d44784179978e05e21e5c5dd079614da4c2c76315a110e64c2800c882f10e421e85368393105c0e4426784d6099c29c427184da09c429c4db7925223444718009122536d66d58d689b6710dc2198acc9b63117422f80369b5f369404f897f0a7100de01b80390a753666007800d1b3136b628085031b3136ae478828f120136a648c88fb11d2235c004892e84eb14ec29b82750bc1369e2a581df0a75369629d889d0a6d368e21b84330a6d10ee29c843b0a7536863db853a97c30a3c5f04d9f89f613f403d4d9d842609e21bfc64506fd093612681ca92cf259c28f840d00c529763228a5c993f0a3c5584bb982960e0a4b3c523049a147a457c305177121fe3e38a790f762dd43ad8c9e9097212c43f88af12cd366e423887b1156259a2d9c4190b65366601c80350911365e47c8909051e23e458d88d49af3038417e8d79181120ce1bb88329b2b154c6c243a38bf217bc135828887430e8c1d08cb69b270a3c3ad440f91aa103c47c892d11ce245c306800881bb03742424d918afa23ca6c7c0e9117132de22b8cb7096536365158c78873b1d7c63c839d0afa23c26c5c6c5170d264e4c988fa9b1331cc6aa4d8795d623126c2c30514b1360e4ca809f13d9360604a820c9aff23ec1488d40932312cc4c884ac93270a3c4c94d7d838214826bdc26b041d076e07081da9af3027c1764c7598ea19b24a4c94915810a6e14d86d69aef017c02e85b29aeb01740e2859e958b) (ReplayFast.packedGroup 6 0x314a4e5c8cd13773274592498988c617fc589497b928624b436988d5122e05dc27187c10f7a0b944d682b917a9258e2818dcf0fe201ec5da488991aa239c56b8916814b20a405287ec88eb0d543c28475095914d65ec83cd0a691f8641088250ec61b9c4af8ba1070d0746280839719d505c61d980e50fc2151c3698171118e235c46688cb11922a04226896282e310bc0b8892510ee210c47f891b114e23744868623052e33841da82e50ec61e2c23189cd00a233e461e8c8303a232620b8c44d02ee10bc0b88651098a138c3e087bd05ca26b42318a8119ee0ed447e417190b6223c45f88e9123206a401d84630f521eb44da873f0f1a1c8c37387bf187a05c410d8c9702da2fea1d9c5470da603941d9888912f62616492844d164a204c17281a908c525ee2a386d316ee231c4658623098a0cd2444c8d51212250c49187f582ee131450e8a808767151c07286d30fea115c29a83b310262eec59288bb10ae222c48489430c46338462943b3945a1d8c3c583b31176215c44588d511ce24244a18dd500a2188c14b8707102233e464181d112a2245c4328443187914d62a38bd909fe198c4448dc300710ece1d987630c9610bc1958b250a6a2ddc552880d0c460a5c1cc8863112626b43b4833502a627dc6354963937620824adcbcd121122965df8942913b246c491857d1239219648b83b512591d561ae88fe81cb13dc2a380e5037a00544c340e581ca1d541e689dc8eab219407285e30ea9219607285471a622c1c3fa4811885e27323f5c2671525136e57588d4857f09442e589f081cb151c27b8037054a29fc22d8dc3057e03946d2800b113a099c640857b0b4620040648d670d86136c31a8477058604c405944db8a8e03240aa81cd0c861b4c15284db01a214d43f5862306ba0b5c3b0876313be1dec53d880f1116245c46a883119c1203e195866e8fd7250c1d9c8d718e60eca3dbc623166e20843b182d88a6b242c4848b77118d136e22d80b30906045c26d40e588b6151c27b8a7f054a2b146ba807d01ca0a2429a87b7153e318a15fc54709ee00dc22d85390a7617242e68b9f01ca26543db880106e60afa3dbc2a502262d5215fc4f70a8e147c53f86d3054a2b146ba8a9f07461b143db82bf18a11ede07282a50c6a11cc1dd805f02f60d3c0b446e38c461a5c41082e508d514d6072853503d21b8c310475589ee151c28f85cd0b9632c41cb800f0a7607a43fb80e90dc7059c4f642bf86f213dc61d8a7f037a0afc01b86e300161734378c26719011b8e22d80e518d2120a366c70906ba2614410467f898a23fa33ec8eb197a231a335c66b0dc62502335c92f05ca19ac0d588e90786122c46b80c118b519ae172892f035219ac171898a8cd71824231466181c2033a2f5c1c500c509a613489408bb3186c22c87b705811746478891b0b67113445a44f389e61e622cac4ff0a63152c6df4507945e119a268cda307ed12be30c861b0749106620c84ba86ab18543088b9903c2228210dc27f06aa086a135c431010209ac54f85ee886310c454f85f887d3113449243cb83561f3437780bd0186336a1e1ccf3060a0bec1808d8887430cec1ae8c79181620643ab87630dce0ac468786d0859f1d8c6054181830223aa15dc4f90b3614940e281bd0cfe102c031414992c62aa20a3c149028e0b4a0d4cd33125d068e0e2852082ff15146584157864a310c15d412d8f3229a416841198ba231da05bc66109a204b405b811902fe1ab42e984ff06a22cfc0d1854313ba203c0ab8a4d1312115c577875509060eec0cf848b0a3e15ec651898f10f1068e05b866109a205fc2e986b509fe1ab45028119025a068c668898908ae12b424181a90c6214e20d4c15d1ae204145cd41a389fe1ab43308a4d06de0fc40eb84af10c905fe33084d1016e281408c817f0a8613dc6e884570c3a12a425981a316dd055e27b8543079610ec0ab89871bba1eda0d1c0b7023205fc2a18dd109ee134433084a9096605742d981151a9e018a0bfc0b709a2068c22b89cb035214c405b84d10346115c0d485c90232241433089cb0d7201fc0bf8353052e041c4c88dd907421bc424080d10c6219ac29d8761039a0b3a1cdc54b160d0ba60f28b010c660ba20feccff179507be1a982ce82ff304c0bf41a98cc21af41b7807f178a371a0d1c12d09a206a40f786a90786068a0f7c0b7025a13443308a231b6a07ba08dc00b132225ec005811b07ed06a605b812d09a2198435c86bd0d8617740f74119816e134433086bf0f4e1ae42e989cb016e134433086bf14462d6409681ee816f13440fe81a9025a04641cd851b016e1bc40b186ac8737115c330807f073617641f889e912b6376c08b815d097e12bc28340b7835204640fe893f0c96115c09684d10cc2123c35685d309fe312c1e78351016e293448a86cd0286058c4838b25065616542418297102620340ae848d05ca1d8c3b4881101da0c6c18c811f042615c42c885eb125609bc29c82b908d6073404d886902222fe406241a98cfa1fac59183e900fe115c0d447eb879e19f6268812d0232146c4e588a503fb07f408c84d1194224e20fec4d103fa0464268812d0a36272c41f89388cf7319c10445a78b4e17ca1e1c07f08ae0f3c0d483e91645094627b85410a6d07f603f8457079e06a41f48a8a823304640968661186e)) (q (ReplayFast.packedGroup 6 0x11344164553944a1ae44c0813d89b2002a099c7ad0eba1c8c46b80411162034449e8d8b121602fc64f819f06461a0c3d8813d0266154c31d85c514fe179410181dd1ace32543a645e58416179429c45c58c2e18640598dac87cb23bc1f28b87123d0f9648684cb10ee229c421867f0eaa0a3c48f8d47119603040bb8c4f06460ce419b86830b26168c48e83e50c9a0ed452386e3088a171205fc28f163502e6226832d08c60ec405f80b90ce5175e22e89c884f328245d2423d841a01f46bd41b3836608f46824221927e22644a041e38016078c11085d704f1212620b8da48c5318a449e4833898a296a408c92f098a246a3f7c54b1b0918b649d891f15c6252c19645f1933e14fc03c809e8b9b0384510407b88be117403b407982ce2c4202bc61905460a9402b407780ee01ec03c800a880f101c2bd8593128618b42e5c62f1281101e20384a10a92170427f85f104f6172c4a1890b085e0a5c1958bcf0ef2277c62f83c71249172e2e08549080e17bc27f865b085615ba203c5490b8213fc363865b0b2615c43e3840700c20412203c5490d8e164c27f85c10cb615c42b787c71b46172c0318287080e17ca2e5c05d0209062e408818b10f112860f085490f8d090e2e685cb0015075e4f483f10cc6133c22b84a90266175427f81d7048612841a08d348f8f13fc59547bb85ea30220b2c41702c91ed608285788f5f176c01b81e1128a25fc0b182ed079a26fa3d2c551128a13dc6df86ef85520a9c4cf40d3805a00bc069886e84c71a5413186988d3b13e42cc865b0d02147c20a88488d370dbc005451b864a358c6b44205876a23220ecc2f70585046e1a880398d3a17ec34d40178da61e9404782050065003e2628bd4801b0d14341400b8016003400780170236076405b88a9001a003c0058039012a146c2e487c704a21ed41a7cc190ffa26d45bc42bf8a8a13dc29d423d847a082a08dc11b057e20844ff80950c5e146a15fc0950a361a2c0878d1e8237003c006800b098213143d7845718510256006800b001e005c3e38547001a003c00586ef131a00e404a811b0d8a1b0c3f781d90a7a0d3c6808b3c82e7113458b8a8082370034007800b057e1ed41da8833023622a422686ef131a0034007800b007202546da853b03b22e0427486230c9e2dd431d828f060a1c143dd87a302e5046e006800f00161bbc4c68039012a02dc0ec853d17b214ec6938c350c462e042dc86110c2e0a5c5ba863b02360c9418284c10f761a7c4ed8ab09067003c006800b057e1ed4377803914f220cc3d780b7101e33ac5ba899909d22db2419c00f001a002c15f87b5076a1bbc4c6844d08c61e8c4d68a811b6a076215fc00d001e002c01c82be8ddf36d441982fb117202544ca898914f22dd43dd800d001e002c0608039057e1ed43e386ef0c1a21fa4c4c2fd1b6a20ca4c2c5a315bd0ece1d9897b860208ba4bccd37146234dc1d9893a92bf257c14b89088fd723b43f5848b119222b405b8c4b121a2444581865305ca204c559891716ae244a3f5ca131225104e3f582670b9a104a0b2c47f02ca3692456cd5b1231222626288b488332e4c20c486183ca0292407c22f05ee05c23d2c30305421e94604815902f11fd62a582a1144206646df47e189ee277416fcb1f0a750b6e16f82db0ed6282c1a88ac9064a0a440cf83190566084c05a8cf10a06067201bc945079a07842a284f70876176c5698037054e2a744568d8e8f27229c05b88be89b7136c2608793045e0c0417b85470d86172450286bb0c22323c6d7807d089331b46b3844900c20a223c9c667045e0c0417b83b289b726ec26d45358cbe2c5226dc34f045e0c0c07288d7119a136c05b881311960b945bc88c889b708bc181866717750f96466891b0fea24021a7c22f06020bdc333868b076508be072854717ea2b9c4bd822f13e21b4c4c284c516ee232a117c54701ca2fd457386d30a6a08bc51688a5126e24bc4a188d7123206a440784eb1026206417182e50dce145c62d88bd033e02d462e890a845f14d42a38ae701ca25ec369804108ae130426584c910c224b446a891710ca375449a822f0fc20d3c1f287ad0dce136a1f2c359111622ec32882b918b6118c59b83e50c1a207c4a8876b042e0c621a7c34f122e222c45d865106461e4c4a88217058602d423587a30f5a26b43ea872312ae25e4444890907ba0d5425947e18a8e2fd4573817706b20a3415081711212188c3f089568f270c9c19488d502ee215c45d86f5088a139c52387c113120f92117c8d502ee0d6448b888b10ae22ec26484cb0d1e16f439789510e960f94523846b088a1ea43d6896f0e461b9c44481eb045e0e143bbc3291bcd08be1418233045e145a1f2c72711aa05dc1ac888b10ae22ec328848f016a02e405f811107ca118c69e87ad051a1b9c161832309b50f963c9860d089e320c10c83210ee21f0c27384450dea0f9419387768a6b115c2a3853490c319442a380e512f6132426586d3091e2c941ac832b1026203440b82e5135a1da43e1842516ee218c46688c9076a0ae4231846b166e1834228831b10c20c624f8c943098a248a4c4c2e5057125ee2a380e517ea2b9c4bd89890da626ec46b49898a8e03945fa8ae712f626244e5c2e519b926262a380e517ea2b9c4bd86450da6272c65989889397272c1da88c9193a) (ReplayFast.packedGroup 6 0x1d543098a2516d603fc183863d08da184c50280ff060e18ec2a189991aa506be42c8419035d03fe3aa854b01fe00f203ac4f70aa2361407180750a7627746d38945007a1d540208749042208ac244820100ee18845e1828884030aac3f9861d00fe196413a407581c615446c284f7079a261c0cf81c304020f3c5a28041047a0bec4cc82df00ea2c6c47a4075918e01d446242df81c616e416f865913061afc26c86b907cb0d4426a42df94161de43a989ad085e35544ab85aa840313dc2a883cd130e070c6c281e104020b5435f80e3051310bc26a425b8c4634aa115c2e1134d081e15082a5133e0b7a071c54701c5075646688c3103a23120d7c683171a0a2209bc44d123504ce0d788fe81c71b1431c848b0d8a038c32c81331702203a099c6c501c6196c32e8659040e04cc1f281370c1a08ac226891b121a23743ad88ca835f246c48688dd11de364c4654137886204dc0d7890d11ba23bc21488ca835f1ecc6ad84c5076a118c3e689b503561efc61541338c862e1c4cc842f035e10c40ea86230266232c4678205089a091e2758d3c826710bc0ea813316b608ae22688ee8267188c218822b11de04cc2628be28457188c4cc8325048e08ac2758753135a1042123c707142d06be47d83e9064a06ba09bc5fd04b5038e3628639026e038c584824709160f961038b571afd091e3628639026e091c071868506462c242c9857b040e1a2c2458d5b07ca34fa214c2910eb50f961da86a30fa61d743738d631b0d096e0358132826f04dc22582470f621b140718685170e2d5c2c98b09026216a40c283e907ca1b140718b09048e1ec43428b87026e164c2d48131089606142d940b3816601da0c2c4b1095a10d41fb8501154504de12387b10d8a038c3428b8716ae10bc1b98593186a18e46a38b09133207ac09b81310646047c2bd8207035e0754311818509d229fc1d5800b04561d4c2d082d305a203440e6816908e614ea115c133178e13ac55888ce830b2664307875d030a2f1a0eac9990da906be47d81a91ad626e42314185885e2664383860f0e5a1bf43b6877b0eba1d9c4e0896f0b560b4c168831b063202840a6818504b6075439a87390e4e1cc438c8ca701ae10a4581822b035d16ae33e890a8853145c40d8c3282672fcc47840e3848e16ac3c382070d8a10a40718d4716ae16cc26083e511f60fa40d4813308c50f9636284c507c9149e35b8167168510c640885d081c710a436282470b561e1c103857b08622fa4071860d0c022d5c6d48d3b0fd60a443a140e3848e1b142188be90852149a01ac0e30069149e2d58787040e164c2bd86c516ae1fac69f8d410f66105429386548f67236465788c28cab19543a145278bfa1824293474391de231426283b514362c7232ac1ab0a261f4c3ae851a886310a4362863b08620c1a293c65511e623bc29388ec8cab195447088c309d6252232ac1ab0e86232c46788c90a4f13ac3d94431891618e2214c6c50851105632a8657123910464818a8112390d2618082c2848f1b143408683027e0d24031824719190d26362813f00c210441d18b810691081e362854d0b4610c446f86110c761a04341813f048e018c20a84110a4e081c1d148df886215342d185210d8a18ec103826a886313dc2d186c50a9a10c2135c43104d6148245cc457148519ce470857d11bd0b7e16f853684930d1c339421189ee0c040e1817f042209240e18ce8915b196c52a48a9802a13f46a548a78772149213ecd091b4609f2450c34708c11dc65ed8bd48e93196c6a442898d022ff4341426b84d6091414445eb89ee2cc2249c2890be512461518455854a01da15dc0cb05ea0b0a002c65b0b3228e44ce8005027e0aea064c0c900ed068e2d781a288532e045ab880e85b71534698424d8bd60b02112c7f90ae1084e32d85431a9106d6364863a833b150c4b341998e921dc20afc54903c2229c637815f05e2066463782f10a7203a4121415f914e31bc45488a105f6250417c892f11f6128449b84eb03c215241a8824d0a7614e421d83ab1b5e16e40da815f186a0a4419282db115a084c2148ac90566067c05a8cf1033a089402081b288530f1449b84eb117e223c42d87590ea61d5c3ed876910260c6c18c8af50432085410b8943085224945d58dd8885311542298491092610a418684030ac9084e192829106a2043c38387050eda1d4c18c8ac90566084c0cf80b5033a33c2456c3250522043c22587050ea635aa16dc291021e253416d424d8c2e229c63788a911420bec4a088fb094230643fe824d186a0b6a126c8a9114e31bc45082f90082140c0f08549048614f4126820b050a0dda126c54903960934103806117ee17ca450c1e10a922e6445087849153229c63781e10a920bcc5108bb71143066445048a78a92078428083cd0a7522663aa819a90ff13bc0ea4579852e33244e643f58ae215e420683f4905b2f84384475588b6116403b41df899e134c2398d7b03be002a3a6c07f01020dda371c9590f0919fe5b4800c8bcb113448f45c592262de449445b396ae33946c585b3115a1714311835d0bca2084411882505ca1d5c3b187c30dce20c441a8c1117de138c0bb816f118a0a3c5688a0d02d6295c06b45e595021c2430285e48b6723fc47585b3118d17462e888cc8ce72e4c34145e591de22d446545c5924a))) (q (q (ReplayFast.packedGroup 6 0x10e49e83cd0c4624140878939074e010c5e984f7006e261c0cf81a308ee2a744f68dc0834724f43118905021e24e430085ff147a23d406087ab163506764cf847f153906560b38dae830b0ed455741318fde04c20b0c48b115e03ac00981d70c8e002a098c2ad00ad03362a582fb019903ae22b848b01be209a009c7ef016e004c22b80dd085e0044075827b1a6e2c9440c86e71a162302075c04101d602dc009845701ba152c008820b033e075469b40eb816e004c22b80dd085e266400881cd198e34dc592881310321d8c373867d0c460b4206ec54b05f60d5455b8041019b1f9455082450395005e4bd854b0d922c1a009c54b160e25ec00880b70d9100460088787002e03341a28013037e0c0453682c9054a17b2009c0110f0e04c4066834501ba005c25b865d002606140b08195090612040758dd8832b0d1431b86310cfd061617b82a1156e1fb430e852b161d004e0668013025f1864053c2a3040d004e009816100221e1c066834501ba197452480a701020f3c0f48cb7086e14f2053c0e300e20d1c280801302c200443c38131019a0d1406e80b7002e197459089910392029c5d186350f89004e0b080110f0e04c4066834501ba005c05b865d05ee0a840ca8ab70fda12f409780130e9a26420b0c0110f0e04c4066834501ba005c07180b70cba105426084d3099e002c0b082f703ce2c3c1508ab70fd9058649e8bbd10461f0c271817711a104c600884b5096e1e1c07180b70cba150c27b85af0a3e06ec6d8861d0262105c13a839714a504c66d880b702620e5c1f78274826336c42688077016212ca066c017016e038c02bcd571279005e06680110f0e005c1a280570c3235341a3405780221e1c00b834501c6033432e80dd0eca02dc30e8dc300ae04c41de848b133e120424f84ae8263150c0d140dd8c36117422f81fd037201da00bc01701c602dc3f78428819b02dc071830505fa0c0c21440ad868e14a406e4011815a004400bc2fd0cba115c24587ef01c2251c00b8a590066033c2948cc4815b004432e84570fde02b42a184f703361b4c155898703263702056c0b7002210bc07187ef0916115c20a80ad110622cc49e89131252241447180a5076a13ac31189cf140e26d43b5879901e22bc428a844f00320ca418d812308d502b60718930814b0a5c482401181c606740088a310602152c05680b70cba03340c2801300ae0294217845f1b8601040ef89d30912041c05385330692083c191827b127a234448281770482236c1c24011815a197407180cd026206140ce80b70026015c052845f0022105411d86351052058409789d3098210d41fb840d0d0e0c8c49e8bbd104a1b9c57588d0847702dc07181c9927a23444828623090613043b840ad8cba038c0668185033a02dc0098057014a117c20a80d1015a274c260893d177a20843b183991209029622f801300220bdc0e480a5015a152c23a89b2839302dc4f6899516f628d20cec0cd08be038c32e819d047612a40e484cf07ca2142144c2fb19e5072607180b705110676066845f002619740ce83f7086a10cc4e980ad091106762068b84830b033422f865d09ee33146e1861d016212c44e981850f2a017c0ce4131819a1974098854309ee210431d8cc500ea0c1a098c0e3016e033432e88590736117c3408685049e35640b08dc3032a0dd4260857b082a10bc274893d122624a45c48abe819b033409881c9002a0d1c2a180710326261a0e4c543068e197403b8db1047612a41e688488263038c066865d03922e4c343813117e10d1e280850300ed0726066865d16a6072403b845d1b6507260668b530a0601c2066c0e3016e03340e483eb00ee140c32e85310d0e2e3402b8070819b197429886810c66038c2a1854b0d0e02dc2378955068e0fac06680570f8a01c2298c0e30cba02dc20681c90a96150c2d88b93049e1a143198b6908df038c05b806d0c02354a0e4c1c91b8a258c268446d879a22020e4c4370bc234b403e87f1039110c631186cc882b105405b8c34885324f448286231a710e8605c87550c360bf41d081db00650e86245845b05fa198207fc28f074100f63aa803d08de33ca05cc0b901fe23d220ccd8d119503fe07f80b908ae112c49e891f11122342199cbeb156502e607f875508ae1164225861702fa038c05c833311aa27c445a433381c605f405c89cb040a1534039898681732c3444d886b1072231447788ed11f623e42628b1d0f821efc17289df066602e2208c363106d08165608463040a2332004c8d50012245a16fc61b0c2e14c2004c8f911ce0024496428b923e194c498423d90260826592893a8367119423180c1074e081468c88cc826723544848d2f11f1048619d8ab310260b943ab86e11a5503fe3aa861b0c2603fc2a98c3702422af4005813303ca0822099c61301fe154c61b812103661b0c35f845708b6116430b83070266150c4ec898708de3682090c45b08b2185c23c84d90d4e0482099c133081e19243568c130cd208ae40982e50b8906ce30980ff0aa61afc36180410eaa186c30b854b007a07746df81b308f22af4145820b033e24ec0eac98f164903fe3aa861701fe1aa41008b5103a908065b583cf1599075607f86a90402115c35f86c3060e276420781330c9627ac409875711ea1cf40ea42018c2e18c4237853681ff) (ReplayFast.packedGroup 6 0x2afc0d581ad034a21143768ac3080611ac1ed80c10035096e60c89e10685091e087836882930cec1e340dd8fea0372057c095015e052429040af89fe02ba11dc18f038d08ae248861c841f1b0c5c3420b9a1235ca0fbc1a503ee3192104c42704b21bfa0a5c4cb0296138a103c3b5077d07f6095846a83ef1814304860d13a907be28085031a2501de01a80770165078e35f86590d6d04ee00e813a82af0a440ab41df98861c020edc68b0739075e311882c83ab188c56e41d1802a07420b8c97b02e1074e3118be28397188c20841c9852207ba0dfc2a703b506ee15082ba837325ec40741b785421eea089c5d30a69025e153809680ef044c03b40e781ce01da063c0c700ed02c60588076815302a403b4097855201da03cc09700ed01561508055187e0b8202ac2a100aa01e417580e91792002a03fc8e718aa245a03cc36f013d015603f81a300aa01e40db80e700ee367c1e48b630cb22f0c4ee8251127230643fe89df041106de03f80791721068e15080790f760384047836f06da0b845c840798c3601e4074847b0c26068c5e186bc83471d541b68732833b043c16b4181815a23420b0c17711a904e61a9890e822b24ec4688d17121e247a04ac0950b3a115c33184f9017e0fcc31383cd135e0b746dd40bf8cc613e445c888508a902be3318cc5197201da04ac0b70b3235bc2bd819d02c2025449f88f711a60cc414889b0812b058405b85991a6e15ec05b8161017e1d7c40982e50af602dc2cc8161012a01b42ff84f90a8602bc331845708c62adc60740af815e02fc2b1818100da204c17281ba817f235c0dc88fa815f250c5e08623121102562bd8599016e058427c859d0a86068c6b786630b36191c04a8115036e115c45c84d3051a189c25984ad130e01dc4df856d0272067c0578adb02d207341a880bf128624246cb862313ad02fe33488130eae06fc0e488d7017e23ea0e4c66910261d8c17281bb05a106fe47582b7118d06ee2ff825a837303040e94161833a164449c81610cc6167427c854301d6068c6d7809504e2099c6dd81e307e637020d1c66307e217543da843a82c306742c881611271067605b85990af6067447d805311f1067605b85990c4a067444a81a31a6e0be43d741a39286043c6b78ccf121230643fd89ad0b421a5c4e685b9039a187a0cec57b0f95045e08b807682f318342324165859e21a209dc497092a048c1c68960819f091c49840ad815a02dc48f80cf0a8604ec49d8649045627aa09dc0cf0a96238c2a18929091602b448980430d7e299c625899911ea24c469187fe819f02b424580cf02071afc31c40cf9b0a1b4c47a8043120a0a3c49d80ad016e247c324833b02b6067c06788e3035624a406f8986819f010c48286d311ea0a3c056848b09fe13dc3f78639082a24a447186bf0356040c49d40ad927a033c02189050916244c09d86d30a8602b44948165076a05cc48f8c590cba01c400880851b860de44cf880882cb04ec24586c914cd056e51982b0827724f401b87ef1a5104c63a4801081bf00541e687e0819f010c482848b0c2e115c22c87ef123e033c18188f5051e037c21489a10a8623d435f89871276067c32481038eea2aca06fc8f511c6112c48289290356037c4898131076a312c3e684eb1261037e49e8913076a115c0b9891e819f1fbc3aa845708b6186c309844b0c2e010c24589d90c7a244c49483b5019e037c23e81030a7e063c0cb81310bb20b1409d837b051624c4275815b006e07344828b710af1056e49889290d7e24ec60987108263244c1da88e308ae247c22588f5085206ac5bc86bf0f9a0b9449d860317a1040e06889050b722f0c6498931127a00dc5b88b73020320843b18b5e819f244c24589d912520ed43f780330c7e115c48f845b0c26010c48280cf0202040c065815b090e14b40988d110d7a05cc49e41318c3605e201bc10f127224f43118905006e010e17e80e10086186c03cca750ea9010e17e848b1836251c1e7807902ce010c30c8d7880f312f40ce40438916251c1e78c1b02ce35e44bf82a7055217c201bc05711a2244c49e8623120a043c49c87f511c600ec17b803700f205dc040807d03ce09dc6c18a4101a2039c0cf80f7068e1c745a28a07008501e649e8623120a043c49c87f511c62344489803b006e17fc0bb837701d226540f2875500f20f3467880b501eb03e4613871c8087244c2fe898b125100de48988d1127a188c482810f127217fc01b804301ea0bdc15087f513da2bfc25e8c1f11c6034423880e903ca0d1c01d800b0fda18744ee85431a3634c41d381f702ee0b0c07b80b519821c7207ac93d021e24e401b891311a2188c48286010bfe23d405c81b9018204c427b89dd0a86238c580853b007630340f383a708ce1eb4391875d01ea2ac40688489134e1d246eb4043806e24f43118905021e24e402180b90372120424284f70a860592021ca31147a284417b82a10a8612f417487ec806f24f43118905021e24e40d18037147a14bc57f403783462344021893d021e24e447a80b9018206e42a180368373043c49c893d017223d431189050bfe03746db403791ea188c482810f127218042fd84f7006e2684606851f156e15ec33a8baf1275068e49e83cd0c46241408789390bfe11dc54e89ed133e23d425e8ad3026218dc2998dc11b6d)) (q (ReplayFast.packedGroup 6 0x330c6cd81ab06dd0d261a482cd859a22ea1a4c355082a032c44d804700d20124033804500ca212c1388303867614646b0427180d2019c0328049008a15ec13884f708810b3607188b28197032c45b82c19166038c26d88ba83f722dc181822f1165032e023804900ca019c03480450196366c1aa81fb11760d344258c190b2e1ff44028807064626d450086e7058202d4043808901f2224c53d82f5113e0cb41bb40cb869a02d4043808909ee0d2460c8805116628042cf80f90196224a0fdc34d016a011c034804900ce011403283551096022c043808906ca366c2758c1910062014403873f14021b9c0fd80f911260dec16082f5113e29ec166835d0f26194c51d437b864635821b2c4f7016a021c044862f100620143c68a0101f2224c065846106ca14921bbc35d0f250d36163832306990d961d38ab486c3067c1b743559166022c1b288b7010e0d541b0436586ca22ec1bb84db11650de6183873a86ef0d9445d889b0116022419d8389060e1de21bac591030613fc2e08b9b0ae610245708bd886df30644d48c5686d313fc13ec5990a3e31fc32d877d04f90d9645980e3116e0d54045808706c33064401873f03f607343e3435586aa22dc2a388b286ab0d240f5808b010e189460c88030e7e1e340fd81cd0aaa13fc043808d0b820d9429f434d983227f46b043498a8222ca1a3c073080d016602c84e28173172c039c0b9078601ca05cc347091602e21a3c8fb037224f205cc073055a02e41a380dd12150d1e69788d6868b221c42989528687197c27c85c30ae1065620b819486630e9c60c88030f1a2ad2183c9df164d0bf61c78bde85d70cac4b542e98aa23612134c07304d10b262608c6084bf0a844b64249898e357a0f1c4ef053a1c120dac7550c39058e60e873a80e7058c02181b503c6250c2a184f701be1b4c4c3807311f5078e47481b5035233d449789431232058c45f885b111e010c0f1892507d22c345bc893d05ca0ecc40988fb19fa32241e541e3810a23ec593866b102506d6071893c831735bc1988c7482c7235c49e818b11d205dc48c803b02c61c7407c80c1055623ea0c5c93d01c6250c48581b91325058e0718b471285055e23183a705c103d627b8cb0819f148c0c78c0c814b14dc1e784830d7a058c6d740938206196435f87a703c6149c512847302ad009e05280270b7210540c0893d019e24ec04988f514562aca049c02701ea0a8417b8181014a24f40bb85b9019e24ec05b891f122611345928813102e0b943e1846308ca171427383d1016a317467d819f0126238a07ac027014a24f420a85b91262033c49d80f50301047608380b281eb241414b8d17065622f43bc89df0ed6332c33740cf8cb21afc3d381e30a4e18e40678d3106e209cc239853c819f078c1a880ad09a90296052893b0022247c3458037030213143b840a5814a23d449880cf120a060414780c10cce1a2c01b8dd7188a0ba41b1875714ed033e0c0868b014a23d40608667006e16e46948dd70bb6304c009862c814b24c42dc80a5019e13dc5a281cd120a1a2c64d80371b720a5c0c5832b0ec629da067c92912260ed449884eb0cce304c1838510814b009c17b86670d1606d2013c02705d600442f24027804e03d406780a511ea0a5c30585431252244c1da84150302241417b86e5064604743bc8aea823b281c4da85070a2903d6013868b006d033e2a18929082a244c1da80ce814b150c2a580ad1b6d009e48982fd014a0bac2dc893d03c61e9c09c86bf0cb20bf4293834304560b24280861904be1d542a18011049204742a583510982247c07a801d016a2e8c059802701a20c8c44188b3030224c4471803b02ee113407b871f180503d62a5818111c600ec0bb844d01e908ae1e684790a5208aa1a1c2eb127a150c35f8659002206ba17ec5b9127a0bac35f86590f4e31dc09c42eb85fa0bac2a189291262304c48982e70a8624ec609830792de20543af43058ed21f2217ec9310a86304c4898929123e13ac0c242eb816e24f206fc54301bd0ba61988c9e85bb2c9440c86e705b90b9e1da8a9685c3150c5a042dd927a15740c0408589fe22e424880a707e60f3404284ae81bb1e9406e42d7981a148c28f818f0bc62d120ecc2a103b10b3e13b834c8593323c1b8809f0bbe14fa15bc8d911ba1cf446142a5921a23b439e88c884cf030446541db8a9628a20d6c361177104f650a866c8273135c09e41378cce0b246e58a95056e256c09b88a50c4606e415281db1066227209bca950cce0b246e58547016e1b0c44e813704ce29940d68667056e04e44ad42c98cce0adc57b895a85772b3407382e70a0214fa15bca950cce2d346e582ab026e099a0e5c24302af027c29e41378cce072c339833105222a5420a82b7113a0f1c0ad8813101a007c11b81ab03421d5c3c0892710f622ac2c182bb059204dc0ab83e3092a024440842c98396199c15b889d05220cc41e388130eae146a15dc54715290ade0e58291055a199c05b88a500da188c4ad8c7d008606b20e5c6670396004c44e41cb83961cf40d641cb952a199c24580430c82256c36181cb11490aae17b822e826f2a542ff82a5026d0aa606080f4854b02dc0dc801300d90a2e14c84f284eb0be407086e30dde1e12138c5850afa366a133cd9111e106b6467857d1199006e1da860912e6) (ReplayFast.packedGroup 6 0x3660bb8c2101b203e216dc6c305b50c3e04085cf09250c3610c81f8848b2a0458c86d080bb01742d382450b3d0b5e27b82d68607172454342f386da1a6a16cca7f048627ec00542c18df604e20aac4fb09fa031a03bc6150c2601dc0aa429b8cd20c7c2c2858301490a260ba816f0e4a029213ac3391b91048609080a480f7034c052402b805601ea022c0450689006e015804500350826022802b041104ee0158045027509c6022877684cf01140158996847b00ac0228cd2845f01142c64023808a00ac011422d808a00ac3f341f98056011418641f5805601143974109808a00ac08441df805601144d541dd805625a200cc02b008a00620edc02b190507260158844837f00ac63841b3808a00ac0ef419d8056011457d418b805601145f2416380561b6a001c02b0005056601586d8828300ac56c4127808a00ac601412580561b5a090c02b12c9045e015804512a103f601580450e05034e022802b0dfd033e01580450dbd032e01580450df102fe02286dc809f011402740af808a1bda054c0450de902960228ac2814700ac0228aac81271b9c6c3408b924624b422688650f9901be022802b0ed6043c14b89570e420d8c1cc824706d6109c5f2806f014602843a3879904820c841168c2480631e7402c402f889a2ce2016ca7f153d00ae04988870056022c431402b815e02a443380a5111e024c443802f005a200c3fd878d0b4221cc015887b0a8a09d4437835d033900ae0158031190d02be0498c19110d02a60498887183207ac054886b014a223c0498c47110d02a6052888f0ca202a4437880514021fec4d68093110e043c1ac8699098a13040f5887708ae02bc04780e1036e0bd40f284891722056401983cd018e03f2057c02b005a02ba054c02f0ff61684052888f005a0b62052c873014a219c05b8877089a024c443802f0056306451b87fd033e26d4441846316f20e9c093887a814b02a405b88770126221c052886b089a043c55c886304ea30644ae80d28153152444140a5816e21dc226802b006221cc4db83a7076a2cec43d4093805600b401880a510f621cc0548863076a024c1eb40a98152122c67180a9078221ac052887b10ce058c3a240a9817e02a4245863510c6032c5fa88828197222c447888309b6363443540a9911600b444186c309b6223c43586450152219c144886f0c4627d2054c0a510f6136c435802f00560de439440a5814a02a417b886b0086218c015802d18421c7444180e3060e222a054c0a9111602fe0718882815321bc05f88770c9202a4435802f005a2acc4098763039102fe437802f005a02dc44780cb017e1eda065c5430262222c43780b7111e188c43580d3060e1d8205fc5430b7211b422b80e5017e009a057cc2110c50296052886b0153039444140a58a86029443b80b7111e115c52c886309ee030414880a910de02bc008818b111502a6017802b005a188c57240a58a86113452c8863005e00ac05280a90f121e444da87411606118c43583a716762a44433819f03f102a622688730a8600ac01883d7074e220c0c18a9101c608bc20a819f1116048443540a590e630042a184f7005600c43d280a507ae0e9c44182e1045e178c0678a86814b150c52c8863005600b4049c7910e463082046c65f0d6e1ad46038138811700ac01689f281130be40df4087808a19245d2866d092a125c11c83ff024a162a03dc299053501a624b830f0d31019e03d81170165019632586571245012648f80e31241011e27f86470a96174c0ed853903ba13fc2e985370cbe02dc049846d0eaa04e45cf86ad140a02946688159091606d466b84b90266192c14680a9065623d411e834b028231d417281b3089a099a022c08d008a22ec32280cb112e021c45b854b0112011c14489b3113e226c1ae833b0279011e45d808d0d16021c45b80cb112e122c44980171b1a226a022c08d0196225c04388b7011601a4033806500920224022804706b201d46cd88a3076a2ad44488386811b032c44b8087116e152c45f8793011a22ec35f8ce5160e224c0fa889a811b1e4c3248089011a139c3df89df13d507ee0878b82810f021c16041298c2e04a43aa408783f6021c317808b0112201c3738271070d021e44980cb112e021c044862f100a280454180f6859b0bcc3d742a98c9a1a62138c351036d07d60438089089a0aa2065c06900ce01940248045008e0d5442580cb051a07d444d82cd116e105445980e311760cec1818d6104e21dec0cf8bb0859b07d40fdc89b1832201c37383251ac107d60fa81fb01960a84160c89f011602241a98855070d07d616088b71126032c248861b143e1f0c50080870112023407b80d1079a122426084e08197032c19888b681970d54023804900ca019c034804503ea366c065819f008e01a40248067008a01944258c570e76281c56a82cc83eb22cc19888b70196067c072889b0692039444d8543114613dc0458087011207d40e68b450a760f141a6842509161f04449871f0ced0d36072889b01c622ec2a184f7010e023431c85e30a3e0cec1d38d610ef61e2c1ea434981c60de445d433186c2032e02380690092019c022806506aa212c065889b069a22ec1a4833111550d260d5877f144e315a198c8b30a822a441a48331116d0d36065889b069222dc459804700d20124033804500ca)))) (q (q (q (ReplayFast.packedGroup 6 0x111426e82710705037e1478c2e812b0f7c24a4093900a1f0c3fd89ad029502461ae816480ab140c28080c70f89004e04c82d2800f001c02a86670026065405b811480ab004c05685470121001e021801300aa021c16580b7000e009202acde30272015417985dd0125015617b82a1010e27b457f805510c1024e179807d84020f3c3aa806985761222024c5d316161ab41008754806f2c740c04007856e0a94195844d164a204c40b881905ca1c7c3e186e7006e293c23183b10492130c1d480ab118a001c5068d4304cd00de32480371916271a01bc2910c9211340a4833b116a0ccc409880d02b6230c46480bd05ca1e040d381a1076204ec2314013812a0124039803705ba199c6b785470086004c27b807d09821fdc4c3819f13d60cac00380931031004e01b80430092004c2ff86671ade27ac40982e508ca081403482b911e101f601b82dd0a8e02540248073002617fc3338d6f09ee0b6453f807d01d229f406f83a708c60b9440989ea81bf13dc2a382d7181a112454e85b90235025601b808785be010c06e4049806e0aac16e401385ba00dc3338087009206e403687a50025021e03986671ade11342628087135a1e0434c869512e2125424b83130e0a15840ef4087901a2c9203cc9ad007101a647680c1119100de03c803700f201cc31185ff00d2012409981b911d62c9c40982e51a563654075407980d201cc3338d6f00f206e4036833513d60cac1ac8813101a20641bf8d950eae1da437381b3118101e60998069009201e427b854300e6199c01380871b7a29741b18904810f04cc034804900f2009c2a18073074e021c0368a6b1b0a204c40682e5135a11ac4ab86b1118d021e0398087098204cc034804900f2009c2a186671ba235bc07a88a901be1f841dd8a53079e0fec2558d030016094c31484cb0992034c410881f05ca277c527875f0cda0c7c14d82391095021e0398cb3105501e627b809480d304cc3338d6f089a01a42a184f714f901a6099806900e6131422686671ade150c27b80870d2a16e44ee853918f6063c03c857b02ad01e603984c50cce35bc13186950d3211345d28279102620342108781092e053c08b87210b7201cc262844d107a23f42368463120a077c03c83a9037215840a08c9111d5021e099854300e611343118463074e24140dc8d2b1b2a122c16b89a080d301cc262844d0a12199c6b787a305ca1e0440984950ebe19b40348623107a241404381b90ab23482099c0730cce35bc0998049026a10bc40c89df0dce072c0b98901052e22f422b81971199072e21780730cce35bc47e8297117a115c46481978916273a0b9c073026604d440b87c3101a1da440982e5085e05cc3338d6f05720ed405d8b3712e2118c235860d08a20cac18d8319024609740bdc1110e4e045a099c17300e6199c6b784c519ee05ec5bc82e5102604ca0bdca8111f904ce03986671ade2a04099890482e7207c4ef8134826706e409941358cce35bc4f54133956623aa07fc19707e9025604a80ff17660b82090c353121e00240718297089a244c03a8929076a05cc03986bf073623d469183d881cb04d40bd40cd8faa1c142b28567053a0f8c1ef82150241022e2dc8a61004d005e40f878310420b942328123092d002600b80430116072c0998049089a005c0728041054600242ca82a70199022e04588e7002e083c1d0804301ba005a107c01701161fd4473408b802e039449681eb0116067c2da82a105ee0b1405a80e51baa072c0998049089a005c432892d0556304c55d408b81ca375404581338396039400b80130546010c207401385f6004c16a84a10d91005e107848b01ca24b448b8909002e239c46a8d9305b5005e11881cb002e04ca118c48b041f083c174823111cd0ba616d81eb0396250c484862310bd0b6e47c82a3839606e449d420f839625e2105c1f50149039649d80e50416235447c81cb195e250a105c93b01ca082c2a681cb1286122c0218a1312120b5c1d380eb02e60122075c04301be153427b8a7f01ca03ac21c8dc0841724ec6ca80e50f4a04ca101c26d1609072e49d81958d86151c2e48bf514260654101861112fa2bf426c84730395080e53f85390826359c1018448832b1b0c2e48a1313ca1aec239857482e30a8c5ff413d8b4a353a07fc0950cc6082a07ac5431ba213dc07a8ac5167635dc24883b9097e2d4a06cc0bd01860482055c03b043602ac06c40fd85f2036c17640ab8e2a03f2012c91f027a237405588ef004a246c07189230356001a055c0e309b6248a024c625009201cc49180ab11fe04f446e80ff11de05c448f40ab8156248c02188cb16ee01ca09ec13d0fde232a09ec13d11de25ec48f413d8182009448d8625121a316c09e8049124504f63d682e50eba204c48f8c79067601cc64f820f11fd0096012813d00e61b0c48f413d8d1602ac5868923027a23740ca891f06b2039447782db008623fa16dc62310ea059434b8211839a16e454341658c4605920cac0ab11962ddc491413d8d1604f447782e9008206e42a88210827b15446c280ab0832248a055c625009100963128049004a30c446580731246363447784db123d00960128415123e038c49180ab119605dc195866d027a204c1a982e511fe223416d88ee815702ac48f402589f2197c2a18b5d032a009207cc54106e9) (ReplayFast.packedGroup 6 0x2c48383730275016e003893f065600dc0658359098a00240d988f680af001c592893e808f001c48a89cb000e17fc15c846312560e9c2a081828087001c02185c1122a0cac3368813102e0b943e182b909be24ac21f859104ca03e2021c037066a032a020c1390eaa1cdc35e4037800e023401b80b7004a010449f892b122a2c9440982e516f1010605b802516c202dc012892d069e245a01ec3b514dd00de32f85c3007a1af46b2803700b630e201ec5c3006e04e41368a86806f16441a1400980120192008c0cf0fd1002605b8d6e800f00f4020848b000e00242a181030209001e0038115002203d2004c00918961afc0824009816e00dc0088009020901060088007022a00dc1a984d4807b004401e87ef006e015a01ec047020a02dc01b801100ea002635f8659035d001e0438043006e004400388f50522354a003c011000e002401b854302620094226818111ea348c0608291189900de0718104804f02dc0124011820a004401e854b01c6009c1098036807b16e4071802709fe196c045846d0a720f3c248807101fe06d2008c10501c600f403a854309ee1b4c13e80a70022009445488990cb201cc26280410bfe188c08a8d310cf219d40ec82e1016a0e9c042882117290216172846680830094262877111a100f608280e3015a01040c0803706020e6c2a5803d01ba1afc08a842f00e60a5c090865103aa00940e680110c8e083201bc10501c624a448983b511c6021401280370b8902160428010806f060401d884f0f521eb44da878d0e461b9c3df8c3d02da086c01b8443022e02ac1a980ea820b001c00440558c32015207ac56300e5032e03989408133140407382f0804b009404c88ee804b03d40658923004a10541c886c1123d03d65f380248197192c01240af84ea03b40bb88b115d20e1c068833704b231840ce817d0ea9004e04e8012804b0094490809911de032c49180af06b2043c4218c190ffa1fec4028807012626d43b589ad0b421f0c3738b3717aa16e407a8147119601bc47f82a105ea023c0a4817502a2017c03083fb020a055c1c08323064e0b0c052815503ea1acc48e415786b207741be8727015208a41f3415185ea0a8442e81bb049905261c1838709ce0c8c193832904120b0c05280b5080211aa0a3c359108605dc575838709ce0c9c1948209185a029207ac0251242043c0578c190ff626b45ea8b37100e1b9c40287c301261ff41ac8843123603d40bb8aeb070e0c9c1948209014a0edc1af83be81eb02bc0128921021e30643fd89ad17aa13041ac8b370b42024c3fe809911de232c03788ff0542038404785cd05ea03ce0f288290eaa278c063406f821e27dc14b806f0002062a057c0af1246032e01282eb124102be492809911de02bc48d80cb10ba0fec19180251242043c421814911fe18bc14b83530ffa1fec403876b0b421b9c5af831906360e0c1c0822901420a2206ac61909220af445340cb924a2cbc48f40af828e009449080af1196306440386e7100a1f0c3fd85a102ee0264477810f01e60a8447f835317062d7c1c3825701aa2c74273841d019503ce0128921015e232c60c88070dce05dc49280f306460e0c1a9815081e724940ab8025124202bc4658c19100a28040bb809911de03d40cf82c7016a03cc0688b3908960b2459441458c12143454240f5804a248460c87fd140e312448640af815e009449081651832201c37387fb0b421ff43b58a07124a210c0a8810f052e0d4c5af838307020c6c18c80f502ea0284114814515e20a220b2c925013223bc0b380251242043c60c87fd02ca1824305850a82cf15ec1fd85871246247c42e8aec82cb02bc012892118321ff440386e702ca1144306876b013223bc42181670706073c144831a82cf0d440db835311fd0596012892118321ff4492810f0f32052414b88fe829f08f453740af804a248431787fd136a281c04c80af12460c8c4928329029e2f74304890d157e055e2bd8aed123d053e01289210c5e1ff404c80ed10862dfc0a74151829223fa0a7c9b5140e118c235860908a2031438680bf046a08e428b40af81da009449088430c5e0cf419f87fd136a277c3348587015e1c2c5bf846302972e7423540cb899a032c3dc41498582051c5ac891e828f00944908a5113be2c94491413b852e0cac5c18bcf063207346ce4135821e33b2099c33b02ca0a3c0c3411b84ee059c21e800a81eb1bac14c82d081330c940128921021e02644928be706b22cb459b8bd502361ff4505876b036503be19282910ef61de43ab876b05660c64188825d02a2026c091817a8133247c04c84c10275026648f832505220094490810f028e04cc47f835302361ff43fd880701ea282c2d086e715920acc5c18b5f02d60e040f881ed013203bc09a4133804a24840998b491245051e012892118321ff440383070dce248c565813311fd04ee01289211832009449083250522043c3fe87fb100e282c18389ad0b421b9c56482b312462f541ab8925023223fc1a98b8316be05ac1c08cbb03da07c404c813581ae0a0c3a7871682331b0432c8119027204ce41f897505e5046e0128c19124103363298799053e0332046c5c30cbe1b0441d808d0d6d045648280e3000e2422046c0b70b26170c293808d0016141454d81b081eb201c37387fb0b420d6c0a3838281d7)) (q (ReplayFast.packedGroup 6 0x1f6c3cb8ace82ab1d5c054817d03e606940ed411d8eae193427585bd0d1e1c1c2788451023904c60328195011a1934053876d0fb2055418c8131065e082a0aac065011a029c10b8219022e076c05480c3065e3132098c3210ad6041c1ee80ae823b029c08b8045015206940f9410180fe0234069c0cb06b213140ca84c909960304260864d09d614245258109019e021c0698491079a1224068811d0b72040434b411d879a0e2c04384eb110205542a481cd03d202b42bc8253031a114402240d3810e06545258359014e1874280810b023e122406381030166041c0ec8b9f04a6045c069807b04e21d2c1208d3d0eda1dac0ed87630ef201446ae410b832a18742808a4b188234940f781dd026207040d9885d0bea018a084c2a103cd01e6046857f0b02142407f8085019201fc08481f900ca01e45db8a210a9207843a680e9059e10e40aa80e680f3032c1ac82a1014e03cc02d8079031e065430e8a4b0a02039c3268b1d0f821efc3de82e50ed626b42f480390bfe156c2328321016a047203ccb1d0f7e1ef40858078841f06c40d3800a81e70a8417a81b7041e023c0708b8b01e507e608480cb03f20d64114864d0ea61da41928318846b1d4c11441f981960d642ad8109019607e4114cb5b103a016c04480ac83f301e43a9419980b6060604480ad19aa01c20bec0c305ca1d5c234850f03e5042606580cf010e19342c0857f09d6042410c81d300020d8c053844d0e42207c411876b0f860c8414484e28213021c1b1817d0b7616f42ad81d3014e114422781c9024a02940848329030105f632680a713f21a7c0e48823014a1f0c41a407f811a0a44032829d02420a7c300828d019613ac053817d00fe066441187c303ce07e402a81950c3907e658e805a83cf13040ca861d14960646280819083330d643268bd5166e0d9c4fb84c10b7a01140ca838b0c3a292c0c8c05501ce047a03fc6010c1a131403f417d8c02183405380c1031e01fe5ea807f103d05be3b9832080f705d40b7807a821b0c64190827102f9042e3c184c50c9a16ec2de855909320434085807a82fb043408b40f785220d6432680f7103e003c01c85ff0ab6156418c8199092903de148876b0f060c6418880a30432114c0fc40c98a12023407f80850b921b0432c80c909821ad2064c6c10cb215ec06486b70d6a1b0409c8191087e01c426f8a4505710326013844d0d8219642c0857f09d6029c2bd81190d6e05441b8807f03221efc60a407f8ca61e0c03f83e3092901fe3c18799151e0a740fc404184420a8411480410c22184c32c82c100fa2edc0be81b70d42032407f8137125a3064473891711aa0584401880500761e3450080f701a20bc424481cd078a01fc28783d6819301f45db857b01920c0c2a080db03ce35d454f8492819301f416080c881b71774128842d01b501f617985dd058201f2100c6c113c901a65228b1c808308841508041046228941794041846a1aa4034804081b704ec2a08d75061d01061b682f3079e080402040698d521aac1798617079e01a202ac5030a020a8417a80db0f0a015211ac221054208c61608c370d7a2af433d800a80ff01fc46a42298442012615080488083010429f422191da08842bd802700ca30643fe89b513be2e9447c88f50b462de4478422180ca23d411084c116b208a2110c0650de6019426f843f044208a65a688f8844323d432c8b590d8227940c8813884271f5c3c1860d0c16181c2b48315093503363fe80cd0ff5015627b8054841f023c13981b680ef079403b40958ca60252106c48f0cc907c624784ba83db123c1fc4025895200920eec4ad0049076668180248397127c01241c1896e00920ddc4a5004906e62538024836b128c01241b3896a00920d8c4d3004906be1f88024834f133c01241a187e600920cbc3ed0049065622b8024831f197401241878cc6009203bc3cd00ed02060408412830303741fe4017889a005a03fc07f00e505fe2be871082fb0b04352417b81ba2c4a0b9c54f03810256226809480930b0402440d9803a036207ec09701f905b600f826682cf008411e416581ba2cda0aec65b19b105562808c0482a31964293408985f202220a4c9c5014d051e01b8346827713dc0bf411b872e20ba044c0e101121d540f0878505de186404b83cd180a046c24440af8966009204cc6190a06079c04c4007800e02ba098c007061504860038d14823f001c6304045800e011208ac007197d041600382208207001c13740ff800e372a07ac0070a39038e003849c81bb001c54440cf800e32a2064c0070d5d03060038a8c816f001c55340ad800e2392053c00710a5026e00386ca811b001c499408b800e0c22043c007120d0216003893880eb001c3634073800e24fa038c0071229019e003848c80cb001c47b405b800e234a02bc0071255011e00385548087001c49f8037008e010c2dc82208087001c00480370d8e24fc02180470196131401284570cc6132c26484c110a6015c409880d10320b943ab87630ed21b9c11083590656016c0338107096612b403283ed02ba05f4031811f00e2045c12c838080e31c9c0ed811101361192033c00708ae0c6c18e860d1a2a0a7c14e825d08c6354402283af1255019600380cb06b2115c331893f001227a425985d7095a0fb4248815d00c603240338a5f01ce) (ReplayFast.packedGroup 6 0x3040208111811201b2020c4eb10620102060c4eb0c5e201c37388050f861ff44da8a0700fe010203dc195031e026c060807b120503062de81f509d606540c7809b0c5e1ff44028807140e26d43e186e700de20f4020407b983201be3fe87fb135a16841cc806f01a203b408f40418f362bc404180a5008201ec2238383076a07f2041c5810106144a04dca4b0542064430e40478cb606cc0604005800a0212010c8b5033100365eb8d42800b043c006809b008e001454c869c803f166432d85710ade1fe45d98cb4803b008400e801f171e20e203fc1491071011e596810f127a2cdc00685b918321ff44da80470b8a244c0ca807f0af604f40e3407f840e24a2023cc19100e1b9c40287c30ff61684401878d0ffa16e4494884f001a13fc0878557127a199c64d890500fe0734130853f078a244c1e9841f008e111400881cf099620d4117407f993636e2023ca070b7224a44278abf037a180c4da8a07021e108c55f80130c12182c0df8735008d0036006808480c7033c07a8b72801b30643fd89ad00fe105404d893d06b2043c4e88699031e0654260815503660704031846102220034036407f927a1054087884f126224a40c081e90afe160460c87fd0ff626d43b589ad166e01fc080855b014a09c418c831d024605e20f4c931183224a427587fd140e37820f3c6e9014907862268d4283bb26b42d0816504220b42030c65b068203dc030895483b30eb405641d5940e26d43cc8b4b131507462488a3f1131071e04b8d0c838b11345ee40f78cb60d0407b404785a21e64096887f03d6011a0dec9291226043c5d6860d0079004600885be835f2b2447d4127824e089209cc6590d822d642e48549144a04e41428d6682c7058c27a41a380d60b0403e80970d7a0f344268488833730643fd89ad001d061e22184c309c906061ac893c82fb009c0f68c8f186d05de31787fb135a043c007416f854201aa0b6c60d0626125a0aac18f0d021a14127802503ba25dc12a413d830e0684282856e8263140c5a7412789ee2cd206dc4ff0baa036a07bc56f032e018a06dc1af0add030e27b8a7e8183065c0124015802a14041e68755074902ce27b854105b1017609f8541187604f4125403f80ae153c09885210c2e186427d80b2805b038c5938c4d02b6204c06180bd05ca32b40b640038006015c27b802d019615ec01f80850a8230ec18185c904a201742168a9e80bb01742f981ff0475024632c806b80fa08c2020c07b09cd00fe0018057005a032c2bd82ad0082021401ac13b09ee150461d83030b9206f40f480db0de100b600180570af600fc0328035005a06f461d8084806b000c01f806500ae00d42bd82a109220214027c4f70a82074428f402d810a000c016808d0af6015c01a868b009e150427b807504d5013e02b84f70af6150428f83a7014e199c0608899031e113423187a305ca1e043388095009e08e41ac8126807f000c02b803f0a82021201fc035007e000c016808d010a1a2c035819500ae033c04885ff0bfa02b427b864d014e0b6407481b10fee12241e2807106b20c9462680c3017a03dc0278b2702b6279c40b816d0abe0ea41ca40f780ae15ec1fd83bb0a3d00fe046800300ae00b401a868b00d6033c04884c5007e02543c187bf182201c2048c2ad09ee089c11982370b0a08e403980851986150416c81c701d22a741a88a0e807f029c04684c5007d00d601a8084807f0c9407b40358006015c2bd813b00ca151427b808d006a055401f80870a7207340ff8091198601ca0aac27b00ae04ec032868b0b72046c06780f516e620943738b9682370d6407ecb5b0112016a01ac57b0006015c09d80650a8a13dc046864d0d1600b40aa85b90486046c2fc8075198604c428f819f02de07844a28397012e00d407e82f115e6016a0b7c0570af604ec032868b019e03d45b988210eae2b1a08dc0570b72151427b868b0a3e046c4a2808701ea07540e682be82ab151427b85f30a3e046c128413189fa2df2088c4f70a8a35f2016c1110262180403680850006015c01681110262016c0bb860d0af605540de81c509ee150428f83a702de01d41d18463087e28620b7c60d051a0304034c06908c50306060889882ab000c02b857b18750446088800300ae15ec09d4131824204441568040820b063c0aa402d800600b4039813101961804146860700ae02340be8105044e02140c0819b0f4626b40b7869883370214306857b031b118c1d385ea83030a341a880f5174e03840db82f10476330a0bec60d051a000c02b8403080a118c4da87bf09be05be06084c502ab06540cd410581960414300860d014e163c02787df02ea01fc410882505ca1b9c232812b070504161ac80ca805b04c4001857b0cce021403a860100ae04142dc84f70a8200b42f741318222048417a81a2809f013c3f1858e823b111c26f411185220192080c64d16e616f41b389f7022d03fe032864d014e1a5c4fb807f0b7a01ec40580a4819317fc0c080ce80ff19341b381f50d2d01e602d811f01a222c2001c509011a0324065864d010a03fc2c0857f09d6029c03f80790982030426284cb09920404032835902621d5c08e8155022e085c00187070452033a001c4eb08a2113c001804f017e1e5c3958acf022205bc3ee4003889e1144275832f03e60c640d2876f0006))) (q (q (ReplayFast.packedGroup 6 0xc8c01c403f8002033c01f8006808b0014000800f0a820da2007c0cf000e001400085930cb6195c02780cb00ae021c262800f089a074c022881e809f033c01f8047925e113401e8918807f155c262803e808b1e0c27480b7134a125201fc64f18321fec22680258126077a003c001000a0094003803f032a22b201fc4f90b26196c04b813d0342171c2bb8d0901f631fc01cc5e7133900ae2e08a86804b0004002802500ae001c01c8065064a01c414884a103b200aa01cc005000200e4003c007019e001400085930cb6170427f85710ade10ac0368549075604c42f98287044500e62c9865b0b8213fc12f856f037206d432d895500be011c30b8060804b00140008025021e00ae2c9865b0b8213fc250856f00da065c12f81b512a900960128001000a051c0038268804b001c60c88070dce1fec2d089ad0002155c21786511332043c0b28367045a2eb412c8b9711d5005e306841b0055001e00280010b26196c2e084ff01b6057409e8571032e124442e89550382072c0dd80f7043e08fc10e8373058e002c0638d1301ca05a2000c007002e001400080cb089a1314046864d014e168c2f583a708c60d643d189ad0ed21e040078039012a028c30085bd0b76043200bc00500020114003808d0196193400280010b46142406780f5010e0094410881f0eae1d8c3b58121002e0194036832506221b3c15882b3020e03440cf80b5007d005e00b8000804b001c043808d019619340008005004a1c22003c007000a00042d1844d0c5e1ff44da818c802330640ee87fa800f013c0038937021e337c481862f0ff626b42d0841502ca27dc1b38297175a0042012c4c1032a168c2a085eb020a030c4de8024800f001c027c005000201160ca81050166025c0d880e913c5001e022862f0ffa282c00280010b46330c2a0819f000e06ba022c64d000a00042d185410bd630643fd89ad032a041406189bd004a13040bd40259986064c27b818f0b46009405781c1036602c40b9804e802f00142d18541000f04ec097810480030004003844d019613140468057022a011400b802100ca22d4064805a8043032c262802100b602240794021889a040c034401780ae011422680cb098a005c0108064802f113406584c50c9a015c1568bd51042207c411801705ca1c1c3c187c317ba2de42328495163a0262022c44d019613140e98086800f000408a808d0006019c2ff8007008a014603280cb06b203f4036404580ca18342ff80cb00ae029c07a804505522084411882505c60b943ab87c30dce00340b580710206304428b80a5034a0722022c08701ea114430685ff0896015c06584c10992132c02880ed020601140d285170f9226b42d0818b00c50116228844f0bfe029c0ed80450e26040406b88210ec6037a028c079023e1c6c06885a115a1001e00080670bfe015c08a808d0006032c003805117aa2084171809c80a3021c07a818f0896292c30685ff0196193402b80a7000a130402a8761103e018c08085b903b6086402880ad0a9211b4248810b023e0bfc06381030136305c0cf83230a2e0c1418c409d82062a5a04dc491018e0b12033c00100ae045404680030196027406e800700ca01543bc806701122aac056406780ca32f402d405580ae281c05c4007832a063c02b809b000e0a84525861d034e06c42808055013e039c02d89c3015a01c4081806705ce12143e883c50f1e321204ec0010006023404e80cb00ae2f5441082e3017102760c7800100ae023400180cb0982065404e80dd0d22026c03282290eb225bc05c409d8002015c08a808d0196027403280bf06b21f3c11a40bf80ca032c32680f5010e0a3c3cc87050ef2207c3d1875302d62f7407f409d80020654260818f019602343268057022a029c002809d0136207c07a812102021c1438387a30eda2f740698271042a0c6205cc2e700e102760c780cb011a193408480cf02421e62000c0010172000449787fd136a02745bc891880f7281c03d86e9136a13ac08781f701d5027600080bf11f620143e1809d106a1ff449780050182031449787fd136a2ccc48c40c1900a1f0c41a88030f1a1ff44da8a0710b60302062ca07125e24dc275810f18ca1e6414b82951216057c06288e8817f027400082ad100a1f0c41a87fd136a281c497893709d6216c5788111123206a455f8581017e1c340a58a6e822320143e18b1c81d707243cc829502ce119c157894e813b1054260818f0002001404e815f032a026c13440c58dd206ac0b3894e813b1ff4000892f126e13ac087890b01e20272060c01b123102760ca890b0982201c37387fb0b42200c3c6885b021e10bc5af80d102a6122408f83c501da24641e980d701d61c4a04cc4df013a0f8422380c50e1e1e82020c8050f861ff44da8b790239001e0ca818f0542026c30e8099041d000609a84c5099613040878041124e030431787fb135a2cdc31788070dce201450088f1108e132c26484c1021e1a4c2de8007119a044431787fd136a23c4505800d100e1b9c3fd85a1108e043c4808dab02d6062c000819c8183249c3268195031e026c1ac89010c5e1fec0378d068083043c0208af880f72bc40f3404189961324260868d0d2601ec31788070dce010400888f304b22e5a020c62f100e1b9c40287c30ffa26d450386930996132408785bd03ea) (ReplayFast.packedGroup 6 0x61c06880ab05e2050c5c84005969a007c5a68005003a043c003802b007a0a5c0084007801200145a6854109ee007408782cd18321fec4d68b370b7227ec2a0802f01861122002cb4d003a0d64020810f003a30643fd89ad100e1b9c401873f0ffa26d450380170066001c4b8887d032a0014015800f006200fc0808af1010602a2007c009021e25c459b8557094200e400a827f17da086c1c0819f00420c8c17a8750800f113400b810f098a306459680250ffa27442758783000e00d2006c009036e023c0f2809f018e33c2004c009010a003400488f4801b2d2400f8009801200342e482510a82003c01480e304420a44023819f09ee31ea007c009001a17241288541044230643fe8a0b09ee2b240cf8c7a801b0034067810f0196019401486010bfe01c408d8b27015a204c01682e50761003600780cb00ca00a40048509164e204c40c87570dce00340288086801f003c0cd8022801f01b4007802380920072007cb4d004607ac0074049969223ea003c00702d900b6003802c8003000410640438002010a023c00702b50116000816080830004432403f8002375201ec001199d00e6003822c806f00044af4035800e1e62019c00110ad00c60008934805f000403a402b80022422014c00100e5008e00088f88043000446a401f800224ea00ec0011285006e00089168033001c18c4017800224b200ac00111cd003e000800710ae043c1ac8291064a2cb459b8bd513ee03bc5cb800f07060964104874b0506012c026816b194a055a006c35d02650026004800d0109003e00381ac801300244788001002d0026007800d001223d2007c001127600360008007001a01cc032805701c6010c046829118ea056c011817e801b0004006892d169223c2006c019001200040038c1910061e343fe8a0b136a281c0878857122e219400681f700360c5c5ee80150c1613b443680d8801330643fe89b51416277c149800f140e0074004400f8c16003a00cc001000e043c11088f9107223ec476862f00a60ed401e87fd0ff6201404981370b12161c4b586090c1a114422789b5135a16843e1868908d602ec09580a90032045c46c8247094223aa00bcb49125900260038c190ffa043c0fb8008801f182427784ed17ba003a00ac00703a900260038c190ffa277c6448a0704b621c405281c917520a540b3801512e5001e0008008800b19443fd89ad19de255c1b184c100dd00060038001000a009c00b8b2f130a04fc5c681f0802f0214003800109ee007c00b8b2e803f000432c80130002009c002822118321ff44da844d08c60e9c0108905005e02f460c87fd100a1f0c3fd85a1021e007c4984021800e13dc00280010cb216642e981271969007e1478249136a2c0c4cd844d0ca618ac14581410e26035c3674017930a168c02e40078002001c32c8085002600040038037011a015c0028221010e0a3c09c8325015a1ffc03840138346186c03540078002001c08c8c190ffa26d40094015855e2a12009c5c5004d001e0028001000e009c22680370442009c32b892918321ff408780130f320a3c48240138c1630643fe8a0b136a043c0e2886d18ca13b4007c0d9028a0ad2003c001004e195c0008027089a001408782210cb2001c36082010b922d6409c8afd02a22664045809f006630643fe89b50f32339c239847f13de0812003cc190ffa26d40f08007125230643fe844d021e1e6450589b509de13b40e2886d01b200ba003cc190ffa01fc6d5828f00f6240a002c0010cb205bc0028001000e003c0424007800a000400380370109001e00280570002009c0018115030a01c2002c0050542024400040058002001432c80070b3213e42e98113027615c41018029073e2ecc0e84007800a29cc003400f8b4600d2003c001004e113432c846308ca0e9c05a80071132124400a817d0b5a102c06a8686800f05c44508a3e800b00040028049000200142ab810f004e001c42389010b6e18bc2268657052e1ff43fd802f0f3226d42d0801308c6273417e818902c5001e0028001004e113401e803712250016000865902de043c0008659004e001420a80070b6e240422682970c5e1ff43fd87990b4207ec2e48b59039a04b41158ce6800f00040028027000e113401e8910800f0004013844d007a194c27586c1021e196460c87fd0ff620144da8799000e078c3e181c508c6298c14f8581075e053c0a081750061001e013844d136a298c32984eb021e1e6414f8463075e0a74092879f04260f840e2803d100a01043e184c100b21ad40ba85b9019900164948001004e0ab4087884f12622414317844d09d6194c01787fd100a00f44da828b01e21e643e181c508c6005c1d7879f02b201643868d6c800300140008007001e008400f802b00ae330c25087f901f100ae03280cb098a113445a805b005617f4064402b894201b2010c00f054200140008593004222b42a0812900550086003801f0042003a00fc007089a001400085930c5e1ff44da8463074e17ac003801f008d0096262844d0c9e00943fd401f82ee001a007c007008a003c05380cb010e01942628a810c9e113414788b50862075c40f824503121e0c24a8a8f072602840a681590e2e035a007c0450002003c27c8007000a00fc48588fb089a18bc3fe89b51416118c1d38cb50306067c2a786e1003e)) (q (ReplayFast.packedGroup 3 0x26b404680170a8213dc065802f001e02043aa800b0b72018c0068001000d002e00b8541005e13dc04080c3153e2a1c12885f7089207fc63d4007802e1504061802f09ee0204005800f0eaa03a4003811e802f004c0028043011a015c081817e802b00140534013800a00a2004c4910011003e4548008801b2d9c00440018002083a003c0e113c60032002cb4d003e2d34002800f000e043c18181cd0c5e1fec2d08036802300242e4854104a213dc0e18c7a801f2d3400d8c190ffa00144da801716f2009a003cc19100a201c50087c30dce006c01382c100fa004c3098009176e00540db802100760a8416580451842) (ReplayFast.packedGroup 2 0x400280848003001400980150002005c2e48251004e11341818043000621e440c86e7101a1da440982e5011a15042368071001e004400483b1015a22644d1832d074e0ea405a832b0bd6200403b808702420d4c5018281061a0062000c013000a010c0018879101a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h29 h32 h42 h44 h46 h48 h52 h56 h58 h64 h100 h106 h107 h112 h115 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u96 := (R u32 Z1587 32)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,Z979,(R u6 Z1918 6),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z313 71),Z3970,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u32 Z1174 32),(R (R u107 Z2217 107) u123 123),(R Z3205 u122 122)⟩,⟨⟨Z577,Z4070,Z577,Z577⟩,Z1416,(R u121 (R u115 Z2528 115) 121),Z3384⟩,⟨(R u1 Z798 1),(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2760,Z3620⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3883,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1043,(R u7 Z1974 7),(R u57 Z3003 57)⟩,⟨⟨(R u1 Z379 1),Z3986,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 Z1246 121),Z2305,Z3239⟩,⟨⟨(R u6 Z635 6),Z4137,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u29 Z1454 29),(R Z2589 u122 122),Z3437⟩,⟨Z847,(R u65 Z1682 65),Z2788,Z3696⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z3916 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u70 Z1091 70),(R u48 Z2013 48),(R Z3103 u123 123)⟩,⟨⟨(R u42 Z437 42),Z4014,(R u42 Z437 42),(R u42 Z437 42)⟩,(R Z1317 u122 122),Z2382,Z3292⟩,⟨⟨Z682,Z4166,Z682,Z682⟩,Z1499,(R u115 Z2674 115),Z3515⟩,⟨Z884,(R Z1744 u106 106),(R u115 Z2833 115),Z3760⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3942,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1129 7),(R u42 Z2126 42),(R u121 Z3143 121)⟩,⟨⟨(R u107 Z510 107),Z4043,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1356,(R u48 (R (R Z2457 u44 44) u46 46) 48),Z3331⟩,⟨(R u71 Z727 71),(R u32 Z1544 32),Z2712,Z3574⟩,⟨(R u115 Z933 115),Z1866,Z2856,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,Z998,(R u70 Z1938 70),(R u57 Z2926 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3974,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1210 u96 96),(R (R u107 Z2222 107) u123 123),(R Z3210 u122 122)⟩,⟨⟨(R u29 Z583 29),Z4075,(R u29 Z583 29),(R u29 Z583 29)⟩,(R Z1423 u96 96),Z2541,Z3390⟩,⟨(R u1 Z808 1),(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2771,Z3653⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3898,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1060 6),Z1979,(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z402 65),Z3998,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1258 121),Z2323,Z3246⟩,⟨⟨(R u6 Z647 6),(R Z4149 u56 56),(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 (R u29 Z1484 29) 32),(R u115 Z2623 115),Z3445⟩,⟨Z858,(R u42 Z1695 42),Z2793,Z3712⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3926,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1099 70),(R (R Z2059 u100 100) u112 112),(R u57 Z3111 57)⟩,⟨⟨Z453,(R Z4020 u100 100),Z453,Z453⟩,(R Z1321 u122 122),(R u48 Z2390 48),(R (R Z3314 u96 96) u112 112)⟩,⟨(R u7 Z694 7),(R (R Z1528 u93 93) u96 96),(R u115 Z2680 115),Z3534⟩,⟨Z894,(R u107 Z1783 107),(R u115 Z2837 115),Z3775⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3946,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1144 71),(R (R (R u42 Z2142 42) u46 46) u58 58),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u107 Z519 107),Z4047,(R u107 Z519 107),(R u107 Z519 107)⟩,(R Z1370 u123 123),Z2488,Z3339⟩,⟨Z735,Z1552,Z2725,Z3589⟩,⟨Z945,Z1880,Z2894,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1003,(R u70 Z1946 70),(R u121 Z2939 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3978,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 (R u29 Z1223 29) 57),Z2289,Z3230⟩,⟨⟨(R Z602 u5 5),(R Z4108 u100 100),(R Z602 u5 5),(R Z602 u5 5)⟩,(R u29 Z1434 29),(R (R Z2562 u52 52) u58 58),Z3422⟩,⟨(R u65 Z824 65),(R u1 Z1650 1),Z2780,Z3660⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3903,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1071 6),(R u71 Z1994 71),Z3095⟩,⟨⟨(R u65 Z411 65),Z4006,(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R Z1291 u28 28) u58 58),Z2327,Z3253⟩,⟨⟨(R u70 Z667 70),(R Z4158 u56 56),(R u70 Z667 70),(R u70 Z667 70)⟩,(R u29 Z1488 29),(R u115 Z2632 115),Z3489⟩,⟨Z868,(R u42 Z1704 42),Z2802,Z3735⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3932 u56 56),(R u70 Z271 70),(R u70 Z271 70)⟩,Z1105,(R u57 (R u42 Z2074 42) 57),(R u57 (R u29 Z3118 29) 57)⟩,⟨⟨Z474,(R Z4028 u56 56),Z474,Z474⟩,(R Z1344 u28 28),(R u107 Z2420 107),Z3318⟩,⟨(R u7 Z701 7),Z1534,Z2688,Z3550⟩,⟨Z903,Z1812,Z2841,Z3782⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3950,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1152 71),(R u107 Z2200 107),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z532,Z4056,Z532,Z532⟩,(R Z1374 u123 123),(R u57 Z2505 57),Z3355⟩,⟨(R u32 Z751 32),(R (R Z1581 u93 93) u96 96),Z2748,Z3595⟩,⟨Z957,Z1892,Z2907,Z3837⟩⟩⟩,⟨⟨⟨⟨Z35,Z3879,Z35,Z35⟩,(R u29 Z1022 29),(R u70 Z1951 70),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z370 1),Z3982,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1231 57),(R Z2300 u46 46),(R Z3234 u64 64)⟩,⟨⟨Z619,(R Z4112 u100 100),Z619,Z619⟩,(R u29 Z1450 29),(R (R Z2567 u52 52) u58 58),Z3428⟩,⟨(R u65 Z835 65),(R u65 Z1673 65),Z2784,Z3682⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3907,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1077 6),(R u71 Z2002 71),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u42 Z425 42),Z4010,(R u42 Z425 42),(R u42 Z425 42)⟩,(R (R Z1295 u28 28) u58 58),(R (R Z2376 u106 106) u112 112),(R Z3260 u123 123)⟩,⟨⟨(R u70 Z674 70),(R Z4162 u56 56),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1493 32),(R (R u115 Z2642 115) u123 123),Z3505⟩,⟨Z876,Z1725,Z2806,Z3754⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3936,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1120 7),(R u121 (R u107 Z2104 107) 121),(R u121 Z3132 121)⟩,⟨⟨(R Z500 u43 43),Z4032,(R Z500 u43 43),(R Z500 u43 43)⟩,Z1348,(R u107 Z2427 107),Z3323⟩,⟨(R u71 Z720 71),(R u32 (R u29 Z1538 29) 32),Z2703,Z3568⟩,⟨(R Z924 u51 51),(R (R Z1824 u44 44) u52 52),Z2846,Z3805⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3962,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1158,(R u107 Z2207 107),Z3188⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4061,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1409,(R u121 Z2519 121),Z3376⟩,⟨(R (R Z789 u96 96) u112 112),(R Z1586 u93 93),Z2752,Z3615⟩,⟨(R (R Z975 u28 28) u52 52),(R Z1902 u69 69),Z2911,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3862,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z982,(R u6 Z1921 6),(R u57 Z2923 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3971 u56 56),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1186 u56 56),(R (R u107 Z2219 107) u123 123),(R Z3206 u122 122)⟩,⟨⟨Z578,Z4072,Z578,Z578⟩,Z1417,(R u121 (R u115 Z2529 115) 121),Z3385⟩,⟨(R u1 Z802 1),(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2761,Z3629⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3885,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R Z1051 u69 69) u93 93),(R u7 Z1976 7),(R u57 Z3012 57)⟩,⟨⟨(R u1 Z383 1),(R Z3991 u100 100),(R u1 Z383 1),(R u1 Z383 1)⟩,(R u121 Z1251 121),Z2307,Z3240⟩,⟨⟨(R u6 Z638 6),Z4138,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1481,(R Z2591 u122 122),Z3439⟩,⟨Z849,(R u65 Z1685 65),Z2790,Z3707⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3921,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u70 Z1093 70),(R u48 Z2016 48),Z3105⟩,⟨⟨(R u42 Z440 42),Z4015,(R u42 Z440 42),(R u42 Z440 42)⟩,(R Z1318 u122 122),(R u48 Z2384 48),Z3295⟩,⟨⟨Z686,Z4167,Z686,Z686⟩,Z1500,(R u115 Z2675 115),Z3521⟩,⟨Z886,(R (R Z1745 u100 100) u106 106),Z2834,Z3762⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3943,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1130 7),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),(R u121 Z3148 121)⟩,⟨⟨Z512,(R Z4044 u56 56),Z512,Z512⟩,Z1360,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3333⟩,⟨(R u71 Z729 71),(R u29 Z1547 29),Z2713,Z3575⟩,⟨(R u115 Z937 115),Z1869,Z2887,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1000,(R u70 Z1940 70),(R u57 Z2927 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3975,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1213 u96 96),(R u107 Z2259 107),Z3211⟩,⟨⟨(R u29 Z590 29),Z4076,(R u29 Z590 29),(R u29 Z590 29)⟩,(R Z1426 u96 96),Z2547,Z3415⟩,⟨(R u1 Z811 1),Z1640,(R Z2776 u56 56),Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3900,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1063 6),(R u71 Z1988 71),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z403 65),Z4001,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1263 u93 93),Z2324,Z3247⟩,⟨⟨(R u6 Z650 6),Z4150,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 (R u29 Z1485 29) 32),(R u115 Z2624 115),Z3446⟩,⟨Z860,Z1696,Z2794,Z3713⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3929,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1100 70),Z2064,(R u57 (R u29 Z3112 29) 57)⟩,⟨⟨Z459,Z4023,Z459,Z459⟩,Z1322,(R u48 Z2392 48),(R (R Z3315 u96 96) u112 112)⟩,⟨(R u7 Z695 7),(R (R Z1529 u93 93) u96 96),(R u115 Z2682 115),Z3545⟩,⟨Z896,(R u115 Z1784 115),(R u115 Z2838 115),Z3776⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3947,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u71 Z1146 71),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z521,Z4048,Z521,Z521⟩,(R Z1371 u123 123),(R u57 Z2493 57),Z3341⟩,⟨Z739,Z1553,Z2726,Z3591⟩,⟨Z951,Z1883,Z2896,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1004,(R u70 Z1947 70),(R u121 Z2940 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3979,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1225 57),Z2294,Z3231⟩,⟨⟨Z607,(R (R Z4109 u56 56) u100 100),Z607,Z607⟩,(R u29 Z1440 29),(R (R Z2563 u52 52) u58 58),Z3424⟩,⟨(R u65 Z826 65),(R u1 Z1659 1),Z2781,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3904,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1073 6),(R u71 Z1997 71),Z3096⟩,⟨⟨Z417,(R Z4007 u56 56),Z417,Z417⟩,(R (R Z1292 u28 28) u58 58),Z2328,Z3257⟩,⟨⟨(R u70 Z668 70),Z4159,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u29 Z1490 29),(R u115 Z2636 115),Z3498⟩,⟨Z872,Z1705,Z2803,Z3737⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3933,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1110,(R u57 Z2081 57),(R u57 Z3122 57)⟩,⟨⟨Z477,Z4029,Z477,Z477⟩,(R Z1345 u28 28),(R u107 Z2421 107),Z3319⟩,⟨(R u7 Z704 7),(R u32 (R u29 Z1535 29) 32),Z2691,Z3563⟩,⟨Z919,(R (R Z1820 u44 44) u52 52),(R u115 Z2843 115),Z3783⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3955 u100 100),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1153 71),(R u107 Z2201 107),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4058,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1403,(R u57 Z2506 57),Z3372⟩,⟨(R u48 Z752 48),(R (R Z1582 u93 93) u96 96),Z2749,Z3596⟩,⟨Z963,Z1895,Z2908,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3880,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1027 u5 5),(R u7 Z1962 7),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z373 1),Z3983,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1232 57),(R Z2301 u46 46),(R Z3235 u64 64)⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z4133,(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,(R u29 Z1451 29),Z2570,Z3432⟩,⟨(R u65 Z837 65),(R u65 Z1675 65),Z2785,Z3689⟩⟩,⟨⟨⟨Z161,Z3908,Z161,Z161⟩,Z1079,(R u71 Z2003 71),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u42 Z428 42),Z4011,(R u42 Z428 42),(R u42 Z428 42)⟩,Z1296,(R (R Z2377 u106 106) u112 112),(R Z3262 u123 123)⟩,⟨⟨(R u70 Z676 70),(R Z4163 u56 56),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1494 32),(R (R u115 Z2644 115) u123 123),Z3509⟩,⟨Z878,(R (R Z1741 u100 100) u106 106),Z2820,Z3756⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3937,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1122 7),(R u121 (R u107 Z2106 107) 121),(R u121 Z3136 121)⟩,⟨⟨Z503,Z4033,Z503,Z503⟩,Z1349,(R Z2432 u112 112),Z3325⟩,⟨(R u71 Z721 71),(R u32 Z1540 32),Z2704,Z3569⟩,⟨Z926,(R (R Z1825 u44 44) u52 52),Z2847,Z3806⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3965,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1163,(R u107 Z2209 107),Z3198⟩,⟨⟨Z556,Z4062,Z556,Z556⟩,Z1410,(R u121 Z2522 121),Z3378⟩,⟨(R (R Z791 u96 96) u112 112),(R u32 Z1595 32),Z2753,Z3616⟩,⟨(R (R Z976 u28 28) u52 52),Z1905,(R u57 Z2919 57),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,Z987,(R u6 Z1924 6),(R u57 Z2924 57)⟩,⟨⟨Z315,(R Z3972 u56 56),Z315,Z315⟩,Z1196,(R (R u107 Z2220 107) u123 123),(R Z3207 u122 122)⟩,⟨⟨Z579,(R Z4073 u56 56),Z579,Z579⟩,Z1421,(R u121 Z2531 121),Z3386⟩,⟨(R u1 Z804 1),(R (R u32 Z1611 32) u64 64),Z2762,Z3647⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3886,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R Z1054 u69 69) u93 93),(R u7 Z1977 7),Z3052⟩,⟨⟨(R u65 Z396 65),(R Z3992 u100 100),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1252 121),Z2311,Z3241⟩,⟨⟨(R u6 Z641 6),Z4139,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 (R u29 Z1482 29) 32),(R Z2592 u122 122),Z3441⟩,⟨Z854,Z1687,Z2791,Z3708⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3922,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1095 70),(R u48 Z2022 48),(R u57 Z3106 57)⟩,⟨⟨Z442,Z4016,Z442,Z442⟩,(R Z1319 u122 122),(R u48 Z2385 48),Z3301⟩,⟨(R u7 Z688 7),Z1525,(R u115 Z2677 115),Z3522⟩,⟨Z889,Z1746,Z2835,Z3763⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3944,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1139 71),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),(R Z3155 u93 93)⟩,⟨⟨(R u107 Z513 107),Z4045,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1362,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3335⟩,⟨(R u71 Z730 71),(R u29 Z1549 29),Z2721,Z3577⟩,⟨(R u115 Z939 115),(R Z1874 u5 5),Z2889,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1001,(R u70 Z1941 70),(R u57 Z2928 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3976,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1216,(R (R (R Z2275 u100 100) u106 106) u112 112),Z3225⟩,⟨⟨(R u29 Z596 29),(R Z4104 u100 100),(R u29 Z596 29),(R u29 Z596 29)⟩,(R Z1427 u96 96),Z2551,Z3417⟩,⟨Z814,(R u1 Z1647 1),(R Z2777 u56 56),Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3901,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1065 6),(R u71 Z1991 71),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58)⟩,⟨⟨(R u65 Z405 65),Z4002,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1269,Z2325,Z3251⟩,⟨⟨(R u70 Z661 70),Z4151,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u29 Z1486 29),(R u115 Z2626 115),Z3483⟩,⟨Z863,(R u42 Z1698 42),Z2796,Z3715⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3930,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1102 70),(R u57 (R u42 Z2070 42) 57),(R u57 Z3116 57)⟩,⟨⟨(R Z469 u106 106),Z4025,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1333,(R Z2408 u43 43),(R (R Z3316 u96 96) u112 112)⟩,⟨(R u7 Z697 7),(R (R Z1530 u93 93) u96 96),Z2684,Z3547⟩,⟨Z898,(R u115 (R u107 Z1786 107) 115),(R u115 Z2839 115),Z3778⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3948,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1148 71),(R u107 Z2197 107),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z527,(R Z4051 u100 100),Z527,Z527⟩,(R Z1372 u123 123),(R u57 Z2496 57),Z3351⟩,⟨(R u48 Z746 48),Z1578,Z2729,Z3593⟩,⟨Z952,Z1886,Z2903,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3877,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u29 Z1013 29),(R u70 Z1949 70),(R u121 Z2941 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3980,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1226 57),(R Z2297 u46 46),(R Z3232 u64 64)⟩,⟨⟨Z610,(R Z4110 u100 100),Z610,Z610⟩,(R u29 Z1445 29),(R (R Z2565 u52 52) u58 58),Z3425⟩,⟨(R u65 Z828 65),Z1661,Z2782,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3905,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1074 6),(R u71 Z1999 71),Z3097⟩,⟨⟨Z421,(R Z4008 u56 56),Z421,Z421⟩,(R (R Z1293 u28 28) u58 58),Z2363,(R Z3258 u123 123)⟩,⟨⟨(R u70 Z670 70),Z4160,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u29 Z1491 29),(R u115 Z2639 115),Z3500⟩,⟨Z873,(R u42 Z1707 42),Z2804,Z3739⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3934,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1113 7),(R u57 Z2083 57),(R u57 (R u29 Z3123 29) 57)⟩,⟨⟨Z480,Z4030,Z480,Z480⟩,(R Z1346 u28 28),Z2422,Z3320⟩,⟨(R u71 Z714 71),(R u32 (R u29 Z1536 29) 32),(R Z2699 u100 100),Z3564⟩,⟨(R Z921 u51 51),(R Z1821 u44 44),(R u115 Z2844 115),Z3801⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3956 u100 100),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1155 71),(R u107 Z2203 107),Z3186⟩,⟨⟨(R (R Z551 u28 28) u44 44),(R Z4059 u56 56),(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1404,(R Z2511 u51 51),Z3373⟩,⟨(R u48 (R u32 Z755 32) 48),(R (R Z1583 u93 93) u96 96),Z2750,Z3613⟩,⟨(R Z972 u28 28),(R Z1900 u69 69),Z2909,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3881,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1034,(R u7 Z1967 7),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u1 Z376 1),Z3984,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 (R u29 Z1234 29) 57),Z2303,(R Z3236 u64 64)⟩,⟨⟨(R (R Z630 u69 69) u93 93),Z4135,(R (R Z630 u69 69) u93 93),(R (R Z630 u69 69) u93 93)⟩,(R u29 Z1452 29),Z2583,Z3433⟩,⟨Z840,(R u65 Z1676 65),Z2786,Z3690⟩⟩,⟨⟨⟨Z162,Z3909,Z162,Z162⟩,(R u70 Z1086 70),(R u71 Z2004 71),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u42 Z431 42),Z4012,(R u42 Z431 42),(R u42 Z431 42)⟩,Z1300,(R (R Z2378 u106 106) u112 112),(R Z3263 u123 123)⟩,⟨⟨(R u70 Z677 70),(R Z4164 u56 56),(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1496 32),(R (R u115 Z2645 115) u123 123),Z3510⟩,⟨Z880,(R Z1742 u100 100),Z2821,Z3758⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3938,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1126 7),(R u121 Z2107 121),(R u121 Z3137 121)⟩,⟨⟨(R u107 Z504 107),Z4039,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1350,(R u48 Z2444 48),Z3327⟩,⟨(R u71 Z723 71),(R u32 Z1541 32),Z2706,Z3570⟩,⟨(R u115 Z928 115),Z1852,(R u115 Z2849 115),Z3809⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3966,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1164,(R u107 Z2211 107),Z3200⟩,⟨⟨Z574,(R Z4065 u100 100),Z574,Z574⟩,Z1411,(R u121 Z2523 121),Z3380⟩,⟨Z792,(R u32 Z1601 32),Z2758,Z3618⟩,⟨(R (R Z977 u28 28) u52 52),(R u6 Z1909 6),(R u57 Z2920 57),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R u65 Z22 65),(R u65 Z22 65)⟩,Z988,(R u70 Z1935 70),(R u57 Z2925 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3973,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1202,(R (R u107 Z2221 107) u123 123),(R Z3209 u122 122)⟩,⟨⟨Z580,Z4074,Z580,Z580⟩,(R Z1422 u96 96),(R u121 Z2532 121),Z3388⟩,⟨(R u1 Z806 1),(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2770,Z3652⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3897,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1057,(R u7 Z1978 7),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z399 65),Z3997,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1257 121),Z2313,Z3245⟩,⟨⟨(R u6 Z644 6),Z4148,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 (R u29 Z1483 29) 32),(R Z2593 u122 122),Z3443⟩,⟨Z856,Z1693,Z2792,Z3710⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3925,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1097 70),(R Z2034 u56 56),(R u57 Z3110 57)⟩,⟨⟨Z450,Z4017,Z450,Z450⟩,(R Z1320 u122 122),(R u48 Z2386 48),(R (R Z3313 u96 96) u112 112)⟩,⟨(R u7 Z691 7),Z1526,(R u115 Z2678 115),Z3524⟩,⟨Z892,(R (R Z1772 u43 43) u51 51),Z2836,Z3773⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3945,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1142 71),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3158⟩,⟨⟨(R u107 Z516 107),Z4046,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1365,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3337⟩,⟨(R u71 Z732 71),(R u29 Z1550 29),Z2722,Z3579⟩,⟨(R u115 Z942 115),(R Z1875 u5 5),Z2890,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1002,(R u70 Z1944 70),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3977,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1220 57),Z2276,Z3228⟩,⟨⟨(R u29 Z599 29),(R Z4106 u100 100),(R u29 Z599 29),(R u29 Z599 29)⟩,(R u29 Z1431 29),Z2560,Z3420⟩,⟨(R u65 Z821 65),(R u1 Z1649 1),(R Z2779 u56 56),Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3902,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1069 6),(R u71 Z1993 71),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z408 65),Z4005,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1277,Z2326,Z3252⟩,⟨⟨(R u70 Z664 70),Z4152,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u29 Z1487 29),(R u115 Z2630 115),Z3488⟩,⟨Z866,(R u42 Z1701 42),Z2797,Z3733⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3931 u56 56),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1103 70),(R u57 (R u42 Z2072 42) 57),(R u57 Z3117 57)⟩,⟨⟨(R Z472 u106 106),Z4027,(R Z472 u106 106),(R Z472 u106 106)⟩,(R Z1343 u28 28),(R u107 Z2419 107),Z3317⟩,⟨(R u7 Z700 7),(R (R Z1531 u93 93) u96 96),Z2686,Z3548⟩,⟨Z900,(R u115 (R u107 Z1789 107) 115),Z2840,Z3780⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3949,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1150 71),(R u107 Z2198 107),(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z528,Z4054,Z528,Z528⟩,(R Z1373 u123 123),(R u57 Z2497 57),Z3352⟩,⟨(R u48 (R u32 Z749 32) 48),Z1579,Z2747,Z3594⟩,⟨Z954,Z1889,Z2906,Z3835⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3878,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u29 Z1019 29),(R u70 Z1950 70),(R u121 Z2942 121)⟩,⟨⟨Z368,Z3981,Z368,Z368⟩,(R u57 (R u29 Z1229 29) 57),(R Z2299 u46 46),(R Z3233 u64 64)⟩,⟨⟨Z613,(R Z4111 u100 100),Z613,Z613⟩,(R u29 Z1449 29),(R Z2566 u58 58),Z3427⟩,⟨(R u65 Z830 65),(R u65 Z1670 65),Z2783,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3906,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1076 6),(R u71 Z2000 71),Z3098⟩,⟨⟨Z424,Z4009,Z424,Z424⟩,(R Z1294 u58 58),Z2365,(R Z3259 u123 123)⟩,⟨⟨(R u70 Z673 70),Z4161,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1492 32),(R (R u115 Z2641 115) u123 123),Z3501⟩,⟨Z875,(R u42 Z1710 42),Z2805,Z3752⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3935,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1116 7),(R u121 (R u107 Z2102 107) 121),(R u57 (R u29 Z3124 29) 57)⟩,⟨⟨(R Z496 u43 43),Z4031,(R Z496 u43 43),(R Z496 u43 43)⟩,(R Z1347 u28 28),(R u107 Z2425 107),Z3321⟩,⟨(R u71 Z717 71),(R u32 (R u29 Z1537 29) 32),Z2700,Z3566⟩,⟨(R Z923 u51 51),(R (R Z1823 u44 44) u52 52),(R u115 Z2845 115),Z3803⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3961,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1156 71),(R u107 Z2205 107),Z3187⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4060,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1405,(R u121 (R u115 Z2516 115) 121),Z3375⟩,⟨(R u48 (R u32 Z758 32) 48),(R (R Z1584 u93 93) u96 96),Z2751,Z3614⟩,⟨(R (R Z973 u28 28) u52 52),(R Z1901 u69 69),Z2910,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3882,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1037,(R u7 Z1968 7),(R u57 Z3000 57)⟩,⟨⟨(R u1 Z377 1),Z3985,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 (R u29 Z1235 29) 57),Z2304,Z3237⟩,⟨⟨Z633,(R Z4136 u56 56),Z633,Z633⟩,(R u29 Z1453 29),(R Z2588 u122 122),Z3434⟩,⟨Z845,(R u65 Z1679 65),Z2787,Z3691⟩⟩,⟨⟨⟨Z164,Z3910,Z164,Z164⟩,(R u70 Z1089 70),Z2011,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u42 Z434 42),Z4013,(R u42 Z434 42),(R u42 Z434 42)⟩,Z1309,(R (R Z2381 u106 106) u112 112),Z3291⟩,⟨⟨(R u70 Z679 70),Z4165,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1497 32),(R (R u115 Z2646 115) u123 123),Z3512⟩,⟨Z882,(R (R Z1743 u100 100) u106 106),(R (R Z2829 u51 51) u56 56),Z3759⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3940,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1127 7),(R u121 Z2109 121),(R u121 Z3142 121)⟩,⟨⟨(R u107 Z507 107),Z4041,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1353,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3328⟩,⟨(R u71 Z726 71),(R u32 Z1543 32),Z2710,Z3572⟩,⟨(R u115 Z931 115),Z1860,(R u115 Z2850 115),Z3810⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3969,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u32 Z1168 32),(R u107 Z2214 107),Z3204⟩,⟨⟨Z575,Z4068,Z575,Z575⟩,Z1415,(R u121 (R u115 Z2525 115) 121),Z3382⟩,⟨(R u1 Z795 1),(R u32 (R Z1608 u28 28) 32),Z2759,Z3619⟩,⟨Z978,(R u6 Z1915 6),(R u57 Z2921 57),Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
