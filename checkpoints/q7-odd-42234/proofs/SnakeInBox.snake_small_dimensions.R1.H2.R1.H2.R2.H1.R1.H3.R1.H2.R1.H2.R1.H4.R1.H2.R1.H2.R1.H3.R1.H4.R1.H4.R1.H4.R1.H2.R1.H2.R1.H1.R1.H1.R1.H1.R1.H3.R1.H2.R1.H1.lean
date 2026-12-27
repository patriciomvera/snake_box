import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2437859 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 508967238281003056) (lf 286739) (lf 286739)) (node (lf 3837174991453258285064) (lf 131956025983066) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 4765294659) (lf 139103053766869)) (node (node (lf 117108525670547) (lf 1153061708850118846) (lf 117108525670547) (lf 117108525670547)) (lf 1433647) (lf 114912455614661) (lf 468429893160960036)) (node (node (lf 981886983952621714) (lf 3309873) (lf 981886983952621714) (lf 981886983952621714)) (lf 270246767524986916) (lf 15906611405) (lf 128108608659625)) (node (node (lf 12013854883) (lf 126455112319016) (lf 12013854883) (lf 12013854883)) (lf 279256166205636650) (lf 16577667271) (lf 130307900350669))) (node (node (node (lf 13423149193) (lf 8892402629997261095088) (lf 13423149193) (lf 13423149193)) (node (lf 6789194545579406164104) (lf 139654083887216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530236715075) (lf 8523603999)) (node (node (lf 100615985504407) (lf 3326211) (lf 100615985504407) (lf 100615985504407)) (lf 11745452199) (lf 128107668906121) (lf 1062977070777794724)) (node (node (lf 12684894365) (lf 3342663) (lf 12684894365) (lf 12684894365)) (lf 846776247694688404) (lf 14966972619) (lf 59930565173323)) (node (node (lf 99517145063587) (lf 139650057355316) (lf 99517145063587) (lf 99517145063587)) (lf 855787295844155546) (lf 5973385241) (lf 9298240007367613317292))) (node (node (node (lf 1204243) (lf 16577781943) (lf 1204243) (lf 1204243)) (lf 129204227498147) (lf 117111747322053) (lf 51683221241888)) (node (node (lf 84122774184073) (lf 3293455) (lf 84122774184073) (lf 84122774184073)) (lf 132503030833321) (lf 120410416455883) (lf 135805726941351)) (node (node (lf 10805829787) (lf 3309933) (lf 10805829787) (lf 10805829787)) (lf 105015642742935) (lf 132505178595529) (lf 131407411765419)) (node (node (lf 56627600613411) (lf 126456320278586) (lf 56627600613411) (lf 56627600613411)) (lf 139100906021037) (lf 423388948615282714) (lf 69826438291535))) (node (node (node (lf 801725406134829203) (lf 2089087) (lf 801725406134829203) (lf 801725406134829203)) (lf 4094042157) (lf 127007083520195) (lf 15772459235)) (node (node (lf 10404224882845128286226) (lf 3244321) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12550840499) (lf 7315497035) (lf 62129454243881)) (node (node (lf 10805821592) (lf 116558433779736) (lf 10805821592) (lf 10805821592)) (lf 3825541145) (lf 414379549934633028) (lf 68726792478765)) (node (node (lf 127005875314855) (lf 125357748158536) (lf 127005875314855) (lf 127005875314855)) (lf 69823216672799) (lf 6241869901) (lf 131407411994799)))) (node (node (node (node (lf 1335443) (lf 141303419363565) (lf 1335443) (lf 1335443)) (node (lf 101716168335525) (lf 128658162139236) (lf 101716168335525) (lf 101716168335525)) (lf 5033746499) (lf 139103053717709)) (node (node (lf 117110136316053) (lf 141304359002353) (lf 117110136316053) (lf 117110136316053)) (lf 7449485359) (lf 119311039013063) (lf 128108474425509)) (node (node (lf 4093878299) (lf 3162431) (lf 4093878299) (lf 4093878299)) (lf 270246767524872212) (lf 6376005711) (lf 132506789388489)) (node (node (lf 8338730055520019054755) (lf 139649252048936) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105016045559987) (lf 16577716375) (lf 139104396091621))) (node (node (node (lf 147339658756124) (lf 811091) (lf 147339658756124) (lf 147339658756124)) (lf 8560118009301034123400) (lf 55530505183301) (lf 14967070927)) (node (node (lf 10671546515) (lf 3227913) (lf 10671546515) (lf 10671546515)) (lf 16040452263) (lf 8560262138234951729288) (lf 495453140528414758)) (node (node (lf 14832607389) (lf 3178833) (lf 14832607389) (lf 14832607389)) (lf 279253966913945638) (lf 16040845519) (lf 61030076801067)) (node (node (lf 125906229436579) (lf 116560447045686) (lf 125906229436579) (lf 125906229436579)) (lf 33539064504365) (lf 5973286937) (lf 62129856929871))) (node (node (node (lf 5570207763) (lf 8389492828) (lf 5570207763) (lf 5570207763)) (lf 129205167055019) (lf 954875284611965122) (lf 1859683)) (node (node (lf 119309428007063) (lf 3227925) (lf 119309428007063) (lf 119309428007063)) (lf 131953275011240) (lf 120410416439491) (lf 9076870068535266394278)) (node (node (lf 10671579287) (lf 3285391) (lf 10671579287) (lf 10671579287)) (lf 9076653869361651925142) (lf 131955422757064) (lf 1071986469458493610)) (node (node (lf 56628003266595) (lf 139650460008506) (lf 56628003266595) (lf 56628003266595)) (lf 851282596235411612) (lf 122610379350219) (lf 110621361574202983892762670))) (node (node (node (lf 46731190509587) (lf 8523595838) (lf 46731190509587) (lf 46731190509587)) (lf 7315365933) (lf 13893165251) (lf 15504007363)) (node (node (lf 120407194837147) (lf 3309861) (lf 120407194837147) (lf 120407194837147)) (lf 12282388643) (lf 6241755205) (lf 7584161893)) (node (node (lf 2885984291) (lf 128653061865496) (lf 2885984291) (lf 2885984291)) (lf 101716973658265) (lf 121510599237829) (lf 68727060930637)) (node (node (lf 127005875364007) (lf 138551887888456) (lf 127005875364007) (lf 127005875364007)) (lf 140200551866551) (lf 68725718605909) (lf 140203773452463)))) (node (node (node (node (lf 1122313) (lf 141303419347177) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 128658296356966) (lf 128105521160359) (lf 128105521160359)) (lf 13624713411) (lf 1135028616763703452)) (node (node (lf 954862087519248530) (lf 17249042672) (lf 954862087519248530) (lf 954862087519248530)) (lf 4228243495) (lf 128106595147913) (lf 130307766132933)) (node (node (lf 4093878293) (lf 3178821) (lf 4093878293) (lf 4093878293)) (lf 99517816152213) (lf 6375989319) (lf 1080992019110461640)) (node (node (lf 55528894275619) (lf 109963242962996) (lf 55528894275619) (lf 55528894275619)) (lf 103916399648923) (lf 135254830153878) (lf 139104396091565))) (node (node (node (lf 13691617436) (lf 2023651) (lf 13691617436) (lf 13691617436)) (lf 58827831861283) (lf 11953940561512800755778) (lf 140202699612319)) (node (node (lf 1253401) (lf 3244301) (lf 1253401) (lf 1253401)) (lf 62125695688745) (lf 58829040083011) (lf 128108608643239)) (node (node (lf 2214846487) (lf 3227987) (lf 2214846487) (lf 2214846487)) (lf 279253416822489110) (lf 5436465225) (lf 486447590205374506)) (node (node (lf 125906229502117) (lf 128655075131446) (lf 125906229502117) (lf 125906229502117)) (lf 68723570860061) (lf 119311307448473) (lf 62129856897071))) (node (node (node (lf 5570256915) (lf 141304224653501) (lf 5570256915) (lf 5570256915)) (lf 1053944578930204834) (lf 1026937276964864197) (lf 6778806307)) (node (node (lf 7969822190145161576596) (lf 3227927) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3557187619) (lf 981897982156300482) (lf 9076870067985174806694)) (node (node (lf 14966579351) (lf 3187075) (lf 14966579351) (lf 14966579351)) (lf 1515577) (lf 6107586627) (lf 62129722712165)) (node (node (lf 10847144907794660253730) (lf 1867876) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 1135011022027194524) (lf 122060556427466) (lf 132507192090799))) (node (node (node (lf 46732801155093) (lf 141304358887647) (lf 46732801155093) (lf 46732801155093)) (lf 15906218155) (lf 1035941177416278210) (lf 8634112179769926238370)) (node (node (lf 102815008776339) (lf 3162411) (lf 102815008776339) (lf 102815008776339)) (lf 6863008549520194945170) (lf 13758980293) (lf 7047258153)) (node (node (lf 3422871587) (lf 98967321215016) (lf 3422871587) (lf 3422871587)) (lf 101716906541208) (lf 120960776315076) (lf 110016382146554406048989228)) (node (node (lf 1035927981531660455) (lf 126458065109076) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 140200551833759) (lf 6241820749) (lf 9372026984762365821102)))) (node (node (node (node (lf 145140367032329) (lf 132506789224625) (lf 145140367032329) (lf 145140367032329)) (node (lf 128105521160357) (lf 131957099724906) (lf 128105521160357) (lf 128105521160357)) (lf 15235375299) (lf 6376087631)) (node (node (lf 1252017190694215698) (lf 3219847) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 11879702699) (lf 128107668906181) (lf 1062977070778040516)) (node (node (lf 10537361557) (lf 3342661) (lf 10537361557) (lf 10537361557)) (lf 103915996881045) (lf 14027448519) (lf 1080992018976014504)) (node (node (lf 55528894341157) (lf 126455917625396) (lf 55528894341157) (lf 55528894341157)) (lf 105015911211163) (lf 5973385289) (lf 9298240007368016167084))) (node (node (node (lf 1433759) (lf 17114783975) (lf 1433759) (lf 1433759)) (lf 96218878664867) (lf 125907571876035) (lf 6376104017)) (node (node (lf 3246879176145877778452) (lf 3162383) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 1369155862660481064) (lf 58829979607107) (lf 135805324288167)) (node (node (lf 4228112411) (lf 3309923) (lf 4228112411) (lf 4228112411)) (lf 101717107859607) (lf 7583965261) (lf 130307900334251)) (node (node (lf 1026919682631049378) (lf 1523770) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 11658900734477227884572) (lf 51133398278219) (lf 61030076833871))) (node (node (node (lf 12013707411) (lf 140754468700348) (lf 12013707411) (lf 12013707411)) (lf 3020251173) (lf 1468216364308684866) (lf 7181459523)) (node (node (lf 1269787) (lf 3244315) (lf 1269787) (lf 1269787)) (lf 3691405331) (lf 1679437) (lf 57731273498697)) (node (node (lf 2214846489) (lf 100065759117336) (lf 2214846489) (lf 2214846489)) (lf 3825655833) (lf 51132995625029) (lf 68726792478821)) (node (node (lf 100616656707747) (lf 2064508) (lf 100616656707747) (lf 100616656707747)) (lf 69823216705591) (lf 120960977551514) (lf 140203907735759))) (node (node (node (lf 86321931657363) (lf 140204310388927) (lf 86321931657363) (lf 86321931657363)) (lf 12684992677) (lf 3837319128084159971396) (lf 55531981545509)) (node (node (lf 837756402579759250) (lf 3326251) (lf 837756402579759250) (lf 837756402579759250)) (lf 29140480991253) (lf 14832771277) (lf 62129453998121)) (node (node (lf 11476967587) (lf 109962437656616) (lf 11476967587) (lf 11476967587)) (lf 33539064487963) (lf 120960574849172) (lf 139104396091627)) (node (node (lf 22542605918217) (lf 139652204838996) (lf 22542605918217) (lf 22542605918217)) (lf 1144019321196232862) (lf 8389369885) (lf 62129856946281))))) (node (node (node (node (node (lf 548883) (lf 508967238012370992) (lf 548883) (lf 548883)) (node (lf 3837174995301750325256) (lf 138553095848026) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 5033730115) (lf 121510733455517)) (node (node (lf 117110136283283) (lf 1153061708849987774) (lf 117110136283283) (lf 117110136283283)) (lf 3288719403) (lf 119310502125765) (lf 486445941139210276)) (node (node (lf 1286173) (lf 3178813) (lf 1286173) (lf 1286173)) (lf 270246767524986900) (lf 8707854109071898132676) (lf 132506789404873)) (node (node (lf 15235080355) (lf 128654135607336) (lf 15235080355) (lf 15235080355)) (lf 279256166205636634) (lf 14564253847) (lf 130307900350637))) (node (node (node (lf 368669) (lf 9445818464107209818288) (lf 368669) (lf 368669)) (node (lf 8560118009301034123428) (lf 139654889193596) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734412128323) (lf 69825364451407)) (node (node (lf 10671562903) (lf 3350935) (lf 10671562903) (lf 10671562903)) (lf 12819226795) (lf 8560262142083443769540) (lf 1892455)) (node (node (lf 14832378013) (lf 3162443) (lf 14832378013) (lf 14832378013)) (lf 846777897163456660) (lf 16040714443) (lf 59930565173291)) (node (node (lf 125905424130211) (lf 102266795671606) (lf 125905424130211) (lf 125905424130211)) (lf 846779546229620890) (lf 729161) (lf 1957999))) (node (node (node (lf 1543675923) (lf 2023607) (lf 1543675923) (lf 1543675923)) (lf 129205167038635) (lf 125907840344261) (lf 51683221176352)) (node (node (lf 101715094462613) (lf 3326223) (lf 101715094462613) (lf 101715094462613)) (lf 97318457409704) (lf 120410282221763) (lf 131407143297191)) (node (node (lf 10805829783) (lf 3342701) (lf 10805829783) (lf 10805829783)) (lf 135802505322663) (lf 132505178579145) (lf 129207851638955)) (node (node (lf 30239724216359) (lf 128655343566906) (lf 30239724216359) (lf 30239724216359)) (lf 139100906021021) (lf 423388948615217178) (lf 69826438291503))) (node (node (node (lf 1220629) (lf 69826438225983) (lf 1220629) (lf 1220629)) (lf 7315267629) (lf 13893181639) (lf 15369789635)) (node (node (lf 10404368998033204142098) (lf 3277089) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12148170915) (lf 5436448837) (lf 7047274569)) (node (node (lf 10805805208) (lf 119856968712216) (lf 10805805208) (lf 10805805208)) (lf 101717107974313) (lf 414379549934632980) (lf 68727060930661)) (node (node (lf 100617059360931) (lf 126457259802696) (lf 100617059360931) (lf 100617059360931)) (lf 11732412989545260630046) (lf 8389369947) (lf 140203773485263)))) (node (node (node (node (lf 1597587) (lf 141303419363561) (lf 1597587) (lf 1597587)) (node (lf 128104447402149) (lf 131956697071716) (lf 128104447402149) (lf 128104447402149)) (lf 5570617411) (lf 139103053717661)) (node (node (lf 117110136348821) (lf 141304291885296) (lf 117110136348821) (lf 117110136348821)) (lf 3154468903) (lf 114912455614601) (lf 130307497681093)) (node (node (lf 6241361947) (lf 3277119) (lf 6241361947) (lf 6241361947)) (lf 101716973740181) (lf 7449747535) (lf 132506789388457)) (node (node (lf 1351717) (lf 100067638165556) (lf 1351717) (lf 1351717)) (lf 105016045559979) (lf 16577519767) (lf 132507057823949))) (node (node (node (lf 1417373) (lf 811059) (lf 1417373) (lf 1417373)) (lf 8560118009301034107016) (lf 55531042054213) (lf 17114587355)) (node (node (lf 12282159251) (lf 3326217) (lf 12282159251) (lf 12282159251)) (lf 16040583343) (lf 8560262142083443769480) (lf 468430992672604198)) (node (node (lf 8117414157133615939732) (lf 3342673) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 279253966913945622) (lf 8781650092566125297862) (lf 495455339820105802)) (node (node (lf 99517413531813) (lf 119858981978166) (lf 99517413531813) (lf 99517413531813)) (lf 33539064504349) (lf 14564368585) (lf 62129856929839))) (node (node (node (lf 1812127763) (lf 8389492796) (lf 1812127763) (lf 1812127763)) (lf 129205167022243) (lf 1026932878649893058) (lf 6913040483)) (node (node (lf 119309428007061) (lf 3277077) (lf 119309428007061) (lf 119309428007061)) (lf 1466419) (lf 129206509461699) (lf 8781695141208057757862)) (node (node (lf 12819095707) (lf 3309935) (lf 12819095707) (lf 12819095707)) (lf 9076626847213796245654) (lf 6107603027) (lf 1062978719843958954)) (node (node (lf 56628540137507) (lf 1638472) (lf 56628540137507) (lf 56628540137507)) (lf 1135011022429913260) (lf 122610379350171) (lf 132507192090855))) (node (node (node (lf 46732801122323) (lf 141304358953199) (lf 46732801122323) (lf 46732801122323)) (lf 11879686315) (lf 127007486173379) (lf 15504007331)) (node (node (lf 102814874558611) (lf 3211559) (lf 102814874558611) (lf 102814874558611)) (lf 12282388627) (lf 7315497029) (lf 62129454227529)) (node (node (lf 3422855203) (lf 131951596797976) (lf 3422855203) (lf 3422855203)) (lf 101717040857256) (lf 121510599237781) (lf 68727060930605)) (node (node (lf 819750800968704162) (lf 139651399532616) (lf 819750800968704162) (lf 819750800968704162)) (lf 140200551866543) (lf 51133398294557) (lf 9372026984762366017742)))) (node (node (node (node (lf 40134926082057) (lf 141303419347121) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222821) (lf 131956831289446) (lf 101716705222821) (lf 101716705222821)) (lf 15235326147) (lf 1135028616763637916)) (node (node (lf 1237015) (lf 3162371) (lf 1237015) (lf 1237015)) (lf 7449468967) (lf 119311039013061) (lf 130307766132901)) (node (node (lf 6241361941) (lf 3195205) (lf 6241361941) (lf 6241361941)) (lf 103916265447589) (lf 7449731143) (lf 1080992019110461608)) (node (node (lf 29140078370853) (lf 116560312827956) (lf 29140078370853) (lf 29140078370853)) (lf 103916399583387) (lf 135254427353238) (lf 139104127590605))) (node (node (node (lf 385055) (lf 2023603) (lf 385055) (lf 385055)) (lf 10994520702001000833058) (lf 11953940565911115702338) (lf 17114587343)) (node (node (lf 18143619768341) (lf 3260685) (lf 18143619768341) (lf 18143619768341)) (lf 62125695672361) (lf 58829979623499) (lf 135805726957799)) (node (node (lf 4228128799) (lf 3277139) (lf 4228128799) (lf 4228128799)) (lf 101717107957911) (lf 7583965263) (lf 495454789460115498)) (node (node (lf 810742502202319010) (lf 131953610063926) (lf 810742502202319010) (lf 810742502202319010)) (lf 68723570810925) (lf 119311240331416) (lf 69826572574799))) (node (node (node (lf 3025491222364862709779) (lf 141304224522429) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1053944579064422562) (lf 1630279) (lf 7181492323)) (node (node (lf 7969822186296669536392) (lf 3277079) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3557187603) (lf 1053955576194228418) (lf 1908841)) (node (node (lf 14966841503) (lf 3219847) (lf 14966841503) (lf 14966841503)) (lf 31339772813337) (lf 6107586579) (lf 68727060930667)) (node (node (lf 10847144912193109426215) (lf 1884262) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 1564735) (lf 999920078253801626) (lf 140203907735783))) (node (node (node (lf 46732801187861) (lf 141304358887615) (lf 46732801187861) (lf 46732801187861)) (lf 11879686309) (lf 1646665) (lf 1876069)) (node (node (lf 120407194820755) (lf 3195179) (lf 120407194820755) (lf 120407194820755)) (lf 1482805) (lf 14832738507) (lf 57731139051561)) (node (node (lf 6644129827) (lf 100066832859176) (lf 6644129827) (lf 6644129827)) (lf 1531963) (lf 990910679573102740) (lf 110016824881924623630434348)) (node (node (lf 1035927981531652258) (lf 128657088397396) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 860289795624386718) (lf 8389369941) (lf 9372026984762097385646)))) (node (node (node (node (lf 110512261243017) (lf 141303419117745) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447385737) (lf 138554169589866) (lf 128104447385737) (lf 128104447385737)) (lf 1017924579749298371) (lf 8523604059)) (node (node (lf 87421443301523) (lf 3227907) (lf 87421443301523) (lf 87421443301523)) (lf 11879702695) (lf 128106595131529) (lf 1062977070778040484)) (node (node (lf 12684861595) (lf 3162439) (lf 12684861595) (lf 12684861595)) (lf 846777897163571364) (lf 14966989007) (lf 1925227)) (node (node (lf 10773132750418941878306) (lf 128654940913716) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 102816351084699) (lf 729173) (lf 8855504637150434525356))) (node (node (node (lf 1695903) (lf 2089207) (lf 1695903) (lf 1695903)) (lf 102816082665643) (lf 117111747289283) (lf 6376103969)) (node (node (lf 3246879172297385738248) (lf 3211535) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 97318524526761) (lf 12175256455500821782594) (lf 131407143526599)) (node (node (lf 4228112407) (lf 3178861) (lf 4228112407) (lf 4228112407)) (lf 135802102669479) (lf 7583965257) (lf 130307900137643)) (node (node (lf 1026919682631073957) (lf 109963645616186) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 103916399665325) (lf 51133398278171) (lf 61030076833839))) (node (node (node (lf 10403111059) (lf 1153060608667254972) (lf 10403111059) (lf 10403111059)) (lf 4094009387) (lf 1468229558850871362) (lf 7181459491)) (node (node (lf 50031738724379) (lf 3277083) (lf 50031738724379) (lf 50031738724379)) (lf 3959840803) (lf 5436448843) (lf 57731273498665)) (node (node (lf 2214830105) (lf 102264782405656) (lf 2214830105) (lf 2214830105)) (lf 31339638497305) (lf 51132995624981) (lf 59930565189709)) (node (node (lf 127004935774371) (lf 2080894) (lf 127004935774371) (lf 127004935774371)) (lf 69823216705583) (lf 122060489179290) (lf 140203907735727))) (node (node (node (lf 99516071190675) (lf 140204310257855) (lf 99516071190675) (lf 99516071190675)) (lf 15906218149) (lf 3837319124235667931144) (lf 59930162274341)) (node (node (lf 981871590655615122) (lf 3178801) (lf 981871590655615122) (lf 981871590655615122)) (lf 33538930286629) (lf 15906513101) (lf 7047028777)) (node (node (lf 12013838499) (lf 116559507521576) (lf 12013838499) (lf 12013838499)) (lf 34638576115755) (lf 14967054535) (lf 132507057873101)) (node (node (lf 26940786647049) (lf 125358956118106) (lf 26940786647049) (lf 26940786647049)) (lf 1144019320927797406) (lf 68725718556749) (lf 62129856946257))))) (node (node (node (node (node (lf 548899) (lf 508966138500743216) (lf 548899) (lf 548899)) (node (lf 3837174995301750308872) (lf 139652607492186) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 5570601027) (lf 139103053766861)) (node (node (lf 99516339658901) (lf 1153061708313116862) (lf 99516339658901) (lf 99516339658901)) (lf 3288719399) (lf 128106595147973) (lf 130307766132963)) (node (node (lf 2214830107) (lf 3195197) (lf 2214830107) (lf 2214830107)) (lf 252230719546621972) (lf 1695823) (lf 132506789404841)) (node (node (lf 12013887651) (lf 131952670539816) (lf 12013887651) (lf 12013887651)) (lf 270248416591036442) (lf 16577716423) (lf 139104127639757))) (node (node (node (lf 630813) (lf 9445818464106941382832) (lf 630813) (lf 630813)) (lf 8560081976655523119240) (lf 55531042021443) (lf 69825364451359)) (node (node (lf 12282175639) (lf 3178761) (lf 12282175639) (lf 12282175639)) (lf 16040452267) (lf 7969930299079227113608) (lf 56631493189671)) (node (node (lf 12684861589) (lf 3195211) (lf 12684861589) (lf 12684861589)) (lf 1499191) (lf 14966972615) (lf 59930564976683)) (node (node (lf 99517413499043) (lf 1490998) (lf 99517413499043) (lf 99517413499043)) (lf 855786745484361882) (lf 5973286937) (lf 62129856929895))) (node (node (node (lf 1812111379) (lf 2072701) (lf 1812111379) (lf 1812111379)) (lf 102816082649251) (lf 125908377215173) (lf 51682952740896)) (node (node (lf 119307280507029) (lf 3178773) (lf 119307280507029) (lf 119307280507029)) (lf 131953275027628) (lf 129206375243971) (lf 135805189808295)) (node (node (lf 12819112095) (lf 3162479) (lf 12819112095) (lf 12819112095)) (lf 7010591510958326464662) (lf 114912791199944) (lf 1071986469458690250)) (node (node (lf 56628003282983) (lf 131953878499386) (lf 56628003282983) (lf 56628003282983)) (lf 139100905971885) (lf 414381199000682522) (lf 110620845065368920025317422))) (node (node (node (lf 29138736029715) (lf 8523726942) (lf 29138736029715) (lf 29138736029715)) (lf 4094009381) (lf 127007486189767) (lf 15369789603)) (node (node (lf 87421711769747) (lf 3178789) (lf 87421711769747) (lf 87421711769747)) (lf 12148170899) (lf 6241787981) (lf 7047274537)) (node (node (lf 1335331) (lf 125354526933016) (lf 1335331) (lf 1335331)) (lf 101717107974297) (lf 396363501956268052) (lf 62129722662989)) (node (node (lf 127005338427555) (lf 128656283091016) (lf 127005338427555) (lf 127005338427555)) (lf 105015911309487) (lf 6241869853) (lf 140203773485231)))) (node (node (node (node (lf 1597603) (lf 132507192074417) (lf 1597603) (lf 1597603)) (node (lf 101716705222823) (lf 138553766936676) (lf 101716705222823) (lf 101716705222823)) (lf 6644359235) (lf 1135028616763703500)) (node (node (lf 810733705035423890) (lf 17249059068) (lf 810733705035423890) (lf 810733705035423890)) (lf 4228243499) (lf 128107668906183) (lf 130307497681061)) (node (node (lf 2214830101) (lf 3309887) (lf 2214830101) (lf 2214830101)) (lf 103915996995749) (lf 6375989323) (lf 128108474212521)) (node (node (lf 29139809902627) (lf 102266661453876) (lf 29139809902627) (lf 29139809902627)) (lf 105016045559963) (lf 135254830153926) (lf 132507057823917))) (node (node (node (lf 1679517) (lf 679987) (lf 1679517) (lf 1679517)) (lf 1400875) (lf 55531042086981) (lf 14967070879)) (node (node (lf 12282224791) (lf 3178765) (lf 12282224791) (lf 12282224791)) (lf 8781505959783715651750) (lf 8560262142083443753096) (lf 495453140528185382)) (node (node (lf 1302559) (lf 3162451) (lf 1302559) (lf 1302559)) (lf 252231819058266134) (lf 1712209) (lf 495455339820105770)) (node (node (lf 125905692598437) (lf 125356540198966) (lf 125905692598437) (lf 125905692598437)) (lf 68723570860085) (lf 14564368537) (lf 69826572574823))) (node (node (node (lf 3422740499) (lf 8389361724) (lf 3422740499) (lf 3422740499)) (lf 837765199746654370) (lf 1026937276696404162) (lf 7181475939)) (node (node (lf 6789122479188201341064) (lf 3162391) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3691421747) (lf 129207314800843) (lf 9076843046387410583718)) (node (node (lf 14966579355) (lf 3342703) (lf 14966579355) (lf 14966579355)) (lf 9076653869361651826838) (lf 5704933443) (lf 1071985919098699946)) (node (node (lf 56628540203047) (lf 1736788) (lf 56628540203047) (lf 56628540203047)) (lf 1135011022429913244) (lf 121510733373595) (lf 140203907735787))) (node (node (node (lf 29139004497941) (lf 141304358953183) (lf 29139004497941) (lf 29139004497941)) (lf 11611234469) (lf 15503777987) (lf 15772442819)) (node (node (lf 120407060603027) (lf 3227943) (lf 120407060603027) (lf 120407060603027)) (lf 12550824099) (lf 7315628109) (lf 62129454227497)) (node (node (lf 6644080675) (lf 138548666662936) (lf 6644080675) (lf 6644080675)) (lf 101717040857240) (lf 119311307415701) (lf 68726792429645)) (node (node (lf 1035923583082487970) (lf 119860995244116) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 140200551866527) (lf 68725718605901) (lf 9372026984762366017710)))) (node (node (node (node (lf 145138219417609) (lf 141303419314385) (lf 145138219417609) (lf 145138219417609)) (node (lf 97318121808009) (lf 138553901154406) (lf 97318121808009) (lf 97318121808009)) (lf 13624729795) (lf 1135028616360984732)) (node (node (lf 30238650343447) (lf 3187075) (lf 30238650343447) (lf 30238650343447)) (lf 7449600047) (lf 128107132035269) (lf 128108474179749)) (node (node (lf 6241624093) (lf 3227973) (lf 6241624093) (lf 6241624093)) (lf 103916265447573) (lf 7449862223) (lf 1049465172316979368)) (node (node (lf 55528357437477) (lf 119858847760436) (lf 55528357437477) (lf 55528357437477)) (lf 105015911276715) (lf 135254830006422) (lf 139104127590573))) (node (node (node (lf 647199) (lf 1859763) (lf 647199) (lf 647199)) (lf 10994736874783114616866) (lf 112713432342723) (lf 17114587295)) (node (node (lf 13745439023113) (lf 3293453) (lf 13745439023113) (lf 13745439023113)) (lf 1369121227842879528) (lf 50033081278531) (lf 131407277777095)) (node (node (lf 6375612447) (lf 3318163) (lf 6375612447) (lf 6375612447)) (lf 105015777091735) (lf 5436448841) (lf 131407546245323)) (node (node (lf 1026915284316102818) (lf 138550679928886) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 68723570810909) (lf 1794139) (lf 69826572574767))) (node (node (node (lf 10134659219) (lf 140754468831452) (lf 10134659219) (lf 10134659219)) (lf 1417261) (lf 56629748359235) (lf 6913024067)) (node (node (lf 7969822190145161576584) (lf 3162395) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3959873587) (lf 1053962173398221003) (lf 62129454243941)) (node (node (lf 8191210140627843104918) (lf 92369177608216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 3825655861) (lf 12470404363979179180050) (lf 62129722712141)) (node (node (lf 10847144912193109418018) (lf 1917034) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 34638576148527) (lf 122060556427418) (lf 132507192058063))) (node (node (node (lf 10182836931263069331474) (lf 141304358756543) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12685025453) (lf 44535120453701) (lf 59930162520133)) (node (node (lf 120409073901723) (lf 3244331) (lf 120409073901723) (lf 120409073901723)) (lf 33538661834789) (lf 15906480331) (lf 7584161865)) (node (node (lf 3615787041520735256611) (lf 102265856147496) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 34638710399019) (lf 120960776315028) (lf 110016824868412175078228012)) (node (node (lf 1384489) (lf 131955623329876) (lf 1384489) (lf 1384489)) (lf 1144019321196298414) (lf 6241820701) (lf 9372022478413690945710)))) (node (node (node (node (lf 11275534473) (lf 9445818464107210014928) (lf 11275534473) (lf 11275534473)) (node (lf 128105521225897) (lf 139653681234026) (lf 128105521225897) (lf 128105521225897)) (lf 1613893) (lf 6376087583)) (node (node (lf 100615582834835) (lf 3260675) (lf 100615582834835) (lf 100615582834835)) (lf 12819243183) (lf 128107668971721) (lf 1044961022799544484)) (node (node (lf 14832345243) (lf 3211591) (lf 14832345243) (lf 14832345243)) (lf 846777897163571348) (lf 16040730831) (lf 61030211084363)) (node (node (lf 10773348923201055662114) (lf 131953475846196) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 855787295844221098) (lf 5973385241) (lf 9298240007368015970476))) (node (node (node (lf 1695919) (lf 17114783927) (lf 1695919) (lf 1695919)) (lf 129204361732267) (lf 125907840311491) (lf 6241787937)) (node (node (lf 3246879176145877778440) (lf 3244303) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 132503030849709) (lf 12175328513094859710530) (lf 131407143526567)) (node (node (lf 6375596055) (lf 3195245) (lf 6375596055) (lf 6375596055)) (lf 105015642841239) (lf 12396716465226540220488) (lf 131407411962059)) (node (node (lf 1368103) (lf 116560715481146) (lf 1368103) (lf 1368103)) (lf 103916399665309) (lf 50033349713947) (lf 69826438324303))) (node (node (node (lf 12013723795) (lf 139104060407996) (lf 12013723795) (lf 12013723795)) (lf 7315234859) (lf 113812943986883) (lf 106993846205060452603936802)) (node (node (lf 50031738740763) (lf 3178785) (lf 50031738740763) (lf 50031738740763)) (lf 3959840787) (lf 5167996997) (lf 7584161895)) (node (node (lf 1297054836638056472) (lf 1245208) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 3825639465) (lf 46734814781461) (lf 59930565189677)) (node (node (lf 100617059377319) (lf 116561655005256) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705567) (lf 1810525) (lf 140203773485287))) (node (node (node (lf 117108257235091) (lf 140203773386943) (lf 117108257235091) (lf 117108257235091)) (lf 15906349229) (lf 3837319128084159971336) (lf 486445941139456068)) (node (node (lf 981886983952629915) (lf 3211569) (lf 981886983952629915) (lf 981886983952629915)) (lf 33538930286613) (lf 14832738501) (lf 132506789404901)) (node (node (lf 15235063971) (lf 119858042454056) (lf 15235063971) (lf 15235063971)) (lf 34638576115739) (lf 16577716441) (lf 132507057873069)) (node (node (lf 2066251531580122365960) (lf 126458467762266) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 9371806279240076607646) (lf 68725718556701) (lf 62129856946225))))) (node (node (node (node (node (lf 141841429446674) (lf 132507192107241) (lf 141841429446674) (lf 141841429446674)) (node (lf 97318121824421) (lf 126459138850916) (lf 97318121824421) (lf 97318121824421)) (lf 6644342851) (lf 139103053766813)) (node (node (lf 117108525703317) (lf 1148553160883421374) (lf 117108525703317) (lf 117108525703317)) (lf 4228259887) (lf 110514274869385) (lf 128108474425541)) (node (node (lf 1946378261) (lf 3277117) (lf 1946378261) (lf 1946378261)) (lf 270245118056103956) (lf 5436465227) (lf 128108608430249)) (node (node (lf 15235113123) (lf 138549740404776) (lf 15235113123) (lf 15235113123)) (lf 279255615845777434) (lf 14966907031) (lf 139104127639725))) (node (node (node (lf 630829) (lf 9445818463007429755056) (lf 630829) (lf 630829)) (lf 8560118005452542083208) (lf 46734412161093) (lf 12913288357382577569822)) (node (node (lf 100615985488019) (lf 3211529) (lf 100615985488019) (lf 100615985488019)) (lf 12819226791) (lf 8560226109437932765320) (lf 495453140528414790)) (node (node (lf 14832345237) (lf 3342667) (lf 14832345237) (lf 14832345237)) (lf 34638307680295) (lf 16040714439) (lf 61030076801099)) (node (node (lf 125905692565667) (lf 109963377180726) (lf 125905692565667) (lf 125905692565667)) (lf 1548349) (lf 729113) (lf 69826572574827))) (node (node (node (lf 3422724115) (lf 68726792364093) (lf 3422724115) (lf 3422724115)) (lf 129204361715875) (lf 125908377247941) (lf 50583441113120)) (node (node (lf 119307280507017) (lf 3195157) (lf 119307280507017) (lf 119307280507017)) (lf 131953275027624) (lf 129207314784459) (lf 9076870068535266394310)) (node (node (lf 14966595743) (lf 3211631) (lf 14966595743) (lf 14966595743)) (lf 9076653869361651925158) (lf 131955422773452) (lf 1071986469458690218)) (node (node (lf 56628540153895) (lf 138550948364346) (lf 56628540153895) (lf 56628540153895)) (lf 139100905971869) (lf 423388398255423514) (lf 110621361578709332567638062))) (node (node (node (lf 46730922074131) (lf 8523726910) (lf 46730922074131) (lf 46730922074131)) (lf 7315234853) (lf 15503794375) (lf 15772475619)) (node (node (lf 102815008792731) (lf 3227941) (lf 102815008792731) (lf 102815008792731)) (lf 12550856883) (lf 7315529805) (lf 57731273269289)) (node (node (lf 2617548835) (lf 126454038577176) (lf 2617548835) (lf 2617548835)) (lf 101717107875993) (lf 414379549934518292) (lf 62129722662957)) (node (node (lf 127005875298467) (lf 131954818023496) (lf 127005875298467) (lf 127005875298467)) (lf 105015911309471) (lf 51133398294605) (lf 140203773452495)))) (node (node (node (node (lf 13020446866) (lf 141303419363537) (lf 13020446866) (lf 13020446866)) (node (lf 128104984289447) (lf 139653278580836) (lf 128104984289447) (lf 128104984289447)) (lf 13356277955) (lf 995415378645057692)) (node (node (lf 954848893111279762) (lf 17249059056) (lf 954848893111279762) (lf 954848893111279762)) (lf 7449468971) (lf 119310502125705) (lf 125909316706469)) (node (node (lf 4093911069) (lf 3350935) (lf 4093911069) (lf 4093911069)) (lf 103915996995733) (lf 7449731147) (lf 132506789159081)) (node (node (lf 55528088969251) (lf 1474612) (lf 55528088969251) (lf 55528088969251)) (lf 103916399648939) (lf 122060287819926) (lf 139104396091597))) (node (node (node (lf 1679533) (lf 6577340466) (lf 1679533) (lf 1679533)) (lf 58827831877675) (lf 11953868503918762827842) (lf 140202699612367)) (node (node (lf 819742003801809042) (lf 3195149) (lf 819742003801809042) (lf 819742003801809042)) (lf 1450033) (lf 1663051) (lf 495452590436827174)) (node (node (lf 2214846491) (lf 3195219) (lf 2214846491) (lf 2214846491)) (lf 279253966913847318) (lf 5436465229) (lf 495455339819909162)) (node (node (lf 125906229469349) (lf 126456051843126) (lf 125906229469349) (lf 125906229469349)) (lf 68723570860077) (lf 14564270233) (lf 62129856897103))) (node (node (node (lf 5570224147) (lf 141304224653533) (lf 5570224147) (lf 5570224147)) (lf 1053937981860438178) (lf 1026937276964839618) (lf 6778806339)) (node (node (lf 7969714099905612644488) (lf 3211543) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959857203) (lf 129207314768067) (lf 9076870068535266164902)) (node (node (lf 12819095703) (lf 3252619) (lf 12819095703) (lf 12819095703)) (lf 9076653868811560468630) (lf 5704933395) (lf 1941613)) (node (node (lf 10846928735012546469922) (lf 1785946) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 1135011022429847708) (lf 122610245001371) (lf 132507192090831))) (node (node (node (lf 46731190542357) (lf 141304358953151) (lf 46731190542357) (lf 46731190542357)) (lf 12684992683) (lf 15503843527) (lf 15772442787)) (node (node (lf 120409073885339) (lf 3309863) (lf 120409073885339) (lf 120409073885339)) (lf 12550824083) (lf 14027432139) (lf 7047258185)) (node (node (lf 2886000675) (lf 139648178307096) (lf 2886000675) (lf 2886000675)) (lf 101717040758936) (lf 121510330671253) (lf 68726792429613)) (node (node (lf 1035927981128999074) (lf 125358553464916) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 140200551833775) (lf 68725718605853) (lf 8855513644349823500462)))) (node (node (node (node (lf 145140366901257) (lf 141303419314353) (lf 145140366901257) (lf 145140366901257)) (node (lf 128104984289445) (lf 139653412798566) (lf 128104984289445) (lf 128104984289445)) (lf 15235342531) (lf 1826911)) (node (node (lf 30238650327059) (lf 3195139) (lf 30238650327059) (lf 30238650327059)) (lf 4058562945784431853606) (lf 114912455598217) (lf 130307497435301)) (node (node (lf 10805813403) (lf 3293509) (lf 10805813403) (lf 10805813403)) (lf 101716973625493) (lf 14027448523) (lf 1080992019110232232)) (node (node (lf 55528894308389) (lf 125356405981236) (lf 55528894308389) (lf 55528894308389)) (lf 105015911276699) (lf 1777753) (lf 9298240007368016167116))) (node (node (node (lf 148439304618014) (lf 16510632114) (lf 148439304618014) (lf 148439304618014)) (lf 10994736881380318609451) (lf 117111478853827) (lf 1144036915530023070)) (node (node (lf 18143619751945) (lf 3326221) (lf 18143619751945) (lf 18143619751945)) (lf 1369155862660497452) (lf 58829979639883) (lf 131407277777063)) (node (node (lf 2080595991) (lf 3342687) (lf 2080595991) (lf 2080595991)) (lf 135802505339063) (lf 62127843418185) (lf 130307900334283)) (node (node (lf 1026919682362613922) (lf 139650191573046) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 11658617006051033448476) (lf 52233044189267) (lf 69826438324327))) (node (node (node (lf 10403094675) (lf 140754468831420) (lf 10403094675) (lf 10403094675)) (lf 3288703019) (lf 56630151028807) (lf 6913024035)) (node (node (lf 7969822190145161560200) (lf 3195163) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3691405347) (lf 1053962173398212802) (lf 7047274597)) (node (node (lf 1318945) (lf 98966247473176) (lf 1318945) (lf 1318945)) (lf 3825655849) (lf 1744981) (lf 62129722712109)) (node (node (lf 96218610196643) (lf 1966192) (lf 96218610196643) (lf 96218610196643)) (lf 34638576148511) (lf 999920078253801626) (lf 132507192058031))) (node (node (node (lf 10182981046451145187346) (lf 140204310388959) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 15906250925) (lf 48933166964805) (lf 59930162520101)) (node (node (lf 120409073868947) (lf 3309867) (lf 120409073868947) (lf 120409073868947)) (lf 33538661834773) (lf 14027432133) (lf 7584161833)) (node (node (lf 11208532131) (lf 1376296) (lf 11208532131) (lf 11208532131)) (lf 34638710399003) (lf 118761551593620) (lf 132507057873125)) (node (node (lf 26940786663461) (lf 138552693194836) (lf 26940786663461) (lf 26940786663461)) (lf 1144019321196298398) (lf 8389369933) (lf 1974385)))) (node (node (node (node (lf 13423018121) (lf 9445818464107210014896) (lf 13423018121) (lf 13423018121)) (node (lf 128105521160329) (lf 138554572243056) (lf 128105521160329) (lf 128105521160329)) (lf 46734143692867) (lf 8523604047)) (node (node (lf 10268893331) (lf 3293443) (lf 10268893331) (lf 10268893331)) (lf 16040468655) (lf 119311039013001) (lf 1062975421309026468)) (node (node (lf 10805813397) (lf 3227975) (lf 10805813397) (lf 10805813397)) (lf 828761849185206420) (lf 13893198023) (lf 61030211084331)) (node (node (lf 95119098552483) (lf 138550545711156) (lf 95119098552483) (lf 95119098552483)) (lf 855787295844221082) (lf 5973385289) (lf 9298226494919463764140))) (node (node (node (lf 13825851550) (lf 2023655) (lf 13825851550) (lf 13825851550)) (lf 102815948431523) (lf 125908377182403) (lf 51683221241936)) (node (node (lf 3246879176145877762056) (lf 3260687) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 132503030849705) (lf 113813212455107) (lf 127008828350631)) (node (node (lf 6375858207) (lf 3244397) (lf 6375858207) (lf 6375858207)) (lf 100617327796375) (lf 132505178595533) (lf 131407411962027)) (node (node (lf 30239321546787) (lf 125356808634426) (lf 30239321546787) (lf 30239321546787)) (lf 139100906021045) (lf 423388948615282762) (lf 69826438324271))) (node (node (node (lf 12013756563) (lf 1153060608667254972) (lf 12013756563) (lf 12013756563)) (lf 3288703013) (lf 13490512067) (lf 15504023779)) (node (node (lf 50031738707987) (lf 3211553) (lf 50031738707987) (lf 50031738707987)) (lf 12282405043) (lf 6241755211) (lf 62129454243913)) (node (node (lf 10805821596) (lf 109961363914776) (lf 10805821596) (lf 10805821596)) (lf 3825639449) (lf 51132995510293) (lf 68726792478797)) (node (node (lf 127005338443943) (lf 119860189937736) (lf 127005338443943) (lf 127005338443943)) (lf 69823216672815) (lf 6241869909) (lf 131407411994831))) (node (node (node (lf 99516339626131) (lf 1153061708850118878) (lf 99516339626131) (lf 99516339626131)) (lf 8707709976289488486564) (lf 3837319128084159954952) (lf 486445941139456036)) (node (node (lf 981886983818403986) (lf 3244337) (lf 981886983818403986) (lf 981886983818403986)) (lf 33538661720085) (lf 15906480325) (lf 128108608659657)) (node (node (lf 11476983971) (lf 125355600674856) (lf 11476983971) (lf 11476983971)) (lf 2287666513556575436826) (lf 14967054487) (lf 139104127639781)) (node (node (lf 3837174995301750325284) (lf 128657491050586) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 1597507) (lf 121510733455565) (lf 508967238281003088))))))
set_option maxRecDepth 524288 in
private def p2437859 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30fe0ed86c894e320fc5384c3d8026080261dc53b08f130e62cf8560986f0b9441b4c358e122c82619c61b10c930c641d858c985f197c0d787010d3930b641d887e9857193433f4c298e021a6245ec8bd006d309e37e8698984b196c4174c23907221fa610c7891775307e3db8864983b0f644344c1b85c220da60cc00b01ee2efa60bc74f182b17744244c13863a0c840d7836e98231a6435a841a981f1d8c33e4c0d90761642605c3a718131774426487790ee1d12603c09300c130160e3832c980722344114c018ec621225ffc7a50ca61a9a54fc66f153d2ff629d85a30c7d2fee1668300979b114c5e64bf980c62fba5fbc08306412fd60d7871697e702945a94bf186d602241b74bef883a15da5f6cbd5106d2fae0cb8aaa97d3065c3404be79692208a39fc73f07492f963a7867c97c7116455ccab9006d2f863d6886497bf01c41824bdd838e1aa25c2c5a117092f6e333874497b3029406a4bd7859a20ba5eac009001619c25e9c4170826129a5cac64d17292f462158560979f1e8c4104bcd8f461a9a5e5c7a710c92f2632687510cfd2f1e3778aac978b20ec41b4bc383ce1b425e0c5df0ac52efe26985da977b01542ca4bbb9112215a562c83b15892ee64448854976f19c441b4bb58f6e1a9a5d9c2d506552ec629d87fe975f14ec4024bad8f6e1aa2214c4290cf92eae30b85d097531d645c44ba78bba2e9620e857897471d644254ba1838e1aaa5cfc54d0a9e29525cec64d0eb610b433e4a618c9a1d44374867c912f254c44b48f994c200da451c2330806137430f861b11f212ec451892697371ccc39684e109752e660368302972f210c2ca4b958ea222525c9c5df0ac12e4638386c6971f185c2ea48ad915a00a25c6c3a710992e2e1d6884c971317cc42448958dde2dfa449c89511252e1e3ac8848970b01c42b14b8380e20c0a5c0c75310912dfe215867c96fb00dc3e288c1126a252a491c95112450f3620884f1089d0f2e1e6802b07952dee42c885716f3182c5824b7780ba02ba5bac1e104512dce27d84f70d312dc63eb81e50d912dbe54884d0969b11bc5a64b6d89fa11225b5c83f08da2d9c36385950fae1f545b4c0ad007d2d9e006846d16cb1b1c36687d703d52d8e27e844e96b72d6c5b189790dda27825b1c6f90dd625fa5b0c7d710492d6e5ad8a0a96bf197c34e4b5d86b6004c05f4b5b93ce1bcc4c24b598bb617442ca805b0c0e03e2244c59109121652535c60714d52d5e234841a96ab11943634b538b5a164a5a8c4670b252d3e3d18866969b1f543634b4b8e9e1a625a4c7a310c92d1e0de86d0968b06f41944b4384f200c25a0c649037a1b22485c03707c622fc4a4890a967f20c459ec1af0e161a6a482c95312092cee3308836967306bc38586610eee1a6a583c509160d2cde1708a70918700dc45188c2966b0eb41c14b338a761912598c8350e8d2cbe07b85da965b20b42b24b2b881e11c2594c0f707492c9e3c58030964b1f044324b238d3e1d3c4254b21888a1a62582c78f16092c7e3d68b1d8c961a9a58dc64b0d552c660f086c8962f0b9c1f4839e962b18cc589c7e710fd2c4623386c6961f1f0c4334b0d854e00fa585c4530d4d2c2630f8645160f142c4324b058f2200c2357c7b70d5d2c0e220857096030b5419448d592a2235257fc61710d12bf6170839e95f7054c1fd4af990d214544334af78c56175257ac03701c622ec46bc95311ad2bce26785d895e30f4c4344aef877e0e7a576c3190d3d2bae0d7870d0d352ba632986a895cf111c0184ae58c522b8e26685da95c310ec2b84adf8f2a00c256ec61710c92b6e3e9888095b311b42ca4ad7859a0c1256ac2df106d2b4e30d886895a3185c2c84acf8c5a1652566c4cf0bb52b2e315888295930b7c1b1834a958f1eb44334ac58c561652561c5e310992b0622b86a691db253c4764abf88ce2aca55ec77f10ad2aee23386cc957322f448fc94f123d2ade329882e956b1edc4334ab38b56164a558c2cf075a0c02557c4fd00612ab621586809557192c33f4a9189e62a42141c28304652aa6491895112212a9e34e869b09fe1e340184aa58d3a1a6c27f84489547149c54a4aa18fd2149c01f4a9f84961d3254ec64d0ea21cb254dc7cb0e992a660c58320952f19343ac872a952b0aac01f4a938c9a1cca548c4f510a92a3e1c885d4951b08ec1d04a8b8cca20da544c7d9111221fa543c7510cf92a163d287fe9507062c1804a81860229fe0c5869e94fb20ec1f68635110d29ee1cf81530ba929e607b85d494ef071c1944a7590ae21ac41b4a73907229c6333883694df20c43a24a6d80d6158a529c0070332294a535c605006129a61e18a4c94cf1d1c3a6827d14cb13d40184a638b5e164a530c8bb14bf00a444cc899115d29760ef82ac94b71e9435448939126001a52cc66d099e1d2a52bc07314ab001c529c029112625444564a518dd219fa527c8b912a224a2526c7870f0a00c2525c4cd149318bc2e84a47906a20cc5184a4587b2219a521c4670b19117622e8a418992106a51fc1cb039a28f60038037112e254c45d4a3b917600da51cc2d5105d28de20984110e8928d622986aa946702942c94a3183c21b3235fc6bf069d28be0448576945b06bc34e4a2b93e21b744fa4a29934a289e1aa898e944b289450386dd1415289636b86e91425) (q (ReplayFast.packedGroup 6 0x24626ccc2cf105d365e46888bc9b2b057445088e29b270b3c417830518ca193c328807300d60ea444988ad1b2317c46c7c42d0ac1363646e815c820b152c2ef863f0c822c1c45988e302ba04142e04d8b8bbe20bc2b185c10b7e193c328863f008a141c51e4b098c822c242f888f89b1325dc1ae898e9b0f361c1ab835d1315361e4b8835512e5361611e87489b0718cc6c0c635007d35fe28d8525095535f64bb86ed13ad35ee1258b269af314e429988f89aef124c24c88209aeb35d44b9836112b135d61ac835712a935ce4d88759135935c62d189789adf0d8400982049adb178c5024d6b8f3200c4223869e9ad30a9415481889acf07943684d65849633fc3a34d6399fe1d126b0c03d0a42357e3a6894904993576292852108352eb63298bac9ab7355c4dc4d5987b226926abcc1d1349352e6a58d55943a1d645074d53983a26cc5e589b09aa328745108a171a9f1e943954d4d829a03e26a5ca1d1a8a283a6a4cc6d1a8f1d6433e4d458c9a19f2697cd2f14321d645054d438a76004c23e4ba1941e262450b89b70c962e826a0c66f1a7f0b8c41b4d3d901620443a24d3b8cda20da69cc5a30b4e257a69bc437094934d633486c69a670b8c41b817d063534c618e832305c606d2697c7530ec62822696c0f90bb134ae006818509a21d32694cd270c2615c2693c577024e15c24a9c5ff12a534960558348992309ac3a3495180120b944a84b7f971621243b1899696d71b24368848d0e312d9e01680f89273198449c8b1f8e8e1a7c49ec17912792ac60cb8ab092a71724301894900612546041894f863e0c7413c81b492931d14138874c927b09b40d94939946e198422384d10e8924d60ca8aaa926719a45b549318cd22d9a497c6d5163d243e4208c908053243c0144007921e001a455c90f115500de49a8036913f24d444f48b3929222ca450c949114122764a4889c916f253c45b489b929e226a473c94f11cd23464a788d09193253c46448a9929e22a2460c953118124b64a9893c924b254c49248f392a623ca463c953118d22fe4a888be9213254448448f192a223c2466c9511199197649c865c8aab24cc2aa48c1925e155245fc92d0aa922de4988554806f230401b48b3917e00da014c8b7005122c64588028914322cc01440079142001a44fc89f000d227644e80069137226c00346d98db22dfa608c66918212fb602f8bec98ff192c63f4d038cc2340a357c6530d5d326636a8c9895b720e456d4c9185d23242691c8411a45325e4208c9695df0b845774c4f9082313a5f5c6db17d52dc63358b709537199c54d4cc584da331255fc83f157d0a0e12b828298d713c46354d2385ce325a690c1290c2a347e01783d09a3b1e9c4334d1b899a174268cc4cd0e95345e31485d09a2b11bc3684d13899a1d1228ec81f0a3a209a688c4cd0cce1f7c3a24d0f899a14aa670cce113e9343623385949a1705242ca4d0987be219a683c1bd08a61b32678c5290a4e16525a6c83f16992c4641f8b10917720fc41b48af99ea1ef401b88bb12a622bc67887610ebe00a2682c4430d41340e3c0874509e21a62680c14d073d33fe3bd877d006133f6526885699f7090c1ce4cf98226213245cc8b9006d33de138824e886711f423f8401086533d62fc8cf3876a2132678c84b10920ed41d985f7005133be14a8293065133b61f08ceb8c4221a2674c06d076a0c0a673c3b5109a33960898302916b00a449a88b499c720a433e4ce193e6337e3a9884a99bb16cc2c84cdb8bc627b266cc61b1795225e44b8006922f24d448b4cd7881620ba66ac5e31701226615a8029113223f2669c64b0d4e20bc668c40b08b12cc6598839c922b253c48a4ccf850e0a141944ccd84920e72665c3a700c60c0a489c953122533263a889f2998f015c08c8090998b05e40dc4cc380360332660c18102fe0e7265fc26d073932f63ee888699771e8c56e4cb98396195c3544cb78c36307a527c53d149e00da65ac24b073932ce21c8698988b0bbc6224cb188be1632657c62b110d32b62f18c0099570e9c4254ca98ec6212a653c5e310913296265841a9947150c4104ca188861a62593c3a5073a046c53347998f1a2c9a3cbc797005e1e6264fc2b5193b00dc45c88fa9237254448d4c9b8cfe1a0c327842e9933192c3d686a8992f07841a34c9585aa0f641c14c93948a2692648c1e7069d323e016802b0f3532362ea85d104fa0fde08d83f5952200c21a6c3f700720fd21a2c34d10660d1258cc8411631322e2fc884d021e1902644c2a5049d321e305860900613216016802f0791320e0a983f8990314ec3d286df0ea61ffa63fc6d70d5531f618f831b024a023a27dc4fb0a892dfe3258b7e98f7068c34d4c798fb60fac4404c778b32152c5e84c7584ea0f22639c2cf059a268a638c3f10c6a220a637c14f0b2931b6325864d142122e64a888b898d710442694c69824a2c12633c89110fd25164a8894498cb0b3c1804c63837a1aaa630c6d50cf9317e3a185da98bb192c36d8be8948716ac5214c5b8ca61edc5ee4c59859a0d54195433f867e20da62bc00b00b62efa62ac7430749314e02f80f898a310ac23c4c4f8cbe2b52626c83f001611b4057859498970b9c41b4c498f461d1a623c3d310cd311602d839e948720fc5214c43832e0c12611c8890fa6308a620c2f1106d) (ReplayFast.packedGroup 6 0x141c50a804100a6024c703c595121e3806236800e99a71cb4270873296d7187c3108617130e0d746dd82cf141a065c37889ff0756334c3d1886315ea2fac50d8a150cce20fc41b8df7136a0cac1948cef012606f401b859116d6252c3fb87c49bef290c4f4883f1bda0ba4175896d001e004c2368b470401334e3788867148a0f6c4da8a3b1172230c4218a5f11f624846f68d7d056e25b46b789e919a6290c50a4df591ae23cc11a8385008a038a6d5c65f0eee36aa6f9c6610f061a7a6e9c01308fd36e632f8dab8dfa1a6a6cdc46d0da1362e37286fb142a290c4f449ed93da27326bec765191b14e43ff4beb832e192c5f587c31be92bd632687bf1b5527b64bb837313d927fe0cb8c6493db180442c885504fa1d3c1e481d3023604942ec85790a421074635877f0ef227446be8995832e1a0a393ca1f0f5a28521bec28f15e9074e42c8c8d10a904162908c6a81bb074c08289a11326267c4ca80dd132e264c4ca85df0a96186c2e085bf10d221941be87a3105e36e4393899a81bb166c2ef854b0c36170443480dd07b60df46c545078cb6225c51d83db0f7e219a082c2cf03a604144c48a2313f228142a585df06ba166c4178b850ac615846dd864900e601ac20385070c3218744f68a0f13fe31941d38abd143a196c44e889311c6374c45649ff883a062c0c6869d0d3e224c44d86d30e9e1dfc3c488ad117a287451084e30f561ffa4f6c1971b25141e20385bf0c7e137428388ad1246224c32d84bc820b074c6f981050c36188430f89ed1406366c2cd89fb1c0228ec45e88b911ba23ec4ff8dbb1b9a2e142b0856300e6297c6e9c4e31bc137362fa85f114bd36ee1ae8a01859e374a4ffc8a913da166c1ae82cf105215342a7889b031a0c14632807300e2156c1d4815d14be191c296853509b614e44ef801714020adc38481fd1b7637340b789ff0f461cca082cdf3139a166c43281051b3627ec50187a31b7227fc5e587b7140237dc4fe4d9b86ba166c16781970de2366c702c3050abb20a42ae8680820b21a41ed83dd1bfa0412701c7ad148938061ed88670f461efc6dc89fe9bff06340c98b9e9bfb177c2a58b849bf715342a788929bf317c46ec4df3859e261c4bd897d0a96186c43287a31be625fc6dc8983156e2f2c4c089851bef197c37e8b11169a37146e64df38c3621a41ed83dd0b36152c6c541d383a6263a66cc5531135074e66c81d312ee27441678df313b137d63408a3b09d6297a6f9c19706ba0c041d389d51be3215c42c860b149936a63b980291285217e200845a83a7276c66c885f12fe25f430d8cb71be20c946198da90f7e23b40e9864d059e20bc6f285531136064411881749be330744b94da98c3630cc3df87bd117a0f744344a33908628ca42fc9db19b2217c5018a0d0c361bc40cb864d06ba19fc6d48c649aff14ec3d387fe917f0adc102485f859e155c1ae885f0c3627ec32681970de220bc33f868106020c14024875b0eba10141d588bf1159217e42f85ab1be21b4c37886e5140e290c55f8dd702a219a43358637001e35fc04f801c9be316ac1ae82cf13a219340cb8bf890bf217c3788def8df6278242fc35d059e155c434886507ba0f6c3de885f13f6277c3268197116620bc3408305009210842aa485f93a20d74167864d032e19fc180874f0e3a0e9c1bb885f0bba170a23bc47708ea18fa5fcc68117f20c126f6c5ad1bd702942c84cd999b2276c6f4c61b139d379e421858c9bcb19646f1c551105d37860ae86469bbf07140e08a3c99b333644ed4ddd82b222e44884ddb8b5a15c266cc9d919b2263a6eac5e11bb133666ea8cd89bb314d431f4dd590ca1edc6e389d499b333646ea89d30cbe21943d185a31622272a6ebca43157e2c4429481510c6d375666c886910ca1e8c4e9883f0cbe2c4436386c908a611bc6e28dcd13ae272c6ac86f50a76079c23c841d1ba31a7434c827b0365373e3d389d69b9b1e2440e4dc596e6151266cccd91b9a274c37e86ff13ae0b3c6e78d891b89373e2ee8bfd1b8e27926e2cdc50ae937364e986fd1b7f2f2c4eb4d9d814a0d2266cc5ad0b56165c36985571b9a374437e8dbf1b3a33644c24d9d859e19cc2ab886910ca2f2c1ee83db0f7a0d744f3896b147622e400989131b9e14d46ce864102b6297c6e9c3a903260c026cec8c70bca18f452f80bd032636726e8c6d30ce627f44c089670e2e278c1ae8c3300261e243d187bf0f7a21a460e83dd147600dc48988ef1b9e14b441182af040a080c0b381d49b9f18fc2f084329b9b165c36986730aae274c37e89d71b8e27fc4c189e51b9225a46198bfd00261ecc2f0847d08fe10cc200845b123624426e3c77f1b8e321c42a4dcb8aa6154406e8a3c9b93286429d89e49b8f1e54330885704f209bc34f87470e9610fc2918b6e9b8b15c403186910606370e1d3885e9b8336cc4324dbf979628026decb85020936e6330877f0e8a215442b8a911b7136ee330877f10aa215c34c84fd1b7304a43074db787b229da6dac3d9065536ce4e987ad13ad36c621f841a9b5f14642a24dad8562200a6d5c67f14761d6c52f4da990d221943de875b0eba0eac6d3c3dd07b623e26d2c8350691368e326882e9b43037c52a4d9f919222c26cec2cf0bca178445683a9060e3194021835b00ed366e4be819706ba364a003c431000e))) (q (ReplayFast.packedGroup 6 0xf746dd8e0911ad07f64e688dd0b6a07e61ae81f903f9237646e8e0986ba102a46ecdbb11b937866bc8de091bb166c1ed861f0c42185c71588b914be23740ae86470a6a257442180a51c121642718c3af109609741c04e2d8f6a36b2715c3dd07b628ea711cb070a2611f26dac76f126935b616a8db481bb03744c7413790d20f6c1ee884d109218fc6fa83af09ce23e2097c4ef0a89037606e812f026e35b45c54137825e037409b835d1c45336e2f98cda9c4704bc06e8e23026f04dc4be4b218cbe2c82711c0dd1403280409b8e3c9b1b37d432088b9021a3632500c1371c61197609180d6881b02944218348826f178c5c5412f8cba26241ae8e230cba26242da80dd081a2e2c1d682cf0606018c50089f913fe283c67a85dd0bee15d42bc88b10b2e1114464838313d638ac0228137025e01dc00980bc881b388c32e8989081a037266bc13b026602f223dc64b0db61a02206c3ad171633d442585dd0bee0eb44fc89ff141e0b3c6328a010606063445888b500c6232447b85750af2165c20e844513d61bec71980771c5a004c23d840d19ad38ce0228049070a20bc1468e368cbb388c06e8e331c7e25ec32e88691c77361c1af8e3b12a91976434861f0c4233d41d68b8b109617dc1678c650702219c133865c9b3f367c03b4e3f8b6a0d7471ec2cf075a2e2c67a838310d217dc3108e2a9c6738cc4bb4dd98bee376271cc5ad1c7138ee30b8dec9b2b297c6ca8a3a9c6703741ae8e329c73210c052834916a60ba41758571081e003a6cac61f1bea2c1c2fb8d950c8938de39182349c6b11143504ded908637b2719c5b51c632e2c2fb8cf507b60f7416783ad18ca2804715818d14be22d41c28a3b11ee187c11a88af10c9237e1ed83dd11bd38be22285709c5b3194500818d14a9237e5008a5f1476187c46f4e2b859e280418188a1008a38a646d80e28aab0004002855491bf237c51d8b0702ba1912713c1330c81389639482349c470374710c5f3171537d630f8df481bb03744c74e1f933a1eb44cc4e1d90b2215c3ca8a6a80d3166c45c8a3b1b9a38542b18561085a10944568069112d386e215847a8847166c45c8a3b1b9a108c70a8562884701bc03388ad0846225a70cc7031621385e328864f112d037606e89d89c2b15342a7889696d7198434d4ad182fe09321bec09315a107e6500840b031a364c5b583dd07b6218c46b40dd83f203741be89da9c270ba4175800e86fb36241be4e11908202945a84e0f90862c242ca8df78c5200fa5a8c5af16a12c26237803e91af166c6fb815d161107f6167859b060a01c40358a010816219c43486210c3e383c32d88b91476229446e88fb115a235c6e6815d01c6191c1c385350a7205bc00b82b703f9383e144828f052607f41c381ff01c61bec46c88a9002d383606c85d49c170a2414981fe8cbb0a3c47c4407905e1594203865c8cb7166c32d4d938b3621a430f862110ce102c0c682cf1b26064c0c68197059e17c46e68dff116a28ec41787bf0f860a3c32e840707020bfc2b24d9394da364c2a68561080e20ba6c9c89d1136236c45e80e3051e0e1a5b5c59b0816219443386210c3e0f6c32dc8b9117a28ec4568dcd084629b444d437d8b6a25dc32d86170c42187c2cd8e0b10c6364c5b5837c9b27166c16781970de238146c9437d88160b3c42b8855074e17741c1838114da0df2705c59b1402102c167886719260f6c42188b9117a28ec46e88ad1b9a108c536889b031a0c14038895d02ba029432385910a6a38262d789ca94db153c53644238a9a108c2b04d97865633bc6cb80989bd7210c6f54d8b8ac2192420e869e8cb70b3c43483dd07b6166c2058a01161237dc0ae80711b160c0c32d83a710b137de46e88df117237346facb070c7d2dae5b5879514d6074a5b5c1d30c0e2c145b54d8b90ae0e9c5c14b6b949a27b650587a7141123066e789d48cb71d3c3038a6b149a2c143ca89d513ae274432681970dda19fa283c66f04821d1a205c2cf075601cc18141f981ba27b44ec40539b1627dc4c38b6b0c3e188430b835d1b760b3c029886303f20eac1818107070507e63d1898706ba27dc0fc8305081626d4195832919de010c0de81c7147628544638a5f0cbe20fc52186d100ee27a422985a7016a141a205c3050f4627dc2da88431bda25b4032840b1436198441b82e905d637dc0078a15099e1eb43a28777143d102e4fb87bf081628ec002865b0963230441741f98f46261c1ae818b031a12c44da832b065233bc04981bd038e07e451d8a1514be197c41f8a430da216444f484530b2e141e29a847c8963261c4218e090817210c6f6896d064a1edc3d387bf142a22e401b8a4311f623bc4f482b703aa004c1014053930e27dc1ae8dbb0b6a0b3c4338a4507b626d451d88b9006e210c6f688fb11de25b42d3805306020c0c0c6806500da37d444b8a5f09621964417872b081613b43aa84e70d4e0adc32381d5016e080a029ca45136a210c4fb8ded12da219c1ed8a3b07a6261c6dd835d059e16d41d5837706ea297c029830500ca141c50d8661106e0ba4175800f07fe133c6d88897118211b441786571429141e66986590a0d014e52289b510860b3c0c582ff00a6382650d8661106e0ba4175800f087e133c6d8869d0d3e11b422f87770e2d014e52289b51086334c41486590ca6) (q (ReplayFast.packedGroup 6 0x15e2723ce47131d392e29c84eb0ffd362e6c5882e9c93152c2b04e4780a6276a722c30300c615e2720c5ab0ae138fe1968043013138ee3258a169c7316b42ba4e37850e080a719c6010ae9388e2d585749c1316ac717417382e638da6ffc53b12f137a622285769bc30acc3b588009b7b034c06a811f02bd36ee0de8c989b270ba40074d8d8e8a2fce42785d097d719245854b218a32151a500cd4d0bb107e60fc85d093ff111438489df8eee1a624aac26f0e8d014e02989df06ba2554710897a92ab277c029835d1c760d7c6c38351171621a41e989550bba38e24efc9771402014a49cc93d0d35238e175883691bf210c5f945378dfa197c3c4869a81bb179406e44db8a6e1d543ff440785d20dde3378836851f0ba454540dd81b61702029c0dd111a014c4bb41f9829a1762029c0dd13be03740fc8053051e0ddc1ae88650f463074167895d134a136c4e785ad014a210c5a98525111e101c2d189cb1c22274c37287b713aa1de449c89d1032e192c5fc440786ba21a41ed83dd080e237c2f088dd8c8237d446bc15d1166238a26dcc1d134a0dcc30084db0b2e168c2b88575139610dc043807d0c52210c0078d4d05d2176441b866f18d5136e434835d07b60f7460e840711be136c45988e302ba1914272864089b7269443285050c5a235a1bbc35d10d20f6c2d38dbb1732277c46e89cf13fe38ac52f85e10c7e136c2df85c306ee372c0c68c6493ff21942828b250c6e05444d589cb157e274a4d5c6fb0026388a46ecc1d10d226942d3835d173236ec1ed83dd10ca18b431488d71c56297c46e89cb0df614d46e984e90c7d237630085ab1c5e237246bc8430f462c943de88d713a627543338779106e1d1417582e91297133c00748d7908628645098667106e0bac174800f08da00fc445c1e90da10a3e029886903f20a3c46b835d10d221942d38dbb1732273c44589cb0df6004c7118dd51b4d222e60e8869134a02c41e985ab108616342c8846308be02b4055800f05d20dc401f885f83c60d1a147c35d059e0dcc30085d5051e222c60e8869134a0d745cc8dbb10be219246ec037129623744d58a0b032e2fac57a87c493570d746f489d110ba0e9c4ff48dd8de2237450549638232015c04648dd8dca1bc43698de913a22c844e9485f8b4e16ac4e586fb0026258c7118da6880f21a41ed83dd059e0eac46e8d8d06050a3e46b886880a7186c30b81f90aae0a3c4c3805314050a3e4bb84070c3607e46dd89ab10ce0a3c4e744b1802611f442f847e851f0d7c5cc8617059e0dcc300888b0baa03641c38383074e217430b86010baa0a3c30f86210c36155c2d58d930f4e28ec4798235000200140b984b09b27272c00986fb0b4e0d7c30f86210c2e28ec45e80371bd2297c48f89010a6a258c15b847d08fe26cc1018401038e116a4d5cdbb0c36273c1af8b990c2e0b3c1b9888b0b5626aa4efc7f7111d26ae30b86010baa0f6430f89cb134a369c4b1c8430b4e02c437d80130a6a11f423f8453083a16542bc80ab02320232203c61703f2101c2d18963130e25b44f4835d1bda290c4da8a1507b225f60e38b0092c7168c2cb861b0c2e0b3c1b9896312fa38ec445496386ba185c16783731116258c4ef8ded148626ac6db89fc911718042b885750baa1744031811900ae03e420884f1060600ec1d384d30e53293442e44078c3e188430b81f9059e03742038987111625b41ae87f71bda26d41ec8a4519de365c1958329006e013c02581c7129620bc1c387290f89101e6f0861b139e177420386170baa03642e8837312aa37b42d689730ae215d464a841109e2021c03e83a701f2217401d8a4d09a5101e1ae88dd1b76185c2ee85d501b218e430f86210aae0b3c6c9886707060e1c1d3828f10ba28ec45e88c711e6297c48f84e91bd2101c3d382350002063403b8304880f101c6de8b011b2e1bec23c81c70006116a46ec2cf11b9378630d89cf0c2e0b3c6f0898712da0d746f685ad136a0f64580832b038e024c50a883f0b21378630b86010baa174406c861f0c42185c1678dff1c7625546f685ad12e615d42b88a4519de325404384f111660e9c1d583a90062238c42e87911bc226126ffc35d1b76187c3108617059e364c4338383070e0e9c1d5828f10ba28ec4598a5f11c605746f086470a6a36f46f4c7890ef227444ea81970de22bd26dec40713ce2c0452181c71425364e30b88d787b226946f6895c880f25746f689b283fb1bfc58841f983f237a443483dd07b607f44be897b0a96177c2cd8dbc83fb38244e684071c8107e60fe81f912ee235c20389cc99cb1dfc42e44078bea17c4038859d06b621a41ed83dd10ca0b3c6dd8305032e063471988b5164a1ef46ff840691af235c4e648dd8756339246bc5f510d20f6c1ee8dbb11ad07e64bb8d93139a187c2da8dbb1b9a38ac0fc41fd83fa38fc60e89731352391446e4e3f859e188430f8e3f12f625cc2cd8d8707b229145368d97160233bc0388b8514760c140b38e149c7f364c4e685b51ab207e20fec1fd1c7e25dc722c9cd1c8321a41ed83dd1c81390e0c683049c8316746fa8e329c7f364c4bb4e3d8efe1a7a6c9cd9313992e6616783ab1731364e2da8e3d00e20d6c1678d93060938f61ed861f0c4238ce038835b059e36ec182818d084507f64bb81fd1c13273446ec86907b6) (ReplayFast.packedGroup 6 0x40162df871d10c9400e2f48848a00317cc5c04fff8826113a7fec0f70bb13fee209844a9ff3104c7ce4e43998207aa14bc2d11c85070e0e182968d9f20c436740bb86c2004c05d4c4386ba310a7fbc841106d2bc6578834e9feb02242ba4ff3806e23bc0e74ff18f0210f43a2852708353fbe16f89a49f531c047d44fed877e0b841ce4f7b90723dea7f5c7510e552f462cf8bd09ca328dc7284fe99346272462d89c29fcf0d2c7a683489fcb049c5b68fe38016023a7f0c24b0e953f6618f831b024a3f627efc2e106363f761dd83bd00613f6e1718665063e0c6c34d869d024a13fc7ecc27d00612536461894c9faf0bb47eac2ef001d3f4e1f582490fca3f4644388310e8d39ce1438e729f9f21244268769076222b27e6c833073e0e94094826f00613f2e332869e9f9318b407985d49f8f1404094803099b3154466c4fc5907e119c55f8e191a6a3f0e04f8ea29f830b6c4174fbf8c36166c6198561085a10ac74588691bea18fc09c8295149d3ef61e088569f77216442a83c316093ee652683c710b13ede2bc869706413ed63828fb383be1b227d8c76d085124261d683b307c624244564faf9bb218fc3208531021e23e27d6c6630cca003a7d5c2e50cce20cc171800f05be0b846af84f50822105436386d103d630bc7d4c7050f413e9e044831c9f4b00a44a18770968f0f6452283290f462d1a7d1c7a513353e8624c8b6c9623199c3ee8b109f3f04a408e83a09f3b13fc2254f9b8b6202327ccc5b1019d3e5e27884d09de709bc7794f9584ea0b127c9c11b01f13e46129827e9f1f1d8c5554f8d84da09327c5c59b0ac51e463c8885697f70d545fd4e9f8a123a7a7c4c66710721b427c3c6671f0b20fc3684a53885a10945294ccb90ba332c2bc4f8385223c727c0c64b1f063e047c28f869f032aac49a8f809f0f377c51d81ff04c6297a7c2c1c51c161aa27c1c1951f03063c52a4f7f83220b4418246f380e21bca7bec6670fc23bb27bdc7dd11013de60f083709ecf199c77246f38de63d9a7bbc62d08e216527bacdeb0b2a16bc2384f738c4a21a27b8c0ad069d3dbe4308e469edb02b41a44f6b8a963da62f485609ecf065c621882b15593d96210864f0d013d8e44488829ec31f3c3a24f5f8caa3d7632b889a9eb717447acc5290e893d5e3f1862f110d3d56099813510d13d4e14e82c49ea3221c40588829e9f0fa44434f4d854e07b27a5c1bd069d3d26169882e9e8f0d1c1a780a506e13d160b88167060138f63308e3c85b30b642a7882e9e8723b447f4f418c8e142429e4f3f8be6213279ec3bf06413cee65583209e7317a44264f378a9617a42b14f358a76200a799c3eb07393cc63e688909e5f16b42bb4f2d8e0a1b22795c24907493ca6473819c9e4f14443534f2584921d32791c2ab07f53c8612483eb07493c7e12783a29e3b225c7504f1b8e9e1cc278cce1514753c5e3de88b89e2b0f84195813d10d13c4e3b689951e2313a44244e5f8766397a787c6610d3d3c361dc88a1120d3c2e2fd88489e13143c783c403097532a61d68ca89e0b17cc6004f039142241c1db4f018b2a16ac2384e798c621742376c6ed1cf133ae1ee8cea9dff0d7c5c14efd8b5e164277dcdcd1df301cc2b14ef78f66187c4324ef583223852779c38f04993bc61d6884a9d9f3b3c2ea4eef87be33bc4334eed84921d1a775c6010af13ba630b8d5a8ceb19d44244ee78cf21592772c7cb1c3119d641786750ac13b8e182867b0acd3b860ad8646989331244334edf8de2065c33f4edd82a605341d048e59bf623940cd4edb8c9e19444494ed9807611c276bc0d701a6050c0af4ed58ef21d12590c4a9164212b2769c14b0bb53b46216842514a93b3e29085d89d9b051c0af4c2b833230aa765c7830f0200c2764c6e70d553b1e1e283c700612abe42b8855078a0f1c5574b4390ae215434d812916853b161e083c3190e00c427f88549d8703bc2ec4ec1873e09bc1d24ebf851605bc1194ebd95fa0e8c1518cf69d7706bc34d4eb987d20e7275bc4dd085d3ad60d787830f020c6c18f8eb3824a00c2529c19114a53ac61d98eaf8ede212a755c65105a220ba23ac64b0daa1eb435387ad10ca144423a88671d5604fc36a864b0ec6230c490867d0a22100422c4ead94be3a8223ac7ad0daa192c3b187ff08ea19f2755c29119313aa641d86330fce221a753c149015d3a963348ea38cd6003a750c5111d3f04fc51d4e9d86560a441964e9b80ca0b4c1814e998aea15dc0948ae694b7194c52d4d5f906a357a74bc4411c813a563118b249d271f2c3644e91888e309a747c62310c93a360cb86f118553a2e2a585c09d1301540464e878b52374a742c16904b208d2741c6e912fd05b60b6819c9d030e0438f88669cff17b42f78da69cfb1214207844a9cf70e9c6324e79832e2f2273bc86517961eb45084e7587b639ce3da886695bf1e4c56f4bb58ca62ed2738c83f0b1939be1008285056d39b62e385bf01be036c2f38a5483fb197c0fe45a58bce1582258c5a5096139ae7308e67115a39a62fb87691091399e2fc8e658762213242fc2e910bd398e6458dd9115939861d78e5f8ed6212a72ec3af1095396e3b0884a9cb316bc6f54e578cae0704354433f9086119c32f86ff0d9a0cfc2ca493992721d1a72ac5711ca71044728c4f10895393e2ea8e4d92c6)))) (q (q (ReplayFast.packedGroup 6 0x17128c7c817102209fa8c6c5d50ba203bc8c5c4c7006133ee1e08cfaa3130d8c16f8fd8a30f25741acc359134940b65bd902d230b215c42a86091d8d460e0d1869ca303216442a902d8f1e3b1a73fce75205a39fc8bfc7b31d1d39fe1ee8e611cfe22e47e7502d9cea39844348af90c4a22e451d902d1f9d45f6123803ea2f7079c0ec8716a2f30e8c0a580faa2ef1bfc5aa517590ba45ce1e19171878200c28b7c85910aa45b61e18adea2d345a45bd916b8782321a8b4c8891f75459e18d8bf10641459607d803102960f0411f839ca2c70e6488a51618f9e457e3e8803ea2bb19bc007515b8f9e00fa8acc07d20b9455e8ab897f0dca281a8abc6d70de226028aac2691e05454e2a6854f147d454636b8199155609a4180514f8e061f5423286caa29b192c36b867c97b30d9c5ec514b8ef21d228a4c6030bfe00c2803c64d200d451e13c81b89b3b0d9c6ce514584f60c828a1c881213a0d3a8a0cc870f3944fe27f85010af144f60d78ebb0d3a13fc7ec513b8cca197c0f75139906238ba89bc279226b04a41e7513384fa09ec19151318cc6003a874c88110fe2c540a990e8a25f29343a3512d8b1a16542d780aea25700c453584c30ba1427e420834b0d9a427c36451298a46449e2ed8ac50ba2449608e8c3aa2471644890c055015d37761f5839d054a221a680c1531a0110ce2198ddd0c8914c622b853108f9447e15481eaa23b17fc2ec511b8e961d14152824ca22f1d1488b8748a2331f346b187491102445e337911585460932889c6050c0e44467638cfc9f733ee442a4e2f888a38bc34c869d1a4e1404887c27b00613b260e38ec8a21b147c20a84d0a21703a42ea4abb8e0e2aea884c1a31ad1441e176800ea20b1fa44434fbf9866177c2a587ad1f7d30ee0a48c3aa207062c13f51018ea6266a87fc15321d943f637e86c898a3167c3778c50a1f719345d18759170e1efc33f8fb1022a099452f8621147543e637f86c8a1ef0f4c57f50f581de0e8a879c4630b1943c63db899aa1df0d644c550ed82961752875c3f121d30fbc01f50e78ca61caa872cebf11e222b2871c7d910fd438615e8822a1bf06f481e50dd8c9a225286dc0a9001d43660a78060a1af145c09750d587b20b5419850d38136003a868c7e10fca1f444cc89a108ea2672867c26b0585433605480f300c1432e0f486c8a19309e41ce50c790d221942df82950a1e2df26a3c64d1a8d43164c682d51315430e27984d2a18326fc0cb8974a17f053c1f950bd8bb6174408e80f8a17700ac30a4c3b80b603e2375c883213e21fa2ccc6eb0856166461d50b98c9642e2630c64b18c13e8e4ce8fa3133142e635386db0daa261285bc4870916140a85ac54d0322295a859c51709de151a858c3cd0bb6174408e90af89fa1852856c0a30b2142ae0ee834681a7057c0b0811f0036034a854c12507a142961f790a4a14f18cc3f1887ea14b1f9444050a385561fba850c4a9095613dc227509f829e2a8a84ec2a9007d426e06c83a4968f0b545a34f8f85e642626a4c1f51edd014e1798052897f19b425f4d258e363522615c6d51f1d1fb63ae8c2a8fd70bac69246cf823200c2365c6cf0d9518463f5803d0fd91836306802d0c2139b62a58e6c92130ed4484509983ea391a81ac6eb17612cb62d08b2c9fe31b945ee405390c2014a25fc4bf1fe134ae41a8d2a9fd719347f54e918f163a426fcc5991bf124d636d89349ac314a46b04d6f8df635ba498c83f126136d636d8db4962b20ec58a4fb58fae3ed25a8c83f16a1359e3358d669a4b210c6924fe18cde3f827c4c7dd1f113ade2018eb69d730b9c75c417384ba05ca6d8c6631b612b461508ad09ff3147c81a468b8d163fe2779c1851de53e360bc8f8c9d4f016c7534b5596aa00fa84bc1b30d3d425641e8836a12717d42b1509185aa2ada847c3d91601423600481a918f9422e0318566a113223c42a508785da20da842c62b0ba1420e426864104d242067aa8fae80cb0194182502f9ce640ba83fcc6b0ba141f641e82e707d20d1a83dc2df108602941b2834aa0f3002404650778df235fa83ac61f164941ce044907186d20c7a837c5ad011941b641c8836a0d706040f55069911a2092833c179036941961df885c96172c2c25250639af22012830c24b0e8d417e0448320a0bb16c42ba505b83b20d1a82ccdcd0ac1415e1708bc4a0ab1b5c555505392361162671cce30ac14146166832ca09f0b8453950318ca240c2826c7510ffd2f263748bc8a0970bb41ce4e6f802639bc6b750498f86219c148903ca08f14cc3d987fea08b0b7c821c843106d3abe1d78eaea083002c046503f89da139c323503d8c961aa281dc7590c9a2e8c33f83a703160c6a81cc177036940de3b388aca06b105423850338ef22152818c1670cfd40be3da88029897210c625502d8bde17b452f502b8fe61d1a814c74f1955409e2fe884ca04b17ec2138560a0471a6434f82190e2d19d633a84309a131ed4684476b8ed6212c1308800a04306a419045098a1214543ff501f899e174280ec24d0e9928c63808a30a0371b4436382110e31406625785d097070c7c02a8c7c965b0d7c5c180711659405e20b8470a02b0d3c1088348a02702ac1a7501181ee0e8a807c0631e6d40363b68848a01717b44244cf9876a33e4184500981561652803c7590cfd) (q (ReplayFast.packedGroup 6 0x126493e86950dfe1c349418c6b250a00fc0a9928ba50a00fc944c14f0b1d4a1e4de8eff12b54a1615582a30e8d4a0e1e985d10c2e054c01f8b0d0546062416582e305d218ac940c86924ff26244d0835d1312285c53b89b6a4fb003422783cd005a174a93ccc6d24f149ee2cd89f8a4f31a049288a0ea4cb0034224802d09e2174e2e98d2d82a6052c2eb45d3801234b21a1c3430ba6499424c803b00123b3c93bc57524e3046407c526586864994938803b007a0ff433282e9208549d672389c6a4e70ba47fb527180760d0c0068009089600b407c8ecea4df1b4c87b52658ba60d0c01d80090c5e174476784c10a3e03e408c926524db12642ba526b859e2cd2932c00d089619949328574a4d320e43688181106d499e41b8189107a07c2932cac5178a16b41748b768ba70d0c01e803b001a174c260851f0a42112424c8c311bce0ff2931c9f30ca627c2930ca1f1436261c4da8a1524bf1e9492ec6531fe1496e41e8c668ba70d0c01d803d14920ff4314803b0ba549665638a1e8ba7003400488430ba603e4016844924af1264242858ca4a717cc4f7524b8c5e175a8bdc61721ef21a492a4343807a0bb48bd8ecf073243dc33286950e161bf40c48837068607c291fc6811a4a266c0cb8982a1ef3b3c1c6885d247e14847f086d3083a492c87b9254a47f45ec91f8ecf071a492c1cc800d0da61744260851f099a112c24c87030e1e0034225885d05da107492952559a96288a929cc6d007a00ec00483d321e6163c2ba8831108602bc0f88089031235540c5925198da219c340924f94121edc503524b801a18bc52484c10a3e112c24c8c30a47f18a4928924a97d32fa44d04d559aaa288a5f4c98917d2283a90ec2c3180535564c48a0f1aaa3b7c4d04c5d941a28544c38c5d133d31b66368a090ca6281a8bdd23f05da00ec92786650d2a494c7678445073206248bd921ca4a718a492792518d2a1994176803d001a312c41b85d10baa20fc26083990892062438681f0a49f48fc767924f0a3e173c00684c1089612649284e8d943226145058e8d1339494601e803b0b1a210c1fd524f9d9e0e3442e923f083a3f842e892370c2e0f4c36988691a95493633581a5106e1ae40c4524b879a345a924c31b06420da404752478c9a1a0291fc62f247e49142609174a48b175c1c6885ca47f0bb491f86650d2a49147678445088e0e641c680ef20da1c5c0c48031041e09fa922d23f0d2a199431783e905da00f49228b13248e1c340f8818907321752923c00d089213c42e852458cca0bb4921c86f106d49061668a76a47f48fc1c68ecea47f18bc4488b130e261c44858862f05da3b3c220839901de17440188523033e21fc13f8831041e062291ed2371a5e48ee42492398be62732589c839162548de50f8a1b14c2283291ac99d133629844cb5233878600c2918c49309ee1122917c83f0b2548b656e85d0a45703bc09283a2a45303bc2ea92278c5a00fa912c031098e358a911c2e10e8e1dec67f92219fba43d290fc14f02920e9290ec2a707f5486e36b903ca4330f541eb8a3aa42f197c2c98591027b149480b40bd82b2190409e80bca42b07143dd86a8a16b1d8c33f4aad955a29b42b390b50ac11e461e287909e7b0b8479e52139d9e31ac2ec52118c02387442a877f15be046c092920f9d9e17646358578a41b208c40e829904d61c2c161520b8e1644f2904d199106d481e172800ea40b20d418f51cd8cbe076c8e652038cbe1b1c368870103d548060548594a3ff197c38081a3154947f62d68ff4a3f716b48f880890aea13f46438ec723f306ac19151f7914e00528fac09f0b2947ce32f87010d91368606d8da0a3e3022479751a188ce46828ecc11b01f9475e6c18a429f8b1c0c7e251b99d4a1b42816c889205945de32f9176a1d302741b84e0790a204aa680c14d05ce0e94680826f049d350e4b68d43143d1b0e3618d818c66381c43a88711b0218d431990e903d246e441a82e923ad46e60f4834f23b2161c6b350e985d600fc0f490129c0f43a436186330fd23602361c6c31c0e47c2361d0090d860fbc1f88b088d87402417588870d86404a703d1b9110e477470351b987de0fc443991b91612003c33491e306821b428f8cb1521d6220a8f7c0f5007d47b61d282a1069d43ce2d590f2a3d707741a751e987e200fa8f3c5771a4e0232523c70708c2291a8edd0090c6a476a8f2c2e903b23dc28f1c03f08d246728f0c3f1014e0d3a796c7d31e59477e3a98ef0a3bb02b48cf51dba01218cc01f51d99ee2404c8cf8ea523af366c00751d58b42167c4af4f7187e23dc28e9c46f23a30f941f3803ea39f42743664a318cbe28c28e6c7010d99472e55f80ab1d49472652185ab0a3634da8e3c29d10452a562948153152947163f087df007d470e3ea87d7007d470647388b0a37f18d405686c30b2946f6267911aa3770b7c1b18c96a373079c335803f0fce34528dbc2df06c6464a8dac753100146ce0f491b1961216528d7c6f7130146b63ed91ab8fb200fa8d4c229044e09cc16251a785be0d8c85551a599b6213261ec3611879468e36481e916a9468638386caa33f1f9c3f4803e9fb306c47ec869ea33b360c2ca4bc18b362f028cdc7d1057e20828ccc2e5232f0b8c00751958e921d140c3824c9e2f1efc78b519383c221041a551918bd2) (ReplayFast.packedGroup 6 0x4c3601d814b18d6176a985c83d2613384c41b4d2f86864c1424a91490c02180c20e803d00720aac151829d18d6176c07c8d2f10fe2fb438188909a5f1b4c4378839104631b43898d2f035609fc1d3928310962a1a982c34309fa0f342e98b631ffe11440058499166a176c315930506994c1e19e8836a60b210c821833d0b2549be30b83d324dd4bde00592eb966a176a696d28310922a1a59ac11d029603e21a1c343166a34b49758687250a4bdc21f90ff26074bf4976800ea5f71acc3f952f7966a4bac34392851a5a0d0c97d815325da4bdc980c439001d4bde97d81531a5a2cd49758687250a4b7c98052f39fba0c82975d2f721fe34b497d92eb25da2cd41a192f321fe394c980d2f525ff14a401f52eba5ee43fc6968b3506860aac1f2928525d64bd44188e53093212148ac857522422aca97eca79001d4bee1a18b351a5a4be653c901f001d4bde6968b35079a174454a92f58e920e642ec52eb855628dc0074d2d966a34b4343928506864bac6b0cd6125e3054c01f52eb966a34b43439285253f43b468dcd1b007d394696f929f089134b69758343166a34b487f92ef25e2002c01f8ecf0a524a749368e50a5e30d0c59a8d2d21fe4bc4979c437001d4bc672985d901f200b40158ffb22354b36525803e9ca33944966844aa5df17442ea8e53253a49b2975c343166a34b4155928516ce28dc7288831001e1264242857500aa2aca696c3cd1a5a2d9c01f85d11ac214a47ff92cd805e445a94fc02f22352d9e1558d85222d2cd61a18b670d2a2cd49778687253e4b3497583faa5df00f4151829d18d63ff42ec800f071a03bc21e92b0a5db00fc2908ffca5d71a1c62552e994f249142e852e7a3be391c4e189c7138a1e9c96c4bf785ca2fda972cab513820b3c1d68e811de14b8e50d89b5142a316c4c34ce1909a17cc6704c81943a288c4f58a211902285a970c86923bf27248ef8a22a003288c50e89f9200228827f4c9c11fd225d296fc4f10822112295bc591256e379a96dc9c10f5a271296cc8671392477e50e8a2123be268294fc83b0c5648f259ad2cd16ce1a1c94f834d07f200f46358b3510ba176408d80f905d6410a59ad2cd253e0fe401e8c6b06860a74151834d16ce1a543438b35087e111c00792db11c60cdc2ec92bf01da4b6296dc08301024b661e592b184fe00c259ad29f069a210c96c929f2562185c1a192cd07f20a74155803d069a2d9c94b888d10464b6c59a8a1b14462f2c50f52db8932121421c92b50b252cd630b92cd07f200f4635829d054e0d3434a83d325b64b7c052834b0596176406c8b34a5bf007c11092dca5b70d3419a92db06ce4b7672389b8a5b70dc42d987011656164a96cd29f16ce1a1c56a834ca5ab185c96a52d785be2e0c1a552d587a64b02958d2cd253e4ac41fc52d3a592276a968c9c30ea62712967ca1d0ea6288294fc62b253d4b3601d8c6b1a594b2e72389c8a593275455a89d2a53f4a7c2ea85d1029631ac963c03d07e54a7e5b38687068620f491ec8370baa174402f924496cf2d9c1a1921301ee49142e8838d10ba43fc1e9841d247a4a7a962c88d10461c4291ec3eb24794b0e1f4861707a6107487b52458822003a5b3cb6721fe0f4c922921310aa4a7471984991ca6174430b8875258321a44ed52bf85be0c7a95ed0c1131943c68788998a5770d541815265936e0d544d05245a4ca2d9c1e9841d253e491295cc8430b22163401f92b7815611a400752b58156003a959c9c51de22672958c03d20fd4abe50d92ad8f6e2852955d2971805499631592649a5f48d495492371a5e3bc2954c9c3137e29844e252a386d20c7294bc49509ee1512932cb67248b484c0a5929d0ba213c4208926496cf2d9c1e69297248a4a8c6968df697d3283c50e864d17d14a9e2ec92a581ee003a94bd29725472d9c1e683d307d617642e8838d10ba107494fc61724dd2d9e1e68d2d16ce0fe41e68d2d24794a5e1e68d2d07a61074369929722f6174294bc3cd247b292401f4b6780720f342ec923d0ba24a5c1a68b670932174c94f52a1823630ea94fc8430b2630ec08d885ca52f21d442a523d879a174494b923ca53b015c938529b971227ba91ec41d24794a5e14e82ab2526107441186d307a621d48bd4a87941a286c5438a1ea52b34bc4254b67889a11440058b66a527125427b8450a50313dc4114a01805a00bc1e745d3890a103c2264343868643fc01f85d324ee4a5c50052778cca1a549494a018ba6484c1c6885d068631ac2e8861721fe00fc1f583d3083a49ba2e9c343140243fc01f82a305564a5433286950e8e49dc63592130ba2174c06c811b10ba2c3401f82a30cca062441982ab0af6359c17482e305960f4c315861725021c2c59a92599446496450a4b3590d2272459a89a0a4ef002493b9212a50734bc9418a0ca533212c4df83ad132d4a5694a92978cde4a1294ac03914020034004921301f249c40169265a4da112a500c343001a280493286650d2a4a3c949803f01ea054c2eb8c6b098e092c22487470dfe1c243f9529385da0a9c948c24503114a3e1f5928d87da00fa932ca01068610741e692650ba14a0e50d8751143d49960a9803f07d6499442e838d0bb149f65078a1d14c22882932c6d307a63f848bd4a01801a00249328687089e0f340168a010ba149961a19265090a))) (q (ReplayFast.packedGroup 6 0x176c6b086171e3e21a493f4f1f87ca0b9c78f4d1987d6346401f851b24df176c08e86149db30ff41c492c30686177420e8ed924de18048bd52c3882610443a59285146e0e642ed815325fd49be1a184fd08a2126476c8389081e0ff4937928b14d60f0493cc88f10ad49be1fe8389261a0d0c27e845109323b6420785dd083a1b4c9378e71266149be937910387d618bc01f4ed98712104c20883fd06863b648a4933b220549464d68355132d440e1a18ed922920e2421b93490e2a0b0420e83fd0822103c300930d24f20f4c3699347258649542ed925107320e34881534986863b64300841d07fa0e24208840f22924c3493c8413267a4d1e446934907f54cf61738ff6a4f31b4c1f58d19007e206440a851b1626176c6368399071a09fc0c5868113a13b661c4841308220ff41a18ed914d649e499dc2430e9549e676c83fd068629ac27e84510e0612649498389081e104420e83c11a321b4c99e83d305460a7493c827e9db33b648585279831649e293bd18f04fe471c406915b8a5600fa76cc3fd0712104420792931a32104c20e815324de4a148ad8a369a330fac1f6803f0c5e1f64295438987fa0d0c27e887d1a3215bc8a4933b268e4d4c9ab8687088a1c049448ed90d2a1a1c1fe834309fa00f414e9277001e0e2407b80611832162441b53578686346499d84fd268e4d4c43e83fd083a39f422587070c0245242ee917b251220c49ab5359941e28846078a22a6af452499e82ab1b0a17242c653538e161c3c2255347a68e34641fe93530d0e11149aa8716a61b054c9865355907e4d429a9c34307fa34648a485dd0c024d1c20e871322f6090c33387470d664d467eb8836a69b361c971886710d22be4424884d21e20ed49a7862126994d3e5088983248226c29a6c75f26971efc47c527f936e2684166927ea68f0d0c68c860107fa4d1c37e84450d0e4cec43e888d26923b66625933d1db20fea9a4c03d252e471a9a3c34309fa112c24a8e7d26763464300887d07fa22348e3933ca68b0bb40db5343906a19bc98e5341807e45842668748a67b4cf41fd814f02a6163a99ec3e71bee379a99dc3431a32180443e83fd07da4cec99e870b11224cfe315928b154630b299ec3fd07d20d0c43e8d1907da4cec34384450042180c0af856f09fa1a546b0836b01ae20ec3158bc516ee164299dc34310fa13f499cce7d2515343e31787e31a1d4cc66368d2ca5e71f343a3528b8c5630c26b0c2e125e534661a1887d07fa2d8c5b68687090a1bfc38687091ac23462944d28504861d1c3a584cd0fe534665b19289250a346494584cd0e960e642ed5321829e00fa944cc4b25124c2e53583c125f7223c70e528987a617749449260a57326c43a989b2a513212496492cea4b3223c5574fa194d60f0470e4d619a5e0d0a1c4c395071209fa697c62b26150ff61a18d2f0d0e496494283fd001a358497543fda4b234bc343928507fa054c6fb4d198b921d1429487f290fb15a47d043fd90fa49646978687250a1a541a183fd0ade15a48a4834d250a4cc496e870b25f6346495c43fd96da3e842428de725120ff243ed2591a5e1a1c1a193210b9221f43a2533786ae29da99ac8371a82481a997c83d15a94c8692c8d2f0d0e4a141a1883b106e4bac9858569229216440a7805d1a32003a975c00b099e4baa985cb6d1f42121461852d590d227ac5fe8a20a4b3496496a862b24b14b4698592d110914c6e30a919925cd4c664de89f900a6264a985cb8b133a2e044cd52f78f463e1292cd25908224bdc1a152e7824e04a419052599a5e0d0c997930b264218042b4856f0c06111434a85dd07a64b9c38b9259263211c498d531980764c6292cd259257f0d8c95f52e7869a1c04300856f0d2a1a1c1e9933125cd4c869858343265e34bc37e9320a667391c4e189c1156a2722990c601088a15a4301932126354cc695f833715a94c86238803b0a324c82985c343265e15a43018d2f088a1a1c986930b26664cd49988c30a66b4c341a18601107222441f982ab10fd4cce1a18d2f0d0e4cbc985930d0d2a4ccc9639296a66745243008603261a0fcc01e82ab05460a74635882304fe176c43783cb186e03e2998cff9178a314c2ed532f86862db47d0848518624cbc303931aa65f379c27e8615023a163c0a785db07fa00f4635532d8312003a92cd25925b23e8c4248b8b25b64b3a995c2a3053a2e3413f532986ca4afa97dc03b00724c9c174866f0a0e4bec41b4d19848200fc3378d18a64f053c0a5800f05d60182988c9d913724c44992c3ad131d4c76030800ea60b271c4da8a1512fa261a697c34309fa39f4697883b0c56163424c93049a5f34bc1a1931d02a61724314932396ce00fa98ecd2f068613f473e9305093216346f3858f1062053c94283fca60b13f42288e530c0615a498b517ba506212491b4d2f8da610741e98d2f06864c14300917b26394c861fc888d238f0aac8e3531f9c8e270c4df89c7257a401a98ec343260a13f473e86030ad234bc98dd3171bce163c635814f263300f41fe53178b1e4c5661d85da9a5f18ac697530f8c921b446364d2f868634bc005841125d534be982930d0686452430084fd089634bc98785dd07e620f4985931524b61f9c2918bd525d54c5638187d90ce221fc0c3817d102e09fc989c3a7262321344ec530f807e) (q (ReplayFast.packedGroup 6 0x35a40c59187060a267c8688996814f2d8c22783cd005a00bc2ec8c3b1a9a0024053911aa7331f946c2539783ae062295dc9ad2576265a9c6c09b049a4b0c88e93950e2242c4220848509324e5c2ee856f229216346f3883110664e7c9c69398a743067c0c4539f83560c841d3826f0e8e1e8c426939d938e324c5114f9982be3e629cdc0390fe64dc29ccca1f142a288c6b98ac6a72f1744266857525de4df401c87f2a72b026c12692c3223a4e4e78f8710a71b4dcc5bf8c01137d4dce4e28b8b13394d7e3f2823d0e8d4a66079800ea23b1c1c68886672532394c225935b0e8a44743f0814d007d32f641c8cbca587093404d87190e26471624c84850cce344441f8e710c5a00fc8e287470da208f456852998cce34445b1844f079a00bc3a581f922fa446a6a3c62b150d34b694192370cfa4a625d0d283109648da543c88726ce1742126c09b068610743698ba11a5a093420e86d3150e4b0c90993730c2e053424c856d08961c440168c3b18a64d7c6a39254a6ff11d44eb4d47a46e1b4c9bf8d46a5c34c944254d479a8e4b829bfca01249b0c7410c8320a1ef185c93e908587fa2192126c41d0da60934696c5dd09fa112c3839330849b2a1c961824d09324d1438887e91072303e4488880950f4a0c20e86d3089a1c1c6368d2d150e19f49294ba181360d0c20e86d30e3212642428ba1210a4dcc2b7914921ee391c93a89bf138627143268c0ea1ef1b4c92a8713249a39c4917800f0c2e02ac87b524d85c649340d292aaa6e74b0c90993790ae94d9e2918c6aa55709bc19050858e2610743698b63089e0f3401685d10bb207e430b8c3b18a64d7c9b34ba181363c7c38c424da586484c2ba86312539026e1a1809b268e2ee412693530e1e00b4278935b0bb24e140fc885d0c2e353402d8c5326e63212126d0852706121424c809b268e40cc42e880b049a11047198ec7024a0f24283826f174244ba126d347049934661d68384974320c4558c59300ab0154007433b8cde45f43a3424d889e0f3401685d10bb21d146a6805b014f20c42c9409b9a32421420e824d09fa2d8c2b7914908964d4c24a8703174200e455887a32556173439e874126fe4cd419d8833001e01844a780a701360dba19dc2e3034a062418f833b03e14aae955800f01e6176c30b8151271e0b9403052ab8cde09043a54ab1974222349b885071046003c135827304ea1d1c41a93430642029c55889d8974322348b0882304d60af43a484cd007d093668c908517424d4c387802d005e13c49ad85d903f2353400491610e92093401e82bf25554dc607480f326f543a61a7834721d2003a5d0d0852706121424c8ba103f20f342ba862d0baa046461d858e974342148b0908527061c0c68c939309320d0c3698ba1088215d49c284cd271a19bc3a19371007e07bc01882bd05592e8620e844f079a00b42e885d90e8a353430b86490082356c5d05393a10a4e0c24284992723384c9c3538f9c8e21944e4537f9c8e4dfa9c6c74722fa4e249c5c23d007d4e2698f8030a6f74dec018538790864dac41b80ab22b94e162e893790bb14e0e72987150f962f6a9c0cad1069d2ac66c38ab126ff26fc4ba92bd08f62702558c9d112ee2ac44c7537d8baa1b3c02b937b8a0e003a9bbd29d06414dc6016844f0aea4c7e040800ea18b30ec1a74c7398e64312842d31f268e4d849bb849926f6113c01783cd0bb200b46a6800904a21c0c387848506864dc40f7814d0c5200fc42a880b21092e8650789c9142e26244db89f905aa071c1ab882f0d0215345d0903d0652063c44b851324314dc69a3937126f7484c7199379829a4a729b8d34726e14dde98f934726c2185c68c83431ca6112c2ec802d10ba353461d8c8500ae017c9b9d37326eb356c4ed5373a6be1c541b192bf04160d129afc841106e1ac41a752ad9a4a4ab4432531fa6be34641a186d3263e1c0c30b841d26da4dca42fc6290c5a210c3f5803f10be003a9b9c41d24a94dc622783cd0bb200b461d936b9086164a98fc617083a1b4c729844b089a4954016911d1a9a30ec0a6805f263e1c14314803f26d64dbe42191eaa63f1b4c9b387150da621041a786b1186e4c7a9b6c86513aa27443db8d2514294dae9b28d4710d14da62d189baa6cf495487bd0f71a8e35ce4e383d91369351e6b983d91a8d4d964e38a15143626d49b1c7b71489351e6a389be9ae735cc4d64d479a8e270a6b9c9b11ae635129b0c5d125860f329afd0b125864d762ee9356a6b7394c22584fd0ba14d5e40c89d8a693065c4cf53478c022d8a9a2c62f261b18c401f52ff8bba2062961c5d125de440e01d8c6aa10b205c1564d199a323c7e24c848525153b6679f89f29a33394c22584fd210920664e88b8713a90ff61fe87ad0f4e28421feca130f6e28621c4c2e126890d0e1fe834309fa0e24208840f25864c3476c86950872346453583c11c3a4b5401f88190a92223c88188730a5520661c483fd25864c3476c86950686346453583c125aa00fc20784110c52206268cc3891db210fc21c83fd25864c34208834309fa346478f52d585460a7413f527793aa1d4c4eb4f1f8bba0f4c30a80ef0bb6185c88192d49033176c1cc838d04fe206493b4d199db21bf41a184fd07fa0e24208840f25864c3421f8d190e161a5400683d30c2a00ac07781270252) (ReplayFast.packedGroup 6 0x48f64328d9393aa354e3db89d29a2f345c406849b0136364c9398d530d2a1a1c91e87012792276a91ec717107e276c96e91fd06de356c30b923d063e15b48914d53a4e6354a916d22d20014f2e77889989aa740046a993caa79b337c4d953cba5be17429e4c3fd278f324c4dc53c39ab6185c2eb9377247b20cc171923c9aa7185c45bcd53116e270a996c3a700c60c82939c6d30dfe1c3470783fd15ba49cc950ce471fd149ce24284990d2a495c41985d525424dda707ca21143a285c4c4925f136d364e68b880d0936026c34383432786383c38b884324e602ac6c952739c264052916c3fd2459383e34383431c1e02ac939800e9c1f4cb470753c59c260d3a9e1c8430dfe457c92b53bf938a014c4ce53a39386014c4cd538780b6003a880d10113394cb6487884103d2003c175834ea2bf185c84289daa0ff270c5d689c09ca3271c2f989bc9a2f203401d8c6b03f122de5e589c490bf22dc45e480d901a026c3438f5b0936457c42f480da70e026c3438d171eb6111c24d885f0d2a4a5c38586fd007207c40fc888d1ca220343a0932d01e641fc00783cb05c606228afd29722be4e7e4468e50a73703b42ea538781361a1c958ce132085394690687469a2f026c42f87090d0e4b7c72887450e961f3c0fc917c950f30744c5485f81361a1c34a849b150e217c68b87011a221bfc958939ea6eb014c9c352b1a5ba46648b3507fa6e203a43a092b09a2f126c42f8a8701361a543438d170e2e4dd42238f5b20fd045e08b8c52a71f0eb49c3ca45131541fe9d18471270e41fc4199199271e016402e803f278a2d4c0b0538f85e200fc0c2818106760a7c13f93b7006216b49c6c0870ae941fe41b907f0afa00fc2ba92c301024e340188741053e09fa9c3c4712746175494e85750b5a3a9c2ca883320fe00fc07693c29eb713347ad4db785aa0d5c6db537ba6b2219268bd37b099a345a9bdc49b0136110c42f870d27462a1c34a868726f6185c9c392dba596391c96d938ea70f466418d832106de021403d8031007e08f4815537b88864e8c24284990d2a1a1c2ea92570b1e20cc02d907e90bf217c04d868726132104984485fa77e2a1c24d809b0d2a1a1c1a1871726ea111c42f856d270e4dec9cd8f59899a3d629cdc03f0b5a05849e2537b807600e4709814702a205343f9806102564dea9c3c5d11ff2210c8048d939b2620da42fc575270a13347fc939b0baa4dac42f8333270d4e6e9cd929ca78b4b0c2e7812b278700c411e82bb04fd4f0616f836306354efe24d809b0932121438692dd05be4e1a9cfd2df03f24e7a9caca23183a26d29bad2df089239443a2874b258600b4004939500761fca79fc11b18a52a1e04d868707962a1c767d19911752a1e1e58a01150e126c04d86950d0e19cc3698f3f0e2e11248cc81f5079628041d3871b106e4e8c76780830aea15f42ea8d1b02360a041e7825504de1d1c3d1939d1096213427685f9116a24044a0877126ea18e415a88029d9f3e4c767907e9e7f026c22289d9074e3cfc4e652a18baa4a842c753a380764e6c996c62d0ba941fe815917d001d40ae3a3909d26592a1e04d83cb189e0f2c16f8a010936026c34a8687150e112438b92bf270a049404184cd079e09bc9d1902a950f0f2c16f8499090a4e1a24dc09b0d0e2a1c42e849b20fe4ef408d8c5317894ef62ea85d90c5e31aa24dc62b09354eee1c093b98272038a24dca4b01362a1c42e83a710aa1a1c1a185d5197a174408d84f1187600c4763935f04de00fc897814110d620dc165849b27654ede00f836d0441126e24c849b088a331c4c780cf139a3bfc4ae437f85aa0dfa9dac80304c61ffa11ac38507060a3411a534781d200c2543ca870c6217541a1809b20fe052465e803b268e11149d9c471158941fe318803b20fd39e6318803b1cf217542788c6b0f9a4dc29d4c03f01da2b2e9af8030950f20ec543834311222b2a543d347150e292c94b809b0d2a1a1c3e6874727664ea42ea886d24194ea63e6833b274e4ea46b553b3950e1f341a18cae950f0d0c3158a86a7630dac06653afa32e0daa543c83b150d4eb61c1838507aa0f5c1188a3ca75727c44d48c0512f54ea69af803ea74f03b4007487790ee17429cfd2df26fb4b0c01f53478c5620ec2e8925725bd4a1e943898ca38b47040cd424d8aca044c2b040a7807e359c007409b849a4d1c04d8855111e09349a380a703f20f3472984991c66018c42a803b18d6131c42e83a709363b1c31885d526fa05040a489630e7a21ac4c780d5106e0d441658302a23b20dc80a866f00a9029e9cf824d268e026c88e871109321214053885525de18ac44740a7a68e0f3405385d0a23b4e7c04d911d238a1c629d2c36f129d4e7e9cf824d268e026c844539f849a4d1c3159360a72b03e48be85290bad4e3696184c706761d1c11e9388a5871d14152874a9c770d541af8958849b4e34316809b049a4b0c88e8711271a4e5471d5359a1a21eb44d98c1d138943464e08c1d135d38ee88e8629007e126424280a70882185c20e86d31c7615d48a485c9047a36143a587a30c9221949ac4e3b8c5200fc868939f0c2e08f43a387a310ca283c71d9358a74708f49cb800ea1a34e7c018808701160204868539f906219bc55850d180c600fc00790d110660ba48908592a1a34e1c639800f0676))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1c176869522be32fc9a4810503f24f5c314922ca7af075c6fb53498ba2175427880ef006132fe17686d3262606f465f83fd13a62ba44ea4cbf942e287465f8ae8a2bf1a1c34a87170886457c17685d10baa31ac077803d00624c4c6a3cc4b03e1344604d86870d720bb45e246b981364ba408292a68d67026c1a186b91a223df46a393490d660bb41259383807e03d41d253498e061c149c152fd87822172359cd4701361acc3838e53254d1ace35c8d470136199c1a1871909324bf49a488330d664a9c3a384f1079a173c12180310aea04941cf5349801e484e17788369a8f1ae4333809b0686351c1768d7b0d662cea6a3c6b901363df468883431a8e4a9c27885cf242620cc1cf83a504de00c4092803f02a24c72909cfd51675351e97e809a8d731ae404d8d470e064d6c72981f905921c147fe800f089600bc0dd93489aff28244cd89831362065c5fd4d478d72026c1a1841d0da64f5c90980f71a8e003c9ec870721124a0c92a89cb13ae35fc4ea53db8a4a14a436853d985da484c077841d0e3211040188ba1847e0e741d383c11741351e41c8d46a7af1ae404d82c9089e11341e6802f0e0e3ff40fc85d10376003c9a4c629258b0bb4335922d03ca00fa35cc09b0d0e1a549629213088e03dc0778031220e20dc35c800f262708fc0c452c58dfe026c34392df1ffa441c45d52ad84160ab26e7d349130d32fe6e789da901b20344fa4b4984960e92164c09b06860b841648b4909fa15bc8a48fdd197e35825a4c09b20ca0b2420e92ad093215b49898e5308964d6c7fe84f71692003c170866b24392d261708715273a2d240d0800e96931c5430b86d3063e087431592c5169249529d7d333141a491c50d533390964cb64e8931b8eb22752989c69525b7111c6b052ad81360b242ba8083255a3a8c9aa52ad859215d4041800f01360b241a18ff50aea022c04192db262613c42e88441003e1c540fc931b0c524ab2989c2e126254b6e98d82e10d0e1a542238d6b1fba4b6a98dc2e126361c442209312a6370b8422393139fba00c496dd31307394ab617081a1007e09140eb82bf073a0c541104b638c2e307a164c09b06860b2427e8b6316da3f7457e80f726350b261a1809b25b60b841648499089a1a1c90ed3330ba13b6619080cb0635174e2f989f285934874227802f0ba6113404d834325b63ff476c87030e0e003c0fc82c91ce218a4170866b007e0794122932d05593b6690e809b20ca0d0c96d8ffd05c21074369800f1fc24ebc2e881f90c2e18a401f8245073a0e9c92a93d5255a3b629ead24f10c935a601f922d1ad24f4e14d8822a79f00fc0f1922ca75f48742e9928aa523412447c521d813648743439354a45b4a4401f521d8d2a1a1c04d834325b63ff483282e1245a1c243858449005e13dc9e793d10ba218a490e87f51ad2003a90ec88d241a487441193af001d4f467fe939ca79f1c241a18f3ea75f0a6c0c4534b8f9a4892916c09b20ca0d0c96d8ffd269648b49cecfe1001d4dd63a292c30fe54d2e04d834325b63ff479f931b8d2a0b842218fdd1ac20e7457e86cf262708fc00752db85c213c41e68fdd0d2a0e7457e8d6101ee1b3c11f9244a0ef41dc50452b180aa3f9a767c97117ba262a697d385242631ac602c03b253921f62e4888726ce1f943a082c704fd20362f98a1e893717cc50a409b81361a1c24d887d0c022db437f870d0e12301430085dd083a496496593bf2632391c4ba89c10b361eb42b0882925622032602c49b10fa1804697487d90fa026c602849b0d0e1c042ee8ecf275d21f61a1849b10fa301441c928b0d6a32ba602d34b0936026c34a8c050e121c2c5b6856f0bba4ebc2ee919926260c82602d34b0936177404d86950d0e30145b687170ade452498892bf13b64664190826f27921d1c5c687a32739301643e85dd0d2a1214222870d263649d4602861725b530162c78de7012631cc6c3937326ea25d44e08c0513454dd65c589a113321eb49ba53af9ba649d298dc4fd26354d2e1a1849b10fa026c69784451e7d434617293ae9e7f20ec9458caf0a4e11c26e9c84d1a2f4c944dc4b97a4ee2122406cff11345126e04d849b101a21545cb86fd111d2e5e24d8dd30136203442a885d0da6345c22392131d8e046c61d888f0e164b2c9508e47138627043db8865176a185c2298b969a2f345c34392df111e1c2c4ed85d90ba207e430b8f3f20864342999c57d106d374e6e9809b0dfa126c844880ca65b1acc41b4f6f9ede26e26e9c09b093620346e9870b211131261168c489ba7215442e8d170d0e1c5c69e84f11d8e4b7268bc709111d203624d809b0da6203468b87090dfa1c2c999932d083a4f3c95091fd27a234e46ba89c1142a28444d789e31302259c1ec82d51cce38c46e98a451e2a2be429a934aa7a310749e78db70f6e324c7f453cf9392288c50b898913d626dc72391fd06ae168c0e382d512de29dc0098c3d07ae0f54298820308fe28ec733825f0a6a297a996d3330136345c38586fd0e12203424d8695265a4b7c5d590d1a1a2307c6dbc9c3130636dc4d8532d883a4b2c8cc932ca667126c04d8d170dfa1c2c40686d3064a4f3c7239333138625d44e089c90f6e194c432813f0c3e485448553cf8136210c3438ad4a65b288c4fc859b0be6159c996884c9db33b6450d52738c2e) (q (ReplayFast.packedGroup 6 0xb2622780d70ad213f48008e7d0b1a20cc4188de70c0245241a1841d0da6026c16493531f9a03dc2e6800f267608fc1ce83a718b9400606b8601229215a422784fd06861a1c34a84450e1610fc04d8c4b2002176c07b80f5277a20cc007823f031207c4446803d245940062e68ff91f9a1632546c5db26ee3b041779244916f09bc3a5488b92fe41dc4f0444fa75e18ac1a180d70b964004535844f244e2a348708413081e185c2ee841d24aa43dc41f90f70c2e49f445b88650f46222a92ac43924aa1c0492c92809aab0a946aa5281a596391c9df8bfd1375495692a908517fa27aa92ad085144143869d790e101ae4f0c27e928108a21c0c9144a8d87822a32870c0d7200229ac317863111124a5c01f87db21c140069e193af089e035c2e5861709fa17741a1841d0c2a04a492a862b244e45ec209840f20024db49e7870126fa4efc93a8b8127454f3e8429000a6db0e8415082a51f0a421292ac0d709fa4f0c9d78617083a1b4c315928108a24954381936ca5034ebc3159280a787035c300844f087e4d749d7c44f0826035c2e492c3244d113e06b8343013613f42e58fcd275e113c9decfd70d654ebe2e5914927274ddc7ea8ec0a6ef0bb411f83a4a44f18a491344358be626a206bc0d7082210d42e852a79f264dda6a3c9e5130630f44b4443581ae104400584351a8e17640fc8f9310b945762d189dc9a8f18ac06b8411086a104c601841d0da64a9c6a3928313aa35366a289d09a8f035c21a841103f2104c60185d900163534953802b081e4574382888d1a8e00f43eb929727a63e12956c8411115457630b841d0da64572953c00b082217640fc8f930c2e104c34a843925024a9c38089db03f24ab462793c2a6fb313c45b52ada77e2f2c9d152a78c2e48f464052818c2e1bf490e44358c56035c20885d9086a104c940885d072222ea8b8c85d087645c2940c0d70822104c60192298c2e487691e89da9aa7354c43244358c5610d26a5d229231d10d606b84110826300c30b841d0da610d490e92371ad2352a91fcfdd073948a61c4839ca43b10fc8008dbf8c2e35a66df89d4886b223421a4d5585423e125f4c1dd05590bee1aa82fb178e269a5f3c23b255a09fa21ac0d70822104c60185d901de07e41a18d55086a1c145f482e117ce0e9c6b44f5b934a39e61ab89769ad34ccc4ec4d47807e0b0c8af4be788260e745f382991eb52f9e0068be7049d2fa621a80d7082207e436985d901de104c6018d550e0a0d0c5f483a7083a4ccc9d78dcf14192fa600681b70826103c5f4803109ee4cf46a387d710460a6414d839d10661b426a3c00d007e093c0f5839d10664f6a5f4c41317ce0af47ad827e97cf00fc8af826b073a20cc173906b27b510d606b84110bb207e42098c031aaa03bc1a18be705c22fa421a80311fba0e7411d826b22be00fa5f4c2e10c2e0d0c20e86d30e2a18a401f82bf1eb60e747ee8e791ad12f9e06b84110bb207e42098c031aaa10743698be70e1e2fa430b8d4697cf035c20885d903f2104c6018d550c2e1074369871524aa18a401f9297057e2f9a8afc51b0a52208a8aed23d1ad140ae3db89d49eb708ec1529281006139e627b8be69aab03bc30b800b0d2a10e421f870b087a00840188629007e08ec15e827f074e3f741c880910d664a5c7668823108615f42c480cf0f4621948af4c0383f23d6c9be46b38d0e20da06bc0d701360d0c359902b1aaa39e4601502b9fc2173c5a44e79a54e315641a85cf18a9355606b809b0686355465ac2ed19693556359809b068639e25d0cd550b9e2d247ea83a5048609240188125001e2e849764fd1a6ea173c7ea839e9cf34a9c2e78df79fae0e7a601cd5509e2173c5a48fd51aaa173c7ad8c029aab17641c9874a96930bb45a44c03874a090c124922900612e860a88060951f18c417780f71e424bb2359c0d701360d0c53c85d10baa463426682430d66090c07a8a79151e09e48ae902a8d731f347e846b3a20e0e72226c2c31045035e5d086b901ae026c1a18c03020a17640fc8d550d661c3c226885d1d8a0e4c40588171bee34460eb82ac8d67300c30b86b31a22035c164841d0da62fa4636886527aa43c4340819713021edc4c14d558136300c08281f90d720bb41a18d55073a09146fb4d55974235549a9802f0592026c601810527ae17626b4ca0f143a34945114d559a22035c1648c030d661b4c6368d550c2e10746a34c039742344404d86b905da035c1a1935b0ba24d2424a9367047e0e741e082751805351e63693d5247e373c3404c5d93a231746928d7e97431acc06b8d1101361ae41a1841d21ee2e82688c6b901ae026c1a193bd01ea34446a3870f1ca6292401f87db048a075c15f82ac9a8f035c3598f1f0e29344606b86b327252e86176841d17424d2206bc6b301360b2420e86d30d0e1a5435c800905da34443858709004239e46a3885d074e0f041e18d6b26923b3496f80910bb207e41c98189037a18a417693cf06d6487406b915f13a62eb44cd89f3165a25a26a3c6b30d0e1a5435c8d110e1639e404d8d47020a07e41768629252e22346b453d781de0f428afc9a1136e27e44b782cd1dfd351e17685d1269231ac989803d1a8d39e604d82ed106e39e48af862f10da48b694b8d68a2bf0bb42e8934918d608fc01e92669a23026c35c86b31a22) (ReplayFast.packedGroup 6 0x213242fc86910ca0a542ee9149109a190412a90808a6342bc4328869052a43c422787b7142a27c4457849b1c4d113e4348865052a286c4f289f30be6420c5c440d58e121c2c04d86d301aa113c50b8989143a194c90a89eb0aae16d443e89b7038e3b2422b84550a6247c478f896f1f5a29fc61e4531942e26244db81c706ae268493f82cd20a22adc09d804f10bd113e06a809b089e14c478fc2e1001203dc53c80831a9617fc0d88d608a6314c42ea85d10af23eb434f81b103523c7c3674531a29206c47c8444f8e12035443e870b0fee026c3698d870a62278c5088999135e0b342d18fff0baa29e4916844e9fff26bc67692e3133233d450885dd229221246fa82550ebe3ffc9a6522d9e5e018c8adc30503163e42227c6d30136456c229844e8a6321f42988d7120ee168c62d89a690fb312c331866510fa351e42190091f5914c62988ab5245a0f4c17780f714f2322676091488a63361c4c189b113364d3c16681c719da0f7c19680930a6216b42b88c890b2114c64c189e512d2351c00981930a62080c91fc8b911f60ada916cbb5156a114c1e98fad0d3e24f48ae915b0b5a15c4644858ca2bb17541d082792291456e4b18ea70af21654644c5dd191106360c682d1038205d287ac4c9001d42ee264803ea16300bc85d50af8b3645727ffc3df11f13226418883310861a7c49e92e3109a21241d38269073a0f4c9a64c5d9912483206ac7090da603542e884af18b93e467d6869e9e8f00c478fc4c3001d31761b98be793b64b244e9923d10c604fc4ea865313962ed45d687330e56115c148816f04ba2cbe119803711ed0356384870b01361b4c06a8b2f05c220dc33186650d124b9c30a802f254a352a597c9db01aa22345978be7188b0f4c9644be785ce34841cf839d023a185401784f9241a0a941278cc11e8d2cbe69085dd25c64b2491e89d510920f4c4e98863027e194c4e5844f0ebe2eb4229845708aa0a442ca8c451f5a2cbc1768fd70d3e06cc20d84c321752cbe2da839d045a1ccc25d80d79186249a06ac021106220cc06b88430d3e062c5f381a91a9603545978c5c9a97176c2798fdd0b032bf41d182a3049d035641880f7023a173407a815f01aa16042c5c41b001d0356418800f0836162c067831701a92cbe2ee836f25c621341d3831d024e00c404784f3165d2f9e418869f106634845f3893d21e9317650b898913d626dc4b781c718792f9e418883310861a7c49e8a8d073a0f4c964927e951b09e41e8487d9ff21266597800e889f2ed44e9434384f20e8206bc83110661a7c0d8893d04f20e741e992d281370b2422780d709fa026c41c887d0c020d0c92b84508687026c2278343059220e4441887d01ae214c3008a6b197a221c9b387e71ea2441434a86ff0e022db4163800d1f22125601f80f50bb5026e06b887d0592126404d840f0c0e113c20885db1876002c24a449981ae21f430082c9089e13f45468e7d09312a3606b887d14d60f0416486fd25f521f606b84fd10fa39f4164844f151a15a47384a8d90fa035c27e8e7d0592113c24cc451093239c243ec2c90d0e21f421f9355013521f616486ff247d125607c883f159d0b26164849501ae13f422884991cfa4a2c1648495079a035c27e844f10fa181c22884991cfa4c5c1648495079a035c27e844f10fa176c53592931ffe39f41a183c1267603d454687130c2214ac01f82bb17cd2a361648495079a035c27e844f10fa176c07a8a6b078211449498e7d06861c3c42b880b18ba352a43ec2c9092a113c8584495892a026c2078411089e449c06b84fd0d2a125404d8411087221f40058607089e176c07c81411876036420782c90b2a4c5c41988430b662a340488c731c861c2c4478857074e26e41c18ed99ab2276a721c02127612a367638ed890fb125404d8411089e176c06b811d059242ba24ad22d22b61a5434380d706863c7c53583c124aa1c3424a8cfb267620cc43e44958686035c78f8a6b089e2a342e6922d24aa10e478f844f0bb603dc8838495090a035c53583c10d0e113c27e834314ea0e74295823b1c85495678f80d714d648b48ad86950d0e19cc164844f09fa17741a186d308921c5c1ff840f25be176c07a82550782211420e85b5251620ec41b8597110e0b841cd87a304fe0abc15d803f0a0a0dcc4eb92551e6a278a92ac8011006139c92285610ace20a4354925500e6263a92ac8b5005223dc4a089271d7e1dd425d8732a48b14ec4ee4f1fa45a3c7c164923f889e035c27e92df24dd48b68ad80d7261648b2721cc190e1a10e434a868724ae312c00788331c864c4a916c44f01ae13f41a1922d006203bc094839f05da0bbc92285daa45b035c16484fd2175456e34a82c9089e035c27e870925be112420785db023a03d4018915b0782387440a880b18ba463a8adc2c901ae13f438492df089e49ba87bc97b038e26a2870cd6105c209b491f42c98592035c2b484fd21c24ce251bc7cd146d438616480d70ad20d0c222843f1e7d32fe32986aa8593035c30085dd0686107436982c9197e1c4421b809b2662452480088350cde4a947604cbf8592035c8a4844f06861a1c34a843f0136400465f92a51519400699d85cd27250b2606b86012292180c2b4844f09fa17748008e7d0b1a20c41648411262e4cec9ab50778b46279262ec23b22b5))) (q (ReplayFast.packedGroup 6 0x1c2c49e8c5d036645241768d211dbb490c1ce4c5d8e1624f413c81a71dba3bb4437887507d60fb40078837007e0e5c26485da90f3026c34f870b01aa3c3c0d881a910f23f7427c8c5d1f420fac1f682c32356208a7d0c2e1074a172c7acc83b1ea121e6170858101de172c018883709f23d641f5887908993d661ce88850fb6093a787c70b01aa24f478781b32292348429fc2ed07460e7407783eb251e00c416187d90a7e208a787c70b127a03541398279034e42c47768edd07d60fb4007803f0fb2132441185191b613b7649e83430b960e6e1ce88331ea1035604d80d50736198434f8c45174235746a88edd14d633941e18031098e4f4276ec66104f24a248008ce49abb1984385880b1aa724f43a34ba19f4221521cdc39b01aa4c2c84447f3835a29ac844439b93b60e6c06a870924e61fca5aed2d5007d1fce3328663106a20c43f98b5d14f23eb25aec60518323eb23f9c03b007a003c07b8a790bb629ac7fc8ec120120fea1cdc0d50e16026c34f818b188a24f45ae89a10736069c0bb8a6b10aa217440a880b102e0e9c1e18bfb006226dc28184c123a22e821cdc0d50e16026c34f8c45127a06cc13c8e1d1dda2054405800f0fe635741cd47f38fe60f4c8e8927e96bb1c2c04d80d50d3e311449e8b5d034e05dc535885510ba20544058817078600c428184c117420f4c1c68aff0ba92e8617683a5055a47ba5aec70b01aa026c34f8c451b1224f40d9827910ba3bb45d0800f0c2e3b742e58d5d007e0d0c1f283d31aa62d72776c2ef2021311683281b114d52e8604d80d50d3e1c2c0d982791c3a2054405800f073631143f94b5da69e266a3f9c1b304f209cc49e839d06860b9c07a8eec87371324234852a81ab0e6c33080d50fe63d645ae928525e12d767ac9375099e173c2e484c716922e847e847f3813603541cd8f0f0cc235445ae939d1ffa131c266824b034e1d1c8c680310fe64a147cf4b5d85de03dc7cd8a790bb64a2494284c7099a00c45ae803e9ffb026c0078d51899e106c3a2852726e90e6e06a839b144643943318665001e285c50e8653259e28845c08d510bba12bc7fe50e586e633844d0809b0da61a7c0d78989143a285c51087a50ca64b3c5c08cdf1aa21cb46f086a91f23045426f90e499c3287450b8a210f4a194c96786d31702337c72f8d510e5a045426f88b511ee3afc52d4b57942e287432992cf14422e047ff8d50873703541cd8ce11f220b845ab4ce181aa3e441cd809b0d3e03541fe8c4719c13d1e8a485789a970b8407b8d4b14f133860d781a905c23e6c0d88ce11d9317542e880ef1e8d33861708f9b1a96173438b887d001d0e6e06a839b1f223382713c0550aed338641a8b5787fa3eb46238f9a873703541fe8f91188e338406a809b1c4e1a7c0d6821704160e6c2ea85db09e600c47cf822d1d9227621cdc2ef05da184407780f5073600c4156800f09862d5c01f50838baa174407784c30061389e67080d501361b4c8418e2703464572916c0ef1519457641b8f9b22ba17542ed84f31f9945760778031001e130c2e8841b0bba114c5cb8a152193286c5ff8a1ea107338404d81ad0d3d420601f800f09922d5a83bc75317021cbc7ffc5dd20313b261fe89d713aa274c32987530e59338606a8ec919c220d47d68f911f3703dc53c8ec1073e176c8a4812909e618527c8c6172109338606a8ec90136338407a869f127a0d0c17683a49d930ff46234ce19c4e026c06a87171d9206cc1768009127a0e741d2811b1f220e9c6704f91a2923d862bc8f9b0ae133866708c4b24c13b2649e83fd0c2209cc13c81a71d913bb60f782ad007d3b26623839d05de0b9c0f782ad007e117622e800e9c4f026c34f487d88be106a06ac09b0e16035433084331cb621f401f862d0cc210cc72d803f01ea389c170869f036206a42ea8b3b0bb6131c26780311f9a2d740074e278cc210cc72d803f01ea389c5a483430d3d389e1e983e724fd0d0e49e8343036521f643e80d50c5a198472d8433007d2d760a78ec890fb035433087090e16026c3698b5d0d3e062c0d881a905c2198472d843310fa46347138a15130e27a401f89b501ea071c2ed8c3d098e133c4b68031001e028c764c12700c12d765ae80d49cb71f447764e27a31a17741708661086621341d38dd9007e03d42ed83a3098e1d042a2939e9bb34a146664cd787be22e25aec70b01362d7433084330d3e24f43a387a30fa2311c49e91ef22b92d76385809b0cc21a7c219893d0e8e1e8c3e8886707a600fc07a85d51a420e8231ed0c90365113e7fc8594886713347b040d581aa276a09dc3b31cb5035606a86170e121c2c04d86d30c5218b409d82e1089e47c469c91f10aae185c339886510d20a545ae87bd0f6e28544c089e312ce322c6ec83610026217c66b84330af223e40318761017e18f44244b5d8c2e286c4f2885f0ae215e42be808312df3eb441b444f8da6026c385870901aa185c314862d02760bcc1b990af10ca113c3db8a1513c627c4645849b171237e4298d155109904ee298896f142a26044f18a11133200fc2d1828110ca22bc434885f027615c42bc85ad00c602ec4b3496f8a6219cc4b78c1f20ed25be2ab886510d22c9414a90f10f6e286c4f289831916376442f85710af216b403189690176004c5ae813b086628ec31e8a5f0766) (q (ReplayFast.packedGroup 6 0x176c08e8eca86eb16c451740bb835e198475a869e808702ec1ba804309c9027604e800e89cb139436983fd210a185c393868514291c9e842861707fa1b4c4eb87270ea61a145084727909218e43ff4685a08a2fac6a344e58cc241121bac0bb0d0a010c7ec86d30e4e11cc386837512e2139450a8a1f1c0626d2272c4e526b21454431897313661eb44d749738f460b5471889730e9e3b2c3c18849020625644be87ad0f6a26044f883570bf63c5447c497d930a4cdc509497385aa19846a8869f0e8e1d1458f81b1035208b426383a7070e003c01880d905ca01fc030831d01260d446b644e5948a219c4328973136626bc1ed8de11cae25f442588490ffe14241d884e51b4d25f64d789b30cc21d3c3b48d510d3e06c40d4911b001e131c0208031020622c4756889b0caa1a9a1bac9c1138a25d44d18ce10f5a3fc4415837492e30ff4971897107fa42148088a45136226cc4d792b90ca6337c2848cd292e327044ba89c324ba268a393c0bb0d0a010c7ec8717035e4f243308df30d3e1d3c76589590e4e36cc6494727938e2e244de46118b2a12342c84375938225d44d187ad1fe2071c6848f1510ca1954356851117c502ee02180bb06ea3f643308843106e384c2678d511d9618442e8811d0bb5184630b8dc086eb010c05d868506ea31cc3308d5910ce387c39383ad1de21d3c58f44238d9e15e21bac685137102ee34280430c2202ec369870d12e2108c1fe86d310ce0f4c43286170e1a2d5c4be874f06ea26244f44b57908620d47d680ab20292a0e7d091491c99262643388650c2e40041bacef1109626744cd837520ed25f6421883705d60ba43868fd90d3e408c0d6820b042e09441a282ad015a42024b8c42307fa4d949c78a45279a26c2211c3fd138e26ec4e289c30ea62ec205dc6d324ea25c41928e4727464efc3a983fd138225d44c686530ffe219496c813f19be2e0490a84e51211010e3428fd90e1602ec3308777008627244c484230d3e06c40d4911b098e133c0189199001e03b403f8061208a024c50b89b705aa071c1ab832c8847288c38587771fb226244d089c9075a0b3c330869f06ba2a0a021cfd9008602ec3bb86610d3e06c434281a90e121c2c82286d30316446c26784c700622d5c2118973001e0b541ec82e501da01fc0308093013e35d4195442388460d5c4d24423a236131c01884cf03162d5c21189af001e35b417280ed00fe301a211d11b098e00c4267818b16ae3564211897d134d25660458f468847446c2638031099e062c982886710d22be43e18617274e003c7d085d505ca01fc2ee8061109a024c04f83af1ada25644d48c3d19d607042114b57937627044ba800f1346338417280ed00fe071c030809f0402004c4ad4b1f98920e02021c68501761ddc384870b1fb21b4c0214a7f875a0b3c1c04043a4ea010c4c5ce471381010e0218e470cc229fc4c6897513760c9443288670c2e262c4ad8ded1ca2374a4c5c61f027e0d74009890b038a38da021c98b008627024c5c66114fe29144b98f8f1315010e6398d870cc225d44c689a3038e29dc19683df008629fe3d18b1e808721943548e570d5a3a8432a8897008629fc18240bb93b627645ab86850e121c2c7ec86d31d0202ea669c3af07620dd46698da69d031b4c74089d29ffb0b7c4218ad50cc6199434492b124093a064ea87b7176a219422986171c1f210c6a38ad499c325d41ab89a281773fa470780bb142226bc16a83d919c23a044254ce1942226bc52282d51c1e0d5c78a8f1707b238c41d88ce1115a17dc7fe40bb9b6e316c5da8bad156a269c22b845507ba377c16e8ab70b46153c024804f21ee02ec8f889589fb31a441644e0f9302260c9b1897299c328444d7875f05aa3c545228f1711592d5e36986850e161c24965927516ae2f9e723898c96af25c472389bb138225d44e1907f0f6e4b945da886508a6144422a8617027e379c6ef88430b2e0b4c2ca8ab70126029402480bb12b525c67f48b57133626644c58c5b12e12d5e5ab8f8f13012d5e6db87b7148a3e3c4b9468581aa1a143c18be70e9e32045ab89da9903177442489d896af370430b918c8d0b03543428c4b19c22f9c06a8b570e1a32043ce84f50a023f647074c8185c20eec138839d07a640447074b5799c22f9c06a86930d221a1438b8b570f3a13d42808c811fb336fc2e84b5785c200bc0158fd9077609c46b083691dda0e741d1808f07a620dc5ab85cb0afa15c25abd01116ae288a871c9e920032ec450f4ce181aa2f9c3a783732002185c6b48a2319c22682808c3fd10cd40064ec8b970bba17442578b5707fa275487389d297cf03543bb870917ce1e627fec84925c52f9e9148be69f4345242ea4be78da603bc1b985db095e2f9a76ec53f13d10cbe33286630e121c2c43c83d307d24a3c317800f01ee176c7fc8ac5012636247d0899912e2262c0e3832e90f320c43158f508a7f17cc4ee439ba5da29e20d9c1b320ae03520d9c09b0d3e21e438580d5127a0e6c0d982ed0a7e3b7454680ef24860e9276ec1b3127a3b741f5838d251e0b0c92587d90a2e208a76ec2ed245a0e9229fc2ed1dba14fa1cdc70b127a035413c81a71dda3f44947839a9fa343d4524439b927a18ac1cd4fa193a625dc92089a49e1f18bc8714c5d873e172c7a8487981aa026c34f887920ae) (ReplayFast.packedGroup 6 0x3fa468d5001858219bc12085071f361e8c1d3884d1ca2291421a8e1303b24e827ffcb8d1f36003a7f4c23d0e8e20c42ca4f9b833e090413f4e65837a40f44e9493f942a27a44fb899f0c96167c2158bc70ac206442a7854d113637ec671893f114a159c3b980711cc93e3e00a847e9f0319b4267894897d70b945f542ff8c2e010c026870f05fe1d3c3be83e31b6e3a045064db78e9e36da740ca1513d21b644fb42ff80860bfc4e847cf898e3f8217fc04d0e1e0bfc4e9861707c6090c740861707c639641608243005e3c4400780f705de3e6c77685db04f2133444685451046471c8b08f6f07ce01f40f993b6893333d494842ff8da60134387861705fe463430b8f110f9e092c1248f810c2a131c24c4f81824e03bc2ed84cd001e3dbe1778f9b21b200fa3e7c6171e223dbc3e786149edf03bc09483a31e933bb48834f478aba131c3a54f118cda133c2198e5b09293ad60188fdd024e0c8a3e7c4c70e921f3c3e884948abb0b84910803085ff42bc8588e59203e29e475a89e313e2285424d899908561584426856705fe157275ac243001e19bc176850727421e8c86f4e818cde067c176850703121e8c735c1bd2435399600a84e708fd39661dd82c1048639360d5827e9b6b03d47608fa09af703dc1778f9b15ca0e94316892b849200fa486c66f05da35ea321cf550c8521f61778f9a87c745248c641c58cda133c43e404d80862744021871507c601340e286010ef2243245fd14912b2022c93641c593a61b4c02187f70e2a0f8c0268685038a25dc2398db51b1221943e087c3131e27640cb8cf51e263ac449588b51162169c48088a9002e22fa6dacb2510d20f4c4ec80b91aba36d466889b89c6f17748a4884d04860e9c59841c580861c541f1804d0d0a07144e946858ef6131c2a184410bfe140a0e2c3e3009a185c0e2877d22923e84367864b059215e20e2c1c512ed14f6193882e838b1b4c0e2809b00861c5402684730fee27646da8d5d0c3e188451d88b914be24a467a85f90a7a263c4268375021e25742d386468abf175480f86850af24dc493842639fba0b847209149048638dc3a4404d93a6013402183e30e2a098c4e88779013624d423987f70da6157c4bd859b0c96219459287c31c1e17742f885f51bc224ac723825512ea00c41e1885c8abf1de404d86d30abe273271bc5cd0745157e49a847310ca1f0c2af49358ef2131c2a186050a05157e592864b0ef21fdc2cd8e0f0bba17c42fa8de1125624d40ca826908f6157c6c48309131d383e320863f1eaa22e4494853d085a139c33e4e0b898e150c2814e0380d233ec9194de19d8e2172131c04d00861c5423987f704c627bc50692530b36322c5c4884d10ca2c9431f82690f86139c4954263809a010c38a84730fee1b4c131897b130e166c6458d5d17124124592876f1255098e13189cc9b932c946d3886899a3399c6d34263809a010c38a84730da6098a5f5c057064118ee6d385fd1cc9098e43287c113b235745f5853081733f741708069873e0e740778d74809b010c38a8b5713a625dc026835706c23342026c9cd0da60714325847300d2008c0138935032a098c23d8205084a187c310859b1f0222e42a788a5002e019c2b1863b105e013405c42879c16219c143829103fd334630b89a51cb22572034c6d308e60714325861f0c4201a466888bc9b6f21242ee918c838b07143e1903c9b0f13b433e4d75848600c26aec76d1e2245325f5c64b171e36d40cb8cd30d02297c45688b1084a24745f58dfb1e92226a6acc14b007d3546535918c99c3131c2814cd3876a409a668c91f17d531262fb900c925700a452f892b147614f45f2cf550c890b26369841d17ca0b22603c26d20cd14c62cd8b890be6322c09b853087c70f8c4ea4beb800a070422c86aa971f10b43b6867c87c70f8c4e949079142241c43288690f7a369c1db490d81363902034c62100d10f8e02187150da62d5c4bb8c6d08e61edc90d8865176a2ad43db813f0a22071c0e28037117a243448f83e317c62e3c4174be38a2233425c7c2dd06f6377c2048a9296af010c4e84913922610ba58fc197200d2a5e5c38fff152d26268ea89610b5227724bec9bb0b3e26f24b9d18914024f023f9c9c10f6e270a021c04313b51a16041857881ab25f458f40439fb2010c342877f0cc21a7c4b987f31fb2010c342877f0cc21a7c4b980d513112c7e0d88a6b19c9262697d8f6f12fb09e43bf866103523b1c263911a8d0b25cc91e898912fa0ff44e986d30c2e1a12517ca191b921ffa4c4c97307fa010c91e89890c2e274c4ea874f15be194c3958607203126264c4897320220f4c4be80431fb2223c42a8a6b035a2d5c34f498981aa3dba4bec9732792035602180d515be181c07789730efe0ff45c7886492e7010c7ec878901aa25cc4be86610d3e06c40d48a6b223633942638ec692fb010c3c480d512e61c2438586d312fa48f430b82df10863ff48228e0f15160d947fc90170ba24adc30085b292fb3fa44e98d59156a36da4b9c0430f120354384870b1fb21b4c4b992a11c8e27044c689751376270c6c487b70ca6219430b86210c3e2ed472b92151476114c22a884320123eb444b869f05a6062c4178049060925ce3c486610d3e357442a8e1d04f229aa021c04313b525c645c8e6a8e4f17f42fd88ac89cb)))) (q (q (ReplayFast.packedGroup 6 0x8f489744238c2e1de421186010baa17442b88579098e16b46f089628847108c4e94d7ba6e200fa211c64b0846272c6bd88670d4e40f409f8291139a14442158bc7112a059c1338a3b1c2a41626bdc9cb0c961c6c42287f70a2a1f0c31089cd178e225413388b3118628ec6e688cb12863142668c64b178e22541338dcd18a3192c2158bc7112a15842b387730a9e38540128535207e064423f80b700e92e2e461892117c524fe3bc8f111aa20f0416082431f36241e776800e8847165c85784218c0215c217dc42305f6010c9ea82fb084624fc3698043009a1c3c17d8423084231b45c589e3142227043ac8fb112822e8c77883b1120d2e2e17d842308422c946ae886510d233443f9442188460bec026870f00864f543698043127e0dcc63685b51716278c50887590b4619fc6458fb11a4a25045d18865120e108473187bf0f7a06444788923046612ec3984b8ba05621924a0c76f0cfe0994425493fa55e219242fc2e920b5108e02189d1127e0bec2988423009a168c43483d30e36274c4ec8d5b0c962c9442182c910be25044c78b8b1371250616f85791a76447242fc85f13b124fe21182fb0da624fc50a864b0592250443288690f460f4c486900c9283133c5e680ef0c06176249fc42305f621943d1886907a624fc4868d7b001e19b4267901f1e4a489a49fd1490efa38da31dcd3b001d14c6026870f1395108e38d82fb0086013438781f50fee1b4c76e893f0a6218ec5068423137d18ee38d893f0c9618ec4f489f71d02271c4cf8bc704ce400231dc71b12822c9431d89bd13262e2e16783ad1aba2e2c75788691c56369c479811302160c1c0c882348c77192c592859f08562f1c6ae889510d21dbc7d7863b131925064dd89dd132235747578cd31b9124fe4f18a0713e228544cc859f1d62334c4328869052a24fc45689450f8a144c2858c50927f3ec441490248a6314c4506886510d21e8c1e9890d1af6003c33684cf12921d143a68249244e36da298c71b0e1e07d43fb86d30c9614c44f489f71d02267c2cf842b178e06640c8893f09da1dcc49d89411bf63ffa298c64b0e1e1fdc36990af20922c9470789cd1aba192c2158bc7112a099c7d785309c1f383c4ee4faf99a606444568dfb105e0be42b24edd8e360bec021804d0e1e1fdc83b8edd142a28344f489f71d02271c3258b25178e099c4348e2b125a37e43b94edda0ee0bec021804d0e1e41fc76e89e313e227042cf8eaf10ca21a414a83dd09363ebc426507f85e61c3c4f089ef1bf214c276ed07705e60bec5928d5d10d23b744de8cd19d5e334283bc04d05fe0bec43288690f460f4c48680b9005a4894336900d9af6003a76ecd5d0a61383e76e8e0e955b10ac5564e598ace15840398b9e85ff1df472c42fb8086013438781f50da616d417d8c6d05fe281c92789e1141228345d68bb5156a0a442888ea108aa04fc45e88f3124a23b45cd816f039e0f6475f876104b6212a17fc2fb008631b4026870f03ea1b4c2da82ff142a286c4f492af152f2eb45da8ab5052214447508455027e22f4479892511da2e6c0b781cf07b23afc3ae82590cfd0bfe17d82ff009912661dd81ab05c20c6a17fc70f0da6275430b8a970f6e1ef487d89e285f7185c026870f00860bec3a7877d19fe0bfc8068498a04f3bc44cb4499a536283217fc2fb19fe1df43a782ff0c2e010c026870f03ea1b4c24c900da2923e842e881191c53394c2bc44998206126474086d990923bc472844999c521b644258849075e187c31085f30bee4a444f84423932e494c5c542fb96ae0bec04d82ff0e36185c026870f03ea1fdc3698423093228544f489f7138e192c5e38e8104ce38a41799001859e064449f882f1bf613b449d87729c5327dc4f48a150c962f1c2cf8e8104ce10ac4e3871b0fee16d430f862111ca36441268da891cb20b42a788e502ce05a481e88630f860e1c1c088b3021238a2211d1491f421744263842289330bfc17d90190c2e1b4c80084990bba3944813800f1cca04b430f8e670be617dc4f88993209222e475888ac8933213442482690931400617d82ff0c2e01348069001204f17542e880ed2315400630b9239203221341d3800f2002442c732c66f086639927ffc24d11691b664dd89bd1ca2270436c8fff1099403602682ff05f6406430b85dd201a213417283a7204e131c0189023824e408c973502785ca176c02b924ca047086418e5019801a19b48de500d8bba213402683a7001e068417192e720030b8c0d092489fff1db485789bb137a10ac2b3811122a93fa60078e65807e1f4419d42fb8086274417d89d8979b19b4267841b179a358a17dc61705fe0bec04d804d0e1e1b4c7f485d51cca3ffc02b85789fff407c160800f07963e6a732c5d1058200bc2af81ab0f461d042bc91f104fe0c5400f8e6504413fa617f82fb04aa013436985dd1fd2126642688490eda187c310849917160ec494889988933263424c89c09fd317740d58b8d17ee1774160802b01361b4c7ff866d099e106c6b184530f462c744e942fb8056095417f8617009a1c3c0fa90b11fd228544f489f7138e192c5e3861f0c4217542e880d918763fe42ca858f108616cc4da8d7301620b5452282d9192a0e1c6cb882f02d20bec4724fe9809a1c3c858901f0056400400785d50ba230ec0798ff922c2) (q (ReplayFast.packedGroup 6 0x1eb4555914d0ffe392c49781990a664002164c04d00861c443898e0f1f1e12740b8864b0da611cc25082c91c8233f46e1ca6920192f8e32586d3133a387c33f88011afa326412f9031238912863a781f50b6a17743008a6b0f0e0ccc6f3899886673afc1fe899d133612844c98ce3173a3fac400892f210a2ad477b8f071ce624947504171893a3e3c707804d01360ccc1fe817117c6284c5d58a1097c70ff448989d717c615e44b185d50c2e39da5f1c88f1b86275c4978c9912ba0d7c7a28e9b139a2cb42128e771f064042489c99d1756266a0b8c04d0666010c636849d1f1e383c38884730e261b4c2ee86010c0a274c1fe81f51dfe33f40b88be313e626f43a882cf14c22adc56387ff208e101471584e3122505c6497817119313bfe8b9927897c724bc64c8be312d2166c3a88a61153a307c55a8a6d206210941458f1c9d7f275c497895d139a2f8e1af8071170a3dfc70a8e77123a2f8a199c043009a1c4c0fa871108e6383c24e83331f1e26646f390889cd70d7c1678ceb1cea2e6477b8eff17be099432d4de792ce0d7c2ee860114d627c412a8ebf00e22e147bf85671c2a37ec21688a7115a00640ad80be82e305c44324cfd933a25ac4fa89c506be168403882cf105e0e3c181854d0a9e06440cc83ab1136294c45885f10acd0cce0268e0f066642225c5c5d50c22016c7c941718a2226343108e75148a2e2c0b84add8b362582250c5a712ad12461218eec866712747c78043009a1c444eb87ad092212842468c99037a2b74707804d111e010c388809b038a29ac389885720b20db442190090c220ccc585c377001d124602689d70f5a2b740268f8f1c1e18044478dbb13ae1eb424e80430e222c2c2488de710ae31cc1d38c93250d2c2e021804d0e261c4424e809b038a3e3c707888f13ae1eb47358faf0c0e29ac3028cfd04de09d4110836d161619bc17493a09b7718148b9885697573fac5e584af17552c2e4978b0b08a642cc2a3851b0bb64a9498b449d93a601340218711093a275c4ea87511b753ec62d885709b7716bc7ff449da05636ec3a789d300860134388871300363ec424e903e9b7701344478dbb10aa383a82cc27904ea088281fc01b0b5e2c2a815c04d13ad40962639172a01b223c42c50018802414c4564fff80860134388871300363ec63d686d30ffe14b4585c6d30c961eb41648b0a9b77383c021804d0e221c4c5358faf1f620f0413a8dbb06ce36cc9e34dbb803608844eb8dbb13a53ec60268e0f111e33f63038cfc9f5f0134707888f14d6181c13c8cfc9f1f383c026888f00861c4c7a383fd1f1e2b740e94f8f9e8e0ff43028a6b1d8e06ac42b93c104e240449e383d31fd93d1e8898fb89deb25241f14e0f9c1e276a76ec5a712d93afe2d389669d030be4340417190ce20bc14881711fe538de12581889c1f01340218e0593a2274c9bf89d89c0719bc0c44cb1906632c48cc447593ea11d44fb4df98c0239026e4c04900ed33462d88ff498d3020c628c5ab0aed07060e08e571636144c22c4bcd88a62c6a556c1b502fa05e47a34a9780c64ca2026c04d13b524fe17683a291e70a6441148e585460e7a44ac23b073914c63008b7b206621545828c690236483a260c18b0611108e67f87d11b090e3e702882e85f70024047424d97aa484a026c38f24e6010c4e889d3071e1b4c021804d18da07d4298824d0b6a1edc54b8c1e849b14c41c784c10da6010c026870f05f6108c4e1824d0baa4d842e881d30af203647fc881102324a7442e8c3b074e32544d88843159d093663681f513e62f1c44a8267247a27cc42287f70b6a239412644c185f61b4c021804d0e1e0e3c2118a790baa17440e980f51022202c40b885d078245cc1c9838d210613040078d11007d23962fa85f11b51108e63681f50b6a17743028a6b0c02095447989d1215e21140fa87f70b6a274c1268c1f10d22c944f289f313863144715424da15e0934668842b178e158449f882d1386108c30f862105e62392479cc6d06e62ab4503924f13c228244338ae90d4e307c30f829108aa3a8447989251d7e2e6a556d0af1c062f3460f89e513e637e42158bc7155a159c0c58dc91335380e4f18a1113e22e742158bc7155a159c0c589991b93018c6b04bcd849a42bc5e68cd1927e27ca5e6c42b178e159c2b0818b00c620b479e8423127f1edc54b44238856159c4cd8aad00e2383c29a88a71f1d093685789e513ba2ad45da8bad0c3e18845ce8291118622e4456892108b22f8c212824c871f108c17d804d008624fc1c789d0918f29ac2e485cb19a10e3e4e986d30e1e37243bc809b0c960e3c42e88550af220544058125179a338401883c104de1d1c418883510d2356c1e9911c871f1c3c1c786d3118d0e3e3698dc90ef2026c43288690f460f4c1c78e03098e140c40a8854871f20d43a3838f10b9216e8b9885a9b931de453586010b92172c6688e3713a533461e08243267620d41d1493f88460bec026804313a2274c369870f1b9224fc463c71b139a42bc4348b25108a1fdc4dc8e2b118e24b466889ca9c6f42bc53582550bba1c6c42287f710d22c944e589b91c562734628c8c7125a3142707c82f1dea1a02211c04305f601344e8877901361c3c36984229b931de404d86010baa174442e901f10aa15e4263880b0d9e4dc41e0929c9b6f) (ReplayFast.packedGroup 6 0x463243dc7cd1a422cc412493450f9a2434788887790fa003a42dc3eb07da21bc43a8e651e224c0c690800f05de20dc07b8c5f1dd911363e6821a824743dc4f84069817200640918069079729ac5dc4069803202e438a80690796048c04d8e0b006220ec80c87cd089a003c732866f0c621d1c7a8822d07a60fc44ec8c731ba6394499283808f9f19bc3a38185106d1ae62ee93108797177405c931100d302e40918715013600640348889126a29ac42d40698172048c00c87cd00d20e2c077883b079618bc35c8019079618c431787cd10ea24ac1cdc747106a0e92034c0190f9a34841cd80691e1e1ae6947888080d300641cd87cd00d200b426387cf26961d2441a896918b901a600c839b006203bc1e588750b9201a441a8d3c879700647a88ae3251d0e6e3e68831106610cc3a2928f09e601a2091c0190f9a098c0918889036e3c3c43f88810c624c8c2e48bb8836f00ac3e68831225e09bc5dd41238032098c3e68507036e0f2c85886b902463c3c43f88810c622d72091c7cd005e20c443b84330e8e4d7c267839b024600fa35cc0192162098c1e587cd0a0e06dc017918f047a1ae49a2886da53e3d4235cc7cd106221b4219901f1af61752131c019042f1f3412187470e921334947883118aa3d4205cc0190f9a124405c809b04c6085c2afc02b12b1085e387809b0032085c01784c70bfe0e2c0b842178f9a00c417f82170c56157a10bc2c103560bfc3e68507042e177443d83a704de29645338749001e20d42e485cd0106018435c9071257e024c1e99187109a26d45d989c690f706ac28393c104fe08f40f9887b117e0c84172894b1abd22fe0448083003e003c110830b1a7521ee41888330e8a0c8426783758106003a131c0b90e2a1a1413188bf0061098e00c80b90e2a026c34287cd04c621ec720837510fe3c3c497487b9062255443d4375902a00643e6850701360dd47ab8f51125f18c42e49399007d0dd638a8375003221d47a692eb001e2544041836f0aee0b948f083ef091a343c01f487b906220cc41e874704da459a05cc0190f9a02e4248c811043718ac61641238c62221205cc21b005600643e680b9203200b409184911cca18c49b885d48923003c226c0ed15ed086e05c81230136006410d934b006220c42638ce1102a446210dc0190436048c248844d14961c3c80b85b3251512463e685070921113600c87cd0a0e048c41888350cda292c43d844d001e00fc1f7836f129e015c57b487b995e0062226c63121d9086e05c81230032085c10d844d269600c41e78835098e4e14951444d8f9a141c0d5887b08661d1c3a2935f04de113243dc3690cda2eac902421b80321f3404d81230e2a382c01885070436124621987470e8a4d7c137826d089b133c0078beb007e18c42ea439b90f620f449785d48437006438a883116ad02e609180190f9a0b8410d802d005603bc05c855d1e420fb497a824b0736252a10dc2e1024600641c5824305fe0eec2488eb90436023c1b7831c8717026c3e6934b006220c42638ce125ea2054440421b8246026c38a8e0b0062006438a87cd0a0e090c9118a591062259a091c0190246085e4448f46824742c400c844d0e2a048c2d982172032086c1c5843308e24a2a1c5c129106a408a10dd0b10f9a4d2c30a8831098e445c657421785c2085c0949022842f42c43e6934b0c2a20c433784c70e92092410b83ed12d23c3c01f4217a69619b479f4123a1620da410b90190716049c09481230646068410d80cd14d3027c007438ba16240649a583cf106a19bc5d592a2842f0b8410b812702524a8a10bc2e106d242c43e6934b0c2a20c433784c709f21d2410b831b071632ba10bc21719fa208a226d0b100321f343878a69089a2ab409381291b8610cc3a3874520ce1724191836f107a43ac7a84aada16200649a586151a6220c42639118889b1c3c8588019155a1134698802d023a04a475a8b1706dd34c685880190f9a4d2c30a88310cde131c3a48cfd92d232ba534c70f003229a485890190f9a33f409381291a620d946e1874720ce43441904dc3906a19bc0da92e699fb42c480c934b079e20d433781b506422eae03d800e94d3006438790b1155a29a42264b578cda259a226c2e125ce42c43e6934b0c2a20c42a18c79089929a638790b1155a0b8400c87cd25ce4d2c30a88310cde131c3a4824912d23d5c9868f5092d321d48b185da92cf18ac007809f0c2124be9b8839907e5244e043905c91571ec481e8285100112863b288ad1efe0c146fd867b0ac9006600c89da893b01ac52943338eca39620b8d3850af1006600c8b568087192c02140bf949a181c026ca6910b1010e5558a530cf9006602680430da616d40b8874f0032284c05f8c6d07fa284433e87ff10023fac5e5886709c62c1c7398f07124a3a7a164c5ab17c502fe7078019009a05c436980430e261c442398f8f093a12844cc8967017e27c452685ab0aea049480640bf86be284c0388f7f1cd6370c4e040198da6010c02687130e2211cc7078f8f093a05c4250874f03ea16d416483fd1226275c199855719fa2eac0128969229a24bc1af815b00da169c20080bf085e0064455891886670ff467e87ff066617d431c8c1f13e52f8e4b1857485931b4c021804d0e261c442398e0f1f1e05c43a781f5149a040c5f182c919fb))) (q (ReplayFast.packedGroup 6 0x1a454781b3003220f401d86071c2620dc5ea80f90bb62bde25789d513a6275c4e887a51fd52a3e0d98069151e1c4c3bf86611fb21a7c06a893d0e96131c57b8b0b99ca175413c811b00612bde0d98069151e1c4c00c86610efe33847ec869f01aa24f43a387e50e2e29ac13c81a71c3a21ac6e14a8f83662a3c7ec877f0cc22efc34f8a6b035e33941e4811b0ba92a3e00c8b0b00d21c440d98af703a617542e8886b0e7a1cd441b885d00be2a3c7c94af780322c2c3f287e300d21c440d98a6b0f0e026c57b8f4710d635046e1c6111b86361e054803e95ef00645858b5d036629ac3c386010bba006458587e50fc61e8c034871110d6214c6c38c7314521b4c04d8611007e028c0548dc31f360abc4eb89d1139a263c4ae88010b362bda6c3c1b310a60064435887314d61e1c04d860700d21c446c38a7505d20bac6e1c1c5001d361e41a873d262a40526a7cde11a63131c3a24d1389d2361a585c019036601a43888b0b1a9e3d1c41e8d13110e292c8754b0b803201a43888b0b145231cc6984b0b803201a4388883d1616221a6bdd2d507e5353e7a3883b24ae07143088caf1a8242fc00782e500b620dc2ea85db0e6e29ac42981ab25a934c641d8611195e024c1e98d2586562692689ca6b10a6343e0d593c09617495c0e2861101560cf4585458b8a4e148c2c54cfd807600e43f74ce18fc6344a644c05b18ae176c27985d4990320ec62fc89111053176331901709a6449a601c52722512fae710899889cb133c80f84e520312efe0d68df2977b118c9454bb386764ea40074ba1912230b25c3c6531a9d094e6f9869f04a609fa5aec83b16ba220a0d9c019107606cc00c888310fe2d7615587cf154644a401f4a6794ce09bc1e74b5793a221243b189d695ef01c47714a8f8baa052430849698222158a43cc7ef110d201e308928b1876117c5df432f973235e2131d2ef017106ce0348890824720ec879406980d2006409182630c5606ca131c789151d06ce034812300322bdc131832f10f206cc403928f110921e619780191062198c3328c7910ee00fa197c019102206cc331866510f221dc1f5803e84c70064034812315ee098c787883103661d3c3cc80ef19021752131c969003220440d986630cca0cbc131800e95ef1f343bb8fd308662b8a43bc3ed10ed2b8e53e803e92d300645568969151f22245d0496980322ab44b48a8f03652ab63c6879901de3e82547c01912d2198c332832f1e3e003a4b4c6610f9a1ddc3a3824307c510ce33084328247006431580690e123f6400c81230f1222240db8bb9177622fc535860504ea09e42a2869f104620c433187db1ea200fc2698ed2824700640918f5890db050401f41238032048c436495989e6176a344c7cd0eee2552091c9d9003201a438589590e1221bc1e98969155a2a3c01e83ef0d12394421a8e7905aa0ca42f981228d1321341d385d10d120f2c41b809305963fbc73c832a951f0f4c4ac801900d21c2c384896910de2a3a556c3d312b20064034870b0e1225a443785dd109a2ab401e83a707a61a2441b82cb05ca3fbc59a8e790656176c04983ca8d1320d433186650d12405c0078bbd06412ab6034870900322564437870b151f00643e783f3007e4cbc7fe866506ca16cc95b49699ba6177472889690be6264a4b4ce0d24d525664ec80691fb2259c8a485dd102225646e981b1265525660348fd912ce2044405895512b1259e2ea857902964a724acc8110bba45246e9884d03620e9c34f918f04a7199412949558cc24a143a38f8d0d3d25462668ef4836f22243e68779036e21fa4a5c83b195d01a600c886d003218ac0344935970e34945d18759200e13a41d3811504ca0e74456822d12461cb47848730889b172c644426394f242c46a54069889a0064131880b00d224ac53e883b195e4a3c126c463049a44b2226c44d0e2a0064131880b102e29e44958a7d107632bc2ea85d107d60e5c7fc83cb007e20dc2c680af1fa20324063817d03060882497c5d3143524ae41e8f4e917f2a2441e88be84c70064131886c917f00ec01e87d907e6221243dd0bb09a521b6315883b04363c3c7a887db0f9e00fa42dc3ef11011f3e315814f02960f2c2ed4263803218ac03480191112098c248c9d9089f206492985d317522732131c44d04c60064408809b0abe17542e88c3b07951136034801911124d72131c0191112204404d806926ba098c4ec88191ca2494c9708759133638844f9426393b2175440c857900c64a740a58f51107a098c639884726364aea1e5c83b0c22113a1cdc3eb121a003a034c06900321f34248438b907a4292131d2e1137102e61c585d480d300643e6821b003218ac131881500d2026c00c87cd0172407c2ea8ce126e20e2e94e85788173006444480b90d72098e034801904c645248c68a8f042e292c3188fe8836f06dc1e5406980321f3410d801900d218ac7ac42178cda133c6014069817201a43878019042e222440b886f10ea0e2c80f839b1cca00ec0a793b28737006443a80b900d21c3c10b8889102e21bc1c5901f10da003c01e84710baa03b461d8ac487171f3485887cf25d6003c0dc9117222a131c26685cd0e8e00c441a812700c2053c9a08b0d07de027c9db42178032085c444844c842f02e400c844d0f9a085c42d887b071603bc1cd8249268a) (q (ReplayFast.packedGroup 6 0x478e3038a6b15be47860d6869aa3b716342c8841523ab3a9c2ed41bb84f206ea8e4c58d1ff2174205fc0bf1b7546fe21e8698a37b13342ec51b994f23b228d9cb49007d11d623a89f099431e2c650479d805a00ac3ce4e378cc20b840d48e36a35700ac0d88aa69e6b0b847ee8fdf063a06c40428030988b19843bf8c45129b1a7c04d869a8dbf1b7c79a450b8c7e142c4a687c6840b3b041274017914a22b400b8193040946463188e1d87da220a547ce1d151e45ca646c7691919463e2fa8f2182b619025eacbd511c536ee6dd885496930fb443b439b87360bbc07b8f2090ef03d45a480390c6221dc267849487371f94124839b0cda133c3a64e218c5e3d5c26687e31492176c8588e2107321d228c6c86910ca0f4c3d1890ca3171234180447588ea27e28c4d37f13a145960d78f1d22b93f663bf80d51fa63f6434f516394d617528aec22b044e0a6c0f949df8cc2277a8a1c97724be26928a0c0ed025544a6412912789f6207a7c1c7a51f0544963d289f2a23b19843bb9284a23329b4021511380160034178509380e6424a77dcd91221a3bec52f510d8ece066455548af8f7e22ba7e7ce611f9d3e6600d8f988d8720fc3614ce181e6338287cc00921f130f637d8c3c9a03054c680510b8cda4d0a884c36923f5429e2a591909af71fdc6bd4bc390822f0a808c83b214d0bae17590109b8f48446e351058fba086c3338f7b162a20ec43f8635007e0a8c3a6928509ea2c3488686d089431d9c2504af58f7a2bd287dc2d5275926ae2d489aa9edf03dc7b74ce199c24ea287cd16501fd43de668898ea1e720f48a148ab8daa22aa2c0c2e10b0143b63359268a1cf210c8d950e5907e46e2680c0391a01438636b90489d7b0b8475e4d4985e635220e4c657039122fe44488be9f77181c7dd50d9805e4382697c56f1a5d434636091bea16b00348ff50a588c64722846c6532429422637490b4a10318ac89349138c06244a211c02b08450e6e3f2839a9af71a8c6bd418d8cae063268cc2cf1a3141fe975901ea0ef20ec8ed50679076467282dc83b23c53cb641c8f2ca08f20c490b4bc38cd62f0a81fc65f21f140d641e91e49ee320ec7b8502b8a024502811c665221136764218d9ca02720e488250119086404a55dc83f15750a5e1ae8296a01307a45844d658cde35921e5c665079540061798a289e0f210c8044a31908228c226ec4dd1e0d3f962b78fe49d23197c74841178282045a7cbc4111f2d3f1e13e8fc69fff297c4568a3b0392224a7fed39b001d2dae3bf8b6a83931ec40e486a89fd31ebc51d47bb8f76073457444338eee10ca7edc04504693c26330877f0d323c2434d4fd38cc21dfc06a869a9f5f281c5098a111f06278a7c9c8511a0a3b1a7c7c9d513963e0e3a890349eb3209c28e85449e9f2a3c3c48b429e8f16443308777106e1a6c02e817b001d1b9e7a386e70dbe26127a3c9e70dc225e27a2c23117353cfe0d793c09e3b06a47ed4f1184e6209a787c1a915493c2696f8effa5863e343a54ef59c1e221a379c17b0d3508762ea85db09e6134c75a821c86b70d6c3794ee385aa269223ac47513dd023e02b8119011d3b4e12f8aaa9d7f140427c88269337265c3a8899a97db2fb475ac00b15da176a74fca1f0f5a288a710c5010f41370e3328d3e9af70ff43d28a1c995f0b8c8464c5d80aa253a62bc177001d31062c8858d1ff21f3a5c5d0f1134127ae4f287b713d52d7630081d2900f20ec616880711052a3e3c9860510a9201e60190a28f9f174489285da893b407c94c85d4891b01cc24e43cb8f2a069c34f420f83621a7a0d9c069151e083c00c848d03660f2c38b85d1095e074c4358cfd171621743a789d513ae2e1c4e9448d80d20f2c38b801903662a3c5ae8fd9041e33f474d8a6b0c0a181c3ca8cfd1fb220ec6018611100e370c052848d1a8e411441b869f1b120b2c0c58693939a263c5ef895c879706cc0348a8f16ba3f641078cfd1d361f3c2e885230fde427414f870d003217447fc85d507964a2c61d85b30192031c08d82210d2621723e7c01903662a3c5ae870d1fb2083c53586050f2a06b43e7869e95db148c26947cf98063172107c1b300d22a3c1078b5c8b072bb442e4253835e4afa10ec00d0cc63102107c019107632bc3e7820f0baa174494e83cb043a30ec02d8e0f1d4e00b408d8fad1c42134c42e88371ff20034349928b05e20324191420f80321f3c41d8caf0c0a181c10787170c2230ec2ed821d1c1e315a10ec83b195e3834055833d21762a2c007420f985a214c427860514d620ec6578fd90e1a06b434f8d7b25aa20d43328c5d1a8e094c95b821d041e160c1a54e9b8c0202e273bd0a31105388641d8e209b87300c62b4b5d80d22a3c6e187a316ba17442578e6b93aa275c72ccfeb13a12d766e18069151e06cc00c8a6b16ba300c42788530fde0a9414f827f0316387c4ea4e218c2230ec02d802d225a117c2694e1f93ae2f244e84d7b94d620ec6168caf0f9e213c6bd4dc380d22a3c38881b30032370c2ea883b0c221f3c61d8b8b191e2172707c03b258d370e0d986070c0a01a454787110032370c01e80391c1a315e41d8611100e16bc62b80ae9c1b20f41f788869b8700646e1803f0f9f20ec3e78cae9b8706cc30380190076379c6e18e0b87e6252a6f3c03b0016132407c85da9b87) (ReplayFast.packedGroup 6 0x3f4485d85231c26496c4958a8b1ca63a6a685cadf0062217413c869a8233079431585d11ff2175408c87db107647242ca85ad12960fbc7534119807a18ac0f28119112220ec73b8c2c823300f431585d118d600e42ea8eeb084202e408c805707d63b247f6906e95c720f414746b585da00fc122928f073912561b4913c843b3b1442c41e5907218ac0f28cbd043a41fc24a8ae30d6a1bf434485691e8d2b8e0f284950cce18ac0db8cbd043a41fc3ee883926b62b8c2ee8603229233fc283800f186e4c42571c967197912560f2821d0c56125499c86b5997a199c41c8a4b0baa259c0a58691250112560f2862b197a087483f935b268108763ee86670c564adc4a88ae283cb18ac41c81e50cbe08743e986fd12962d349729280843b079432f862b107212543f387e9220e342c8a48601043a1e7492087cf0ad2164210ec1e5092a1f9c3f49107107218ac6858601229217743d1865f0da61a4435a90810b2a17348ee821d03621a7c3a790e29a17197c41b85d10baa4d9c992805f0172380468551079072441c30092fa892b079410d849524b2252c41c865f106e18ac2e885d52646259c0a5805f007e1a4498244958c5620e46338601220d07960f28495232317746dac53126ad2a0e3158839007a11bc9718f0725b112560f284950fa6252c31585d11ca6259a24ac1e50fa614c43158839256e36d453e803f08de16542c685ad1d4e4d742ea4263941a267c76f898683cb18ac41c82630fce1fa40f285ff007e2a0c24a4aa181e6430a541c14b029e3ad48618acf001a380224ac1e50c0218ac41c8c5e83cb098c0f2862b107217442ea8e5301723f240a48ea5159e1644236800f0b5a2bb4017883705c62a0a131c1e504c618ac972849525624d6c74d932a892b18ac972803f262e180499141e584c618ac41c92b7092a4c2c3f389591d4a079430091910fce20e49378aa1239d079641c85d524be03d40f2530b8c564adc41c8a7d18ce00fc300930aa627224410d426384c6180431592830bba1b4c41c931b18cd098e31588390ba21754729910726261ad46858262a62718ac98951078c5617542e892b714f203d485d9106a68332f44b393398fba20e443f92598c0222423cec65f24b231ac34c879d14c94cc637a89e0a5cb20e401d92e4a65720e46334e8d943e1ba45064dff9bfe3a32992c00d02f62bb427a869e8d231a4404d53238ba200f401c8c6b01714c6e3d190e39092438a98bc8390fd2319a98aca1f14363fac50653139072259c4434531911214c2986c84d136a28344cf8dcf17f549be334926f007d46464489190a20f441c751cea320d9125695b935b1ca64ac424a530b8ba229e498252b1907219a49584db5a56e24ac1f482e70fce36d401f530590724c12815c65f210e1a6492088372056420c7ea5305a4b219ac7e853039072319c3f392b725f722448c8803ea5eb151441052f18dde1bc44bc52ef83be47ca61dc7cf09a6430c0168c3aa5db077c36552eb85c235841dd826d07454b96443814b2186176c20a8d34a5c71f9c77a444d884215c48f3844d10f94b6696c90bc9bff2d6c51787ff131e27443768dfea5b342ec943800e8c5f18bc3f184cd12a2176c33692a497c73e848a48be28de7198407480f31d961bcc17852d5801600341788d3aa58f08f415d82aca57718bc5894fb38fc23eca945c4cf217947fe3f0874c9bcf176c2e8811d1bcd18c607a83ed0c6200e410282e10baa4a2c85891fe83cb19ac176803f251e1fa40f252b787d6404a958c7e708d61b1a957ca6b1a414a861fd8204a53f00e400782ef04092dc65b8803e88a313f4228529b8a4a14a43634a19943227ca102c20507494a5e14f829b0d914a4e0cb8978a523090c3be874693db27b4507495981ee256453c528b9a42175268fc02d1a3d4a263a88984a50f148c28f8bc2983308fc1d1495992b23062940d25d161a2a8c3644f6f91ca3dba93fc2ab0fe149e63d38feaa4e3058c0aa525f8ba2175407a925d082a003a50cca1924be2822937c46b148149b601e803b21761742934c997059a26b2930c6cd0d8e0aa43f851cfa39e029a0f2c6c903ca05fc9c1525f8b32279292ec6cd213a1b1a92cc5230a3e1b1a8b6c6c90a4e1b32825d04b22da1a624b7c5d501de2b7c34c885d088645ca1cbc5db01ee0e5c4b749eb93d6278a92bc6530e593d267a488e4a4ab4dfc4e94b2985de2ca2825c69d1ba224f4825524da35207cc0d18cc11f2a08aa925c2c304d609d41ce524984f606e2764ca79048a08ec76452438cc2090c765874a94cb49045328698a31346244e952418d3a09ec34c4877807629f41f6887719f948ce59d8f57072e2b92916ca210ec6283a914c02d00561e82911c2a90e992f7e4cf89b5059a267c4da896d06a70d4c5ef5221857e07741145217906a0d3a843c665210d239647283a2a42b16442c6809f08be3eb4843800e9e4b19b426792270fa23c92909c827103a0a7c16152118c0e2c128fdc84d109624bc3ac925286ef0bb41bb51db8b1a16448ed846323f5483e2c685911ff2475237cc7990d311b9e3738a1313021be44f151ff849e0e828fdcea72187176c86185d4a3df0f4c55a45498ba214ac3028548a1570b9c1f290aa9f0726c44d689af13663e0c4d34f8f93ae3e3c4e8499b933626728f2c60714d62db456f81ad0d41)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb1e43e809b00b618ac41c9317058e177499587a30fce00fc51b8b35895e2cd251bc5db01e63a946f38967a32e20da163c83910fa069c315896718bd026e02d82c7088a10746288e9b034e314402d82c7088a107451b862b0ba20b1c635851f00b631449b384450f2e026c20e81a710721b1c3248d2c98a3016c16381a71a5e0bc62d58e32858f18ac02d82f1058e45240d38e4f036649043328663001e314409190c298a3015c6284e4f8dfe197c9204b138a3e105486142f1834e0bc4512887b0c02177402d84730aae4b4482942f18c562c4c2ed887b0c0220e42ff8e4f05e23ad46334e4f801a134c576851f21d90bc63158b130bb612bc41c81a710f618042ee800f0cd220dc178925b0f462cd6941884926292c4e43d86010c564c5c59a80f3007e22445894b3590f618ac41c81a70c022cd462f487b80b618ac163445d99fa052c44342c79f62393a0d3c62b08ba0b1c78f902b10f60b848a483bb23aa22540d3803e90f718ac163845d00b611148158f1f05c217442ea857901ea3ccc01783bb112a069c43d4f338d9e13d48dc8ec983523f2a163c45d0c56016c799843708823d843cb82c7229215bc9758d6101ee069400742c780b611047ee843705c2174497493491bf2134c291823f034a319c13f8fdf10623b241634f6180b63ccc22084370c5618042e8812309a53cce22e82e1120e45241dd889523aa18ac02d8123007d22561f588949d9308349d04df99d923cca483ce4100b521f66fc805a88bb18ac02d90c9088a3d84300887d0c564324815805b088a3d848a4845d0aee241c0d380f700fa176c859851f09461294386801c920f016c864844508ba15dc031862b1ec2241c4ac91310e9e4ae48808355059a456a92fc18b060911762d5805a834f00f402d84451f5a117492081a7047e0bb43869266a263016c31590c9088a3d8460a8907a05618048a4805b088a286c50f8a150ca61e9448389871fe226d443ec83d05ce0fa4571883710fa44c2483c1ad0e1a490435086650cc63f1c1388906a057016c22288390dfe40aa7b0c5d514f203bc7b051d587da03d476050c9a4be28948ea86012506177402d84730aae2124829d2831436287c5068a150f4a1ffc53085330a724324200842f20a6244292fc62b23aa18049815259933e2fec4da51d58c56174402d8a790baa03bc7b091ad824631aa8bdc65f20d91e7641c86ff0f393e8e7d18732a1c73784647879b18a613a2554ceb71552137274dc5dd22f513a66f08ec72289138e27484e30c7d3a3650d864d141907960f28a149bcf118420d4d2d9bce34b26f9c64920da31b26f3d2831d1a379c77892a89bcf267437489969953321442e4a3798da2894696421b8e26007425341e5942626644e08ca9140d016e315805b03ca086c3e680691d3637cc6f386610eee10cc4ef91ab1a0628dc5d98fa09be700ec80f8603229217fc67f85070a8a2084135827504e629645e74de79d36086c6f9805b0f9a18ac8718603229233fc8d68d5f8a0e00f42668de7001e1d246af80831f1a4aaa8d6d1ad04353a6e10d8df303ca01a402d87cd0c5647544a5907f24b211c474d814f158949663e68a4b099a180c8a4908119fe14647a3501fa03e17442ea84c701d233fc9b851d58cc21ddc2198dc50d361d1c4108f8d057e24f28d6cdf303ca01a474dc05b0c56438c301914919fe00fc02d87cd0c563a6c443883126bd438e80f935b01713a6e83f829d26b6259c30185ff19fe4bd26f9c05b16bb18ac1f1c7cd07c618bc9488831251e221a4a8c1b11be5086e315805b03ca086c5ae8951036620ec6208e9b235a00ec87185dd229215a48838b56a39f2f744c251c99802274274dc05b0c5607940d9883b1a823a6c4ec51ad80b618ac0f281b31076350474d803f1122404274dc601093a3a6a39ec00f0e7a03cc2ed51078cc24902317c7e3099a2a7c31750e3a03e17542388149158942ee29d93b50dbe192c90d8d7d0d4e0a14456845711713dde80b8b2b0d312d764a88b5d0c56016c0f2889121761f8c871883b110641fc0a78f76a1c7086c02d90bb0fc600fa85dc95126262d760f2862b0366016c3008b5d0baa407c2e88e9b098e03a424e8031149a19bc42e93711d8a0e9c4358e53106e101c1658a291c8a263a4a8c05b0c560f8c851821b12a21f8c8d9495180b618ac1f190a31122319c442883112a24a3a851c6010f0e4bf210dc1e50c56016c1cd81b30fca00e410d88911d37180474d901f26b6111c5858b6aa0df4ee41c24f478e9209ac4104eeb86ca0d2243bc1ab0449046636e86e313cd016e0f2862b0232016c0d988770c02201c556ceeb13b1201e448880695471b8c29d87a517fa136c36f8bff14b6191c52f828508ae04d451d487780b618042ee93110233016c300883b0bfe45242ee862b03ca21dc0348aa310322ab48438119001e198c21f92409547016c30089d890ef20ec4488c6710ee220c1f490a315464cfc29185950b5a4752775d1490bba206442691ab0362199433183a7179f2fdc0074a8b8a5a2f3a08cc0f712b23ad42ed8517104209ac13a8eec80b718ac0f285d10baa3fe408c8a8b107647242ca85ad00b6052401f8ea7235a3f4449580b9051e394a762c665034e1a6a73bc6d70dc62782545c11903ca18ac2e88ff90baa20ec8e485950b5a016c0a4803f1d4e) (q (ReplayFast.packedGroup 6 0xc9441e892b05ce1e8c84e82a50f4241f41a78b2907860f04895800f02ca166c82180a5210e19244eb8371144a1aa40fa81cf11d638544e88efb131d0466483885b0c561a1495b806907d60e6c01c803d0b3620ec4a589590f460a9414f89131f5a421c08c800f10f6221412a802f07821e548ba827f0bba06b438b904b083a15842b388291d9e01cc49a8bdd134924d64c18985154625e2489c3eb12961e8c01e862b0736256441d92b7007231b451286a708a644b47c749078c564adc4e9488594d6420a43dc45f2259216e02d89cc90272ea44e841d3954e06b401840698fb601a40e9479d807200f43f286610efe340c9af90191766458a342c2e1077e1e8208cc68502321b74372879d13091a1650986f50dee278c3ce898083a72224342829d103e48440e941b982fa06e23d0cdf9112a29aa3cec70d23c625ba342c7db11122212298c00b0cd214c4368462fa25e213c9cd4531882a42f2254c5f31ba50f8e41e885a85e326e46cc898e82bf39dc4f186ef140d029e37689d0811b1c1c97640618232278c37a8a1280b712a48a4808d014e1f343018cff0a0e3e040af862b00b61a1429883e30c5e0bc4007937105ca020c030814f110e20c453387471f1a2fda317c08d16ba029a1f1c4a9011a029c2ee862b0a620f8c98842f1814e016c04682f102be12a43e691490c0633fc01f8541099a3d1a1f1c3e3011912a6053862b011a1f3480f92cd02bf18ac02d808d05e2029c34287cd007212a4301914919fe057c7c082bd1cca20c441085ab186216442408e268953029c1cd80390c56175494e8e2300b5113601c803d107232f4333928082bf33fc56540c190260a643a340a7814e030402d808d0a620bc455640c180b618ac2e891ad120d029e05380c10bba016c222815e818318ac02d80a7235a1742053c0a70c56016c04682f110f6180c8a480c10f323b1492086a10cc609cc007844d0fb21504410444d954200fa0afcdb5011903e658985da814f0234315805b007a00e43ed887b0c06029c706844d00163224861929d01f2016c41d85ab23b503e60af85b101f11136053887b0bfe180c01c803d0c56016c04682f1217a134c20c8a65018302348c8887a814f023443d9149057a180c2ee862b0fb6016c17885310b6a4adc1f5892b0476221c1568831106606f49208895074e3f1c5468821014e0db4226849f04564c32053c5b10182006c25489d108a6029a24ec01b04490bc6381806885931f4c38186ca83c720f41f781e305d20d3a07ccf9906d60342053cc7f142228543ac80a68183455c6368d7f13a224d46e79258814f212c50a409b857e2fa2046c09b00b603042228441011a18ac05382e5010603e431782c905e2433401f8d1b0fc6357c8a442f180b603042228441011a029c04d862b01f20b243f289131062319a164c2f10f4103e60048601093a0b22053c05b0182111431580f9011a110421b809b146e1e8c053800f12ae19bc1718241034a06240de879d13a1029e060808d0c562cd404d80a7007d28de060808d0c56026c02d8437088228dc5d04b358136016c21b8441146e029c222803907361f94007833b05c61e8413e827b254e0c842b785d4946f016c3008de11d8e3344526800f01160b8c59a8321063a06841b742f184fa09ec5fb42c98106016c3008de11d8e45640b0914114990236315808d0136016c178883b024616ac2c880a90591244e670935f1f4118be1cd8a3681f3016c2208445013620e499c8cbd0cce1f7452590ff01f10bc6315808d00b618042ea805705e10796378898481f32c349408e7d0da1023604d862b011a029e3178bce811b016c06084450c56029c5128441013603e44898b4912ae00ac5bf808d0b5630c45d0857508a61e8c2ee81e496ff016c489862b0b622fb24abd3471f41244e07c862b013620ec164c03f0fca319a07cc05b018218ac21b809b0c02175407c80f501d2003c5268b3510ba31cc1d382c90c02417487b806320020c0a07cc62b0c021754060805b0882026c07c802b122616ac5f140f98062428c07c40a780b6110421b8445013620e499c8cbd0cce1f7452590ff250239f405340c180b60304634895692cf3f1c8a249578182026c02d883b038a350400740c18c56241c4b3805b018220ec09185ab1b0e1642060c05b0182255a59ac83d080d07960f286a70c96282c4df8b7f14190306315890712ce026c99c86010bfe2cd45e7854701812fb641d90ac979f00ec26690bc966b026c51bc62f2365259e04d86010fca2e824abc5ab23cd21f61b68222818306cc02d85b10aee12b40608c0c8f3b486c4e942c78e1a460a0d3c3ef23d502e671d90ef12ad026e02d80b9088a18ac0d3809b0f3a1104163841d1d36289463692830ba212bc33e8a0914162e1c503479d80b6111422082c7107221f416f879d106d21f602d844508820b1c98b8839086e21f49718c6a90fb20e42ed887d01e63a944b3487d90724b8c01f42c79a5e18042ea85d12206438a05cc09b034e18ac43e80b9058d1e7692d883d262e1f9c33486bd218630ec6ac834e8173157c02d879d036602e44188a65248245242e840b98366370c05c91490362490435086631f8e2f3a05cc5d508ba02e23cec8390f3a197c6e18de7186e003a163c83b058e241c2ff85dd10fa069c3158c670f4633f45f68b352179) (ReplayFast.packedGroup 6 0x16442cb809112b241fc07c8ac508e21fbc1f890ff0bba04b40db8a6b10b6052c2da886108a609540e693352216018c2b1821b0c92289435587af22a6269210dc0f913a507368c38a2513ae274c31887af0f6226e446189370c4e18fc6bc840b131d02a631580430122256407c81b3107600fc02d894b1106129c0e6866116d63f647848699106e1fbc21c844302f6384c585800f0de6181c0549270839b252c3d1862b012203e40db8043107600fc51281cd015a2b14229821b08be384c1a781bd0d5a274a10dc62b0086024407c894b0f4606dc512803f039a02b4562845300b60e6a0e6c0f9012218ac0db8a2500b6252c41d8883094e1e8c0218959007e04b4407920121022b3c2c684cf21660f3404980a30292003c39e85b3230e1754639821b14d6214c12a8f9b13ae26e4157880313a6269419681cd12ba0cbc4c7480f81f2024431581b7144a252c3d184530c611cf699a8d410e791fbe0518efc8c63274c317c6a70c962742253c73517e50e6e07989f1163a27ba07cc62b008602444ac81b7007e016c65e87dd220a41fc0a790ff158a1814427845308ce11244aa853081e70e6c4eb40918c56010c41d803f0c6203e44a5888310da06cc3f78809094e02b4562859101223ddc22f84832186384c35080f318ae0d3a048c62b008620ec01f84a7015a2b14229859101f2252c436805b01221e8c3188c6d0c5e117c86180f3001e40d48ab86a713a518be5508c6d0c5e16cc050880f17d62852407ce770d4d129e3158043107600fc07c894b110621b43f7880f101218c40d9809100b627344839081159e16349b380a3029230ec2d985d50832129c2ee801d14ce1a8475d818b1ba62f7a483c05b0c56010c41d803f01f20244441894b10da1fbc31889cd101206cc3d18453120e271422f90c301e6003c6e184a913b127162298f77120f274c63686a70dae2742436c62b008600fc07c809115951aee4e289bf138e394460040f9829e052c07c8ac4812318ac021883b007e252c7b187ef012247748688ac5121e0bac70040918086252c315883b1ec61fbc3d18631007e016c5ae8c3b21862b142c8886d01e603a423386bb1c0216cc69f80911c86241c7c74b5d8086252c315883b1ec61fbc3d18631007e016c2369081159e16342579367014605242ea85b314d6393c73549599aa21e1c12183c11dda29649468cb5001d18c6021862b00b64a344ac803f01ea18c400690c292b318ac021894b10763d8c3f7803f01ea220c2ea884f12b23a942ed93672186221442983a104da1a7c11684af0f4627544eb872f0ea227425a5d18b0ac1292e26687e300b62f3c52585db216203b467f91168e4f39843938fce966b221c798888292df1ec44b74b2998e628a419489a4949305fc0f5486fa3d232f205fc0bf0fc6292443f40bf906602fc6a8886f19f529262668a491aa2213c12187489627038c1c24acb9072221c44187d3112101ee03d8252955b19ac4a74aa1889e27da546c1af0d41299e4ec881390262752532c83d13ae3d8c54491e8943320dc50c85da946f09b41274a1981ee3eb24cbc1af06d20c6a4c8ca1311123eec5828dba92df073481e40a185be02824abc7ab1b59244e0f091f28143028477549078cbe1c048f185d501d22b7c6548d0a91d7264491a842b132d201e1768807001d21ee751880780b649b4228926e83cb1e740f28a0a8f3b1bdc741444d8d0a282c37789e6823327cc922904d13dd025e005887a80d3166c4de40438c56046402180690fca383404b894b07a6216c616844d03660a7441d8039007a26e44ec8b890e9e39945b3882111d604bc2448093013e461c7718d24889b199c22688112509025e31580690fca010c5d040698c5601a43ed8e0d134a01a408c862b0f3a06cc3ed805b0086252c14e803d07a627344e989b9054e1e844ec8b890e9e208416a933712ee17cc6e981af1d761a841128fad092e025a3d0c05b09211e7602d804300d21f6c4a582a71076045c248462f938e270c5d489be822f197c87e40698c5604640219317100d010e315806913ae255c315803d023201a408b87e51c1a1e840d9879d144a252c1e982a7053a216c1518c2d1076010c475862f120e2d9c2638097107618ac0d989d3134a0b5499b897712de28a41958093158a244c2c8496f9d8e37847268a6a812f20ec02d9017188216cc04f8ac4808718ac3f2894b05460f4c41d81b30f3a383401c803d0cde0cec897874f020620dc6a082cb13a628a414089a513a2263c195933718c24434021842d1132025c8314957823226e2489c5af091e08a4112836d035629ac6f049078e6e2fca317c7e5110e21fc151862f250923ae01c928b001d1e863158069022e1f9402d88392026199c15382a30da21d1c229877f08ce14c64eb89cd0737272c2cc89d080d3308c034411793ae275408c811707361b744e9439b8c5600f40d9883b00720e6c4e98bff08a62d6456284af18d632247d68b4b170d0e6e315883b0072274c3d28bff08a62d642578e58822f20ec08c8039007a18ac02d90130fd20fbc15385311876430c5628591253a114c23385b3022e275c4e6839b1431045e32f91f3106e482408b8e428d0b1ba4998439b93962e544e8411987d604643ed894a823304641f5862b190104661f5862b256e0a0401c803d0d0a01a442d89070232))) (q (ReplayFast.packedGroup 6 0x22b44508029119624644a1841f000601d417b8491092620ba001c003008e19d220fc54b0ac213ac215841f0ee2124403a8047008a20bc39090a6892315842758a6d0922224a286c003008a429c745850d09791e368a7803e886b10d44da473d8cd2103c5b246f38c9a2752373c3a3073a052c79146b99db226e2348ced91601196694b8b608c6300f4161462f9d8242a41cf462b82a21632298c5930b1a05442984627a2e637da2a4c2ed183114c689080af0aea002c285c6090895141e3b290368a0b071c828445788aa115c51e44c98bca3c82253ccdb1406177c4fb44939db619643b844919d560b44612877088673f1c8c243e395a2488a1e6c835083500660218018873706840ec822680cb0d7c1698064872f0e6434c803d053e0e5c40e43998d3214744138397892637120fcc2e1063a3f7c045910e82cf059c142825f03a23d0c15a4181830220cc41a916d0d921f8439a81f9007d0d86438887302a90cbe61885930c6618d402e800f007e1f94695424d8fc61f74238423f8cc23b2c34f81b10352446c27980308267197c45d4131826604c4195421b8efa324440f421383621a6a0e6c7011d7506ce37189ca82331d7c3b088b081f320f41f48882818f25dc1b0895c818b1da478540bf905e2d0419440a98fb60f8a048c7090a8901ce8688f70808720ec315809100e602a4601894b017e496c0628043158a351c983405b8f1a2082021c62b1806031c0d9803b1076010c02d84630a3e11a428c90bd0ba2176c3e78e1321622db4076879910421a841618213040e0d2a062c0a90c560244601894b017e01cc92d8a4b0f4102fe3158091017e02a60398091107618ac06280a90fc610cc63340a98c5620ec0628073012202a44a588830fb22242054c83b0c560e5c84384c9015103ce32f86fd0d8d031603980911076016c06287e3099a2b947ab8e21153e03bc07b8399001e33fc52c40c580b601cc24840a9808618ac02d800f14f242c41278d4b255e3bb2039c0910c5602a403980c5180630b407984cd0cc23632079c62b012202a403980c515c600ec41d804301e62d6483b90f481e718ac04880a900e6031406381b310762a24021805b08a6118c28f84690ba2479437389d313aa2ffc53240c780762a0a062c83b12560b9c2918a1880e702a4048883b0c5602fc9198072817f300c707894a80e702a4048883b0c562a2401d8043151e421c05f80c5158a16340498073012e16bc89680551d4e2ddc53c85db106e0814535860510a612bc32483d325d63bb411689d5134a31647d140738c5620ec04880a9018a16342cb8ac50126010c84380bf1512016c07980c70192027c7d6800f1fa220dc60d84c9110a29042ee82cb145215241cb8255083a1a443d1924d0dce4eac2b38561105201cc4c891cf136501ce37389d30d523b3c0398935038e26c455189a6818b20ec293851f072e252a05fc83b08de1f9c90140a9812220ec3158a8900b602a426680bf2102114c23185308153024441d862b151200ec05480c501f22bdc5ea90bc81f318ac06280a918da024441d8a89144a016c28285b507d224ac44187a30a46149c2e88ac50b1a29ac42980a50b663ae46258473045a08fc33883ff13aa274c3538459123a24945cd40c5812218ac01d8043018a300c70540c58152024401d883b0c56031412680f39076016c2d9920e818b024406285af17790316315809110762a24054805b1f0603e408c83d301e62b142c680930192031462c88eb077e0b8418e40f3907618ac544845301e50466048883b0c562a240548a250e2231b4021894b0f46148c2938faf0d521744562858d17ba06f453580c70192031486c91a91bfe260c944897e81f328944f989f113ea1e9408c40a98122010c754846f0fce2b14054907706824392054c62b107602442378ac501264aec75483d3151200ec02192e3015202bc7538b77224229e42ed8a6b0c0a214c25792eb074637cc4ea822d134a31644cd8730815320ec237858d158a00ec04f85af100e21ea048c83b008618ac01f8091015203e41f88b3481f3024407c86610c56010c41d803f01522d2459a907f0296175490486b8836f169c56e40f981f202443158043107600fc0548b35029e2b1422989d3036e1e8c3e68a250c5d06de0548043007e02445a489b9107618ac021803f012202a459a8b4901f2016c0a585d50bb6131c30a81270206216c4e990b1036e05944ec89d117123b8c325882f0ede1db45cf41b78296053c885907f222a1d1c99a874f25c2276207cc0910c56010c41d803f01522d2402d8cbd0fba199c43783d320fe053c0a2814b174238642c885db0baa16cc2638615024e4cd45948e43037a3cb2054c0910c56010c41d803f12b203e40d980a920fe053c87f8ac50b2229ac2388483220e18ac021803f012202a407c814f158a114c0db8a25039a1e8c31841cd907618ac021803f0152053c2c885970122256483f80f9158a11c43f783f1036e289487f8a6b04aa114c2ee812d10c216d442d81cd266a192419786a704350cbe3158043107600fc05483f101f2024487f8a6b0f0e141c42d895920fe053c56284710fde16442cb85dd029616d4430812d036e114c12a81cd266a442c03185630a9a19240078041144a1c6c10d86ab05260cbc4d9850b0a2a28fa197c83b0c56010c01f80a9029e) (q (ReplayFast.packedGroup 6 0x18e64e7855f8a962732272cd830b1907165d889ca81ef06a40c440ed986e18ea040c0810cc241143a787771d9603dc3bf80810ffe1b6400c87830f0218e441984e5038a03b4222855e81db010c4258849074e17744b886170baa1b3c07683210352003a272c08100861dfc3bb80f70f063b2c3a7884b10920e9c2ee84b7177a25c430b84e51ff918e636c87ff008602043bf877701ee1e0c3a786610c7230dc6e1800f09ca185c4b841c5887207124b8c84926f6216a31cc661159a18e236cc0f701021e0c36c47ff808602043bf877701ee1e0c5118d730ffe1b6450a47ff94463a7c43346d98cc21b6426784e508da489c6aa91fe8db3198441f8639906e370c9034181837a3e12040c0430efe03dc3c186610c721b6456688e3010249d43ff899e8103010c33086390db21e0c07b8acd11c61ddc76581030e9e02049658e47277e26344d1884b076621246768ef71a1217dc47c40818f061b648a486390f021dfc7d48081030204ca040c78301ee1b6456691490c723b2c3308971001e03b40408fa10aea15ec41f8fc924b9238e42088e3080e003a4b8c4cd1589252e7d9894a8db31dfc3a786d9133e2e244c946d98efe1b644ec47ff938e288c6b989b506aa20fc4338b010f4606f48f946d98efe03dc3a786d88c731dfc3bb80f70e9e287c4ec804312e227244e087ad0dba1ffc4328639109125c60218ef1134226645f0861f1cea25c250fd2b3143d2bce42187eb10be003a566c4cf087e05c207bcacd01ee3b2c3a7884b01de0e9c3a78c5f02a630548de803f15e62dfa62fc3a70e9e0e8439d8c150bb12b363bf89d881ef3b2c07780f7127e04a42ea40f79d9603bc5668fd70f061dfc97c80f7001e3f1c0938f6e81ef4be426685db023a03dc01884bf001d2d5642e86a1074e13024a5c03f0fbe2d52041c127190e1804041826d1295315e4168f8a8ab320a442485590cf9252613b8030892b199c4a4849498a347349014c41812641423e2c089265100d601980350f89027e04f8ea48507054c94040dd9222246447888b9112600a4141861d0aa6037261dc0891dad309e8e186ca85cb20d417182e49833164476680ce980700b46478de097ef11b469a4bf3824a09e418c83c897db0e8c472824e970b45bc64387951f79262615381f092b326245c2856112b225925f5c6330fb230b25f4c9cd170a25725f1c7e30fca00fa175c2eb001d2aee0ed8aba85cb0b7c1728e010e4114c62c685930a620544890857697bf22040a9887e87330aa414d881e872f0e641cb869a8b17003c01f91770872162a5eac709194125664ac8960979f199c7fb47218e421b1a1c5d011071631c401f465d810a19725dec00d0cca3c3a5dcc43d0d3d2ece1e38ade872f0e5c13982c29753197c6134ba1858620825cfc08506ca0c72249c49310b908fe4a1877f1f722af45578129047d01fe03f800e972b1e541094b7396e6484a5bfcf4911ca06147ea4b2d8d1e15e2177c66106ee2cec6e882ef087e003a35bc00d0012315c35b869a8cf7117c51944a18b4201c41af87670cf61594596882d094119ee038835f1efe19ec0328309022a3b420a1c14502860d3a0e8c64b0ca207424afc03b12bd2dc6387849c96cb0b841d14b618e8e148c3a54b5f8fbe34525aec3e51e552d6604381290ae92d2601d803d07f12d061d1839d02960fea1a9c2cd06a525c63108970927f092c49f47c38f860f6c4334b2993a6276c65e89d4961719546f142c7888a0b1a43dc19f10f64e8257bc1430255128e21b84a28c57165c3154ae78d361a640d88ae68c5720fc32f8133186e18aa572c96b0b4227d2571c14f110d2b7601f81eb27b52b3e32f86ff15452b2e13d81b495474a6c92e4a8f8e022a3a315c62b1545125633387dd092a3e22562c667007a1f7c80e47f18d9245b43f84aa3907e0b8c7008592954316542c884670b652a7e0a98c6e951f197c89e448f891e1b2a544c46d0835128608a84a0950721040f0870514f3199c7494a678c6618d4233808d007d21f64f786e913e9127624e887c94cb445c4434a4b86ca1032520c9d30dca25da51ec7d31c311bce37989d086fb0df46b64a19832200047bf83010222367a24cc3630932321c832449595a21d320a3c36900361c340d784951e3a45945af82e52601034e00d8deb014a2f640a380d282e345240b84a0390ca0a5443449c58cc21dfc42a869909fa2d0a4cdd12513e926460b0812a92bf00f41fd49598856257a4a5c2e1077e45e47f6494385c20efc42b8859157a2b7c3ca811d25ce06a42c0493793c21d444f24935999227ba483c75f109123ae1828301022209a478644e389c6158245bc82d10521b945ee8863266d221641d8b3a8bdb09dc16244e18bda1714270884891071e14698487b84d60892437c789177121b60158243225d216e4fc85f31445209e16f913c901f028c04f8b71001d1f5e41f86c723ea3a9232cc659252e1f5c8934807907e161c0a8925c8f9f4a6c92e8151245d1e8603785628c570b7c1718b771c0218aa390d11f0d9919d65a88e190146470a174ca3108da0784380883f0cbe45b448982eb001e0ba4487902316d112de419808b1f6d124e27e832125ce15bc3074491896e1ee4395441f9f8e04a4336869f09fa104445b8030808f10fc2bc8fc70d3d000e2a58f3910921584134811109d6) (ReplayFast.packedGroup 6 0x236c47488f7105e0674730805116251c9e1ed8ef10ec60eb442684ed1cbe337c1678cd30e4e22d446a88f111d23984502830306ba06740008b1382d24eea502ccd3075a213477882cf0ab601ac41780e3027238ba1edc3ad1c8621143fb884d0bba3bc4276874f1cbe337c16782f306e63194183835106be044c6c488a1116a22c446d88cb11ee35e42ad806b105e38bc1e9817323be281493282171c26325c7af8a1682e70f6c1ee8173162538be53f926b1c5e05ca726c3ad1c86213477884ed1cbe337c1678f390bde27e445088b51162232c47b8d491c9a31941838e5986be35e2726c3ad109a17bc77884ed059e393472c4e659d0a29fa730c3ad059e0e0c68c828d1d093966719882e9c9f1984979438b907a0e2a726c5bb19b205a468c4e4380860eb44228ab1109938ce13391c102d90a0e94d82829c5f00cc07146778cce28d20b6c67702d9389e16f907b1e9a1032710c437208215da706cd3b06e9382e7be803e9c033f5c1d14dff9d8e422c1904c578dfa006217bc2f718ad14ce29986190c7d37e64218ab29bef0eac11a4aa1907e2a82057ca43157e05440574dad8b5647c472085771a4e00741ba803108be36b26f8ca692639378e3288fc099c714cc3d48acc883f1dfc55e89c51c7a215420f870d16d90cce1998ce29ba301348b58df0950320d41658a80809b013442a4dc380fa15da6c3c00d0cde361a68ac75f1a2936ee13c8eb292934a942ec9025129136d63e88747047a4892243c487019d039686d80e4888719845b5877f1dfe1a647cb8443087200f47c68d869b5b13e42524da58aea15c40438a4d22e1367e0448d7e9b1b09bc3a44d878e8e1d2c29184d09af747441ce4b7586ea0c72596c6690cd60dd2558c9cf0bc6276253dcd7b142d28d63e58746944f01fc98e4949929223942ea85d90a4200fa4a4c0f514f51a1e3838b748a0b197c4e989a51562263c51382cd0a0a1b4c37186dd1396275c22285771a4e018c3cc925f0d4114164d28ab1131e0b34513865f13a6199433188310c9214142b885771a4e018c03e8055208e28d40de81c712ee497c386849d0d4214044a44505934a2ac4513898f0cbe274c3328663088a1a3c3439047012629a41b6801f22ba14144bb4ab1906a160c63785770aea1a3c5968320946b28d45584d7f808e06c474c8577063a10fc8cc4047863e011c1914d7980ee00047ed4d739fae45ea596cc0b13b1011e41a80472331160e2c183cb990e0f141e545838b062b7c04583c70af21a5c21f8c668b0735cc596858318df19946374d738af22cb62238de08797182c6438adf03620f2c1908835233212de21f869e8797321c0d8860b15be15bc1e54493970a0b8425b8c870c02213c0d8849306420f2e34f83cb18dd12de170906515be1e4c04584b71ac22cb441b4d5f8ece2942297c6190bc214bc31f4d59805e1e4c84b4acf907e2d442d780a3159e39c26a8caff0b29352e33588369a8b0b2c59d4d3f907630b444083eb1b0521ee7eb8bc483b7076c43d4ab1a08241e45584d318cce4d523d8c7b11fd134be15593209a5b19a495a4d2b99da22ba692c5e9000530ee41d8d8302461fbc01f46ab86d230ea251c45f09450a4e35582930d4d1bae375858c9a370d947d34d158ec2307c55a8ead176933ce2f78cf299c3152c2158f6899bb223440f4cdb9786210495a83410cd21b42664c84103d2485c956408d83c2453c0758703192e464c0a7803f23860a74910808d0916208228ec81f0a3a1fd2612c2d71849027e41f922f0b1a028c04f8aa2901f11b4237883f101d32be99689d8995332a40a487ea99534e1c0a4800a994320c46d24c91834a0c82341c8ad0a0e06643414b25964a1f047934c89a13e0d1a640c355059a3c52615d0d710410bd6325882f18560bd44254c7d8c2e290a471c66711c529de6a083748dc31b8453b882b17b931c641382531e3a31be3318374886737c42198fb8929b3bfc4a646a590561a941964c15832230547554c698a762ec44028509051222e2633d199064130e62a58c3898c31bbc6a24c5f8c9a29422fec5fd0f4131766ae90e111f130f630b858725ee219261bc6211eaa1902001c0031e6d034e1b385af01a53056414882d071d26b64d686e913652f6e334866b00a92e7e7658ae696ff16ac71740e581ca4c725aec6d721750cbe021832e9667384c8744691864a1a4239ec00d0e7911760a6845c959b1ba48264ac5a332317224ac7dd0929292e3728c5a8923194c248429f8b462cca060c29f0181291e078929e8b3b16748c746d58daa443207bc2e301ed288e16f8b9e92df1b544b74a1f85ce2d72080c2df149503ee3ee8bda81d7291c709400f81d6003a072c0e5001d03c6078800e80f301e4007407d80fa003a02fc05f001d016602c800e80bb0174007405780ae003a020c041001d002e00580fa81ff002c0804009801203fa3f5c00901f5162e0048100815f002405740ab908602ac31a8633161a1faa055c8430156162c3f5c7eb143d25c64c38c3d13d1162e1f88b0c815701ec65782df108600ec01e80ab08c6351c783858b18fa06bc0f640ab908625c40558a1f9f5a2b524b8c07b1086337203dc2df1086292c052907b07e20fbc82d8d8321ce370c0f6807b001d068e0d1822104461c3400f47ff9076164a36cc83b11220e2a31dcfd71675)))) (q (q (ReplayFast.packedGroup 6 0x186c4348a0320ea170409c890a94ab107484542db8762369a08fc11f02c508be417872b0e5a0b6c25c84b3045e2952682c0f1073d2c1e0ec8d04949f2c1c5274ecf885e1a0247fc8ff05693b1634588369d6b094c7f34a4985422922759c17703d90fae02183eb04923e7c3a484f30c2511ae006846b1072480a4a6c66320ad104633184110d310b8e1719020810302044a64a57823632a2035c06b14ad329645c85c688d311a46524ea5948620fc233862d15453a8e488842e8a931824643860122e643e42a44d87888a281461a4bd78c12321c30082411b0d1c3e3878543095920063d18b1c85eb1d8c17a46ab8c962f5a32ec01b06d2197435540dd8f4a2e1c92b8d7d1002037475b4e9f844e09cc1144e9b8f6628ea403c415100d18f649e863c9d330a74894480788d24dd21e6c3cd1fad1f5670c8a43157e1c0c3ea880689632ae4258491980522462749ce13256a3f9a06bc0d7097936366c691169caf395c4494a358e1a38242f78adf1469105e2d584170946087c69b41238c66048a5d0c03d0fb22e825cfc661173d352e1718d4a9d07068495f4e7d85be346a73bc36923f139c61ba85749cd7213c9c68a4c84ff217413f8c869ccb434c98e4e61887e3f5a6f3c6691bcd36c62368db0808f02241b481af008d18c69098f590c6215126a4c4471a910ce670983392639033e53480ce9aff02241b285ad1afd39663858c7186c631c2726c1d920b1083e0458c6f041e00c2721c1af0e1a38d271dc6611dfe1a7a719cbf30d3d38c65a691c3219600fa717c7091c6938960a88b769c3716c42b94e038cde1d2a26fd32f107a3284443834f06c61af40f6425b8dba096c3d6850910c9096e5e586dd1c062b1c09f8a3b0f5a2e1c92b884b1092045412d84df14bd380e3d68801050a2eb26f7c7ad1ce620026c7c6630cca2eaa6bcc7a307fa244e42089129a330b9c68c803e955f06bc1b18aaf1fbd35263c586a08327064c1d98bfa8217042c5074d1987ce081231dd0870c76291a682c24b1c05325671d8300948b436c98e45c78ec21d7c456425f8b8e170c66c85e51161080e18c831504550806100820304be48fa4a5c1f3235124c69788def12fd1b468cc82df0da22fdc835821104160c8a33ac7070cce252a2c9c6690cd6436a28ac6e514250e1e654859281a32eac53480d0809f16bc33a846712623f0c917404b85aa291460e83d91ada3bbc78a85151b2e00dc027804b11ee20bc64a838704b6389246eca0319162372633c00d22352f062a58bc082db46642d8816c988b1d3c653416d811205b2616c4670e412ec69968ca697471bd45d84b958cbe1bfc5bf409f8e0e119c2d7809e96271bbc70d4acf910230b49428d82815302a46c1469d8d3a1a8441a86650cc61e6403f8320955f1e2c6824aa58cc62b52542c5ab1bd129fe4218b3a94eb06bc55786a0946b38d40d68c86940b19943318dc292d74e9c98e48e785be07848dd8363236e427c5ed831c81cf0fb41ce839f01ce32d4078866d11ce293453a874491cf092c12180f101ce131401848d9807200ec6bd8b40919733149248746918b1a742078aa4913b0f4c65e45fb8bf6363a393c467159d1c8e36e8a848bdf16ac2228d268ab70f2c2bc8447087e3b1c63344ed98de15e2221c70d22710f6e1b1870d18e10eb63868826860f099c70942e58c364212133c4370ae1097641982e4846b199c3bb8a3481ab2dac06a8b950efe1a6477f844309e24b7c6438de081ab311406a421b85be3fda109c747103e086c14c82c2833b0b7c5e7416d886e15da089ce730569038e330821280a33d04320404985e6390c7238e6703ea01241d682cf15863bc4426826709da228471988db105e038c028800102d241ba085d14d142d038e1d6884d009229fc93581690b7601460248ef104ce0eb442684ed116a23dc45888e71142236c167819d174608d402880e3006604e47324077a70e1652024c2cf075a0c1c632810b1de22134276811302da19cc024807711423e9446d88cb06be20bc3918381070a04e402285ef01c501de1d6884d0be60b3c1d683071de209741c280451c6204e4426811318ca0d7c03b88c511aa2b0c0714049859e0eb4183884d02263bc4632855b00921c9c12e8e31070a04e42dd80e311b223241ed47278092156c08984ed1142232c1ed4173a56a4c720b6c2cf075a0c1c426811318ca05b42ad804902e60f6e1af807682e70eb44268ef109da390c16788c5119623544508eb104ba38c4507838507ba16ec071416d875a31941af82cf105e3bc4996871b075a0c1c426811309da05b4632810b1c860bcc1ed8a0f1f4a494412e8e311b122a0c1c28a07008a195c32a889d113e236c46588f702e617be79c807687b70eb442681131de213b41678eb11d56228445a88db119623dc6bc82350bd228120b6c10b075a31941af896b059e0c1c422884d0bba018c71c880c82170eb41678ef1109a337c72f84ed0e4e155c08585ef02da319418388a1116a232c47b8e5882db042c1d68e4319be397c4268ef109da17bc45a88f71cc216ec47482cf05e620bc84c816c8217390c179909907b63bc43b183ad109a397c66f810a8e4f39347218ef10ec6397c1d68cdf109a0f6c39389f91a92042e589810b1a3239840b48f2911e92c4e7788763075a21342768e5f19be0b3c45088b51c66) (q (ReplayFast.packedGroup 6 0xb9c41e8219069e01cc6608eb9054208248bd81ec8413086417383e9107a0d3c0398cc11d720a8467b824f005e00ac135820905522c5a104c2e707d220f41a78b2b202a074c331863b007e1f64495851b104101ce17383e9107a08641a7807302fe0a841c9820480e7082417383e9074a20f410c834f00e6069c154c1e108ba303c678803e80e7082410c82e707d20e9441e834f008601cc3f582a9007a3aa40f6407385ce20f422e807314f90aa617383e9112243ca104c2e707d20e9408d883d04320d3c021879904120aa45958d83001a243c0bb87eb1ea21a8401d85950b22120c23842a998f2276410c820902361e6441e83a705ce0fa41a4834f008600f401c81e305520a6c0f4800b09ae3ef47e08709102a1acc2388fc31fba30242814fc380860dc446f91a49f83208435084f71f761514240936a9f7b0c4c31e4fbb89ee35dc2a24b2b907a07b43e980f312561494680803e8413046c3cc883d05ce0fa41a4834f034e078480a820916561a827dbc04323492cae41e8d830b2224ac2ca84830fb22caa10cc219256a198c6254ca9840a093c0158ca89f67487c3f54ef1962e023c17147eb873a1fac1d242198cca0b9c5e2420b8416086483e4d059fae34121ddc7a3107a3bc203cc0792639026e12483e5013501be2d085610ac601bc768417d8aee0c74190841302fa06ac53492b506dd08ee1dd823b16c93ec68f884fd168a41cc8848fdd226d3ebe4ed8db310cd3eb60f0884101d6197c6444f019896210c1738fa9263a4a94078803f07ca0d3c0f486371e0216427d4c2e7030647441a74493877e124a712c3cb10b107de2648da682cf07dc0b34e0d9b42097a49bc93713cd2d6e02189ce8bc34664658845f1c4a2aca188c3111c190d861b08be284bf097c2f085c2838b2d6c0e28a3793a21d444ea4989906a26220bcc179146d3e8e5349046814f25dc05389d49f4318fc29d89ca9f37177c4e64a59906a3e6a39fcfd70e7e4d421c3c243073a0e8441a8fd72676296420a83869a5315c4694850109e61d121e8c12907a13e7e1738d3b06ee4ad20fccfdd03f10e361c6931c9f3719b439c800f07453e6681880dc9f0731bc2ad4f818322065c4bb8f831f023e3e35c8f8b95a6276a7c1cf83105e192c4e94f838aa2154c44b89db0f83186c569886513a61f0471589b89f0321040f0870513b6186c569886507a61e8c36488350cd63dee3348f77a56a0d3a133cc8704cd36966d285749edf37643a587471682148c6bd472f91e2248c11984dd0e5d3b9e29d87228ab715e42ad84470d2e378275ac7770cc21d1c61a8d978e8a435c9064af98cde41820e7c1cf02de00145cd43399a061c2c6ac40cb90820b9c6258bcf0cd619a452392b521ce0d3a025c0a505ce20fc6f5859508da474c206834f121e032c19c80f12011000657c82d5009600046cb468f98de1a3c96d4de98b6237a2276c3cb088e13b25dcc6650cbe20c46c7809d06ca3ad2186c83523320c345dc4ed7869e25349c34dcd90523b9a5afc2e1107a0d941f48a23162e32a41a4429385261f1c58e4b4581124a8a598c83918463b5c7a544b78cc612da587c88922d129be6e8884f14dd2a4642e8a6f9662090c643488191022a44537493b911231e2494c2d3113500d6310803510c919564578864821b043418144a1907e199c5a28b5e88571aa4356865508b10cce21585a30c961b5c29d8bc7229a065c0cc8191066611fc2508dcd23ed0ad69da82b492070a444854771812e29a21dbc34f1a764ad2028c3df161d00961348903125224ec1db80250222043c028877080ef19bc33687430a42147c03b8b6480a3159c21580509cbb1d8472e4f6985c204ca7b0c5dd0ae2129a7afc46f184d3d5e75c892b0492360a2a4c60b0a912c9e42184068fd7046c3f54add8cce2c9c1248adc9e9b3ac40cb88ad00ca3b6c8444f4b91122b6a7a4c073007d3d1e7eb81329e8720fc59b4f419bf620bc740c2d31da23a042b24f339fba111c34f83190af13cc632f933c9e5b19846254ef19e96486a133c2671de13cae02a8f2b1fcd2ab63868aac9e5701f41ba83709ce3099c7384f2986ca2bbc0478f3c9b4b369403e4a5785ce35ec52b83a49e4f0b347774f238dca42343298b2518b62ad460f813f12152b865708e709e430c642ba4f1f8bba47f262ec64b164a317232ec5b10cba33420a3c70d035e35f441381469e1f025445c4f0d91223dea785c1111e053c1e52b839c917f20f47b188bf21d53bf683a915293fb285c02189fc93f727ec0218a0e992b267c4da82cd192936ee4b18dbb07453bee1a0909e858f19941634ef18ae215d422093889ddb30dc6fa890a92933f5c4a448dd986e2372117c82f05ba08ba05ec0bd194925565e2883b110e1d1c1ca87470e8a25540c28ff9087e01742ca4eeba33203b2730ce6115013b6641c811681bb2e1c24884b901b904de645863f1092213409b84e722a9361e2d88d869daf1bf41414e1da2be22fa63cc83b17d631e401f8d831c390b2623382c891a3234404c4d7d9b1e481264fc7e51b050a261668e9c804f009c2978d7d0eca14e42f088050c7e0a2430e8c9e96ab15e40318b548bcf02146c78aa6896712cc2f385be955b06b471a45058a0a2dfa483c5f7120d2626335866917562ab20f8c747219e208a0f7c1ef03e22624154890c8b83) (ReplayFast.packedGroup 6 0x1614211835b1ece117c127801904464d440bb4223857e1f4419d919b0e8e232c24582a1044905de21192270c5a18a422985870af616141ad8f6708be093c15f87d10c2e16d43a7835d0446062c662924902ee0ab41e984ab20aa1272255c86913f9088e3a7849d04464f2c50a449da04e2832111c019093a20da05cc3510456088c00d81dd0171127670986d7057e114c58d81bd09390d764e389c1137e21242ee8e510ae210748a6424f8032185c01984b51c8e13bc127874f19fe0d749a884aa86bb20d4337873906ba48ac4b5424f803200cc27787d10c2e0cec127883506ba092495283a5071f0a7466e435d9c8e4b2c4c58975137e31fc0de81c715e2268a127c0190066391c27791571b6a4b0c72d824f0b92262c4c68975137e4af44b5857506ba192c165838f137913be3e886610eee24e225ac7d10ef20cec3bc842100664b72210c8c712910d6e21185850af6161c91387d10c5218b40198395096a3ed4236802109f613bc441877908960cec3a392851cb61084150931916660dac7238dbd131a26ec4ba89bf06b6256a27dc7d1046a0a8408b44efa44e0a0430b803326aa064e4988e472596271c4c689bb26d225d44df92bd11c60d7463989a310ca064c67c8e631e263c5445c89ab1b2912d63148395244e1f4401980191ff23b54961874d09f60a6483444ab9316455c4c689bf21822aaa211d2270fa218a401984230cda133c236845f1daa1d3400c8299094f223489444238b0a161c2118d410775128691d89d88847489c3e8862919fe36d4333839500321284211874900620a6465144a1a44e33fc6da866700321f4401984c70b9200c46f082bd19b90eee8cc83ba87d706849cb43bb80fe25aa1cac667202d0e4e0db80d3215d0cc641d8d4100860d8c16f8d3b256a29dc98e8349063a052c8ec42c388c616bc61842a99756330a152c043139e345c56142a3a3322f12149c5750af216ac7ce424f80b220da087c043194e273a084cd8310ea3332019c0330ef22eec444903302121de449d87cd008604a41e4827504de3874897866d16de452a084c779111224ec3e6879110ae3ee4763888109e6445a019c10900861c6c3fb803313a22764558810f0526274c15187cd049d0a8e36b864b0086273c43089a520020b344268849076a0ecc3b688ad116220bc4a28cd9039632e458d851319de1f1a149c10f00661f341498617125632f44d2900107a64a3c16684a08527199c08780431562276401983730f9a273c149882d0aa63b944e585a3109a0e9c1da83b3194e3d5c731874f0c82269480088d501f604c407084af0b850a4e0218ab10526273a087c10913a200cc3e6898f021e413c4e9429385261d3c07d84af0b7d0a4e65389d8821f010c55889d9021e093e5c68f56821f010c4ec8ab1134a043c42442099f6247f2087c043139e0dcc4ec8ab110761b5c4c782e10e9e1db43b78af9041221341d38f030222043c64586170c32187479b8647110e2734296928f1a7603b4091804114ee01dc4e583210a56062c2298f65147e2c6a104caf90b2e166c2d185a7139a272c4ae8e7107d630ea019c7f7021200cc4e98043156227646e989d90cce20e402187cd139e329c3a7874704120c945398d4b23322fdc2368d9b0e0a35540f542199bc61714417864f1b4108263338fef178900ce0218ab1137227644e889cf0dae00cc4d2883d0432154c2a886390412213442483a71a2e0ec41d78fef0eda346c69d88ad14be257453b891b112623f418e832106c6062c4bb8e6f0381086636b864b1372010c4e788610e36213442483b1075e1db44178de3115a0b741bc89451126171420484b5052508264d2883d06a221341d38d171fde34ec53b831c8067274432589b90086273c43082d5105e27444dc8ab113b21c6c2a8855305aa0c9436b884d07620ebc653876d115a297c46689451126072c65c8b1b0a261f1c90c803319de0cc41ac809883c723c44498e851ec9042633087cd0eee1d1425781e3008620ec56788890212082401e82a31f2e221c30b82190b5a34a210cc043139e129c31c85be84131f343bb81e30cc21d14104883b0086360c44382191f2e1a2210cc83b0f9a221c3bb81e30cc21d1410482190a3e383c46f92df0d11082641d8a7d15f2092401f8d83041104263e686611076078c0848887049e0e545e2424f90761f340848887223a1ddc330874503c63e3434d869f1b561c244aa92de82131ddc3e6866110762b3c44487450086273c38d86170c663e5c084870913bd042625787f71a72276433985e3109a21242e18269021218fc4e585351f4908663848043043213bc28b841109a108662d78821053209ac161801b095612b42318f968413132c28f8a690b29078e3bb8e4e80e701cc1f482e7107a010c104803904320d3c0f182a103d20e741d28bb70236002a10cc209007a01cc1f4804314ae0a94122892b256a312c2bf84131ec24d5a104c2e700860fa41048219107a3ecc0c38836843308146548f06841308246c1883d05ce0fa41a781e100e6010c4e7892b176228341dd8a1484130b9c1f4883d069e01cc02182090f2e08640bf87eb074a0534495880901f1086641e807304121e5c17383e9069e07b43e98d831255082641e82e707d20d3c41b818303da1ac433486bd148e24ac01f851b181e492c410407387d2))) (q (ReplayFast.packedGroup 6 0x237c0908595106a0b9c09a84af02a6010c034921c82a7273c31c8f9b0b7d04864c7835f12ba36245148d9d02420f4c1114081803200444c782470d460d7c4ae8d8914520d447fc80810a4a405c421813505ce42ac0a98d9c826b26e402489d9026a276c44480a8826b48f443287a31da9020600c8011131e0d7c4ae8a2906a202044ec80f913b6307c4ea877910d221941e987a30e8a20d42064081803200444c782471396168c1af8a29108a01244dc808113b6237460f85dd156227548c692f8810300cc0394019931e091c4e585a30dc61a8c1af895d14520d4430b8ded108602944e6859508a63fe4114801913b221346e982fd05ce158c1a5882918c5006612386a30c2e263c514835f12ba02944218d890b2a3fe4229801113961b8c07c89db176a186c4ea89cf0ef200642ed85d114d618141608daf10421e8c8b08527163a03d480b808113a100464c782471396168c37186a306be25746c481f51452275c29d8843014a004430b8ded0b2a27342298ff90b322ffc23c847d084e005445288a7115224b447082290c8e04d40ae8c690046334c3ba42298bba3e6c066c5d1139d0046514898f06be257412389cb13ae029429d85a30dc61a8c6c48351053e2ff40ab85dd0452114c7fc847d00222f6406685ad0af6331c7cd824f8bae273a114c98f048e272c4eb835f17fa1a8c4ae8a2911be3e6c4e780430451091e4c7835f12ba36240698a28845337044ed41938e0e064c910878c82a7054c292803e8447362451481dd014a210c2ca8d83244e276c56989ce842f210c0f09193068a20d4709846d1b362a542ca41bb8bb6273a07cc88901f222fa0c9c1e101d61a1c74f8f53192d05de6c384450b62349c3cc41718a4e42743fa82ab069d04be2ca8519091211c2090c843014a0d9c1a540d9906a210c33581e91ef5033e3318665256902e636e86a880d3489c140862d0c2e1f440bb80cf00d21ddc05c8667107e38649568d551f0a077c3a68d67054e133c06c8fd715b9036633380432412064a05cc0b91372006402180cf00d21ddc67f874f244e1f4431486171e4a3f5c12480ef24560e8c1d28fc707a60a74446912901b216ac2b9841d10d216d44fd914d13f9036691387d10c5200647928fd700d233fc0778249074a0a7402180cf0ef60e8c44691291f8e3b0c39b877d0aba287c15383a724561ddc3a7817726a216242be931d214206240c581bb0036212c64a4069819e05dc91387d10086036400c812f00d2396c1c78c5480d3048402192270fa2033c0bb80d90032085c29680b90c2e01a425a842280d33944034863e825f048402192270fa2033c0bb80d90032085c296862d0c520cec05c86170e8a1d24418866d096a09240608e51036e18fa090c043244e1f44067817701b2006410b852d017218a430b812126d21514097863f005e13dc0b88e50842f223440e4121a44e05dc06c80190fa218b4314833b019e010c7928fd704924a943a483a5098e0a744468f5881b3199c6aa8676819f02e411189b8818329a453140b982ee489c3e886290c5a010c1b982470ef2093c19d82170172339462b89df0cc23d3c7e98b6b08421d1c2118f090182391c0d68bf302422b446bb88212722125c11480cf06d902e602192270fa2091c3bc824f0c5a18a419d80d9037a0a6c15087490cee131c00c8de11042391c1ae854503ba02e434889a481b3010c91387d1048e1de412782170c5a18a419d817701b2220c3a392851a9e3e1414c8cc51c8e0064410854505d62dc206cd2270fa218b431482470ef20cec127861701b2199c00c8043244e1f441238779049e085c3168629067605dc6f08e4706ba466c15f82250a8a127c9c88b7081b31de442e83a7106a20c4021821706e61f4401784c72296445c2ec822d01b24e1c1a7835b0d720dfc4db424786e605dc91387d10c52010c1cc877d048e19b4267841b07c61d347c282990032122c21b84a6848f0eec593824689170e643a784a0848f489c3e883bb048e19bc3a685c9073233fc3bb874f09161284149c08b0525122e021848a87770e6467f877d0eee0eea03cca6900f10eee3a784a122924c7c1494399a44e1f4431686290676010c24e8831106a19b4333866100320e64446881f05320afc15e87491c8e131c01883bb00fe29a49d2448b8c2e122a25ac66d1062489c3e8862d0c520cec0bb8ab30b5601542ba85c91b0a452224ec04302ee489c3e887471aaa0a6400c8cdc89171274024939487334ad44468399103e0a741a74423a44e1f444a98421005605dc314862d06761d1c80c931f1aaa0a642bc857500323eec410442199fe36d21adc7790fa23b543a48b67106a0a841a78d56849f29ac2e48d84844718b431492270fa21de419d8f25084105de2c2857b0b0e114c91387d10c5218b430b803308460d6c7b3845f0032093c15f81770ef20cec8cd8421091612044ef8223106a0d7405c8225037a07741508c732296173c2e4931d10ba018c1d384ab06061272255c9c118fe26fa24eca8713410d763bc8cc5228e452c2e4885c82ef489c316862908a6161c2bd858508460d6c7b3845f049e00640bb8777233612044ef41778066489c316862908a6161c2bd858508460d6c7b3845f049e0afc00c87d102ee3374337883519fe1cdc9d3896b024e17620bbd2270c5a18a422985870af6) (q (ReplayFast.packedGroup 6 0x11a425b843f251e135449e83a11822002c0a6888681e7048432f88390dfa36e411187d30d3206a40f580f30a324a5c41084811b891cf632f86fd0e7a1a623cbc50d126614942114791908207843f8451790c21e344478b630a2d14d629a85c910ba198c8df91728a2f1c2c3c184d301de172433184110d32074c27e80cc89a71c2c2e681bb0aba149c20884d315da00c428b82c100b51c8617388431896421c39088e51a321af46a381bb08c63fe23c6d16f10ae149c8b947838cca31ea3bac28d165d1dc6331843f0d311d5e32f870123c11b6e0d78b3d0d1e1a8234ac55d0db518ce2e4931c8927124c1df831d0636023c36c44d78b5611147208ec91a4e0f2c6d6802f0b6909162238d610d2a06c431840f781122f143478f2e818330344a6883b16b621d46c1863309ae030412280f6818303045d590d9263a003c01890b71831034678e8f3501a21d540168ecc8eab37ac2c887ef0ee11d2641d913b18351ce63ab875511591cde25b83748e67186c09b4427989e210c55284268e4b12bc06647218b92198c41b46db8a4e00c236ccb6511ca05e2368c03902f22362357c3bf1fda2bbc047831d06420d8c6034409947624943268a93173600142048bb50d5e1b6c7f9423b907e41941708d4b106e15742938669006217241c7823b17562f6c35e8aa08d7f3c5c43346bd8a4a144c01f45f58c9a08c40c881cb02e916f62fa87a0870b19a404e92b5154105fe1c285bd0b7605fa1c2c3850e4a08c412f46b7829a03f2359c0cd26f2173a358c10518d630142e646a9820a13c472993670b9a37846bb811b18e91a26335866900f91a1e2d88b028cb319ac9aa463b9896032c33580d90cd2144c2e48d188c733364458463790820b9c51980a50d7e4cf20bfc7330b7e08c42a88e0c82c7184c31b898f02fe058a26fc0671da105fe3a7817f029607b641e83ef234e00e401e82df16b61f9419d88370cda4ad4213834f05423fb43a484d1005a13cc07e885d062a4c720b1c6370c26263c0b1817f8db24a0a0b1c74f0012052e51b89d68013360c41e82df16b60e2c0048d3b080e29dc95a931d09be16540a590eb07d221cc28f80fd00562992004c38b107a0b7c5ad86390fc62f8c4398f71014202b41a483631d6607b4794800d0cde05fc3a584d1005a058c00483608c73360c41e888721d624ac16f8407106e19b495a8595181a118c28f85b31b1a29941d68bab1ced18de01980a9195d18b686f8f708c5310741dd45198fce03cc28c8636810343ac3f3883d010218a2309c98f05be184c3078b1521d5184e31686128c6f048437e91ab174118b6439887521d620f4314c46f19b6165204ec66b0cd20b7c1b2809d23260d1a309c98f05be183e41e80811d52221c8098f488c1b25c44b641818126028c196919f0301181e1658bc48c0b20ec302445988b2247449088970392230a302c123042e16ac1bb928f22e6099c3c38a908c0720ec5ad8123042e16ac8758267110e1e1c6c19399047a1344336874681f3168c29d829f0b6e191a054c889015203e2300c6530f722b022ffc70d0d41013e381804e868f197c4c4408d8e060b7c300884106960d1c8a7833d029e197c3348bdb007e2b1418e83e5011a17fc3c78a008c03210433581e7191117fe1b18a831f5a023489980310f3e0f1c47345fd83be309a2f0cb5b00662ec215cc70503c23d7a153d07b054e0402089c1130571070636d81c08a0b20cc28245db85a22862259c46d09650cbe41d832e893b16ac24e404f9c22013a274c02f09d10cf619a833c84b71d4c12d44698fce11a21cdd2ef07350d9e331836686b720fc1ad45d98056490a2dac5b50c25175e2da86368bab16d430740098b6a00222c5c5b50b15002e2da800a81ff16d407f45d18b6a183226ac5b509a913462da84d089af16d426b40fd8b6a03f22e7c5d9139d17362ea89ce8b974a644e745c9a54a273a2ccd3a7139d16262e489ce8b0b17fc4e745738c06273a2aec607139d156e2e689ce8a93173c4e740e981d2273a29ac5cb139d03be07789ce81eb03d44e7452b8c02273a261c4c3139d149e30289ce8a4b18b44e744cd899a273a289c629139d133e26789ce898f131c4e7450d8cd220fc006846d0e41070600281c08a0b20d436844fb96960c0a277c5af2429139676e8d4286ab0d5479344b58b561412259c66d100d129e2ab8958894717a428644a1807a196224fc84523f512760b685e085b70ebc16d44979d4a375a027c09f009d122e2d085fc83a71c2c0e944898796156a021c04316bd11ae2a584b2867b0cf477d4469807a11aa213c8431d25108e4208e3088431c2455743e390762b3a1ddc6fb1d0d0eb61b28e268737244c62843998cd61ada1c7c02f25d50b0e31982c286ff20c47d44367a3322ee2176c2ed160d0d7e336846881ab198406a435d86c60eb21adc6691b350d161738d7a85fb16ac25142eb86c60e6a14dc83b09c90a661b188268503177c63b41a7907a069a123c66723fd01a61b38068828f0da40a342238fa63b6210bc6091d2d0736176854881c71e0c07140f78cca03da0aec66b1575054e41f8bf6826b00cc4ed41218cbe0732040c8391b0100466c48a2906a2263c1af895d0022274c034c0a5042d00665fe829f0bf217dc72f8a031eaa3652008c98f0d460d7c4ae8a29002200640408843014a) (ReplayFast.packedGroup 6 0x40b4601885d05c247f45e2883b003e08ac34587110af217b40c1836f22ce34cc565418383060c5c0d0894a8bdb2d6c01e803911ca1ad40058670830717b4112818303e506560ca867e89ff2304619410b82160b7c42c885d10863b1427f410b844e216442e888f0e9e13fc582878f1022202420e8e530896054c08586eb0d7248f456988a68dd713e4281c61b2479089e7128227111d13fe49b857889db02244a944c385be29cc00441ed8e9a4a1c268400983da002224cc2df108616ac69d8a7727224ad42318f01263a1adc2c842ad90ba1ca47ce808b0af109de73e8d0f003a0b7c2d581230102151c3898b2117a615bc648867084e33b1c1df8793088e13b47198578833f0b7c10b8123178a16ac3cd90eb0aea39c41388277033e060c43882ad1b05122626386b287e347c42d68e530896103c9cc829a87df34ec53b8320852720ec149849d1a750d2e7538af716ed07e61df82e120ca1ca43c281f901160dbc6b081a114b22f121a0c77917ae10cc4298c8705c20bfc8b3808327490cc63758c0c82fb16ac0be8abe8633048c44a928f1b06475c43c42eb8af208ac27f8f9d081e00c480d9132858b20ec6c19067217e221a115c68b165a15e20ebc859107616ac73881d706de34ca0ebc83b205a16ac7388d4b03ad05f6596817c844f1e241e58de109123e0c42e802d005e0c646b54203898618241a8893312b2031c10182df212a3e0c41e902d005e085c040822715e6469c69d82c513aa08ac0c58e1e844f256406389330986085c00f8203205a18241a882df212a3e0c040871105d620f45ad83e907e20fbc1988227235224841a0905a853b0b7c0d0829c844f00b416f8502840725642618499042e007c499884306a2031c304802d05be252441b8f830696089c3c791810406140e741857908764ad4579931d264e03f21fcd1612295080e42182df06320a741fc83750832140c40a881b0405089e261860906a224cc4ac80c710860b7c41b8f831292085c4478855227e0c6459682268933256406384c30c1200b449983bf0932217e42f8858867b0b7c64b9193165a1c1c19e4959898618248fe49538882386a113c01f0e2208ac11381dd1f29130e49982df06a23b1c73e831d0636022c01881ab018d08ae00f871104550d2e295893310860b7c1a89109003e25241df8ec7098615e47418e5308764ad4066834b03ba1af2261c2df17e61acc14e84c306e9252649982df06a20c7449cc85910ba24de045885f960a223a368c6d100150a760ec829d10bd0fe642182df0ada10ec5708af303b20a761a58221029e0a741fc4933a30e44247ad4875878a39da3d7c64b0f5e2b02260c4c10d3d0cd630e8a3a85fb21548b588568577278c4f08937229908e66368a25043f27440a5867c83af20ec2d58217093a029c76381ab0642006e00d819e814f1e6c48d401b8246085c2a3883b00361c4c5f882fd014e0dd47638d328037085c2d5883b003608e476381ab093a0bf422f8d37043e0c6a0cfc217024622242a385ab1076290c2c8858d08be01540eb801b033e197476393c1224633f457141d79486222438985ab107616442c6845f00aa114c6368a25042e048c2a380a705e632c40448ec7034a34cc00e9167066a12b40b18887083a1e8c33e86a7140d029e053898e803700ac41d8875047216447448055003630ec061819f03ae0aec110487588be388400d8d36814f029c4eb423990e2360c41d82bb14ce21d411c892090eb20ec6c1887510e23444533892180b22eda48dc031190e15d4092885c867718d46c181230b564e6464f833b04cd246621b8de687ef14ac430888f15fe09f642a885904fa03341fb85cc921f1c2c54647cf8cbe1bfc6164731907e1f3c2c6472d8e621cb43de84ba91fb20d4337866d16e9238e263874a91c3173c066814d18a5237607788d51aca1722468ca3f117a234486a48d5899e19b43a248a98cd630fa237c46f115123362639374919720d433685c90745091e3f184c72236173c066814d048d231e32f8c288d5b09243f2874688af32e422b86ac917f1ed474d48ab9a1233b443287b311ad22a628d87d68fc7199c3ef87e2914f185c066488191021d12441c745252222062638030904f1dc43c187a0856b14ec15a86de903f2194545863e848f00fc8be8246900f14ec5d188050f6a30042fc85f71132098442547f581d217323f4c7e925dd1fc626680cc8fd7197c5a641138c42187c4318803276a39cc64e81128a23131c06644598f5a1b74353882f17c215342a785110c4211623f3c8ab1f311f8e266874489f303bc2e744a58b5639048f884671486007425284f90a36151a3e6cc7d1795069e5ca81a6888726d403989c6858f29ec51041a78b56110c1638a850e1a2dfc33180550b22185c8428a350b56110c1638a850e1a2dfc33180550b22015c2228a0518de20d472080630bde1c344ed8b5b131e360c2da81a7005e140468f918717da1a84639925e8f8f06bc1b192d68f4317242e646db8dfa3c446dc460f8cd22a22211c65f0dfa108a15ec26b057a2d0228cc70b0db512e67098f2a8903384c95a81a7233910c634f8c4b035a321c42e8bf30af1041e2a585bf1d1612e421881071231088e8f8843f233216b48f88ff509fa16d4973811d035201e2040c0810c1d07ae5c2883916b6182c30488531ae6))))) (q (q (q (ReplayFast.packedGroup 6 0x14ec58082d507020e0c0b7828b01be036c0f188ad0a0e095c402414180ee40b40058ec70c1209c410b883b13a2272c4ea814b03b6318400d8ba480ef002c1df8f8f00ee002c76383bf0d72182426380cd0257185c960407780160efc35c8f8b00160efc763860904e21ae403b878f069a0f1c1e28083025620fc0858251003615e435481050876238406685cb274a1af48e182bf14b904ae35c92d2821720fc6a54083810615d203bc9db02c20fda00dc30f0255002e03b801b0866042c04485b100162d6c0a68c870c12213c2bb8437058630ec26893988017042c03b816d0036022419085b11cfa10cc0a6852b190e182c304888f034a15dc005843714d24c7435b80fd0b1e0504243410b803610cc0a6884f0216130c0a6801b021610cc4278bd70c1614ac24c8076821705341e58c8700ee042c00d814d0866213c5eb807706ea19b40b2883b093a2f120b2c01b038a053600d885d0e5233943a78785011605340b282df107a0c8418e8d3b03160d8c6038acb0306274c82a89d0830719bc5ad87dd03d905f6268874c82cb053400d872910ba33941498076829b060c00dc077029a40b42c1801b011216c40b6905f02ca321c0d28577086e2f140be867082cb05b404484ed10ba13a43cd401b829a160c816807700360b7c0cf8c870c1209dc84a401b803605342c1902d00ee0594643810b821620cc24e419b83562d6a0b2c85d0af2110421b879b2332042a00dc14d0b0640b45ad807708e60bcc2ab819f0bba321c304856f0ad609540f981d718da2894091883b0036151c24e88370662461430b874f04f6459c18d81f5082e0dd40b289d10cfe19f40cd88e9122e3adc2df85530aa2227a0f9d02d05be343c84a801d165a07ca0ebcb5b10722cb46a5906d06ea0b840d58918833f05342c1902d00ee216442e819f03ad06ae26a85210a463bd20a6c077029a39f40b68b4520be089c60381f70a563e2c1e98fed0d71053603b81ab044e07dc2958c870b5615dc21b91990642042c0d28843256a37e42c8931d08c605342eb41f78356388c03b41058b9e04142e641f38e262c820d5c077127214ac2b781ab13b6140c59687d4835701dc4ed82e50b56119c2528b2d0e0e1cc207fd00d160a2172076c85f20c9020e35986b10ae101de07f8c870c120f2c041878700ee0fc403b808301fe321c3c384c301da03fc69c83cb00ee40b4226860b003e020c643878717ae10cc29585dd021620d48cc81ab0e2207dc01c812d0c6a07cc0fc887706de275c191826d13a61d1c3d189cb134a14cc4e8864b12de22e45ee88fb056907e6430871b055e09ac3a387a310e6272c4eb86df165107de41a8b7717c636dc82d41aba33220d43ee846d225e08f428240ed81fe0f2c03b902d003e020c643878717ae15ac1ba866d265e20ec5e283110a620c2c229841508da1d1438887a322ba274c85c89d080ef03fc64380830f0e10cc1e586090c1614ac4478077011239f443a8021001647c42d68ffb1ca6112c77f81ab20be028c4198c1880170b8467d8243071e23644af800b09a20fe203bc083086603fc4478c870f0e2f5c305852b03f207dc16f8843064203b469d826d256a4c7403b82258d6e03f42ca803b072901de42182df11b20d1403b83f883f3020c07f8c870f0e2f5c1ba866d208a07de07f8083038b10cc44783cb0a560d047c741ab8cda45846b1912f09964e2a041c0ff0796182464385dd010640b40d580891cfa21d438c91f10b5a1074225840f0a1a30c430b82bb17fa275a0d5c0ff0796020c816844d05e606ac0e282df02c637cc1158320838b06ac07f8083205a0f2c643810b106646640e281db939627544eb814b062d0716304852b038a11b42b48530835703fc1e58083205a0bcc0d582df02c6020427a41ab810620ec07f856b1fca0f2c816844d0c1214ac29884530356275c11c89d483572cb40e282a2810703fc1e586090c16321c2958083011239f48f8844b1f1e0b846b086d1071d020e07f83cb190e020c68782df04aa14ac2ee81ab0642062c4988d3913b6073630d8c3713a227544328af5099225720d5c0ff0a56073459681aa839b020c07f8c8704aa14ac2ee8c4b13b634e4569861b1bea272c4ae89b91baa07da095cb2d106d020e07f83cb0c12321c04185690ade112c085840f106614c2041c0ff07961824643852b010604ac35c810b23320714969410b8642069408541c58c1e135401d8521189904ae1e58609190e0734095408381fe14ac1e58161190e15ac04186b925a6007c41f8b2d0a6211b48cc8375034a459c38281da810703fc2958161003e020c0d5d21d0c36276a0b0c4ff13b5042e085832082570b846b0810b83564e92041c2e1165a20dc5bc8c87039a0af4041837522ce1c1411286c50d8230ac20d40ff821633940e291fd055a03fc336932e81ff2d6c394808b19ca0ab40fc85790cda103c5e2834b20ce00e40b080ff02550716085818390ba10cc3bc888e8217042c816858310ba11343a7818305be02046f989d513a219fc0c593c113ae274c3d281c484732ffc4e9422b831619fc4e84183821621743a7902d0b061134601818323fa20ec115841d1f3a103c298856d04720bac3d18d4d145d08ae3a78579045613d64ea89cb13ae0c5e77389d2845720ec5ad8d4b06ea183c27a84d51c1e3aa20c1c10b0b06) (q (ReplayFast.packedGroup 6 0x192c45e8fff19b201b47bf408393a2015c041800b00222c3c226898f16b6272c4eb89a50a7603a453987dd1fae11b40a9835b0e3206f40ef90510126419a074c2cd13ae27540a58bc91b461bb43f68acd100a064466c8cef11fd020e173808080fb1d94214405793b6053403e800b0022015c30d898f13a226e416785ab10ca356c3d1808313a636cc36b864b1f022fe2041c843157e290c2338e11239602b45e18b910bae4ad400e90a480af015c03e814d0d7a185c2958e41086e16ac2ba808310d2356c1e9884327220c1c0b684070b0e4dbc25c405780fa14ac72084370b5615d40a68083042e002c52185cd253a258c02b86cf01d205246f587ef0cde090407f858f106644bc5f984530f4606240de8c93095505b65e78e1302cb133c48c414d93b6053430d807d042e45cc2d5800b15a621941e987a3030e29bc0b68164830f085c8b985ab001606ac1738c4b073a061c133802b037219c433d8e20837334b455f41ab842e48f46b487d5157e3f143348ea70c4d053603e800b0a5603840b685ab1c8205342ba416d8b621a1c2ba9173010e03fa070c52b1ba2223c3bc885d03ae45ca03ec9db01c201f400588450022186c09e898f13a226e44e586ef059e014c2d18c3310d21e8c6ea816d0e3606ac6e087c113a61fdc7c0892d0c9645443b9867e835707840dc416d87ba30cc02982cf1ad248f44ea8f8100d21fb463281ed039904f630d8d5a81c3002c03e852b02da038409e86170d7a26e44348e4710ca0f4c0ee87a3258e06e46e0877910ba06ac1e441b98cce0d6c984413d8d7a185c29580830afe15ec91e886910ca0f4c3d18cc881c3002c03e852b1dd205b203ec07d13b5032e625866b03e501f60658dd1111e1de403e80e10b5a186c6e888650f462be44348da507a6214c53740e1801600440658dd1111e1de43fb871b00fa0dcc4228d3903ee280c4348865231a0f4c3d18a91074e45cc42984d903c63f5c020813d10863e7c1a7834906e20844106881f1042179429684f70c8a15e44e88f5500c6263c7bf83090332228445688db11720384287825e827b004469c898f13a2272c4ae86ef099226941668bfb1c8a066420e88ad1b523b6c33e40cb819616b40fb886907a606e46258ded146618dc09e41b980fa07dc43287a31406002c00880cb0162155c4ea923d131e27444e58d690f7a193437785a30fda37542ed81b91c723cbc2ee841d186e19f445e8cd9200906e641f80630d12021c9aa8837160a0d6c0a982cb05fa205c3828303071229241d3827e819707dc005807d10d20f4c0fc8c4b019606e44b189cb13a20c940058d3910d2280c1b986ef131e08744218c4b05ce002c43483d30aea080c2bf83491ef20d3a0dcc2e7074a061c6808205007b00f42eb40cb801601f40fb8d3910ca21a41e981f918960b9c1928a0306e6032c5c589eb249e1bbc0dc8203043b1774776420390ca493c324886907a615e420e84130d0219f433881910332275438e81872136097a0dcc2e712c606e41d28187040907e669c886510d2280c4ea898f13a2272c3de86ef1baa1fb44ae89a509920f8447c41f78c3601f20f9c8431896032c33483e507ce4ad48d841b990860b9c4b1803d07ca239406c901707863a242ca407d93b6002c295816d0a4a1af403e852b1ba2092444783f90ef2131c8ba407d801614ac0b685130a4a185c03e85750af215f4729821d020a13e444780ff160a0f041c89171106e17240dc92c5247901f6005852b02da185c4c781f31bb6021c07f9173087601f432c923c83e7018c005852b02da185c008886907a61af42898963020a173c2b884af0afa15fc0fb89d11efe07ca0fbc2e7189618ec9b7837f083212e20f9c9d51396002c00888650f7a1934434852b06e61bbc3f689a5059a0f8466587751e3505b60b685cd019a16b44b18e2883db045457a41e38cda13143a241d7898e173c0e2c8dd01ea45820d5c1250236067e2bc8e530b9d06567298ffb0e95060e3d193c682db395406641658aea258c0b28125078241e413341658e5224fc0158266829b258c08240db824a046c03bc1050af1006e3ba8a9c8017002c763860923fa002c763860904e201dc16f801b16b640b410b80db0102076a00dc00b1d8e085c03b800b1d8e182413884d9077e34e400d80db13a2272c4ed89d512ba26e4377864d0a062b4c30d8c3307a613243de91bb1b4e25dc0a0c75d0329036e42182df078e0efc2038d3b14ee20dc95a82252639006e03b884301b60b7c0058ec70c1209c41e383c5077e05344e889cb13b62754377801b07a605046c989d3247a2ba430b81bd218a173200dc8692592185c00d8e29019905061df8ec7078a0b7c0a68843106e05043c7860904e2006c06c85790d7a1aa4066414d908620dc3c78609098e19bc69d80cd256a149435e83f916ce4e020a0c609010612242ba40db80163b1c304827113b6223c21989cb13ae23040a58ba280ef002c763821700163b1c0a0878500ee40b45ad860904e20efc1d38203089a036c1e989d112ba275c4d289cb13720b541eb883b1a822b840a689d30c9620bc0b2815b01f1059629d84d902ca2d743d887fd1da6297a0a6c667029a03ea0b2c83b09b2201440187670f46297c44387b10af6274c24a8667029b131477540db889a1c6c5ad84d9134a275c4e889cb1372) (ReplayFast.packedGroup 6 0x55c1b0895481b7272c02b8083014e2d6c005898f0022274c07489d70a761b8c32980db13720bc42a985510f4a296c07c87230dbe136c9da828501fe1ce472b889881ff0b3c1d5810c81d31e240a440db814e274c0058083131e00444e585a30dc618045ad8057161e275c29d87a514b62ffc39186df09b64ed4229874f050a036c2ee8bfd0c8e185c30e8c31147616b452f815b12b9029e0058083131e00444e58b5b00ae1a8c41c865f01fe275c053877f0fba1d1c07486c3026608b44dc8c73134a4b540b3815912ee061466783d519de070a053c057010603fc4eb853b0dea197c41c86a30016263c00885a316b6275405389b9059e1b0c09989a50246059c4bb8957030a2a0420e84790776114c4ae818116a5061629d86f50b460e9c1d5885d0bba2ff429986470c3a12c446b41678cbe1c043ab869b190e062c73d885c8247002c053808300ae00445ad898f01fe275c4ea89b90d8604cc88989a50b460b3c6f2853b0dea1a8c3a787951746201464387a30f561ea4091897702ce0c140318e390af218a44ae416782ce07ec580847d07ae2ae422d40ff8cbe22243c480fe82ff018c542416d90de30843c48c8704f238ba0acc6611502111c5ad87dd01f61d1c268822d0a4222741c04149907622244378c2117d6321c304827904ea151425b882308e21f6c6c1803f153e3d8a091c795190e2b7c41c87e90e020e6c6c188a9161221fc443931f00be051470340ff9d221bf45a140e98cc221b464380e881b72c3c42e83a722e63984223857919962d5403182cd0e2e13044d288310cc619941f480552029029e041800b0022015c06d8083014e015a070c661170a2c3c4c780e9190e0384436871710d60bba074c6610efe21741d39173088e15e403184c081c319843bf8b5b190e182412185d9177e2d8421f84d081bb231c6a940db8cbe20e44c788371e6235cc165843f1996231c0f540a78f262d6c7988d73087e11a426a860e8107002c02b898f13b6029c4dc8053010628d44e540838016263c4ed80a71372014c02b80830c36356c43287a3122636cc28187890e161dc44218e131675020e05389b913b6002c4c7801119d6014c0fa82cf00ae14ac06d87890e16020c42e89d3074e1b8c3e19075060222f451d818b11da24945b5869b13aa4b2432487b7175a0f640e740db8a56015c4478dc71b7e09f2053c00b00ae2e144478789014e03744e540a780ae2e1444780a713a61e244ed800b01b630cc5698cb70f460f4c4ea890d152219848b984470671036e02b8b85111e029c4e986e30f12276c005898f002214ac070885d13aa4b248b99075175a307c5da8291027e111c45e845501b5037661a8d871c5e20d45428217146a24f46dd40db999602ce1688928814f015c37e87890ee23d1a041c6fd0f1214dc748865f0a562174685827901b6046c48d86770f9617342bd8ad10d9501f641e84070b56180c64f8be3015a3032036c88918461f4c3828b151b06299c02cc2bf2251015e4e88059001600440418057131e2d6c2ab80b31372274c16786d70c9602a4585882f13ae454406e871b014e272c07c807d0f5e03a40e485db02b201b2074c2cf19b2368447a8df7116103764eb89d30c961b5c4ea81db0296087c52d84730fcd029e41e84070b56029c301845f0fca0a6a059c059001600440418057131e2d6c2ab8c7313a6269436b864b10762c2c4179151016600cc96a89d7014e25bc4e580f900fa1ebc098806d117a176c66c40b380b2274c005801100ae263c0418c730dae45444dc864b105e2d6c58589a50aae27542fa87bb016622245bd83a701ba18643dc84910eb605fa06ec5531b9643ea059c9d513a6192c36b89d703b6052c10f847301b9029e5ad82170b56048c05384d104ce1e1c19d9399181a436c01f40a782462d6c10b84d10b5620ec3378837030a0cbc3a68453100101664e880570d86015c05380331072002c0088083131e2d6c63992d5029220a42a9855114e603a402c805d1372275c4d28abf0dd203fc4e58d3912ba14ec5cc807d01f202cc0cc8d5e816722b444981911efe1a0405980b7083a3a74195847d0af23ab42ee84768293029c005808300ae20e496a8c730cce00cc38d86a30022263c5ad8861178a03a4020805900ba2afc22680ff1a7226e44eb89a512ba272c6cc8b991db6385c2838947174633bc3e4852f0a662e9c34140ff9e5e142c71c40e994e6199c3ee8b5b030a43b4897874d005a147c26840a78016020c02b86c301d2029c4e840e98106002c02b86c318e620e4008898f11122b6c3e98b7b162a2f7c1f983a7190a2c34164835b089615147228b79238d029e2ab8b5b131e004463980a70aa615444eb89d51c3e26943748a61032203a444985390a763a8a053cda313a9020e02b883b0106085c2d5812322e64a3c0538dd10c0a0ddc4388be31862117c68240a7842e45cc09185ab10762c3c5ad80a709aa0c647eb843708be0f32041c057161e020c4e880ff1a7205240ed40ff80ae2c3c226800b0106263c5ad89cb13ae274c0ed853b0c961ebc36a814900fa257407f89a512de053452f8a3b0c3a056414f414d8bca3b820a4c5ad107637441bb8e6b1b4a321c305860910a6090c1c38195251e0d7c6e140ff87d2312c173883b06ee3e7c69d8ca1069e0dc40ee84811b060934495406d8aa6))) (q (ReplayFast.packedGroup 6 0x109c350831303621a5442e4117908604cc2118e130a4a02b456c405f93b6017c4e987b7278e269400d80150f12145c525897680bf006c00a87890a6e1bf432f8ba9022e04cc41f87eb02f631ac02f86170a4a1af41418d5b23864bbc29a834280bf14dc0bd865f0f1203340dd855d0a4e017c0e9873c822f006c3c486fd0242097409940ed80162732070c83f022d03662ee855d0a4e15842b1803104aa137a00ac01513b5017607687ed0c9a305402e408381060a9c35e405d9bf620bc1698ed10aca0be4923404d8c9a050200ac04d002a006c3fb800b140627344ea89d11f3611ac2cd82810c7e30dc527404d802a48f402689d113aa002c00a886910ca280c1e987a30f7a036402e80111c8e03840f086ef2342272a026c9d1002a26944ea864d0016273400d88651406356c67687bd14760134008898f059a20bc70a8c1503221bbc37886931396027c4bb40d990820054434886507a61e8c09e86bd03d203641ad8c3d2789017642082df00ba20dc06c86bc802b186c00a415783c2468200ac00b0c3e188400a8c6d139a27544e889d30f6e1b5c3538ae925920a4475080b7121610241bd82311c2a20ba05bd1530a79020e421907b014a06f45e68594802b188430f8617001627344ea89d10b36193400a8011131e020c43380b7134a032c09e82f11c56153470a89251e8902de32683df059a22cc4618a3b105e234c493854d1c2a2e6c0c88f7f02de0d4c71f4083939a00444c789d113aa1934310861f0c2e218c3df88b31476234c04189a5019604f41788053059e385403481910d25020e62c82d90126020c04c401593aa006c005804d00ba26e435c8c93134a27444e687a31e2e2294000835906ae39e48c380150e0a027c3eb80b7139504f606589b881db2e740ab40b788a62c4a000cd6d0002024c041c0b115410176085883f05be0e1441b404d821608ec1df8b0501de3af2025c5270a21006e00d888f13b6002c025877f047e2af442a8129009a1e8c4c78c3302b626e41e4805304f2107a026c77f10aa2af409486610e8e1d1413783f48097012c00d888f13b6002c4e689d713a236cc4e98fbf00ba263c43283331932192c310861f10ce11641938291059e242a025c01b111e276c0058667009608fc4e286ff0e02391c02687a31866056c4dc404d8efe1d1c3a2893d25be38f2025c9db016e21944ed800b13ae274405b8c330036020c447805d0022199c30b861f01da26e4026804b0fc21f7c5b48aa081db1ba473a80e0816f020c192800b139a275c4e886e90b36006c333888f13b61e8c3d987b5016e004407089b9009a177c7768ad281c3263c4e68ceb00a60b3c2058c1500d2196c0cc8692816f275c4ed87b3001627344e8859b0036223c7dc8f4300ba17744dc861b0a962b4c74585bf0ac238ac6f180df0806225a041c01b0cce223c4ed80831866324c4dc804d0fc21f7c01f86bd01ea02dc0dd85270e6a1d0426791731fae3dba041c9a5001627344eb89d10b36006c333888f13b61e8c41f80e1131e03b4008808281db002c4e68c1d137201342ef81491bfa22ac320404d90da029c2ae804c81070b3441f87b50f661e8c37486170c42218c45f8037182a31644778e150126020c5a88aa081c3006c44789db183604f402ecfb90aba149c888401b80ba276c00d83fd111e27544eb89d325920b948428ef70dba194c5ff8a5b0522056c30b862108a63a849e389b9006e351c4928325108623bc56a9099039d02e62cd89cc80bb006c6368a2513b60ff400589cd13aa275c4e8814b13a6087c02e9085153a3fac70f8def01720dcc0b782591145015e02b8a608037006c07089b913b623049e3807d189e391a070c00b0036276c4e6805d918227544eb89d11372338c54e8ceb1cea219c1bd8231147638546d1405789ba49e200dc88f107e006c8b7865f1286015c42b917309fa421c0704057911e006c8b78adf02c2157200dc88f0016015c0b3814b0035015e41f800b0e9e323c00d83bf05c203b4280803112ce042c41b80570cd22eaa00dc37313b601741b989d10022276c4c789d513ae387c3748199003501764fa887d00b9059e1df885682b745bc3c6855d15bd03b61df80ec82b302cc45841578fda22b20a4c54b0bd63be2091c70503e104363868253035e3cfc0928f9315be29d207fc13f120503e62338f8681d7199c420870703c203ac64440e9949a029c0178de08037305400d405d80ba27ca070c8c71ab1036e3d188d4817f466409940b78fc21f7c01f80f5049e131c39a9174816b152c21685a4814f29344404083865220bc05f81d103ea1c6203ec65f0e02244c17482ab0f21017649a89ef1326193452881990322006e5e58d1d0f4e142409f801a80af0bec0478ebc8017015c00580110106263c02e8445014e38f40c580b500fa269205ac17f15ad029e0058057010601740b689d7172a274c36e89d5034e2ffc8a18453107a0a3c70485ab1bf2237c95a860b1c4101760418057014e20ec07480db13aa1dfc3308b3b00ba384c21f877108621c5a02ec00b00ae00440418b5b131e272c2d180a713a6036c4ea80e113721984303883b16761dfc07489d70a761b8c4d292d500ba339466583a7083a0c0c23f847900c638e44ae80b7016a03e43528d9880bb19846e3877f0a76168c2ee8bd717fa191c02e805f0c2e) (q (ReplayFast.packedGroup 6 0x2f7c639836b161a0b24010882f261e15ec2c38dbd0bbe129a02ec54b0022052402e86f3105d017693482cd135a01744d8405584ba20da025c6190669010e7538055071e160201cc9f112f6498c4cd8ff08013002400dc00b017100260008009003600e43bf84c280730004004801b0152010c01c82df107a2d6c076854b0bbe158c2b08063083a012c9978663019e4c7422e80fd078e0474190868d10b9011641e8363035e02ac83d92d680870b7c000883d00160efc1f480431d722c5c77884931e5205e41508ed68073006c16f80810001008e16f8363151d006e00080090ce62d6c00d80330efe198401180ed0a9620ec82b80d50da6177c5e08561083a38ec71e84af035e2cec4eb87170596466423983ff082a16fc2e2882f0c2e011404b8039058a1e8c72580070cae274a011c6610fba03ec090874714923e2420a80be8037008c00d800116b603b44ea854b134a26e484889d28047006c0008b5b01da152c0118009077e30842b180631e7a06bc4ea89d32286275a00dc0ed0046002400d800110762d6c2a58561083a04cc8cc860f03361e4c279830d10b9012e1718bb31d91006e32f800105c241b2004c9d10096017c16f800100362d6c06b80ed0a96158c031838b14e60024428884f0f0e293418e832114460d8c81c8acb1ee2162c4c840d780022d6c2ef801b0bba3ee402582df000220f4179800b178a06746a08163001219b44f8905510a2293403f8a98809727440258001003600cc5ad800b004627342a58bd113ae26944dc89cb0dd20b542b0882f085a192c33c89d30fba2c4423380f90e0e12540de8f5b12ee12bc0ff82b30431012e4e8801b00020efc17080e717c600cc5ad80ed0a96008c5e889d7134a272c2b08bc100c63cf418e818b06a220ec69f8109209e377444389d3007e0f4c32584631abe1654161809312ba0cac16b804a804703b400085df16b5006e000800b0046017c05489d113aa2d6c17982df139a058c32689d71372006c3d2808113a5017e16f800100160efc1f480430d5d008e4e880010046222402f91810bba2d6c00580d713e626c44e1854b17a20b544f2882f0c9228f463640d780022d6c32680ed0a96269451c89b880bf46041df82e102ce2c14973811d0db1008e01189d0809716f426f402380022d6c076802313aa152c7718da2804727544dc800116b6275c0768bc903163cf40318bc08037152c117882f1bc6008c2f58c5f05ba01bc2b1818b152e257200ac5df005900064ed80010036005438d87f7001627347cd80b9005b186c2a58c37218e017c2b085bf14063a5420180d68003006c00a8001005a29fc0a086610ef2384c46a84cf0fa21d2c77f8ef316d6202c55e402d8016006c00a8001005a012c33087791372391c38587831e122dac34c8bd5035a10e40e98599027a185c6ab89da81071f2c070404b8cc21de411f80d50e1234f426392df1bc22544086402d803600543bc815b002a006c3bc81c522e624fc016804b15f609244659284809745cc1d08243021a2172016c779038a45cc09e81bb0486133c7004001802a006c0058001028227344ed89d1137205844e98ceb0f8600b4008898f059e047a016c2df003600540a089b913b6002c05c816113a633ac3e1864b0dae2c9445e891f147627343bc804b07a605b443287a311aa210c0418d4112ba4ad42ce834906c625dc08b8e1501b200b2025c2df0016006c00a8141137205844e9864b01721b5c4ed8b2519d627343bc886710d21e8c30b88d50096210c04185dd0aba149c6a08031256a01042ca8591025e114c2d98c7f0c2206f44108ac904e625dc6ff84251bbd00b63bc8de1098e00bc0a0802d232a0a848a5402d9bc200b416f88d501d220c43378f7682db0b7c1e988632436210c0de8d41076d012e0258de082c32a0c0ce8e4682831de40e2814102b7149c0eb4141943e0b9c8b9839f07460f9c121803f006213342ae84f8827b012c2e6810d8aba00c2053c3a711c900064ed800b014e0044000810d0d7231cc4e689d1134a263c4dc89d30c960ca46cc8ceb1df90436000800b014e004400a801b139a27444d2898f13a60b3408683df07c2047e32586d720ea305478c882e821b1de443388690f46185c46a8af90f4215742938031110645cc12188ca8003002c0538011021a1ae49e38d5b0c2e26944dc86210001043600a801b0ef21f2c3338745098e23540e28f7d15f2220c7eb9173073e2bec2ae87a0814f005400d800b014e04344e686b913a226944dc89d30c960b540288869105e187c310854d0a9e454c4688359211d045e0e0818f178d04363bc81c5077e41945b2855d0a4e35d2053c01b002a1de43e586670fc63b5446a8747098e46647638de10aba16242ad80a711060904136823d069a0c8401f8bab00aa047c0aa405f8be2138a00ac00b0172276c02f800b139a140c2a5801b002a1e245d4841d1725017e4ea89db00be005400d8117021a04f491e861725ba006c00a87890e16050441a8e130d3210f420881d30aba03320a0c01b002a1e24269870b022e04f4421828f106e198c0678d47025e16642e5817110420b0463a80310a4e217209ec843051e0b9c6258663019e172409e87a10d7a0f948f6413d82b6214c390410d8036005408b800b24e6210c56a80cf06ce0a3c3c485950b2216cc384810d0906) (ReplayFast.packedGroup 6 0x400c403581fa005c2f089d6803320bc6cc82cd0885005e4ed8035131e01740a080fd003207d40298667002e015c36984970d09015e0248e5f19ea26fc77b812d13c214ec817811f10922ebc2fb8898802f01744c78035028203f400c805303ea1ba43b18017100e272a029c0010fee4a0c0298a0913da2e8c3e689e080a730042fb85f91cbe3bdc014892700ae275200cc0fd028200d44c7805d0f3a014c72f80d5003225fc4df8cf51dee04b44f0853b1c5a047c42485f70291047e3a78769023d04b60b28fd718fa280c434918d07a617241cf83a7109a212c2fb874f023f23e40968058803303544c7803501fa1e7472f8053028201742ab87631892212c1da88b114be24540a6811f0b46201c5d18f4d117e188400c414d989201742ab847302ca326c69890c081ab00044c7803501fa1e7472f87f700ba155c941881919ea17dc458891501aa28243e6888a81ab3bdc67a8e5f01aa065c1438c9b029323e429d85a30c422f920a1c00113d2261c3068d0709c9050601a898f01fa33cc72f811714be178c30d8c33194e22fc3fd8642822f1da480540fb87b20df4434403593b6274401a89d680b31f8c7054035800200d407d898f00ba1c1407e888d0262050402c86670f9602b467f8573010220fc25040ad822e207202cc37300ba04c4996805910960ecc1da89cb13aa269437790071892318405582cd1dde34ac0c8872f11590166382884103c202b48e182b900b200fa0a0c98f025301244dc40ad85ce03d4056852507ce050c0aa403593a2275c000805d131e1a8c44680fd0282044c49881291092212c2fb85f9076625dc4568197163e0a1c76f89451db600d40328d9482831d3c99686670f961d1c3a282130e06435c47981f0827b15cc04041318e0a1f545218467157e164c2fe86bc8253155c758884b022631241da8d711162065c2d189151935047e9498c9a81f7000407e80fb00ba275c382888d194e2ec43a786670f9620740898117a1ae1d12089cf670faa16ac55f881917b617742ba40fb93a2276c07d8ca701f903ee4c7805d0aae03f499680fb03ca3d9c49840fb8d461dbc3b68cf31162245445a890111de25dc07d83550ede33cc3b688b512020adc458891511de297c3ac819701f607fc5fd8c81037e211c51d8cd90c46431a07dc197050e0adc0ff81d5000a176c3288d6f1d9d01b62a5806c81cf1b7c215405d939a274400880fd01ce03ec2cd805d0dd2275a084cbc100e2349207dc001133e3c144ce40e7939a00444e880fb215e263c07e805d0dde272a02eceb101ce20ac02e40fb802227344e8859b131e042407e8eb101f60174073810d8dae274a084c0fd24763d9c99640fd8002276207dc00119a63ac4415882d05a20b4c07d8ed10dae126c2b0405d9052194432785fb00b903ee60a882f1d62334c74040ed80662062074c0ef19fe0712073cc151d62334c5c78f411159038602489bc819b033426787a08157187c3de8864809f06dc02790ae80bf338c3a88c5f03221ba43f6864d059a37946d1855300be02aa013c5a70dd237940138da30aa6336444988b11222053429d842e816b199c05a870708ce20fc2928aa2807300e44d440dd85aa192c3e1882f05b2153446840d98a76044a06bcb2d117503564c18bcb0f4e49e453087511dee186c5d18aa8816b057441f8d0d0cea3a9c86d8099899e06ea040c6bd00d71fc42e680f5007d006e26784b30835005e3838667092d002e4fa859f13cd00264d9899d0d56284a003cbcb24f2185c39240018036001c00b8001184221bc094800916b6002c2ea893b1909001e04080090002263c00880170ce62d6c00589cd1f36274c4eb854b1782424c53685610dba107404c89a5000e27543bf86611c7a1a640c580b506020e9c06a89b91c7636641d484af1616195c0358e6d112e392c30e87b0816b005c05a8000800f1b7455b87a517fe0b4472584011126001c39c8ba28133002c0048001131e00445ad89cd0a963e6c2b0841d13ae14cc5f48a6d1bfa02044e98017108a0b3455b89d50efe38f40c583010152035c4dc8d991616195c44b809881af2d6c2a582cd156e275433086ad06e61b748498dfd013220ec6c1890509de0ee44e5826904c22eba06ac2e707d2082c65a863c816b20f46a24081802e000432f8b3100021b0c005800116b600244c7801101da152c7cd89a513ae37f45368561059a14cc20e808113aa30946f280ab912e0264054c61d0262190204cc8cf147602641444081802e197c00480010efe1f7406e8e3c804306f46204017801602e400b8009002200044c78b5b0016211401080ed0a9605247cd89d113a6364453685610102192c36b911914a610944eb8d991abe0564475408181520002010c0010d86005e00480010016211401080b9002d017e2db85bb0b72344c2ed825e802f00cc008898f16b6005c02f89d080db2c2c7ae882e80bf27340a4854b144a02d47cd89a513a62f042b082cd0c9644642468d9911d5005e5ad855f0066263c5ad89cd002205247cd89a513a2275c6fe8bc105022fa45368561059a02d475586e91396109427d806b1126027c130801712ed01760358dcd0609008600580b900022d6c004898f004203b42a58c6d105e017449d8c728043006c0008b5b01da152c41c8009131e01744448f4b0fa6308c49d806d17d6)))) (q (q (ReplayFast.packedGroup 6 0x1d8402781030f7600840e58cb9065a1ee4787405d8e1216ac54284451c12049c25685430301010600c8009002a00cc065836d1076263c5ad870b00ba007c4ea82a5194e33cc4d2874f02320b34843877122ba01040c589cb12ba274c3298b0b1136072c0ba8329065a1c7c14680950dc6115a02ec0090e1612d200cc0151076263c0198b5b01c2021c084811f0272035402e82cd0ca61b940e380190a96039c0498cbe821300544c78b5b0fee03fc04380e1016200544c7803316b6155c4ea89d30207329c67989a5059a046455b88c919b2372414b8976810f03f400a898f16b61fdc04380ff939a02e4084408780121c2c00a883b006605dc2d6818d088e10fc0c8802b010e2d6471c811d054a3f5c8438bec81c303f400a8033019701cc15240bd802602f2049c32d08a6024c5a9406ba38601aa053c3e71ed9015e053832500ad02b62cf8d24814f272c4bb89a513aa1b8c62d40998f321c2c0e986610a3901c6424884d07621f0c68a406b9082468a02bc9cb13aa1b8c3298b2501fd013e37286e312f1005603580090fee005402780fd0d4601c409b404f93b603f4004806b172a3a4400a812d0dfa197c5a68545009e329c3a786db2425013e30d812d0dfa197c0278b950dfa3a4432f8b4d015a13546d88f46809f356c43287a31631005600a800900d6015c004806b002a029c0948be6802b276c035818501fa002437e865f0ce60384027883f169a3ed435e803f019603d42e681bb0bba050427980b30206263c424884d04d2273400a89a501322752070cdd3131e17cc0704185830a01aa02bce47014e015a0c2c0091d221bf432f81d30ae620fc5a68fb50d7a1fd401f4137826e27e408489a0826f178c30d8865140630dc6fa8b7d0caa04da053c6fd0cbe1e5c7a34071a15e1c9c0db406b93b601ac09d80b9139a03f400486731712263c2f9884d074e09a46fa8c3706e6334c17b89d3002a275496486530f6e32dc05340158fee1c6c00a8fa501d2139c275893f0c7e159c30b806300e206ec4ae84cf1fae37c209dc98f01c212a407e40e181c2039a053cab70132029c485854d12460a345cd40ad8e161ddc4ef8771088e02b2053ccf5120e062204cccf5030901ae4ed80a71c8e26e4004812d00d6026407e81ab033648f44ea89cb027606544cc413b920e194c3db8ab50dc61a9c4c78ae919ea04ec1488eac8357186c2f1886513aa43c445789eb0b4630da0cdc2e71086312c8438663019e12e43194099888a1c242d58a85031a44e46938e8924e61642035ceb50f461f4443288670c2e186c1e9806b00ca03a47e680990e7d06662b98030817b178c05e8ca6832b33d450889af030b04ec48381851159029e4c780fd13b600240968129014e0664223843f015a066c0cc8447087e02b43858f59058200c42818194815b3f5c38586610eee02b40e9878322c2003c98f8a44814f1c2c4ef923d0c2e186c053879901de15cc2e640a78f061dc43508fd7031606b4053419b8e9e1e64653819483331c2c22285ab1c1217bc3cc8aad1c6a00c438782151d7d065e72e890714bd02a665385e3015232920cac0ef0ae604120c8c70b0f32074c3c18fa2814f1724053818f8ae6161401840a78af2209c03186bd014e0c220c6c5ad140a349c37c4189827622b207fcab5183e03fc5d641879076404469f928f193e059a091c7cb0cce3df43a280ad21ae048a0c2cced115e2194433861f19ad00060008222830300042da417f80021742039c00100e505ee000922882f3000489b4173800238120b8c00110b505b6000843482cf000459a416580021aea0b1c00122690586000847482b700044974159800225ca0aac001101905360008e5082930004500414380023eaa0a0c0011a4104e60008a1a825b0004446411f800226d2076c0011121039e00089f681ab000450a40b38002185204dc001079d017e000879e80bb00044c340578002271a00bc8b11ce60a4448f80e680132744000801700ae2d6c0048a150bc630040768a12801300044ec801700ba015c5ad8bb10e36263c5ad86d719e6192c4a080490bc631246569373109a22c445a83a711ee017c00489b3105a33640c881cb19720ca40ba8295046d017e1738f570f4618b45f1405d8002015c0198b5b1762276202bc001002e015c70289da80af005c4e9805d13b6263c00089d919ea155c00086d70c9625046ae8029124e22d447b88b11192317464088ad00924124592862110ca21a460f89d5137226943d183d3027208dc8c682e700be015c06a897701d2026c1cf8ec107a2020202fc001009226e44d282e7105e017c05980e907fe18bc0b940d58aa2178c25e85c280af20b462180571b9101962c2877b03ad017e2f185c080af065c0c6847b00ca101444940538d7a00d626681ba80130bd40044021956e33a431c401793a2005c5ad8035195a0082013c001107219d41f68f0c8043000401a87f7002e263c02e85570042009c4489104804f00040fa86e90fee2d6c9418e8d143648dc33f80190fda0644416802712da027c03489e9136a168c02f4021800200d437487f7002e20e44c7805d130e373c3768a1b0cce1f740298263132a20ac20e8c4300c61b0c4da80210e323cbc0a14021957e008407c40538002263c4c386ed14361f7433387f710721d3c3a386c314921b2407c87188033) (q (ReplayFast.packedGroup 6 0x329c3a780f32659021e00880370c2601160438045006e1c0c41f84671ece113c32f81fd0d9a1e8c0de89a5278e1a444e44045808a04b401b870308ce3d9c227923b0cbe28c43a783970e6101160228036810f00dc02dcb95022501168e587d48017002c08b403781fa002402d8045006e2d6c08485e3010e06dc91d8ac3172e1d3c1d38661025206bc79f80930d3e107408f89cd187202f2094c109008a00dc5ad85e3010e2e5c330923b0e9e274c076897713ae20ec1c583e3134a1e8c64f86e107a6059a049caeb0011021e0048109008a00dc5ad85e3010e21243a78b970cc22f148cc877117ea12da043c109001200dc5ad8ca70e9e390c26b405b81fa0024022803700b6042409480610e2e04dc8578bbd24761d3c03d80930cc2038c88d869909e2021a09bc00900022d6a094c04501da042401b8b5b024e48ec3a785e3172e0024330883b0b5e0f8c64f8be30eaa028c0d48ec90ffe121434d4127801202246f441179a4a27d2084c045006e041e06f8b5a80b70024022803716b60da402d80df035e011c6be90af24761d3c093869e81bf178c5ab40bd934e277429f82d50a96362a02dc009008a00dc5ad865d028e2d5c2f489cc808b03f4022805b0366274a02dc037022e011436980df148203540db923b0e9e04a2025c00905be06bc1ed829904a63cfc1b18b8302920494650803121d60b043ec854100b5011608b80df006e00cc5ad89d3009634e404980451372257473389d512ee02f44e54045801239640224093806e2d6c4e989b91cce26944ea80931395012e33980330fee2d6c239870901aa06dc91d874f021204a44dc89cd0bd2152c2b1848b1e72158413489d512ee13ac0cb908d0096041a094c00916b6243c093c41d1ed6273208fc14d1c9226f208cd20b001101ee03d8008822f037c3fb8009006e2d6c0588001017234944e641099a4a258205ec601211a02f2049c2d50125039e7cd884881bf00dc019803700e34cb4087404f9e3e002201bc0fd13b6013c01b806d937239fc4eb404f93b6274c03686b9006e00640278009137226944e682d50a964cdc55b897716722752027c04f00db274c0368037196e2752036c7f7006e0064339871b00e226e44e68f9b0a96213442483af07623e942708e9501ce1f0c06f837900da22f2038c0190eee198461a8009006e00644e58d7f12ba16a400b403793b600dc03886b91f5d01c64e9803700e203ee4ea825b13ad01c603e8018806f276c01b89d3021201c437289770d72274c096801924764f1c55a874f01f501c600c8037025a274c08486b924764f1c55a874f0f4601c44ea86611b2e1d1a07dc0090f462ce43858ebb167e243c4d887f3103a198c91880fa80e3006401b812d13a604249e387a324761d3c35c8ab50e1201c44ea8661042501c600489d300322ce4038410993a600dc00c807d02121b4c37186e512ee272c00481af1e7e094c0a381590d420524092808f01660412084c01900fa274c01b8071937227544e685f300e100de4ed89d3006e013e35c812d00322ad443387a31d6a275201bc0090032396400c807d006e1b4c06a804e806f0064033923d13aa1edc3298bb5175a2ad459289cb027e0a444838455118600dc45c892711ee2e6c25d816f0e561d842e38e67046501f6330807c820700240d785fe81ff14544c240d985b61afa06ac00916fe31bc54240cb809e278c37d8980812b00241b3807c810f4b7c6338448802f004400b407da08a0022037c1c70401019e00484451c122a140138c17041d01260088f391e163cda020c5a10a9617a479b8de300ce01ba013c5851d2d006600a80fc802f178c399401593a627444dc89db0dae3abc00c401185e600264c780fd0022002400b801513ae01f437b86f512ee272c5ca89cd0082269406c8f9b009226e404a89db1702009c4ea40418022012402089b880fb004400a80491372275c06c807d134a032c4ed801513ae035466a89d480fb004400a80491372002404389db064a275c06c8117002e3cb4460807d13aa219c432897719be46d409f82b1121103660088009002e005402489b913ae2d6c79889db01b22692020c0091e62005e07e89d3002a275c02089a50dba28a400b898f0092397c1668ce716b6045c45688f101fe275406a89b881ff1e943a992570f7632e411940d5802a02a607681868083005c4c780fd002201244dc80a900e5005e07e801513b6005c4c789d71cbe370467a862101aa34244d2401793b6010407e813b06e6274c4c78325002e03fa020c0fd13b6010472380110012040c4dc88650c36066a020c98f03ea0c944ed80490206219c67a80ff1cbe01044e94103802a36ca07fc01513ad039e1ee8f7281970b346738e5f1a1232040654095812a400c6848c810ff23a3c51d40e183fa32ec19f40d99a12320472f8cf501ab3bdc51d8e6914bd032e8bf811711f102a67968008812b397c0628cd314bd024e3dd86010151021e03982e71109005e36e87ad158e2194310861f1cbe33d464680171215010677b86dd0f5a2f84646862101b2297c485891d052210aa00ac011002900860ec81a28033399c6758c5c802b006407e80090dfa00543e981530cbe21ec152401981fa00544c78b5b0fee03fc00c8015131e00cc5ad80090aae032c020801d00ba27544e989a5059a329c67985c70ebe) (ReplayFast.packedGroup 6 0x4941d3809b04ea008459d89d5003e008c66f89d6804700241298f3f024a3f8c0a481af02b21c2c487804b0891007e39b8008803300340178019002a01ec7ad401981fa002400a8147008e06bc4e690af001200345ad85e9005e0d4442683a7201e0c8a00ac0fd002a275c4e8876301fa043c006401581fa00340198071001b00bc1a88015018e3d6c006800905be0242006c02f002a00347ad40158012005401783510032461c4ed82df00d200dc0d782531e7e008c0a4812513a6026c7f1827500da007c0308449044202ec0de8bad13a901b6004802f0032461c01b806906a206bc16f8b8313b600541ae8661194235e46234037801200bc00c9187002a02648dd91b7169234bc01b8009005e00648c38015013246ec8db8b491a5e055a034c009005e00648c3835100d206bc12983db1e7e056425b808b003e0dd4726809a80d300240178019230e005404c91bb236e03ac0414019801200bc1a8801913b601a4036808d035e051c547865f0e02231441981830735023607e801513ae01a404f89d10ec601b40558b5701ce036c05a406d803201b44ed406980321ae400a8fae803301a4004808d003206bc129814706ce0564031869f083a4b7c00a89db072627346e085670c2e08a204cc17313b5023600482df0081017e36e91ae802b02344ed86b9002a04b400480dd005e3d6c382918706a220fc02f8a8f185e3c748cc840f0132354202fcb4f001220fc3828153115246645d5805f02924a8a02fc70501c6209440e82c101c2017a071c46f0a8903760178f5b013e461a05fca270011026641f80a3101e29a404bd1c31a69023600482df002a00bc1a8808d018e024620682a71692320c052884115b2025a046c009010e46ec8db8083806e2d246974015802a1ae44ed80fd00da020c004802f230e3d6c1a8870b167206bc6be8a2d2356179c55383230236058c5698104810702e44e6802f06b226e44e989d1134a17cc4348c370c3e0372036c009005e461c7ad80410b5a47c44199199081e3ba42c64015802a003202ac7450e8e084c26384cd01224832006c009005e031c1d682a7020200345a48c83014a210c7ba401581fa002409682df005e0d444218055002a046479f825306ce1f1c0a4812503ba026c160809880ab002472c801480830824004403b8e1232ca012c8b9004900de004884106c607848db806906b6007c14e92b4805f00bc07e402d8a96166c30d85df200a00b2017c06d001200ec01b802f00821d3c090805524ed00ee01b8041005e00ec036c10f005d00ee00880090e9e184c079402f93b600ec036802f247600ec93b8009008200dc3a789db00fa4f1c3d188d5017d00ee017923b0012010401d80370dfa024c32f874f024201160968b730c6100be0228ca7005d0116041803b008a00bc4ed8ac3108e275c30d8fa0810700240208037005e165c3158d9f06ca3e3a022c02f194e002401b80410dfa1d3c041402f811a00bc022803b13b6275c4ea87a71746272a046c02f008a49da017c009008200bc3a78ecb011615cc2bc843f0d2e466479d402f801200dc020802f01c610fc05f4045801200dc02086fd012601147488031011615cc2bc843f011a06a417190291b7101563ee805481c700244a8820f033215e2041c771017d011637e8093046a2b440414041808201145ad40df84360022055d32d13aa272c4e890dd13990106020932d1092212c08a89d513720ebc4e889db189202aa06cc9cb0dde2742055c0ab19d6036445640ad9032494c377853e808b2ec4020c04101be0112020c0450076038c07287f713a23abc4e589cd008202b2072c97d137626f467089be81c7011401b803b01c61f2c653874f00a9038e004883f00661f2c3338705169a29e44548153025a44a48cc8375041a081c18f40e180121df467f883f0f96199c3828fb5169a22a40a98143007e01fc0724055801220fc333810b033a1d1c7758a4906b5011601b804516ae015406dc17b0bba002441f8667021620dc77584cf11c10156022803b006e199c06d80090e3220fc02a40db806e02d63f180b5001220fc5ad86670216276c77580db278d02d60048667237646dc9428b68812f0024080907b03ce2c345d59326808b00dc004883f0f96199c0898d411dd60d6c0a984cf0e0a292454d403b806e011408b8b9500762d6c04b8f9b172d025e004883916b61bfc32f87dd01c6340c81f86c715a21194230817c8077002405a8037022e1bfc32f8045107e119c0fe9261007614a419f8097017d02d605a8037022e1bfc32f883f08ce07f436680e1023e04243e7411f801220fc32f8c2f08724cd2070c037022e03844ed40b5806e045c00486ff00fa04cc05a825c822f047c0388116823f045c022803701da441208bc11f089e002408f8037107e045c02285ab093a04a406b8bef24f904a608f8045006e36fc521411f806e119c41f811f0cce045c02289db02ca2d5c5a3816c816b027c05a411f801200dc3338117107e127441b4117822e01145ab89d124761d8c0aa4117817a00da075c00905be0d8c383833d192e4afc8db81e101d6239c5a4927f029e064c0bc848f1e41044e0ce8008821331141cc40bd80120b7c42091cb106d00be333802f0b0a091a049c0090cbe46aa046c5990209021e00481e106c60232022c009006e01145ad8033010e))) (q (q (ReplayFast.packedGroup 6 0x8c2238697018501062c28573018601540184023811201b42ba8579027e10fc0508121019218ca010c003006e0084006802300861c64020405981c6063c0cf4041811238e4797850d0b0a112a010c0430006003403680210252050c1d380b5008221340a585dd0bc6011c26380f50b9d00de01b8042808f1d3c02c814a806f210401b800d00da02fc20680a5014e40241e983e902561652014c0b10ac6044401488b1124e2324251806a8087011c02180958bc600341b980b9194e2734426854b04d2158c2b0811109d60372021c0d1008e010c001809501ee038401c9277171103de0688a4081c3003402180d1012a07bc070800316b6276c0238dc10c2e02e44d280cd0bba21344248269139a000c426800d06e636cc4bb89d313ae323445b896901b903460238043000600340368021028a013c09d811d074e0504068884b109a1d3c0aa869f0ea64b7c21e85d31fc20402023c043000600340238089024e000471c8f2f0e2e15cc2ee814710921d3c07b4043800603b4006816d0086061c5d840438006010a0b6c00316b6010e8c489da8007000c07e40098086002206bc0d70011059e28c800882cb243c0044163893200220afc3ef0011056647e800882af3cfc0044153884e0022085c10b0011053e609800880030004004414d87d600220a4cb390011051e3478008828b265c0044143968a00220a0cd7d001104fe79980088277051c004413994ee002209bcb37001104a65478008808f011c0044125965a0022091cd4b001104861718008823f1084004411d9e6a002208dc69d0011045e6378008822731c40044109973e002203fc07f001104065d5800881ef2b9c00440f396ca0022075c1210011004600891c481cf094c00440e598360022071c38f0011038671b800881bb004478140db85fe0022069c5810011034683880088187358400440c1a2ce002205fd07b001102ee0089154816b3f7400440ab97060022050cfa7001102767ef800881372bf40044091985e0022045c08b001102260448008811b0c6c0044085862a0022041c321001101d618e800880db0b84004406b802201d2034c3bd001101560d88008809f06bc004404586c6002201bc365001100861b48008800700240108b5b001a011417080f70bc61fdc0588849109a1d3c1d38003001200341708045006e008401980730e922d6c07b817f129a31e441d8597215e1c2406880c101860b8c534404581fa17840104041801200341708cab1689008607e802113b500b6004812d05c219840748e5b00aa3dbc35e8741037500967b4800880430024012802d00421fdc000803b816201b2012c009005a00341708021006e009432f86fd2356011400487770f320ef4077808505c63af2012c009001a0b840108037012a00b43fb812d007642bc01288670f464b243bb866100a900964e989cd002200341b989a512ee3c8c5c485f3186e37d41ef8025109900ee004800d05c200dc04491f123fa09142b98798806f00241b481af1afa0462016c021001a049c3fb80b1007600dc0108127001a00ec2f187f7005900ee004812d028e0b8402087770cc200bc074803b00aa2eac73291608083002417080410cc619946c785c91be10106004870917aa46ac7ee803101de021417185808043008407e402b92f61bc44f740218fee02c4015804100da00ac096800d0042013c42488190e9e048a010c009004200ac38a8069025a0034170804f109a0e9c82f8c07073a2d04373895f1d3101a60048089001a0b841b287c51cfa253c60383a7109a212c2ee874f265a15e47298e02808301a44ed803500120084015893100d2276c00682e106ca0102034c009001a02248fe80090bba15cc2c28819006203a41c7402b93b600843fb80690056178c016c849005a2732015c00d0012022471c91f10bba110440c8fdd03023584015811d127e06d2034c021001a008c0348035939a00d44094069801200341b280690da6455c1a3884100d60f9c050406980120d94006802305c2010600c80688047002404485b119a215dc2b98585086e00c46b081a50b920e3a010c0fd0042008c3fb80b1008201b62f190af0007000c4e6404180120034170804080430084011403793f249ec69240218fee178c05880210b36000a011c0fd004600dc03689db00f702ac01ac00d002a00be00480e9005d0056004800d01d20b8400a8b6511ca2bf41e98afb07f6219c0dd814f0f4600d2036c00906d200341708fa7074e3f740329332806f00240118369001a00dc03d89db003201b203dc00906d2003417086d302be348c0f0809d213d01b6004800d05c201a640c92532076056a025c00903420bb200cc00d01d2287c00a8018806f00240448e7d1d063f7403285850af2041421d85c8803f002400680e9005e002400680e905c2007c5b288e515fa2bec1fd81bb029e1d0401ac743099e1cec05f8882804700844098009001a03a4011802f849624fc3378fdd0ef6238a011c009001a03a432e80d306d20b8400a88e515fa2bec1fd81450376053c26782a88043002432e89cc803f00240068fdd0a860034074877b098e207465d81ba8033002400680e915fa0f4c1f38869007e185c01a4015801200341d38fdd109a127c3bd85dd03ad0036004802f06a2003400c80c7230e0b7c41e80fd002a06bc1298f3f02b2) (ReplayFast.packedGroup 6 0x2a9c00680eb0f16030c0088001011e01a40a48093001e42d4069400f801a001c00180eb009e1e2c061865f000a1b4c55380910872057403f40078bc2003c00380171f36206200bc003000a3d9c06c4007801e001400b80ad002e4cb440c884b0bba0e9c0018087000a1b4c006883f02ba119c00380f5012e172200bc00f000600143698135150601ec096801e802b3d9c001400f801e2064009c0150005003e2f1800300360022003c06d11ca026c57d85cc800703f400380050026000c027800f14560184000800d00da06dc2f9884d17120e9c3a7808314aa040a009c0051482000400781b7000e013c00286d3001a01b44e68013109a0e9c0418a550235004e91c800f800e0014009800f00c2069c001400f800e0014369800d0022003a009c007000a1b4c000800d00da198408480690116053c089800313fe032a007c0d50195001e002810d13a1001607e8001001a001c007807300262d6c002806d036e005c0a780631e6e273200bc013074e3edc0034013801a001c007807300020034003800500da2f140a381170af2302c0a7400f800e003403688850009001e07e800500020034036800706a2003c09480c6801f003c003800113b6274c8c38013000a0d44006806d0002031c02780ab230e04640a48ca123de2752007c00706a20014000800d018e461c02780e702ae027408b83a7088e2c8a003c0050016003c00b8007001a0dcc50b92cf143a288416388491096296c92b8b870ed63e42007c007001e005e4ed8017000e186c6e04017800e00140068dc10c2e006400b83d31f5d006633084c70f0223347f081bb097e172200bc0b500da026c1ce80ef1ae9004e002807d001f03ec4e94007801e001400989db0aae1fdc002800d000e005c4e989d5259226943298bad164a0f8405b40078aae00040db8006802f210c0368c4b210e198c06785c9263a01fc3cc801702a602143904017823e05945b681048027155c000800d00da01f40098f39074e053c03181b71e6d004e3bb86611cb60524074802d01021af40dd84f30169003e00789cd002e276c000800d000a004400e805d0025005e002800d00ce00444ed8013801a0dcc02b89d28023013c38581671a921e6404580c2801f0014330877702921fdc000800d13b6274c4bb895d139a30d400b8f2d13963a544d28013006201440374007801a0dcc2f4854b1e7234944248e49091613ac05d400581fa00140128b5a800b001400780191032001c2f48010800f003c00c8819000a17744ed815b02aa001c929401193de32b44fa400f804a00640078009801a000441f80210216039405e8abf004e19a405a8008800b006401188191f36006499680231096206408a800d06e6056c92980050c9a013468980dc800b0454996815b02e2494c803864d04ca344c4568011124600140b4872c8047006499688490bc6006499680010046212c1d388490bba003c006806d00520dbc06b80748053210406f8123024a19a42e480768047008c012c0191761008e007800d004204c40074015802a003200dc00d0046006a010c83f00da039406b810b0cd2172402c4019801a003c00ac06d14e1003e0078b5b002a0034036801900424cb46368073252a21241d385e9007208ac0604021804a003a00cc5e1001f003c4e88c6d265a00341b9884910962504689811501b9003e04c800f012a276c00780190069006e036806501d202d4079839f180e0304046833702bd003e0068017002a003c2f1801500020dbc006806d109221343a783a702b237645a08c070181003e096800d002e01b442184071f3e34ec25c931d001e03c467f816322c21c5440e812f0a36175a00bc06d00ca03a405a88e501e602041218198802b00540388017002a2d6c019801b0bd200840008ae50b4230044b2401b802e273200ac01518da4cb400b81f51092212c4e880b9139a04542ac85fb128219fc00d882e802b005400b8161171246249164015802e0254006801701d200bc014801513b500a603680451086029c50f8053007d00862f488490a9617a40068373109a158413484eb0091005e00b810f004200a401b925513b500de5058a07141e096c504402993a2003400b80291092155c2f1884b074e177400681f500da020401b88e504921924373874d029a15240664021802e00846538c6d002e155c0fa884913a200de42581150cfe25046898011114215540b5882e8043005c0068ca70041005e00b876313a1005e9968017004b003401980a8802f009400089db12ba169c00b40318c4a0f84434402980da01140258c4b10863e7c3368159069204e41c64025a65a275c011c00d004301b406d806501d202d401888e50279000600080fc803705ac008400b804a0032001c05f01fd000600d8ca70086000c000801b0bc621341348727139a00ec857854b018a1d4c01440038036329c00d80370086000c076800d0e9e052c0c3866713b6002c04f8c330f461d1c52480f88017006c00085e3000602c48e4800a80370034021806d0266006c424800124a6000c0aa85dd16b6276c0068043107e001c09b85d28037000c5ad800d0002010c036874f0296011c3338f7d01ea020429280a316a211440dd801b098e02d4059893f00f1000601180010041008e021800d011220fc71c813725fd00860448043001a008432f80410af2)) (q (ReplayFast.packedGroup 2 0x2600080051262079402d8002800f00040028931002a0792000c003001a01b4000917b000e041c000c0030016001c00280130002204c43e40018026001c002844d0012003c0018001001a01b40578abf14863a9c0a8803d2541003e0038005089a02f400140098012000a003c0070006197c00286d3009e) (ReplayFast.packedGroup 0 0x3f4000800b000500060008005000e4cb40048b890055)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437859 : (runProg 6 (evenMask 217) (s2437859,get4 s2437859 0) p2437859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h48 h58 h59 h60 h61 h64 h96 h105 h107 h122 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u112 := (R u48 Z2435 48)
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
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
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
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2437859 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z2881 u64 64) u184 184),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z975 u148 148),Z4136,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u1 Z1644 1),Z2361⟩,⟨⟨Z454,(R Z3259 u125 125),Z454,Z454⟩,Z1110,Z1826,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R Z632 u69 69),Z3550,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1951 70),Z2677⟩,⟨⟨(R u65 Z832 65),Z4042,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R Z1450 u61 61) u157 157),(R u107 Z2204 107),Z2785⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2908,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z998,Z4164,Z998,Z998⟩,Z1696,(R u48 Z2392 48)⟩,⟨⟨Z506,Z3327,Z506,Z506⟩,(R u71 Z1148 71),Z1845,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z673 70),Z3651,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1320 u122 122),(R u71 Z1999 71),Z2706⟩,⟨⟨Z873,Z4062,Z873,Z873⟩,(R Z1478 u125 125),(R u60 Z2239 60),Z2805⟩⟩,⟨⟨⟨Z368,(R u121 Z3040 121),Z368,Z368⟩,Z1037,Z1730,(R (R (R u48 Z2458 48) u64 64) u176 176)⟩,⟨⟨Z555,Z3388,Z555,Z555⟩,Z1202,Z1880,Z2638⟩,⟨⟨(R u71 Z714 71),Z3816,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1365,Z2043,Z2742⟩,⟨⟨Z902,Z4084,Z902,Z902⟩,Z1516,(R (R Z2299 u61 61) u173 173),Z2823⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3211,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u6 Z1071 6),Z1775,(R u121 Z2519 121)⟩,⟨⟨(R Z601 u5 5),Z3471,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u121 Z1249 121),(R u6 Z1915 6),Z2654⟩,⟨⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z4021,(R (R (R Z790 u72 72) u96 96) u112 112),(R (R (R Z790 u72 72) u96 96) u112 112)⟩,(R u60 Z1395 60),(R (R Z2138 u58 58) u170 170),Z2762⟩,⟨⟨Z933,Z4106,Z933,Z933⟩,Z1553,(R u48 Z2331 48),Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2887,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z979,Z4148,Z979,Z979⟩,(R u1 Z1653 1),Z2372⟩,⟨⟨Z463,Z3292,Z463,Z463⟩,(R u7 Z1120 7),Z1830,Z2571⟩,⟨⟨(R u6 Z641 6),Z3606,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1967 7),Z2685⟩,⟨⟨Z840,Z4047,Z840,Z840⟩,Z1455,(R u107 Z2215 107),Z2790⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u57 Z2926 57),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1002,Z1705,(R u107 Z2419 107)⟩,⟨⟨(R u107 Z513 107),Z3353,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u71 Z1155 71),Z1849,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u70 Z679 70),Z3689,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z2004 71),Z2713⟩,⟨⟨Z880,Z4066,Z880,Z880⟩,Z1486,(R u60 Z2243 60),Z2809⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u1 Z377 1),(R u1 Z377 1)⟩,Z1045,(R Z1741 u66 66),Z2488⟩,⟨⟨Z563,Z3415,Z563,Z563⟩,(R (R Z1215 u72 72) u96 96),Z1889,Z2642⟩,⟨⟨(R u71 Z723 71),Z3823,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1371,(R (R Z2063 u72 72) u112 112),(R Z2750 u125 125)⟩,⟨⟨Z911,Z4089,Z911,Z911⟩,(R Z1528 u96 96),Z2304,Z2832⟩⟩,⟨⟨⟨Z428,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z428,Z428⟩,(R u6 Z1077 6),(R u107 Z1783 107),(R u121 Z2528 121)⟩,⟨⟨Z610,Z3495,Z610,Z610⟩,(R u121 Z1257 121),(R u6 Z1923 6),(R u60 Z2658 60)⟩,⟨⟨(R u1 Z798 1),Z4027,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1415,Z2154,Z2767⟩,⟨⟨Z942,Z4111,Z942,Z942⟩,Z1573,Z2335,Z2850⟩⟩⟩,⟨⟨⟨⟨Z141,Z2896,Z141,Z141⟩,⟨Z986,Z4153,Z986,Z986⟩,(R u65 Z1673 65),(R Z2378 u112 112)⟩,⟨⟨(R Z472 u66 66),(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z472 u66 66),(R Z472 u66 66)⟩,(R u7 Z1127 7),Z1835,Z2579⟩,⟨⟨(R u6 Z650 6),Z3632,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1303,(R u7 Z1976 7),(R Z2694 u124 124)⟩,⟨⟨Z854,Z4051,Z854,Z854⟩,Z1460,(R u107 (R Z2219 u105 105) 107),Z2794⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u121 Z2936 121),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1022,(R Z1716 u2 2),Z2424⟩,⟨⟨Z527,Z3375,Z527,Z527⟩,Z1170,Z1858,Z2624⟩,⟨⟨(R u7 Z691 7),Z3701,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1348 u59 59) u155 155),(R u48 Z2016 48),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z889,Z4072,Z889,Z889⟩,Z1491,Z2264,Z2813⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3199,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1055 u69 69),(R Z1745 u66 66),(R u57 Z2497 57)⟩,⟨⟨Z576,Z3425,Z576,Z576⟩,(R u57 Z1225 57),(R Z1900 u69 69),Z2646⟩,⟨⟨(R u71 Z730 71),Z3866,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1375,(R u57 Z2081 57),Z2754⟩,⟨⟨(R Z921 u3 3),(R (R Z4095 u32 32) u96 96),(R Z921 u3 3),(R Z921 u3 3)⟩,(R Z1533 u96 96),(R (R Z2323 u105 105) u125 125),Z2836⟩⟩,⟨⟨⟨Z437,Z3245,Z437,Z437⟩,(R u70 Z1093 70),(R Z1795 u67 67),Z2537⟩,⟨⟨Z618,Z3517,Z618,Z618⟩,Z1263,(R u70 Z1938 70),(R u60 Z2662 60)⟩,⟨⟨(R u1 Z806 1),Z4032,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1427 u96 96) u124 124),(R (R Z2164 u105 105) u122 122),Z2776⟩,⟨⟨(R Z949 u67 67),Z4117,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1579,(R u48 Z2340 48),Z2856⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2904,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z992,Z4158,Z992,Z992⟩,(R u65 Z1685 65),(R u48 Z2384 48)⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z3320,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R u71 Z1139 71),Z1839,(R Z2588 u122 122)⟩,⟨⟨(R u70 Z664 70),Z3641,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1312,(R u71 Z1991 71),(R Z2699 u124 124)⟩,⟨⟨Z863,Z4057,Z863,Z863⟩,Z1468,(R u48 Z2234 48),Z2801⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u121 Z3036 121),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1031,Z1722,(R u48 Z2437 48)⟩,⟨⟨(R Z550 u140 140),Z3382,(R Z550 u140 140),(R Z550 u140 140)⟩,(R (R Z1189 u8 8) u32 32),Z1869,Z2629⟩,⟨⟨(R u7 Z700 7),Z3773,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1356,(R u48 Z2025 48),Z2733⟩,⟨⟨(R Z896 u66 66),(R (R Z4077 u32 32) u96 96),(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1505 u32 32),Z2281,Z2818⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R Z3207 u122 122) u125 125),(R u65 Z402 65),(R u65 Z402 65)⟩,(R u6 Z1063 6),(R (R Z1768 u3 3) u43 43),(R u57 Z2505 57)⟩,⟨⟨Z580,Z3445,Z580,Z580⟩,(R u57 Z1232 57),Z1905,Z2650⟩,⟨⟨(R u48 Z746 48),Z4017,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u60 Z1385 60),Z2122,Z2758⟩,⟨⟨Z926,(R (R Z4100 u32 32) u96 96),Z926,Z926⟩,Z1547,(R (R Z2327 u105 105) u125 125),Z2840⟩⟩,⟨⟨⟨Z448,Z3255,Z448,Z448⟩,(R u70 Z1100 70),(R Z1820 u164 164),Z2551⟩,⟨⟨(R Z627 u69 69),Z3525,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1277,(R u70 Z1946 70),Z2666⟩,⟨⟨(R u65 Z824 65),Z4036,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1434,(R (R Z2168 u105 105) u122 122),Z2781⟩,⟨⟨Z954,Z4122,Z954,Z954⟩,(R Z1584 u96 96),(R u48 Z2345 48),Z2860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z2884 u64 64) u184 184),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z976 u148 148),Z4138,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u1 Z1647 1),Z2362⟩,⟨⟨Z457,(R Z3260 u125 125),Z457,Z457⟩,(R u7 Z1113 7),Z1827,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z633,Z3598,Z633,Z633⟩,(R (R Z1292 u58 58) u154 154),Z1952,Z2679⟩,⟨⟨(R u65 Z834 65),Z4043,(R u65 Z834 65),(R u65 Z834 65)⟩,(R (R Z1451 u61 61) u157 157),(R u107 Z2205 107),Z2786⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2909,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z999,Z4167,Z999,Z999⟩,Z1698,Z2396⟩,⟨⟨(R u107 Z507 107),Z3328,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u71 Z1150 71),Z1846,Z2594⟩,⟨⟨(R u70 Z674 70),Z3661,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1321 u122 122),(R u71 Z2000 71),Z2707⟩,⟨⟨Z875,Z4063,Z875,Z875⟩,(R Z1479 u125 125),(R u60 (R u48 Z2240 48) 60),Z2806⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u121 (R u107 Z3041 107) 121),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1039,Z1731,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z556,Z3390,Z556,Z556⟩,(R (R Z1210 u72 72) u96 96),Z1883,Z2639⟩,⟨⟨(R u71 Z717 71),Z3817,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1366,Z2049,Z2745⟩,⟨⟨Z903,Z4085,Z903,Z903⟩,Z1517,(R (R Z2300 u61 61) u173 173),Z2824⟩⟩,⟨⟨⟨Z421,Z3231,Z421,Z421⟩,(R u6 Z1073 6),(R u107 Z1777 107),(R u121 Z2522 121)⟩,⟨⟨(R Z602 u5 5),Z3472,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u121 Z1251 121),(R u6 Z1918 6),(R u60 Z2655 60)⟩,⟨⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z4023,(R (R (R Z791 u72 72) u96 96) u112 112),(R (R (R Z791 u72 72) u96 96) u112 112)⟩,Z1403,(R (R Z2140 u58 58) u170 170),Z2764⟩,⟨⟨Z935,Z4107,Z935,Z935⟩,(R Z1555 u32 32),(R u48 Z2332 48),Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2890,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z981,Z4149,Z981,Z981⟩,(R u1 Z1655 1),Z2374⟩,⟨⟨Z466,(R (R Z3311 u112 112) u124 124),Z466,Z466⟩,(R u7 Z1122 7),Z1832,Z2573⟩,⟨⟨(R u6 Z642 6),Z3610,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1298,(R u7 Z1968 7),Z2686⟩,⟨⟨Z845,Z4048,Z845,Z845⟩,Z1456,(R u107 Z2216 107),Z2791⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z2927 57),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1003,Z1707,(R u107 Z2420 107)⟩,⟨⟨(R u107 Z516 107),Z3359,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u71 Z1156 71),Z1850,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z682,Z3696,Z682,Z682⟩,(R (R Z1345 u59 59) u155 155),Z2005,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z882,Z4068,Z882,Z882⟩,Z1487,(R u107 Z2251 107),Z2810⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1048,(R Z1742 u66 66),(R u57 Z2490 57)⟩,⟨⟨Z569,Z3417,Z569,Z569⟩,Z1216,Z1890,Z2643⟩,⟨⟨(R u71 Z726 71),Z3824,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1372,(R u57 Z2070 57),(R Z2751 u125 125)⟩,⟨⟨Z913,(R (R Z4090 u32 32) u96 96),Z913,Z913⟩,(R Z1529 u96 96),Z2306,Z2833⟩⟩,⟨⟨⟨Z431,Z3242,Z431,Z431⟩,(R u70 Z1086 70),Z1784,(R u121 Z2529 121)⟩,⟨⟨Z612,Z3500,Z612,Z612⟩,(R u121 Z1258 121),(R u6 Z1924 6),Z2659⟩,⟨⟨(R u1 Z800 1),Z4028,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1423 u96 96) u124 124),Z2156,Z2768⟩,⟨⟨(R Z945 u67 67),Z4112,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1575,Z2336,Z2853⟩⟩⟩,⟨⟨⟨⟨Z161,Z2900,Z161,Z161⟩,⟨Z988,Z4154,Z988,Z988⟩,(R u65 Z1676 65),(R Z2379 u112 112)⟩,⟨⟨Z474,Z3317,Z474,Z474⟩,(R u7 Z1129 7),Z1836,Z2580⟩,⟨⟨(R u6 Z651 6),Z3633,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1306,(R u7 Z1977 7),(R Z2695 u124 124)⟩,⟨⟨Z856,Z4052,Z856,Z856⟩,Z1462,(R u107 (R Z2220 u105 105) 107),Z2796⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u121 Z2938 121),(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1025 u5 5),(R Z1718 u2 2),(R u107 Z2425 107)⟩,⟨⟨Z528,Z3376,Z528,Z528⟩,Z1176,Z1860,Z2625⟩,⟨⟨(R u7 Z694 7),Z3703,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1351,(R u48 Z2019 48),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R Z892 u66 66),Z4073,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1499,(R (R Z2275 u112 112) u124 124),Z2814⟩⟩,⟨⟨⟨(R Z391 u137 137),Z3200,(R Z391 u137 137),(R Z391 u137 137)⟩,(R Z1056 u69 69),Z1746,(R u57 Z2499 57)⟩,⟨⟨Z577,Z3427,Z577,Z577⟩,(R u57 Z1226 57),(R Z1901 u69 69),Z2647⟩,⟨⟨(R u71 Z732 71),Z3868,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1378,(R u57 Z2083 57),Z2755⟩,⟨⟨(R Z923 u3 3),(R (R Z4096 u32 32) u96 96),(R Z923 u3 3),(R Z923 u3 3)⟩,Z1534,(R Z2324 u105 105),Z2837⟩⟩,⟨⟨⟨Z440,Z3246,Z440,Z440⟩,(R u70 Z1095 70),Z1799,Z2541⟩,⟨⟨Z619,Z3519,Z619,Z619⟩,Z1269,(R u70 Z1940 70),Z2663⟩,⟨⟨(R u1 Z811 1),Z4033,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1428,(R Z2165 u105 105),Z2777⟩,⟨⟨(R Z950 u67 67),Z4118,(R Z950 u67 67),(R Z950 u67 67)⟩,(R Z1581 u96 96),(R u48 Z2341 48),Z2857⟩⟩⟩,⟨⟨⟨⟨Z187,Z2905,Z187,Z187⟩,⟨Z993,Z4160,Z993,Z993⟩,(R Z1687 u105 105),(R u48 Z2385 48)⟩,⟨⟨Z501,Z3321,Z501,Z501⟩,(R u71 Z1142 71),Z1841,(R Z2589 u122 122)⟩,⟨⟨(R u70 Z667 70),Z3642,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1317 u122 122),(R u71 Z1993 71),Z2700⟩,⟨⟨(R Z866 u2 2),Z4058,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1471,(R u60 (R u48 Z2235 48) 60),Z2802⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u121 (R u107 Z3037 107) 121),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1032,Z1724,(R u48 Z2439 48)⟩,⟨⟨(R Z551 u140 140),Z3384,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1190,(R Z1874 u5 5),Z2632⟩,⟨⟨(R u7 Z703 7),Z3810,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1357,(R u48 Z2028 48),Z2736⟩,⟨⟨(R Z897 u66 66),Z4078,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1512,Z2283,Z2819⟩⟩,⟨⟨⟨(R u65 Z405 65),(R Z3208 u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u6 Z1065 6),(R (R Z1772 u3 3) u43 43),(R u57 Z2506 57)⟩,⟨⟨Z590,Z3446,Z590,Z590⟩,(R u57 Z1234 57),(R u6 Z1909 6),Z2651⟩,⟨⟨(R u48 Z752 48),Z4018,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1389,Z2124,Z2759⟩,⟨⟨Z928,(R (R Z4101 u32 32) u96 96),Z928,Z928⟩,Z1549,(R (R Z2328 u105 105) u125 125),Z2841⟩⟩,⟨⟨⟨Z450,Z3256,Z450,Z450⟩,(R u70 Z1102 70),(R Z1823 u164 164),Z2560⟩,⟨⟨(R Z628 u69 69),Z3545,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1280,(R u70 Z1947 70),(R u60 Z2667 60)⟩,⟨⟨(R u65 Z826 65),Z4037,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1439,(R u107 Z2201 107),Z2782⟩,⟨⟨Z963,Z4133,Z963,Z963⟩,(R Z1585 u96 96),Z2346,Z2862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z2885 u64 64) u184 184),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z977 u148 148),Z4139,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u1 Z1649 1),Z2363⟩,⟨⟨Z459,(R Z3261 u125 125),Z459,Z459⟩,(R u7 Z1116 7),Z1828,Z2568⟩,⟨⟨(R u6 Z635 6),Z3599,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1293 u58 58) u154 154),Z1958,Z2680⟩,⟨⟨(R u65 Z835 65),Z4044,(R u65 Z835 65),(R u65 Z835 65)⟩,(R (R Z1453 u61 61) u157 157),(R u107 Z2213 107),Z2787⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2910,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1000,Z1701,Z2398⟩,⟨⟨(R u107 Z510 107),Z3351,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u71 Z1152 71),Z1847,Z2610⟩,⟨⟨(R u70 Z676 70),Z3663,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1322,(R u71 Z2002 71),Z2710⟩,⟨⟨Z876,(R (R Z4064 u32 32) u96 96),Z876,Z876⟩,(R Z1480 u125 125),(R u48 Z2241 48),Z2807⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3158,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1041,Z1733,(R (R (R u48 Z2460 48) u64 64) u176 176)⟩,⟨⟨Z557,Z3412,Z557,Z557⟩,(R (R Z1213 u72 72) u96 96),Z1884,Z2640⟩,⟨⟨(R u71 Z720 71),Z3818,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1369,(R (R Z2059 u72 72) u112 112),(R Z2747 u125 125)⟩,⟨⟨Z905,Z4086,Z905,Z905⟩,Z1525,(R (R Z2301 u61 61) u173 173),Z2829⟩⟩,⟨⟨⟨Z424,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z424,Z424⟩,(R u6 Z1074 6),Z1778,(R u121 Z2523 121)⟩,⟨⟨Z607,Z3488,Z607,Z607⟩,(R u121 Z1252 121),(R u6 Z1920 6),(R u60 Z2656 60)⟩,⟨⟨Z792,Z4025,Z792,Z792⟩,Z1404,(R (R Z2141 u58 58) u170 170),Z2765⟩,⟨⟨Z937,Z4108,Z937,Z937⟩,Z1571,(R u48 Z2333 48),Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2892,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z982,Z4151,Z982,Z982⟩,(R u1 Z1656 1),(R Z2376 u112 112)⟩,⟨⟨(R Z468 u66 66),(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z468 u66 66),(R Z468 u66 66)⟩,(R u7 Z1124 7),Z1833,Z2574⟩,⟨⟨(R u6 Z644 6),Z3611,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1300,(R u7 Z1973 7),Z2689⟩,⟨⟨Z847,Z4049,Z847,Z847⟩,Z1457,(R u107 (R Z2217 u105 105) 107),Z2792⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z2928 57),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1004,Z1710,(R u107 Z2421 107)⟩,⟨⟨(R u107 Z519 107),Z3372,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1158,Z1851,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z686,Z3697,Z686,Z686⟩,(R (R Z1346 u59 59) u155 155),Z2011,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z884,Z4070,Z884,Z884⟩,Z1488,(R u107 Z2253 107),Z2811⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1051 u69 69),(R Z1743 u66 66),(R u57 Z2493 57)⟩,⟨⟨Z574,Z3422,Z574,Z574⟩,(R u57 Z1220 57),Z1892,Z2644⟩,⟨⟨(R u71 Z727 71),Z3825,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1373,(R u57 Z2072 57),(R Z2752 u125 125)⟩,⟨⟨Z916,(R (R Z4091 u32 32) u96 96),Z916,Z916⟩,(R Z1530 u96 96),Z2311,Z2834⟩⟩,⟨⟨⟨Z433,Z3243,Z433,Z433⟩,(R u70 Z1089 70),(R u107 Z1786 107),(R u121 Z2531 121)⟩,⟨⟨Z613,Z3501,Z613,Z613⟩,(R u121 Z1260 121),(R u6 Z1925 6),Z2660⟩,⟨⟨(R u1 Z802 1),Z4030,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1424 u96 96) u124 124),Z2158,Z2770⟩,⟨⟨(R Z947 u67 67),Z4114,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1576,Z2337,Z2854⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2902,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z989,Z4156,Z989,Z989⟩,(R u65 Z1679 65),(R Z2381 u112 112)⟩,⟨⟨Z480,Z3318,Z480,Z480⟩,(R u7 Z1130 7),Z1837,Z2583⟩,⟨⟨(R u6 Z653 6),Z3635,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1307,(R u7 Z1978 7),(R Z2697 u124 124)⟩,⟨⟨Z858,Z4054,Z858,Z858⟩,Z1465,(R u107 (R Z2222 u105 105) 107),Z2797⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u121 Z2943 121),(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1027 u5 5),Z1720,(R u107 Z2427 107)⟩,⟨⟨Z529,Z3378,Z529,Z529⟩,(R (R Z1184 u8 8) u32 32),Z1863,Z2626⟩,⟨⟨(R u7 Z695 7),Z3756,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1354,(R u48 Z2022 48),Z2729⟩,⟨⟨(R Z894 u66 66),Z4075,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1500,Z2276,Z2815⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z3205 u122 122) u125 125),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1057,Z1749,(R u57 Z2502 57)⟩,⟨⟨Z578,Z3441,Z578,Z578⟩,(R u57 Z1229 57),(R Z1902 u69 69),Z2648⟩,⟨⟨Z735,Z4015,Z735,Z735⟩,(R u60 Z1379 60),(R Z2086 u43 43),Z2756⟩,⟨⟨(R Z924 u3 3),(R (R Z4097 u32 32) u96 96),(R Z924 u3 3),(R Z924 u3 3)⟩,Z1545,(R (R Z2325 u105 105) u125 125),Z2838⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3247,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u70 Z1097 70),Z1800,Z2547⟩,⟨⟨Z622,Z3521,Z622,Z622⟩,Z1274,(R u70 Z1941 70),(R u60 Z2664 60)⟩,⟨⟨(R Z814 u145 145),Z4034,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1430,(R (R Z2166 u105 105) u122 122),Z2778⟩,⟨⟨Z951,Z4119,Z951,Z951⟩,(R Z1582 u96 96),(R u48 Z2342 48),Z2858⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2906,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z995,Z4161,Z995,Z995⟩,Z1693,(R u48 Z2386 48)⟩,⟨⟨Z503,Z3323,Z503,Z503⟩,(R u71 Z1144 71),Z1842,(R Z2591 u122 122)⟩,⟨⟨(R u70 Z668 70),Z3644,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1318 u122 122),(R u71 Z1994 71),Z2703⟩,⟨⟨(R Z868 u2 2),Z4059,(R Z868 u2 2),(R Z868 u2 2)⟩,(R Z1476 u125 125),(R u48 Z2236 48),Z2803⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u121 Z3038 121),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1034,Z1725,(R u48 Z2450 48)⟩,⟨⟨(R Z552 u140 140),Z3385,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1193,(R Z1875 u5 5),Z2633⟩,⟨⟨(R u7 Z704 7),Z3811,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1360,(R Z2034 u8 8),Z2738⟩,⟨⟨Z898,Z4079,Z898,Z898⟩,Z1513,Z2294,Z2820⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R Z3209 u122 122) u125 125),(R u65 Z408 65),(R u65 Z408 65)⟩,(R u6 Z1067 6),Z1773,Z2511⟩,⟨⟨Z596,Z3469,Z596,Z596⟩,(R u57 Z1235 57),(R u6 Z1912 6),(R u60 Z2652 60)⟩,⟨⟨(R (R Z760 u8 8) u32 32),(R (R Z4019 u32 32) u96 96),(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,(R u60 Z1390 60),Z2126,Z2760⟩,⟨⟨Z929,Z4102,Z929,Z929⟩,Z1550,Z2329,Z2843⟩⟩,⟨⟨⟨Z451,Z3257,Z451,Z451⟩,(R u70 Z1103 70),(R Z1824 u164 164),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R Z630 u69 69),Z3546,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1281,(R u70 Z1949 70),Z2674⟩,⟨⟨(R u65 Z828 65),Z4039,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1440,(R u107 Z2202 107),Z2783⟩,⟨⟨(R Z972 u148 148),Z4134,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1586,Z2348,Z2863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2886,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z978,Z4147,Z978,Z978⟩,(R u1 Z1650 1),Z2365⟩,⟨⟨Z460,(R Z3263 u125 125),Z460,Z460⟩,(R u7 Z1118 7),Z1829,Z2570⟩,⟨⟨(R u6 Z638 6),Z3602,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1962 7),Z2683⟩,⟨⟨(R u65 Z837 65),Z4046,(R u65 Z837 65),(R u65 Z837 65)⟩,(R (R Z1454 u61 61) u157 157),(R u107 Z2214 107),Z2788⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2911,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1001,Z1704,(R Z2408 u43 43)⟩,⟨⟨Z512,Z3352,Z512,Z512⟩,(R u71 Z1153 71),Z1848,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u70 Z677 70),Z3670,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1333,(R u71 Z2003 71),Z2712⟩,⟨⟨Z878,Z4065,Z878,Z878⟩,Z1481,(R u60 (R u48 Z2242 48) 60),Z2808⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3178,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1043,Z1736,(R (R (R u48 Z2461 48) u64 64) u176 176)⟩,⟨⟨Z562,Z3413,Z562,Z562⟩,(R (R Z1214 u72 72) u96 96),Z1886,Z2641⟩,⟨⟨(R u71 Z721 71),Z3820,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1370,(R (R Z2061 u72 72) u112 112),(R Z2748 u125 125)⟩,⟨⟨Z907,Z4088,Z907,Z907⟩,Z1526,(R (R Z2302 u61 61) u173 173),Z2830⟩⟩,⟨⟨⟨Z425,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z425,Z425⟩,(R u6 Z1076 6),(R u107 Z1780 107),(R u121 Z2525 121)⟩,⟨⟨Z609,Z3491,Z609,Z609⟩,(R u121 Z1255 121),(R u6 Z1921 6),Z2657⟩,⟨⟨(R u1 Z795 1),Z4026,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1409,(R (R Z2143 u58 58) u170 170),Z2766⟩,⟨⟨Z939,Z4109,Z939,Z939⟩,Z1572,Z2334,Z2849⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2893,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z984,Z4152,Z984,Z984⟩,(R u65 Z1670 65),(R Z2377 u112 112)⟩,⟨⟨(R Z469 u66 66),(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z469 u66 66),(R Z469 u66 66)⟩,(R u7 Z1126 7),Z1834,Z2577⟩,⟨⟨(R u6 Z647 6),Z3613,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1301,(R u7 Z1974 7),Z2692⟩,⟨⟨Z849,(R (R Z4050 u32 32) u96 96),Z849,Z849⟩,Z1459,(R u107 (R Z2218 u105 105) 107),Z2793⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1013,(R Z1715 u2 2),Z2422⟩,⟨⟨(R Z521 u67 67),Z3373,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1163,Z1852,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 Z688 7),Z3699,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1347 u59 59) u155 155),(R u48 Z2013 48),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z886,Z4071,Z886,Z886⟩,Z1490,(R u107 Z2258 107),Z2812⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3198,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1053 u69 69),(R Z1744 u66 66),(R u57 Z2496 57)⟩,⟨⟨Z575,Z3424,Z575,Z575⟩,(R u57 Z1223 57),Z1895,Z2645⟩,⟨⟨(R u71 Z729 71),Z3854,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1374,(R u57 Z2074 57),Z2753⟩,⟨⟨(R Z919 u3 3),(R (R Z4093 u32 32) u96 96),(R Z919 u3 3),(R Z919 u3 3)⟩,(R Z1531 u96 96),Z2317,Z2835⟩⟩,⟨⟨⟨Z434,Z3244,Z434,Z434⟩,(R u70 Z1091 70),(R u107 Z1789 107),(R u121 Z2532 121)⟩,⟨⟨Z616,Z3505,Z616,Z616⟩,(R u121 Z1261 121),(R u70 Z1935 70),(R u60 Z2661 60)⟩,⟨⟨(R u1 Z804 1),Z4031,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1426 u96 96) u124 124),Z2161,Z2771⟩,⟨⟨(R Z948 u67 67),Z4116,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1578,Z2339,Z2855⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2903,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z990,Z4157,Z990,Z990⟩,(R u65 Z1682 65),Z2382⟩,⟨⟨Z486,Z3319,Z486,Z486⟩,(R Z1132 u151 151),Z1838,Z2586⟩,⟨⟨(R u70 Z661 70),Z3639,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1309,(R u71 Z1988 71),(R Z2698 u124 124)⟩,⟨⟨Z860,Z4056,Z860,Z860⟩,Z1466,Z2223,Z2800⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1028 u5 5),Z1721,(R Z2432 u112 112)⟩,⟨⟨Z538,Z3380,Z538,Z538⟩,(R (R Z1187 u8 8) u32 32),Z1866,Z2627⟩,⟨⟨(R u7 Z697 7),Z3757,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1355,Z2023,Z2732⟩,⟨⟨(R Z895 u66 66),Z4076,(R Z895 u66 66),(R Z895 u66 66)⟩,(R Z1502 u32 32),Z2277,Z2817⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z3206 u122 122) u125 125),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u6 Z1060 6),Z1752,(R u57 Z2503 57)⟩,⟨⟨Z579,Z3443,Z579,Z579⟩,(R u57 Z1231 57),(R Z1904 u69 69),(R u60 Z2649 60)⟩,⟨⟨Z739,Z4016,Z739,Z739⟩,(R u60 Z1384 60),Z2117,Z2757⟩,⟨⟨Z925,(R (R Z4098 u32 32) u96 96),Z925,Z925⟩,Z1546,(R Z2326 u125 125),Z2839⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3254,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u70 Z1099 70),Z1801,Z2548⟩,⟨⟨Z625,Z3524,Z625,Z625⟩,Z1275,(R u70 Z1944 70),(R u60 Z2665 60)⟩,⟨⟨(R u65 Z821 65),(R (R Z4035 u32 32) u96 96),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1431,(R (R Z2167 u105 105) u122 122),Z2780⟩,⟨⟨Z952,Z4121,Z952,Z952⟩,(R Z1583 u96 96),(R u48 Z2343 48),Z2859⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2907,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z997,Z4163,Z997,Z997⟩,Z1695,(R u48 Z2390 48)⟩,⟨⟨(R u107 Z504 107),Z3325,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u71 Z1146 71),Z1843,(R Z2592 u122 122)⟩,⟨⟨(R u70 Z670 70),Z3645,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1319 u122 122),(R u71 Z1997 71),Z2704⟩,⟨⟨Z872,Z4061,Z872,Z872⟩,(R Z1477 u125 125),(R u60 Z2237 60),Z2804⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u121 (R u107 Z3039 107) 121),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1035,Z1727,(R (R (R u48 Z2456 48) u64 64) u176 176)⟩,⟨⟨(R Z553 u140 140),Z3386,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1196,Z1879,Z2636⟩,⟨⟨(R u7 Z706 7),Z3813,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1362,Z2040,Z2739⟩,⟨⟨Z900,Z4083,Z900,Z900⟩,Z1514,(R (R Z2297 u61 61) u173 173),Z2821⟩⟩,⟨⟨⟨(R u65 Z411 65),(R Z3210 u122 122),(R u65 Z411 65),(R u65 Z411 65)⟩,(R u6 Z1069 6),(R u107 Z1774 107),(R u121 Z2516 121)⟩,⟨⟨Z599,Z3470,Z599,Z599⟩,(R u121 Z1246 121),(R u6 Z1914 6),Z2653⟩,⟨⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z4020,(R (R (R Z789 u72 72) u96 96) u112 112),(R (R (R Z789 u72 72) u96 96) u112 112)⟩,(R u60 Z1391 60),Z2135,Z2761⟩,⟨⟨Z931,Z4104,Z931,Z931⟩,Z1552,(R u48 Z2330 48),Z2844⟩⟩,⟨⟨⟨Z453,(R Z3258 u125 125),Z453,Z453⟩,Z1105,(R Z1825 u164 164),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R Z631 u69 69),Z3547,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1286,(R u70 Z1950 70),Z2676⟩,⟨⟨(R u65 Z830 65),Z4041,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1449 u157 157),(R u107 Z2203 107),Z2784⟩,⟨⟨(R Z973 u148 148),Z4135,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1640,Z2360,(R (R Z2880 u64 64) u184 184)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437859 ok2437859)
