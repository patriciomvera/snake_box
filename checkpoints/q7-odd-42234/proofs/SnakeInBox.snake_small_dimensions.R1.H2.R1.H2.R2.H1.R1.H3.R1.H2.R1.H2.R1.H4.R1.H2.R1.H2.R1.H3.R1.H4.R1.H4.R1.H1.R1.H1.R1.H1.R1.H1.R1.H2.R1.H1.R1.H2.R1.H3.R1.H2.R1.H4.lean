import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2474028 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1089608) (lf 155655) (lf 155655)) (lf 26940786663461) (lf 125908377247941) (lf 130307900350637)) (node (node (lf 1695903) (lf 15704662122) (lf 1695903) (lf 1695903)) (lf 16040468655) (lf 14765695124) (lf 1925307)) (node (node (lf 101715631349911) (lf 131954281152576) (lf 101715631349911) (lf 101715631349911)) (lf 8120705081) (lf 139103322218701) (lf 3227925)) (node (lf 8191210140627843104918) (lf 139101174472885) (lf 13208364209366475784230) (lf 3391835))) (node (node (node (lf 873787397950718084) (lf 16912449541) (lf 873787397950718084) (lf 873787397950718084)) (lf 58827831894059) (lf 1053955576194228418) (lf 7449960551)) (node (node (lf 5570207763) (lf 126454038577176) (lf 5570207763) (lf 5570207763)) (lf 132503030849705) (lf 8120967241) (lf 1153060608667254972)) (node (node (lf 120407194837147) (lf 128657088397396) (lf 120407194837147) (lf 120407194837147)) (lf 136901614280873) (lf 12913153249393756454942) (lf 3195173)) (node (lf 8265006124671624773776) (lf 532543) (lf 6912811049) (lf 3457387))) (node (node (node (lf 684626317392527492) (lf 15033171975) (lf 684626317392527492) (lf 684626317392527492)) (lf 7315234859) (lf 7449862223) (lf 7584211053)) (node (node (lf 86321931657363) (lf 136350717116456) (lf 86321931657363) (lf 86321931657363)) (lf 417811) (lf 12765570287955625000986) (lf 141303419248833)) (node (node (lf 6241361941) (lf 138553498501216) (lf 6241361941) (lf 6241361941)) (lf 11584834534455803985946) (lf 123710025113761) (lf 3309873)) (node (lf 55528894275619) (lf 11806208975238779568176) (lf 59930565173291) (lf 3252619))) (node (node (node (lf 918828892453732484) (lf 12483436602) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906349229) (lf 1080978823360118928) (lf 1153054011731607728)) (node (node (lf 10256524826167014998022) (lf 116560715481146) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 103366442524820) (lf 68725987057749) (lf 3547567)) (node (lf 6375612447) (lf 35738221977629) (lf 7181459523) (lf 3350935)) (node (lf 8412526040113556504708) (lf 1597507) (lf 59930565189709) (lf 3506559)))) (node (node (node (node (lf 548883) (lf 14630821978) (lf 548883) (lf 548883)) (lf 89462576903014139050622984) (lf 43435608825923) (lf 139104396091597)) (node (node (lf 139273) (lf 16644186232) (lf 139273) (lf 139273)) (lf 12819226791) (lf 14966907031) (lf 208915598770268)) (node (node (lf 828750302635278484) (lf 14630469704) (lf 828750302635278484) (lf 828750302635278484)) (lf 35737953542185) (lf 9298167940976811344076) (lf 3211543)) (node (lf 35736342732825) (lf 139100905971869) (lf 130857387475110) (lf 3318163))) (node (node (node (lf 565253) (lf 10201653272) (lf 565253) (lf 565253)) (lf 102816082665643) (lf 7315628109) (lf 7449927727)) (node (node (lf 5570256915) (lf 138548666662936) (lf 5570256915) (lf 5570256915)) (lf 132504104607917) (lf 1549291054011318296) (lf 210014103650366)) (node (node (lf 102815008776339) (lf 123159932829786) (lf 102815008776339) (lf 102815008776339)) (lf 136902151184537) (lf 14967070927) (lf 3211559)) (node (lf 6644080675) (lf 4228341807) (lf 8121000009) (lf 3309935))) (node (node (node (lf 630801) (lf 16107044871) (lf 630801) (lf 630801)) (lf 7315234853) (lf 16040730831) (lf 141303419363565)) (node (node (lf 117108525670547) (lf 12080185396) (lf 117108525670547) (lf 117108525670547)) (lf 33538930286613) (lf 14967087323) (lf 1157563658807279808)) (node (node (lf 14832345243) (lf 136354743648356) (lf 14832345243) (lf 14832345243)) (lf 855787295844155546) (lf 1153045214564942032) (lf 3473717)) (node (lf 88255274378863047984037892) (lf 106115691421857) (lf 13355938164705535475786) (lf 3375485))) (node (node (node (lf 253959) (lf 1187912) (lf 253959) (lf 253959)) (lf 3288719399) (lf 5704933395) (lf 203416228479026)) (node (node (lf 10671546515) (lf 126456320278586) (lf 10671546515) (lf 10671546515)) (lf 1396149973103820838) (lf 68725718556701) (lf 3244301)) (node (lf 6375596055) (lf 68723570810925) (lf 7315693605) (lf 3522881)) (node (lf 6912548903) (lf 97322144410151951708749891) (lf 68727060930661) (lf 1089553)))) (node (node (node (node (lf 1335429) (lf 15301910628) (lf 1335429) (lf 1335429)) (lf 6789194545579406164104) (lf 1035941177349128326) (lf 9298240007368015970476)) (node (node (lf 1187977) (lf 98966247473176) (lf 1187977) (lf 1187977)) (lf 1450033) (lf 1622166) (lf 1711436585126035516)) (node (node (lf 1269787) (lf 15704342600) (lf 1269787) (lf 1269787)) (lf 66524279119913) (lf 9298154428528259072156) (lf 3244315)) (node (lf 106113677910173) (lf 9298023808194401632412) (lf 8121016421) (lf 3424613))) (node (node (node (lf 1613957) (lf 12482723847) (lf 1613957) (lf 1613957)) (lf 129204361715875) (lf 15906480331) (lf 132507192090799)) (node (node (lf 84672462880915) (lf 11274879016) (lf 84672462880915) (lf 84672462880915)) (lf 8855301943827497320592) (lf 52233044189211) (lf 141304224751841)) (node (node (lf 1286173) (lf 131956025983066) (lf 1286173) (lf 1286173)) (lf 1116998273120764056) (lf 6510338141) (lf 3162411)) (node (lf 6644129827) (lf 106115691405487) (lf 8121098281) (lf 3457393))) (node (node (node (lf 9887797121271134814212) (lf 16912539772) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11611234469) (lf 14966972615) (lf 141303419363505)) (node (node (lf 117110136316053) (lf 125356405981236) (lf 117110136316053) (lf 117110136316053)) (lf 11363446580124630417428) (lf 53332555817037) (lf 3195139)) (node (node (lf 12684861589) (lf 136354877866086) (lf 12684861589) (lf 12684861589)) (lf 35738222026781) (lf 1153045214564843680) (lf 3424567)) (node (lf 125905692565667) (lf 141300197728417) (lf 15906726059) (lf 3473789))) (node (node (node (lf 647215) (lf 14630920282) (lf 647215) (lf 647215)) (lf 4228243499) (lf 1744981) (lf 17181909176)) (node (node (lf 1677910037) (lf 138550948364346) (lf 1677910037) (lf 1677910037)) (lf 1396149972701069334) (lf 139103322218715) (lf 3162383)) (node (lf 12819112095) (lf 106115557187741) (lf 15839568036) (lf 3375437)) (node (lf 96218610196643) (lf 111063963566275) (lf 68726792429613) (lf 11274616837)))) (node (node (node (node (lf 1597575) (lf 16107044869) (lf 1597575) (lf 1597575)) (lf 828759099802173576) (lf 58829979639883) (lf 7584211051)) (node (node (lf 1204243) (lf 116558433779736) (lf 1204243) (lf 1204243)) (lf 62126769446953) (lf 6510256153) (lf 16980484317)) (node (node (lf 10404224882845128286226) (lf 119860995244116) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115288703145) (lf 6510338127) (lf 3244321)) (node (lf 106113677893785) (lf 4362592315) (lf 7584145481) (lf 3539303))) (node (node (node (lf 1122439) (lf 14227767303) (lf 1122439) (lf 1122439)) (lf 1053944579064422562) (lf 14832738501) (lf 131407411994799)) (node (node (lf 29139004497941) (lf 125355600674856) (lf 29139004497941) (lf 29139004497941)) (lf 3557187619) (lf 52232909905995) (lf 141304224555201)) (node (node (lf 6241361947) (lf 126458870415456) (lf 6241361947) (lf 6241361947)) (lf 33539064422427) (lf 123710025212113) (lf 3309867)) (node (lf 11476983971) (lf 105565935485086) (lf 61030211084387) (lf 3391859))) (node (node (node (lf 1286277) (lf 11275477032) (lf 1286277) (lf 1286277)) (lf 12685025453) (lf 62128917192777) (lf 1153054011731837136)) (node (node (lf 7822230220957683957892) (lf 136351522422836) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103916265447573) (lf 68725718605909) (lf 3293443)) (node (node (lf 1302559) (lf 138554169589866) (lf 1302559) (lf 1302559)) (lf 68723570860085) (lf 6778806339) (lf 3391803)) (node (lf 125906229469349) (lf 9445602264933595545760) (lf 68727060930667) (lf 3383707))) (node (node (node (lf 1695889) (lf 15302008932) (lf 1695889) (lf 1695889)) (lf 7449600047) (lf 6241820693) (lf 2072811)) (node (node (lf 3825410069) (lf 123158187999296) (lf 3825410069) (lf 3825410069)) (lf 3825639449) (lf 121510733455517) (lf 3293455)) (node (lf 14966579355) (lf 139100906021037) (lf 1892455) (lf 3375445)) (node (lf 783718705347707014) (lf 55531042054213) (lf 132507057873101) (lf 12483338298))))) (node (node (node (node (node (lf 286727) (lf 14227767301) (lf 286727) (lf 286727)) (lf 3288670247) (lf 954875284410613892) (lf 139104396091621)) (node (node (lf 1695919) (lf 16107044881) (lf 1695919) (lf 1695919)) (lf 11745452199) (lf 14295793812) (lf 1794235)) (node (node (lf 88520954912905) (lf 136352327729216) (lf 88520954912905) (lf 88520954912905)) (lf 3825541145) (lf 139103322218653) (lf 3277077)) (node (lf 1318945) (lf 139101174472877) (lf 131407143297191) (lf 3440987))) (node (node (node (lf 1089541) (lf 16912523388) (lf 1089541) (lf 1089541)) (lf 58827831861283) (lf 1053962173398221003) (lf 7449960527)) (node (node (lf 1812127763) (lf 128653061865496) (lf 1812127763) (lf 1812127763)) (lf 132504104607919) (lf 6510157849) (lf 25636487262)) (node (node (lf 102814874558611) (lf 131955623329876) (lf 102814874558611) (lf 102814874558611)) (lf 136901614280857) (lf 15101321435) (lf 3227941)) (node (lf 1335331) (lf 4362592303) (lf 8121098341) (lf 3309933))) (node (node (node (lf 756683911430455428) (lf 15301640199) (lf 756683911430455428) (lf 756683911430455428)) (lf 3288703013) (lf 14027448523) (lf 62129856946225)) (node (node (lf 99516071190675) (lf 138549740404776) (lf 99516071190675) (lf 99516071190675)) (lf 3959840803) (lf 12765570287955624935450) (lf 1157563659344281824)) (node (node (lf 10805813403) (lf 126459138850916) (lf 10805813403) (lf 10805813403)) (lf 11584825526706189451290) (lf 141302345490593) (lf 3375413)) (node (lf 29140078370853) (lf 11806208975238779568160) (lf 59930564976683) (lf 3449251))) (node (node (node (lf 253969) (lf 12885426193) (lf 253969) (lf 253969)) (lf 8707709976289488486564) (lf 1080987069898653840) (lf 1153054011597390000)) (node (node (lf 87421443301523) (lf 119859250413626) (lf 87421443301523) (lf 87421443301523)) (lf 101167217803412) (lf 68725987057741) (lf 3383707)) (node (lf 2080595991) (lf 68723839311925) (lf 7181459491) (lf 3375425)) (node (lf 1368103) (lf 5033730115) (lf 59930565189677) (lf 3539327)))) (node (node (node (node (lf 548899) (lf 15033171973) (lf 548899) (lf 548899)) (lf 97318121824421) (lf 13893165251) (lf 139104396091565)) (node (node (lf 270353) (lf 16912449553) (lf 270353) (lf 270353)) (lf 16040452263) (lf 1818822) (lf 208915598770236)) (node (node (lf 828746454143238280) (lf 15033172040) (lf 828746454143238280) (lf 828746454143238280)) (lf 35737953542169) (lf 8265136760400524181660) (lf 3227927)) (node (lf 53330676293661) (lf 7084401006900703232156) (lf 15503769766) (lf 3342687))) (node (node (node (lf 1122437) (lf 11274616839) (lf 1122437) (lf 1122437)) (lf 102815948431523) (lf 100344827939109294114947140) (lf 110620845065368920025317422)) (node (node (lf 10134659219) (lf 98967321215016) (lf 10134659219) (lf 10134659219)) (lf 132504104607913) (lf 1794139) (lf 210014103650366)) (node (node (lf 120409073901723) (lf 125358956118106) (lf 120409073901723) (lf 120409073901723)) (lf 136901614182553) (lf 14967070879) (lf 3227943)) (node (lf 2886000675) (lf 4228341791) (lf 8120999977) (lf 3342703))) (node (node (node (lf 368669) (lf 16643981319) (lf 368669) (lf 368669)) (lf 7315365933) (lf 13893198023) (lf 132507192107217)) (node (node (lf 117110136283283) (lf 116560312827956) (lf 117110136283283) (lf 117110136283283)) (lf 31339638464533) (lf 999920078253801626) (lf 1157561459784024256)) (node (node (lf 10805813397) (lf 138553766936676) (lf 10805813397) (lf 10805813397)) (lf 1548349) (lf 1013431976714698912) (lf 3522869)) (node (lf 95119098552483) (lf 106115691389089) (lf 13355938164705535475754) (lf 3391869))) (node (node (node (lf 647175) (lf 14227767313) (lf 647175) (lf 647175)) (lf 4228259887) (lf 6107586627) (lf 2039929)) (node (node (lf 711652314142883974) (lf 128655343566906) (lf 711652314142883974) (lf 711652314142883974)) (lf 1396149973103820822) (lf 105180088500219139439820828) (lf 3260685)) (node (lf 6375858207) (lf 68723570810909) (lf 13134568224772871192612) (lf 3547567)) (node (lf 6912532515) (lf 13356277955) (lf 68727060930637) (lf 1187973)))) (node (node (node (node (lf 1597573) (lf 15435874309) (lf 1597573) (lf 1597573)) (lf 828759099802173604) (lf 598085) (lf 9298226494919463764140)) (node (node (lf 1319057) (lf 102264782405656) (lf 1319057) (lf 1319057)) (lf 26941189365801) (lf 14899789974) (lf 17249050861)) (node (node (lf 50031738724379) (lf 16107044936) (lf 50031738724379) (lf 50031738724379)) (lf 66524279119897) (lf 9298167940976408625308) (lf 3277083)) (node (lf 106113677910169) (lf 9298010295745849426076) (lf 6913040457) (lf 3457381))) (node (node (node (lf 188423) (lf 12885426183) (lf 188423) (lf 188423)) (lf 129205167022243) (lf 14027432133) (lf 132507192058063)) (node (node (lf 1220629) (lf 116559507521576) (lf 1220629) (lf 1220629)) (lf 8855301943827363070096) (lf 51133398278219) (lf 141304224751809)) (node (node (lf 2214830107) (lf 136354072559706) (lf 2214830107) (lf 2214830107)) (lf 1116994424494424216) (lf 53332690051105) (lf 3195179)) (node (lf 87650737709102135901454371) (lf 106115691405471) (lf 7583899689) (lf 3482023))) (node (node (node (lf 1286289) (lf 10200743953) (lf 1286289) (lf 1286289)) (lf 12684992683) (lf 16040714439) (lf 132507191877809)) (node (node (lf 117110136348821) (lf 126455917625396) (lf 117110136348821) (lf 117110136348821)) (lf 11363464594523139899412) (lf 68725987057755) (lf 3219847)) (node (node (lf 14832345237) (lf 138553901154406) (lf 14832345237) (lf 14832345237)) (lf 68723839311931) (lf 1153045214430625952) (lf 3473719)) (node (lf 125906229436579) (lf 141300197695649) (lf 1071986469458493610) (lf 3506557))) (node (node (node (lf 9961593105864873607174) (lf 15033171985) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468971) (lf 6241820755) (lf 17181909176)) (node (node (lf 2214797335) (lf 12885491776) (lf 2214797335) (lf 2214797335)) (lf 1515577) (lf 123709890977949) (lf 3211535)) (node (lf 14966595743) (lf 139101174472891) (lf 15369535652) (lf 3227987)) (node (lf 127004935774371) (lf 1613893) (lf 110016382146554406048989228) (lf 12080021509)))) (node (node (node (node (lf 1335443) (lf 16107217008) (lf 1335443) (lf 1335443)) (lf 828759099802157192) (lf 58829979607107) (lf 7584211047)) (node (node (lf 1543675923) (lf 119856968712216) (lf 1543675923) (lf 1543675923)) (lf 91882494582086001678942224) (lf 8120868937) (lf 16980484285)) (node (node (lf 10404368998033204142098) (lf 123159530176596) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288703129) (lf 6510338079) (lf 3277089)) (node (lf 123708011454621) (lf 35738356244511) (lf 7584145449) (lf 3359083))) (node (node (node (lf 1237127) (lf 14228185172) (lf 1237127) (lf 1237127)) (lf 1417261) (lf 15906480325) (lf 1080995317913600174)) (node (node (lf 46732801155093) (lf 126455112319016) (lf 46732801155093) (lf 46732801155093)) (lf 3557187603) (lf 52232909905947) (lf 141303956250849)) (node (node (lf 2214830101) (lf 128657893703776) (lf 2214830101) (lf 2214830101)) (lf 32439015923739) (lf 141302345490653) (lf 3522861)) (node (lf 93469629776035) (lf 105015844126878) (lf 61030211084363) (lf 3424627))) (node (node (node (lf 1417373) (lf 12080021521) (lf 1417373) (lf 1417373)) (lf 15906250925) (lf 132506252353743) (lf 1153054011731837104)) (node (node (lf 1237015) (lf 138550545711156) (lf 1237015) (lf 1237015)) (lf 101716973625493) (lf 51133398294557) (lf 3350935)) (node (node (lf 2214846491) (lf 136355548954736) (lf 2214846491) (lf 2214846491)) (lf 68723570860077) (lf 6778806307) (lf 3440955)) (node (lf 125906229502117) (lf 9445602264933595480224) (lf 62129722712141) (lf 3408255))) (node (node (node (lf 1302663) (lf 15435874321) (lf 1302663) (lf 1302663)) (lf 11879702699) (lf 12544200348022960848916) (lf 2072795)) (node (node (lf 88520954929301) (lf 125357211287616) (lf 88520954929301) (lf 88520954929301)) (lf 8120639541) (lf 123709890928845) (lf 3326223)) (node (lf 12819095703) (lf 139100906021021) (lf 6913024039) (lf 3424597)) (node (lf 1035923583082487942) (lf 117111747289283) (lf 132507057873069) (lf 12885426181))))) (node (node (node (node (node (lf 548871) (lf 14228168788) (lf 548871) (lf 548871)) (lf 3825541159) (lf 1026932878448541828) (lf 132507057823949)) (node (node (lf 927837191354318982) (lf 16107315312) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226795) (lf 120960574849172) (lf 138554170359994)) (node (node (lf 101715631349909) (lf 138551351017536) (lf 101715631349909) (lf 101715631349909)) (lf 8120639529) (lf 139103053717709) (lf 3293461)) (node (lf 35736342749209) (lf 139101174472861) (lf 15973802182) (lf 3490139))) (node (node (node (lf 172037) (lf 1187975) (lf 172037) (lf 172037)) (lf 10994520702001000833058) (lf 1679437) (lf 7449960495)) (node (node (lf 5570224147) (lf 131951596797976) (lf 5570224147) (lf 5570224147)) (lf 106114751766697) (lf 8120967193) (lf 25636487230)) (node (node (lf 120407060603027) (lf 136353669906516) (lf 120407060603027) (lf 120407060603027)) (lf 106115288604825) (lf 15101321423) (lf 3309861)) (node (lf 2617548835) (lf 4362592287) (lf 7584129097) (lf 3342701))) (node (node (node (lf 237585) (lf 15435874311) (lf 237585) (lf 237585)) (lf 7315267629) (lf 14027448519) (lf 7584210993)) (node (node (lf 117108257235091) (lf 102266661453876) (lf 117108257235091) (lf 117108257235091)) (lf 3959840787) (lf 12765561280206010400794) (lf 1157563659344281792)) (node (node (lf 10537361557) (lf 128658162139236) (lf 10537361557) (lf 10537361557)) (lf 11584834533905444192282) (lf 141302345474257) (lf 3391797)) (node (lf 55528894308389) (lf 11806208975238511067168) (lf 61030076801067) (lf 3187075))) (node (node (node (lf 385041) (lf 12886089792) (lf 385041) (lf 385041)) (lf 1433647) (lf 6107603027) (lf 811059)) (node (node (lf 10268893331) (lf 123157785346106) (lf 10268893331) (lf 10268893331)) (lf 103366241058964) (lf 68725987057693) (lf 3178765)) (node (lf 4228112411) (lf 68723839311917) (lf 1876069) (lf 3408193)) (node (lf 2751782947) (lf 5570650179) (lf 68726792478797) (lf 1089543)))) (node (node (node (node (lf 9518817198302440767492) (lf 15033475168) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716168335525) (lf 15503777987) (lf 139104127590605)) (node (node (lf 401425) (lf 16912621692) (lf 401425) (lf 401425)) (lf 16040583343) (lf 14899789974) (lf 208915598639164)) (node (node (lf 828750302635278472) (lf 15301640264) (lf 828750302635278472) (lf 828750302635278472)) (lf 66524816023605) (lf 9298167940976811344028) (lf 3162395)) (node (lf 53330676293657) (lf 9298023808194401697964) (lf 130857387475110) (lf 3514795))) (node (node (node (lf 1220741) (lf 12080021511) (lf 1220741) (lf 1220741)) (lf 129204227498147) (lf 14027432139) (lf 132507192090855)) (node (node (lf 10403094675) (lf 102265856147496) (lf 10403094675) (lf 10403094675)) (lf 7084346957107568115856) (lf 52233044189267) (lf 210014103650366)) (node (node (lf 837756402579759250) (lf 126458467762266) (lf 837756402579759250) (lf 837756402579759250)) (lf 864792845361676440) (lf 1008928926708908190) (lf 3309863)) (node (lf 3422871587) (lf 516143) (lf 6778593321) (lf 3375473))) (node (node (node (lf 630813) (lf 16644104312) (lf 630813) (lf 630813)) (lf 90673421238059478307651620) (lf 14966972619) (lf 132507192107185)) (node (node (lf 99516339658901) (lf 119858847760436) (lf 99516339658901) (lf 99516339658901)) (lf 11363464596172608782372) (lf 1810525) (lf 3162371)) (node (node (lf 12684894365) (lf 128658296356966) (lf 12684894365) (lf 12684894365)) (lf 35738222026805) (lf 1153045214564941984) (lf 3359031)) (node (lf 99517145063587) (lf 141300197744825) (lf 13355929156955920744490) (lf 3416479))) (node (node (node (lf 385055) (lf 14228267092) (lf 385055) (lf 385055)) (lf 7449485359) (lf 6107586579) (lf 991289)) (node (node (lf 1253401) (lf 131953878499386) (lf 1253401) (lf 1253401)) (lf 1396146674166186006) (lf 123709890978005) (lf 3293453)) (node (lf 10805829787) (lf 106115557187765) (lf 130307497435301) (lf 3424579)) (node (lf 6912598055) (lf 13624713411) (lf 68727060930605) (lf 10200743941)))) (node (node (node (node (lf 1204359) (lf 15704342533) (lf 1204359) (lf 1204359)) (lf 792726454291169416) (lf 1663051) (lf 1957999)) (node (node (lf 1450129) (lf 105563317338136) (lf 1450129) (lf 1450129)) (lf 35737416622121) (lf 6510256201) (lf 17249050845)) (node (node (lf 50031738740763) (lf 16643981384) (lf 50031738740763) (lf 50031738740763)) (lf 35737953443865) (lf 1826911) (lf 3178785)) (node (lf 123705863954585) (lf 9298023808193998979228) (lf 6913040425) (lf 3424615))) (node (node (node (lf 319495) (lf 589831) (lf 319495) (lf 319495)) (lf 837765199746654370) (lf 14832771277) (lf 132507192058031)) (node (node (lf 29138736029715) (lf 119858042454056) (lf 29138736029715) (lf 29138736029715)) (lf 434227) (lf 51133398278171) (lf 141304224686305)) (node (node (lf 1946378261) (lf 138553095848026) (lf 1946378261) (lf 1946378261)) (lf 1116998273120665752) (lf 6510338081) (lf 3244331)) (node (lf 11208532131) (lf 105565935583406) (lf 8120770601) (lf 3539313))) (node (node (node (lf 1417361) (lf 10201735192) (lf 1417361) (lf 1417361)) (lf 15906218155) (lf 16040845519) (lf 141303419347153)) (node (node (lf 6641530511650192507012) (lf 128654940913716) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11363464596172608667668) (lf 53332555816989) (lf 3227907)) (node (node (lf 14832607389) (lf 131957099724906) (lf 14832607389) (lf 14832607389)) (lf 33539064504365) (lf 6913040483) (lf 3522871)) (node (lf 99517413531813) (lf 7121298999747529801888) (lf 1941613) (lf 3539325))) (node (node (node (lf 1302673) (lf 15033573472) (lf 1302673) (lf 1302673)) (lf 4228243495) (lf 5704933397) (lf 2039992)) (node (node (lf 3825410071) (lf 116561118134336) (lf 3825410071) (lf 3825410071)) (lf 4362543157) (lf 121510733455565) (lf 3244303)) (node (lf 10671579287) (lf 103916399665325) (lf 129757741613220) (lf 3277139)) (node (lf 127005338443943) (lf 55530236715075) (lf 110016824881924623227781164) (lf 12080685108)))) (node (node (node (node (lf 1597587) (lf 16643981317) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 12175328513094859710530) (lf 7584211023)) (node (node (lf 1812111379) (lf 123155503644696) (lf 1812111379) (lf 1812111379)) (lf 106114751783085) (lf 5704851481) (lf 16980353213)) (node (node (lf 87421711769747) (lf 125358553464916) (lf 87421711769747) (lf 87421711769747)) (lf 136902151184565) (lf 6376087631) (lf 3424547)) (node (lf 123708011454617) (lf 4362592315) (lf 8121016393) (lf 3391851))) (node (node (node (lf 1368199) (lf 14630469639) (lf 1368199) (lf 1368199)) (lf 3288703019) (lf 15906611405) (lf 1076488969238724782)) (node (node (lf 46732801187861) (lf 128654135607336) (lf 46732801187861) (lf 46732801187861)) (lf 483379) (lf 50033349713947) (lf 141303956250817)) (node (node (lf 4093911069) (lf 131956428636256) (lf 4093911069) (lf 4093911069)) (lf 11584834534455804051498) (lf 123710025212065) (lf 3178801)) (node (lf 1351717) (lf 1581121) (lf 61030211084331) (lf 3473779))) (node (node (node (lf 1679517) (lf 12080783412) (lf 1679517) (lf 1679517)) (lf 12684992677) (lf 132506252353741) (lf 1085498367919390896)) (node (node (lf 1677910035) (lf 105565599039546) (lf 1677910035) (lf 1677910035)) (lf 103915996881045) (lf 68725718605901) (lf 3449251)) (node (node (lf 2214846487) (lf 138554572243056) (lf 2214846487) (lf 2214846487)) (lf 68723570860061) (lf 7181492323) (lf 3506491)) (node (lf 6641602578041397330052) (lf 9445602264933327044768) (lf 62129722712109) (lf 3441023))) (node (node (node (lf 1695879) (lf 15436226662) (lf 1695879) (lf 1695879)) (lf 11879702695) (lf 121510330671253) (lf 2072763)) (node (node (lf 84122774184073) (lf 126456722931776) (lf 84122774184073) (lf 84122774184073)) (lf 4362543145) (lf 139103322218709) (lf 3178773)) (node (lf 14966579351) (lf 106115557138605) (lf 7449927719) (lf 3178841)) (node (lf 1035923583015338118) (lf 125907840311491) (lf 139104127639781) (lf 12885991488))))) (node (node (node (node (node (lf 286739) (lf 14630469637) (lf 286739) (lf 286739)) (lf 3288670245) (lf 1630279) (lf 132507057823917)) (node (node (lf 1187857) (lf 16643981329) (lf 1187857) (lf 1187857)) (lf 16040452267) (lf 120960574849172) (lf 2072701)) (node (node (lf 720660063086346376) (lf 14227767368) (lf 720660063086346376) (lf 720660063086346376)) (lf 8120639513) (lf 139103053717661) (lf 3162391)) (node (lf 53330676293663) (lf 139100905971885) (lf 15973802150) (lf 3277149))) (node (node (node (lf 303109) (lf 10200743943) (lf 303109) (lf 303109)) (lf 10994736874783114616866) (lf 7315497029) (lf 7449927759)) (node (node (lf 3422773267) (lf 136349643374616) (lf 3422773267) (lf 3422773267)) (lf 132503030833321) (lf 8120770585) (lf 25636356158)) (node (node (lf 120409073885339) (lf 138552693194836) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184553) (lf 15101321375) (lf 3162407)) (node (lf 2885984291) (lf 516155) (lf 7584129065) (lf 3285391))) (node (node (node (lf 368657) (lf 15704342535) (lf 368657) (lf 368657)) (lf 4094009381) (lf 14966989007) (lf 13577312605488510795824)) (node (node (lf 99516339626131) (lf 105565196386356) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 12765570287405265141786) (lf 1157563659344150720)) (node (node (lf 12684861595) (lf 131956697071716) (lf 12684861595) (lf 12684861595)) (lf 12550758555) (lf 123709890896033) (lf 3424565)) (node (lf 55528894341157) (lf 11806208974138999439392) (lf 58830516477995) (lf 3219847))) (node (node (node (lf 647185) (lf 589841) (lf 647185) (lf 647185)) (lf 3288719403) (lf 5704933443) (lf 679987)) (node (node (lf 10671562903) (lf 125356808634426) (lf 10671562903) (lf 10671562903)) (lf 846777897163456660) (lf 68725718556749) (lf 3195149)) (node (lf 6375596059) (lf 68723839311901) (lf 59930162520101) (lf 3440961)) (node (lf 3154452519) (lf 6644392003) (lf 68726792478765) (lf 1187845)))) (node (node (node (node (lf 1204357) (lf 15301640197) (lf 1204357) (lf 1204357)) (lf 101716705222823) (lf 15503843527) (lf 139104127590573)) (node (node (lf 663569) (lf 92369177608216) (lf 663569) (lf 663569)) (lf 8781505959783715651750) (lf 1818774) (lf 1711436585126035516)) (node (node (lf 828750302635262088) (lf 15435874376) (lf 828750302635262088) (lf 828750302635262088)) (lf 31339638497305) (lf 9298167940976811278492) (lf 3195163)) (node (lf 87046200935750735069642768) (lf 9298023808194401697948) (lf 7584145509) (lf 3375461))) (node (node (node (lf 1351813) (lf 12080701492) (lf 1351813) (lf 1351813)) (lf 102816082649251) (lf 13758980293) (lf 132507192090831)) (node (node (lf 10403111059) (lf 105564391079976) (lf 10403111059) (lf 10403111059)) (lf 8855234388183685070992) (lf 52233044189259) (lf 141304224751857)) (node (node (lf 981871590655615122) (lf 128657491050586) (lf 981871590655615122) (lf 981871590655615122)) (lf 1116998273120764072) (lf 1843297) (lf 3408169)) (node (lf 6644097059) (lf 516127) (lf 8121098313) (lf 3408241))) (node (node (node (lf 630829) (lf 16912449543) (lf 630829) (lf 630829)) (lf 11879686315) (lf 16040714443) (lf 141303419363537)) (node (node (lf 117108525703317) (lf 123157382692916) (lf 117108525703317) (lf 117108525703317)) (lf 11363464596172608782356) (lf 53332555817045) (lf 3187075)) (node (node (lf 14832378013) (lf 131956831289446) (lf 14832378013) (lf 14832378013)) (lf 35738222026797) (lf 9445746397716005126304) (lf 3408183)) (node (lf 125905424130211) (lf 106115557105825) (lf 13355938164155175485482) (lf 3441021))) (node (node (node (lf 647199) (lf 14630469649) (lf 647199) (lf 647199)) (lf 3154468903) (lf 12470404363979179180050) (lf 2097401)) (node (node (lf 18143619768341) (lf 136351925076026) (lf 18143619768341) (lf 18143619768341)) (lf 1396149973103722518) (lf 123709890977997) (lf 3326221)) (node (lf 10805829783) (lf 106115557187757) (lf 15839568068) (lf 3342667)) (node (lf 88859811084653856798556166) (lf 13624729795) (lf 68726792429645) (lf 10201636888)))) (node (node (node (node (lf 1335431) (lf 15704563818) (lf 1335431) (lf 1335431)) (lf 828755251310133384) (lf 58829979623499) (lf 62129856929895)) (node (node (lf 1712273) (lf 10201137176) (lf 1712273) (lf 1712273)) (lf 62126769446957) (lf 8120967253) (lf 17249050813)) (node (node (lf 50031738707987) (lf 16912449608) (lf 50031738707987) (lf 50031738707987)) (lf 66524816023593) (lf 6510338139) (lf 3211553)) (node (lf 123708011454623) (lf 1564735) (lf 8121098343) (lf 3457383))) (node (node (node (lf 581639) (lf 1105992) (lf 581639) (lf 581639)) (lf 1053937981860438178) (lf 15906513101) (lf 131407411994831)) (node (node (lf 46732801122323) (lf 123156577386536) (lf 46732801122323) (lf 46732801122323)) (lf 3959857203) (lf 51133398212635) (lf 141304224686273)) (node (node (lf 4093878299) (lf 125359358771296) (lf 4093878299) (lf 4093878299)) (lf 1531963) (lf 6510321697) (lf 3260715)) (node (lf 11476967587) (lf 105565935583390) (lf 1925227) (lf 3359091))) (node (node (node (lf 1679505) (lf 11274616849) (lf 1679505) (lf 1679505)) (lf 11879686309) (lf 62127843418185) (lf 141303419347121)) (node (node (lf 7822122132367603810436) (lf 131953475846196) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103916265447589) (lf 51133398294605) (lf 3260675)) (node (node (lf 8117414157133615939732) (lf 136355146301546) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064504349) (lf 7181475939) (lf 3359035)) (node (lf 125905692598437) (lf 9445602264933595545776) (lf 62129722712165) (lf 3359103))) (node (node (node (lf 1433745) (lf 15301640209) (lf 1433745) (lf 1433745)) (lf 7449468967) (lf 51132995624981) (lf 17181909176)) (node (node (lf 2214797333) (lf 119859653066816) (lf 2214797333) (lf 2214797333)) (lf 3825639465) (lf 139103053766869) (lf 3260687)) (node (lf 12819095707) (lf 103916399665309) (lf 129757741613220) (lf 3342675)) (node (lf 127005338427555) (lf 46734412161093) (lf 132507057873125) (lf 12482723845)))) (node (node (node (node (lf 1597603) (lf 16644087928) (lf 1597603) (lf 1597603)) (lf 58827831877675) (lf 981897982156300482) (lf 7584210991)) (node (node (lf 3422724115) (lf 125354526933016) (lf 3422724115) (lf 3422724115)) (lf 106114751783081) (lf 8120868889) (lf 141304224653533)) (node (node (lf 102815008792731) (lf 126458065109076) (lf 102815008792731) (lf 102815008792731)) (lf 101716973658265) (lf 6376087583) (lf 3178789)) (node (lf 7084274890716363292816) (lf 4362592287) (lf 8121016361) (lf 3441003))) (node (node (node (lf 1630343) (lf 14630838362) (lf 1630343) (lf 1630343)) (lf 3020251173) (lf 1695823) (lf 1974385)) (node (node (lf 83418980732527781374738436) (lf 131952670539816) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 417827) (lf 12765570287955625001034) (lf 141303956119745)) (node (node (lf 6241394717) (lf 136354475212896) (lf 6241394717) (lf 6241394717)) (lf 11584834534455804051482) (lf 141302345490641) (lf 3211569)) (node (lf 29139809902627) (lf 35738221944865) (lf 59930565173323) (lf 3539315))) (node (node (node (lf 1679533) (lf 12482723857) (lf 1679533) (lf 1679533)) (lf 15906218149) (lf 1008921229322190992) (lf 9445818464107209818288)) (node (node (lf 2080579607) (lf 12482838586) (lf 2080579607) (lf 2080579607)) (lf 103366442524836) (lf 68725718605853) (lf 3482023)) (node (node (lf 4228128799) (lf 138555109113976) (lf 4228128799) (lf 4228128799)) (lf 35738221977645) (lf 6913024067) (lf 3522875)) (node (lf 8412490009117514285188) (lf 9445602263833815416992) (lf 68726792478821) (lf 3473791))) (node (node (node (lf 1433759) (lf 15704342545) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 14765695172) (lf 1925339)) (node (node (lf 101715094462613) (lf 128655746220096) (lf 101715094462613) (lf 101715094462613)) (lf 4362543129) (lf 123709890928797) (lf 3195157)) (node (lf 14966841503) (lf 106115557138589) (lf 61029808365607) (lf 3359067)) (node (lf 1384489) (lf 125908377182403) (lf 130307900350669) (lf 589829))))))
set_option maxRecDepth 524288 in
private def p2474028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x266e33486a313361eea51ac6950ea3132404b809300a6015c28785510ea228d45338888946b21e435d8a3494cf1d445334a6f83e6161a514ca6f10c11d4654c805300ae143c288888d0992133454d8889111a123c4348751145221723a8c48f01b6025c0498551153e1f3c3e1875114fa2a0c44286c110ca0e845184a9f944a1b8c43288610d822a7c4424a2981b622344448a290b6a2162514c095012207642b8821b042a17540f186890f9e29645144a9d894e215254dc0970126154435d86bf091e21944428a9b10c22a7454fca8914dd2a7606d88850fda1f243ec87d70f9e1f0c3a883a105de1a940f186150c36161c43e4a9b81b60e744e587cf0f921f0c3ec87510fae1a9430a861b10fa161c33a81e305e60bba54cc8691532222454d887509fa126c4364a9b894222223d8c7b30f612a6634a866e952f13f453a4a958c06025c04a86af0cc52a4e0ec857295230e7435246f58dea01ca547c6150cbd2a361d382bd0d4e296c1754a8b80ea209406880cb01d52a262ec8688950f036c1754a71812602441918a7a94c317542b846e386b21a32264c4c914c2223428a84cd0cde222404b8095150e1b8c3eb86a30d4e18541d388610cc229c44424a87812e02543e486890baa198c542c885150716bc4344a8180ea209407f80ab01d529fe3ea874b0599132603c80750a76132429647ad8fae1f643d64a7d8126024417982fb060e217442a8a7b81a2043a53cc7f30d1929de34487f30d4529d643a84a110d129ce43a84a310d129c65258a6f8d022202530ca6100f201d427b84fd0a5929b615a82cc94d7036c2484a69865e034419a4a6594ca21d2533ca3310f12986530887510da299624a886894c702ec1684a618a762954337888894bf0e844fe8a5d85d2296e3ee8a598f861d4252bc49d10d11e563e1879494ab21b4529c49b10d12946059847a949f16d44344a4d936a0baa525c6190d4528d651a888494930c843384a47873a26ca3b4c7e307861b863708768948b0e841744a43857a0baa520c39905d528fe2708688947b1ad43504a3b831a0e741e14a398d5e19c251bc5df0d1528d62d2886893bf0ba44ef8750946716a44344a2985e60bbc17683a1056a28a2368c7c70da125ee4bd807294630ad41754a2f8642086a516c0b9059d28ae1a683c29453217418c8864944f0c34372c2b7069a0b32367c6e500a11b3636786cc944b0d8c3464a2381760b3a3d4c0730c561be43c487a88d53087c11184c1097e044c08b841b082e25da1c7c39d0d510e361c7805b0719288634687c90dc61f5c4b949ed88ba27b24d4c3851351287e21b84330add287631a81f70b0d286e2d98914940b103c50241218242132a50cc4390805285e00f840d0b0a162c31a81f89423284450b88b10b4e243250bc5b30b4a22e250ac6350cc128465088946942715cc4084a11922616b445f4a0f941e243c2d688ba941f164c2ca88b0941b19ec505c51712651e6e0b7817b07b512e634887c90dc61e6c3db85c9097219a2504c5250a91260e31a8982940f18543554a058c661612501c3a10d492806179867293f71a243f9c9a50f9103d640e80f50fdb0bcc33a40f5903a19d407a87ed13f61fcc06d8027004a0ca43fd82b505a21d0c37187d713ff123c28a89fd87421a9a4fdc0f50fda27e6191867493ef07642b849f583b227ce2fb857093e30c644e749ad863226b24f7c36d05bd1bee18c82ab07a91b6e03986db0df527961ac833e93b30fac20849d7856a0b4207ac0f513ad2716302806081eb03d44f287fa8c4f189c35140f58cde03d406d83a1138927464b4868c938b27143f982b5004e0094247851513a127164d387f113b2202c35d89c5103127b6302866293c318244f0496992d21d1a4f5c289010927a628e86230d59279e3a2876493cb1ffc25189bd10151d163e6874493c7148c24749e18c1601824efc99b0d49275e4eb881c93bb18842c0474d8e9a1f643b149db8e7a1c363e2870c93b3128c3ff49d7894e1ffa4eac6a708821a924e9c07302361bcc387c7c70e1d2746168899193221d0a4e7c2ab07b92736200806093970d4c34649c98cd21d0c3ec87b687f70fec23f49c78c1e01824e2c5b30ffd270e193867093831c3c3e38708937f1f343e549bd8d7e19ba4ddc9a50e8526e6293848e936f0c7433849b592ea1d0a4d9c5170d4d26c628a848e935f123c28a86a6935b0aac1ef49ab8c2a161a3a5c6e10e9526a61c18060934f0c8433a49a58fb21f5a4d1c4d30d1926861ce83c08e571f04395499f867a1d5e3718756933b009c01282d093371f0c3ee4999863a265e35e8670932b157433449938dc61f5c35249918dc61f5c353498f8d7619ba4c6c7130e6f1e9c39b498b856e0d64166498986fa018236ec2b50fae1f7437186dd0e861d8c3a882cf078603bc17549878ae615c421d860700c126162b985710876100a4b6c45312d9260e31980849303155c2ef85c892ff1f643cd496d851a02123cbc7b30f2d07b60f581ed0f2725b400646df8dbe1e4a4bec1e905d125ee379897980a21b4e36986e68d9b1b340064977801a014436687c50dc925d63ec874c92e70e9c35249718bd225be1b1868a92db01cc36887c70de525ae379807292d31b743e7496781a2120a4b2c91f0b2e248a4b1c0d301a2018442a82ff10c9258617d8301118d) (ReplayFast.packedGroup 6 0x1dda3b0c8090ee909ee3f58760810b09ec4b24039805600e2020c02b0081006600c8084802f005c0424015802a0212010c83b00411e2642880208f0b21340104781906e00823bfc82f00411dde41480208eeb20fc0104761904a008203dc07b004100fe01f8020807b00f4010407d80fa008201dc03b004101463b0805080e71e24039400d8f120032382c7890e091bae3d386ea8db31e9c36c46d78f4e1b5a377c7c10ddd1b563e086d48e471f04391470b8f821c2a380c7c10e011cce3e387328e431f1c39046ff8f8e1bfa398c7c50e611c9e3e287268e0f1f14383473b8f861cea1f4c7c307d106ce3e181b28ee71f3455247718f9a1e023acc7cd0eb11c763ec871c8ed71f643bf424d8ed609323afc76b0ebd1db63c687848cd31efc334473b8f7619a238ec7b70cd11be63de866888df1dd423746f78eee11ba377c77308dd10ae3b8842a87d31db41f4424d8e7609320d9c71d036501ce37c80728dd71bdc03940518dde0142374c6e900a11b663758050801b1b6400646d78dae003236ac6d500192aae2cb859d12251b7617c86dc942f006450b41ed806a07b251ac0191469258e016896293bb15744ee40e18066038214dc08d0535063e045818e817f009405f41c9804e07220f7c03503dd259604a896493df0c644f74a19812e2aaa4ecc03f13b110460188a18808700fc20840398072010a231c09708c5117e04b845e88c3025c23040d5805a035206bc02d01ad036601680d8855f025415742ad812a0ab2159c0950565067e049819e808300e4020496d807e25b2075c03b01d507ee01e81fa83f300f40fc44038062100a158c0950561068604981a083fb00f40fe4405806210120f0c02f03c1077e01781de83bb00bc0ee4a55805a2b0a4c1c42f14a9259612782b08de7063418583c2879b017c1ca43cb95aa20ec43683b1076602141e683cb0de60aac4c1866108b6241c48d89c309422492379c9230de625924cac40f0b19259657689248f5b1eb435247b98f9a1ee44ca43cb92ca247c1e68ad5107621b41d883b3010a2af448d845b1386249457d83cb0a4a154257dc83b10da2b541d883b3010a0aac57d886d100a164422489c512392bee1b8819b07bd2af657d8327064a2af44924afb95f62b9a57ec19907bd2bee1e68670959b115422386608893196c2248662957b129444c49658de6259449246f393860f361e686c115fa246a1e6cad5079a2bec49286f3107621b41d883b3010a0e5c58089ef159a232c15a8abd081e2c0a55ec40f15792c0e2c581e313bd2c064918afb124a2bfe2d1891c95fb2bec57346f395f62494379896495f72b54579c3cd0ce92b564838ad50556248c2d78aeb12492b5e1f5858a95ab241c575892515aa2bcc4838afb123e2bac49285af124621b441d898315ae0f740b9816f091d2bee2cc859d124624943d9c327132d1e863d987a095f314542a54af7875a1a9257ac5310d452bce436880515ae241c579891f138624942d785a912462474155865b0cc227141b883db033628145554af390da20142cc859d0b26248c492891d0556196c19389c506e20f5a56bcaeb124a241c2d78ad6959b0bcc17d8acc95e30b343a3c7c30e8d2bbe0eb85708f3b1f343ce4ae59132129c48346f38d821b9e572891a84f32b8c31180730de61f1c37382790bce17940284aed8b5e241a575c3270ce92ba622e854e8bf717e42fd806095cf2494572c4a1120d1bc6378807295af248c3608ad695c71394570c36b0d1909e6345868906d60da4271805084ef09e413b82e895bf0ebc56ec51b0d4d2b561928ad495b702e41b582ce95b305041674ad78942246a376c0510f121bb256ac4a711312b4e2ec868a95a3134c48c4acf8cb610dc3304acd93de232a565c51709a62b2652587f315111cfe0cd83da8da31b4400646d380a21b4c39f4ac784d609a41744ac581660b3a561c0ad028a0362560c4d30d112afe3f9868a957b18542c24abb8a2e188435149ef83b227ba55cc4a3120d271630389c4956f0af41d3833e876f05ec0bf848e876b0edc03f83b4934322dc49e88e50532268255ac5070a0a0182559c5010a060182558c05d00be0e2a557c8eb06a623fa4c2c985155b00c42b94aab886e117a554c2fd154f0af41cc82e8954b1ee43344aa3839e15c24f5c03d13d52a86016803109052a6e12c838a94cb15542ab894c8de31f143784a5587da1082514c2b705991e462ef86888ef71f0c3bd45138f861e42285c50b0a2613dc43684f114c928861d08a988a2713342858a5511122234264848f01b6144c42e867f0d062204430835914420e9c30c8a99110a21943e5c6bd0cdd144e285851309da21d452a8889099229c442a87cb074e1f5e34188608f97123c06d888d0f962664432818d05fe1a0c4308353057a0f0c3a682ea8f97221454d86a50fae1f643b1867505e60c74190886510b2063414c83c48a27132452a88890a16223404b809300a6015c26685130aa21aec35f888510ca0e8454d86a50fb61f343e58a89139628a254fc68110c12a6e44286190cfe220254cc2b5144a0bd454b4a5594aa142c2768a74952f1f3c541ca5905d51d563b5875494fb0e9c1754a35803a103407584928ea30c941ea450b8992025c049805300ae1d4428585110d2a15423a8ca3511122a5c3a84a35946a19ba533c0db091d)) (q (ReplayFast.packedGroup 6 0x1f3c3e487470eae2694167833f067a1a9405a8b5c979b146428d82b706b21b8c34584e3133e25e4376896b0f462f3435287dd0fb61d1c3ac8bb5067d2f3615b83590c4a09cc30f833d0be61d6c3a387ba933f0adc4cf4bcb81660b4a5e4c62112a12f1e2e08226978b10b422f4bc38166120441c4bc1890224925dfc887177b12844334bbb94520f9c5dcc1bf12ed2ede1ff847e976b0adc1f382cf0db20274389811a88df001c005846e88eb09341d384750cde2d0a5d9c2b706b209cc19e875b0ebe1d1c3ea8a290f761a2c0de8a61126d2ec615b8359175e27543ee87db0e8e26fc3ac8b7f07ce1b8c19f84e717561c343674baf856e0d6437586f10e262ebc371868b09ce13a4367899f87ce09044cf8742975f0adc3e787c90e8e1d5c5d5833e975b19fc49d4475856e0d6427086e30f921d5c4d2833f067a1a94353851b092a22c43e784ab06b20bdc1398747056e28a41f382cf175606fc23a87130e761cdc2e2822696d7146428d8b6b09c21b8c3e7874709560d6424b884b110e25ac38782f717570adc5bf82cf016e046a5d4c8d50c32235a5d3c44908bd2cfe2ad85590da109361268b3f0cf625023c5c34d073a0adc3a18757134a0cfc19e86a50d4e059c13984410a431b6c3c58520974b24f430c893a97471264454446788ce11a43684b2383d22c8c3524ba1837208d25cfc745173b1d3c3ed82eb16ca1a9a5c2c34d17092e6e24b849512291c2e17582770e1603825ccc7110e261b5439b8b979712089a29ac53507852e5630d88fc9727046c4c682269723126444a481b902217f430188170c32206a5c7c8ff0c3224025c6c0e105d52e2e0b182ea9713119c5c3c5610e752e1605d86f31707279c1674187869a061c1e14b81892a22c25bfc2b706ae02f41674b3f849a19bc33d8b3e96fb05cc1ed4b7b8032005401e4b79859e04d419f4b778e1e1ccc113834316eb027408d4b5b856e0e741a68b5a96e71f743a382cf16e302cc2404b1d8fc61b843ed87590fba1d1c15b839d069a2c725b4c4a3122d2d7613989d296b70b3c19f83c10de60f0c04e8133052a02fc38086f49637027458d483b86aa0cfa126c83b049a233c46584951191093641d824d0cde24fc48d8b2d8936242a589c62d0b090d563af87e2849b20ec5b4835504990f9e15b8b2c86ab125c5b485b5120d09365ae824d16b620da149c61b12e509363ed87710fba0adc3378925103a212c443893308ca133c28b873b098212fc0898117022a2c4c1f387db0ee21f8c3548563082e10642df86d10d9a1b3c4b5835503860a4c1264b6f88ce11a43664b6d892a23ca55ccab911312da64598b6916d7125c4604b69916a22cc267846516d222bc33983290932223a5b4c51710561fc415b839d069a1a9c3ee87db0fc6296439d87590ee21b8419f833d097e1bcc08b811503620f9c36887090ce6038417982ea96cf1d3c3ed8837074e0bac5b2c51514cd2d8e5a5877316c311b436a4b5f922e2d5e25188a8907720ec5ab88b90cde23042d488b096af20ec5ab4b5d8cde257a5adc51716b319bc4994b5796ae19bc4a485ad122921ee43d884512f52d5e2d58b558b6a243241dc66f10762d0a5a9c571168a23e25a8c61912e520ee41d866f0a2e2d3e4998b4d894224225a5c561169311ac3b94b47869a0b3a5a2c1bd144d20ee337883b168722dc5a0c93f0b6a242a41dc66f10762cfe4af8b3d8942245a41dc83b11b22c9625088c8907720ec592859f15852cce2cf859d11612c9659288c0907720ec1ce834d0d4e1f743f187470dc22ccc1868a270782081c5614b33869a230459983090c062cee5148b39837a15c241dcb39167622244608915120620ec2d9895a96771284561886911e616c441d891296732544250890e907720ec3018a050ade2cd4200866313520aa455a86a0966f15cc2b7825f03b92cd650f845e9667230458f895a96630a641e04b2f86222b0a596c35503860b32595c4a3111d2ca61d38b04964f1b843f14b25906e0e9c17b81e91647296c5824b21874e25f258fc29906120f0258ec2cf067e1bcc1e18133013a056c58dc11b017e1c04388499b8aba18844cd4b198cf2255258bc3ff07e12c56222845e962719e44ab4b11822e25da438c8710032005400b8760961f0adc3b94b0d865219ca385c70b0de92c2e3b987da93230e744c887a6862f2c2c18b830d11552c2e4578311118d2c2618282fb11551e9e1a687a6960f283449f4b05857a0ba2581c48307d61242580c93f09a624ca57dc39906a60f02576c0d306fe0b8256ac307060a223a561c8b7094222c255ec83711bd2ab603c80750a592a96143828b0375259641b88ee90a300fc01d8490907f20dc41f484d8c2e172241fc9fd11b91f663ec89550bbe251a41dc02f155920de1d386a6905f2394414c8df0946224a412c8e9057a208e1d3833c9013202441184a1094e2272411c90b094a225a404c93f114e128c48a4039812200e23f5c2fd05fe223a3ecc5d90bd225123e6c8c111de23643e089488f8f24dc269892a8f8b1f0c287847e8f87120c0a9847e8f830d642f487bb0f7f25a434547bd807e00f42c64789836e1e223ddc1c513151ede202847e8f4f0adc18481c505991e361cc82fd07811e2612881dc80432014010478590461e223c0c81f0f091dfe40087808eef1fd43bf47758fde) (ReplayFast.packedGroup 6 0x2d0e5c088b2963b0c2c5c24ad9852a230c56c85170cf622d256cc471052a093400288c30d6622bc1ce882b0fe21a9c3ee87db0fc61d1c3708c0b15b222d415b834d073a1d6419f811702260cf417a8a5f14520b3c13781ab047e2e6a56cc47109562af617a8b1c852b00141268abd052a249c24a8916852b0adc35986af052a2b645a1839d069a0c2414c83c10ece1d943b187470eb226941678a2907ce0cfc35386a513aa04d40df81670a2e187c30c883d10de2ddc4b54ad9856e248c49888491032220c4808b5b0a2e1194267839d069a1f6c3ac8771067a1aa458c429589562b643ee87db0fc61d64370829517f62d0a14ac747056e248c424881912020e741a68309030e0f041678a29067e0cf41f38295013a06fc5cc8baa95b312ac15b8ad9169a146c5a1839d069a0c2414c86a50782187c30c87670eca1d1c3ac83e7059e28a419f833d013a04d40df8b92969b1a9c1ce8b4396da23d256cc4ab056e248c424888312020e741a683090d4e1a944ea8b9d0e8a1d645bf8ad8957b0adc2388abd169a213c41089350a2e2d0c482839d069a0c2435387dd0fb61f8c3a387590dc228a416783e7067a0cfc60583c1037e044c08b829517352d0e55e8b4d168600125a6c471000a093435986af169a2dac3ee87db0fc61d1c3708b9f17ee2fee1ce8b1f869a2c7a5fbc4710d661abc3ed87dd0e8e1f8c3708b9f0b6623ca5cfc759056e24c4424881912020e741a6830907860f041678a29067e0cf41f3818b052a02740df8b9b817e1bf439886cd1696089a5b5c24d000a1abc35982b716b62dac1ce834d06120a6435383c10a2a1d9c2478a59150d2dae12680050d660cdc47b8517107d2d6e4988a4712012d4e1ce86a6969b093400286b3169a1f8c3708c0b15cd2d3618786af0d662d3415b86a70d4a275428b851b107a21bc47b8931069a302c5fd861f0ece1bac3a38713145a0b3c05a811a969b1acc1ce8ae6957b0014238824d09560e9c33d8abd180a24145a1cb6911522cbe1948674957b222c4278471056e1a9c4ea85150a36123c06d82f705d62e745cf89750eb21d8c5ad89050d7a2af2573c4a311e52af64ae85b3122d2646240847f16ba03541f584cb00ba19fc2258420883b24945cd893e800b2644460841d05ee0012506c5f70add282e38080be800b24fc1ac82b7000a0e9c4928a0b09c21b8c3e48757134a0cfc19e86a5141a1a9a002c93f118200145ac8932932326445a14a0d84e62daa4c8cb2f1586125c573841d141a1f6c4df86e309a62642506cac3092e2b9c20e8abd0a2e26465a68005874e2de423883a700091076126841d0fba1d1c4c88941116e24fc2d585b1126e24f430186b716a52646506841d17ee257c46087dd0e8e093460386b712060d341848991145225240de8c0f8c0615c2603cc071181259626a8964981b255c2ab894898170e74604c34d0de52fde59e8bf715851d06382874097ef10743ee824d094216c42d58747122624343018571037a289c5fb4c079436256a602c3091639300e50d88c0883b10745a14bff96ba12024b2c113098110765068bff12c9002615b87450ee20b4c05f8009022e10742634965866e2592600c17901612ffe5068abd89420cdc55e4bfd8dd61c6a5aec145015a0352506cb5d141a257a5fdc2b7069a1bcc19f8bf98eb21d925fbc8f30d6e244a5aec4a1122e128428b867b12110d5e15b835695b30adc167833f067a02dc0b38b5c86af0d5c56c4bf5885225e25f9c733044d28b615b835714592e1615b8b84849b19bc1264bf186b61a2c120833c97df0eac1d4896a94fb0af453e4beb873a2f9a126c24d17d52fb619e8341058a046a5f5c8d917d32c944674be786a606341e14b41857a2e72568c85d002a006400b877688eb1384568424d88ea09345a088b7116a2d661d38b8a96832d643378b4097cb0d6415b8be3859e02cc5f0c6e317bf13342404b5988ea09341d38b8b169a2d625c5c4d30a2e1b8c3f986a69417138437187c9134a125c50586a682c7058c051811a88eb11d4255824d171622dc1d382f713a721cc4058841056e0d645ee87cf0f921d1c3ab89a5059e0cfc35286a713aa04d404e8bb302ce274a5eec2b706b21b8c3458429133e2f5c09c8141067e2f6e1678bd98e8e1d6a5ebc4eb0db21e1a5c5c475095609341d38b8b17ae0bcc584867311812f5e3f88857056e0d645bc8bd70d4e1f743ed8747137e1d6451482cf0dc60cfc19e823f034e027427186e90dda1b6439187390e26072408d8a3700da089a5ebcb791056215c15b83590a3614645ea87cf0f921d1c3ab89a5059e0cfc19e86a5013a2d725c5c2f717152efe00b878097172de43378004949b0adc1ac86e3099a2f545b986a681eb03d4526899c96f30adc1ac8b78800b12ac15b8359000a12ac15b83590dc6138c5df8bd50d4e1f743ed874714b21d644ce833f17162ed2002c7cf0f921d1c3ab89a5133a28a41f382cf067e0cf435286a7037e0274139851b02361c4438987010e6e02fc11385c50e761bbc0028bcf094a221a5eac5310dc52f3617b82b706b22f345bccae30f9e1f243a3875716f12f36435880309560adc1ac8bcd0d4e1f743ed874714b226fc3ac82eb0dc60cfc0b184e317692f3641c886b100612ac15b8bcd17a726fc5ce4bd195c625a456d4bcf8a32146c15b8359179a))) (q (q (ReplayFast.packedGroup 6 0x1bb439c822704de2c1241dc55f0e751f361ac82b70a5e212440c8883074e1a9c3ee87db137e1d64371868b17e20cf419f82f7027210a437687a30dd21d1c1ac82b70f76262c16785f3037e02742e086d516c62e245eb45338e0e09343e682f7074e2e142d88887109620741ac82b71076147428f8a830f9e1f243a38757134a262c1f3833d17ee1a940df85329507147c28e8359056e1b8c5cd84b109ba137c19f89790ebe25ac3f18bf690772e142d88887109620741ac82b7126620ec3e787c90e8e2ebc16789250166307241dcb850b62221c425881d06b20adc29786e30d162f742f584e9175e1d0c41d816702d20cfc541875a90770d6415b8bb1176a20ec5fb4baf86b20adc3ab89a5067e2fdc4ea8167175d309619e85bd0d49308e15b835908f311e41674c15894e244a3e6c70706b22e141d386a70fba1f6c3a389bf0d16175417b8337131616c40de85710f99286e3af87d49383045c08980be8e0f093450d89c1118622fc38386b1056e19e445e8619074e1a943ee8a5916ca28041754b8d833a1532511c30b14451c1e4de88af069a0e7415b86a70fb61d6419f87e30dc21f7452c87470a5e0bd416783c3016604d404e815b17a222cc05d818f0e2a1c1c5c649c194360adc1268c15137a3064427888b12ba24141ce834d061227023bbc39d0eed30864c98762983f0fac2024c1d89da120260aca1b049a305460c895d1796241260dc54d0aa6111c2304c198d6219ba5e5c3091795305e24e88f4982b286c4de824c982716cc4874a1b9436230445f85af11613046253888e980f149c2928b7a938327043bb4a1b94362e12602c90d093624725fec911093624825fbc3a90c3e1a924e3c60d138d286e2d88a1a97e7052c2a94bd5868a171c26344c989922f525efc02d0062201427e84868993024c04b84c90aa52f6e24d892297ab024c04b855097a313f42404bcf8c321a925e6c4c7097e045c08984d712ed2f2e1ce8777164e1a9a5d5c4a711e52e164ad8b318b6a244a4e0c7670eca1d8c3a38759134a0f9c514833f13820cf23bbc34d16610a563d3892a849b093400288ab119e2e1414a8bab0d7a231c1ce87770a2a145c4668bcd139626fc5e54bcd899a13844658481091e122c4c880ff0ce92f2e17e8b408eef1af4463839d06a6233c45586a70fb61f8c4df86e113961a2c26684e10baa232c4648bb3112211fc24080c5019e21743fa85ad11a215c41ff84010eee07440304bc78a6e0f0a5d9c31517d52eae00289d2973f036c1784b9b86b62e662f6868a9727179c3454b85800a093446d82950d5e274e4e988d696b70b1419f49d3915616cc46449a1862a06341e24295800a236446784a105291e2e1f6842f08090a5600288c88013026c0704005856e093400282951082202c43988b7134225041ac80090d7a23e41ce830913a6246c5ad86a713aa1a945d98b850f161f3c3e487d50e8e1d5c3708b7f067e0f0c0b38b6b97fa063a3c5c87306120d6442086e30d1613642ea878b0f4e262c59c893696b70c241ac82b70fba1f6c3f18747137e1d643708b7f0dc60cfc1e184d909ce056c5da49d386120e741ac847116b614544e9848f157a036c54c4b5b86120e741ac82b716b61a9a004c295049a00144d08941116e21cc40588410d9224f41d3800912362dac35389d50d4a187c5c28b2f11392e161ac82b7061e2c6c3a1874b0eae1f5419f86e302ce13645d74b6b92360d643ed89bf0dc61a2c26c85d9175a24a25a1c1b1178d002617b800908e20d6415b89d3157a2f4c3714abd856e13342588481067e02cc5ed476f8e8e0b3a004c47106b221cc40582b70d4e1f743ed8747137e1d64371868b17e20cfc19e85d50bd617642f4813917ae1ba43768051126e12d438087390ede1cec0d8822700e215c40de898b061e00224d0c8b710e6210415b83370d661abc47c893d073a0d3418489a10ece1d943b187470eb226941f38a29067e0cf435389c193aa1a940df816704e614ce4b5861917e50a564e08b4313820a541ac8005056e09341d38b8b16d622fc35e88af157a1a9c28a848f01b60bd41758a9912ea14cc3b183c2957b1af4457847115792dae5c588b516d61a9430c8b798cfe22f25b6c9bf0e9d2dae3f8885706b20adc3ee87db0e8e26fc3ac86e315c61a2c19f833d17e2133427185d90bd21ba436c86ed0e461c4c39c8b6b0236001c04e81c905a52dae03682270902069c5e549c1852a27041d382b716d6138437189bf05ee2e725b5cb8b179a24624b4c9690dc52c6e1878a2295b325a41674a4d892a20d24e0c29506b20adc23889c115b2145c28d83a716d60bdc5bc8a4d0f9e1f243a38757059e2c6c19f4b6b861e293415b830f17a2145c1ac87cf0faa1d1c3708b8117ce218c4198bce95b30e9c35387db137e2db24e0c005052a09345b5851b0a2e0d6415b8ad9074e0bdc5ea8b790f9e1f243a38a590eae0b3c175833f013a03844e081629703009401382d295b3146c28b86bd06b20adc1878bd115b20e9c5ea87cf0f921d1c3ab82cf13160f9c19f833d016a06fc08d87130e6e2694352861f0c32089a5bbc4a3106926462478481015626425b5c29506b220dc3ee87db0e8e26fc37184cd16d52db617b8a4c96d70adc24080b305ee0b3a5adc7dd0fb61d1c4df8be2969b02cc5ef4ad98946244a14ac29515b2) (ReplayFast.packedGroup 6 0x9d613f82b0835b1a2c017c9bf0ec900b60cb854a802709d40094021835a0694166401384d20f02008c09b12ed003e0098011001e00845098780804300843fa802d00260044007802f0eea0b8a121c4d90d190166357866e80630d7c166802b84860f02011c4e10dc5008601088010fde00c401180e700b200ac01681071852123a011c00f0022004c011878500421ff41d08031101a01640d088010fde0ad417a802d0056041c06d82eb14b21f7435385170cf61d82011c02100461ff20c1c723039100c601087fd001e004400980310f0a008e1b188010fde0ad417a87e90fca00b401583a100460bac06d810703060f0c3b387630e8e269416786a513aa30fc04d870a80470d8c3f487e500461d3c52c89bf0e8a1d9c3ee896f144a0b3451583c30d4e1a944ea8249085204fc136816112f500c60078013002200c4291876117be119428a80210ffa0e8415a82f50fd21f94011867d0cf21fe440b834d173a1d143ac877116961dcc514833d0ac608fc2e38bcc806300843fe83a117be003c0098011056a0bd433e86790cf6123c3fc88170ec2036c23282eb184629642ab87dd0d4a00c4017881098871cac0f74bb986c60e8415a82f50fba1f8c56ec74714b21b8416682e9040228ae1b183c08387070c5dc481f85ea0e64515477f8d4e275429040218022003c00980211426207c009800f00221dfc24a849d101a2b743f74c418c461bc261fc3af05d605a43534c3d813a046261dc36917312de61d780df05d5284e0098011001e1dfc018802f0b52284a56ec329005a00ac5bc41878736061a40dc3ab15b904f61e2813d07812046408881b0ae930e60fa829f051d30de0e3835f059930d61d682770d492a8628a883e80432a8401048058b0a162c31a81f88eeb0c8c3ba88019542201424e8800986715642ad86cc98630cac33947bf8f7e0b3a617c2990f1930b635f89b68217043c085816f034130ae38e87c8985305cc0d04c278c0217fc0304c2581a20b821c4c38707120182611c39905d62f963b9874e97bb09bc0d58224952f0e8415a8a9712dd2f2e1b38189078d2eee33282cc976b05cc0cf45f186d217c43454bb18ab60ae43b94baf82ea03aa5cbc0b505760b3a4e6c481090605544e6498995da26225c3c4fd0a912e1600b801900752de60ce810e957b14743134a83893a2452504c62d0b0d267e253890c932726fc3a28be48f9b116c5044777892211444ec470788a62762299c4010add11e628e86a287cf11742a941b1893623ca0d4c465098101ce05580d480df0934383806b117e0e9c415885706b20adc03781a9118206c43538bf70d4a275430c88bd07ce1f3c3e487470eae0cf419f816700e61ce43e087ed131506c61ac87db137e1b8c34584d90bb22de445a41a980de20ac42b8359056e06a40d887cf0f921d1c3ab89a5067a0cfc5fb89d50eed06c641587f110ae0d6415b86e31736139c274897903621d1c584847883631d6c3ee833f17ee27540b3896a835301bc3f8885706b20adc35387dd0fb61d1c4df87590dc62e6c19e84e709d21bb4392853280df20ac3f8885706b20adc29781a9118206c403787db17ee1a944ea8619117a0f9c3e787c90e8e1d5c19e833f02ce1bac03987030e721f044c582d305e6027409a80bf0ce60c2c35f88ae8f83069c11f822687cf20ac3f88857150619fc45a41b18fe2215c1ac82b70d4e1f743ed8747137e1d64371868b17360cf419f81390bd617a45eb86d90dda12d438187250e7606c40e4898b05a603e44e041a990561fc442b8359056e14bc0d486a717ee1a944ea83e70f9e1f243a38757067a0cfc3bbc1670dea1c8c299cb090b460b340d3823f03910f9e1ac86410d1506a61ac82b70fba1f6c3a389bf0eb21b8c3458b9b067a0cfc2f585e902721b643768bd70e061c9425a873b0362072416682d30626270207ac1a9039101ae383824d0a661f344cf83a700d501c64c987c880d70bdc035406f86b20adc4df87590dc61a2c5cd8a83067e17ac09c8bd680d71ddc3e080f506b20adc03583e70f8203d4038874300dd01c637184e91736139c376873906b21a2c2ec84d9056e1d5c4d28baf067a2fdc001822680df1f0461186e280d701bc03580710a3a2ec23e0c0f50eee2af207ac66b056e03d23bbc7c106b221dc33786bf10c61ddc3b387650e8e26fc4c5868b037a298255ec359056e14bc5c28abd07cf1f3c3e4874714b21d5c4d2898b07ce0cf419f8bf70d4a06fc0b38619044e1ce4039803305d52af61ac86e317ba2a0c55e8838970b14744ea87f317b92d8e35f8b0c933f1f341d38883103221245b182f706b20adc4cf87cf0f921d1c3ab89a513160b3c1f3833d067e1a944ea81bf016e059c13986f500e61b5439c8b96933f0d6415b86e30d16139c274899f0dda25e43d18b850be61eec3a18757134a0cf419f86a513aa059c139896a970b0adc5c2874717120b3c05b8bba970b1d6c3ee8c2496c70bdc4918883103221241ac82b70a5e2d8c3e787c90e8e1d5c4d2898b059e0f9c19e833f0d4a27540df80b3013a059c13986f500e61b5460e87391262089c25d8b8696c7248c441881906b21b8c55e8bdc8f9b0d6415b87cd17960e9c35387dd0fb626fc3ac86e30d162e6c19e833f0bd617645c082f716c52e064de886296c71d1c15b8359131606fc09c8b8114b2)) (q (ReplayFast.packedGroup 6 0x1dc03a80790a1615c433786c90cf219ec31d852d0b0e06d443e827a80ab317c02a805714a61844630c6930cdd014e02a805718be014c5568a530c2229d6359866e80a7317c04b809500a61af4331405398be021c43a888500a62204048888d0d662c3453a40918bb20242029ca3300ae3184201809310f2317c2b88c63012621e4285805304f6074c240867506520352631c0871466015c63084030a1601d403c867f0a5a21f2630c08710ea024c43c8a3307fe1322529c09310f217542fe8a5298bf29cc4444c5780360352556c09310f217543018a529467021c43a850b08fe1322436ca3310d9294e44680918122294c4364a9f86b21efa527c0bb05f20b3a517c353185d189e1d086dd13f9080e28c862681e7034418f82e28123080c0498879012a0244527886101e6222462f88370fb626fc545885d03b228ba545c3590d152a060ec831905bd293e43480870a161a0c5568a731502222243ec4810156123a42cc32b0ce9080e42c8203149e2222101c859151621f443485b3110a317c54f81e30b0e185435187e30dc2080c102807700ea01e4337867510aa1af4191886515a20e845154a9f90b221a42d9888518be025c04a8c570c2a198435e8865153e27f262fc50b0a2a2a0624086751502123a62bc6a3153f1f7452c885910d216cc442807700ea01e4337867510aa1af4191886515a22a761d08988951716844344a73810e128443a49ab83c626aa42ac855010e29ca521c0d1090926de00d80d88f6f0e64521426b87860f1c135829a8d8b0ad417640938d8a21a4529886d0a16024c432856500a6015c3db8481136e1af42d28884950b29c453ac4a310a926de58689b701a91ede00e87b694af007406a4a5390d228ce043849510e9258e53c86a48a37146c3ebc3a50d4d024e04988590fae16ac44447d78fae024c42c80590b4e22123ebc09310b2025c04a888d12c61f5c2f485df110a2204519865c8faf258c446809310b20e8403b8075010e21d403c87e710e2169c4428a530d4a1f6c4df868b06a61f5a529c097012a185432e4963911a159402a80570c2601d403b8079010e21d42ea8962946718b42ca887c92c71f9c33f88708fcf134c4fd86d38a2e27f2362ca331111132624a886c8127024c44480f3810e29d2049c565012603cc42a832b134e315a079c5650126295c43640938a16015c23f8481080a0fac2488a810ce9021e4348a9f01e622241808a85111a2a2c430835314a621b4049809107320af40438afb0ece1d1c52c82eb01b6129c42a810701660b3c068885c810f2a2c43082bd153e0e64079888906022a1444683bd0992142c04b8093010e01dc03a87e700f2152c36285150a4620dc5ce863f10e21f744df875914b2272c5f88ac70b6a137426f86d3053503ce542888d153e2a2c43083530a16294c43680970126152c28a839d090220dc15e87dd0fc61d1c52c86e112c6318c17580f30785258e1de807700ea015403c805712c62a72545ca9f14a621b403b807500f231844448a8b05fe21545388a9d85ea2b42545c0930a16025c529886d18c222242a58515150a223454e8a9f00ee01d403c848101661a8c3ee874718be142c529886d090211fc26486bb150a015402b80cb1516124434083eb0c2209ec2028c6583a615c2631c07900ee01d4529886d10aa29c4568850b09020ad45624c61950a223454e8a9f0a16294c4368097012601dc03a80790602152c28a86a30fba1d1c2538855090202cc0688c5f95a231761b18c5b856a0b3a54ec4c90c2a1a044408619110a1aec4448c5d0a16294c4368481153a02cc529886d00ee01d403c80d118b62b4262ec097012a175432e4c5b950a223454f836306020ad43df4a9f8992219435f86c1111216bc4424a53953e219426486bf14a531661b38c4f89d21a3254fca9f14a7294c4444a9f8742024c28580970a96145435387db137e132435d88850126142c04b854b150a223403b807500f2148c54f8871189e220262bc0930122014c087810d0156036254fc0930a16025c2a58a85111a01dc03a80790a4621c426c89cb153d315630f8af698a70d4c3454a8589921ac435a8a851111314612283c0989f13645444c4d89b21a22625c02f078531260688480988f0aac32d4c4582a6104400e80d697f30e6415e878d17f20cf2611c2e305be05446114c2986ea0ddc0304c2785c60b7c2b8857302a210ec611c26100c1301e4a785af121d2f7e344868d0bd60d7436747e18eda1f825c2c43d02aa01825b0c46b16c12dee35084850ada0b9255ac1f50b0d2ace35b82ab0cc514d629a85310d1914d63ea86e10a69284e35289d502be09b44b549e180a21e942f94989856a0bd417446178c2e2352007c00f13110e260078388939b003c60349c7801e2e124e2c00f138d26a60078c26930f003c4e64977801e2dea03dc00f00f500ee007803a80fb003c03e403d801e00f201fc00f007d1ef600787bc92d3003c55a4851801e271240bc00f156517ee00785fa9023003c4f0480d801e26a2400c00f130d018600780608ffb0d2c16947f9887610123fac405090908d612882348fdf052c1ed41df85c20b9419081de8fd3003c42841ab835607ba3f2c1c105720b423c2c96913151e06325854e86bf0d7c0e382d48eeb14ac24747618c421a920b0c45b0cb1057e0af81610d4d) (ReplayFast.packedGroup 6 0x1fba699c399120134c61cc88f49a5f138449c41f183e206ea696c8d71a570bec1674d29839606ea693c1d505bd34962c78900996b24dc65a893c9a470e8446e4d2186b20d0a68fc4911a3b02ac3f44881856a220268dc635054632f268cc8df0942239268bc8f112a6256431089729a2b132c2a5816d0259344e478839d120934463108a909a1f23ac1ce88fe9a1b132c436c86d091d33b6676868d0f222aba685c8f11282241446d8c091151342643488ce9a0f341c30d86191299341e4a7862112a9341617d88d09a0705ec42e4d0191de1b8c46c4cff8946226267ec49511bd33ee279806099f3245c250894099ef24843b0891e99eb054c0aa82e499e7010c2454cb9810232e2678c8e100de232a677c35906a6231a676c8e7139623ea645c28d191533ae21c840499d330a41724ce78042004a64bc8ef12ae257c4ad8c9711b1339634684e112422b4c4914c9d856e3272671c9d909150fb621783ed0805338610082e499bf23bc46c82b7067d3376478806f11b5336e06380b099b30adc1a6833e96171574585876099af23fc3b088fc99ab1884356488d911a234a669c90d094224da661ccc316a504b6265812d0901334618f82e0999f258417a8902999b1adc32f412d815a04b2665c7d90d15332612688e111ca331e24c8892998b23ec1b188d099872c9c5d94cbf8fb232fc4a54cc1845e06ea65fc9590bae257265ec6c10cbd32ee1268874825b05140964cb981060eea65bc24d11e126464c8848a93cb0adc4f24cb391da240446b893d163a2292634cc69116d3096659891c97930c6c6124a659792255a4a2ca65128a15744a14cb58b1e24e2659c4e1126d32c62198402995f13e42404cad92a613644964cab80ba017c1c94aad8d822ab2654c1d906320b9a1f3c6c107cd329e21984390aa515fe03082010afd32962ec85c89947073c4c24ca192ce0344240843912d20e2464fc1d505cd2c460898b10993b0d645458c9b94360cfa64cc6490ae1325e1ac8ad2992b120c3e180d499270a7c1084c91881a00fa647c49f0936225a646c3630785322e13f865e991318e431b885c990f198432c825b0559321639186e8990710342078015007d31de1a98be718ee1d92640c219042e095c1584c7f80c231f6200847e988301740a584610a950abe12b82ae84df2f142404245834a09bc11f824497eb0c940ce81088e4f1894620457f819a0b82100c37f06fa0182009c36300260f041668031040209160f78727039100461d0857f0abe004209fc3630ece1f3c3ee8a2b078625bc5128245142604fc5fa4c7b8782279c1664c79860e0c0444a4bb58aa62ed42a4401186c60bd415a86a50fba1f6c3f1874714b226fc37082e905d628944b78031059e00840a08429002131de4df89a2846308c400b437b86e20dbc030437986f60de40304c51882e25ea534c2df14d20b923d4c6a513aa1ea2123c24b18a100ae123802a970b0bf415f81e51489014e0298b84984f014c613438980a60e224e6c0531399271602989c49353014c4d4498780a6261a00bc053002d005602980148033014c00c496980a625a2428c05310a1205e02988168bf7014c2fd481180a62042406c0531019200602988008083014c020496d80a625b2030c05300c1142629d850898eb014c27c84f500c131ce0a78480801f03440074c7180a601041084c6f84be0b925dfc05300322efa636c05312d21842611c05303b227dc2b9843b184531ae1d0890098d307a449c45518a9a154421a84609853014c614400f80a63094171800f072309740aa839098cf00bc6294c6389c21e423c0c6490f01317e2478c3d815603aa5e6c28b03f12f1602984fb09fe018237fc6ff0e110fbe22583ef083d2ebe0e78aa490db05d443646558a9a19542a54ba18296067a5c5c5d911a92d0e25388c895a31b0462347278e4e1c7a14bc365052e0f02556c19d0aa12a5e26284bf02ce30f254ac2a907bd2a160bf854e94e7014c32d86590552117440b880d0d4101ee074807a94e30af43b98b9c94db110c5e24a538fb625ca520c3a7057a0bc2071c0e300f528ce12688c482331a243f989fc814f029c08c4a0395221fcc62949eb83e6085a4e3c77312ef1f6c356488d8c422352444cc53110b1fcc5a94881857a231243dc2f5148121e6615868890eb23b4473858f11d121c647381c5115921b6057812c90d3231c44888c510cb0bfc5f548618b26163c489485d80a600544e3461791ae185c469485588ea246c26c89288f7b039c24745338516015e029805680d707fc0354005858e0012286c053028a0182284c50900ba1432285c465179901be163806e89930bd454b427b902621ea11ac6050a65025e31a8ab4812709045a1409185062e82043c1b7046901e60578bae80ef014c00a8019002e1ef203ac05313d5015e00b897680ab07742ba405390d20154556809310f215c40de8057111a014c432807700ea01e404887dd0e8e021c56883630129021e0438875099229cc4448a7110a9025617a8a6c812301545568095012e197430a80531406219202bc09310f2015454a8c5e80ab28cc043807500f229cc444805513b2015c446867b0a5a122a02bca7311122214436808710ea014c432807700ea01e404888810cfe1a044388861073a2e2c542885c80ab024c43c8a3310da0ffc02a8053010e)))) (q (q (q (ReplayFast.packedGroup 6 0x359655488b69a2b225445186211ac1309e0e98c2699df07641908c268c2f235c30b88d50bb2280a65dc39d19752e462ca82ff112121d612b866290c3074c4c2474d99de202c420887311f21d3446743f187e221844a58953131e163c4ae486187e22e4443086bf16c630b433b83271ad521865c8887510c2250c47d8e11140619fc3ec4861972221844a785a5121d31a615e82f518d132ee1a982b717cd2e464c783f090d3296409f474d873a2f9a2cac2f505f222521f8c3f10cea16542348595196a1d344788927120a344c4348d6d10e2236a434c3211ae51d362ca8cb51ade1d346b6832b1966163c70d474d85e60c841918b910e99165618e832719750fc6434867508d20fc44a0880b108221cc48d88e511f20e741a98595119e374c1268be7065622722cac3211a2911a617989531aca35146e28469137e0c8c4408b9c87e319d443483f111e2249c4a589051a26165446d8cb710e32c7419588a88b2b0c846b843f18cea21a42ca887109c2356c3e78a5905e6123c06d83f114fa23122cac2f306420c8c6f38b9111ce16544564b9189c22e444e587cf0faa29643708beb1552223a6f3c74d11c1331e39d813e98d304fc43dca5910f52f9e18580bb0edf1dbc09f4bb385ea2e72438c67f1c0d21a64cc899705e60c9c1948cc7128224dc47288cf116e31a43dd83a7136a2c1206bc0ad028a035a1f8c2f3095621a41f888f111ba356c1b187cf0e8e1264449832b110221c416643f190d20bcc126832b1c3615541f8486991c238841958bb2903723cc24e889488d323a44a9893911fa35144508dc5005e2f9a1f8c3a707e222a44828b1d11b50fc61d388811ab633bc3e787c90faa1d1c39d89a50eae1b84234876110361a9419e833f10d2379c31487c116fe0fc25d9c927113223d44658d5b005e302a3a6c9271a6222cc44c88f51bde1d345d94e23887a10d43314cc79c4209346634e21849a238270fc5a1117138761a686dc9967248c6358cb29c3723ec47388d1123a24dc44f839d163938665938c0a9c2f09344744d15926e165445b412d825a345270ac29918f535b66a58d6f0b1e35b2709c28903f9384630d89469c1f23c449389411152241446d8d131639383624e88a89adf35bc4764e0b94b60bba704c4951281381e49388f511c2248448e8dff0bbe280a702c01d01d5380e1d388e09c0318844884dff8c4224826fec25704ba0f6a6fdc2f711b1326e15e835318a60e6464d4df991ea231c53188949bef253c4808aa9117d26360a3806087e3263408d407d88a6113c1f8807c909b15744264df582e205ec0864df3854a0f526f8caa912a134be48f8d2f1b8937be4708d9f160937b618887ba9aeb35d44ac4c6399da351c6128d750bbe314c47a8c6311f137ae19283dc9bd333bc34549db8236276c14d4de7931634226f2c0e50075378e47c89cb11c905760ae818e8ed31da43b04de185f628c2119c233037535764ae89051aba23c26efc893112a272c4544b7d82fe2df26eec2b70e39376e30583830d4137661bd83b107b5375e24d886a9bab0d3418683c09ba7239415b88ce9ba321cc2904dcf85560c64360820107ad37362f886ce9b971b044d64dc99192126c4654dc7864a06741ef4dc591d2272c47e4bbf87620ecc5df4c4f811602341e2419f86d6313a0b6c16d0286067a572cc8f15c9370e474862111d506c60d888f49b831e843ef44e789d2139c3674dbf819a0b9a239c4730f7136f646f849b11c136ee17d88c89b730bec4654db79166126c4584db586b20adc19e4db3894e22826d8c4a7112536be68386a49b5b29644c449fb93f61a921e8c54907a2152a2bfc31b0afd2efe00a8bbe99f713bc67d4d8d876236325c9c369172536ae0ed8ce89b5313b423f4da784ba0e526d2c90306c623626d1c8ef1ac2240a6d0c49b122d367e0f488b29b3b235451288fe9b372444250893a9b33177c47d4d97807e00ec2464ab99572246a6cac8df1162243c55488f297b72f6c4894d93921e126c48f4d9188aa18ea5d1c927174625026bacd751275363e24a893c9b1b0a8c1ed46e78d4618846c24497892e1b9a687cd0f0d45362e1d088c69b131a9c6c28a4b18d52cb61d08902892f125c5964d8786020c144574d8593fa23fa6c1cd070d4536061d088fe998333040fb80169aff08ac0dd4d7d874223f26bdc36315a535e61b68bc89aef23ec2ef88fe9aeb13844904cc19982005a6b9c953129635c62ca88c29adf163c4734d6d80de23426b5c88110ea01bc46b88d3115622440f4861b060629761d38a5d12e535a64b98d678fba296453e412d88c20204223812c8f4f250c45d88fd0f4e234a6b2c91f1a5f34bc4a94d6393961f3c52c8aa8910b22144e54d6193961fcc5484d5f91e2254c4ae89051abb186c5484aa983d22aa26adc68d19de231451288dc9ab333bc69a88c49aaf18544b94d119272239468888f89aab237c1ce88f29a1f1a9c68786211a89354e248848f08a2010a6a8c3051585353e4b98d230d49350641b8d4111d535365d0854c9a9723b403788d69a9323ac03788d4815f02bc01d4b8b9716235a6a3c8f111ca13844704d4591d2350e1ce88fc9a83292c4764d3f80c2033c2404d3d819e09ba5cacb951201096612c83929a770d544b94d39867a059408d4d3786860cfc13882269a6b0d8c46e47ef82a2) (ReplayFast.packedGroup 6 0x249274dc59505d13a6617f88a69d2f076c2b84e95823634da099c15b02662daa749c59d11e53a462f285e70dd13a3e2e0833c9bd7064c6f54e8d8e8e02526cbc6070cb934c66988e8c97bf00546cb4b9b8236069c1a144e79736139c5ef41b9837207e2746c91b11ea232c60488989d170bec46b4e8982360d0a128c251046d3a1e0ec831f05bd3a162d785b111613a0e0f98e009d0339744ad89470b52244a72ece5d1cb7396c48a43f9922a0fe44a44591923e164448e4b45968a234a73fc8e5073223e272ec5a31cb939f6400839383ae01821a7c34f12f105361eb83dd06f60804130814d072539ee2708d5a9cf324e42ce890a9cef398c4878e758b52250a603caab180d04161ed810507ad31be0298c6e92c323ac4b088d89ce70bec18388909ce3075c1094e6f91aa235c56988da9cdb199c19f4e6b966a1972734ce630b3a167c2fb89f71161399e02082149ccb07442b84e638b2216744864e61863e308a12cc3d904b20f7272fcc830b0910c622589830ade35a42184e5d8b5e243272dc5a5129139661b7829d07a91d460c987509caf255c4a485df12bd35b62d48cc98b5622c20c5c18b078531ce1b18cc8834306840a58c7280af015c2998d6c9cab22043e787d50e8e1b8472a8d088f4f1e9c4744e5586c60b32729c639156939464c28b3703ba017c2014e4f91be23b42d988ac9c9b29645184e4b943a005a2a0c5411bb129e653c86a29c930e844824e4788a211542c24cc58d121a342f48cc49c8b0a0413e85869c870a0c14385869c83229424e89129c7f244c30c89108c9b193410a43cd80ba0f3271ec08301020ee24b6c44f00ea25b42c34e3b851a18ea6e0c5c91b821a9201ec03d007e162a71cc40f091538de35989c29c6b293c44e4d978032005c6cb4e33856a2342718c58b0b0a0a2c31d4e2f83ea162a716c9230c322482227c58b0a661612225c44f08961612700c58708a6162a618ce01121d302e35d8c3087e3302c291868307e138ae2ae85ca9c3f186c4ef4a0f941e243470f8942957f2afc3534d999b020e846cc4e29924e383448b425f84be0782713c29d1bb1382e3a18094886337bc2b7843100c1293e15a8a4e8b1f2284452858f113d349669288fc9bff04042a5415f82be0f0a6f7c57304be15ba664c2b505ea2b62605c683181633246058aeb1825332635e87b3161a26646644dc5863a19d26b2cdff123d25ee40a884710fe25ea697c80f108621dc4bd4cb7887a1842531c2f914c5302e34183f10a2a19ec605883f0fba1f6c52c89bf1b2a32dc6978952996f20fc3ee8a59196e125470188f511660bf46f74cb791ca359447c4aa991e22aa44824c0b934e1a0c1f885150cf6302c42c8cb7049a28cc6e288ad177220fa605ce0f1c1620fc3ed87e3137e1b846ad84e118153896331865905020ab2710ce2119fe127444e4e2199fe242a6bac5df11a93096346868b1aea177c6124e1d87420ad417a8bd29a230ad41b183a105ea2e744df87450ee6344434646e78dce35f43534e179132249c46583630db933fe67f8e11920e126444b4cff892a33fa705c91b1016210443988f91282227446783a117cf0ad45f34e0790a215ba535ca6b14f937de6fb88ec9bcf0bac53e8d229bb7239448d88f9113a233c1a68a229ba31b2433741fd864207f2605c8f51132232c60588e08c2f185c46f4c81926e24f42d2890a80af015c6404dc5849a2372609cd6f129e304c45d4d7385ea0bf44554a3185ea28c26b8c1d70aed35b6140821895b32b643464d6b966a198a6b4c05d00b618426b3c05b1abb076c4004d21856a0bd46908cc7856a0e8417a8cc69a4b349447d41fd83b2309c10d821704fa07f26a4c59b115d351e36082a30bee18c432d4d218022291268bc6611433286432d4d158fe620da688c477059d337636786e90d9a1c8c05b82cf05a60c240e4439b873633625f3c36317cd09e6312827897bf2e6c5ef4ccf8a5e0012650c31f1941004601a8010942702345094ca390823742620c153188101ae163806a98db007c6514a738d8229ca54fc2b7153d311615b8d20974f10f46364b91877a2e4258ec6b71bb523ae1638cce90f711f4622405384c2014a438c08b011a0f1a3a6c09d1a6d185e6aa890b11e6232458e889687e319ec1f84355873a2a441aa8cd888d32e9c33143f187e219bc33a848f0d760bcc06d8617064219fc6838d6911d211a4476461787e2123c06d866f0d7619d44de867f11020bcc3a6832b19ba352c6a486170bb2237426488c48e9b1d344788953120a236c68988a91c3a35723a6c8810c2e237446288ed11d6176426446179a0e351c4b9861710f61f721f8c67507e20c741938e170cde1af46a5824d08d3166c45643f18e9a0fc433f846911e2241468b8a5b1ad911a61f886750cfe123c06d874d06420c8c179887108d219d2438c8711a22237447588ad074207a470587609a23351c68a893b1ad6296c6884d1589c231a468a4d47874e359c66b4c69939600bc5f548719bce246a3a6c6750cfe1d3447889271282241446d8cb71a2621c23a6c67508d2123c06d874d065628cc1268d47144223723a6c88118d235c4472874d113935c627084991a2a224a634c8e1100621ac41c88f51196380c6344d6f9ade16842cc88be9adf244c2cd88b09adb254c6778aa99552230a6b5c93919de)) (q (ReplayFast.packedGroup 6 0x100422985850b0e103c0f981f7002a118419a852719c2065c23e854a88a72a946c8863b08a6122a03ec01f07fe01f2762c61911453b0e723844e9a2b145c68a4ec18a2e242a75ec63900293ae61d9801480fb32442c2807d1c612b962c38e010c752a0e57288a715062492542c6b9032e2a141ec4eb58c32256a759caed1cd710ec7354eb18556084a576c31915da080475a4e6b887a11fa6f1c62d00be17e432e842d0d0202442e94d7186f60ecc1ed40918122282269ac92509b224ca691c6350c660052685c6b9101a0f62326c8f30c9a16bc4804c8783c6161a072ca050916123c07280e71c963242326c8f3190e2814326848f0b6a22bc04b80150a4e33b625088f88c9b23cc6438a0516da122c2d485b511f622bc04b801501ce03a40208c9103e6073c2c3864d0ae1325602189d9003a32525f9cbf31769336e30189f683f306d40fc4caf88ca21e2651c8fb0b5223ca007cc4912ce10e40074c878b3a23f2634c8f9094223ca362c033006a1b124e7c325139d26ee4dd82cc878f190c1e3429591ee0a5445a4c1791e6305c44a485d8bd22b02127c5e50d1100fe18281e9165100661278214802f0e8417a82b50241005600b8019002a00fc42e849098cf1ddc2414c01890610e42404b699152263c5b489408a9f10cc21c854e979b20440698bd08f23345c3c88c868077039c0728e4b007528660928e450c6a28625b6c48902fa113a5afce47089e05f42484a178696090a4cccc6715f520a62c28bcd0b151f9e24084830802143a3c8c45f00be0ab234dc6750642263c01e869b133200f40ef867510521a0c1918681142e1e4444a889b0fce228a3c8ca170f222b9e25189088f231e443698ae68f231f6c4df87911683128c4884a17913e128c48647e78bbe1f9a414c67506460bcc0ef898f007a266450b84ab16be2db45a0882896db077c01e89990cfe33b25a0ca4916812d7e49b88e516da227250bc6751332292419182f303be263c50b8de311ca2d064df8b40942f285c44a889b1126145c4424a17894623cc63488de8f17088419e434f86a20d3a357c5171269077e4d384cd1802077c33a83230d5e1e2c5af4805934a1b4a3c5c4cd18021abc269803d142e120423f80cb01a61fa43c58a051c96201449588b5147316b448448058d0614ac68646af931e00f434dc8b7126e16b4485460987d620120efc03d133228e435781df070e0b6434d83891c4a10cc24241df8d5e1a8430588110c12034c24281df003e1012600cc0113f233fa5b6c2bd11f20bfc5b688851ac21f3c2208a5916f209dc6514c01931e27e45d1ce2112352db66f187910d0224ea581c6151a9d29261d38d22947f24ac49a85df125d26d61d088f6807b00f40e98801003e33d44c280d3090100f601e840d0b0a2924402468f920a136447a41259c8a285203bc083055900f601e8a05136a2c0c227801512da14cc7228e431802175430188510bee1814755898f018e14cc0f189f9133219d4179812501b601e42448cdb0d0a32bc03b84cd0d1e241447c88dd11ea29f45b68a3e8d1f0e84177874f137e1a3c47288e1147e23c2347cba306a61a3a675cd4f0fba29641778a411a45336e1bb8348824b02c424781250a59300632e865b0d762cd2581ccef00fe07e24dac03d0b0e162c31a8c8301d226e4581885113692c0e08e8cda936b26d433a4a49949219244fb4ad799d6120a4dac571140a074c16d803d136a005431a8e451cd526d60748c01091d207e3bb89d9010230f23dfc2b5103d1a5654f8d350f7d06364fe83a11c9a1f7206ac88101aa145424780db031a356c2668481016621f475c89b50d2906366b887ce81ab2b5c0598481099a3a82055c0ab0902120c21c8405003a0fac58180eb02fa122a055c18d0a2a122c24780ab192a03541f5805d080906360c68743134a19d41938d0a831b19d4193818d112a23e433a832715cd0636158867505e60c9c0598eb11d66010462d8363128222a40c682b507420b441e281bd052208540f18a5e9d67232475988909d631d8c4d28d0b93fa22545c1c8f3094623e256bc88110fa20fc3ee87470d2a344c685469591023424167836306b22372158c66f0d2a0ac243ec763134a1d9c52c883f16ca379a158cb8310b219bc33a86b11d62010417989a70d66016423f84810cf62b5c75683eb081e101402e805f01aa21f428a852d00fe0ac410a81e30cfa19e44408d890fba296452282e9074e2372756c491091605f47564ad7841a3aec56b84049d77017402f80d5003607825c1c66f170610041ff8ebb09023af40eb81cf00c23afe06487e89d7b1a4c2b84ebb92d21a7c5774eb190b219bc7588b830eee1a542408eaf187935c652c8eb8970719bc23f89690d3e35c240fc34d1706207a758c859134e3ac275cc8811bcd3ade0be8c3c9d6b349c0304eb38946233a758c8551d621dde3bb848e9d633ab4757c08102fa338a756cc3d01d6120400e8505080921562418c95015600746a944cf90aa24d44a084cf124d1dbe2b1877282430d8c3b7407789960484092807703ee00f2755c44b08413aa60fa829f04313a9e1008c9f00c13a966b5808305022cd432c4d6b889235aa751c0e5192216325efc48f01ce2f7a750c83f0fe6356a56ec3630742289409f8add0fa92c9617d8b249d3f24f425089129d3b166448a43f987f2) (ReplayFast.packedGroup 6 0x7c30447e99ba6376a094ce691555032e06587e88247048c3f4411d823a1fa206cc1290fd1030606087e8818b03143f440c381861fa2056c0ad0fd1026604c87e8803b007406c412f803a04ba00dc01b025d03ae00d80ea995b226444d824311511a3e34788f699231b743524c779312233a173cc7705ce26a42fb885910aa1ddc1da84ff0902207c61e85270915320633b88a49837066c60d4c778bee304a5f3c8191092220c4ae867711ae2294635890117ce248a617c8bb11fa30bc4744b91819e041a5c3c4ff16912cc61cc8c768fd71fac44a8303115d2c9e4ae893d11da22944808d3318ee24c245fc1d303750b9e34089a90bfe22fc0698b27063a0804173856d0f852c9e45f89a90bfa17dc2298dd09553253c474892d1176228447e893905322c9a45fc5fd0cfe17dc2ea8cef0cea0bcc18e8a4915522cc45c388bf09b224c42cd88b4917f367c45f4b87995a247a598c68913f61f3c3ea8b9514b21b846fb861b11d228bc45d427f87be09fc1ec4aa992a62aa452d8d5e81931fa406484809633126c4644991984e031c17048bf91c2248c701891f057a387a0f8c1cf03e10abe59888be84ff09fc157467799022e1c4918913172232045c3892313220fc44988465129e19dc179832b06460ca445f8b19120132065c389231226125449e8b6313f2235c4808991170e0fc4498892312ba1364232894f1106212440c8a250f9e29646904b879322253c4fc88d7165e24045c38931190231ac17a888310922064648895d0d9221a433b81e9065622fa648cb870cf624c2640c8831092206460e80b3002e19ec4ae4c7389a628925c3cb2f18e627e44c889010742235c17a82b51106212440c8777173a036c4df8e21146a145428b895d091624f44ec84450d622e1a639cc73132235bc4a74c7388fe120c05984cd18e60ac44ae4c7393f2235c5978c73120126262698ed490d321a44c44c6385fa0ad46314b1983d2235c15a8a450e9e1ee458c4c63838a2bc260bc2b5038a1c747054b918d62363a4c8c9f9165e26424e8c9d10599264633a832b132219ba578c13f06c62bc24c8c99112621a0c6a54a7f881a2db24c8c8bf11ae240417a8c6b056a2e744df87451322251c0e280951a960d8c33e895c932312ac46b82f5056a220c424881913ce264476d8a3512ba1ac433c893d0a2e1b4c71087dd01b629642478a450a5a078c03f8ae4946b28945a680169323235c4c88d4a93cf007c2068828932326140de867d012a0d8c4ae477582fe25b21dac2b105010a3e074867b050103a607484ed0a4621644d38990850319bc10cc675064e1b2210bc0e9134e2164055852309da26420f0c0e70ee903a642c80e90f661a0c4d38a4901d219ec020821705220784179898f1c1e318c3ea86e11a1228ac60b42178082085c34189a7110203a433d8219042a0bcc0de898f1c1e318c3e78e550e8e37e210bc683134e292444080e90cf60a020f0c683134e292444080e90cf6078410b828183c6263c7078c630f9e1f5452c86e11d3634220f0c0e907e2082c2c386510ced03a65758281003a006c33d8cbf134e0fc434189e70a46278c71c804101d20ed400a81f51c86391414782150c2a078402f805b084234342668e29149227ea4f3c6831966386c64085a51c21185e4b78363172229fa140c3f10502007c648838b1c5e28d2140c3f10fd23a0c0f985870c7601fc77f83f11d0607cc2c3863b0502269c3418041043208541798327037a279c65986171c353bfe07589e29dfb2e944b988e48c2f169430b4e21831a235a1c5c40d0b090a260a8825d05ba0e2a0fdc28903f52dae1d087c90faa269437089fd13aa1a941e2813d0a3e187c5b54d31856a2b761848adc974733fc5d14ab98562216460c8ab90562306442c8e208b2b2e442ca88c683fb216402081fc946b364431d80811469279e47a88cb11c20d3469889e7145139ee48288f51cf623e2628c41918a13bee2388e209df314044064ccd8546333277bc49d11213bd618e838105bd3ab624584911d5a05f461e84829de7242444d849d123102c605887e89de312744794cd5874e3352777c28b04fa196a776c19d0d820f7a775c9bf0ee21a34260834b02220d22774c8bd0bbe22e2773c3ff0ae92a5640b838315293b9648989111aaa2f3a51ec4fd14792c9e1ce8a47164e26826dfc31f1b7d18c61a2863109893b8e1c08ee18d721a82218c079086233ec2654861803e21823f0c7e1097d0ff62b783fd00c13a966b58ea505592f9635a88171c4a1a8422e8388818f031c3f446318eda1d72317c62f0c6200524cac2bd17ca2c1231bc63713293b7e0bf80149dbb033c0aa84809db7103c723848a9db3246c28b89189daf0e844d289750d4a262430a861b03c6161c49c4ed58a2e29da694c14900c12d2663f8481176e3afa531c2b514c5157e33f83ef0ba5072e2af8b488033072c00c8d28845b07cc6948e83154a161c116863a9b47368c4af4639802a07dc1188639051d00b6293802c954b07dc55285869da71034768c48b0a4a2db62488b6d091501f6541807d046a359c0308453101131fe5e28c7e9d9f0054766c527091e05bc2a54ecb889a108a03eca831012114c76389a91d92032c03e4ec9890231bc5d34ec78ae215bc0ed840100c1114e06984ff090101f6541880900fa1fa40e98c270ae6))) (q (q (ReplayFast.packedGroup 6 0x330472b87d919fa1aec60186bd1aee216433a8ee906462efc1268bb903be1b4c3418a3e9b1f20143e44cfd8d0e330467e4d758d362efa660cbd50fb216a425385b5175e3ba4648803b198135ce29387bc9adf065c360865308ba35c26afc5250a4e00526a6ce631ce918f632d84490c79250e4a185df129934ce3e587d89a1319ac42c8ee90d0e395c4a18d0903d20ca41918bbf11f621dc40788431b3221a2684c6870cea395a680c24d03bd1dbe1548bc482c31b0469181610edd33f63378e5699bf1b0429285270edf348c00a82a30cb50afe15f876e99832ebc3438cc110b2395a660cbaf19222f54206840f0baa123c24d84a117de24dc2938d23002a392c15080c50cb632ce29d84809923124424580e71d85322621a845e80771034207803a9807300c49b4c758bce177c6974c038bbe24ea5f7c9210bbe24725eac9110bbe24325dfcd7511a12ebe45185df113d05d65d7817500352ebe0578175025d2dae17d82b5187d2d961558c470cba1b0453647d78a3e1f5a471c19d0d82273a417c363048514de2ea898883bf077c41788e30a6e2316196867483bf2ae429b88c511e220bc46e81df1d422d94510482f937a20bc471c85911c62c3435e8e4e91c721644568537118a077c3fb885f106223744718d3111e1238e02c88591c9d14de4fc8537105d15b616d81db0ada2f1424348938ae23b1c0ed81d3170d0e7e1cf81850789077e0ef88e311c213343fb885f106219bc35886bf11e2237444988c516e2005a449c1df0a6f269c4c78e4e83bf14dc476805911e2238c470889303be231426687f710be20c433784810d7a02cc00b88dc8a6f2ebc1de882f10b214dc4fc88811ae621f229bc3bd11ca20bc29b8859115a27e414c8a491ae60f12471ccfd11be238c4fc8bbe91c7231447287f710be20c460c88f109b2238c4f180db137a237452482f51c9a04fa449c89310b222b447485a111bd224e44988df16d612744704bbf893a224a5d7c8dd165e20ba5b5c8e916d622b45d7859b11d92ebe5d788c50cde1aec4fc882e975f016447888e916d622b40f487cb0fee217c41888dd149221a25b5c2b111e22dac06a88ec96d719d419088c5056223c41938d590656224c47488dd1492186c64840d580b221644d387b30b2a263c06a4b5f88c202042238d4c9597110413686f0955727b4301880d0ae21a840eb881694c720041bf8dbe9437187c3c5c3a30d491cb615d80b705a11ca639681ee8c8b26a4763463b819e27142b7840107fe18ec03045d18ae23b1c0ed80d30902141c63a868482d7059c0b58cde8b172a2c132ca1b1b6908b615e86d50da21bd45f7878a83773a044ad8c0312b606ec74e89508377174411683370376162c2c281e303ea18544b982bd074e1f743ed89df14b226fc1798a411846036c1328d910925099633c867f12be34d468041bb8ba22494116833712b6099433c867f1ca606ec4af8d350c8a308c46c8d0106b21f3c3e48747134a293c41b88a70a2a1ef46414645866e19e44af867f1a6a24cc425888705e61ca44538e61064a236468089031b462d643228b6a8e5303b4541426592b6255c30c857903fe1744492822d066e20744258c6d081a261404c81bd03b20af41d3897311b21f743ed874714b22e244df87590ee2298c64b867b1266119458785630da21c243948aab01c229040f181ef04ca2b92555c51f022a2f5253fcbd109fa033c5db89c518fe18ee73280c48ba3256c48a85b3118216644a88e81045a174431d89d796be122a31dc95b12ae186411689730fb626fc3ee8a59074e103c206863b0b0e2ad40f181f3002a2c1403d82f3091e308c0bc88d901620be406288a68c7718ec5d789d713ee032c76449d78c762ebc03f822d057a0cdc46c8c970cf6275c247852d17a23afc4e28aef18fd275e06d8de505d60be445345d18b3225442d988c1037619fc499867912be394c2e88491091e1034641852702f224fc05880cb16b223622e8c5d11912397a2e8c08114fe01ea0ddc1cf03e615c42e881ba823b0474058453d89022edc06244af88c21114292848a845b256c48a859912a208b4740422f909a12bc344422d91de2aac4ad867d0d02255c30c8683126632cc35287dd0fb61d1c4df822d159624fa116c95b0cfa257c34089570bb21a0c6af822f120625bc46c845318fe017c1ba81db14d233a411680ca845f1a043418d5f045e122c2078bbf1a1234ca117c6810d06357c2928527177e0054699822f03e207dc29e8cc1118222fc24081bd11b202cc17b89d6996723bc555868312661a044ab867d12b60e5c5968acb127e32cc6998d5f881a2edc58b848b09f63b2a659c8ef19662452565cacb12bd34ce68685250a4e005429e847f0902100475f80ad06f6018411483488a7b13ec5e2853b0a7a389a686c48b091e103c0578d1d00f6120400a84fb178a08a41bd83489a13122c207848f1a1211fc24084011882018423081d11d9a3302684c4fb178a0dec0e8822b069205d46604cb38d02256c2d988c1039e07cc5528ae4955723bc34189330d02255c33e895f103a212c4ad8887124a34d454484650f9e1f244d28aab14962f3c28b851d0a3e24fc59683ad12d624542cc85b312a2230463689ef11b20ad439d8b890ac61b4476980989557396c4ad486985ea21a230bc2c70c2d1efe17a87be8c13) (ReplayFast.packedGroup 6 0x1d641ce89e5027225bc21482b7000a1dcc29784b509d50e3e4df8a250eb20e744f2813912de10a46da82b717e21cdc3a283590fe6009404e86ed0dd21b3c39287390e021c345218a5f12e20e3c514830b017e250c23b811b00da024c3b9438f834e0e3c0e44a5f9246288c640438f944a04e41ce82c7066e07fc6a58d7b163e1f043b1806d0c3e269408d84b1071d290e4df896f144a10a43ac839d13ca04e415b8bf10e6e0d643a28db5169a1fce16782d306120c2c01381a719021bb44b887f28e6f290c05987369487290c443874506b20adc3f682ce94871d141ac82b70e6e02cc69549558aaa24ee25a87728e6f26fc39b8be110d51efe0598b3905a51cde4df86e30e8a13844398737110e1efc05d8853131e216403747bf811629544298b630f7e218a39bc74506b20adc39b84771a551cde39b82b706b213643a2893b016e34aa49dc2b70ee626fc545806500c601143ac893b0e221cd408d8093188924ee15b8773008e1d141ac872301ea0bec51440f58ace03d239bc9bf09b22a2c0328063008a1d643a28359056e0c441d382cf1b6a279405b847702361dcc3898737012524be15186c1033a3bb41ee8053191522f64a68a42902b1a845bd80d31389156e2ad82c30e391fce39281c88e3309740a880608cef1fcc6264643915e23f45ca8b22823b01ec08e464181a2261a2f6c0b302e6041a2f5c31d0d9115b633a803d0f960cb21cfc45d073d14260628480878f1c640c7439f89f62ed2038c3a100e235ea1b2c6bf13850a5e2ec8ac0830b061405c895d18322fba0f7ce19148d02e60c280b91c5a320424e8e3e817302e45c789bd174a06145ea40b98d0e341c30a83bd01722ea433a866f0d920e2c22980850b0a224c63f840f0ada3b246f789c908fa142406540b9830a32041858363077a25543128883103221246838579052e07fc6358017027e21a405c8747004207bc080872b1d210a5e1de81850cea0b1c33b832c830b297c0c286750cde0ca4364818516c62e3c30c8a5f12b221fc40a88471a0e18544fc85871752078c6c08868830b1864762818516ba38b20c2c61914ea24ec7628a5f12b221fc40a8847137a2e3c33a82f3030a0a5c5d48d9d0faa1b841d08017153203bc64642978c3219d419088bd0b6638fa0c2c61914ea24ec33a82f3137a2e3c2388ec514be256430e861f030a0c846c088bd05320a5c3b28763137e26941cf85eb078e0d945cc45eb82620d9c3458ccb0baa3b1a1e3c87f102a2d0c5eb439f8bd61374345892f0d062aba14bc29707822f2c1cf897b155e1374341892e830b186453a893b0cea0bcc4de8b8f1d8a297c4ac861d0c3e2ea41b186410faa1b841e385ed177e13740c284df12f60e8414b4185874a061464645ed983a02cc54f87d8878f190c2f585ed078e2f2c0c2897a8c83186452f89590c8225ba53acec50c322d0252fcc1914be2d1c7624a5f8cf62efc6838c19174a145c53a8b8f0c2a19d4179832317520ad46438a5e968f2d1c71f4bef974a2f5664084a31c7d2efe4988619125d06860d08baf818a041a5aec49d12212d1e2518ba496871f5c4bd4aa5891612442938e0494ab0d64527427f870209fc16f44798fae1bc43938478930f0b8c0ed898705c11d3605f80070e9925364b4838712d2076c172896903b6141c4e2847d0ae9015602f860d00a922465a18890879b0104075808113b219d419681f3003109d60eb8214810b0acc2a1866f010a14ec27d84ff091e122c0398c1f090502162a1866f0d621afc159804108fe12040598b5d129a0fac202805d00be3aec1e68c571a3a123c3bb89b90a2a320c5088e5303ea165465f821504ea02141a481df110236243ee87db0e8e26fc6f488db168e24124a6c2b30902122c2488527187918e652b8c571a3d150e4d38a108a132a9476742b393f20aca244c4891afa0e846a444899a0e27ec2ec894d0b3622f2017c02f145d0ace07f88591421040615a83a117a625ba07fc8590cde304c7688ed3081e272407f82b30a762f1424780e702023792159c6751da63b4420784810a12033c062852718fe040600a81d1154903fe33a885918263b4c768840f139203fc3378c19137a00e472889850f1207440da82b30b0e0404766896d0c721a1428485430912041c4db8a5502a20d22284cdff091d04064c281d10a12104424787bd0ade287c31c8cb681ff148c4f1810101fe152c60e8cfb082237ba12ac255069128fe26f86e8909b1e74259884c943f0a3468149c9943e11824a1c4d91395099613286e284f31f3c3ee8adf04f11f6634181de81d32f543ec868701d2353472b415f874a057a074ccc11aee1a1c0748a3f12862ebc17f8d09177e0d8c15a89c908ca2fbc6ba8d9093932efc15a8cc11aee0d8c5d787d9128a272439d8bef0f9e35d45124d09934e34226c8ccc11b322f4c3464c4b98961a326bac7d9099a34ce240847f103e1ddc75b848a9a131f64507494392861f642c98d0899fb017422e8439176903a63ec83f119fa03a40554cfd9286168477440ab934e21640554cc18d0e33046998e5695c3137c57049438fb2250a660c7d91a9a2f52601cbc51719272615a89c9149d1f663438cc11cae1f6467e86bd0d7635dc6018d91147e134c36987db137e28946ba4d918fb21a1c6608e5719fa1af46c88675042e1a6c1964d918d0e)) (q (ReplayFast.packedGroup 6 0x2f5c39186d5096a07242ac87728e0326fc1ac82b70e6e09f405080f908aa1d144538adb172e0b3c05d89250eb22adc1d38db5034e08fc2f78691099a02cc46082ab037a0b1c19b842509ba1c04388873502360564036816b16f200543e08a590fba33544a881f51ccd1c0642580270e461b540e483e10aca1fd22f7c8c10556212c36081bd0baa311c02082150a66056438085ef0ae22522380c0270db21ba41c787130daa1dcc235811a88ab14bc3a289bf06b21a3407a82fb085b0d5c0c1c2b70e6e028401389bf06b21a345458429071e1dcc124852f0e8a0b3c23b8bd70752264c41c40f5814226fc545824906b21a34214802701261cdc3ac8745056e37b41d3831113ca0b3c1ab89e1030611dc07a43a9814226fc545824906b21a3421480270e6e1b8c51f40f988b61b044df835915161a342ea84cd0cb211542a440b5833a02d477640f5896a2f5a05ac45b0892198456680530f01028639b8093137e0d643468a8b08521d1415b82d3004a02d42b2814101ea2784050875901f1060e4df8a8b0eb20adc07cc773074e17046da40f5937e0adc3ac87a681431d1415b835905a626fc3468141099a2a2c0598a2904fa1cdc3ac8477014203e41208bf10686059425a811b0e221c0407a40f9814211dc0a084cd085202cc01286d90e0603d605f8313178102d63a282b706b20b4c4df868d0282009451480b508ee028407a80f9017d03d64df83590d1a2a2c21487370eb20adc37e87030e1a1b641208bf106860eac25a811a816b1d1415b835905a626fc3468141151610a40128a2904fa1cdc3b980f5062602d442589491866373207ac2b7137e2a2c07485b70e8a0d641698a2904fa0b1c07a8d05129103d64df83590d1a05045458429004a1cdc3ac82b70be22ec436c86ed0e261c0c39c874d1a6e136421640938e6e1d643a289bf06b20adc545868d15a630ec214809308e2060c26f80f514520b4c01286d90dda1c0c39c80f90e9903d60c18759137e0d6431f8ad318761a3454584290e6e137c01386ed0e7224ec25a8725056e1dcc03580f48307024c23889bf06b21a34545842918761cdc3a282c70f7e0ea4013818303fe0c441268357123314bc5eb41838f7e0ea44df8a8b0bd20d643468c3b15a61d640c147bf937e09f454585d50bd20d6434684cd012611c43a282b712921efc5e04093937e1cdc13e8a01103a18fc49284e70e621c340cf891906b21a3454587590e8a0adc035899d01260b4a500c919137e18fc54585e918760d64569868d0eb20ea40358183933a04e4622893b034e060c39a499d804e26fc54585e906b21a342148c3b15a61cdc3ac82b70db21bb41c787130e4a1ce43b981c9127602a40d38d38885b26fc0cf83590d1a2a2c3ac82b708ee02dc3b9811b02ca10b21d4c9bf06b21a34545842918762b4c39b87590e8a0adc51482d3062600940a086d90dda1c4c38187390e9a024e23b80b70ee610b41d483ab01263a22216cdb513ca10b40494919937e0d6413e863f0d1a2a2c2148c3b15a61cdc3ac8745056e12ac12184df1a6a200c41c86d90dda1ba4381873900d61b8c51482d306261d32371c9bf06b21a3426f8a8b08521cdc3ac82b70dc624624aac7c11b6924ee1ac82b7067e311413887c092330e3c3b945098e6e26fc1ac8a8b0d1a137c74884290e6e1d641ac82b70a121b8c3b945098ac6179c28447f3923a13644954793909620743c945098eb22d2c2e085088dc712d45b081a7188914265888342871f092464280f4852b391c3ba427d8e8a26fc1ac82b7052a2f8c1c7827d0d7e280213ec6e3052a09f43a289bf06b20b1c4808a8b0d1a17a42ea84cd11f62edc3f9806f0ae216540e785088fe72ce44c546e3931e0e3e1c7827d0dc61fb63e588f88dc726fc54585d50dc62ce41ac87450fda28a2371c9bf06b21a34545842915c60e3c31f87370eb20adc07485b70dc6203c4f087a7874e2fc2371c9bf151603a42db83590d1a10a457189a3071e0a5413e87370be21b8c40388f70dda1b6439c87030f4e07143d988b48f4f11c43ac874506b20adc51482d305f21d32371c9bf151619fc074455585f22a32216c06d02350e3e343828100090a563a289bf06b20a541c7842d0aaa008c371893d15a62eb2371c6bd0ce20ca471a4555885a0e3c14a89bf06b21a1c48d85550aca19fc6124555937e0d6454585d50e8a24742b881bd14520bcc33886bd0cfe3392216c9bd071f0a5413e89bf0d0e0b1c19b8e7b137e0d644c7890115a619fc47f429584fa1d144df8295123223dc1c78b6314aa226a1c7c687099e1b8a14ac27d052a23d45ac89bd12350a564df8359048509f63ac89bf056e25bc1ce8a250baa36d44f2821d071e1fcc2b280e9133a09f414a891f07e2155449d8918852b26fc4b787f30aca03a433f8294855b19d424082f315890a564df8a2512de17543ac839d1b6a08741c787f30aca03a413e89e5077a0ab42b28745056e0b1c19b829512aa1e9a156c38f066e035213ec3bd0d0e0cdc3168a091626174c33f855f00be378c216827d0cb20ab435d80d5099d26761de8745137e0d6415b84710046288c121867f0e8a26fc1ac8687052a24a46058cac8fe70e3c31f89bf144a1d641ce89e5027225bc21485d5056e2fc439b874505ea26744c586ed037a1e8c2f985b70ae203a2275c9bf144a) (ReplayFast.packedGroup 6 0x1b043ba83439ce2300a14bc86710c60a5c5de887310ce375c1d080930112215c046808b078a1d9c3b18a59134a26bc06d8de10306216a13dc86700ce01940318049008a011c2ce827a862f116c00a431589f60f9a0cfc093033d0c3e13782cb819e31fa14bc4a710a509662d488668127024c0a04209899a10f45478962838716bc433418381a203cc0ea826e8127024c180886281270bcc044885710ce129c24d885310d60bec42d80931892114c27d8ea682d70d8c438408980c601940238067008a0124044827b0b42219a047c40d15490226023804900c6019403380450306219c12c81c3110e263c0e188870412023c0de803d10b605ac0444209807a216c17983090ce21af4431408990e60234044820903c6161c30a803d10b6016444587cb10c60d8c43887650ec626fc4d28af5144905ae439805911161cbc4df827d10be1a0c3e5886f18e6218a047c08f110e16ac43b8571011e221c2d888830273219c253885309361284435800710e5023e047888b00b2220c2d3887718c215c2047c16b0272216c023806700920194022806312f60b2c1878863062a21cc3e5816b008e019c0248065008a018c4bd808d011e220c0c286470f5e26fc39b829710be1a0c4374315808e019c0248065008a018c0b5897b05962e04187c363061206b60d688708597019c0328063009201142ea857118e904e60e188870596214c18b830f185a04e2187c16b11161a6c441830f0f6a1b844318315033d0c5e0e1888702d6016433e8ef51106217c431830f062a1ed43708399189d0c3e023806700920194022806312f618fc0c2808d011e191c2ea85d70ae221da165c1c313f2221a12cc5b31105024e24d84a7012505ae0b58887038716d4433416b838605ac09cc13910cd070e4c781c31105067e1d08c4e82d7067c0b5885a838716cc433419f833e07fc5048e430371067e023804900c60194033804502ca060e69785ad10cd05962fb8165141905ae0ff868100de217a0b2c62d0cfe174c21783ef1625058e43588730932214a0a0cbbd10e504e643984a313f2214a07cc86b01eb126c43340a1894e219a049c86b01a2214a036c31b1dd901a61528060804715bc2b88401039e075c5c380608017073c0eb8b48800f21443038d3c80070fcc24340018006002c4df835900021a343a282c7199e0c5c00280f50859000e4df835904fa0004346874503fe000c4758356800726fc0008a8b06b21a3421480a10492009c39b8759056e1b641c787130ee6008c1d5839d10660ea400180071735008e4df83590d1a02843ac8db513ca069c25a8002801726fc13e800115160d6434684290142092401380930e6e1d6415b884b12060e746da89e5034e04e437686d90d9e1e8c3c3800b0ee612d45b7800303fe13aa005c2490ace17042f9400184fa024c000884b01f2028401387370eb226fc1ac8a8b0d1a0924214800b074e36d40d3802303fe07144f085c10142009c4df8a8b06b21a3421482490e6e1b3c15b82c70a121dcc1268b6f1231008e4df8a8b06b21a3421480a10492009c39b86e904fa212c15b838f0dc6000c3b9400b84fa024c4ad87590e8a0d6434382b7058e0cdc09884e502720d5c49f833f05e61b040ce839704b100063a289bf06b21a3400082fb06ad00064df8a8b06b21a3421480a10492009c39b8759056e1b6437486ed0e261c8c39c800b000a07fc1c7877300020ea40018007034e0cf41a183ab0235000e05089bf151609241ac868d08521cdc01386ed0e721ba439186d90e261d6415b81c9146e34dc054811b00da05944aa4001800201a400188410392268c51b8e948017028401389bf15160d64346842904921cdc36c87130d9e002c07c8759056e0b1c29786c1033a03d41c781830ee62c244e783971b6a27940d380a9096a2f5c08d806916dd002e4df83590142024c3a282b7058e212403583a9001624f4011819f03060b2c696402381260b1c4df8a8b06b21a3421480a10492009c39b8745056e2f5c0a08d2c8017024c035884907520b1c4df8a8b06b21a3421480a1049203e407680270e6e1d643a282b700462b8c36c86e90dda0e3c38187390ee6002c51b874d1a59002e39182490392001c00586ee81f3024c13e80f912b62124452806b0752127c0b540f9937e0d6407c8163000a07fc0e1830f134621041d4430f9136129449441c3937e2a2c2ea80a1037a15c42558163137e0d6407c868d03860c3c270849f11390c3e0b58898838726fc54580e90b6e12ac0b183590d1a10a40508249004e1cdc3ac8745056e11c417d82cf06ae1b6437687030e721d340b5c9bf15160d6434684290142092401387370e8a0adc1898adb094a2f5a0b1c9bf04fa03e454583590d1a10a405080270e6e0adc4538b01127e12ac57181c3071e1dcc0508027137e2a2c1ac868d0852092439b86d90e2609f43ac82c7066e2adc054811b02c605ac2aa41c3858e07fc12640f984fa115445380f904fa0d644df80a1037a07144a48745056e2c6c18782cf01662e5c56d87370386156449984dd14c21a422acc92509da2f020e1c925038a25244258027037a070c2ac8c1d126515665a589f312ad03e613e8455114e0be422a827d114e1d141ac82b7059e02ec5cb8adb109603e429780a1004e1cdc3ac89bf156e0e9c6da81a7047e17bc34887010dd2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9e6019804504f108b6019804504591696022803318a115fe02280331595159e022803318c51566019804510d11486022803315e1142e01980451a611426019804514690d3e022834e802f00cc0228016824300cc0228120826700cc022813289cf011427344eb8066011466e44e5808a00cc66344998066011469044678066011465d4455808a00cc2904011808a0042222c04500661ea221ec033008a2c4209fc045006604fa217c033008a1c9a216c03316c10fbe0198a12875300cc022850a871f00cc233438380662cfa1bfc033008a1c2a006c03300190d5e01986d6865700cc368431d80661b5218bc0330d990c4e019804512d50c4601980450de90c2602280330de10bbe01980450db50ab601980450dd501460228050852f01143744259808a25e210cc0450d9d085e01980450d5107b602281ec82d7011401988c9122e1ffc4588d3111e5058e022803311a238cc40788fb11722b744a541419ada2d5445c413988fe33f42024103857a23ba07ac6371d79022e0c980e70211022606180679bca042201bc17f0f7900d649884d9124500ce019884b106a00d40818833011200dc4168eb30b6a20aa01bc8350066212c045816b10920224019884b106a00dc2d48843046a040c419813910560aac0b1884f064a1b143a7800110620dec77680f4806b20d401a80330b5e212a01bc03305f6212a01ac849020620cc41a803500ce21043608089006e21140a081970a4e153418a848f09162f1427f80e702f6103415483db080a01ec1008c57090506b62928e38828300dc422883500ce21040818161106500d641a8033109603d401b8845006a02242b783ff0ae208d441a8103106605840a08061035a070e75f826e835b073c41580330b6a212a0a0c1031066065c3608033055209746b381d707be2df45c68332806b02242b7847d028213342b881bd046a20d40b1884f020620cc019884b006a20c43c2882d1ace15fc0454035811208d441a810310660dec01a86c1035905060818833011200cc42582f3130e20b41888313105605044134035899a00dc42280890ae206f411a8163109e040c419803502c22f140cb82a91ace0f7c6b8882d05e61e1441841ad806603d4425419f88d21a84154896882c700d40b181031066022435c84fd033e1a84301860d183627120cfc1630112040c4198383070a31fa0b1c8430066058c4254103820604e601981391095040e415819f0206209a0cfc19f006b00d4420419f8112067c0c1882c833f00cc4258301006e21143628a590fba05ac4248c91007627fa0b5c033109616bc41a41038066040c42541638b5220d20a0c03310960bec41681d914c504e62da8834811320e4019884b093620d2033c0330942212a01ac089006719bc41a803300b2212401a85a5108500ce01a884f006e211409c88490d7a1a6c419882d006620f4033882b0cfe085a033c0350282210a019c067108200cc28b818c828316b441a413980ce18fc09c8219105504e601a85a71085019e01a88430d761ac435f8849109e20cc2f480670b4e20aa033c033134e132441640358cde04e44278c19108200d441e80330d6620cc0338517031a20b209cc035107a19d41798067105a1b143a789bf0e8a19bc09c88330d7e0ca44208b77104d04e6512882f18ba13345e140678cea0c844158037108a00f442485b3106900d633a82f3006e211401a803302720c74033868319d504e633d884f0cea0bcc41686c50e9e09f43ec4067807a19fc0c2403780ce00dc3374103894e20d207ac4a1108102860ec83190556309c10d8213014232a4709804102061bea050c1d906fe200201bc03700cf019c425408b894e209a044c84b094220d201bc0370112210a01bc0a1011620ac01b86bd01e900de4158035006e166c424898f049a077c09c89dd0d02211a09cc82b105a20cc18487990eaa1b12050c08b10560284427805901e90286045882b0142210435d80f58b362122050c9f9104e00d401980370cea0bcc18e883307420bbc3a98a590f2e1d9c4ee8beb108e023634081de8117022c677882c81172ae44278579011620e41f8883d09b2023441989bd149a2102046cab9109e00cc510408b9572213c019867515d60bcc3628833056a28843a78363099a1d1415640898b2620d2033c59d1069019649880591265018e68b84450cc10126662868f12e21fca023c57307d62612022c0471116022442b8045110e012443989a710b60ad442c898f137a16544418863020205ac43e85d90d0221fa024c045110e022442b804915d6218a024c0471116022442b8045110e022c4d3885b056a0e8417a816b06c61d9c6258747099a1384156886a808f011444386750112215c0228887065630641588162808b011c024806300ca019c022808d04b234ba049c6c107b619840cb8316811b02340e18882811b024c0448857011a03d443580a110c604e42ea86030c0a214444581ad13320d8c42f885b03b2034c67441398142218c0448857033e27dc42d40a1828204e4360808910ae0aac05081e30126311c22486630c2a14cc6b7885f057a297213dc603101a28f20cfc0a103c6067c1d08dad0ecd03e61558aaa8143219c033806500c601240228047014216a469740a184f62ef443980a110a6022442b8c91081e03e414b832510ce16bc44188e30556) (ReplayFast.packedGroup 6 0xa448f820d131e248a106c61b074227ea07ac91f0b26241a014c02908ae30b410680f50a8600a215cc09b05d5083610680f5005227e4720420d80520834238868701ea33bc4308829008e076c22b89f90fd619d44f381ad05b60b5c15c83bd08ca136415d868103be292415e8b9d137e250c40d42bb8d0e1a1415d848f016214543ba8111068e1304775876d0fb61f4c5448d84857701e403d8c8312da390c1a442b98cfe278c2918430841b03d422b82b301ea206c720847107e20ef426c802901ea33bc244868103be250c1a98d610faa186c3708c2e8093005422d8525155900a622b80290d7e270c15c402988ae263c106802908ae0acc343847117ce165402483f10d06077c4408a4904fa1d3c3ed82e9135625ca024c68708e201244df86b1103508364648ef708ae0acc07ac98f08ad00a6343847108ae1aec1de84d9131e0acc15c836517ce165407a820d01720aec3e489a51b5e35f46c580290b32225a106c457131e0acc15c83650b2a1aec1de84d90d02356c4408a4917a503d63438457131e11c415c836517ce19d463682b30d760ef47698ed1041a011c30a8583037a0e8c07a807b13710e8e26c847105761f244d287cf0e8e165435283a11b160ad46fc42bb9512367215cc457131e0acc4de88c48177263c609402989b2119405d8ef106c620bc56c896314f21f3c3e8866505760ae41d183a50a3a1dec3d08313005211ec195849d07c6244c65289108d77115c4de86bb131e0acc46246bb88ae263c35d420d8b0e161410680468d771a0c22b83651ab2077c33f81850d761f6c6a746bb8d0e26fc13e8e6e8d630ad41d08bb286af0d5c38140298052009423d46af911e2cc445745ed9d520052270c9f90499115e22b84e108e21a1c24a8cff10b22cbc4fc816a8237046c387831288af3bec5978457119e23e440583a11a221564008893908ae233c47c880b1df6216445b853b87421c2a22bc47113f22e8a215c4a311290fde5f9843316bd0b4633e803c8507306401e41f789ae0fdc22b8417085501964808d4911f900f6032803c834306840c7403d807a38a20f3c6151841078630f81e713bd00f601e806516d10686156871a807b00f403288a9122e0214251894080cb2164461803d129616b448b403d83ee2da40fb853b007a236c1418039131e250433a866f0f960bcc48282b50342019435786d304ea06343ee81e301b61d1c2c38d230c9215c40de82d10bda123a0d0c9e70f96281401e8039131e07845b68e4b00760684728453b85060f3646189170b42254a141c1f7131e250448b885916ad07de48b81f7124e38240fb8927122e0acc70641f792ba245c0fb8aeb0b66230a0fbcdd105060acc0f8848f091603ac040816f1392152c5e28def1cca0f3423e8c6e83e319bc33a853b0a4a149c69980151c8607dc45f81f106590a0e159866f0cea0104141853b0a4a149c2408bb7169200540658d1f0086391419681d70dd60852141c48b091e036c4ae89051c920a0c769807b1a3a320c240826f1c8613ec27f86b10fba296451888db18de224a358cbcf0d4a256430a89a90abd0a0e4ae89170b32254a0dcc283037119ae3998312845f17643cf87cf045d187605b80bd0bdd14266298c9b0f9e12ec39d400d801a1ca2031c2ab00c616120a1c107028602c2264c8050e850ef626488b505fe28e4495406580ca142449886bd161a1c02032c66b0a12019449a83bd119a23dc17f892b099222d440389b50acd0ef648489f90779169e30e83128a13132445a82ff0b4e24aa264c5091212128c17f892b125219bc35d86b10d7e24c449a88f70bd2269c46689b506c6132436e80df143600ca284c85911350bfe33782ff11ee1afc4848929165e0ef6251889a85ff0ef44038723126a0bfc45a8711126226d4284803d119a1c2e5dc855913561a92284c70b05fe22d43918935125a27e428488cc8e230ef433787230c7e1b24159870b8e160bfc45a866f0d761c444984509877a201c4da81e90ab10bfe42c8ef310b21c8c49a82ff134e233217fc89b05fe0ef44da8807056a2f4c28447238cd6019455c88b50e2316cc484470b92521c06573889a81c706540718106890b0c0c4be405580ba100402a8c5709091bee4068ee08deb2f3451e419f8c061adc11a880d04f6067a378c221043e1692377c223062d17ae33a85eb0cdd1bb62288c5e8dd73b6c0f981f5139a0054374c07b091d1906757877686470c8c32046e38a5a338a18fc31f193d1b6e06584808d6719bc15886750d660cb236cc22308791b5e2068b168dab034418f81d905c501de712846900ee117a2bbc4010aed1b462478c4100e51b3e48588b70b6624f213ac6d314b6291212dc25b04e91b3602d8d9704ae2002362c43d0689110e06d8a7c87a7232454588de825b13b40968421088602042a4854b07a62e82096c4ed02591546245840f0aa11a3e0c2868e8aef18142bb46a992ae0bec46a468f9d6a255a346c95f146e2522338c1030e3919862f385e5043117ce26384c3085a135414b4361961237ec4604285881e10341b0840f081a0a144b6807b02ee02c2142c40f05090d860658285876e005403a8285117d0b666f2848e84370b7416c821a83170d840c5449985ea04fc52c84988bdf0c5c10c45b186120862022c0450f2500ce01980450efd11e6019804508f1)) (q (ReplayFast.packedGroup 6 0xf422b891f1166168448340358156007c0388ab903fa00f401488cb11ea00d41b1824e815719f401e88590052007c459890700e200a42d0891e803f02ac00f83ff015a0c8c42c8b36815b02ac1ff807105b502ae03880ad015627e46a980eb010205f467940ab815a01c405588550eee190407540ab815a03fc0e88d7f045602ac038885903f60d24130857081ff03fc03084011cd615ba07fc0ad0d0604d433e803d00e202ac02d87c30eee190407588591dba033c01c848104de053c371810f05e60ca471e8349036e298405cc0710d0202e408081ec8173223463b40ad815601c434080ad1a3a01ec24184810172016c27c815509fe1b8c041823706920ee4579866e817302b468e8c0100c236ac0568d1d0d06379405c86750d660cb44de87e68173120426680710d020ac4575803d0fce02e44c7888d1b162e2c4fd40ad80e2354a055c071015602b40578c66815705143418175003605e4247407180e202ac0f880ff0baa058c0b5856f0ae210043c48285069205cc732850d1a5212020b9c163015607c407f85d502d601c42b887890ade0ffc14283490cfa19bc341812302e50a1676d83b712d905ce0ba80ad091e32cc3f3416b8d0205ac07f416381fe1a040b1816b81d20b420b1c0ff0baa07c4038856f0ae2100438c825d06f60de41ca848081ff1a0405580ff0cfa00f43418163030a1d3409a416380b202ac0388163007203fc0f887cb1db615b45b6803b01ca0a54296817302f22e4416a880082c717ac14287cb03e2058c05588c482c707c41428059007a0bdc34487c9134a03fc0558b2f02c60dd445785ad02d50dd61d086d31016233c2b388b685ef12ac1428059007a03fc0f880ab0f8e134c40588cf116e0ad40e282f706ea2cbc47c83a10a410dd625580ff050a016401e87c703e2134c46780ab116e071415a86170fd90a160558a1081ff263c0f880ab0ea626f433a80ff065907c603886810cfa00f429d81f10baa224c07441f18a7619f44c78681030a00f41ba8a77099a0a143aa80710a7630b44fc8bb703e21b6a3aac53b0ea70b5c03843758a2a0a16038853b131e27e4247848b010a114c03c8c7f050a224c1ba82548e9b262436745eb8d0604d229dc67d007a1a6c2f540ab95d614ec03888590d020104055898f010a023c37580231cd6096c30840ab80e219bc36480ab046a281434180970f8a00541ff8e7d0e7207cc0e78c990b0d1ce675f811c8a770ac4038c071099f00a4168407185a201c429d88cb0d0e1ce447a8683026a263c48d84cf1b1e2892038c53b11961ce447a86811242061403889228a7714ec4d388b28a7714ec465869b124616cc483453b8e7223d4401853a8e731c2439c86bd161a2e8a39cc98f0e13241c1e588b30dff16cc49140e18dfe0382004c70900111cde4c48cb4872b05541ca4735818a04220a2c14502921202397c9bf15810b563c48da70691009e012802705a91c3e05f82d28bdf077c47744078836105c2f743ef861a30da1dfc2a704c50ae6352840712c5027e04f82b8847b0e741f783bf0e1e096411e8bec8a6b0d4c29a86a7080e2212298c0d119a110ae2178972877b14c43444135877a04d2043c0870ae10ef648483bd126616bc498890908560ef4499859d094e24b4072889a885710ac6af8909077a24cc2ce85b5125a025c45a453f8cb614fc32e455986c6156415a8ce68e530004529472787ce1bea391c6c115d21bea38dc2ab13d91c4615a8c3480d31ae44068d0b07ae066c034442b885624c2385cc3f04ee00ca381c3b11d711c06155831907ad1aee09186268d2b14bc019465781a209bc1be831e87f70fec36d42dd85ba1202273c19d062a29ec1008dcb007109ce5fb830909cd099e1558eec840f310c18841358cae24a208dc34d056e1d9c3b287470eb20b3c19e8cd904e6059c04e81350235056e1a682b7061a1f743ed87e30e8e1d643708a27059e0cf466c83c300620f04103813b04ce056c04e89da8ccb1cf414d4657877a2d3a31dc0290079189e1a48e43046d160e18c8c228b03073c4f545438c5a19720b8c2ab07ae26b462381711a450b6e33a885509060b6c2b944e38c76120226bc401117912263018c0f03b62f92218c92508ca1ee2215c3bd126616bc48444078fc61b845e343e3882e135c25f43a5864a2bf21d1cd65093630c21b2c2ab1b8d0d1e0ce84fd062a2c7469f42ff87aa195c1ec424f87e2226476c8626845f138c12741ed83da23f447985a1115d07b647980b911f2216421540b9931e02e411782b51a4a01bc0ef868305fe1a040f6422f81720ad401a82c7131e2404692885905ce165447f85d903da0bfc60e868301661a520f6c8ff172a240447e87fb03da17646c1899b14ee21343ed41ed8aba145428f851d045e122c3ca873b080e1604235846d03d90b5e4c780848173263c05c8085006902e601a82d701720b9e173802281730b5c42c898f06c602e44528c6b068d02e61b1898f05ae21641b280b900e10d966c088a3068f1b746d742d7806a263c16b84cd05eb387451242d785ea0d8c15a83a1011a009c40c8e150fe102365b88016806b00a447a880307e2247c04680351b3e0aee1d08558806b263c01a861b00520b1c34383a10d4a216470b420d8fae2af4184408d805223d4014820d123e263c491861b0bb235840468920841b) (ReplayFast.packedGroup 6 0x16c2047c5bd011e10ba1fac7710eb225940898e6c87d317842f1829704b2155c19e833f0b8608841118115087a10b418983f508120fa2287c39d0a1e14463ed8a468a1f0adc3ac8771067a336410b822308d610f2226c5ef058600a20d4c7710352106c25f41a98ee21dcc0d482c308790abe74282ae877f05d40aa85d701710b060ba85d902a90a1e226841e84730a9c732865b0472075c1df4239850e08e2053c771057e1ee41608407014d14362328c2b04850bf618082fd03e113e619283df02a20422053c667014d12ae255850e89ef12ac34244f5895614b2279c4ab0a21006e255801a825f12ac09744238956108a20fc4ab083d04d627a813489e313e409a4127824e04d2095c12b026913be27b813489db14ac09a44e78a4604d2270c4f3026913462788134899f13bc09a44cb89da04d2257c5290269126633d813488eb19fc09a4209886a0822231c3a10931115e17d871082e30c640b841e1875a07821fbc87b07ed0e7e0418a18816b1b0405a405d80ba0e7a218c05d18351076257846287f3164407a401180220aea1f1c46507c507de2ed81f6804b009430e43f18d722a521dcc31b09cd0ede18c8ea6876b0ec472c43958c023a5a1c8ce7903d90de66dd80fe86eb341405c43619b7203d21a0cd9b02e90cd66de85ee86672ff40ba43319a3217ba197cac303e10cb61f58cb0865319340c2430d97d20c346344327899604d2191c9a513650c8625088ce8617197432c82a3028900f66f2803c817702ec41b4005800a299217bc00508610bbe00286a885cf00144b042db800a0d8216bc0050d190b560028670820700140814045800a0112168c005181906ee00281ba856700146d142b1800a3a02147c005150501f6002807c850b00141fc4283800a3972140c0051cad09f60028df084a30014596424f800a369211bc005192d08ae0028a68844b001440441fd800a2c1a0fdc005066907c600288c083db001449f41df800a20720c2c005120505f600286ca82eb00144ab4173800a0cc20b5c005065d058e002833282ab00144ad414f800a1b0a0a2c0050d8d0406002895e81ff001448a40f5800a2492079c00511b103ae00288a681ab00144a840b9800a2522056c215064a0102055c0050839029e25f84c502ce029a042c0cb15ae1b6a005c00b189101660028c791d32240a01ec0c1016100be17787aa8053001440e88ef12ae045c08984068017259c21c853101e632846148390800b002c6e2800480470e0400fc94d1029001600f802305060214014800500161afc01740238016007c0ef8023015500164c7808500b200f401488cb0016265c005801f000a077a055c01f03be093400587cb05010216005801f03be26f433786bd076a0932017c9c319e1008e71b824c800b0c9c002400b8046002c05c885919fd002e017800b00460ac46e84065887a04b2017c01f03be00bc005824d00b200f4014801f03be00bc03288cb11ea00043584065803e016406a803c8047002c011802f93f2269c0758085015a00f401780eb0172002c00f81df030a1b24055867305e6292415e89df00ca21f40f48865111d02ae07580aa815b007c0ef82bd0fd600bc33d80eb00b2061405c800b1492277c55481e9015900be33c80f5003e077c4fc80eb0ce60bcc19080851492190c33f802f026903d600586c90cea03ac190808481d703ac07a89f9020203fa096c5f309a2130a080c01f0cf219bc34985d081eb27e407a80ff99fe02e207ac0eb0562016450840ef8b961bc42e440eb81de03aa017c03d0172134c3f5800b003e077c59386af005e272a075c00b1ba102e600580b901d61b3a05cc0eb010a03ac33a80b901da0cb402c80ef8d3600f2075c675017203b4190801f001603ac01e82b10fd21d0c02c893d11f23b5c46740eb8016007c0ef8321119e000435888f8817700043ed40b98172002c011800b13f2227205cc00b10b22272056cb2b116102ae45d88fd05fa007c0ef8d43010a253c14c800b127202ac5fd89a111a627e445040ab803e077c15e887c810b016401e80290016007c0ef808511ea246c45983f1123e11d46b1408f822a0d02042c00b0159008e00f8d0080170a0c014800b004602ac01182830052002c40188f5010a216444c40858506007c0ef827d0eca1d3c1a9839d06160f0c1858a7d01de005a011c00b050600a44598907131e1bfa005c98f003e077c14180b90176021442c8a491102165443e8b9d04fa231c57d8291008203ac04780230dd6096c10a8bc5001503ae05c80bb0506007c0ef80851102292442c8595173a09f46ac89bf0d0e0b9c73740bb99de021205cc0bb017204d205dc0850cea36a420084ed176e307400f82b30a4619fc09640b9803e0a0c34384ab0d0a263c04280b908a6191205cc01f03be01bc4e940ad803e077c05684e10fd502b600f81df09c2016400f81df057a0e9c5ce89bf1a6613346ef8b8300b200f400f89cb03bd01c60db8250806b19ac112401f803e00d40388a0e806b007c340803505620b5c056828f026a1a040c2803d01d201c439b40ad803e00d416b8681056200f407487b310b2269c2ca80b90bd502ae4d388ca806b133c00f891d00e203d200fc01f006a02ac1e58ab90c7502ae00f8071015602b42678035003e1c22055c9bd006b01c401a80bb0156007c5d140ad80b2))) (q (q (ReplayFast.packedGroup 6 0x1d843a38558812b12642f78185027a03cc1a680e301ea05d42ea8465048a03542ae82d50e8602540de85690ae202e2122c33f03fe038c07a84650bde061409e80f3069a0b9c1cc810302ea077c2bc834f161e377439d89950fb61d0c3ad8095067a092412285e103a50d3e2f78185027a03cc1a68399020605d416885c1181e0cf40de8e8d0eb50cfe07180f508ca17bc0c2813d01e60d341cc810302ea0c5c60781bd012a1d0c3ab8e8f1bb90c5e0f880f508ca17bc0c2834d01720b4460b413d8bde06141cc810301c603d4031817503be175409e828101720b441df86b5093217842f184650e761c743ad87dd0ef2074c1a586a1099a205c0f2c1e505ef08140f841e581ea0754172828514a1074e19f833d022a044c2de822104321ab428e8308827b175409e857082bb0bdc24c413d8bde06141cc810301c603d4031852f02ea077c0ec81f105fa074c0aa85dd0bb60a643478bcf13be1f743f181e514b22e243708de70f1a04f41e2834f04321c5c18b80dd02b9074e0ec81f10bde05d40e981850732035413e8a590fba1d820e9c1d900c612244f381d307a2379427b84ab89ce123a1e8c0e3051d0d0e2b1831681c7018c2ea83d10376038c2b882c51ace074c065826e81c7175403183d101c606ec1448101030a03cc17382b503be17541d08b390a410a2651e867d17a20a240a8880081c70f4403185d501c60b0408084fd18fa1bea071c5d507a215bc1e880630baa0d0c07184ab01fd0a2e36083650556311c020863d05160852255c4010d8212dc1558c471cfa18f4146873e88fb16840f840e388020ffc3608161032e12ac27f8bc508fa39f476382a91cca00e41ef80e302c512ae0b081970d82337c2a6434380c60f44200827b02020804079837b0bde00043ed874f106e145453380f30d82290453e81e305e60b6c17c82ab068603aa1e8c0630baa0a041df84fd147a0c2c1a386fb08ba3ab423f83d108a2357c4ec863519990c2e51e84fd08fe0b8633e84fd0d6a120405982e101a201741c442e18bde0d2c1738ab1067210143a183eb12ea29aa138c96707fe259c6248439095633d40a481d30079095e17082e503b207ea0dbc6090add023e04780f4815b0aac0568eb0825b0aac05c81010d6e35aa085c63503ea0a842c480998cba0cb42b740638156018c05c85d50132042c08082c1025a17bc0db800501aa040412b80a10e5203ca0dbc5ef020208d40db8aed055603cc00087db140a2cd46ab865c836f15c42f781b703a609320dbc5ef140a2cd41628829049a09c439c8ec6825b042c08082c10132018c05c85d5025a08d42b8837b058a28143818b3502d60c2c2b88e65036e392c030811f06910c2e414827100fe0364038834884e3348c1858c8282d72bbc73e8aa30d7504b6085810105820264031812d02ea05ac2f5403584e200d20b5c0d5020207b455d87db0f72072c236816b04af07c40d1c5a101fd05ae06a8abb0fb626fc05c81df0baa02840798ae30cc20c5c0d1816b058a095c07f84a301d615bc0628401090234a405842579bca095c07542c587fe15ba0b5c05f00b639f2085c063017202640cf81ba81330b1407580990202018c05c81750cfa12fc079818503da077c2ea85ef069a138c26689690a0a13bc283823b0a2e143c2ed81551cfa15bc01c847d02d6042a25fc0d1129a120212bc4a301fd026603185d50582026426682c5017203ac3438145046a15c423482571a7d02660ba85e50bce0b040c28063017211c409681df0baa0b1425f80f3049e28943e78747098207c411a85711cfa15bc0de81cf02620ffc169809914160a5a260c18503be142a25fc687028a01da25bc1f10b42035203bc9f70ae208d403b43e98cfa0402096c225025a03d41f480630172175408182b501e61b54068867d02020b040a28967080233a403bc1db00ed11362ee85db0431102602887a50be90fa60558103044a35e415a80f283671adc1b981b315661a843198c88867713b42578014840b16b407f41fd8aae271a0d9c6b7188d018e031812d83da023e24a80fe80cb164c07f40638aca0efc14080650baa05d41f48063067603d2031c67d0bde12640fe86b703da077c1a5838101e60adc22686150b7a208c3ae876d011e018c0f8408f838a16ec2de86250c460adc2f185e10aae102426a825904320e9c189808f022a1d6c096874703660814010444d856e178c2f0855703be0e9c22643e98aca0a041df80f500ca19f42f7849903fa05d42f185e10aae07b40ef85d501aa001419d834b070203cc15b83e8889b1ab44e387db08d61d6419f86d906790fa666a83a70fb6271c1fa8759169611b410c86ef06790cee35b86a112d2141415486b708d101962b2828100ca126219cc0f305ce316a162c0ed044901962b2828100ca0b0e33e85ee80cb07b40c28511030a0e740f681750bc617840ef80650ee21d6428b86230c4a16f42dd840909aa09641898115098e199c1a240658f3a1dc43ac8185073a07b428b81750bc617842ab81df0d561f7416185cf00ca088c26a812d06760ce41f480fe85871dc43ac8185073a07b428b81750bc6155c0ef85c3097e259422684b7068a0b141618406889b07b428b8185073a1d6425f8771066e130422689c6897f199c25e834480cb173c25f822308d60192204c6230c4a16ec26181150226) (ReplayFast.packedGroup 6 0x1f6c0aa81ab0bde0e9c0a341ab80d21754080805305e60b9c07982f901d6067409380c1002a0b6c14f81570fb605541b8837b135210dc19f82ee82af26fc000868b0bde0d2c1d883d4828f1a9c35285150c2a186c16a40c181e60be407582e7033a01a40808155056a049c2ea82db03fe0564060815706961a2c3e787c914b226941b985ff13520dec0a385ef074e162c3538bf70526275428a831103021cac06d81ab05e10dce03485d50202055c1a5868b0f922694130805301e60be407582e7033a05541778611149610dc57c415785ce0b6c09380f305f203ac0aa8069020203040ce85d505e637cc0ab89a900c20bbc65b843708760cfc3ed89bf046e17ac626847f01e90cfe57c8a4a82af0b9c17980f305f203ac093807f1abe310404540c1872e1c0c0bf85ef00021f6c35282930c2a0b52034c0f305f203ac09382db05ce0bcc4e2860d070a01a435c85031b8e0a7c00a8461150901a62fe812700d238ec1cb82e701e60be407589c503321a3c1c281550baa0b6c0f686a50fbe1ec407f84590c8e166414880d5074a1a7c1c5896d0b0e05dc0f980c102ad01a62fe82e701e60be407589c503321a3c1c2860d02aa0b6c179806907aa07b4148833f08b203fa19fc5d50c8e0cfc3d6436f83261d440738261131a0602175c2a504c2371a093c12705d50d9e28b847486bb0e9c1a7c5eb0bdd0d0e2078e011c8e078c5cf8492867f0e9c1614127964a049c17582fb1d16233c2cb81ad11a50cae02d8d3c8607126c1bc428181aa0a040aa42eb824e06ea16fc40f19210b5612580d485930e141d242bf81aa0a062cc80fe824f175416d82e705e60aac30188510c0a17dc093828101e607b417c80b501d50a0616d82e705560bcc73982fb016a233a093c2ef05b60b9c1558b2505e603cc08082f901d60664140828b095e281406a80050ec215744fd87db1b8213340008415064e049c2f7428b872e0e9c1ea837b0bdd0a064c48a050009092e1c5858703e60b62122c36f06e231fa120c6c1101a0e141b988111df2117465c8c8b1dbe1c8a11cc49b06c1020e03f808312d9074e0c98d2283531ae440b8552834711941ce86ad0fb61dc41f181a8827b21d42b840e3899e138403040958d821c6a031c70307b1009607986c105b60be415580eb08921c0c4714009801217ac00483e900c6025416080e3004a175408581611ae60a3a085c1f103460352053c49d01d5025601280e301ea13640ba80e908ca002419b81df0baa061412882fd012a16ec2b783f3014e198462c83670f9e312c3bd813b08f5029e312842f08f2147c3f0409584a2061426c85e708ca077c2ea89630d4a0d9c3ee87db0ade19843bd8a590ee20afc1f9870d08f6027c2038a96804b0b0407480e301ea1194004806302ea077c2ea8025000a16e44fb810b140a03cc00a84e5012a0612012c2c101d2038c07a84d90012018c2ea802513ee042c5028015012a09441278962812b1b04155819713da35c2012c2c101d2038c07a84d908ca002419b806302ea175406a80250d820aac4f6863d06f63634145819b072500962f381df030a09444b186a506ce1f6c330870d014d00260ba8009020217942f381030bde038c07a81df074e009426c82450fba04f41ae8973106e275433086250a3e0c22012c00902020a0404a8063004a038c2ea81d3047217542b7423989ce090408183ed04710926100845d155908e606a84e70bde15c4124819d01d608e4267886d064d08e61d380611cfa07c411c848484931b042a78061055237f432d828d0c790906360856f02c2065c2a78e7d13ce100a0e9c06309ce025401286c103a508e63a780011ace03ca0e9c19b09c2153209bc2f901d5002608185ef01c603d40ba800901720b4424c83a708ca1cec3ee86690ebe178c2f081df04920d1419e8137022a10ac10c40098d0e025403180250c7e040c2f780e301ea05d40ef85d50aca126423283a7059208e4075819d0482074c2128429084e1bec1f882f300121704124c73b0fba0922004c3a708ca077c69d8345022e04544b987dd0fb61dec52c8b89057e11ec175832b001109062ea823b0496090440b833d0e461d6428a8976847317bc04a8063074e175401286870932159431f810301c603d40ba81df0472074c11d824b0482205c19e8ee30eb603cc3a38a4e847317540318095004a0b242f783a701c603d4360849908ca040c2128429084e1bec4068817047207c418189730fba1dec52c847b01e20baa164c61514e509262de897283a7119420484db022609143ad8783068a170c2624025812a018c2ea83bf058204040128ee30702205c28081db19c215d416f831b10f500962f78095077e018c1608101074e038c07a849908ca1ae40ba81550bb6177408181df0baa03cc124874303a60b6c16a82c9027a1cec5c4856300490b5657788170ae21a840de87fc84931d5c6ee85610ac6170436241d3874e176c2ee85d516fe11340e9834b0d42133412287dd16a109162328b890e76158c2e085bf087a18c20e9c465059e02dc09e8b8906861cea09ec75b0fba074a04ac1030bde038c07a817503be06141cc813d01e60b9c1a68095077e05542b285dd0bb61a3c5e789df0fba1d1c5c48b7f004213aa04ac13d05ce03cc2f78185073205d404a82810202159400087650fb604040c281df027e)) (q (ReplayFast.packedGroup 6 0x17bc00f834b071228ec26b80ea80ef06140f28603051219f40f681030932336c13a81f103d2035425f8077036e3b1c0fd86971321085e35a805c83fb0fec03041e580b232840d941d3870e0c7a0ddcc69030906ce17e8d870309068e0ce831482ef027c05f408181021bb20acc0f508ca16dc00481df0df21cec4e387a10f060eac2e580ef09b6085a014c02901aa205c30584fd0d6a05646078aef0ade074409e832d1051056633e81030052035426884fd01ea119440b84cd0b6e02e4168871d0ef20564079838703c9056607a8465020616dc168871d0e861cec3cf85ef0012077c163801d16fe05dc30a8d2302b203ba0bbc60b0d6a196c53982a7062d00a62bc8095030a18842ae84d109fa03d42328817047613342db800903be05dc39d875b0f3e1724715841b0cfa17bc1ce81a30446147c01441318aea21ec172409581aa04c404a84fd051d05de33e8102812b03fc09b86030df6025423e413781fe164c05c413181fe1ad4098880d06ca11f2098c19d0a020f9a096c9b3093100a62f781750012172c11085c903be03bc20c802906a22d6c02240b581a627dc549840107fe018406581f304b5014e3ac8b4b09ba11b425a8297063a088c1a2402589b232ba00ec2db05ce06ec336805302620bcc012812d01aa04dc00e806506e9007647186c1033a04b41558c4700ce351c05a862f143e357c045848d09f2007402141378cda00940f68679020203cc34085ef16b211d2096c2ab05b204ae5898de3162a150a012c1bb0cda014c09882db05ce0bcc004802505b207b409681b3020205dc09b86151a4618d44c480e707660cec095413785e60b9c16d813100a606ec01282d90cda07b407f82ab0cba074c22f8435086611fc09b41d3881e16120bbc2d90556064c691865d01ca111c27a85ea825b0bcc17382db0262014c0dd802505b219b400485ef02ee311c0e9812c82ef0e9c0f682ab01e61adc080872906b232745ac8abf0c2a044428a865d16ca16141938435162904b633685ef074e0bcc17382db0262014c0dd802505b207b417782ab01e60ad4623866308d2273c1ef86151a4629b42198cab086a05fc0bb847f0d0e0c9c1b0812d0a2e11940fe42d98556238c56880b51a46287c4dc40258cda03cc00280250bde1ca40dd866d00a604c416d82e702020b640ce824182ae090447142d983760b9c33681010d6e17bc16d82ab00a604c417982d907be0f5c0c982d485b319b40f6810105de0354002800903be0d2c24c83a70aba145c66a87db0eb21e741fa8ab7022a03ba16ac6b7079232e41dd86a11912322a012c66d07d219b400281bb05ce002402982d3004a07b2169c9890bd50b2e27182b08593166406a4293885a20ec18e428b9ca6161c0f98236837719b40dd427989022bbc165424b9be60c3a109c1cf03e6084a119c1cf03e608ca11bcd5f046d08e628a82379da60b620d5c681001104ae09581808353187c2d34067858a2a8c062806682cf185428a824a82af1ae46e386a1054a205a019c167062600cc08b84bb07061cea060cd5f17bd018e577896909c5014e09882db05ce0304029837905f6018c46786c105d6055c11c4063964a014e02981ed01fe018c09bc49506c1018e17382db026203040a3805303da040407982f30556175403185f90bf606641458367157e0d64054406385ce0b6c09880c1028e014c0f6813702020bcc03182ab01fe03cc0ef83750baa0bbc16881a90f1e1b7c28989a50fa209e41de86a2835315ac2c981bd01aa084c64881f303ea10346418083818a022a029c2e705b604c406082f300c60dd41558eed00a6238c0ce80ff07ce19541bd817f0776020c2c980d482af067418a832b00c1053e502896c828f0aac40886b7059104de20980fe826339cc09b80f28183018c15840a98d0217ba034c03b1921018e1bc806906c2018c17d8e73018202a4428412789e21202060c2db00c60bec060806906c239cc09382e705e63a2c190819d0262183c3068461035104c60ce8d690b2e234c63f82a504c239c46f783d503e60ffc03a817b0e690306034836100c60bec73989a906f202a6250832b119d01a61818063824e159416d82e705e603cc15a82f901d6018c155860310a218142fb810103320a2c177813101d6077c2ea81ff00d21c0c2f7800106b22a2c64e858b0fb62afc3e78167043e088c11086a513aa1d1c18483130b8a1bf438f873b03920e3c054870e80d3066415585d507aa0f741a583710c921a2c55f85ef0f9214542c589a506de0874352801518720012031c0f305f203ac09385d505b60b9c179815500d2040406081ed029e018c0c98199002a26a414f82ef0d1e26240a387c9134a2d441a7414782021a2c11b834b0e060f5a031c0690182053c08080f3024e175417382f3028e1f6c4df80010d1617bc1a58062828f01a4060814f03da04040aa80f3056a049c2ea82e705e62b7c0ab83d9028e0e9c2f7837113521a3c4c4835c828f051c0f641578baa0e5c3818bcf0d4e1a944ea85ef02ea145c30f82ad06260d645458c9d0b1626a438987330f9e1f04098874716ea0b4a0a3cbcf0d4e0d9c0ba40c180d204040aa80f305f203ac09385d505b60b9c179819d0182005414f81570fb606ac1ea8397028d06ae17982e70baa03cc034810105f203ac0ce81270182005416d829f02ae) (ReplayFast.packedGroup 6 0x354002855d02b100de2d980fe801b007c00682ab006e180c5598057003e1adc30184491669015e00f86b701f100de006805701ba037c077801f0556051c192801f01f600dc24c867d0d6e32e427a82d509160f7c4ec869d08fd03ee00f86b707ae0f74406869d08fe120421980fb0cbe1c1c24840ef81ba089206fc0dd092e02ac06ec057001a037414784fd17a211fc40f8eac81bb007c0ce81470481025604a801e80af007c00682ab0d6e015c04b8a05002a0894072817f1bd5015e006801f0d6e037427e80571566117437d40dd801a0a3c00f8147064a0b62047c70307b5003600681fb0561018e03280d4801b055c03781ed011e01bc0aa80ff05920ac433c800d04fe018a006c06f03da007433c80f3093201bc075857902aa03fc22c82b503fe1a3c0ba800903be145c33e8a4b0bde1f743ed87df074e15543a38a590f3a2d2c3d88b0501ba037c516864704d203bc0d7800c819b0c6c0cc80cd021d01be116822100de12fc13a406f893219e4037801d0cfa087c3ee8a59066229f459480db03c6301c2478e0115ca01fc27a427f8c1e2e9c271427580de125a116c2750b4608b213ac06f1d3d08b60378cd28447239c2d488de844301bc112421f9a82145c77e406f8562069c00f86b90cfa055c110819d043e0cd40378b1919e1087e10f801e82af0ac41108223003e3be434c81568447007c0ce86b90aa6153422389c884430ac414781a7803e1ae427e847f086210040d3421f863609fa10bc01f0d720a3c18d819d04fd081e57f849b0b4624320fdc01f07022a020d3c9c50df5062e0d686d08047008c00f4187898a171c1a2405d96d6115200fc05d030e007c055418780ba007c24b411391d2167446f409b84da04ca02ec6790226094402e8175034e19f40c58103003e03d435a86030052126423286a1069619f42f7818503be303c0c381bd01e628a43a187570ed6377404d8ab7067a158c2b08117043e171c116851d0751069e08981a7026f04dc06a41a78226007c02e80b901fe16b40d381f083d726944ba81d31a9e15f417441138cf2044a0e9c9a512ea1f5c61a844482270ca402e81fb0316180c0e984990cfa2924297801f040e22040898465093630c44ef8d4f0fba1d1c39d857b0ae22d14474411390062484470891f1196359467b834d06aa1b744ef87dd0ed2044c08a811703d60a4c1e3420780ba061c0fdc1fb06020ca20fdc1d3128a19f4524801f09320fe424d846514e2237a0e9c05d0d6a007c0e986030ade28141478ed101820cb409241ef934a25d46a789ab05d1079648e85a9120d074e00f8141034f0a3c50280970181062e00e8cdb0365061e66d848882ef0bcc00e8c23036505762108326825b139c245405d8cf20172064c2510d4902fe4d2897513aa286c3eb8207153902761808aa680d70e0c0d4402f805e18aa02ec01f066619f4158805d0c32007c035818501fe17bc548839d0fba1f6c3a38a590b6607c42f7810302ba035404e81bd03b203cc00e86e4813b0d0c0238e3080d7007c1578c070b5e23cc46f8ee50fba1d1c7698985037a076451388c880bb007c5ed815480af204427e8bd108fe052c3fc855307d6192c2c2401f8cf201ac00f80f3030a00240ba867d0bde0adc1ce805701aa0014548855d06aa37043ee873b097a126202bc06b0cfa17bc00f818500ba015c24c801d03da145c1ce80f3069a027405f8235181e06f4502845f073a0d3415b82cd18f61d0c14889a5140e197205fc68f0d561f743a38b3a813b07b428b839d069a0adc307860312d21a3c5b986aa80d701ac479806b00ae33b2035c01f00ae01740358603046a0b1433e8331049a2bbc5518e7d12d20322035c01f00ae0c3402e856508e219f40bb839d030e0adc1a6806b03a604b43ee87db0fc61d1c3ac86e1144e0b3c01884a519b20cf40c581a7039202743928705017d074e49e818d8b5e242a0c3c01f00ae2fa20bbc8ed01c316bc46f409b822a0e6a03bc2a11a2d017633e801f093201dc00e801f00ae07b42388517030a17bc1ce80f3069a20fc02e81ef0fba1f6c3f1818d14b20fd4370809b02ee061c070407788e2007c02b867d09320c340e980771102292441f87dd0fb61f8c3a38a590eb21b840dd84a5066212841418141119224340ff83ef069a33646ea82cf13822b1c3a0829a83a7145c03bc9370b52242a02ec18509920ce202bc05709fa017403b848108fe033c4088a3d05120b8203bc05d00ae13f4271801f09fa120403b813991a216a446440778cfa007c44086b5003a02cc0678811147a0d2c54d82cf0e86196c4d28b0280bb015c27e82ca80af015c35a84fd17a2017403b86030d421c64607407789fa11fc35a813907d63ab202bc01f00ae09445e881d30cf203cc07581850dba01da0e9c01f01e606141a682c280af13f423f801f17a201040b9817d1d9a2e8461e854b0922357c2928c95055e015c55a40779b5e36240d685150da1007e00f83890a0a3124112801f0712085c00f83890a0a2f4423f869707ed007e03b894d12d2007c0f280d103a605020f2c07709fa08920bec433083901de03b86f502fa0ac203bcc490449007e00f82b1003e01dc2298811061501de00f80b9044a328417b401f8cf205d403b8155030a0e845e787e30dc2007c0becbd101a62714763401f830a07940f6867d02fa)))) (q (q (q (ReplayFast.packedGroup 6 0x357c0a38a14815b03dc08080f300021d3c0328a7d1652036c0f1848f015a357c66f8a1d04bd051e22e854081931f342a685490336065c22e801506f60184114814680ef2ffc1a4406580ca03dc080824f01e6055c07b8065030a07b428d8101049e03cc03b85ef035625bc3e787d50e8e296437089fd0a32094419c80c9056a027c379837e82af1f6c4df8001042e17bc340817480ef146c08081df056e0004548839d16a61d3c3b284411812048404f837e80cb0ac407b80b900ca03540f6815700ee17bc34082d102ea03cc08082b501fe17ac2698ac1131221e439787cf0c4a188c236846b0e9e1f6c2898c3f008a0704209856a840b10bc57b830880ef03dc07980b9020200043a78a8b0f9e1d1c4c587bb037a07c403b8b2882af02e4080820502ae07c211dc0010e9e1ca42be8b28845b02ec08041578556055a006c00d04e1088600684f6843f00342794217801a0b5a007c00d001d07ee00682b2829b00340a641f7801a35a20dbc00d079906be0068610834f00344104145801a0512080c00d0201068e00688da831f00344544189801a249a0c3c00d12b905b6006895282d300344a0415d801a0e320adc00d1295053e00688c2828f0d2403c848e8273132c360812d09ce15342a48b8d0336116c4ec804314ae121a099cdb111bd046e360836503460dea07bc0031ced018e360862f0cb2196c22d806280ef078c056401f801a245a001c2830006007c4a38cd3121a129c44f804b80d212aa00fc2b1001a050400f8003009603dc0a2822519220394207833b0c6a01da07bc5eb01ed03e64d283a113fa1a944ea816906fd03de29781391ab211d4074868b0f921f544d286e10b52237c4798d5512222a7c64e8a91191a275431280f70265013e265854b02da0c9c23a844b130611fa025c1390006007c0a081ff0bd600c60068905104223c468982b7069a056c5488b5313aa046c6ea815f078609b42bf873d0536012c027803117b208f206ec3a10ab1024e0068b3c803f050400182b1003e020e11280e5012e0cea026c00d19f1007e00f82b0804f17ac476401f8052132c36084e7035a056476984ab01ca152403c845d02b9000e09c81410006009c66988fb128e056470e801e804f0504001894719a62434253889f11c603940bf814e800704e407d85a90106000c48588f309a60bd2001c2b10a5e020c2d480fb028207fc09c802908e2056447980e912220d8c4b780270f9e144c3a38002804f25bc3e489a50fae0d8c3e78747004e1f5437087d10f42155c06e87150e7a03e4135804d082e063c4c085cd01ee18943118a9f0fca0a6c01a8a2a810716a407d8141027200a404982b10556242c0ab822513120c940728c910c2a11442068a6f010613d2049c5a90562003415586c1026206b40ac80930f921a2c1e9834b0e060f6c0cb8d2302c200545678c390452184a049c1591222155c15a87ff026226944bf89750e3a115c5b581470f9e26fc3a38b9d072e0e9c47188df112e2b6c04984b30b4a0da40e389d08127155c36082ab1302173430a821d159e30e41bd8092828f25d44d285f1028d0566769862d1626394c5378c831abe1ba20abc5d5025603a20a3cae105561b0409886890d1613741a587ff07a6096410c845716d60c4c21f851d0e061a8c1ed8615085e066c56885fb122104c62ea80e90c5a2b4207dc00d0b52245a001c23b038e0d7c5e28bbb0166000c2b540f98e7a1df410c826b031212a206ec7d7085e1e2c23c408f80f60602011c19b0045018e151801480530ac401480ab092e00a604780b90052018a05eca8717e902561b584e9017a2b62047c0291ced01560068da08053003402a80f501e6040414782b500de3244036803b00120b44014406f85ee02e202ac1e5051e015424d806d19922432036c62d05150156006828f1632126c48b890d066603a42ab8c9100760ad4014c0250955008e1b8808e803f003447d894b01d225ba006c00d00aa007c06e80f90d7200a4011821680ab007c014838101ba03e43018ee3102e0aa40ed806d026100a600f80dd01f200a402a827b034d015606e80f9005229fc27e800d00a900a600f80dd09321ae433e8679001a00a4037815503be07c407981750bde03d434782b708ca025426688170476166c1d380d5051e067407f85510a2a056435685610ac61f6c4d287590ee207dc21e8186812b00a403780f3003a0a3c07c80fb138a007c04a80dc81f7037400f819d00de03e433c800d03e2055435c867d0bde0adc2cd80d5074e1a3c35086fb0696154465385150aea1ab40de89ba812b1ae4218402981ba19e407d8175012a00a40a340fb801a055c6db800d01f2180c07780fb0936067e2cf890e82af037400f828f033a03e43018726828f037400f80f90c061bec22e86b90d42346c3318d5f079e1c8a07dc59f123d03e607c801f01ba03ec0378347028e267c44f4147801a03ec00f80dd00de0d1c2d5888f094e22c207dc0f9001a36dc2d58c0481bb03ec00f80dd07022f2411240fb892e02aa077c1b7082215ba06ec0fb01ba03bc00681f1028e00de01b8154828f067c00f40fb81ba03e605c800d05ed03be06e80aa80af015c0ba40dd803e01bc06e819f092d037e455859f11a50376006867d01ba28cc06f8ccf11cd037e33e800d199e16ac45640dd801a24dc2d588b680af) (ReplayFast.packedGroup 6 0x1f6c008818515220e742908629078200ac106873d04fa0a6a008c03b0bde03cc0088031006a00a40cb86c1020200043a782b701aa149c01f828f155a039c04a854d08ba0aac27c821e807f149c0cb86c101aa0c542a684ff164239f40f8403b80e6021c089803b005215940008765149208ec40988fd012604fa01dc087002200d40188029022600ec06f80548077065c3608471007605b429383150a9a13fc5e282a91cfa00fc1a5879b091d00fe00f814f007e02b201dc1970d82149c2a684cd0f0a06f40844011806200d42978029002204040ef80f301aa17bc15b800106b21d943ed803b02ba0614028839d16a61f5c54880f50242148464683c10056001405981bd02760a442bf82190bee09bc13184dd043a099201dc029006a00c4079810106b20adc06a805701ea136401d4095964207c202bc0350d8200a401880f3023e04041ac82b701aa120423f8bb70f9a02cc2008043083e0b3c04a87490e861d1c0ba8009000a1e843e7855d1bba17242598690807700ec0ba8009000a015c2ae84b880230044039403f856e069c076803f0e9e1d143ac81cb14520b3c55b81bf022e0d5c4e0411f978a0aa427f88510076198c32d84490c7a047c2a38533051a01041ee8dfd042a058a008c011010d047e5e281571cca0b1433184491bca14e44ec848c8023004426680350052044c3c281bd01be042627f88008023021c0088073819205b2008c07300220cd406fc23b1b2500466ac8031090202cc4408a49059e2b643a1874b134a1d5c41f84b1095a279433488e90fee004446e407380e6021e469859d119101ce01a802900e6007c04380cf89360622043c01f010e02b6253818e810f05b4033859f029d01ce01a86c1005201cc19a8001051e1f6c0ce854d0a2a00ec1d186a280e71b04014848108fe1f3405989d9002a0a8c043813300022a7c3ed85d50cb6185414686a30fde1454039848c812b17dc31785d30462347a043c007061e399429e4031806a00c4014804b09ce0a3c76984ab046a132c03c832708ea3aaa041c04b051d018e0b285f71a8e021a018c5eb006a00c407985ef020214bc02ec0010fb61d3c15b83a70e161ca2028c10100021f6c3b28359056e077c0c2809508ce0e74548815f0786275431481a0806301446e4863f006a014403180310a5e11d419a80010fb601746874031834600c40ff81b680bb00043ed874f056e29244ea8c3500b9018e0288dc900a2015401a84750d82139c028806300720a3c19a819d056e00041ac854d0e9e133456c80b30886041a031c0350052018c42884e103361952031c2ab006a1b04623863d051a238c147405580aa0622028c03500a2018c2f58101030a03cc0ef84cb0bde0adc1ce8b710241018e2f5806280cf001c551853c80c7014401a84cb0052120427380b300c6019c55180df036e356444082cf0e8639944ba830f1b2a16d4608406790a2052c32a406389962edc27384811a3a123a028c139006900ee2fb8062806b00ec055803b03da020c08084d301e6077c01480350af21594028823503da145c0808067049a01942f7800906f6262439786150fb61a9c1cb8235140a0e2c2c3845f0d9a01840dc83490246047c725406783da03cc0808b5900ce17ba028c185144a1f3c3ea87470dc2037201dc49700a2242c01d85b5116d00ee0148035010600ec02888f9119e051405682351cfa05a41b18a050d020e7c21180150dae1ce455185d51c3a1a2a056c03b00a223e44058169119e00d42bc80290aca239473f8001027e1d94049c74701b9014624b8093005200d411a808300760514502839f08be01443c886151312175409e8e2480a3134c28b8ea1046a39f45028681012e108c00a86d70e722a8c0288a6e8107020c12680a58bd60cc2041c0830069019e11a837b1cfa0aac5028681012e108c38180150dae019c0c8816b0c9235c2033c2351cfa016c1c5868114de1aea028c6150a6d00ee24b8051049a00a401d803480cb05943c489f2807700e411a8225066228141bd89d70e0600ec2f5848f09ea05e40c98349020e1e24067880080a3125c0148035046a39f411289d7064a0664067803b021100d601a80ab006a125a01ec1e9057500d601e80f300ce0cdc06a81ed03be04042388681056a05d400480050aba262401a87dd0fb6296439d89bf0f3a2b8c1178b9300ca172c2e480510e620f945ee86f7014a0bb201ac9890aba0ad41018adf0ec208141d682ad00ca1f3c3e887470e761e8423785cb006a08fc1b482cc80cb2b8c117806480cf07b42f7810100ce0014394406786ce08b201ec03d072212840cf832e807b2fa4026802900ce0514056833102ae0e44340803d0baa17ac28b872f0fb61b9a01ec40107fe2a8c23482a700c2048c01e822480cf2fa4033804c8193167400f4067805203240d5840106f6089473e8325019e0664240806705fe133427885d5072e1a243e48323072106ae01481578f86381a064cd19015b0e44250823b121d01965c982188053055c07b80f3020200a412781df020202e40c2863f019217bc34080091c3a25ba014c06501ee02e436082f7015a00a42f7415781ee04da0a3c64f0a95032615b8001073a1d943ed86a714561a94290815f0afe09b40e281c70cc900a601481ad0e06046c76981470192123c27d84ff080a01cc24141478556)) (q (ReplayFast.packedGroup 6 0x22cc15e824303d61f22012c00111ba23d415e84650b3e2c2c45789f511fd005e0008021149239dc00b8113004a00a43e48c531396175426682c518ca1b6a012c00113ea007200bc0211d25004e00980171b25004e0108a49004a005c23a859d00521d8c00987db066a0ccc61888f3120e358415e84728027353c3b08cd70c522abc0094029934a25d46a78cd70afa02746e14017800200942658c49002e39da012c0211492000401080250b3a23cc46f890b02520d4c61882b8804b23a447e8d450a6a24e2011c001033a0c6c0864021980e000473b80a1003b2ccc028401b8002114c6ae8c7e802f139c2658bb70902122c04080428027057c34a4011800207540e68bc503f9001e00082ab07720c646e7870113e2117427d8e6b05ba065c3e68cbd0a6631c2001c00101a231242788135076d000600e8001000e061407981df0202000c2bc8251057604fc0f1874700b615942c381e701b9001e00880070052235a008c011000e009a008c00105ce03dc00180110aca15e4003801b0bd60abc0ff80130b5e1ffc15a83a1057604fc29081a50e8e02fc3b180dc802700441b1800105ce03dc2b280030af2001c40c8c6b027e0ad400b82bb0e8e296401080131462027c3b180f101f1006e00082e7003616bc01a88de8037001c01a88ec8023000400389010b5e23ca001c0070002004408081df01e60614127815501aa186c1288463002e258c0598477099a120407a4001803a000c00081f1000e00da000c00301e6015c00082b503fe00c402d8565007a001c080805d0d020b040ba801b0a3a147c01580f509b2313401289fb0f9e15842b183ad0e8e011418980b70e5a1c840118ad88057000c003803d00ae016c0188001020203cc34082c102ea006c28a805d056a06b4015818b048a123c381826f00f20954577401b800e000c02e815502022b2401d84cd01ea006c0d68481048a1c0c0c580771c86357a02ec615071616145378ab5081e320c6af8703032e0364047400180ae000c07985ef020200043a7872913562ca2018c003000e017434785eb000600c202ec03d0a5e000c07981010d0201742f7405b800e0ac202bc003000e0a02015c245033a0c94187802b054a075c1da83970e06357c35289df0fba078c52c8211017a03f42468d7f08160312018c0f30062040201ec003000e03cc0f68101006a17bc34082c10d1e0b4a018c7290bdd000e0038003004f061c2d7801e8037006c119853d178a1804577401b8a7a11fc13c81f3039e35fc20081ae800700740138891004e006c00382af0022000c01e8007008216bc44b849f120e06b476980351392237c12287030d02244471f85d9006213345e28a7715de145412d81f31a1900c601e8011035a1c0c01680771c860052013c01b004e00a62d788c8804f00a400d8007002200f40018057055e3b4c02d80e1079616bc01887c9134a019455a80270c2a37944d886a280cb31b411b403189b22a24018405b8e52059c05d4057807a00440018007035a0c3c06082af053a0c940fa8e70805300f40088003000e04b4255840d081e379406082af004f0c9414f82128037001c0148007004e0044001803d00ae352c5ed819d035a0c3c12280390e06030402d822900fe0d2400d812f015e2eba02bc03d000e235c0088003064a0b7c5ed819d061e00d406083b511d9009e00388d7007a14bc02e8026807b013400e8be9000e3a7c0c685af006a0cc405286811d82134c5648340806b0ad40008b6680631a04488402b833a0c941254029982a2292011c369039100466038007803a00a40088031006a008c003802b051e149c03f819501ce08dc2468c6d008e00e40da81070b0e26dc0a981470a9900ae5028d23002a113c725838b012e3914014802b0c0a100c59b402b813200a2003ca05046a3b4c003807f0a4e0304247804102e605ec0b7807b0b020194015807103a22f1413780610442054403b402b8ae2042432a40079da62814691801512da392c04b80650442001c01588510c0e070a015ce431c8a025c2c38eef0ae219740ee825d0a8a01da003ca05002a391469180070a7e0392011c029002200d4011802b051e00f4302852700fe3b4c55682370806192c2b9858714de07e201ec527032e01fc36082370a9a31b4077402b80461b045028015089e392c0928097065a2cda011c6c1140a08d40118d23002a25b42c382a3012e3bbc00381630299008e36081970a4e15342478bc5021205ec6fe4011806200d4014802b01e600440c280d503be040401180f508ca118a011c1df020200f4046802303e100ee33b86a28057021c015803b00a3243c01fc5b5117500ee599802b806a00ec4878db3005200ac6c9403b802200c401a80c900760a3c01d803f00a2129c3ff83a106c6023415d84cd0afa258a028c59d112d00fe5d58894807700a4015803b08ca126c3ff846311e500ee2ce89068057019c011c4fb09fe39f2008c011006200d401183b300560a3c29381970d82039c556854d030211740a4821e8057149c0cb86c1062a15343b78d708047004401a802900460a3c360819d00920a8c4f68dd8804700d436080290046047c12286c10f9a120400a8703054604140b183d680471b0408d82ab023e1f345db84810046010c31c4011806218fc01d810103be03cc06a85ef056e00041ac874f0eca) (ReplayFast.packedGroup 6 0xc003801103da06140058021002e1b4c3ed872f0baa016c01f40178006001c0088251030a00140058177002e00242f585ef020607bc3e48c52802f001400586810049004600280290017000c00580b900220bda005c00b0449004600280110017000c037800b00aa005a002c003000e010401e801b01ea13640188009000a09444fd401b800e000c00e803d006200240028989003607b2018c6810006001c01e801d0bde00d407a84d9008e061401889cb00e21f3c0f88a5904f9011e001801d00d207c401e803501ea17bc06a804701fe00e400181e9014e014600386c1001e067401180db01ce2904024874f054626fc50b83de808f000c0558035800617bc01a8041030a2a443ee8a590062000c0c2801d00e209f40f84035800600140208185003a01c40f885f70c2a17bc01e80470086017c01a8ee700a2094c2e9855f050e122a023c007000607b40008517198603aa01ec5eb000600f4020c003003a01a4085403d830a17bc23a80318006001c00480051405007600181368033000c0ef40078202000e003801d00b2050400e800700b20ac400c801d00622004001805b0c0a014c0a58041000e035c02b803d00e2008463680470c4e0a542c28781092d0066003828f0032007603a8c071cee000c020801c80c321440b0404380c231fa020c03100b615dc428804300a50066003807700230104769806100e600440f98a6f143a006410a8d5f178a1944329854880ef001c1124075800e0a3a006c51f075e1a9a003c007001a007c157400d800e0ac2000c00d000101ce042800080e327d4000406981420002033c0cb0001019645f800080c3114c000405d90c2000202dc9f70001016603e800080af33d400040559af20002029cce9000101461158000809f0804000404d93de0002021c0d3000100f61bb800080770db4000403583b60002018c1d90001009e18c8000801f0c6c00040078002001c00f8039003a003c01388610002007c50289e7046e01a45b680c30c6a39140a188510131009e0008d6701a209ba007c00f000e00040068496803f39840004007828200040038031009a001e007801f0002060c0038ca31cee079426c806d01d2009c08c40318306015200fc4970016001e000800306da007c7438007055d007e0008007000635e41038bda801f17ac0014007800e00e400080031af20db424b819d0d82008c6c680e70091001e00080031af20c6c1b68267092d000e001801f001e001c001803109360c144584031860a22ca015c001033a0e5461380cd011226a41fe400f800e000c56a800100060bcc007400780560a3c000802b006a00c400382b0805700d4015800700060bcc00ac001002a2f141be8d26806b00d40038d930b2e2f6a01ac02b000e000c179803b006a00040ec82e301a631fc02f8aec8077195c0004035860e163a013c51501c9001e0038003003f007c6c38059004e0c040d840278306000200fc003060206ea005c00b0001001e003801f004e0134003c001006a1b0400182f3000e2b540ce8039021a039c02482a307be0f741a58201072e08241f34007806a000c1798037000e323c1838898800f000401b82ab0d82114c008800718e232e403a8197062a2bb201bc001033a238c133803702fe0eec100845d125e0f9a01bc0010492099a01ac0031aa200ae0008497044a31244b3843915d9009e000849b094e06241dc818e802700044fb8eb30079000e0018027002600ac0128221000600ac00f80cf0026008411a806109e200ea015c00301f6056a001c013000600dc01a80030026009411080370056004a01fc1451d4900f600089f715261b540fb843b0082018405a826104ad00de01b801300060abc01e8000806f000401b80030026008411a806101a601f4137800c806f00040018013006e0abc01ec6d500f900ee0008c4900f900de0008003004208d403080d3024d00d600082af051e00c664881d9008d00a611a802100c200b401c8028805b160c00040298002033403e4025804202440b24003856200940748013000600a401887650fb6088c651802d051e0ccc24b8c5301da00ac29787c914921d5c1e083c313d21a9404d8ab6806303a44df802d0d1500a60128221005100b61118353194500a60008003004a03a400982231946314c3e489a500523b4c2658c4909ce11fc027845d080900a61128aa101c9000e0a08003092e000436082ab00260c6401480010402125c14786c1033a117471185528057020c24b402984ce372c3808041032e32e42f64003800600941104003800205041558003008200a4112821b09961202014c00100263acc0b886c1044900961588141004a004c0ac8496804b004c0128141000218b40ac8a05141229bc1c581451a2e032c107820b05c5009601282b0802b00042298011035a0c64624847f008205f4016801503ea324a012c013004a050400085fb0c5a025c5028a6f07160054063811c804b004c0a082ab02b204aa010cd670001005e000831b001d004e0398c070c7e004c0108e771492005c47488fd06a60af4012891f09b2090c2868d610f921d5c0e985c510490096000890f094e228436a803e802f008452480131cee005c012811306a600ac01487c90ec6090c62989cb1006248467b824709be0af43ed8053161500ae000802506a618fc2db89f50b3e))) (q (q (ReplayFast.packedGroup 4 0x11d405c80110206005c0c28027003600540f6401b8012001c68a885c802f001c00480191406326c4448115022e01ac28440118012001c00185d50bd2016c05c400f80060afc004400b801e00aa004c00500060552002c005003a01640038003001603d400b801b09b2001400e805d0022061411c81190046002200bc011000a00740168021001628144f3805d002e0094110803b0e06189c09180d900c10096008801d000a1a04031401d800e000c00e8251001600141478011030a03d400d84d9017203fc012811913f618542d681f114de08e2012c003000e00740058005051e00440c2801b017200242ef806d0366008c28e851f0d02000c003801d030a002c07a801b09b200142bc863f0bde040c0fd89cb005e1f3c52c82768047000c00380f509b22214054401d8006001c00e800b01ea006c26c8465051e003c00886c1033a0a1401180b308f61dec3e7869106963bb41ec8267054600e46fa804880470674007810f011600e402488e3076200da00ec00b051e001c0018009000a0044098862d0baa1a042f780390036002c07a802300a2039c0f180490c6e16347518d1b046211742af401b80160a3c008804b0009005e008801700160a3a00bc4e70d82003c0ce8aad0a9a1174071804f05523bb2008c0030156002e00580210086) (ReplayFast.packedGroup 3 0x34016801581fe00462d981f0801b0014158400b8002001c0028003058100063408009000e006400185ef002200340f88103074e00040c281b306a60a6451781e117f21d9c3b28763043a29644df8759134a2e143db8a45156e275461f80db03c60444051827300ca011407a83e100ce02c2000c001001e003401c801100160162000c003002207b423a80ff092a128c07a800101d500460028a11001b003c006801f00b100363408003001200640038475017200442db85ef002a03d42328c4d0f9e1f244d2875702060e9c00d8c5512e620dc2ad800d13aa06a40198733156e0d141ad8226802b003c00280030bde)) (q (ReplayFast.packedGroup 1 0x13644fd83a704a217bc006804d0029003e000800f000a000c004800d01fe004c0084017800a0004003800b0006005c0c2868f14060d3a00bc0030012) (ReplayFast.packedGroup 0 0x1000a000c004800b000e1a3c00b800f01ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474028 : (runProg 6 (evenMask 217) (s2474028,get4 s2474028 0) p2474028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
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
  intro h27 h44 h52 h58 h59 h61 h63 h64 h91 h100 h105 h107 h122 h125 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474028 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3916 u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,Z952,Z1736,Z2786⟩,⟨⟨(R u71 Z312 71),Z4006,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1146 71),(R (R (R Z2166 u105 105) u108 108) u122 122),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z559,Z4098,Z559,Z559⟩,(R u27 Z1382 27),Z2369,Z3415⟩,⟨Z735,Z1520,(R Z2620 u59 59),Z3735⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3935,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1019,(R Z1901 u69 69),(R u63 Z2817 63)⟩,⟨⟨(R u1 Z377 1),Z4026,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1196,(R u44 Z2240 44),(R Z3210 u122 122)⟩,⟨⟨Z610,Z4118,Z610,Z610⟩,Z1416,(R Z2404 u43 43),Z3489⟩,⟨Z789,(R u63 (R u27 Z1541 27) 63),(R u52 Z2657 52),Z3806⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3963,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u6 Z1067 6),(R u7 Z1978 7),(R u52 Z2860 52)⟩,⟨⟨Z448,Z4045,Z448,Z448⟩,(R u57 (R u27 Z1232 27) 57),(R Z2299 u61 61),Z3310⟩,⟨⟨(R u6 Z651 6),Z4145,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1452 u61 61),Z2470,Z3550⟩,⟨Z854,(R Z1609 u64 64),Z2707,Z3854⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3988,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1103 70),(R Z2060 u100 100),(R Z2910 u116 116)⟩,⟨⟨(R Z496 u43 43),Z4079,(R Z496 u43 43),(R Z496 u43 43)⟩,(R (R Z1318 u89 89) u122 122),Z2341,Z3339⟩,⟨(R u7 Z695 7),Z1493,(R u57 Z2505 57),Z3613⟩,⟨Z896,Z1640,Z2759,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3922,(R u1 Z16 1),(R u1 Z16 1)⟩,Z972,Z1747,Z2793⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4010,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1153 71),(R u107 Z2214 107),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z576 u108 108),(R Z4104 u100 100),(R Z576 u108 108),(R Z576 u108 108)⟩,Z1386,Z2376,Z3424⟩,⟨Z751,Z1526,(R (R Z2643 u113 113) u116 116),Z3756⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3944,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1032,(R u6 Z1925 6),(R u63 Z2824 63)⟩,⟨⟨(R u1 Z386 1),Z4030,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1204,(R u44 (R Z2245 u43 43) 44),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z618,Z4132,Z618,Z618⟩,Z1420,(R u107 Z2419 107),Z3500⟩,⟨(R u1 Z802 1),(R u63 Z1549 63),(R u52 Z2661 52),Z3824⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3971,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1076 6),(R u71 Z1994 71),Z2887⟩,⟨⟨Z454,(R Z4051 u100 100),Z454,Z454⟩,Z1281,(R u125 Z2305 125),(R Z3314 u127 127)⟩,⟨⟨(R u70 Z668 70),Z4150,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1475 u89 89),(R Z2482 u108 108),Z3568⟩,⟨Z868,Z1616,(R Z2721 u61 61),Z3873⟩⟩,⟨⟨⟨(R u7 Z292 7),(R Z3992 u100 100),(R u7 Z292 7),(R u7 Z292 7)⟩,(R u7 Z1116 7),(R u57 Z2074 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u107 Z513 107),Z4084,(R u107 Z513 107),(R u107 Z513 107)⟩,(R (R u27 Z1344 27) u59 59),Z2348,Z3375⟩,⟨(R u7 Z704 7),Z1499,(R u52 Z2554 52),Z3619⟩,⟨(R u27 Z907 27),Z1661,Z2764,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3926,(R u65 Z22 65),(R u65 Z22 65)⟩,Z998,(R Z1795 u100 100),Z2803⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4016,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1163,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z580,(R Z4108 u100 100),Z580,Z580⟩,Z1390,Z2380,Z3445⟩,⟨Z768,Z1531,(R u52 Z2649 52),Z3778⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3951,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1043,(R u70 Z1941 70),Z2836⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z4036 u100 100),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1213,Z2280,Z3302⟩,⟨⟨Z633,Z4136,Z633,Z633⟩,(R Z1424 u91 91),(R u44 Z2436 44),Z3517⟩,⟨(R u1 Z811 1),Z1562,(R u52 Z2665 52),Z3829⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3976,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1089 70),(R u71 Z2002 71),Z2894⟩,⟨⟨Z463,Z4056,Z463,Z463⟩,(R Z1293 u58 58),Z2331,Z3319⟩,⟨⟨(R u70 Z676 70),Z4155,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1484,(R Z2486 u108 108),Z3575⟩,⟨Z878,Z1629,(R u125 Z2735 125),Z3877⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3998,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1124 7),Z2117,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u44 Z531 44),Z4088,(R u44 Z531 44),(R u44 Z531 44)⟩,(R (R u27 Z1348 27) u59 59),Z2358,Z3382⟩,⟨(R u71 Z720 71),Z1510,(R (R (R Z2589 u113 113) u116 116) u122 122),Z3671⟩,⟨Z925,(R (R Z1687 u105 105) u113 113),Z2771,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3931,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1002 u116 116),Z1866,(R u63 Z2808 63)⟩,⟨⟨Z368,Z4021,Z368,Z368⟩,Z1181,(R u44 Z2236 44),(R u125 Z3192 125)⟩,⟨⟨(R Z601 u5 5),Z4114,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1412,(R u63 Z2390 63),Z3471⟩,⟨Z777,(R u27 Z1535 27),(R u52 Z2653 52),Z3792⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3957,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1056 u69 69),(R u70 Z1949 70),Z2845⟩,⟨⟨Z433,Z4041,Z433,Z433⟩,(R u57 Z1225 57),Z2287,Z3306⟩,⟨⟨(R u6 Z642 6),Z4141,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1436,Z2463,Z3524⟩,⟨(R u65 Z830 65),(R (R Z1585 u91 91) u127 127),Z2701,Z3835⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3982,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1097 70),Z2028,(R Z2906 u116 116)⟩,⟨⟨Z472,Z4060,Z472,Z472⟩,Z1307,Z2335,Z3325⟩,⟨⟨Z686,Z4160,Z686,Z686⟩,Z1488,(R u57 Z2496 57),Z3591⟩,⟨Z886,Z1636,Z2755,Z3881⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4002,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1130 7),(R u44 Z2130 44),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u44 Z543 44),Z4094,(R u44 Z543 44),(R u44 Z543 44)⟩,(R u27 Z1378 27),Z2362,Z3388⟩,⟨(R u71 Z727 71),Z1516,Z2594,Z3707⟩,⟨(R Z945 u91 91),Z1707,Z2782,Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3917,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u52 Z958 52),(R Z1741 u100 100),Z2790⟩,⟨⟨(R u71 Z313 71),Z4007,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1148 71),(R (R (R Z2167 u105 105) u108 108) u122 122),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z564,Z4099,Z564,Z564⟩,(R u27 Z1383 27),Z2371,Z3417⟩,⟨Z739,Z1522,Z2639,Z3737⟩⟩,⟨⟨⟨Z35,Z3936,Z35,Z35⟩,Z1022,(R Z1902 u69 69),(R u63 Z2820 63)⟩,⟨⟨(R u1 Z379 1),Z4027,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1198,(R u44 Z2241 44),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z612,Z4119,Z612,Z612⟩,Z1417,(R u107 Z2409 107),Z3491⟩,⟨Z792,(R u63 Z1543 63),(R u52 Z2658 52),Z3816⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3965,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u6 Z1069 6),(R u71 Z1988 71),Z2863⟩,⟨⟨Z450,Z4046,Z450,Z450⟩,(R u57 Z1234 57),(R Z2300 u61 61),(R Z3311 u127 127)⟩,⟨⟨(R u70 Z661 70),Z4147,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1453 u61 61),Z2471,Z3563⟩,⟨Z856,(R Z1610 u64 64),Z2710,Z3861⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3989,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1105,(R Z2063 u100 100),(R Z2911 u116 116)⟩,⟨⟨Z501,Z4081,Z501,Z501⟩,(R (R Z1319 u89 89) u122 122),Z2343,Z3341⟩,⟨(R u7 Z697 7),Z1494,(R u57 Z2506 57),Z3614⟩,⟨Z898,(R u1 Z1647 1),Z2760,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3923,(R u1 Z17 1),(R u1 Z17 1)⟩,Z978,(R u107 Z1783 107),Z2794⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4011,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1155 71),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z577 u108 108),(R Z4105 u100 100),(R Z577 u108 108),(R Z577 u108 108)⟩,Z1387,Z2377,Z3425⟩,⟨Z755,Z1528,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3757⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3945,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1035,Z1926,Z2829⟩,⟨⟨(R u65 Z396 65),Z4032,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1207,Z2276,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z622,Z4133,Z622,Z622⟩,Z1421,(R u107 Z2421 107),Z3501⟩,⟨(R u1 Z804 1),(R u63 Z1550 63),(R u52 Z2662 52),Z3825⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3973,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1077 6),(R u71 Z1997 71),Z2888⟩,⟨⟨Z457,Z4052,Z457,Z457⟩,Z1283,(R Z2324 u105 105),(R Z3315 u127 127)⟩,⟨⟨(R u70 Z670 70),Z4151,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1481,(R Z2483 u108 108),Z3570⟩,⟨Z872,Z1619,(R Z2722 u61 61),Z3874⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3993,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u7 Z1118 7),(R u57 Z2081 57),Z3052⟩,⟨⟨(R Z521 u91 91),Z4085,(R Z521 u91 91),(R Z521 u91 91)⟩,(R (R u27 Z1345 27) u59 59),Z2351,Z3376⟩,⟨(R u7 Z706 7),Z1500,(R Z2566 u58 58),Z3620⟩,⟨(R u27 Z913 27),(R u65 Z1670 65),Z2767,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3927,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z999 u116 116),(R u52 (R u44 Z1813 44) 52),Z2804⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4018,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1164,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u125 Z3186 125)⟩,⟨⟨Z590,(R Z4109 u100 100),Z590,Z590⟩,Z1391,Z2381,Z3446⟩,⟨Z771,Z1532,(R u52 Z2650 52),Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3953,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1048,(R u70 Z1944 70),Z2838⟩,⟨⟨Z421,Z4037,Z421,Z421⟩,Z1215,Z2281,Z3303⟩,⟨⟨(R u6 Z635 6),Z4137,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1425 u91 91),Z2439,Z3519⟩,⟨Z814,Z1563,(R u52 Z2666 52),Z3830⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3979,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1091 70),(R u71 Z2003 71),Z2895⟩,⟨⟨Z466,Z4057,Z466,Z466⟩,(R Z1294 u58 58),Z2332,Z3320⟩,⟨⟨(R u70 Z677 70),Z4156,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1485,(R Z2487 u108 108),Z3577⟩,⟨Z880,Z1632,(R Z2749 u113 113),Z3878⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3999,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1126 7),(R u44 Z2118 44),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u44 Z534 44),(R Z4090 u100 100),(R u44 Z534 44),(R u44 Z534 44)⟩,Z1375,Z2359,Z3384⟩,⟨(R u71 Z721 71),Z1511,(R (R (R Z2591 u113 113) u116 116) u122 122),Z3701⟩,⟨Z928,Z1693,Z2776,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3932,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1003 u116 116),Z1869,(R u63 Z2811 63)⟩,⟨⟨(R u1 Z370 1),Z4023,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1186,(R u44 Z2237 44),(R u125 Z3193 125)⟩,⟨⟨(R Z602 u5 5),Z4115,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1413,(R u63 Z2392 63),Z3472⟩,⟨Z781,Z1537,(R u52 Z2654 52),Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3958,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1057,(R u70 Z1950 70),(R Z2856 u127 127)⟩,⟨⟨Z437,Z4042,Z437,Z437⟩,(R u57 Z1226 57),Z2289,Z3307⟩,⟨⟨(R u6 Z644 6),Z4142,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1445,Z2464,Z3534⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z1586 u91 91) u127 127),Z2703,Z3837⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3983,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1099 70),Z2045,(R Z2907 u116 116)⟩,⟨⟨Z474,Z4061,Z474,Z474⟩,Z1309,Z2336,Z3328⟩,⟨⟨(R u7 Z688 7),Z4162,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1490,(R u57 Z2497 57),Z3593⟩,⟨Z889,Z1637,Z2756,Z3882⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4003,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1139 71),(R Z2142 u58 58),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z554,Z4095,Z554,Z554⟩,(R u27 Z1379 27),Z2366,Z3390⟩,⟨(R u71 Z729 71),Z1517,(R u52 Z2598 52),Z3710⟩,⟨(R Z949 u91 91),Z1724,Z2783,Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3918,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u52 Z960 52),(R Z1742 u100 100),Z2791⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4008,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1150 71),(R (R Z2168 u105 105) u122 122),(R (R u125 Z3155 125) u127 127)⟩,⟨⟨Z565,Z4100,Z565,Z565⟩,(R u27 Z1384 27),Z2372,Z3418⟩,⟨Z745,Z1523,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3739⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3942,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1025 u5 5),Z1905,(R u63 Z2821 63)⟩,⟨⟨(R u1 Z383 1),Z4028,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1200,(R u44 Z2242 44),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z613,Z4120,Z613,Z613⟩,Z1418,(R u107 Z2413 107),Z3495⟩,⟨(R u1 Z795 1),(R u63 Z1544 63),(R u52 Z2659 52),Z3817⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3967,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1073 6),(R u71 Z1991 71),(R u52 Z2866 52)⟩,⟨⟨Z451,Z4049,Z451,Z451⟩,(R u57 Z1235 57),(R Z2301 u61 61),(R Z3312 u127 127)⟩,⟨⟨(R u70 Z664 70),Z4148,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1454 u61 61),Z2475,Z3564⟩,⟨Z860,(R Z1612 u64 64),Z2713,Z3866⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3990,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1110,(R u57 Z2070 57),(R u57 Z2927 57)⟩,⟨⟨(R u107 Z504 107),Z4082,(R u107 Z504 107),(R u107 Z504 107)⟩,(R (R Z1320 u89 89) u122 122),Z2345,Z3372⟩,⟨(R u7 Z700 7),Z1496,Z2541,Z3615⟩,⟨(R u27 Z900 27),(R u1 Z1658 1),Z2761,Z3897⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3924,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z979,(R u107 Z1786 107),Z2796⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4012,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1156 71),(R (R u107 (R Z2218 u105 105) 107) u108 108),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z578 u108 108),(R Z4106 u100 100),(R Z578 u108 108),(R Z578 u108 108)⟩,Z1388,Z2378,Z3441⟩,⟨Z758,Z1529,(R (R Z2646 u113 113) u123 123),Z3763⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3947,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1037,(R u70 Z1935 70),Z2833⟩,⟨⟨(R u65 Z399 65),Z4034,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1210,Z2277,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨(R Z627 u69 69),Z4134,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1422 u91 91),(R Z2432 u127 127),Z3505⟩,⟨(R u1 Z806 1),(R u63 (R u27 Z1552 27) 63),(R u52 Z2663 52),Z3826⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3974,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1079,(R u71 Z1999 71),Z2889⟩,⟨⟨Z459,Z4054,Z459,Z459⟩,(R Z1291 u58 58),Z2329,Z3317⟩,⟨⟨(R u70 Z673 70),Z4153,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1482,(R Z2484 u108 108),Z3572⟩,⟨Z873,Z1620,(R Z2725 u61 61),Z3875⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3994,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1120 7),(R u57 Z2083 57),(R u52 (R u44 Z3072 44) 52)⟩,⟨⟨Z527,Z4086,Z527,Z527⟩,(R (R u27 Z1346 27) u59 59),Z2356,Z3378⟩,⟨(R u71 Z714 71),Z1508,Z2586,Z3625⟩,⟨(R u27 Z916 27),(R u65 Z1673 65),Z2768,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3929,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1000 u116 116),Z1852,Z2806⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4019,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1168,(R u44 Z2234 44),(R u125 Z3187 125)⟩,⟨⟨Z596,(R Z4110 u100 100),Z596,Z596⟩,Z1392,Z2382,Z3469⟩,⟨Z772,Z1533,(R u52 Z2651 52),Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3955 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1051 u69 69),(R u70 Z1946 70),Z2839⟩,⟨⟨Z424,Z4039,Z424,Z424⟩,(R u57 (R u27 Z1220 27) 57),Z2283,Z3304⟩,⟨⟨(R u6 Z638 6),Z4138,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1426 u91 91),(R u44 Z2442 44),Z3521⟩,⟨(R u65 Z821 65),(R (R Z1582 u91 91) u127 127),(R u52 Z2667 52),Z3832⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3980,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1093 70),(R u71 Z2004 71),Z2899⟩,⟨⟨Z468,Z4058,Z468,Z468⟩,(R Z1295 u58 58),Z2333,Z3321⟩,⟨⟨(R u70 Z679 70),Z4158,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1486,(R u57 Z2490 57),Z3579⟩,⟨Z882,Z1634,Z2753,Z3879⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4000,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1127 7),(R u44 Z2121 44),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨(R u44 Z537 44),Z4091,(R u44 Z537 44),(R u44 Z537 44)⟩,(R u27 Z1376 27),Z2360,Z3385⟩,⟨(R u71 Z723 71),Z1512,(R (R Z2592 u113 113) u122 122),Z3703⟩,⟨Z931,Z1696,Z2779,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3933,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1004,(R Z1875 u5 5),(R u63 Z2814 63)⟩,⟨⟨(R u1 Z373 1),Z4024,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1191,(R u44 Z2238 44),(R u125 Z3194 125)⟩,⟨⟨Z607,Z4116,Z607,Z607⟩,Z1414,(R u63 Z2396 63),Z3481⟩,⟨Z784,(R u63 Z1538 63),(R u52 Z2655 52),Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3961,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1060 6),(R u70 Z1951 70),(R Z2858 u127 127)⟩,⟨⟨Z440,Z4043,Z440,Z440⟩,(R u57 (R u27 Z1229 27) 57),Z2294,Z3308⟩,⟨⟨(R u6 Z647 6),Z4143,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1450 u61 61),Z2465,Z3545⟩,⟨Z845,Z1587,Z2704,Z3839⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3984,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1100 70),Z2051,(R Z2908 u116 116)⟩,⟨⟨(R u27 Z477 27),Z4077,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1312,Z2337,Z3333⟩,⟨⟨(R u7 Z691 7),Z4163,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1491,(R u57 Z2499 57),Z3595⟩,⟨Z892,Z1638,Z2757,Z3883⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4004,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1142 71),Z2161,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z555,Z4096,Z555,Z555⟩,(R u27 Z1380 27),Z2367,Z3412⟩,⟨(R u71 Z730 71),Z1518,(R u52 Z2601 52),Z3725⟩,⟨(R Z950 u91 91),Z1725,Z2784,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3921,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u52 Z964 52),Z1746,Z2792⟩,⟨⟨Z315,Z4009,Z315,Z315⟩,(R u71 Z1152 71),(R (R Z2169 u108 108) u122 122),Z3158⟩,⟨⟨(R Z575 u108 108),(R Z4102 u100 100),(R Z575 u108 108),(R Z575 u108 108)⟩,(R u27 Z1385 27),Z2374,Z3422⟩,⟨Z749,Z1525,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3746⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3943,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1027 u5 5),(R u6 Z1924 6),(R u63 Z2823 63)⟩,⟨⟨(R u1 Z385 1),Z4029,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1202,(R u44 Z2243 44),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z616,Z4121,Z616,Z616⟩,Z1419,(R u107 Z2415 107),Z3498⟩,⟨(R u1 Z798 1),(R u63 (R u27 Z1547 27) 63),(R u52 Z2660 52),Z3823⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3969,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1074 6),(R u71 Z1993 71),(R Z2883 u64 64)⟩,⟨⟨Z453,Z4050,Z453,Z453⟩,Z1269,(R Z2302 u61 61),(R Z3313 u127 127)⟩,⟨⟨(R u70 Z667 70),Z4149,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u125 Z1474 125),Z2476,Z3566⟩,⟨Z863,(R Z1613 u64 64),Z2719,Z3868⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3991 u100 100),(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1113 7),(R u57 Z2072 57),(R u57 Z2928 57)⟩,⟨⟨(R u107 Z507 107),Z4083,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1321 u122 122),Z2346,Z3373⟩,⟨(R u7 Z701 7),Z1497,Z2548,Z3616⟩,⟨(R u27 Z903 27),(R u1 Z1659 1),Z2762,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3925,(R u65 Z21 65),(R u65 Z21 65)⟩,Z982,(R u107 Z1789 107),Z2797⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4015,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1158,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z579 u108 108),(R Z4107 u100 100),(R Z579 u108 108),(R Z579 u108 108)⟩,Z1389,Z2379,Z3443⟩,⟨Z761,Z1530,(R u52 Z2648 52),Z3775⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3948,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1041,(R u70 Z1938 70),Z2835⟩,⟨⟨(R u65 Z405 65),Z4035,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1212,Z2278,Z3301⟩,⟨⟨(R Z628 u69 69),Z4135,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1423 u91 91),Z2435,Z3509⟩,⟨(R u1 Z808 1),(R u63 (R u27 Z1553 27) 63),(R u52 Z2664 52),Z3827⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3975,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1086 70),(R u71 Z2000 71),Z2893⟩,⟨⟨Z460,Z4055,Z460,Z460⟩,(R Z1292 u58 58),Z2330,Z3318⟩,⟨⟨(R u70 Z674 70),Z4154,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1483,Z2485,Z3574⟩,⟨Z875,Z1627,(R Z2726 u61 61),Z3876⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3997,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1122 7),(R Z2086 u43 43),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z528,Z4087,Z528,Z528⟩,(R (R u27 Z1347 27) u59 59),Z2357,Z3380⟩,⟨(R u71 Z717 71),Z1509,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3670⟩,⟨Z921,(R u65 Z1679 65),Z2770,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3930,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1001 u116 116),Z1860,Z2807⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4020 u100 100),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1178,(R u44 Z2235 44),(R u125 Z3188 125)⟩,⟨⟨Z599,(R Z4111 u100 100),Z599,Z599⟩,Z1393,(R u63 Z2385 63),Z3470⟩,⟨Z775,Z1534,(R u52 Z2652 52),Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3956 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1053 u69 69),(R u70 Z1947 70),Z2844⟩,⟨⟨Z431,Z4040,Z431,Z431⟩,(R u57 Z1223 57),Z2285,Z3305⟩,⟨⟨(R u6 Z641 6),Z4140,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1428,(R u44 Z2448 44),Z3522⟩,⟨(R u65 Z824 65),(R (R Z1583 u91 91) u127 127),Z2700,Z3833⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3981,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1095 70),Z2023,Z2900⟩,⟨⟨Z469,Z4059,Z469,Z469⟩,Z1306,Z2334,Z3323⟩,⟨⟨Z682,Z4159,Z682,Z682⟩,Z1487,(R u57 Z2493 57),Z3589⟩,⟨Z884,Z1635,Z2754,Z3880⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4001,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1129 7),Z2124,(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨(R u44 Z540 44),Z4093,(R u44 Z540 44),(R u44 Z540 44)⟩,(R u27 Z1377 27),Z2361,Z3386⟩,⟨(R u71 Z726 71),Z1513,(R (R Z2593 u116 116) u122 122),Z3706⟩,⟨Z937,Z1704,Z2780,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3934,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1013,(R Z1900 u69 69),(R u63 Z2815 63)⟩,⟨⟨(R u1 Z376 1),Z4025,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1194,(R u44 Z2239 44),Z3198⟩,⟨⟨Z609,Z4117,Z609,Z609⟩,Z1415,(R u63 Z2398 63),Z3488⟩,⟨Z786,(R u27 Z1540 27),(R u52 Z2656 52),Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3962,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1063 6),Z1958,Z2859⟩,⟨⟨Z443,Z4044,Z443,Z443⟩,(R u57 (R u27 Z1231 27) 57),(R Z2297 u61 61),Z3309⟩,⟨⟨(R u6 Z648 6),Z4144,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1451 u61 61),Z2469,Z3546⟩,⟨Z847,Z1601,Z2706,Z3841⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3987,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1102 70),(R Z2059 u100 100),Z2909⟩,⟨⟨(R u27 Z480 27),(R Z4078 u100 100),(R u27 Z480 27),(R u27 Z480 27)⟩,(R (R Z1317 u89 89) u122 122),Z2339,Z3335⟩,⟨⟨(R u7 Z694 7),Z4165,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1492,(R u57 Z2502 57),Z3596⟩,⟨Z894,Z1639,Z2758,Z3884⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4005,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1144 71),(R (R (R Z2164 u105 105) u108 108) u122 122),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z556,Z4097,Z556,Z556⟩,(R u27 Z1381 27),Z2368,Z3413⟩,⟨(R u71 Z732 71),Z1519,Z2607,Z3733⟩,⟨Z951,Z1727,Z2785,(R Z3915 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474028 ok2474028)
