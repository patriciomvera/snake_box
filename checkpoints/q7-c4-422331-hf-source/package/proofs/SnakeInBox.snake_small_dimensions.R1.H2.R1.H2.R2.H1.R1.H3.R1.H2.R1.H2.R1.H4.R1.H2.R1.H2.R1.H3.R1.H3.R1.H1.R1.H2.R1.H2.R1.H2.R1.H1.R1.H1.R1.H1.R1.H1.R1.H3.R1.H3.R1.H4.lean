import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2398605 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15301640199) (lf 286725) (lf 286725)) (lf 1433647) (lf 12617996333166656798742) (lf 208915598639164)) (node (node (lf 1695919) (lf 109963645616186) (lf 1695919) (lf 1695919)) (lf 11584825526706189451290) (lf 1826911) (lf 3277077)) (node (lf 1269787) (lf 15235326147) (lf 130307497681093) (lf 3162439)) (node (lf 2885984291) (lf 5436448837) (lf 139104127639757) (lf 3506553))) (node (node (node (lf 1089541) (lf 12482723857) (lf 1089541) (lf 1089541)) (lf 16040452267) (lf 8120901705) (lf 141304358887647)) (node (node (lf 3422773267) (lf 125358687682646) (lf 3422773267) (lf 3422773267)) (lf 68723570860077) (lf 122610245099727) (lf 3309861)) (node (lf 1946378261) (lf 8412634141899923931268) (lf 1071984269831225510) (lf 3359063)) (node (lf 55528894308389) (lf 1695823) (lf 17114718443) (lf 3506559))) (node (node (node (lf 1630343) (lf 17046683665) (lf 1630343) (lf 1630343)) (lf 483379) (lf 52233044189259) (lf 3187075)) (node (node (lf 12147957909) (lf 139653681234026) (lf 12147957909) (lf 12147957909)) (lf 516127) (lf 6241853473) (lf 3440943)) (node (lf 2214846491) (lf 12101460473106039095364) (lf 13355938164705535475754) (lf 3490145)) (node (lf 1333091880732491784) (lf 16040845519) (lf 811059) (lf 13422862408))) (node (node (node (lf 1679517) (lf 14362001448) (lf 1679517) (lf 1679517)) (lf 1396149972701069334) (lf 6241869901) (lf 3227913)) (node (lf 1253401) (lf 1144019321196232862) (lf 15369789635) (lf 3440955)) (node (lf 14966579355) (lf 50032947060803) (lf 7315742797) (lf 3441009)) (node (lf 1053937981860438178) (lf 12470404365078690807826) (lf 25233924184) (lf 1105937)))) (node (node (node (node (lf 548883) (lf 16643981319) (lf 548883) (lf 548883)) (lf 3154468903) (lf 1108007568621101254) (lf 140754468831452)) (node (node (lf 270353) (lf 128655343566906) (lf 270353) (lf 270353)) (lf 12752216234) (lf 6376087583) (lf 3408153)) (node (lf 10404224882845128286226) (lf 1613893) (lf 127558718603460) (lf 3408201)) (node (lf 3422871587) (lf 7315497029) (lf 1135037413930598604) (lf 3375485))) (node (node (node (lf 565253) (lf 14362001425) (lf 565253) (lf 565253)) (lf 3288719401) (lf 14564384969) (lf 140204310388927)) (node (node (lf 84672462880915) (lf 139652339056726) (lf 84672462880915) (lf 84672462880915)) (lf 8389107765) (lf 140202699612319) (lf 3375401)) (node (lf 4093911069) (lf 12027628456416746422278) (lf 16712016101) (lf 3490135)) (node (lf 1368103) (lf 6375989323) (lf 17114718415) (lf 1187845))) (node (node (node (lf 684626317392527492) (lf 102264782405656) (lf 684626317392527492) (lf 684626317392527492)) (lf 3959840787) (lf 12765561280206010400794) (lf 3260675)) (node (lf 47830433718291) (lf 4228341791) (lf 1585318752055590944) (lf 3424565)) (node (lf 2080595991) (lf 12101460473106039095304) (lf 130307900137643) (lf 3375461)) (node (lf 58827831861283) (lf 663631) (lf 2015458) (lf 14630821978))) (node (node (node (lf 385041) (lf 16643981352) (lf 385041) (lf 385041)) (lf 170428463366166) (lf 68725718605853) (lf 3244301)) (node (lf 10330573015638421454868) (lf 175926021685296) (lf 1859747) (lf 3375425)) (node (lf 1318945) (lf 12175256455500821782594) (lf 59930565189677) (lf 3539313)) (node (lf 3288703019) (lf 14832672917) (lf 141303956185305) (lf 327687)))) (node (node (node (node (lf 1597573) (lf 17046683655) (lf 1597573) (lf 1597573)) (lf 7449468967) (lf 1108007568553853078) (lf 140754468831452)) (node (node (lf 1319057) (lf 117661166649416) (lf 1319057) (lf 1319057)) (lf 104466155389082) (lf 8523604047) (lf 3522841)) (node (lf 120407194820755) (lf 11953832472922519257092) (lf 15638225095) (lf 3539273)) (node (lf 15235080355) (lf 14832738507) (lf 1135037413527748780) (lf 3473789))) (node (node (node (lf 1105927) (lf 15301640209) (lf 1105927) (lf 1105927)) (lf 3288703017) (lf 119311441666201) (lf 1153061708850118846)) (node (node (lf 29139004497941) (lf 138553095848026) (lf 29139004497941) (lf 29139004497941)) (lf 68723570810909) (lf 1144036915530023070) (lf 3506473)) (node (lf 6241624093) (lf 13893181639) (lf 136355080077512) (lf 3440987)) (node (lf 11745419427) (lf 7449862223) (lf 7449976881) (lf 10201636888))) (node (node (node (lf 630801) (lf 125354526933016) (lf 630801) (lf 630801)) (lf 1387141674136125460) (lf 121510733373595) (lf 3416479)) (node (lf 5838659603) (lf 8523341855) (lf 7181475939) (lf 3359031)) (node (lf 6375596055) (lf 128106595131529) (lf 1071986469458690250) (lf 3539301)) (node (lf 129204361732267) (lf 663625) (lf 2089207) (lf 15704563818))) (node (node (node (lf 1302673) (lf 109963242962996) (lf 1302673) (lf 1302673)) (lf 16644513944) (lf 14832853197) (lf 3162383)) (node (lf 84122774184073) (lf 4765294659) (lf 59930162520101) (lf 3506497)) (node (lf 270367) (lf 129207314800843) (lf 7315693613) (lf 3473779)) (node (lf 4094042157) (lf 14765555860) (lf 1153058410315186392) (lf 12482723847)))) (node (node (node (node (lf 1335443) (lf 327697) (lf 1335443) (lf 1335443)) (lf 12819243183) (lf 5973401625) (lf 210015244632126)) (node (node (lf 1812111379) (lf 136352864600136) (lf 1812111379) (lf 1812111379)) (lf 8389107771) (lf 52232909938719) (lf 3277083)) (node (lf 981871590655615122) (lf 15369543875) (lf 15235342503) (lf 3457357)) (node (lf 55528088969251) (lf 15906513101) (lf 7449960495) (lf 3383707))) (node (node (node (lf 581639) (lf 16643981329) (lf 581639) (lf 581639)) (lf 434227) (lf 16711884953) (lf 17249059068)) (node (node (lf 10268876947) (lf 138553766936676) (lf 10268876947) (lf 10268876947)) (lf 4228341807) (lf 6376103969) (lf 3244331)) (node (lf 10805813397) (lf 14430101703) (lf 61030076801099) (lf 3375457)) (node (lf 26940786647049) (lf 14966972619) (lf 1657385143260282928) (lf 12080685108))) (node (node (node (lf 1679505) (lf 139648178307096) (lf 1679505) (lf 1679505)) (lf 12349513876) (lf 999920078253801626) (lf 3547567)) (node (lf 118208171548823) (lf 139650796044462) (lf 7181459491) (lf 3506487)) (node (lf 12819112095) (lf 8560262142083443769480) (lf 1071985919098699946) (lf 3285391)) (node (lf 102816082649251) (lf 5839151171) (lf 25233924184) (lf 16912523388))) (node (node (node (lf 1433735) (lf 128654940913716) (lf 1433735) (lf 1433735)) (lf 32439015923739) (lf 139103053766813) (lf 3326223)) (node (lf 7969714099905612644488) (lf 6644359235) (lf 1603336999258325028) (lf 3195205)) (node (lf 270361) (lf 1053962173398221003) (lf 68726792429613) (lf 3408249)) (node (lf 7315365933) (lf 12617996333166656897094) (lf 2072701) (lf 14362001415))))) (node (node (node (node (node (lf 155655) (lf 15301927012) (lf 155655) (lf 155655)) (lf 3288719399) (lf 12617996332616565440534) (lf 1711436585126035516)) (node (node (lf 927837191354318982) (lf 117660227125306) (lf 927837191354318982) (lf 927837191354318982)) (lf 11584834533905444192282) (lf 6376087639) (lf 3162391)) (node (lf 50031738724379) (lf 13624729795) (lf 130307766132933) (lf 3211591)) (node (lf 3422855203) (lf 6241787981) (lf 139104127639725) (lf 3539321))) (node (node (node (lf 73733) (lf 12483436602) (lf 73733) (lf 73733)) (lf 12819226791) (lf 5973286937) (lf 141304358887615)) (node (node (lf 10134659219) (lf 128657222615126) (lf 10134659219) (lf 10134659219)) (lf 68723570860061) (lf 140202699612375) (lf 3162407)) (node (lf 4093878299) (lf 1630279) (lf 1108013066850189478) (lf 3408215)) (node (lf 55528894341157) (lf 5436465223) (lf 16040943823) (lf 3539327))) (node (node (node (lf 40134926082057) (lf 17046839422) (lf 40134926082057) (lf 40134926082057)) (lf 417827) (lf 52232909840411) (lf 3195139)) (node (node (lf 12147990677) (lf 138555109113976) (lf 12147990677) (lf 12147990677)) (lf 1040447) (lf 6241787937) (lf 3506479)) (node (lf 2214846487) (lf 99135164195684672269221896) (lf 13355938164705535279146) (lf 3514795)) (node (lf 1400875) (lf 8781650092566125297862) (lf 679987) (lf 14362001413))) (node (node (node (lf 1679533) (lf 14630469672) (lf 1679533) (lf 1679533)) (lf 170428463464486) (lf 8389369947) (lf 3260681)) (node (lf 18143619768341) (lf 4228358177) (lf 15369789603) (lf 3522875)) (node (lf 12819095703) (lf 58829979623499) (lf 7315742765) (lf 3457393)) (node (lf 1053944579064430763) (lf 14832836805) (lf 141303956299993) (lf 1187975)))) (node (node (node (node (lf 9518817198302440767492) (lf 16644104312) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228243499) (lf 999917878962077846) (lf 17181941996)) (node (node (lf 401425) (lf 136351925076026) (lf 401425) (lf 401425)) (lf 12752216218) (lf 6376054863) (lf 3424537)) (node (lf 10404368998033204142098) (lf 42336097181763) (lf 129757741859012) (lf 3424585)) (node (lf 6644097059) (lf 7315628109) (lf 1135037413930598572) (lf 3391869))) (node (node (node (lf 1122437) (lf 14362484822) (lf 1122437) (lf 1122437)) (lf 3288719401) (lf 16711885015) (lf 140204310257855)) (node (node (lf 1220629) (lf 125358956118106) (lf 1220629) (lf 1220629)) (lf 8389107757) (lf 140202699579599) (lf 3408169)) (node (lf 6241394717) (lf 12027664488512300269574) (lf 15638241481) (lf 3539287)) (node (lf 2751782947) (lf 7449731147) (lf 17114718383) (lf 1089553))) (node (node (node (lf 900799099506311300) (lf 109961363914776) (lf 900799099506311300) (lf 900799099506311300)) (lf 1482805) (lf 12765570287405265141786) (lf 3293443)) (node (lf 2080579607) (lf 8523341883) (lf 1585318751787155488) (lf 3473717)) (node (lf 4228112411) (lf 12101460473106039078920) (lf 131407411962059) (lf 3391845)) (node (lf 10994520702001000833058) (lf 5436448841) (lf 17114800375) (lf 15301640197))) (node (node (node (lf 647185) (lf 16912449576) (lf 647185) (lf 647185)) (lf 136901614280857) (lf 8389369933) (lf 3260685)) (node (lf 10330573011789929414664) (lf 175926021685280) (lf 15772442819) (lf 3408193)) (node (lf 2214846493) (lf 120410416455883) (lf 68726792478797) (lf 3359091)) (node (lf 3020251173) (lf 14765719748) (lf 141303956185273) (lf 1105960)))) (node (node (node (node (lf 1204359) (lf 17046757502) (lf 1204359) (lf 1204359)) (lf 7449600047) (lf 1777753) (lf 2089087)) (node (node (lf 1450129) (lf 119860189937736) (lf 1450129) (lf 1450129)) (lf 4094124085) (lf 8523603999) (lf 3162395)) (node (lf 120409073901723) (lf 11953940561512599404548) (lf 16577847529) (lf 3162443)) (node (lf 15235113123) (lf 15906480331) (lf 1957999) (lf 3506557))) (node (node (node (lf 73735) (lf 15302008932) (lf 73735) (lf 73735)) (lf 401453) (lf 136903762043033) (lf 1153061708849987774)) (node (node (lf 10182728842672787832836) (lf 139652607492186) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 95509714816837451367415836) (lf 1144036915261587614) (lf 3522857)) (node (lf 85837127663781805736280084) (lf 14430052551) (lf 1925227) (lf 3178845)) (node (lf 95668720124038) (lf 14027448519) (lf 7449747505) (lf 327685))) (node (node (node (lf 9887797121271134814212) (lf 128653061865496) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1387137825643986964) (lf 122610245001371) (lf 3449251)) (node (lf 5838725143) (lf 140200551866543) (lf 6778806339) (lf 3408183)) (node (lf 6375858207) (lf 8560262142083443769540) (lf 1071986469458690218) (lf 3359083)) (node (lf 102815948431523) (lf 114912791199888) (lf 17114783959) (lf 16643981317))) (node (node (node (lf 1433745) (lf 117659824472116) (lf 1433745) (lf 1433745)) (lf 1531963) (lf 16980353243) (lf 3211535)) (node (lf 101715094462613) (lf 5033730115) (lf 59930162274341) (lf 3522881)) (node (lf 2214830105) (lf 129207314768067) (lf 8389501005) (lf 3506547)) (node (lf 7315267629) (lf 120960776175764) (lf 1153058410315186360) (lf 12483354682)))) (node (node (node (node (lf 1597587) (lf 1187880) (lf 1597587) (lf 1597587)) (lf 16040468655) (lf 66526426882121) (lf 210015244501054)) (node (node (lf 5570207763) (lf 138551887888456) (lf 5570207763) (lf 5570207763)) (lf 33539064504365) (lf 69825364451407) (lf 3391773)) (node (lf 981886983818403986) (lf 13758963909) (lf 16040648871) (lf 3490125)) (node (lf 55528894275619) (lf 14832738501) (lf 8523735119) (lf 3408255))) (node (node (node (lf 1122439) (lf 16644186232) (lf 1122439) (lf 1122439)) (lf 3959857203) (lf 136903761928345) (lf 17249059064)) (node (node (lf 10537312403) (lf 139653278580836) (lf 10537312403) (lf 10537312403)) (lf 4228341791) (lf 6376071249) (lf 3260715)) (node (lf 14832378013) (lf 7896134315035445444742) (lf 61030076801067) (lf 3408225)) (node (lf 1333091880732508196) (lf 16040714443) (lf 202317522141232) (lf 12482723845))) (node (node (node (lf 1286277) (lf 12080021544) (lf 1286277) (lf 1286277)) (lf 12349513876) (lf 120960977551514) (lf 3383707)) (node (lf 711652314142883974) (lf 139650796044446) (lf 13060772240729089523746) (lf 3522871)) (node (lf 14966595743) (lf 8560262142083443753096) (lf 1941613) (lf 3342703)) (node (lf 129205167055019) (lf 5839151123) (lf 3080313) (lf 17046683653))) (node (node (node (lf 1695879) (lf 136351522422836) (lf 1695879) (lf 1695879)) (lf 11584834534455804051498) (lf 16980353229) (lf 3178773)) (node (lf 7969822186296669536392) (lf 6644392003) (lf 13134568224772871192612) (lf 3227973)) (node (lf 88521290514576) (lf 5436448843) (lf 139104127639781) (lf 3424633)) (node (lf 90673421238059478307651620) (lf 103366625961301253300994070) (lf 68726792364093) (lf 14362402902))))) (node (node (node (node (node (lf 548871) (lf 15704342535) (lf 548871) (lf 548871)) (lf 4228259887) (lf 122610110881991) (lf 1711436585126035516)) (node (node (lf 1187857) (lf 119859250413626) (lf 1187857) (lf 1187857)) (lf 105015911211163) (lf 6376087631) (lf 3227927)) (node (lf 50031738740763) (lf 15235375299) (lf 1062977070778040516) (lf 3227975)) (node (lf 6644080675) (lf 7315529805) (lf 139104127590605) (lf 3187075))) (node (node (node (lf 172037) (lf 13422362641) (lf 172037) (lf 172037)) (lf 16040452263) (lf 8120901657) (lf 141304358756543)) (node (node (lf 10403094675) (lf 136353804124246) (lf 10403094675) (lf 10403094675)) (lf 4094074925) (lf 122610245099679) (lf 3227943)) (node (lf 6241361947) (lf 47833655337027) (lf 1108016365787725990) (lf 3424599)) (node (lf 88253503491431971867082756) (lf 6376005711) (lf 16040943791) (lf 1105925))) (node (node (node (lf 79790579942186610048679940) (lf 10200875032) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 417811) (lf 12765570287955625001034) (lf 3219847)) (node (node (lf 6641530511650192507012) (lf 139654620758136) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8523341871) (lf 1585318752055656528) (lf 3375413)) (node (lf 4228128799) (lf 12101424440460528091144) (lf 13355929156955920744490) (lf 3539297)) (node (lf 58827831877675) (lf 1712209) (lf 203416228479026) (lf 14362386518))) (node (node (node (lf 918828892453732484) (lf 15301640232) (lf 918828892453732484) (lf 918828892453732484)) (lf 170428463464470) (lf 6241869853) (lf 3178765)) (node (lf 48929945346069) (lf 4228259873) (lf 1925347) (lf 3277117)) (node (lf 14966579351) (lf 58829979639883) (lf 68726792478821) (lf 3482023)) (node (lf 1053944579064422562) (lf 14832836757) (lf 141303956299961) (lf 10200743943)))) (node (node (node (node (lf 1204357) (lf 16912449543) (lf 1204357) (lf 1204357)) (lf 7449468971) (lf 1108007568621101206) (lf 17181941980)) (node (node (lf 663569) (lf 138550948364346) (lf 663569) (lf 663569)) (lf 104466155389082) (lf 8523604055) (lf 3473689)) (node (lf 120409073885339) (lf 55530236715075) (lf 129757943210180) (lf 3457353)) (node (lf 6644129827) (lf 100344827939109294114947140) (lf 1067481769849749676) (lf 3416479))) (node (node (node (lf 1220741) (lf 14630469649) (lf 1220741) (lf 1220741)) (lf 401455) (lf 14564384921) (lf 140203773386943)) (node (node (lf 29138736029715) (lf 128657491050586) (lf 29138736029715) (lf 29138736029715)) (lf 8389107741) (lf 140202699579551) (lf 3424553)) (node (lf 4093878293) (lf 13490512067) (lf 16712016073) (lf 3359067)) (node (lf 3154452519) (lf 6375989319) (lf 1144045712696787118) (lf 1187973))) (node (node (node (lf 237585) (lf 117657945423896) (lf 237585) (lf 237585)) (lf 33538661720085) (lf 122610379350219) (lf 3326211)) (node (lf 47830836387863) (lf 69823216705583) (lf 1585317652275527712) (lf 3506485)) (node (lf 6375596059) (lf 128106595147973) (lf 131407411962027) (lf 3424613)) (node (lf 10994736874783114616866) (lf 5436448841) (lf 2040055) (lf 15301910628))) (node (node (node (lf 385055) (lf 17046683688) (lf 385055) (lf 385055)) (lf 12416614552) (lf 8389369885) (lf 3293453)) (node (lf 10330573015638421454856) (lf 175926021586976) (lf 15772442787) (lf 3440961)) (node (lf 2214846489) (lf 129207314784459) (lf 8389501029) (lf 3391859)) (node (lf 7315234859) (lf 14765719700) (lf 141303956054201) (lf 12080021511)))) (node (node (node (node (lf 1335431) (lf 10200743953) (lf 1335431) (lf 1335431)) (lf 91277957943850287122169894) (lf 5973401673) (lf 69826438225983)) (node (node (lf 1712273) (lf 125357748158536) (lf 1712273) (lf 1712273)) (lf 4094124077) (lf 52232909938767) (lf 3195163)) (node (lf 120409073868947) (lf 13490495683) (lf 16040927431) (lf 3195211)) (node (lf 124256223805603) (lf 14027432133) (lf 8523735147) (lf 3539325))) (node (node (node (lf 188423) (lf 15704342545) (lf 188423) (lf 188423)) (lf 401449) (lf 16711885001) (lf 1148553160883421374)) (node (node (lf 10182836931262867980292) (lf 128658162139236) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1564735) (lf 6376104025) (lf 3162411)) (node (lf 10537361557) (lf 13893165251) (lf 59930565173323) (lf 3277149)) (node (lf 26940786663461) (lf 14966989007) (lf 202317522370640) (lf 1089576))) (node (node (node (lf 1286289) (lf 136349643374616) (lf 1286289) (lf 1286289)) (lf 1387141674136010772) (lf 122060556427466) (lf 3482023)) (node (lf 84023517438318590189256710) (lf 140200551866527) (lf 6778806307) (lf 3424567)) (node (lf 10805829787) (lf 7969930299079227113608) (lf 1071986469458493610) (lf 3391851)) (node (lf 129204227498147) (lf 114912656949392) (lf 2023639) (lf 16644087928))) (node (node (node (lf 1695889) (lf 119858847760436) (lf 1695889) (lf 1695889)) (lf 33539064487979) (lf 14832853149) (lf 3244303)) (node (lf 101715094446217) (lf 5570601027) (lf 1603340847750594628) (lf 3547567)) (node (lf 2214830105) (lf 981897982156300482) (lf 8389500973) (lf 3252619)) (node (lf 4094009381) (lf 1761367) (lf 1153058410315055288) (lf 13422362631)))) (node (node (node (node (lf 1597603) (lf 12080021521) (lf 1597603) (lf 1597603)) (lf 11745452199) (lf 48934106505241) (lf 1720444884026638398)) (node (node (lf 1812127763) (lf 139651399532616) (lf 1812127763) (lf 1812127763)) (lf 33539064504349) (lf 69825364418639) (lf 3178789)) (node (lf 1286173) (lf 15369576645) (lf 1108016365787955398) (lf 3162451)) (node (lf 29140078370853) (lf 15906480325) (lf 8523735087) (lf 3441023))) (node (node (node (lf 1237127) (lf 16912449553) (lf 1237127) (lf 1237127)) (lf 3557187619) (lf 1117012018962432152) (lf 17249042680)) (node (node (lf 12147925139) (lf 136355146301546) (lf 12147925139) (lf 12147925139)) (lf 8523341883) (lf 6376071201) (lf 3309867)) (node (lf 14832345237) (lf 1646665) (lf 61030076604459) (lf 3440993)) (node (lf 1333088032240467976) (lf 14966972615) (lf 202317387923504) (lf 12483338298))) (node (node (node (lf 1417349) (lf 12482723880) (lf 1417349) (lf 1417349)) (lf 1482900) (lf 122060489179290) (lf 3178761)) (node (lf 963857191877664902) (lf 1144019321196232862) (lf 1876195) (lf 3359035)) (node (lf 10671579287) (lf 1663051) (lf 7315742821) (lf 3375473)) (node (lf 129205167022243) (lf 6107586627) (lf 25233924184) (lf 17046741118))) (node (node (node (lf 1433759) (lf 138550545711156) (lf 1433759) (lf 1433759)) (lf 11584834534455804051482) (lf 16980353181) (lf 3195157)) (node (lf 7969822190145161576584) (lf 13356277955) (lf 1603340847750348836) (lf 3293509)) (node (lf 1335331) (lf 5167996997) (lf 130307900350669) (lf 3449251)) (node (lf 15906218155) (lf 12617996333166656897046) (lf 208915598770268) (lf 14630469639))))) (node (node (node (node (node (lf 286739) (lf 15704580202) (lf 286739) (lf 286739)) (lf 7449485359) (lf 122609976533143) (lf 141304224653533)) (node (node (lf 139273) (lf 125356808634426) (lf 139273) (lf 139273)) (lf 104466155389082) (lf 8523604059) (lf 3375385)) (node (lf 50031738707987) (lf 1017924579749298371) (lf 129757943210210) (lf 3342663)) (node (lf 2886000675) (lf 6241755205) (lf 139104127590573) (lf 3219847))) (node (node (node (lf 303109) (lf 13422960712) (lf 303109) (lf 303109)) (lf 16040583343) (lf 66526426767385) (lf 140204310388959)) (node (node (lf 10403111059) (lf 138552827412566) (lf 10403111059) (lf 10403111059)) (lf 4094074909) (lf 140202699612367) (lf 3309863)) (node (lf 2214830101) (lf 47834058006599) (lf 1108016365385072806) (lf 3473751)) (node (lf 88255274378863047984037892) (lf 7449747535) (lf 140203773485231) (lf 1089543))) (node (node (node (lf 79791760533807327459983364) (lf 98966247473176) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3959840803) (lf 12765570287955625000986) (lf 3227907)) (node (node (lf 1237015) (lf 139654889193596) (lf 1237015) (lf 1237015)) (lf 4228341807) (lf 1585318752055656480) (lf 3391797)) (node (lf 6375612447) (lf 12101460469257547055112) (lf 131407546245291) (lf 3309923)) (node (lf 58827831894059) (lf 5436465225) (lf 2023651) (lf 14630469637))) (node (node (node (lf 253969) (lf 15704342568) (lf 253969) (lf 253969)) (lf 170427658059798) (lf 68725718605901) (lf 3195149)) (node (lf 10330320810210796666888) (lf 4094042145) (lf 1859779) (lf 3350935)) (node (lf 14966841503) (lf 58829979607107) (lf 59930565189709) (lf 3506545)) (node (lf 1417261) (lf 14564237461) (lf 136905775456441) (lf 10201653272)))) (node (node (node (node (lf 1335429) (lf 16912539772) (lf 1335429) (lf 1335429)) (lf 4228243495) (lf 1108004270018969750) (lf 16980476124)) (node (node (lf 1187977) (lf 139650460008506) (lf 1187977) (lf 1187977)) (lf 12550750362) (lf 6376054815) (lf 3490073)) (node (lf 102815008776339) (lf 55530505183301) (lf 16040927459) (lf 3490121)) (node (lf 11476983971) (lf 13758980293) (lf 1135037413930401964) (lf 3441021))) (node (node (node (lf 1613957) (lf 14630920282) (lf 1613957) (lf 1613957)) (lf 3288703017) (lf 136903762043081) (lf 1153061708850118878)) (node (node (lf 29139004465171) (lf 136354072559706) (lf 29139004465171) (lf 29139004465171)) (lf 68723570810925) (lf 1004422578034032798) (lf 3457321)) (node (lf 6241361941) (lf 118211393167559) (lf 136904835899593) (lf 3391835)) (node (lf 10846892702916925472774) (lf 7449731143) (lf 7449976913) (lf 10200743941))) (node (node (node (lf 368657) (lf 119856968712216) (lf 368657) (lf 368657)) (lf 1387141674136125476) (lf 122610379350171) (lf 3350935)) (node (lf 5838675991) (lf 8523341871) (lf 1859683) (lf 3522869)) (node (lf 4228112407) (lf 128107668906181) (lf 129207851638955) (lf 3457381)) (node (lf 102816082665643) (lf 663629) (lf 16712130775) (lf 15704342533))) (node (node (node (lf 9961593105864873607174) (lf 102266661453876) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16644513972) (lf 12839492372788972978204) (lf 3326221)) (node (lf 10330573015638421438472) (lf 175925887369248) (lf 1876069) (lf 3473729)) (node (lf 2214846489) (lf 120410416439491) (lf 7315693645) (lf 3424627)) (node (lf 3288703013) (lf 14497120404) (lf 136904835801273) (lf 12080701492)))) (node (node (node (node (lf 1597575) (lf 10201735192) (lf 1597575) (lf 1597575)) (lf 11879702695) (lf 8120901719) (lf 210015244632158)) (node (node (lf 1543675923) (lf 128656283091016) (lf 1543675923) (lf 1543675923)) (lf 4094124061) (lf 69825364451415) (lf 3244315)) (node (lf 837756402579759250) (lf 13758931139) (lf 16577798311) (lf 3342667)) (node (lf 29139809902627) (lf 14832771277) (lf 7449960527) (lf 3359103))) (node (node (node (lf 319495) (lf 15704662122) (lf 319495) (lf 319495)) (lf 11879694480) (lf 14564270233) (lf 141304359002361)) (node (node (lf 99516071190675) (lf 136354743648356) (lf 99516071190675) (lf 99516071190675)) (lf 516155) (lf 6376104017) (lf 3195179)) (node (lf 14832345243) (lf 14430036163) (lf 59930565173291) (lf 3318163)) (node (lf 22542605918217) (lf 13893198023) (lf 202317522370608) (lf 12080021509))) (node (node (node (lf 1417361) (lf 138548666662936) (lf 1417361) (lf 1417361)) (lf 1507509) (lf 122060556427418) (lf 3514795)) (node (lf 118207768879251) (lf 105015844126878) (lf 7181459523) (lf 3473719)) (node (lf 10805829783) (lf 8560262138234951729288) (lf 1062978719843958954) (lf 3457387)) (node (lf 129205167038635) (lf 6107619411) (lf 2039929) (lf 16912449541))) (node (node (node (lf 1302663) (lf 125356405981236) (lf 1302663) (lf 1302663)) (lf 34638576115739) (lf 139103053766861) (lf 3260687)) (node (lf 6789122479188201341064) (lf 5033746499) (lf 1603340847750594596) (lf 3178821)) (node (lf 270365) (lf 1053955576194228418) (lf 68726792429645) (lf 3375481)) (node (lf 7315234853) (lf 52232641372183) (lf 1121531562716496056) (lf 13422878792)))) (node (node (node (node (lf 873787397950718084) (lf 12080783412) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819226795) (lf 66526426882073) (lf 141304358953151)) (node (node (lf 5570224147) (lf 119861129461846) (lf 5570224147) (lf 5570224147)) (lf 68723570860085) (lf 69825364418591) (lf 3227941)) (node (lf 2214830107) (lf 15369609413) (lf 1108016365787955366) (lf 3227987)) (node (lf 55528357437477) (lf 15906611405) (lf 13503584176538449985582) (lf 3473791))) (node (node (node (lf 1368199) (lf 16912621692) (lf 1368199) (lf 1368199)) (lf 3557187603) (lf 1794139) (lf 3162371)) (node (node (lf 10537345173) (lf 138554169589866) (lf 10537345173) (lf 10537345173)) (lf 516143) (lf 6376005665) (lf 3457325)) (node (lf 1302559) (lf 48933166948361) (lf 13355938164705535475786) (lf 3473761)) (node (lf 1333091880732508168) (lf 16040714439) (lf 811091) (lf 13422362629))) (node (node (node (lf 1417373) (lf 13422362664) (lf 1417373) (lf 1417373)) (lf 4228177943) (lf 1810525) (lf 3211529)) (node (lf 963857191810515078) (lf 139650795946142) (lf 15772459235) (lf 3391803)) (node (lf 12819095707) (lf 50033081294923) (lf 8389501035) (lf 3408241)) (node (lf 837765199746654370) (lf 6107586579) (lf 25233924184) (lf 1187847))) (node (node (node (lf 1695903) (lf 139650057355316) (lf 1695903) (lf 1695903)) (lf 11584834534455803985946) (lf 1135028616763637916) (lf 3227925)) (node (lf 7969822190145161560200) (lf 13624713411) (lf 128108474425541) (lf 3342661)) (node (lf 2617548835) (lf 7315497035) (lf 130307900350637) (lf 3473785)) (node (lf 129754184655018) (lf 12617969311018801217558) (lf 208915598770236) (lf 14630838362))))))
set_option maxRecDepth 524288 in
private def p2398605 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25841324a2b8b2a185a4dbc48d09a215742ca89b709ed28a6239860c8ccb164c31746418d1e20dc32088170cca20fc268841308720f9441d85dd0ef219443a58a1309ed199626884130aca10e451c883a8c8302ac3478413145628a451d883b106e1344347883f082613dc3a5874d0ca2194c344873b0ebe1e3c50885fd026211ac21a88270fbe1ea404283d1143e16d410381f10b2e014c33286410ce205e403780e902a2132a51ec8370fbe1ea404283d1143e16d410381f10b26165c2ca8053108619942e686410c5e19c4240806f02de132a51dc83709a228e64a684f6946f243427b4a35819e0ff2519c179137128c62ee8777145f196c3cb89c8945313bc02c80570b1a28a2516c4d109ed28ae41b855b0aca20fc514c3e50c1d285e1bb845c8de70af44af46598cb21bca506c48d0c2d1a3e5068a1d10761a3c3288a25103e09ac40b8689145220ac0678a27142d28a63478651143a20ec512881f04d6205c40d8689082610bc4138179008603bc513c0ab04b928960d0881a9447090413248d591aa1d32510c3d10b69287e1e885bc943b104c3478651142b1de42f04a0584c606d4174468f9036068440f868f13b6205a347c81b0342207c12e8a051076104c50a85df0f02195c34780ab019e285a50dc30f09e928661ec863e942f104c0bc80e8942b20ac2168a0d140a09c2481c45f1205284e2ad860e942315942ff4a0d9036068412b881e940b1d2c5028a0c941f1b443cc8686941b280c41b4a0b885620aa502ca05141310d44134a0788da17f2502c81b0872205c021842b105613cc20983d102f2033c11a80ed0b7a25264a4868a94071344500c55d09e9190e3c3864293ff05e417746678cce01ba4fec32307fd27ee0fa81ef05dd27e623984ae93ef08e413249f582e20b0417649f3816209424f8c29305d527be11d8293049d27b6332805291af235c3bd463f8c8218fa4f5c2a90c0127a60e281c9088e1114081810706ce0d8c47749e792a213da4f2c04301dd11e621588a888ef11e423b49358f521e942d585a901051b3e36789350bb5278e1f4835a93c31e744efc9830bb11c363b2870c92ab009c012823912aa17724eec4dd0a11276e060825c93b30b2c4d149d7858618624eac26b0be927062fe8979929e1e22363c7d313821edc01380250f6608e412986c70ca21aac4bc49d38a0a181c1f549d18cb61e5c4d149cf891a27224e6c95104a9272e154894693930b0c30d49c78efa1c924e2c7990e41270e21c85f6938319e449587ae937f137c2e449bd88e6183a4ddc29904f926d61f4825c926b19643c14679936a1f4c49a867892ff097c1764679804a008c2ee87810cae1a3c4bf464f80de193c33c49b5819e26d24dcc3d1099526de4d68616936b1f0c21587c3126a031c0128023136a1954346897e936b173c20783230052008c3868347125e1efa4bfc17901dd24d60678934837b06f43c14935926a25fa4d9c7970cb626c63bb85da837b06f4359c6590d6526be3be86ac935b253c3a449358f86031c49a49ab934a180249ac5cf126926a6368865b0d5206f24d3c31d0a09269646a86c89347123430d49a1931e1aaa4cfc4ab133b16a43174963804e00944b1499b866614724ccc2230105265e329873c932b1bac4c9c78d0d8d2646384898f8f1a1d2a4c6c78113171d0c3474989863a142249ac4231269261e36887990dd126162ed89838ca61dea349c7850d2526063bd877d0dd925fe21287d292fb186c1d8861892f7173c494467380de042c33986958f0e1a524bcc027004625de11a81c092eb0fe41d7861692e7166c30b497185321802357c6550d5d25be2c3806492db1de44b5c78d0f1525a64a786c492cf10ac2fb4965885617d2489c9130f2d258e11d825292c323ac362495f890e186a4aec4810819256e252841092b3164c28f49578cb21b3a4aac77912a71e34363825292a31d3c365494f8f321e5a4a6c90d0bbd252e3bd89498efa1d824a3c4630c01251638687650efd1a963ba86a4928709ec36ec65b0db9250618e835a927f1c3c358493d8a5217c2387c6570e1d24ee21a85f092731dd438249338baa24ca49bc45f088924d63df8933866624c6214840e9217242c363492f8baa0ccc217840e8d771d6435d492d84760a7c127492b818209ac12c492988561032493c2390f2e1e7432d86530d8a1ba436a825105d6038c13247138e261e1437b4919877e2462492c5ab077e020a491c1dd0ab12486268855d0a81247e2e685c8923b13442b2853e92371e243a9c7990ea524661138082922f13a400f491584420a22489c7990d5124460e7828c921f138c2e4490d8e96242e3c6877891b7236c00549098ba60b542568634920f0a2c0b384568e9f19543a74905819e0992481c30907e1240623d806491ff0a2c47ec62b0b9123ee32886c704a123e62e888f789ca172223bc47700c923d6218840e91e718dc30646678ce6191602986450ccd18fe31f800a91e313ac276801e91df002c029863f0f0a1992476c77711d71e6436848e98b06160403248e7894e1152472c2cb0c31238e2b688e1855217fa46fc333081123761b7830691b701bc32187870ce52366339806e91af17f446ac6530f1d234e18082ff0aa1234605e825c919f03041f748cd882e108444848cb882e2282464c02d014a04d408b807100c9) (q (ReplayFast.packedGroup 6 0x20bc19f845f14ce25044cb4ab18b2a29bc5154941812a023c4a04a678a56265e413842114ce210c243899694cf02540478a9310560f5c24184170bc21ddc5338799104e1c8418e835506460fe2554c52915512abe11a8aad8f3e16ec555c7650ec52aa62e688f10be2181c553c4dd0a0d2a8e1e8834094b323c426e8a5910762a8c552c5290a0d2a8e03980750c0e15ec2d685d11279296626e859311e202540478a590ab62a8c55088270a560d6a551c31d104e2a8621083d1153f16d44efc9df0ec129662c9882f153a210c22f84870c2e1e5c3cc873914b229fc4134a9d8ba2172253eca7d10552a6e2e984089533174c2e44a97890e27864f08616952b1e7421089de9527174c3174a918b4220dc3478a2d8aba28b2546c0cf146a0b0c5208264943b20dc2ae8a1d14592a2e33a806e950f187c542c96d0bb12a0e11a881a91e3104c417845f11e210b421b84391056209c41d8a7d8906265a533c77b0efa1cf452c48f188be23c441d842b10560f5c2418a6694d31cf43be87251469299e215882b08262a0a478c81708be23c4209877b13aa1df4415873d0852209c1e889f982f213324eac7770f321c841eb8483146923c620985e08e971c843cc87770bb91b4647685dc8d5b133432dc7430e81194e15a833f0bb61ddc32d86d10e42194c415840d018e099411c881f04ba01c43f180c1017a036a329c45f012a0244047841707ae120c51e83fd07f2297c40b80c706462984413454d80b201542a6847e8c3f157c2fe454d8a9a187c2e4833f0fc61eb432988f1022a11742a7828e8ca70cfc03a8059122e194600d8115142d15362e8833f00e601c402b80550c6a0a241458651023200642a685c88ca30454313c9170b9115362a681e0867f189c41d89f9107e1d2c19f882b0902117c03a80710d5a1894257844f0ca2104c20c8415102e209c527881f055208e4534878f0ca61b24127825101560fbc18e8a251065194641f865113aa29f439d4a4f8122023c135843914cd2756048808f098a131c1e88179104e205c21a826b14cd194641f80950122023c40f82a904722a2c53487890f161e3c32d86510ca61c8439d86c9098a131c12883d102f202ac4138817086a0d6407c8323018e1002356c33f10561d2c313883b0b9627e441f848108be01d40388a870d5a17c421c8a83102e12bc2e180cf02f2113c26387390e76196c32886d10f1609944b882b5149d1ab6543845f09020cfc41589f9107e189c41d874b0b9601cc3f180570f5a2a2c40f8a8d0532208c4ea8a85105e113c2e4828f03261ab40f04a8587ae2a14547c5fd0ada20ca4eaca870e96189c41d85cb0902117c3c586510e76131426383d102f2209c40b843513a92a362e5881b046a18043c586510dd61d7c17482b50c62164c2db856d0abe20cc4df883695170aa411c881b151626ae4d5824e95170684544c52910652a1e19f882b0c4e20ec3a585cb082617c42968415104d2a1649e8a838872205c53cc179146a29e42634a6194c203e2540c29f0c01189e4c2862691ff1de42ed462793f220fc3a5845f00ea01c402c805512e2208c2fe855b0ada157c419883709be2a04313855106ea006c08c88fe8c4f189c2e44a81889a1724313855094ff0c742854a7d8ca21e2c5344a7b8ca21e2c2fe4a79938a1ce24fcc33f00ea01c44fc49658b9e259253bc481136129d62ed88d78ada235a4d8ca2f136129ce03887e301e6028c06d4a718c020684535c79512ae093a19fc33f0e971d2c240845f00ea01c4258844f14d529be2da8a6d8f2e1e643ae4a6b907e210c039807105be27243cb865b0f1229a63008299149d299e06080fe94cb25e430b4a6391ae176a4c2c9850f1d296e4b5873a8e9701d4038847309610cfe02a8059094611fc240845f067e20ec52f88270e96296c21480950122023c07e80ff080e29861f4835494bf10844cbca59132e17623a5c45f00aa0164251847f067e20ec24085db0ef6194c39e8a59104e10a422f848100aa0164251847f067e20ec3a58a5b947a205a3a5c45f0902015402c84a308fe0cfc41d85db0ef6194c39e8a59104e1de4328874b0ba6025404787e30f5a296c498835501ae0c2418e8315003e20cc501883714bb13b42e44a5b8122023c203827101f129661e8842109890cfe19f881a94af08e41274a5381c209b2356c8d111e10cfe31b85d3085617c42408a4d0a520cfa32ac0ab14a50cfe41383d10c6e08d452b875f0ec21d8c32886530caa1d2c356873f098a08d4419882714b2205c4ea881f0342070419f860b0ab613f252cc82707a205e4211860b099a156c32bc6570e81295e31b85bd0ab6182a51ec425147909c613780c104e129560bc881694a70c241f74a5188662752527c28b1045293604a808f066614b4217835894970f442624a4985862724523c2630f3a1b563be86d4948b165441b8a4389ca154232bca1f0cae1d9a520c7290e861b6251fc7230f1a1db248bc7e30f5a139c48b4a3d82f217742638997932e1dea51dc235037d282611a85b6936f210c41b868f136d281e5048a3b0bd220dc268868f107e159427b874d0ca61e3c3a586510ebe1cec2098439102e281c50885fd08d628f251dc68f106e134451d855d09ed28ee2f4805709de01642c6860908be1d2c328873b082610d42398827105e0f4424184c492c3) (ReplayFast.packedGroup 6 0x14e33780528cd319a4029464d8cd6014a005c64d0015192e325800a8c93192400546478c8e002a491c4ed12451dee2b6877a9233137c57b43d5882e17721e9c0411249035601a80d48167009405940b5804a02d20d2c0270349069e01381a6835f00dc0d7432b80720caa194c03906510c460148310862700a418940478046011a022c02300890cee020833a809700ec0254095812a0f5211bc09507a5031601680c48127024c11b4049807601220d9c0411231036e01e80da81bb00f406e417b807e06ca06fc03d01bd0246048817a864300bc1904ab5871e2ad24fec26904ca06a42e189fd0a492c260bc82ea960f0dc422a4b058672149a581ca6d0c312c061b884e50b4615423abc7650ead1e2e3c585dc95ff06a41918522933717544cd4afd8a92116a364c77d0d911d563c6875495f717443184af98b9618c257bc57d0aa20e3c282478b8f161de257ac16105152bce0eb82888ce319c40374af183fa0782577c34906960bc41894aed88da0ac6158860095d7084c108826295d30b44249861a95cf02c4158825095cb170c133466d80a61cdc3364ae38abe17fa570c309068129be1e88a6f14191d8e3b187650e7d2b3656685b48c87190c00546fd8e6e1bf237dc7750df52b7e102820304c52b762e18a348df31e1c37c4adb831e0a2256cc1e105112b5e23185fc95ab117c263478b8f1a1e2c2ff4ad383ba0a22568c5cf0bed26364c680ec959f16dc566c5ff159725ac3af458b8ab616f22c4c58900c6162a380c7850e012b2627b84fd09a60c42563c06100be163216dc45f08e6131c241887485b30b6c03e82d8958b1e3c39e846d0c0204a42634ac385a2127c30d4ac19216093a480c47d12010e8e1d183f8957f0a64444476d8eda17124ccc03f13312af61698630957700b401783ee957310ac1f64ab79016020a338c7850ce12ad617f8376956722bc21a8892947f171451f83f8955300b401783f0952318f43174a838ca620fc1fb883b1066235e2a7845f082e235c2ec4a738476093a385c6370e15298611c8904941715942fe47978f321e5c4e74a07846a16f24dbc5091065250611a85ba8e9b156c285470b8b9618ba345c4351281163e2d0862e87ef0fdc2a6c4e5123d0fde28a88370b1e1534294852d1066206c41384730aba134441f854f08be17f43c7878b0efa1e343a6868b0e161cec27a84f70612068440f8a4f07de205c20a83d1149602ac02180eb07ee0d222a6c58f0b9a17c441b8653107e157c22f86390a9a208c14c86030f161e3437582b71505163e28a84730b1e117c26e8833107e20dc2ae868f099e1dee50585fc8b1f153c2c78529140e20ca3a0c7410e861e844e4458f80b2194c4db83e3107e20dc02b845f0b1e1dec2af85050a9a20cc411868f09a225c4505c8d509ed26de32988370b9a0cfc02b80590b1e1dec317883f08be0f8c28288330c3e235454848f18efa1d323bdc05900ae194c2c7854f07c614144db88328a9f1454239854e8c4f1df4345454f8a9e1dec505883a8a9f14543bd883b067e20ac2e7840d0a9e23c406b862691e3173c20680710f5a1f8c03a805901b6028c1f785cf081a006c20485c911e2137c190834d04da17da2a7c5150ef620ec19f882b0b9e103403980710fc601d402c8a4f102e036c053854f10861724478845d0a9618d4549854d05ad153e2e7840d014e01d402c8a61056a0b2c2a7882294c3173c20680a7018e20fc309807300e201d402c82df02f2153c411829904820bac4c382648a9f194414885c90a9e1172517c239145e27aa52ac77d0e151dee3bd882a925310a44944a4d89ba1722517c78f0daa09924f0c0bd04b11b6e37a86da93ab031c20848f18036029c50b477b8ca620fc22f85db0ef21e343c5861f14fa20da390c5d50b9119d6228828a8ca711cc28ac8f1105e0254048808f08be145441d865310560f5c241841714be17644ea88270eee205c3cc872107f20ff419180c714c1194e22f833f105e23c43298515107619d442187ad00b2174c54d840d12522aa2382c9b30c2d19d62438a5f104e24a4415841707ae121c52f87df010a27842ec859d0b361de43bd87770f1a1df43cc872f0e7a1e7439084c70c36051403786750eea1c141fc844505ee0ca2494c5d511bd14565598653067e145449488430b9618bc02b80590b42163430549e395561bba494cab30a2a23c441784870c16156c2e685f10a5a209c40d8235143e1c96517875c8a2b2acc329883311e20cfc3d680590c0e18dc42187251056173c49485150812293419b832114e60fba392cab3105e18dc421848711e20254048808f08be0f5c55a89cf0f3a1e5c3be87990e4a1ba41618a4b104e2954191840307f2031c20c881701fa03e42f589e294ab0254048808f06aa0d641f4881b046a0bb42f580ff14a9292e20a8a4a948b164c5224ab58e821d0c3d089ce8a2b173c16184090bee20bc243807500b2186c3cf87650ec6293419b85150a22209c1ba8551103620dc11a855d143d2ace02a805908fd2a0e54182e895530cdc19083ef0146189a53ec5d511ed194e02a80590ca611fa533c5db0ef229663c6878b13d528c6294851e928314bc4a04997890e28c2329c653104e23c429589408ca72aa441d8a5911e220bc19f845f132e108453e85d30ca618d24cbcaa90c762aa441d8a5911e2))) (q (q (ReplayFast.packedGroup 6 0x142213bc5290b9a17c20c6c23b164e063413b8860831b08ec0c682bd0526268c3ce879b0f461b2436f8659152f094413e8b0905d6047c04c814113a3042c059867f0d2d0be61658264831b08ec1eb89d10f661fa415e829313461e743cd87a30d92271c36086df0cb20fe413d827d16120be40c68b4e93a30f5c11d82bd0526268c3ce879b0f461b244e386c10dbe1964539825107f20ff413e8b09004e065c04b803905f2040c5a844db89ba14a42e6851c828703940a1887f10f61ef443982bd13a2177216dc595152d050e2778b2704760b6c46287db102221b445488b3082e0f5c2ee87790efe1ddc3c089930e321c6c55589c50cb6133c1fc83fd05f20a4c4f78251032e025c3258b5b0286136a5aec31d11392d6e28385090ab60c745acc89d168308d450f414385f20f5c42088110fb614ac44e832714960f4423284610996050c5a085b50b76158c5abc22b0ccd2d0626c85390b322d0216dcb2705b622941bdc9b30ffd0b6e59382db06f621a2588c79d13060f5216dcb2716221ffc3ce898305b60f5445742db8f3a260c1ea87a30cb20b6c36f899304761f4c40482bd05262c24128827d04f629cc1748103020e06040ce8229016619ec35a863f09ae07325a0c44b1516041c3234a158e362852588c23b05b61c6c1eb88af06f7105c2ee8777129e1ffa16dc2730ef21e6c2ed8b1081cb2c9c072886510ee22ec166c23b04ef1ffc3ce87a30d921b5432c82bd052628145394247845616ea072cb2706f6039443e8b4110d5039659380e5164e2d5c43f87b70fda207443d88750f7a0f5c16d85d9152e1de43bb87190e3627144a7824704920fe41fe861b075e053c16682771516112c17b864696af2c9c5ab88c510da1e1c48583d496af25a443485db057a27464e8877686f72c9c1bd80e5915221844b4887281c7038c07284c686f70dec459886312d221d25a8c0b30c921a021bdc37b08262d445a9c415167621c25a8c41307ae08ec20a8b5112d2227459dc5cd16750dee1eb8b5310fe21f416d82cb13461e7412086c085b720743f6881f0f6e1ee41eb84d309aa0af44d1879b0f421c6432d860d08be0b6c4808445098a111c0bb81e706f62d5608388ee96a70f5c11d8b4b16a321b45a8871b0f361ffa5a8c7e90f6608ec26984d5057a0a4c4d1879d0f361e8c36486df0cb209f45848b4f8206041c31f867b169b02cc1284b4b856e2d1a5a4c8e90c152d1e3c3829313261bac5a2c23505d12d0e33f8668968325a44634b3f93261e1a59ec3d106912cee29685f09673023404484ca966f228424188aa966b20bc00b8013002a1c7a599c6f50ea627a42a04b2b96560422342c68515152cc638d879a965f21d42418872965b16844514969857a1e1c4b4861a96571a5446c4b2987ae0ff23c3c2930f0d2c9e5938487091a227a593c8a9090622ca592c24104c52c8e0e885549643118c45743b5876a0ef41ac4b1f856e0a641744b1d879e0f243334b1b8ed61cbc3ac85e112da284258cc0cf08012c5e0b08118962b118c4594b138362149a588c88b0ffe2312587c3bd07720c1a586c041007a103a585c16501b92bde23188ac901f203c492c8c10aca22ea409c161022d203e46088031175202e3208832900f1d64397880389a213d23ffc2cb0c351fee42c886d113a108c3fbc3d100860d223f9c07d09651fbe03d807709651f663ec8421084a212a3ecc855084622623e6c7d90f99023e273851c8097023c02547eb8abe15b445a47e788c622aa3f1c0cf109d1f861f7813d07d51f6620b842510991f4620b801e8f5b0bfc18b87ac8f9b229420c88548f7b21cc20b887a8f6b010401f85268f5b15443b985908f4b06844964799886a1e3629685f68f0f08ec0d0824e8f0b0adc174477d886a1dd629785f68ee715440fe85588ee313243b7c7630b79007e3e2801e8edb1f643b7476b8faa1db23b2c7dd0ed51d663e887648e8f1f043ac47438f721d1a39bc7b10e851cbe3e687368e5b1ed439747298f7a1cb238fc7c90e511c763d6871e8dcf1eac38e403b805600ea018c7a70061020e01086e6809700ac025404980560122023c087008d01160438044808f00cc02340458066011200bc0170105005600a80828027004c041401f8ff6007a3b7c80f003d1db6405801e8ed7204c00f4765900e007a3acc7f7003d1d1e3f7801e8e871f9c00f47379006007a397c7eb003d1cb63f9801e8e531ffc00f471f8fc6007a38ec7e1003d01e603c801e80ef01dc00f40418082007a01fc03f003d00ee01d801e806300c400f46e78f4a007a03dc07b003d00f601e801e80a71b9c029400b8dce002a325c7370c9501be3ac806e8c9b1d6432646498eb21922331c7590cc519de3ba86768c8f1dd4323469f8eea1a7a342c7750d0919fe3ba867e8cc31dd433047158f0e1c5235bc7870d6d19f63c3867c87c31e141f046b58f0a1ad2351c7850d451a0e3c286828d831df4360471b8f1a1db2099c78d02651c663c6872e8dbf1e3436f46bf8f321afa37ac7990e591b8e37a86e28d231bd4348466f8e8619ba361c7430e510e363b2838c83f71d940fd45c58ee61712360c76f0b891afe3b585c48d371dc42e244db8e8e136a1f0c71d07c119de38f83e0871b1c641c6466f8e360e3210ac6c3042919ae360821483f71afc0fd41338d3604ca037c67700dd) (ReplayFast.packedGroup 6 0x1ddc4b589930dbe253c5408aed04fa186c235849317292db62358b6c974f0f1c2654ba581562ae25d1c42b0872213229bc537039919e601280230cf203aa5d0c23b053e20e45a588311742104c2108b9d10492e86043808d0bba1de43bf89930e1a094405583f106120c745cfc34b10492e7618e83ea973729cc49e8b99832e23ba5cbc3db013a0ff25cac23b127a094432680990d32042a485c90b0bb9250e49e81ed12861b124bac49d12e92a5e1d783f8816302c454b8a2910f92e4e2e685269723134443c4b8f8b2a21e25c6c45f0c192e2e306860b0b0e11da5c4c4d509a6190a5c3c4df0a0d2e160c781de97071b144c9894f1346229c2e7843312bb1b4c3cd82650c36031c4ae4b818d7e1d2427b4b7f88620ccc2074b7d810e022c0e04b7b840e08440dd4b79841a199a502c7770f0623ac32c8a048d0b0994575868501a92dde2178b3a96eb165445a4b7389a2228a5b8c43b16752dae4ca825096d323a40eac4ed03aa154a5a7c29302e20baa54bc0b1152e28a45a788c696cf005c009803e96c70944090827c969f21ac461843f169d2d7e26f857f0a152d4e021834a969f20f440682bd0ce6186430d83b10926176c3bc878313261b7c32c811f84760af4149811e969706843678a72967f068427e4ab18d92260c12885dd0156104c1f64a97816210fc514886b118e2a5c240848d114e15a44bd80c7156214a445c4ab184762ac254bc7ff0ce71e8c32c879b0dbe1e74364823b057a0a4c54b4229841a19ca08fc25104fa0ba458482eb0132047c11480b30cfe2a2a4e8c09913a125a61dc8ab4927b08ec5b346558b9e10cc49e45678e1a1a321bdc3d108461312078c481018e25ea058c0b10caa03c442d887d10ea121c15e861b0f3e2aac1bd842b167621c411a860b0ab6287a1bdc37b10f50f861ef864681e3195407880b107c225a40dc8567115525a64b488ab090e0b324b4c9690476120424388af12f6031c558c2bd12c21e1a417c42300862a2c1a4834b12720bc419543e187c208ec32a80f110ca218c24382bd0526186c3ce879b0f461b2436a86df0cb209f413d8b090206041c149823b05d229cc12881ef15be066c05981cd0d761a021f0c65501e202c41f0886510c6121c2b3886908562cec42f855d07a22ac22b3c48706f50f8632a80f1016208ec1f085670902121c45588af09a20684215822b0ebe24a4449855d0f930f442ca85b48ad310ac2e785f08acf0f844b488b70856173c3ff85f10f3e2aac2b3852d1129159e1e88b4e87c308ec1fa837b090e22ac3e3882d09a206842ed8779131e264c38d84f709f2093c129809b0ace15a417a829d07c227b232ac0f10ca91c1e0bc80ec8cab21fc4368b4b11750c4e11a87848457263c4c984f90caa094a0dcc5db167e1de2078c0f109022d7c058822b090e124c248886310ea22c445789290f9220bc5a988ad105a1ff43e384ef112610842ee87790efe264c555870d08420f442ca81b8845703c42408b5f01621f744628843118e22cc43f8b53090a122446089290476227421085dd0ef21dfc4c98aab0e1a07ec436889d0842210440887db09de0fd41e881b90b3219c432786f70e0e0cac1a082350626158450f41fb89ae0f7438d41b9847616ec2da82310456158433886f713da2bbc14e81b9049d03c65af80b101e2231446381fb10fd0b6e149825083f71f744218b53118221b445984dd03f62dac2ed87810cb61dfc3868aab10da23040fd84dd0baa210440887db113a108452f83d108be119423084cb05b60c8c291851d044a164c2d685bb07420f04118822b081227b4216867102de216216dc89d07a20d043fd829b8612085621683ea83f721043ed84ef0a56176c44e877f0f02297c1e884210e1a196c22f846508c20854216885900862d8c37f80530536067411881c50ac607ea078cb5f016203c41bd88c281e32da43dc881f10f621d45a9887905b61ffc3ce89830bc2104c210842510e2211c18e893306660fbc078835685b70b6c295842110e12dbe2308b6d879613125b5c9291266266c1e0816509612da615e82930c361e743d189830cb2176c5a2886896cf0a6c5b2c19d049d2d8e262846115dd2d8638086f696bf02c45adc42b0b9e24f25abc23513fd2d4e2bd89e512021822557c3d1155d2d3e2ca894093d30f4444b49e58b0e182a398c025004e094a10ac3eb0a0618420a1c6e10e6227a413d40e586122772058c0e5164e050c05888b1114e231c1eb82150826105459d889a842b14a43ff879d138e173451a85f10872215a0c6c6590f4502c6593818d10da22a4459887f0162104c20a8b4f1139033621a831d01560fba064c4df0af6141a058c3d7047614a4149884110221f6c26e85cd0be210e421a8859113a05e40218b5311822d5c31386c9138e1b0407689e514e60fe426b84d9019a0324058819d06460c9c321863f0a12141c4f684db0a462364184855b08c20d8c1e5859303520ae411481c70cde08525abc17905261bb439e8b0913fe131c26582b9057608bc2328461078e199a5a9c57b0a0a0f8c304418d964e063442d887510e62d5c2098b5296af0f5c15e89a30f3a1e843d189c70cb619641fc83fd0a52173440e87ed0f6e17c421c8435108e21c40bc80cd064e131c17682eb08ca11840f88b56831b06342098276969f0c7429785f10b8e)) (q (ReplayFast.packedGroup 6 0x2324339861891932d2c21f82730b262ea433984731552186c4d184811746115422b83ed07d60e3c17f8699017e02e4464811700ae01fc03b8b6915692ea6239843f0ce6195430d81011743120422b4b95886a2e723d2c7a508a92de633f80b296bb1ad40e64b4b8c76001247dc46511f52cf645e84d1116d2ac615e8a1185262c224f9c41507a2292c09584ca937710fc33948ed91da176a4abc3cd0ac216d247dc103088d1fee34c845a8f4b058422d438389960e0c2634699826a0294062465584760a4c584827d0acf1b7c37542a3852609f214ec03900662cf43fa41ed8a56266a071c38b0c8902c611d829d13e50016058800510fe038c43a846303da1a643cd41ed8de621d2071c005016221fc21f80e30f3a1e6c36a896b0dbe1a6412082cb05460a842ff81ed04f50a8e165846d08d620743db89ed0d260904132814d1375091e2ce824681c70014058887f0546038c3ff845f0902123425c84b7096a21cc2e7842b12f615a455c84090bea0fac06380ab064603cc184834d108e21c407485670681038e071884712e21e5432c836085f3090417c4361857a15aa071c2cb0ffe23944ec80e310e625ac1b042a3800a0a8c3ce89830bb621ea151c00510f602c443f82a30caa1ffa370c3850ccd195642d84250bba1dfc35787790dbe25ac21f881d0fda1edc24084930922123443986e108d611b416586190caa236434a8645054217fc0f6827b04fe092408546e1884a1aee2ee87790d3325ac4b84655840e08440df8929008621c2151c87b130a211c43d89710ffe120424684b510e610b412082cb0bba1ddc4758265018e175420640e38c0217f415082a301c515ae14c8b0886c3173c219824112b90b3640f8013002e00543a140e3891a21cc2e78491092620743f687b70b3a236432285770ad621dc4df8878800b02c400282cd10da0a7c58a8a810f121b7411d82b7116609f408181070f26196c37a878f1306295436a86c914e624f412887a5032e22ec2ed88c50d320d84071826486c3210440887db10b202cc32a867b0d0222a431f864d07ae0d84222469989022c9c32a85cf085615a4204852f06461fea29bc41711510b3600280b1059a218c165806c868713744d342cd800a02c415e8b6300da1f1c3fe882d1752176c45782cd0d8a255c4a78795175a186a166c06d105a1ff43e38b630f4a22ac166884f1762186c3cd896b00050b3603682cd0f12253c4d18655113d0b36036882d0ffa1f1c5b18bad059901b62318487150225e430d4005800a21b442087db087e08ec058829f056e2d8c03686c512ae23ac36e879504fa09ec54085ff03da11ac326869904ca05360a4809d021501b635d88c516c608ec14f825100da1e3c3c487950daa1b7432c827d16120264059867b0d2609940a4810a80db0a7c11d825101562d8c42088110fb62a042ff845f08d62ae41f683f11152104c21c84350612216444e80ad00862e6c1ec8325068624f433686bd14e6065c11d827d04f62e54036814d0a6e28fa35dc29f169622ec37089570f2a1e0c54085dd08be1aea370c29f169622ec11d825101561b84540878f130623ec2ee46e1853e08ec12880ab127a2d2c45d8b6310821f6c22f846b15620fb41f886690dc2104c18e867f04fa177444e8b9501321e040a481410166262c02180ec92c30f1c19383489287054c24588d886871b8452a89c7068612dc1fc48fb882610845ae83ee8d77104c2108b9d113908a63678250800b10fc05882bd000a08a229dc0150e5908a63d9881904760a7c5b182290c361e743cd86c912d61b7c5398251150209f413d81eb0302026423586690cda193434f86bd0d32069c0858a1100da0732114cb630fd2206411d829f0926124429d878f0f121b2436e894f04a209f413d8619013208a229dc48d10c21244249848116c61fa43d9881904760a7c54085ff08be11ac25a84b70a76177443485cf08562ae42b483eb081202ac1848323069a094442f86cb0cef1c341a0453b84761de43bb89930dbe253c539827b0c3207dc5bc420d802a1daa002c43f04760a7c5b18ba100061e3c3c486c90dba253c3988a73127a09443d2827d04f6268c30c861b032e0264106849302161a5c34c867f0d7602cc0e6853b0d8219dc0028bb110522d6c418400396c608ec14f8a810bfe117c23589430006186c3ce879b0f421b2436f865b0e6229cc128827d04f6065c05583ed08262ce43368b950d7a01b42af81cc80072a0422f85d704760a7c2468961000620a42e7842b1572257405588fa92c31b1c4b087308007124c14f85ff12862a042358b6304762eb43268003006a1a64132810b0da61b7c13e4b6384760a7c5b14ba1887e08ec14f8ba10f1e1e2436489830dba253c3988a73127a094413e827b1346186430d819701320834249810b0d2e1a6433f86bb0166073429d86c10cee00145d88839084a177a5d0c43f04760a7c540845f08d62e845d9861b0f3a1e6c36486d50dbe1cc413e8b95029209925d9ca81176612d44aa87d297672a0425a8ba9175a17744044b6395da1e3c3c486c90dba2d8a5d8c491092608ec14f8bad0f1e1e2436486dd129e094413e827b0c322ebe0568228975b1244249823b053e2a042ff846b1286191446c859d0c321e743cd86c90dbe2e5413e49438476250a5d5cb4301652ea611d829f0ef2) (ReplayFast.packedGroup 6 0x1cf413282b5056e18cc318872907822c5c257829100fa07842a38ad50c1130664d285fe982f165449042d182f6149a0a8c2d104ca054430d4b1d855e2c72017c02f005a305623983f08dcb1934372436985e60da2609c0d307f930462108a86981f120431a4b4f85762d3a606c2ed02520ba2605c7810cb61dfc55585bb05ca1332604c19b0c8d301e1168aeb0b6d30162418a4a98070f442664c0183460a941274bff859e2bac30c4bfd83b6154a554c45f15512fee161826297f3068451bca370bb50a360b3816105192fde063816901ed2fd611a81ba97e7068411a8bd70dda0ba25f8c0ff01f6055c048465586ae19541ad4bef8a521422551caa314952fb635f878897d70ee422d4be982b602425f3c57f0afa01925f2c41909162c625f1c0cf10b12f862da894b0bb52bc6145828f043e2bc25efc2a903422f5a5ddc4cf177613d25eeca0917b7263c3af469b89a21a6c5164173855a05cc1774bd984ca2f0c160867097af23c43648bd589ee2f4e2e0824e97a30df41884bcf8d3613d25e6c4d5047a1b025e5c2af0af217fa5e2c03917892f262e7842b08112f163228bc4978f139c2748758978b0eb40a988d897870994107826697830f6419283fe815b02b411f8250977f005400b803c977b109c20e88a497770c241f54b9f811a021c5cf4bb9830207ac0e64bb7830a069a5dac0ed0d221caa5d9c56d0b792ebe3c486f508891b8e371879497370d3417e832096db0c0c1db833a945b068451649ad940626b4515469b8e9e1a6a4b7c08d011616ea2c2c58512dd2d8e5be81a110612d2e18e81ed8a562772023c4dd03d9001602385f90c720012464c3d108460dec5b684cb08da2322118c2310b790a861508b1d8aea17fa551ca5b0bf902be0fb85fe808f02bc43f885b10fa2d2c15e8235008e1204246887311be21c41e88aa3155a1862551c8730b9e27be43f859511ee21e246fc5cf11bd0a5e22f860e808f0af430d87a30cb21e7c555885b046a20743f687b705d20bb414b829502e2011c1e88a1f0b76156c2ce85950b3621e446c84e50c8a15bc5528876808f0af430d87a30cb2216c11a82ed02e20ba414a8297140a1e7c555879d135e21c44f78235103a1fb43db85bb079e2c74322865f008e06b40df49ef903a1fb43db859d0b3627bc46c89bb10ee19142b785bc940b05e417649ef8b2a21e4272857b14fd1dbe17f8661871e0c8225dc69907e10d0e2958342815f001425d80ae8c930adc2b544bb8bf218e21a2c45f07d9047e21a8bae815f000c43688c713de0a4c11a864910da08d41498a05015e21b411a82930476094453980ab023e104c25d87850dda1b5452a848110da10ec1f78b2706120c742e7840912f6227419180c7068a06dc133411f852608ec12880ab015e12044368235023e11cc59385cf085610243c283ef06461bb4184831d14aa2a8c44e40af90da08d414980af0c9322ec502878686ff198433440af90da08d41498a050ede104c43682350526210440887db0476094453980ab032e10ec4598b6308be1e1437586e90de21b7c38c865b06fe05dc08180af11f6132413e83dd07920ae415d88da86ff0a4c53981970476094442088110fb62ecc1498a73032e08ec12882350dea1afc2238445020e0bec5cd8649079e0dfc340877102f202ca5d9c0ab082620443ed83df07ba0fbc324831d0d02227421180b296c7104c55c83f311520c7420a889c8edf21b411a82930ede28164c986eb0f091dbe43682350526210440887db04760944055811f08be11cc459876f02ee2d8c177893d8cb21d123b7c93d046a0a4c502876f0e721ba426284c705d20f241e781710572199a3b7c23b0dea111435f844705f6041c5cd83cf06fe1dbc2624a05852629cc0cb823b04a208d41ef83dd173619241e78681098a02cc3a2865913fd047e11a83f107da10e442c89ff0dda295408f4389879e0e242da49ef800621b4462823b0526176c3bc899313de0adc5024bb1864a2ea25b1c177025e131a3bac42907d5035604b80d4823f0c2418e811f113919ce21683ec887711cc1f642cb870e2cfa058c6c904a101b621d87748007000c058829f169608ec165806d0ce6186c4d1848110c225ec0638265145e23ac25c86e905d527461e8885e934b2694128400381620a7c5a5823b1762121c24982bd17662d8c001878f0f121b2436e825113a209f25d9c48700061e5432c856a97630af403686730c352ebe18e83ee97530f641fc4b83882a224a558c463150126ee0468b1c81632d2c058886b04e626ec2408487091a218c4308473085625ec22b83ed02ba029c34c80bf022d26ee05882bd0fd21ecc30d879d0f361e8c3648659156226ec431823b05260af436f827d020e040c13d8a4914e60944104818703d62ea23c6c43b0f19237e21788de816302c45c147998b9a1e625c1cb830f46196415e8bad85262d125d4c0b30cf61ad431f81fb03992e0e5a5823b057a0a4c11a861b05d2120459386ed12f61b54063826496d3132c5b788c982de199a32ac3b3046d02c65a5843f057a232433980b0823f0f445a940b1907a203411d861b134625f42408493114e173c215897b018e02c442b826512ba2e0c47586df0dd2047a058c61b092625f430c883d101a10fc11d82931562195437686eb0d921b7c0588251175e09ea464c2bd087e)))) (q (q (ReplayFast.packedGroup 6 0xfc405c8916951f01cc03880750946118c59a4a85901620ec542861f106e137c5474a1d9866202c41d87751056104c24084cf0ada17643bc8777131e25ac4e28a1d09ea13b42758b650e3a17f41c3833d010a01cc03887a900ea11b418883f1017a1bfc1668bcb00a530f62b68c3d09e9311626e8833101620ec18484cf0ada13d4621c74f0efe176a405c80b1867137441949cd817a0fc2405c4ef139a0fdc02c84e5101610d461d83f0939b0fdc039807100ea0fb405584dd1066139448b8837017a0b34619881b145a06844e64c4180b60baa61fc11508b530f63a787910bf930ee180832098731d3c3c888e0986f0c044b04c358e361b4c4824c3380ae13742728a8300b20aa441f858d0c1d06ae12181ab17f530c650984f48a4b171c2924c2f88be292a616c457166930ae06083ec9853170412940df81fe03f405c80de984f12044e449e78342279c3c345478ba2151a3adc55d0a7d198646986608c9f193c3ad4c25891a185c1fc83af065130861358048929708d42ed894b0b6d3076252811108ad2ff621583ea87c30f741f04b2b889611140a58125165515de2bb8a1a897b12f430084b9096a2a325fbc9810bb912f63c78795130619642ee84bd05d52fae30c897d02ae081c46c40298052009c27e4be78bb624345014bbf97d6115a5d4c817002a005c0098736971708e41314b678466199a5b2c2f1175100360068bbe8b0b00342c24b4d801a2f9a5a4c00d16912c360068b8a958300345b34079801a01e23f7c00d0fdd01de0068076807b003401e407b801a01ea01fc00d007d2aee0068b0c8083003402047b5801a1ed2480c00d120111de006847680cb003403248e9801a23a24fec5930a7d25861ce8320892f125c30b48ef886e03123eec38f06e91ee600687b88fab04dc08c47c584722b042ed47c189ca174429347b98b261ed23d8c0c304b91eae2ea85268f4f12342624605855218121d6c3ff075a0ff23cbc19f033223ba38fc19b047a094a074c0cf01d1198e27285a517f9151e2d0863087ab08bc0cf81ba84070f5c24183fc83130f042a84157828a051c30d4155846a0aa4567405d85d217fc02dc96b0dd500ae107802a805b06240bf824e8057080c17440218daa271c4fe400d801a1ee4016825c801b00343ee82c3004200ac02d87a30cb2055a02dcc210f8a00344e787dc805730843e2800d0fba1b543ce89ce804330843e2805d0f6200841ea84390fa9008600687dd18421f143cb8776802308d41e885ba801b003402e87b108722aea007c43901f100360068011001e198c3948c210f8a01743d8805b005a00ac3b584170bba1ddc3c188eb0cb200840ab82b50a8e055407c4547801a0044007876b18421f1420b85dd0eee23ac2a3415780ba1ec411c805b005a00ac13280c702ae03e233ec2a516c9122e1698288805f0a9412781ef05d1008661087c50022003c006876b082e17743bb88eb01a6271402e87b104721eac3d384370f82309415f8bf70042001c1ed80d104ce0ff42458c1d1515008620b85dd0f02196c3bf870d0ef2264c3d587a70042197c4b088d8804319f4010817705c62d32010c67d0f5600440078021001a300c059825105520a943b68645005e0f2c38f84830995300e1538251025e300a5fbc00d0022003c61282bf18421f143b584170bba1ddc47580d30f02196c4e2805d0f62092c3d587a7005a00ac1378c27128623641938ad517ee1002613c24b04de309415a8c27001a00440078c25056a30843e2876b082e17743bb89c511d608e43d3802104ce2f040d586430ba20f6c1fe8481090618cc38f802f0c79309e0068011001e198c394805d0f62016c016802b018e03dc0aac09102aa0a2a612cc210f8a0044007800d0ed6105c2ee87830cb21ddc475805d0f6208e4125805b005a00ac13280c704de03dc0abc169012205640aa81568cc730843e2805d0f6208e43d587a70022003c00682b705262aec2098439086e1dac3e085dd151a1de43bf87770f0605dc0b889930e1a23ac32c8a7304a22c9413282e9012e06d456f80b30cf61a04338866312c301144b041578022003c00689f102ad308e21683ee86ff0dfc0224c2180ba1ec42168aba983f29643754c1d8d4a06ba60dc22705bd2e660ed82d305212c6615482c304721e743d186c90daa19641278263162f06d4573c2a905d1034e11c82c101a60992554c19d17312a362ee898105d5127624e832707f127c615b89f08dc3165430c454787ea08e4008800f001a031c06f815d04ca058c15b815785161ca2056c15701bd0176006800f002202b43b6805d0ed610942ef87810cb605e45548a3d099a00bc38f8483003e2aec21483d10f8102b6008800f001a01743b584250bbe1e0c32c87810cb61de44c9896b02f208e41548ae7049e2c244fd82bf05822aa40bc84250f561e9c0108a3d0c0a13341d286e080bb2a3416082bf001a003c008805d0eda0aa455d8547082610d43e287c1015a1e3c55489ea95ab122c5d340ad819e08e43d587a700421b2436a89c7015a093c1338bc102fe190c4a188d9064e2c62546c00d001e004402e876d055205e411c82eb0dda151c36a89050f890176008800f001a017400f854788562aea02ec1790472017402d8011001e00341fa8419019e00bc38f83d709062a341fe87dd0e56271c2e586370db6) (q (ReplayFast.packedGroup 6 0x2f2a62ec4e909ce1daa106c055002e083255bc055094e12a455b4c5b858609924c4c5c71311049609285da98b3016c4054c5789ce13a43964c5580aa23a42a9453b80aa005c29d4c47959616d261bc13710552f4605180da95eb059c57a4225844a05ea30ec2c30c391ca602a80150026005c39445558aa22f442aa4c0b8b8e18a42a84bd189da077e10f81de978f0154306847d16912e161db830306e92dfe2d58634905705744154b5d8abe21e258cc16702be115a589c10d051d0cbe197840895ab01fc04082de8d471a8c34e42a1855608cc1744187879a0c3c1a041258f0619643bb88eb0ef21b7c4b58299048225c440582a1164a09f413d838b024a157c4f6802b030e2d72567c4d11429012602a804895832aac2db4a898bfa25e44e44a4f82e226ea522c8e5136f25e4405499f848221ba4ccc39106ed210e5f685fc907f221c0d0885c9077058c16b483788ba115409b8116906715b4443482b814e045a413c8470c9221ba006c05500260032411c1d90511206e0ed8288902f015400a801700261db23e0c22500af015402b40038496000a292c055026a0192290c5250a411eb630980048f5315b45674797804e1e5a3c6c24b0009000e30980028eb70c043d6465389a21d6a2bac41515a9153e2e9899e8a2b17545bf45018b9a1e32261c4e916250cfe2d087c0858b0bcc5e841c1843a2e12042c501186d01d62728bc680e701540098017002a1ed2038c0551331015e00a8ac080ab01544138057106614ac02a882700ae20cc19f898880b30aa452b40559046194c02b8833151218e402a8413084209dc41d40559512015c41984c30632210c411807500b201541ba8a4500e1015641f89b7106e07042ba8573151218e402b883309860c64421882307a20cf419f80710b26154c02a854f00e620ec2ec89830a2901ce02b883300ea14a426d8569067501c65448843107e18e41e8808510760b14039807100ea185c3d0865b099605e440b8a4f059a2c6440d42c580ae20cc421848d16b620aa042c1c10aea15cc544884307a2130c18480850f5217644d9877f13060b14605870d0a2a11b45e2834095132a2447c88369513208c4db883f0ca7194c30748238ab6208c41d8421188e206a411c5cd104526de2af81c08987130c19f8057136d130e261883b00ae2a22261c4c300ae20cc40d882b082a0cfc285855b188f277c5a04ac5803203123efc4210bc114563ce89730e7a1f7c04287a9158a132c30b864502ae14524b9c49112e530ce14f8c18985b0a64189454f80e601c403a8481091a121c2a78c2c92b30a7c2ff481f85862e2a0f8c1f503e206ea0e0cc47038220ec2ed8777129e1de44b587df010a1ea42fe8ae90bfe11ac2368c33059e236415586448d1706a44ac43f78a5217342fb41c180ae20cc345882710360fdc40b8423008602143d483d102f208d450387610ece1da44d78a550cb619640df81c116a60d2426684cb05de0bb40b9820f03ea0e1c5e243f787ee01cc0388075149e10e416688e105521e3c36483ed0472207a539c1a1167e254453946e5882e080a159c6e50565314e21b83ec98a306843e24a23856e288a627c2b5181e131a626c5cb0b91312e11c82669893063c0bd405780ae311e42185d11045311615585fe8c9f13540bf84f68b3f193c2cf4a3989a2157451c4c338792166c5f049a99352099a5d3c01b01892e860218179046a0f44265873d0e7e26bc52a8aab03822d4c2798a1e960707cc0fc82ee870b0e2c1c284cc950712445d349b393661862535c463141516462b889ec80af206c53580570ca60b0c307855b0b2129ae02b881b14d61e743d186590f3e2aac478865305861f7c04287a9046a166c2ce8a13181a0bb41748a07143e05c41e789bb0ce207d437b8ac894d7273c41584c38baa208a02bc83f0ada206c1618057106e07762ca859080af01c40398075107e077459a805710360b0c277833f150616442c98a450aa60dcc02a84c317422722261c2350f361e7c3d1896b155619642fe8a0709860bb22c8cb031411015e277805700b216424e0c1a104720aa453588e08e3b173c2e441dd88c62704618405580e2015438e801903ba045a38ec07300ae1c7408a81de9863121c4e44b6782560baa40fc0ab04a2030440f4a97855208e412847ad86321eb20a7c61b029e0ff2547c22d16cd289629485f2859f1674167861887630ec454b4975938a253c4ba4977822a115a46bc04312ed208e19f85c890170a642ff46bb85560ba21d2c3a5076216d2347c2c3120919061b984548a2b167446c44f982de131a19fc80b1076310c27c830909ba20cc19f883f0ca6133c61844f9867e20fc26e865310660fc41f584e50c810cfe27c8515101620ec347833f08be01d402c88d71066137c27084e30e3a194435d882291af202c41d88d709f1245e08a828e8d1f105c2a744f9901620ec48b868f09f2105c5478929105513e6405883b129a1a3c1f584dd10660c041848c33099e01cc038807509f213d42b2883709da1c7405e8a25059930ce34783ec9797159427b468f89ba13944198413101620ec26788370d1e159451c4a8f904e202c41d8059084e205c1f583ed01720c0461d84e30e39245e48b8843101629dc41d4a8587e202e421e4917988a245a50ec2a904a1245e1f58413143a2a14547880b087a) (ReplayFast.packedGroup 6 0x1a8e0ef8473044e1744317852d0c7913b645b8317987a230a16ec98f12d617f45004137826e0b260af811683bf0ad4164831703be0b7427f8ccd06322c6418e84ed160e1a8c03d87470a52279a583cbeb152b075c2a98513137d13b647e8beb03ae154c31489be85bb13b458c82dd05bd13b658c84ed062e128c2538ceb00e20cfa16ec1df062e0b2410f891705b913b658c81df062e0b24320897717d6115439781d70ede0d3c2768a9509ca154a54ac041007a102c3b2807900f60ad42c9852d041a18643ce898319dd13b6164831703be25dc320807900f62c643078817008200f41a7840b17d6075c02f803b08aa0ad427685c70a9618bc54a87510e9e19643bf85db0ed617ac396809101be31dc39b4a958ada2eea276cb070aa50b7611388d300f1077e2768b19062e13fc66681df05b9279e0098a9483bf2c6418b84ed09fe0b2447e8ccd08ae279c08b805f03be154c16e8b078c5217224c0c9811689279e583801289db2c6427682d68cc3115422b876f198e339a276c2c9062e089c2aa88d30cc20db403c834f07da086410f84ec8aab089c5918554862f0b2418b89e709fe0ad418c831d195233f408a87470b9218ac2948a958eca12043b58a950c3533f64bb8ced08a91a8e00983b9187d00b601686a299b3222c45e88c319b221ea648c23b192133ee2ed87ac99f316b403947ad91161eb44624cf78f5a22325c7cb8f10fd33d644687ad118d279e4f382d899e7222c43d823b04f913b605d84ec8cf319e43d74c939926226a678c55f111133962af88c093cf0c5c27f88fd19c90a8e11d82a292c7258c3dd431793ce0b24654811519da183c086828516320c2467882df043201e418b84ec99e3115415a82d311ce128c00b88170eb21cbc268856509ea1d443a786590efe1e4447082cd19de2adc4958ba918ee14ea677c7d10bb133b655a82ff00f5279e30789e6907f20fc437499193222d4a22cc459198e0fb24f3c9e705b133ae1a68ce985fa0cea4f3cca902be339424084a70c5a18ac03889e699cf0d3c1f649e782be331c15a810119d217241f684cf08260d3c21c85ef04b633ac11c8ce7111a22e445f886b0aba279a673c7eb19ce221c42e82a917e533ae43b887110b62e844234ce98b920fb4288834f1935339e3f58c9099cb32a40af8455156a020416b42d18b9a0b42671c8bb14062302663c0a5198d33863c8880a940322e450088be99bf1fac2ff480f901e231a66ac4e319a93376154887689db07fc03242c989da0b2458c801509d23352276c2c91632005410f807109da138c0ca4cdb880a0cea276c4ed00fa336c1a780191952331c1f64cdb80fa007400c832100c2045c6544cd98abe2562667c7eb199e22e266bc5ff110e0a7c43b44ed89da333266ac22319a707640ca4cd185a60b5400a4ccf8aba22fa666c227043e154a665c65918ed332604082e0998f04d408b4cc5919a226420a88a485930b24661c08100fe0b5a660c8b9140622fa539c29f14e5243646288c70a6e1764486880e859332dc1644cbf918e12344534cbd891a228265bc4e9123d0dae0c68c7685930dac03f8cb709c62efc14282c9032932ee24688a4996f2efc0868285010214c418d8cb700c932e646588b68a6f14dc4624cb7812607fa537c59514dd32d63a4874f129e1dfc2ec88bd0dc22312658c8c7117e26b445c4c7d9142280c451436b8c1e32c42e5890f094e183c00c8bbf050a043422a836b18f932ce32c87509963129c31e899c995f1b4c3bc85d910aa29844524cad995a21ea4cec5d1133932b643c8be710ed1ee63dc859500e932ae2ea840e8593088c16f42c7858e0b2446c4c83802a320a654cbbf156a116a485c3f107d602ac209890b04a1329e1eb8483082e0fe2652c5a10c69328e11a89de994310b46154c9f9536103419c80d900190dfe0bb817906fd32760608c22949f293c17649df8842277c50f4c9b8a4e148426e853096ab040c5aa4c99925224cc25684ab0019325e516855d17b9325602d8bac992721ac3fbc7f710ad324614f8959191f1b8c13e432f88520cba646c3ef0fc20312631c5a918c5322e19b804099130aa41754c878f82148a642c22b0ef12c3e195834886f30c1c58783789907004c00b87648b4b16942d1800c8d3f1a7c3344c81802e004c00a801e98ff3184039851108212b062af8ac097ef18f43194947884a2fdc63b456b853215ac4a386ea841313a4273803c837b010c0de85e082ff16a42d5800c825705fc10481eb025531f6040807f00ca04641b880930b1207fa5f5c45708aa04341b680648d470aa401582e9049e00bc0da812b835e1a8c0d340e385521bb43c7879d15ce0bac47089eb03e62fac09580e2951b05e4546499585d226541274c7b943e2b2c405494792d6251a63cc92b109931de11a8a04824b0adc0924c75930a251a639c5ab0c6131c62c2860e98df0a3c0af811898db281c4304c6b86c6199a634c25704e20972633c11900ca057c632c1d30511308605c8c5280ab0154610458580aa16125a6c05516992d2602a8b48961b0154586401580aa0052009c0550025005e02a801692030154480447780aa11da1e9c05507a506ce02a81b280cb015403248e980aa23a23eac28f0512057c3ea4c6386621482630c05500ae004c00b80150082148262fc05508ea11c40324bcb89a2))) (q (q (ReplayFast.packedGroup 6 0x145c46589bd83a60652465c07b19fa12042e48517137a232c3b58759164716543824b018ed61cbc5f38758850b0a144354ae38e5a26463ac8593192d208e11c869a8bcf165446343e785522b8a138c9b504e20f9c13885e70c1e0c241f68c2b017a14b448f8cb70e5a13943a3872f0eda1cdc2b683d108462644403455590460052138c55504e129ce6328064937b334c00a48cb8eca334c6414125937a2c04465812516460c245398005110e2174446883310de0aa41618bf2964714b43b7832107362c8a5b9c7c911691fce04087f296470f9c583c8d307d929ce45d888f118e21b4539887e960314a40924abf91a632a455a807f198d179e27f85e687cf0f9c2f7825a8bcf17242f382569197049404a85cb0a5214b43b783210736234c2e483ed0a1e232a54dc637145129ce2b68a72919717a43184125919611cc092499f8c020a644f5886e928b0a64154886e9197183c09247b5800a223a330c0cf05f10d8644488bf06c2214a07dc0fb177a107c44845a5928a2d4a25ec55f0b6d029e053803c889b0adc447434f997623120e0c8e5089904960e08c6919f633d43d68777129e0014410886f111e049415482c309790a0605f83ec83130dc40c4412593921f6c092888e82170a0413d814b021507ce2dd81f30b690736140827d041607320e0c5d103820d3627f85c881ef09bc07b42e18d3e06920efc23510c9075603984c30f69028e051803c838326f40ef8095061214c41a681c107d207542d281d083ab097417041d18ba232920e0c1df0a620d3c1a681c10636025418481d10b4a0b8427283ed0b9202f406185130fde075403242e185c233d22d2c4e51602151c2548621067e17442a9821d00e50b8600287ad110e20fc4198c4309f907460ef84570a620d3c18d83ed0cc2232c05282e100ed07062728b010baa2a5449984a5001a16942a9852703a207024a6cccf0bb21de44c7896b198213d466b490d8c7a18c216cc63505ba11520efc3090a620d3c16c80ff08be0fa412e800519ea221c44484d1187903fe0ef8ca901fe0fb216ec3bb15690b66298834d069e0c2416c85d1121a117c16e84cf0b9124360ef8ca907da12a466348d5881e028c55d48d388aa03fc22d48cb88ae198429280a503aa01da41dc239133d203e654843b01ff058466340fb909a106c42540ad81fe278405680fa8dc722ec46088c7101e2354505462b8ede0c841cd84548aab0f9c12e427187da09c412b4285834221f2113c4a70952232a08bc013022d077e22a866100fe2ad209bc62b0c02282c55f4095826e077c14289e706020bf404a8c4d05be089c1e1c2231725077e04a852903be0e6c04a852d06410b263028554812b20ec18c813710760a144f3830105fa0bfc0ef839b08be0ad418483e308e60c5404a83c30dc62534662890d196a123463e428586020bfc2ab8ccd11a60a1422e816705911b8e3718a9487870b4c00b84a70b520f0a276c8b7117a13442764a958baa1022546c2d3094e005a540c1d70aad23f62ed8779091a263c63e483b9076077c62f8137073623f427f8721152a2a0416f89e782ce279a540c08100fa3354259865100f123f60ef839b026e317c41d845f07c611cc15a830917360c8447e8a8103ae13942a985130b912a06486894d05ba1234500cb73114123f615a892911fa1204331894c91fb0b7c0b18167081520ee41d84ff153920ee0ef847307c60e6c22f830917360b6454e84cf11f20b7216cc4a3153504de09b82d8889b28344414137826e13fc626844c8c530a643148a80889b077c47e8137063a0fa41f18473151a113409b84ff199a077c22f82b500962804137883b01f52a364da81de91fb04dc27f8a988dc7059c2ea84a100e2005c1138526889b1b8c2268167160e04dc37181df18be11340b384ff0baa128410c8cf88dc704dc22684ff11f9171e2e38cf10bf9171e54085558c3e21e22a5c5930f5504f609e825c88a3220c0678848889b077c62f89e706a3086416b42c98782005a09bc13703be0b24226855502ce0b5a164c2c905b10b862898a5c8593077c09b82c9062a0fa41a8834f05c2171c2e58451044e152a228c5cb18be11d40ea862f0bd611440b18cc88c531b8c13d445181220b5c07f855500f2037422880a88b8f317c239863d0b8e089c314854b85ae057c22e854b0b9128063e68a01111a230c43e885705262a32500c7cd14022124445886f05522a32500c7cd05321804500896b195e21ea2e3c1d50c5e171c6058ccd08a20b5c41d8b229993057c591c0a900ed18ae4b8888685930e6c3b7832108ea117400d82c885c3077c1cd8b9b05c2174c2518409069e18aa170c13703be2c8c0b3844d0aaa0b82591c13703be0e6c5cd862b069e102420585c702c63334170462b8ede11d41f1862a960f3324259494d999e32c42fe878f0f1223c44a7861b101d04de09b82d88c57102c415845c826f077c2398c5f08be0c2409b81670c5a128c31584a719d601c43518219002e004c40b8015187a1cba10cc21f043207fa465c817156e005c00a80130eb21cbc3e88565129a200a351c4cf0a4d04de0ef86a300360bfc09b46a393ce077c1cd83210d460b5a16ecccf09da0b743bc85d9119613d43a787910bfa105c45342dd999e0b72500c5d90ef225ac3008a8d10ad04de09b845c93cf01fc0af8ab508b9) (ReplayFast.packedGroup 6 0x8e459849798c3625e42ff4bf397e6019248bc239122d169e03e807f0b4d35163e78805106a199a632c7cb100220c4333403d808200f4208439598ca0a3a1acc35906ae0e5411b4a1984d628626a1c881002221726a0c88110ba2e84424499988ba266422b4d3f917e21f464b886a9a7b34244f484ca9a77225c4298ba110cd2bf62ae8a0895e72aac36b4a47948e186248bc9a50c0116062c0891715e601e403b82de8b0311dc307858115f90496032810d02492c4e2be8b129a73142c04a85069a6f0aa45ab4d35857e08b41764d3387a22a3c2dd4d3181a2312a697c4a905aa18ca696c2390d8134ae236846b151d34a60ba84c699ab05c42654b99845a16da0edc1db022a2e622d3c37305b1076e2d381db19aa13ac1b9855895a7186c15a8ad2941f05e467f8a0f01d1349e4288d25946a290467f46778e4e0c2433b4cbb946a216263fc013002e00543a34b5194ae09440cd8b5087330e6411b41dd8aba077208dc01902352e862118ba0901f11cc407437f81120dfa633c5d518fd087e2d08cbb09ca151c2a785d30c5e12b4039821f0ab233341c98071170a149a601c1771805309620b8c2481ff03fc1f54afd95fa0192564c02915912dee01d8b7a8c5308ec314411b98ce046a543c473150d203e4078bec86ff008c1bf4d0f89d22a720dec4270379327e2ea8c9e98ff003463f4abf87d22afa619c23b18652a360b38a8c96ff17445bf4c0b84e6302a66dc4e31a1d2fb623983ea96030df458040fb8bae03ea3eec3bd19b50da61be836885ff0bfc3ee41ef83de07dc4fd84bf0b79073604c81cc933f2fb44cf4d238c1e0e4c2c64a198b9e10cc2fb4a119422261c53043db87b62862036c26b00d9348666186349a3f261c67fc24119fd02c605880e29a3b22844398861192e228a68dc8770aba21e268cca0910b5345e00d8d0d08b9345603b807b00f2285a5bdc04100f62dea689cc470bf933ae0098cea815b030413584390159344600d80da986f115461b845c8ea71d4c3ae4c8f84820a6440582b7191d343e2c3850a9a1b0eec1bb4d0b80c20dda482c8a3120a214a684c17910a5341e27085c89a0b11cc6644d039106335c4244d01958e183a67fc2b712092d9e1c38b6696bf2d7c62f4cfb82b2058c07e48338bfa180414c8832865f174c1974cf985aa0d3403b4cf187221172663c45707e2057c6634cef8156335a3b9c3710ee533ae00a80170e5d339e00d8376942f045c00b8a1699af05e4074490b911a21f4149823b121533561698ad300f1334e3bc896b10161de44b588e110dd332622b8cc707e1145e02f85169977128c5494cb581ae00f2658c3ed07d61a646544caf884a211a48bc1d7122d329621b83ea89fb0c2427e4afd821a2bf45894b7b846e0d523b9c77316f531ce2128856985710dc6154c65843e0a2a622c48d11210db6589836d0aad2c4e589806497d7055c2644b7b98be2faa35dc08901160bb229dc0130a75083e1458289021a1aea102cb7b0c32081410781ba8af315e46224b67871613d235dc1d700c90ab63c186590ef225ac1568b670c0108be11786ba98a3055c2654b0187520da2543c3eb07e210dc34c450f8eaa25ac505850f123929ee4f485b4919f10dc46749bd8826233c3e6474d92d61d344ac48fd8dc6317c25d45178186145a477c2c311891b8e62f845686030c0447346758226005228bcc5f07e1143e22f835d08a913fe089828a89db317c1c7c3f111de0faa106c01304190dbe1f583f1018210f21a6c11505150c061b7807a83270dbc00b412585160a3c10f81e0812b064c1cd80950a5214b461d891e812b02541c781250ba218d428785c885b3005c089845c824b064c239834d06020b6409243018326025433a838f03260e6c1a68b9b07c62a5462f845f0612117408a84ed060213942748b0089db2a043718ccf09da176c47e877914f632c21a6c193012a0c640928675032614ac18c812509fe1c846628c5f071e117c22e8a81022a0d3428b89bd0eda2a1c3b54c39855221ea605c2bd089903de02580f697e7073c1444a87950e1d625b9c421112d2b6e020803d081526b65b98894871f0e3c4d68ada97bf129c2548765002d0e3e1c78ada967f2f7c3c74adb832602540928a73889e0a2a506c4391855144e1e085ac8327064c4d685128f931f244018878935b0c0448f47c990062cfc43347658ba231ca2aac2b7110d144e0c9838f86320b6618a853084e3172c31941938a260b640928271012a183c0c9838f19f9064e1848969187e1e940c984a70aaa1d643a1876d0abe14a461c8806832725a43d2876515b60a240ec8193002a0ef41e08b928ecb25a461f83090eb21db43b2855f0a52201c296898f0e8e1d7c3e447ef95761fba289c54d05b10e3e632845508ae0e3c086806488a7044c14842d985b2049404a8ad305b2049427288f9012a144c24089ad08a60a2a4d6cc3f0aa21dac3b285930e09144e16c812509ca23e44bb8beb00821dac01e876503ae176c2a987770b26144c4a78411141a007a465c8bd116a21e4628886685b3232c09280951952044c08a82d914e626b25dec3bd0782149a539cca9021a14c418d8a72935b0c2467e848113590b6618485d105b2128c2538ceb160213a400a85ab03a926b63978759135a1d92465c12509fe32a418f8113022a04340328a9d0b92)) (q (ReplayFast.packedGroup 6 0x134411c822b0ebd1d1e6a489a50b26359c3a147378fba20dc00fc3eb07de117c5f68ccf003e024a373c17705d5007e65b826d123e02f427380750e6e1cbc373808300621d1c00f876d141605e420c896b0ae920de6af8cb70126172c20984390bda17bc6b78d2f145218bc3288d4f19d6005c6408c7f1752333c40b8593126a01d4373803102f2143c2ba47dd996e024c2e5883717da0fac1f78ccf08be02ac4e8892b01721f7450e8a8d13c21db250ecbdf0c621cbc571874293c32a344d2874293a30fac227839517d120de25484a70b9610e42f685ef0c930d442d58be886a32af463040938b96293404985cb0ede20dc21c83e319520404324845506a217cc473ca291ad90d462408637199e0d446478d41110d1926049876f106e0f8c21c8cb719fa239c6748648906f172c2fa85f70c6e35b2324ccb70ede172c1f18c3f17d216ac169807917be17a4047409381260f0e26e8bee842f229c44d888d10ae0f4467f8af30b6904de09b87910f2a2aac32c8a21042d086e0bc8850842f212c324888083ff18d40af899908ba037e181808e812707fc06f821b01262fb41f587e107de333c22f84710156085c453889b111a35dc42b4217826e1e443ca8aab0cb2172c28b8605104e278410b89d100fa172c31a815f1332117400e84e706060b4210bc5cb1ac6285c41b8d150b562dfc27383030785024e0ff80df0436172c209809307e2115466380ab06ba18cc31a86370b26333c10b88a7111a283c42b42179ae6085c4518889141e214a10bc50f0ca61a243ab8ce11a05024e10d81ff042e01f42e5851701be117c23983e5199e024c2f482710c5e057c2c9845d06ba287443588bf117228243a98652943b04dc3c88aab0eae282453d891d10c9024e04988a710d6223442b8259856e347c63b4093826e096404949d18b2607962da8a0913a1024e3c88aab0f1e23c42c48ccf012607946be801d09d2164c409c33b0a39085e2e58517199211d423882168a2f16a469042178b96285c2d58b7f0c5e088c2f485210366139c19d41ff81be120410d81ff17da0fac667845f06a204dc3c887930f2a2aac32d8659168e08d450f8c2d110107fe06f84a70952172c6b18481043607fc28b89e110262fa403c8a9b09ce16ac10084130b9628742f4876504462e4c1818216943b139c6b4821788b6117c62f81e7042e0d466b288b8842f04dc3c787930c4e295432d8679053a131c262817102ee26ea0ffc4130b96129c2548d6309022eec00d8013067607fc51487650b120d4450e41ff8b56104c31b85e90b12148410e821703fe287662f83f10156333c6b98d651a76287440583e710dd2eee5f487fb80f20d3627385c88437172c52680df069a2eec65b821b123e2784273807917d1086e25484a7043604541ca8012843732dc25485cb17d20b4c3b280790c6e17a42738d690442086c62687fb07e131362c481ff18bd2fa625484a7090233ac5d4853b174231fa5ddc5cb0bea0fac3eec62514e5188e29084e70fb90d3606f834d082632dc311891f13c2139c03a8c5704b21d1c00f87370e5e08d405583d10086033c2ae85bd129203aa311ccb711fa32cc02f85e917760314311845f07e1037e21c8d7f0fc212a40258be901bd188e31b8d5f0b9633e416a8623189a3184273807a99f3333c6c04cb39abe172c6b78d2f04e218bc668865119d6005c4c8c53b13220b325ddc01b022a33e406e897707ca02a21a6cd7f04ae0fbc05583eb08be2fb46678c8d069a2a7415a8bbb10d622fc45c885710fa31dc6598a2c9777269443987ed0f6e2074423887110f205e42118575177621da6bfc5cb087224ac5f683eb199e012c22f8d7f19f6360631a85931a7e35266a488f11afa1d7c164c96b059135fe09c80de83cb23f40f281fe9afb29ec2da85b71a32077c51689d0968f2184525885e967f21ac45c888d168e21f2302cc330c0a221c59f885c9a57129c2548016922f0aa448b49a58552181411c89a4868b02ac1a24bbb931e25ac5dd845f141504ee0098017007504e6048813902760fb22bac3d10e761d7c2ba84cb099a287c2478d2a9af70adc3944a11911a0adc5084d799a3e1922508c88d10ae21f450888a69aef10545074c899912287641d878f0f2a1b2432c8a1d104d3226405860510dd261e1328987191135d618285c89ae721444438a0f1141342e1f888d3018a0c146854d71810a02526b7c4a7133924ee297893a9adb162404a4d6b86761f026b4cd4b06061f02282c55b0a0a333a6b3c4e70a3d3596435889b1742215a6b1c01d002a0cec2d584c28a0309ac28041b189d2005466885ab036135862d58079065a023a6afc2d316fd35765658a069a9f353c19a81b316fe005a19ac5a9066a14726adc6d513ed35661e88d129aaf0ef41e0851c9aab18042b68cdc8437086c10b851e84430874110851e9aa721dc530c8a114c2214269fcd3f1171351e6a388c69aa32dd445d4d478586351a328c1150ca225da678c1d3051d1946678865083671f0403881b30a3d353e01f80410a45353622a845702261f04181804091bb0cd446e4823917221ac411887c807b139c274803c990f08e443b4453990e07520d8c51f0362063c2298c608f83148c3e0851c9a970eec1db851c877f147c1df85229a931d843c78a090c3e219a6a3c8c7117221ac0ee88be9663) (ReplayFast.packedGroup 6 0x23a430741c3870e0d02085c1c30215085e6798567161107fe271850683c705c454741db99a617820ecc4a7021a116c1ca8d2b06ed06c600a81d919a20a2201ec8f9007906562e88a4c807b1744526803c82bb174428b403f917221f45fc886a807b00fc25185d10362076c2d485ab007a11d42388a17032a0572088c111133106560af81631a2e26644ad801d1915057601e8473003e00fc25185d117ed00f60ed85ab036200fc25185d108aa115c3b78cc9183a057401e895b066e010428d8d0d00c6078c0ca41db836200fc16c84a303fe076c10b862b1a0a0dba0edc4a303fe007c633835108e6143a0d8c03f05b2128c2e8801f1abe08ac0ed85a90ca200f40d8847300e616a42e8833507a6114a0d8c5d108ae353408981b083b7128c6af85d1003e24245488c6108e60c02039c63d1a5d00fe47c85d1149a007c0ed847308be331401f8593003e333c1a9403f8c4200fc03981ff0ba218d428b82d709ce06ca16bc5d10c6a0b5c28b8223067614820ffc5d100fe07fa1b7c5d10c5e007c31e41db803e331401f80730ba211541ae876f06de188c66386350b26076a316c4e709d201da311c4550ede17446828d2300fe018c1a683768c43174452682d886a70d4c2ec88991ab2230a1a9c7790efe25ac55583528acb282443545038a060252287c455010201f455a8cc886a717f4510889a86a317442d58a9083b7333c0ed85d91132230c445887b07a20a7c56641db8ef21dfc3aa8aab14f614fc2688a211129024e405888710ba2704437403f803e1204049803f03b6117c2398350807f174426e89dd063200fa0edc093003e33142e884a70952358c1a984e70676076c2d5850f0a4201c448641db8952129c63f8c6100261d641e881da8a1f007c039880f087a129c1a984e70ba212a46b18079017230544b0860e889f0c4c42f43538126007c25484a700e6174401f87c1036635a417e83d30c62234c60a863c8127007c2e884810126117c2398a4d06a3331466783511132229455188c286a317643bc896b0bfa297c44d4093803e33142e884a70952358c03980930e5234ac63f80130eb20f440ed835109ba35c4675836f07e215743a180ab11a630cc1bb876d0726183a0edc01f156e129c25485930c4203fc6758b0d102e157c54f40ff8aba2a7a049c5d1094e12a46b18073003e2a7427384dd1ae203fc542807880e7174404984e50b42076c1a8877303a20b5403943518ba2129c2548072866b139c46e801681271744526809305b3007c2984227943e21c2049c5d101262934113822b9abe18ac3b7821705b1089e04983090ba2007c25384a912d206c467487c109ce1374042822b187e01e463086210c12089a180c45512ee064a10cc4e90b91085e2e884e70669024e2e88a4d0125064e2e883008127024c6af85d1003e085c239845708aa25dc1b7811303260864180cd4b09d20c0210cc5d1036231844c88cea842f007c6628093003e174454885a90ca2164c6af863d1a5e06c400b820d19d6205c2f087590a1e1de2049c9dd0125045e45e88b70aca230a049c11701262fb208bc01f198a12a425385d10c7a045c1a8836f0c5a29ca08bc5d1094e12a40d8863d06a216ac6958013102e0b341548b1a8127007c21e809308e60dbc23985d1094e12a40d883f10172045c1a8862d1439045e2e886210ff63182049c5d1094e12a40d8863d199e0d442c985ab156e34ac009894b0e59007e00f8093094624a2049c8f90126172c1a9851706a6007c21a8b4b0b9614b42f88637199e024c3cc8217062a2afc4cc83ed18be045c088801316fe162410c4117886a14b465b811686a7007c21a8b4b0b9614b42f88637199e024c3cc84a7095218846308217062a0d4c65b807886a710d429687991696333c10b8abf07da113c1a944fb8f0e25445164353886a0fb422f83091696333c2e484cf0152031c585850106a6223415b8b3e86a7171c3c788f10daa20ec13282b70aaa20fc27d4217886a0fac1f7845f08e202ac11b835b00aa03d46448a108127007c21a852d196e23e40498d5f026e05ec63141378ca2045e08b8315007601041ac411787d611c45bd8237065a0d4a049c8f9196e172c00f84350a5a17c425384a90c4a18846308d61022a29cc65483ea803f007c251897b17920ce419b809311f230dc1bb899900c220aa049c4a317920cdc19c842b0b9632dc47c86511575007e47c85cb149a007a01fc4a7095235aa00fc01f0b9600fc1a6862a807f024c00f8605007e1dbc2e584a7095233a43e0822b187632a458380610bda045c2d58216807f007c3b780930b96181401f8d5f0c56139c19a82d8807f024c00f8605026e32dc3b785cb094e12a4674822b187e00fa302c5eb11cd00fe2e585f10f821884273803f0a4108ae23884731876162404a87c0826f32dc00f80930b9610e42f685ef07c635bc697864919f9007e11585cb026e2fb41f583ef199e117c055801f125602e465b85c909ce1db43028742803f007c09bc22b0126172c20984390bda17bc6b78a29199e085c2c985ab026e117c1f880ab0c4612a466382708c4732045d48a0f0e51085e6b7862f0c6212a416b82230c4606ca09bc137042d08ae65b80930b961f746af883717da0fac1f78ccf08be02ac39b892b017232cc0bd85eb0e8e226c43588bf117221f414283d1140e))))) (q (q (q (ReplayFast.packedGroup 6 0x1df6006841316751dce3cc800c8ed70f4c3be400d841a00342108c7e801b08342098015002e004c020800d0fa22b6c49885d30ed51db602f81d718a90f661ec84d70e351dae6418a7704191d661f7839b15710cee453885708320cea3a3c2b518ed1d0e2ea840702ca1f0239bcd570f82059465542318ac608c2394c5cf14a11c4e62c8b1e8ceb173426e84db044b08942914651905a007c420464995720fbc18f847e8c5b05dc09182ee8c57128c4284623838e09ea2c7cb850aa10cee2c7885681bf037c19d8d4b10250cee274862d067601ec6304621962a231a301c8a708c6227a2c7c8c7197e163c4e445b390ae21ac458889b114e05e42518043019e2ed22c8c2c30c3610642c7c79d0daa271c2c7445999da1fbc03b8cfd08b1163e56e868e8acf0a3c144815f18351136161844c88a32c9422882688a37249446345178fc6227a287cc0b164912be14c8602875f08e414984ae83e71bdc37f867100a60ebc0f944ed93920b0c6ad879c89771ba44a786ed0daa27240788c5a81b7103c204816501b512be5b589f0895305945e844a788be2ff206dcbd101b60fb400d847b0641128e06784190405123e2b78590891706842b68bd688f310e45f18478872f0e5c5ca447188ca34a221bc4d90e3502c615480b087b712bc00f84b287a714bc4c443b7855208d460f82e8875b0aa416189eb01c61e5436486d50cb2093c58b8bfa871f007c44243878daa038a1c0c88512b221d21bbc4dd0e410dbe5a5887086bb120400f835d118e230c59188be86bb007c1aac63b14510c5e2e8858e8607005c00980150eb10c062e885ab0c5d098615b826085bb044c4cc42178cd227b4323821701a22f0a164cc0d149d085e338863f01a20eb20f1c2b7111107660bc884a839f0dfc1a54193891e304a0bac9571a6505be29484dd0f8105765ed8a1e826f0f441938a1f03c6132a049c16f08b901ce2e8808e80c320745b18818807f01c40d98b9b0a4d00f62b6886a803f23e4039801f00c200f4049831d116e21ec45e803f026e0e1a030c03d01260c74184813700c2117c0ec88fe80c3018422a8093156a0edc01e832f003e04dc16e831d0b120254184803f0ba214740c984cf18421f344a64137812601842398455156a00fc0ae4093807a07b400f8093116e21ec45e813708e600fc1c3416f876e0c0c4cc4093807a0184494801f026e11cc049413780c200f465282d680e7007c634403f803e31a40ca8061003e00fc45e88b700e6007c46185d11abe2a442c985a9041a044c22b845d08be0d7430f891b123901ce01e847308ae05bc543403f80c205d4239803f07c6162404a803d003e17446af8a9105ba16a422e8675026d00fe039817508e6333c22f8061007a007c49487cd039e05d42398ccf007d01ce0ba806100e5073e2ec82c90ef104ee0e7848a80e700f421b847308e2007c2e88a910b5208dc039813a836314fc48d8cde8277357c1e9801502760d520bac06108ae04344bb803d071e05be6878cfc80c3065400f8061117a22dc268816f06120c5c0b78969007a0c5410b801f00c206c41b7416f842e007c0308ab7040222dc45e88090fa6128c240803d137a233c42a830108be317c23981e71186282c3c9865b098a131c0ba816f13750c0610b8061003e27342e88c5d0b91085e00f8061117a22dc26883010612085c18bc45f08e60c5a10bc01f00c20c0401e831512d206c400f888b157e32a4080887b007a314c42a8293056e085a0d8c4a9094e30fc0d84301803e018445b887b117a0c0422f847311860e045054301803e018445b887b117a1574268830106ee0e1e66c83818f1e23c4516886886ef007c45e888b0476120401e880f182a104c21b80ab11a621541ae829302f2094436586cd13261d5c32d86eb0a7e132c2d982ee8603007c0308ab705a60ddc48a801f156e0b4c18041b183621daa1bbc01f156e0b4c01e8a8708b624446914351858a1c4c1b441d9999e0d42030c06108e6333c22f81d90612176c3bc8351931e25ac2fe8cc083b3018423981d9003e333c22f84a3090200f44de88cf0bb21de44b585fd147a215a0ecc06108e6128c00f809388be024c65c8ccf14ea00fa049cccf0bba1de44b585fd007f076401f40618952129c2518481007a0cf403080931a56004c00a8c810e5233ac3ac808300621f442ae84d10bb21de43bb8781131e1d544e2865b09ea0c245b2830706221bdc38083f111a60d742a2853f0392165c1ed832907f1024e04988d106a10dbe55f825c86a70cec2e44307870e0e0426241d9917e134445c4125865a0c1a049c061094600f400f812518421f34049830903b20cd44a641d98946007c2ee8cad0ef21ddc4c788eb03b2284c27a8335899e2a720ecc55514c1024e00f84a3007a30843e6801b094e0fc446983770726183c667890b0bba1de44b58092824b00f409283151a1e01e2092c4a7007a01841f584371a162a72030c4a9094e128c01e81251a56004c00a8c8119d61d643e8855d0bb21de43c0898f1316201c184806118560fc46778ba880c30c2425484a7002600f41c7806103b1049625484a705a60cd41a981b10512073c0924353807a0c6c4e68351953a0cee27384e900f10cd6169803d066a0a2c0868bf2866b0184031831b0516045427643018c7a2bea16cc4df0a110b5e25d84568457) (q (ReplayFast.packedGroup 6 0xf0416983b507b60ee44914227887209da104c5cd1449035e154823914e102ee29685150176035c1044085810a144406b8caa83c3059c14541b388be2e9200ec01d066e19d209ec1670365044662f83eb07da32a418d852481fb05dc26540df858621fa062c87f0a36238200dc01b08ba33b464640bb844e266a00dc01b00fe0442048cb5910d9023e444885d1102165455786e0810b139c274807680eb0cdc0474019803e11cc00c8a2900ea2fb45fe8c15087217a421a85e311a6183c04285850b0e030c05d88fd0fe6144c06f408588e6006403a8c1511a6183c1c98bed0872024434c80850699024603a8bed027a28a2042cbbf19cd01d600c8a29157e10ec21a85e308e6183c04285c8803311cc00c801f012221e446080c5087210ec05580bf18e222d403a85cf10ce0684161823912a6257203ac473018a10e41f5843b0172024400f8cb700ea01dc67e82fd0fe6144c16840c58122007c4608019018a3424209842b086a228c4f4848d0e82132a062c47319610246514801908e6007c048842b0872178c07e8c1505ae1a643f98bbf09662c641ce80c5069a017c143890f03c10e762398906869b340406240fd945202442f184350bd210ac239801f1952043408a811318e21dbc22a87f307b6144c1de8cb7011e01da048c47307d632a40868c71022628a4048843b00321a6408a834d003e173465b8cfd08b21204273831505fa0e742f5804b01fa031c276885b100e21da1a6c01908e6007c43f834d07d632a4086811518e222ec436815d113a0c5465b8076869b28a4239842b0bc632dc483834d00ed241e00f811512ee2efc48384b2920b10d459d43019146214c3e8890484e309c44ce830105aa00323a8ca6909951d1e431803b10ea24444558a2d0ea2196431b85cb1216213c64b85930e8e18c2488c63711fd242e431803b10ea2dc4449815d11fe22aa0aec2350aba057451648ff8c1a279448043ad84720eb2473c637043d237e11c82c31329122e47182a909161e3a46ec857002a226a417c5cf137d1cb631b872c8e131e6c38483d112fa20ba468c36518d5233e4268ba110c120de2a3831702ce020c1ed482b8846212240bc42b01b5204e5aa82a281b7102420780db02ca2f441f7480f91520f5c459462f911e349442c41d5914207541eb88aa815302a403b453b972221da1e0c63102ce18ba147cc311159089e217852d0666237c1e0853a826b08d4113405784ba0a3c052813500ad201e16181dc844b089428e46f3857a1bcc0c68a048caf195c00a4763980a1d8c00842ff95021db41dd82fe8ff721cc597848d003e21fa018c03108111fbe0b383da8fc726042f047dd87820f6a3eac01502f2110426547d19482128a291c0ed01de025c05a43bf877e148c67485088f83168c58245598aa615641c983748f732cc44e44773835228ea16fc5cf0672355c5e4415f851e0a240af82de8e870e445c2472f958e182a396c54f0c821c7e16a82d3001919062a782710eca12b6256800c8c671d8c26245ed908e21c400ac3d10029179605d80768b8f19044bb80768b5b118c2c0cbaf15ad14ee6558743152903ee07d88a510aa107444c445390b2165442943b5801a05ec5de439d9aae1f0203dc0290f9501e628f83bf0b5901de03b807b00f200321c0cccf0b8e118c1c043598482220a127c5d718d104b60cd80070e3e093c0968baa86a700d401b8c4a8427185c109861a868f105c263430387a2118c689420d8d5e1c3451d8aff068d07564508d27110d020e6618631078218ca01dc8d10075006601d801b0032020c31b847312ee30fc4e6858112d1046642988ad08320f5c53c403b8076183c08c81d38f62161208cc1190076074c30781d50b1a0e741f541d591d2030c1f641d3810604f62f68256823300ec30780830c6e017c0fe825705120a3c02b85e502260d4c16f403b810611cc3ea890103a6095c01d85e50699020e306811908e6020a08cc60b0c1a006409e8b4915e2029412e40838c1618343ea81fd120100ee03d807900ee00ea02bcc6f0511010621583330a5a24a4018c3b506b1005e2b68ad6802b05e421184cc802722542ae8896801b004c00a8017008214ec3978c830ba2003467584dd03aa114c2c9852b18fe1cb43bf8aab0021003629d8015002e004c02080570e5e320c19f83030aba134401d820d001a177c3bc898f09ee067c3c186590efe2aac0418031046a282450385990592005400b80130082015c3978c83067e007c15a81191af51cbe161872d0eee253c4eb85930c36120463389a319011cb601d820d001a1782166c5d3137d05be2408a3c82330054009828b0232017c56c403b802a005c0098041007605bc63f852d06b205bc21a8c7e82df005400980170e5a00540098017008217340b7872f0ee6320416687b91906007c59a848317410b365d482cd0f72320a166c7d10fba0b323dcc773190212343dc47dd84721dcc6408017002a004c02085cd02de1cbc02b801f067e2cd418183d70d351f463b98017002a004c01d80ac8f73005400b80130b9a1ee455786168ee7005400980170b9e1dca2c8c48d0b211df62418a788ee710ac55d40b1858608e4058400d8ee631fc00687d10b9e1df23e8c77318fe104c00b801500262aec3bec41519011dce0068413002a005c009804100761dcc3be85eb06b1) (ReplayFast.packedGroup 6 0x9342c984bc849b175448641f98eee271425141f1846a12f2066c1ab06d621ec42380cd10e6033c20f874b040503362fc81ab06d621ec423885b103a1edc3f682350d1e32bc0bc89470bc20b0415f82b70efe1e043c18aab0d5e196c32c89ff049a07c40fc80cd08e107e615989bb070a281a0f8c33303e207e40fa81a914120cfc2c98879008e28e443b424d908e05e440e87b710e204d42f6838508ca0932347c36b10f606ac423887f084a265a1ffc36b11da21ea0d5c36b10f6211c42d88750ede107c3688847019e21ec20f801f10fe1dac2c980df103a1edc3f6868f035609a42e085c3048a06a410885db0ef21ddc3c1898f129e27144ba865915860ffc46c86710646190c29082f1178221c42958877046a13d4606848e8edf21d4439836b10f6007c43f876b0baa007c4f7436b84da216c2e6876f10e61e2c43f89ef06d51e2e423879910e208d4215801f10ea17341fb85f510ee18dc43e856d08c6195a3b7c8470f3221c43b7801f10ea0f5c24181790efb0f442f1476f908e164443f476b8c26037c4d9436b908e184c06f885b06d618623adc8c71176122c4364751982e22fa39cc5110b911ace5e88d1106420fba30ec05b185917ee0aa88608a7315b440544c1992a0f9a25dc1a9146112e65368496895b118c1eb85ad0a72210a253c98f12d613d42fe8309094d127e44a885f138221c2248c39b187510de6208600885f12ac25642b188d20ac21f9c3d7083628521dcc11501510e3e19c89d480e301c4290436d894a128400641f3848610da0a7c49f029d047616180e281af0ee43f740cd890224a2047c08f009207ca047c85d06da21bc08e808f071e223406b8917019a221a1c7c08f120a217431b888f089a08d41a1842f071d0d0e48284390685023e440885d06da21bc08e808f111a035c4f588870f2214a426e85071556156c5a0408f9102217421c836d10de023c447863704ee221c0ae8889043e0a1a047c88109220b0c047838f0a5203221c7c2c310ba08d41b6886f10761eec41087f1110e20fc46f82a5069a221461884870f3e1e8c5248aab0cb206b4311436d9256095c02a81f3909205e442e811d046a07cc441804111020db402180150e7a1d1431389af0cb203b44bf8a3a83e716441c780bf87ae02fa08ec5cd07e6223c08e81f308d622342308885045723dc00c411d88be04742368465111a2214115801887e7117c00f888508c623cc44643418abe29ba0f9c6130b9a07cc440852d086a17c431c834110920124020859111050d06309850110ba21bc41d844d046a0d041f9842f8792166c556897c87e7217411a85f90f7620843f883f305da0ba425c82a50c8a23640d68a4887e71bb437486d5129e2fec61881ad085d0d064fa86ed0daa316c06980c7125e220a0f9c3d109220d040f983f30bf61d4420a84c1110624ac41d84ba8bf70cf46a18595111213941e8885d140e156c3dd88210fe20834552888687e70cf40f9885d046a1ce43a2894f0cb20fca0f9c34109220cf4424836d07a20cf43dd88210fe221746a18a070086167412687450e221d441a4820d03e62bba126c043046a05e434886b30cb203bc46b89ff160609342fd82b2868312441e8845f0f7620843f887610eba1d9c3b48a55129e196c32c84c10ea22a3c30e884902f2132c240848d11062ff45e4830906460d0230ec33d07e710e4309845f089a24ac618886f011e221457383f304562232260c6130982217411a844d05d9124619e84910b36350c3ae894f0c391d462498cd4841b0f445478d330b7a1674338848e81cb010c26e80e50419143629789a687330c741cc850c872f10d43b5831d0a5e015411bc35b06ae0ecc1cb82368e8f10ac568474189c201da399c01714b60052217c6710e6611ba1c7c38f111d081e1e88a210b7a0e941038670806310bc2e780490a5a0ccc01845718ae20a940d18bd48e03176c4b688e28a971204203854b0c2d13e624984f88d4f1a9c0d74623846a27d460682c90ce2123c50342c78482191c3218a8b058e188a34cc63715f115d620a85748ceb007c3a341b18a6606c22f4c239130d178e20c87508b0f10844dc4261847609822bfc41919ad043e087828a817b16845214077817a01da087c10f00ed02e605c8076816f02dc03b4115822a01da052c0a500ed06f643581bd113515f64588483114d15ae02d88268a93120c1e88c050996118c25945258f222aac048451b8586231a1e9c3d30c7224ea289cacb143d12ce0bc885688b31e3c4d78a3a88ab224c4258463017f10643be400f817e003a227c2b70ad5083e22788808313083c0c441db83521eaa0c4c01f0af604340ed818919e9076e26f891e8313043400f8b4d0ab606241f9841303b61eb20c4c01f021a2d3408e855b0f6a06243d68005084a1eec41087f110de176c3c587790eee0abc4b5894f0bfa2ba44b982cf08d6199a1cac63916e10db64158880841f1ec45a64189908e000c424410d969a04342bf820f0a9211745a6810d072a2bd40c4800c841f137c589836c8313137c00f81890afa2b5410743478e020ca2094c12902620d1a1f9c0bf08ea0fb21cec0ab122d0e4e3b7875b12c215421c3c38717150d0e1a1831d0c0e161405f83f2869b10e400c8473087602fc11542d787ae1344168c23903422e02143c5cd09ca16842a38317106e))) (q (q (ReplayFast.packedGroup 6 0x6ae13589c280b730b402d84ae827327ac1f38af6814f06ac2c985cf007e01d409c85210a3a0644053842f1791029e2e783f505a6087414880a71746103a09cc593007e173c484807506720ccc0068d5f080a101c39084e90bee09b40258138835700fc2e78a5312cd0256136896681071734309803f0106025421c86390be105ce27384e900ed025630984530b2a020c2e68613007e18e42f885910856228a041c5950c2600640418453051e0b0c3d1865918ee219a041c01902e6184c2e6803f090e166c2ce85950b26270c1358867171e06ac11c8b751492137425d403f807e165401f859b0b3a219c04a80190a5a184c2948d51010624ac5c781ab834208d441a87cf100a0a3c161879f0f46237c5558659054a188a0b9c5951159020e45684871a7500fe04a859302e6172c31b85290a5a020c0d5808f007e225c42f889509f606d4438403f812a05cc04186370a5a14a42e5803f036b1ca440b8511123d00fe04a859302e61a643858083085e088c1008637035612ac296804b0a5212042e583c1003220ec306845f0856240423d85f503ce09b404287ab007e0cdc20383ef027202ac0be81b50f6e21e442d88751a3620743f68597046a0f4450387710ebe05dc0b8871911a22a2c1f08444836b025431b860d1202079c04785930d320ad400c829316d62eb417488630b6206d416d86cb0d8a1d3c55586af0dba01ec3e48061061a0c3c5a087e9102506d60ef8293143e278c3c240838a5a14a404a859302e6172c31b83c10e1600641ed81b5010602b6449889710be2254448801305ae21c2041c301125602540b985930b9618dc1e0870b07b6006405688ad0cea020a056c09502e6164c34c85cb0c6e0f0438584810a5214b41ed83a1015a0c041de804b056a0dac45a8865190e1664118826504c6031c0d4852709ce13a409cc439027202e407c423187ae0f4420a86d70db22aac361865b0462064c4f98b6f18c90dae04a81730b261a642e5863707821c2c24085290a5a0f6c1d080ad07ae0ef415a836b10ce21e40d0823906f61a8c0d482630dae1abc5fa437b812a164c0b9870b090218dc1688d2d0ab61cf4617860886d70f5c20a85930e1612042cc855d09a20dac3d988190fd2216c11c85c50d7e2f3c3618749061a064c1fe84f715160344604436b8aba0f4431b8a070ece196c5c68a4a860302540b985930b9618dc1e0870b090214a429683db015a06d42c98699056a0064180836b115621443e88d52860321e4456823906010dae2c98699056a0064268836b10b6218c42283d7047230d21b5c15d06d506d62e586370076020a056c04b1122228c45088cf11422184056815d10e505ce46085291aa213442ae852d113a21b42e685990b2e025400c88b310821f6c40883d101d62c9c454880f082a0b445c7892b10b232ec39389c715561cf4118819e81d722742ae886d01d6057443f40eb885622741e8886d1256216406d804308460c8c1a48a550ec2024204ac52902e603ac2ca8173003e23042948d51117e14b444b8589012a333c4f481b508be2ff445183eb091a10e469d41b5803e23042ce8867106a20142fe879312d6196c0da845308460dec27c87a70c2a1c220dac5fd0f1e1b24433892b087221e41f781a1015630a43bd419f8846120c4f98b6882e714a4667852d02e622fc45a889710ce06d445641738a52333c2968173033e21ac431885f10ca216c2318ad709a230f43c983090cb60054602884510c20e74611419f833e0e6424f84631156057443a419f846a067c1ccc8b91136057443e419f893e144c30f41738a5214b42cc817310d6218c42f886508c6005c3c9892b0cb600544224173999e05cc3eb883d116222e444d83d1140e1d843b38769125626bc52a865b0cb2359442b88d711ba31dc25a819f08ca11845e28c9282e7092c0b9846308da11ac495882d0f8e224c455884f07a2281c0bc804308461d843af862712d615e45a1852282e708d449583990cae1fd444987bf112a005c3c787910f2a23c455586591796281c63b8173033e0b044dd439990a2213c42581b5802e0f446ae4131916a2bdc39988ac81d70e6400f852d113a23042cc85971aa213444368019118e21043ed88110b12025466783f107d602ac209847908720f4442c804301d61a2434686870c4e263c4b58aab0e1a23ac39e857709ee17fc2fe8a1f04620d244648131036a2f141344399803e14b46a888c10032231c667845f0a4a282a00ec52900390d5e00a889c855f165432940af855e02bc5e941cd82021122003c0b3000e0732159c31d0a5e10d41ad835707660e62126c59b09361c12117c4e30e8107e612e890108fa16141f4850b19b61d020d5c5d3152618c4169842e819b0dac43d81ab0bb61ddc4a780cd186221fa066c36b10f6033443e85db0f061964413884706d621ec0d580cd10fa216c1ff85db03f221cc159877f15560934063822e849b093443c82ad89ca2a62126cd5f0baa216c1268909001a0ce4208424d8b2607c2117c87b10fa07e443982b31abe1e0c32c877f15561de43aa896b103a1edc3f6847110f209341328269055a08bc2e081a9035a12f4006813f121223445ae89fc897b17542d483390a4e1374535887688e3357c2ea85a109ca074448482b5001a09a40d487c0856712042318a3c849b21e415a887d046a) (ReplayFast.packedGroup 6 0x440758766808f21b42e6804700b6259c00ec01d0076286402a844d10b2010463b889d01d61bc200ec5cd12ce10ac436887f04da325c05d88bb0096137400e89d305be028465a80f307da181c0ff40a1885625ec258815b01f2003c1f48c7080b721b42e688b311522c9c02d887f192e22ec0508799068609b2050c4dd10fe08e4454886d046a21043ed8811113a0efc00884150ec606a43b0846508c226bc36a89c70376034c5d88197033a085a02dc03b12560402023c5690be217cc4548b27082610e4317803b04d900fe03b825c8043011c2e68083007e029401088a900b604d4453405b808e008404188a9003e227c23188a30abe165c2cc80a50b9a00fc2c9886100b6023c0a080a10a3e318c27484e7001a0b5408740a18b9a05ec05084e90a3902861988861046a007c44f84631146157c3fc87c310520cf40bd800d02fa063c09f88d915161be41f08b4b114228040988713187a1e2404782c50dea33440e682908043029c05280830042219c436801f10c6118c241855f017e2114280885b047212b2010c021016e007c05385f9014a011c5a58501199e02d424588750ff620743f688790a760f5c23185ad06ce08d42fe878f0f221e243ca88f115561bd432c8a07088e2f2c1e786c1014218b43cb40b591562cdc64384ad1169008605b801f014e17e405280470b9a020c01f879904da092c5a58ccf0322164c57b85990b2e08d4231846d08d619443e387fd109e145c20c80b50bfe0aac4f68671058227d401086ec816b10643c787950c4e1b5432c80b505562d5a0c8c235014e173401f801f0b26064440a88530f5e1f9442785990b2e157c30f83d7090616b43ca84ad06ce1964122824313ea236a0c8c01f0832033c0bc80bf115a187c3c787930042196c6274141810201f41ed8d5e816f029c2fc80a50c722412053c083014e007c00c88c6814f029402385cd010600fc053880f07ae10d40da88b0814f00fc05285cd014e02dc09ac435036902de05b80a5008e020c4608b271aa221b4268855d05a221fc280803b0203216420c862e816f2d2c05240a7814a2d2c45f85970b32011c2be88b1007e02946678799014e106442b826b1045029e053824b1045029e3cc8435117220f440687d710fa140402a8857096621ac25180bf0bc608d4391872b08ca11841e2898f0d221b6c32c80b506b60bbc0fa84fc814b164c01f8047014a04d400f814104b6164c01f8047014a04d400f80a7016e22fc44d857d07a21054080882309ba136c19183f90e4e05b43868ae10a0905b63938aab140e21aa080c5cd035502de05380a5003e02dc44b88930abe120c2568239125621c205bc593014a007c01f825b014e08c420a801f0b9a120c2318c050e7a1cec4e3896b0e320ff41fc8139002e111c06383230202148426d851d00e6064443b80b70151029e12d80a5003e011c2c9803f026a029c44d857d10ae12cc3be40a784b6029400f8455014e164c01f8083008e029409a825b003e1154132848308c6187c08c40b5819e19a44f6867f0ce22f640b68245016a03a2132c01f0f26196c132828f882a1522132c96b0ca21f1c3fe88ad109e157c0bc857484b7164c01f8047014a04d400f814107ae224c4588231014f213c0538862846322b42af889307a224ac4318875140e2b2c09c414191462244453860307a2157c30f8791155631b209ac5cd0e161a640b383db01020ef46ab852109d205ea098c55f15ad029e21183d1007e164c11a8043014e03ac3b386f1140e281466782b50d3103ae021817908460f444c5870f0cb603bc5a980150156240a053c5cd09ba136c28f8323035204d2052c083113a21b402388a9082a0f4446085cd007e164c0528859087224ac2f88b8f0c72057400c88bb101e2c9c26e84db0646142433b83f8814b08d40238083115210541e881790086033c05280ed00321a344638aab19ca287a052c8a9101e2c9c2f140a389d2139c03b825a808f173401f804712cd01d644b801510a5011e02380eb003e029c2e6803f0b2601d42b4813109ba13a40a085210666079c05580a5014601dc4bd86250516023c11884b3075e21f2118cccf186615ac1c041e788562ae424883ee828313a426e842b0b9a146446a8ab907de0e6c0248041064104c654c80eb808e00fc038c6390ad1011e05381310b9a020c01f8593006201c442c804701d63542038c5cd036a18dc38586990782153c2028070808f173426e804709b621b428f889d064606a4211804307a204d61a4893f1475029e09885cd007e020c05d826b0866029c0da887f113a21b40ae8a4d1175029e219826b0106029c43f875b020718e413b40a7817609ac09880a7113621f4435815d06ee22e2053c1310abe007c13580bb0b2e029c047894503ce04d43d988190fd2218c42f885b08c60f441f38629192210dc38987910f1214f40e48141020e040c54786dd058e0c2c1c641358abe08d426082e913c604d2053c26b014d079e15b808e82631734041803f1182007c098826b0866219c43c81b5117e2bdc05381e3076d06d631b85f08263214c04188c1003e164c4338235036a281415a869906ee22fc0188131112d06d642980831182007c45685930dd61bc44b5865b036a22fc57b8017002a22d40238896836b020c46085cd007e164c31b870b0be22ddc24084131a79)) (q (ReplayFast.packedGroup 6 0x42a057c06101122074027806b00a201a402680671a8a02bc3b088f1145a20c4087c4dd123d039e26e8aa48113097412788390156030440a8061015e1da432c8761135e189c04580870112039c35d825f037d02be010896e80c302bc272854d10720184418810b811602342ed877f0a0e2aac2c540618a9a20e4030883d011602342ed877f15562eca077c5d1108101860578061019220c2030c0ef10721734045808900c200ec410810f05da0af40858650821f02bc272808b010e1bb437789af155606fc345896e821700ec410808b01120234085855b0b7a1da432c82b705d9042e01d882101120234307860b08be18dc00e8487057a132449e86ba80c302bc07788390b9a13bc272808b011a207403086ab135e264c3b087870b7a25bc410855b0b261db4307851d0aa211dc3a140ef8bae02bc272808b010e02342ed877f15561abc2de896f037e156c2c9860b0352147c2e8863a815f02bc08788390a5a209420a8a7d105102be0878839009e0144033806900d601340578c650116022407780610d621abc4d7865b0dde1d8409a810b107904d6045808d176503be0878839009e0144033806900d601340578c650116021c04680ef035206fc35886af135e196c3778761026a2ecc41e413581160224085cbc70c6e0bb44b78b390c2a0072077c10f107214b441284e5010e023407786b1135e1c3c3b0834906462e4c2c9896e81df043c41c852d009e0144033806900d601340578c6516fa097441284e50116021c044808d0156042c5cf834909e60c8c5c9892b0b2620542dc894901dd042e055808701121c44348810a821f176c3bf86af015e018412e80af00c204d40878829018220542138825126612a449441358156021c04485df0f02262c085c0ef0215043e20f810b81822052057c5290a5620e441288f70baa20a420d883909ca022c043808d0bc21dfc555870d06960c242c5850a800f001c3c640a590121f4c46d400792d625642af896b003e056c576829f0c0205f43f388ad000e137c3e3896b053e18044ac838b0ab605bc36f8993047624b4128874d03ee026c18f831913da0294349810a800f05f400f896b053e18043f3815b115a137c57687c7021e2c844ac838b02de1b7c4c9823b0e3624b4128874d015e04d4184831d0cda19a444986bd0cfe176c1e884210b4a001a0bec96b11c504d60fb869f0269043e001810f12d627ac0c4817d0bf210ac21c86031af2213a09ecd57027906262318a5882fb264c4b5829f047609441a2860082df056c001865082b725ac558413589e22eda098c315174e0fba087c01f003903fe331800c81e7007446240c399fa25a422d409187921214262405780ae024444e80c301e603fc45d831d1176231c46285dd0ef225ac29588e110fe17f422f83f1045e142207fc057118e231463480fe81e7231c4628413084a14dc42c80f3117603fc615845f14e903fe380887e81e70c745ce8c9d08be299c43f40c38122015c4638ce5118e15b445d84df113a231c2b688bb0ab629fa048c057118e231419e84210bb21e0432d80c3117602442ad8ce509be03cc43f8d390a16188452f8357164e21644da8ca081e7231421085d90ef225ac46382a91a7203ca05bc4df016d024646284210bb21dfc555833d0121030e462842100ae17643bf8aab067a231c2b6809080af2314061889d0c76015c07f87df0efe2aac5e388c10aba024207fc8bb03f2074c30840c380ae18ec07f88bb063a07e41f880c30b0a184207fc35500ae18ec4628bc7188613bc4628ce3061203fc2128537193a216207fc4ef19c60c2446088c511660cf42ec80f50eee1e044e2865b01fe22a45938ca7060e2d94080c32916c20c4207fcc9d0eea24a442c845f02dd03d61e4859701fd015e02b87b480571e0c32c8983045a00ac15c8599038e19aa02bc057118218ec5e340578c76231402b88ff1175015e29984ef01ea21fc397860b0c1a0e7c03281fd1452015a07ac2390bb61ddc268827310821f6c40886bf01ea0f7c51488b281eb2f9c26885db0eee1afc17a87810cb61dfc55587790eaa264c2ae8a370336068c325800b0d7a1bfc07a80f90622108460140f587120df407a40f989a219b433486bd0c8e0bcc32980f58a8a16640e540f38c42180446340b981720fba062c4d3020e2d545c4835f11b102fe30f88a2816f062469c40b581d61ac200ec54d0039029e21585cf1792103c0b286b2814b154c2ab83bb06e90286431856d02a9016e2c980830b1e147202ac4b90b75011e144856702be088c28f401d90da011c3c88aab1182008400e81f1118d011e00e804710b201541e9889d10da0f44021842300422304463855f14421d8452a834b06120f0a02ac04710b2230400e88c70abe008445d8a0b08be21b402a889d086a0fac1848bdd1005011e460801d118e157c010886d008e2274510876111e2016c45d8a0b145a117c506887e80b7008400e88c71182157c436805b08720fda02dc26b02aa21fa023c01d07a6230400e88c71176282c22f8a0d01890106297831d0e8e03d4611401d803a14b444e83d10a5222ec025886d003222cc42087db10222304010801102ba1d7c3b3887f0eaa196c01d892b1242194c0478859038a071c1b28041033e22a200ec5cd003223040108047101e15a44b3801d10d90106020889d00ab) (ReplayFast.packedGroup 6 0x2a5c52b80d30166065c004809b03f104d607c805b003a18dc45882a90f8e03840bc8135113e145c20c85e9057e0b0411d860102722c744708aed08d6137c0cf855b015e14340c8815b1126132c193873d138e2f9211dc05b003a03e431b88b10f2a196469b8862826b016c00e80f90c6e22c421581350cb605843c786c9152e02ac1f6811f08be00544494161859a04e209ac2a90f261b3409a860080b703e402d86130c7104f663b892b109d016e26e871d0b9a1374294813d0b26008448c857b00b504f63098b2710c6185c3cf8aab0022224c1598343009103e6113884f01f200745ad8591113d03e611380f904e2023c13b884f027a10ac44f413d84b2218a07cc5cd09ba14a409e86310c821f7444f822702c2213c431825901f1071e26f85cd0a52071c18b40d78c62035c2a841c7827a151a0e2c1c7038a08ea14ec6f902b50a56241884e8523212c6bc8890851b10ac081428392720532078c7ff01e20be2140c39b1736029a0dac1b50eb905d60bb817102e909be1e887d483ff12ac19741ed912a0c4c4f1801083c3175439c416791ee351a0b1c607050223a20acc3d10c662882092c84d1466224202ac66108a21ebc4278845035206b418982350a3e0a542c981f100a9045e31588aa80830104159411389ce0492086c71502b5030e3b0873d0b0e02a450f40c195562882054c1710399024e18d877480ff1f8c432407d822a030a00dc01f0226006c03f811700fa0a2c0b3816308ae1174049845f08e60c1412e85c907ca03042e6840b06761fac08688c504f62a2203ec117022601f42fc847300320d7422b407d82260784089807d0b9a01fc6ba845c80fb045c00d811300fa02a41b684570126117c2ea807d06da007c4ad8409018e104c0ac85dd0ef21ddc4b588eb010e21f428d89f682b3230c43d88ef145d045e03f85a706e61e9462f81d7051902a600f801b022602a4145816708ae117c0868cbf01ed04364c2808681ef146c45388c71622186a054c8c504f6230c08b88ef187225e2043c7eb0bf901fe089801f00fe02a437181d7010d02a60b384fe80ff01fc57a82dc803702a400d84fe8153173408980a9137e279c14540a982260a2c2e6811300fe059c22b8b5f1a0e0b7200dc1670226006c05483ef08ae31a40b1815906ee07b407b826e8153044c0b1850313ce0c6408681ff015109be1f181ed0879006e089816708ae31a41f283e9050614ac00d804b04de33ea00dc11308ae0fa41f28475158a2d7c00d428380fe142416c84e105b909ee452834f0906007c457426982fa0532132c015109900e601c889084bf0a9c373425b90e60f5c43a424f82de0232125c123011909161eb87b881f30a2c04740a5819e09a2026c04d014900ce026803301f10316019804d01890476019804d0239081e019804d040d08ee026803311a10836019804d041908c6019804d070d08be026848e825b0134096422b809a00cc5544217809a00cc2cf40b18066013405841fd809a0b820fcc033009a085a0f8c033059104de0268033026d05d6019804d02e9074e0198b50839b00cc0268a8e81c7013401980e2837f00cc0268b2a836b00cc0268b32836700cc1f041ab80662e220cfc03313750676019804d0d090646019804d1285063e019864a801700cc00541898066190a0a1c04d0066050a0bec0330c8d05be019863e82b700cc02688d8829b00cc0268a8a82470134019867080df00cc026806e81df013432640ed809a19b2029c04d00a502d60268668815f0134322408d809a27b201cc591109500de02680330f8621cc43083ad114d00d613d828302460532019c033101200d41a987ed015e023201ac03311da2022019c033138a02d43fc8035007200dc408801f0ffa0f5c2418402806f00cc4e288eb016a1fe401b803500721234572840280671a1c3c480ef0fea02d43fc8037006a00cc3f285010fda08e413386d50f3a241407689cf102103b600f86370ffa272c4064033806600d40bc841901d903be01b80330fd203bc3548a3a81df02d43fc80ef083a1f940ad8811006e23ac495881f0fd903be0ad8811016a1fe424680b50ff200d401c84010e4e1abc077415b867a02d43fc80350072007c3fe83d7090610541fd87270e1a0a7205ac16f0fca1fa40ad8b770fea00dc01980b5147505be0ad87290fda08e41bb8801006e00cc01a87e9034226a20adc5cd02b605bc11587fc82df056c31b8811006e00cc3f48c31122628ea0afc0bb04d9056e3f48377100220342b68037006618e400f87fd08b22b5a09ac1b3152d042e3188a93199a10ba077c037006628ec3f440af806600d42128179131a177201fca5d0b9213ac01f408d93b61f92045c4e309c202e2044c9010c1d021e03e815e80d735542fe4069914e15f444d83d102da0fe2033c42f193d008e02680230066199a026c04d103101862ae8be080a318dc5e3404f862a0faa026c089103a02bc41c804f00d60144034804d00ce01846a2808b010e0234085813509ba14ac41285db0efe2aac357870d037e06a40ad8349173e0c8c184850b0ab616e42c9859501de326a0adc0af1072022440e810b009e01ac0288069009a019c0308d45026a14ac412841b06ee20a2085c04f00d60144034804d00ce01846a2810b026b01ac034806700a201340278c6516c62684516410b89ba)))) (q (q (q (ReplayFast.packedGroup 6 0x1afa0ddc335116506c60d8800f115e16fc5fc88628363157447c88ac833f22ac0ca88b2832f183c14481d71201064621083d10fbe277c3c082e70d59019600788af084201444948892809f013c032402d855208c411c802c831f08e45ff418d82ce21d20b6c2c102b505a6327824304c5059e0078c6882c3003c2ed88ae828b1ddc4e2877f15560ec41d283a317c101961f583ed063617940324143876204f62cc815a8273118c608413588c6297a08fc0430aa5045e360814282070ba40a282ee81f308e43bc899304a21e0c32c877711d600bc4fb8b09016a025c5bc40ef879e11844fc40e9889e2112072c1171141030604c8121021102e60108a65010d02963068028808318e45bb40378b3a06b45234029806e00a42e68166806f00dc014833b005218e411340378856040c014c0290082173401b8069803e13942d0851f0a3a0cc419685590087087462440378052010c2808b4b006d010e014801f001e215c25980430062229c20c84a30e561a4451380e8808700a41368798808314b40144037804234fa014c89b006e00a445c885708460f4400f800f008222fc0108ccf0b6a1d7c3b387550cb609bc32940418082117c01b80291172007c27285a11aca0e4c5fe857c8083226c01480410042333c06080370085010601b885711360104021c73f11b90106435804308460f44357870d06920c8c3b9833e806f226c1e8801f001e1734014843910d622e4495887d050a057445f84e50b420e4c01b8a070ab602f41f5801f0722010201bc15d117e13943b089af138e2fd40d4852706461c842be88a707ae10541fc40298a5213742e6837700520efc0d4889b114e105400f800f07ae15f443583d110fa1f5c11a85070ab6287c034816d0ec21d9c1928203135e196c06881bb13e62dbc11540299136007c495885708460ddc2d94017806e003c23180290f1e1cf401b800f13d61fec0418017014a2cda014c037001e120c05c8037164e00a42998b2c805300dc59380eb0bf2180c24085cd0c6a0ad41db87fb0052039463b8c7881cb1bc432d80a5872e24ac1328890805300dc59380eb046a17342408b370ada00a42fe87910f2a2aac32c8a09140e164c31a82b5097e0bb2014c0eb006e003c5938b3709161fec2b688f100521b542e685f90902180c233846901ca164c31a82b500ba00dc007849509320aac04681231256084405240e5806e003c2fc8603092a1264234846701d6122c3fd82350f520aac0468123125606b415f80a5814a0a5205cc037001e118c07280eb046a008430f8ac10f2100de01b85f9003e18e201bc037017103ae0418860817303bc299802101d6023c05c8a45003900de0778533004203ac04780b9003e003c07c85cd006e17c4209801f001e03bc299802101d6023c05c8227056e202c64787130f1e1e442218107046a08b431386d50eae19e42a1853f0392135c228811b831e1a9a07cc299166e13446478443036103be24080e501de0c5c59340ef81ca020c075808f003e007405b8cbd057a0a6402e886081d700dc2e680eb11ee0392075c0a3003e00742e685f1086a31142e685f101062e8c2ca82c30c321e8407588608147120405140e58106228a05cc55b006e157c2b6808311462e1c4504083891a120c00e801f001d00de2e680b9003a123401b855f0ada228c4df8cbc806f00742468037011e14b44308891046a31ea01bc01d091a2c9c2e685f90902020c52e85c708be028401b4083964e0074246808301ca028468e40e5803a12342fc83d31122079443085fb0ece1fec0758c78817302e4047801f001e118c24184810a5a22441e880e501de157c2b688a3038e2cda077cc47095d03962e686648173120413840a384e22c9a050c52d123e35c40b980a30bde0fba028c41700a1022e23e80b908f62404239811b19e101462eb87cd119a104c02889db0f79014611c80511142218404581a101561f1407288a7087602841f680bf120211f42678a0111d20bfc149888281cb014443088a103420aa43e240bf990a176a050c23900a222841f780ab01172184036c1a10d9e094a028c31d173a1f8422f808b0bb61de44b5850b0b0a2d3405f88a6807f002c37f400f807e22c402888ad001e22ac4318021192e21d401d808f0aba08d42db87690cb20adc09e405180da00fc02888b0807f218c00788ab091621d405085cd007d028600788ab0ada218c456802109a2028443a8a090ec21d7c313825704d6129c427825d113e02ac2bf40a18042003c05088aa80bb15b411a805c8137166c0ad406d803a218c00788ab058607742a688ac80b72ba40c689f480831f8423f400f8b9a175c00788750082224c297806d00922acc18e82368083003c43a892b109e108c2e6852910c6010c072868d0e0e0ddc28b400f81f2016c00e863711620aa409a884f0136227c431823502c21e3c3ca86c90cb22a5c17780ab02d21734219804118461924487804b063232d4007409b81f2016c00e8637116203bc3c786c9152e02ac09c809b023e2e0a09cc0f900b6007431b88b101de1e3c3648a9701561e4c32d87911556173408f886311260edc0088a4b056a164c607409b81de1e3c3648135047203e402d801d0c6e22c43e3846b08da218c33e809a81df03e402d801d0c6e22c42e689bf0271026e077868104720aa436486d5138e) (ReplayFast.packedGroup 6 0x18a40b883130542060409581a704c21a7434180d4803b0ddc01c801310ee0374438801b011e0adc2e680cd10b608d401d8029006e27d4606834d001e23dc00d808f00261edc01088791a3614ec00e8010806f006c04785d70dda1bbc37486d51556253c00880f1006d00ee00d808f056e004c4a2805c8073004c00d883b011e0a4c01c886500820944055803a8083037400d808f0bae1b2c36286c91556253c475878f01e214e407980290c6e087c01088670aba079201dc0dd0b9a079c2e440398036023c14982b701ba175c5d686ed0dd61ba436486d5000e253c3c3802901e207b401bc0f311ce008201ac87710f2346c0da8afc8063004c00d8005011d00763a980368033007c007401782ee02a2009c92b002e00d40098021105e0062009c10f0025006621580310b9a086405380db066e01da009c54d002e00e431b801d006a24ac0188019001e121c39281e500260f442dd81df0aba34ea01cc035002e006c49580310bf2023c5148bc7001e029c0b980a5153a117c00e848711ca1e7c3d08aab0cb6079408480750aba004c2118850806b005c01c801b011e17342eb8861006a03cc31b803b004224ac482884d038e1da415b8cca806f15040e2853e806b00e400b886118f2006c04782bd06b200dc11a805b0c26173463b86f30dda1bac374800f135e1b5436f894f0032143c17c88e50dc225f427281a90b26056c28f86950d6e14b401a88911772235a00bc0390036023c0148041008e224400b892b0532213421181250e8a19645ab8860808f012c02080470c721ca429485cd014e05cc2e440479256011a025ca1900e2011e00f800f0052118c00d808f01d218744b840418a0200c428080290072006c047884d120a18e400f844f001d00e6020803907ea173447b801f003a006c0478019199e008401489b70381010601c801f003a006c49583f5011e02dc5a580210032070401487a30cb20a441a083608073006c49583f5011e003c02080390a522d2c064802905220a3c39e8745138e1964616818a8073010400783d7003624ac04183f5011e011c5e38637003a11344ec879d0f361e7c3d089c70e322aac32d80e5094623ec3d7804b007210545b7849d03260832025c01b011e27643ce87a30cb21b5402084e512560fd42e6852d00a9011e00d808f001e24ac01484631066187407440419256003c0208419082a214c422884b1696011c42840418082003c04183f50036033c429810f03aa2114023c01b011e09042ae8021141202cc3b04041801e080c39586db0036288c047403b843e20da00dc03b0ab6039c01d855b0036153413985d70fd600a400c860f0c16008468d800f08be18dc00e8487008234741eb80648083153401d87eb0052156c307847b08fa182c00d842b196e01041f780470a5a17ac140804b17e1011e21583ef0b9a025405d81e706420bf41124041996e10ac01d855b0c1e11ec2a68019003617341f480470116010404a404789ce0cdc1bc84088083078446a403b821e006c2a680210076010400c80470c6e24140518d1d015a10545c68158809308e40e94047807615340208019164e008400e86170f3e2aac3ce800f003634741eb8d1904721b0426782c3033a00742a680210b9a14b452381a900f2088402340418076006c2a68029002e010421a852d00d6007c088801d072a32dc031805f0172012432a813108be01f2035c00f007600a400b801b0a9a00841398d1d15ae118c0e183d70f1e1e24375875f0b5a1b2437a8d19088e08e439886c10552269404c80588083006c014803b0a9a0084020801f001e0c0c0564041807600a400b854d0042028400e403b8076003c00f854d0032010400d8029004218e40f289650ad21d7c302896b17fa117c035403b8a9a008401d872d00522b5c3c88aab03ca037605d80308077006c01d801d0a9a008424380a1833a185a01dc15f0f31006e01d892b029218e408c800f0036028448f8cb70ad205cc27380dd0771046621f803b029200a431c8905003a24ac2a6848702322724146879b0fd6070a0a4c92b007600a400f800f03ae052408cc4630a9a008400b81d90abe046445141d983861d7c0f241d780761534010801f001e00a44958b4b00621fac0e187230ebe28240c5c845094621820a4c377153205cc053c42b03ae0fbc19082fd014d042626284c707a20762059c9c707ae128c36084d110a50276113826d041102660908099030a0bec0be816f0d2e19ec06080b305822c22032c239139213b43dc8a490f3a1e6c363818b0d921c642238445013a052417d817d0d2e0304032810883af10ac3ac41c790c2004444841c392d62b5a0ddca2d10bd0096012802704a906c63b08136833b1e7c55581e4831f07341778d35054a092a0c6c08f1115059e1b38363049d013e480804e82c316645cc409f8706131c046812f00cb0a9c128400f801e0b0c007816710ea05843bb894f0c3612044d1889f12fa1e0c32c825f00ca2ba43c0865b11d61dfc386877913261f1c11c818f13ee00bc09180c7011a027c42781790baa24a4208889306460f2c0e184cc813f003c0b3887502c21ddc4758779047227dc4a789a3113e18644be8ae901c2067404f871b099e1c82032c1610eee253c0078c2700c9003e007818c833f0c1c188400f9166003c4578239033e176c3bb81bb0362)) (q (ReplayFast.packedGroup 6 0x1de43aa898f067a165430c8a2b0902054c4948cbd09a2157427a82af12420e94162820b0539011604a80f3008a065401b4095802a012c02280370c26021602b88fe801b02a4052800c80fb13a43904073890e016c01d87b90002097c0d980b480d305dc0b8824a80c7264c3c3805c808b13bc02240478aba3422022c0550aba00da021c8a30aba228200fc09d10ad00562af80548023010c19f400b80761edc00c800b0022005443b85db10b61de43bf87770f02263c55586af138a196c023801f10e601441eb8ca706462b3c43c84e50b420cfc0d483d517ea066402284d316ca13d42ad811e808b329c1eb804501fa281c4a0822f07620d1a022cca704060f241e783290e0606240578097172e05dc23281290265007e0088871003e00ec2ed877711d6002c19980cd086202140228514808f0044438801f0076176c3bb88eb001612043fd8333019a10c4042840b008b031c06c826702fe076a00fc019003e21cc1eb803b00a200540088871001601a429d8a14803f004443885d1066632642d584c300e601f4066401586de0046008855b0032007c43c803b08421edc2ee877f0f02260c555865b002a2dbc00bc42107a203f4031401580760064008855b084217743bc87810cb61dfc3868aab003e21e400581fb0f6e1224242848307a2277c6518161040e02540a6865d002a24e40228b0e8023007c43c803b08421edc00c83d10bc21dfc3c0898315561c3432d801716de161c07e817102f2018c2ae8563008e02bc02985970cbe1bfc008804515dd018e06185971441005e01d84210bc21e0432d877f0e1a2aac1e887b709121214241806313be328c10381610cba053449c8095002a005c02283630cde0d24185832a812b118405c4063890a122401d84210bc21e0432d877f155604e443e83d10f6e011c14b84cc808f158c2b0817702ea02bc09e401f803e0ab43fd401f803e011c01d84e50f6e00c454c8872806310842f087810cb6297c22f83d101fa00645b78777138a1dfc5558ca7142604da00fc03b084217843c0865b0eee27143bf8aab0b4213942e887b70032087c18b88730ff6007c4f98ca716de156c09b400b80760064005887d008e00c443881350272120418b8878806300ec00c800b006221f453a8b4b10ed002e064877911f2035400c800b00c6156c04a836f00760a5c52f409589ba2a643fd406380c6137401d8b4b153221c43fd8a5e80c7137406a803b0f6e0064230846516962a6443887fb0fbe260c061400b8eaa263c43c85c100761edc43b8d1b0bb62f9c27b877f0eee1e043c183091556271432d865902c2002c22f846108ca018c2a28441016e21c404c8775194e21ca031c18303d602bc046809502b61ad411a81cb04ea040a005c03b0bb61dfc55581610f0619643c0865b131e170427b818317ce1d5438c85c30f6e002c031814d02b61bec35b80c5088a15140f781ca818b0d8c162801788420f4400b89de80c700ec2ed87830cb21e0432d85c30b821edc0b884890b0e27ec264844700c6052c0f8400b8bb61e0c32c8be70e321b7c12480db06ce0d8c0be800b029a1bfc06281910621036e3aa87190b8617042a282790891035606a819510ed03561e48019090a170c2e0803b0bb61de43bf898f0e322aac06d8a370b7a281c2da818304660eac2228b6701a9036e27788f91a35018e11a822d046621c42e1803b0bb61e0432d87790e32263c51b84f503060c240d2869d0d42048c37e81710912036c03182c5126e1dd206dc307098e03562328094819f303406740b787a210842c380b701fa05c406a40d78ba607fc214804f94ba1c7c0278583032d035609180cf845e287a064c5db0075031615d810504fe09f417482eb03d207242e1824902d6051c0b3844a817713341c280b988ca073200bc017099902de1e884cb16de005a000c23d000102ce21f84b0801f045400740ad88e6003a054c4a5001d029e1b8800e814b128400740a386e6003a03bc07702490006000812c8143017c69e409381261fda04ec1bd009501a62e8806881330bc40804095804e07f2049cc730095023e4aa805a811711ec049408396e6015203eccb511e9001e003827a809b001c0264079800e2cf203bc00701f501d600388ee80e3001c61c406b800e232a032c0071989018e00387bc80bf001c3ec405d800e21a202dc0070fa5015e003863a80ab001c45e404b800e230a023c0070c7901060038898807b001c452403b800e21ea01cc00710a900de00388b6806b001c298403188c621f2014c21b0999008600388c3111a22e40dc886a803f042c06b401d800e18f42a3401b800e31a2009c057000f00c400e80130036007c007800709de2d2c294809d0c6e00a44a28463154e156c0e186eb0e76083c602803710e5001e009801d0036023c00f800f000e1edc3fd887704b6216c01d80290c6e0a1c010860d0a76117c01a40078026007400d808f003e0adc007883b0526001c5a7831305d2218407588650f6608cc11683d7007200a401e8463133e323c2c084d5018900e600f800f003a21841eb87b310ca004c075801b1076023c31b82870c1a219c22f84d1022d001e00d808f003e004c00e86eb0de2001c32d80290c6e0a1c48280211a3a1834041845f149602b201bc01b011e0a4c15b80131076001c231844f086e1b4c37589171356) (ReplayFast.packedGroup 6 0x59404083b48013257c24383d70012329a019c57308ce298a018c09901fd00b6161802c8043000401040098012025a017c00110fe21dc43e885b0bb61dfc3bb8aab129e15b453a8a07096e2722015c00111721fac47040298bb61ddc4a787790eaa219c5158595055e2f9c2ae8973090e2a841a84027815e03b4061815b0d42098c0d681a6802f2bac10b40118eaa263c5018369055d001e26f85a10aa602f45b680108003001c0ca8000800f0214000c007003600bc0058001031a005c37582930626017200bc01b005e002c0038001031a018c01b4007800e23e4017400780360004017800b000e005c4438555052601fc21088951266176c06380a8802f20ec0058019002e104c01485bf07be0f7421080bf004e06840cd81b302de1ae437b88670bb61dfc55587790eaa02fc0cd81a317ce157418482c502c20fbc2a280ab01b2072a014c00b1076176c3bc871b09a22224149806a802f177441d801707ba0f7c3bc899312c61e0c32c87810cb61dfc555802b1112078c149802880570f741ef8a3901ea2f9c2ae819b02c206cc0b7814d0dee122405b819e8053097c5848048802f17743bc899312c61e0c32c86df0e362b3c269888903c60a4c12f8b090546041c0244007803600bc005800100a217743bc899312c61e0c32c8777138a23ac00c883b000e22844438555116a0a4c10183d7175a2e2c01581f307b2034408d400780a217743bc899312c61ddc4e28719000e0f5c50a8acf09a6120c1018889146a034447d82930091001e02885dd0f06196444188a301ea2d3c0034001805e00042e98017085207fc0278028802f00bc47c8017008200bc01b801b001601540ae805c802f00bc000801701ae00a604580c90111005e00d802f0bb61e0c32c87810cb61ddc475877f0e1a1de44c980010016006400b8c87112a0f442108029085a01f42408a5f0b0e2dbc22f83ed07d602ac184825304520d2c0fa82e306fe06dc5c54029912a10841e887cb0436033401480d509121184232818e802f006c000802f002e104c02f806705a61d9401881630cc500c62ed8779131e002c04184210375005e01788f9003600bc005808f0bb61e0432d87791326000400c8017085a01f40338481040208e46008031112e00e45f3845f053500c62ed8779132608e460087810cb61dfc38683d114be161c5b7845f0ce60854055830900da073a00bc08f0bb61e0432d8779003208e400b889710962f9c51c8acf03f603bc01f8310802f023c2ed87810cb61ddc475877f1556005c26880330141005e04785db0f02196c3bb88eb0efe2aac3bc898f130600c401980a10aba005a019c3d10ba600642408489090a00cc31a8593154216ec02380ba8067174c15a871f071e27da000c001005e00dc00d800b11f2015411c8019007a0f5c005869b00b90006000833d005e09cc00d800b003201442ee87790efe1e04555865b008a013447c80328073131c2628091079e01a2019c8a11326263c2b887c30eaa228c63e8043147203d4183816100c2066c034823f007200ca030c8a10f86263c50088a318fa1c6c51c81fb033e00fe1ef819b007d0136028801b005e002c00c83d704720cd450a404580a2006c017800b0032120c2448485003223e4003c23911421f0c2ee877711d61dfc55587791402228c0218a15147207ec60383df033609a2000c02f0036002c03280010082001c00c803d07ae00dc02d8239008a1cf439f87450daa271c3608bcd155619640698b2907f22ec40688327035605bc02680c315be033a022c23900320f5c5b788f913e6016c02280790d8206c451f40318ade286a000c02f00c200043e5889500622282000c02f0282006c2ed877900c21e0432d877f15561c644c9898f00ca09cc0058019011e027c039889100ee2dbc52f83d10b0e15c4070823905820afc000846505c60b9405b808d016a08a42dd83ab0d2606cc060844a80e723e4039409f811e176c3c0865b0eee271400c809f11222dbc52f85870172117c173860f0ab6277a04fc5d10032329c1918073067e29740bd407380320f5c0478031112e08e45674061803600bc0058019090622441e888a1090201942e88073056a0744030863480e7176c3c1865904be01ca030c8a30b260182039c5d10bb61de44c9898f114215c41398019047223dc45087c30bb61ddc47587790eaa263c4518c7d00862b3c187816907be00ca02bc0a3014d00be009802f00ae02b400d80a5090e00ec27680c71265015e02b80ad00f2006c01d803d01b60292004c00905ee06fa01cc465098d00be0098057014a006c0568041006e011402a80790072038401d8075186208e43ce879f0f461b2432c802f00e60c3c1b183cb08c20e3201cc0a5015a006c01d804100be00e40bc848700b601d4618823909da032c493879d0f421e8c15286c90daa196c32c8a83013e0bb456f8122815b02b44d8407d8baa2a54206833700fa32d2040c081016502b624380a480af015c5e340a5815a029206dc00704890366149822881ab0f1c24284ca819b225410d8586819304ec64c40c5890e1c12061c2bf02d902e63c1865904be03e2054c77711d6288a044c58d0111029e18a8112814b015c306409d8baa1cdc204409b8b3a026a04cc4e50b46029c2a8409787ae105c24b8213029e30941d88282812b1ddc4a7877f1556))) (q (q (ReplayFast.packedGroup 5 0x14069841b003e003400c83d707e6000400883d903e6005c15282a703f215844ab83cd028a301c0a18a07029a1a9401240178026008c0028003169600242ed8777129e23ac00f800d00320f5c3bc8001002207cc11c83d907e6106c06989c50efe2aac38c801d0f8a08a400b8145180e056c0c480d10dc9005e1eb856103ee14d40fc812f02421122000c013004600140018b4b0012176c3bb894f11d6007c006801907ae106c06982390efe2aac29980070ab6051400b8000803f184c00f89c88047000c0098023032a0032011c5d50026000c2ed8777129e0b0c37089bf0021004e0148023002500ae1bb800280530aa463a8018804b08e41ec84d9031206bc69840238bb61de44c189930552009408e4021800600ec01b800f09160172000c0010ac9007e0008cbe803b00043eb4011800222fa007c0010095003600088c68013000444d40058002229a001c001000a22e4001800919ba000443285db0f0619645a282b50039002600280030016176c3bc896b00550016001800b0e02176c3bc898f0efe1abc00180010ba2002c4358285145a22fc27285a100422fd40d4833f0a3e00d4198871f0039000e000802f0006231c38088ba80070024002802f0006176c3bc877f0eee1e044b58aab129e196c58e8011003e21944438aed12e6003c44a83d1048e008c2fe846b001a3192011c55b0ae600a2007c5db0eee253c02b80230c362b4c15a800f051500a6632813f0061008e24089291979007e017870100110046000802f0012176c3bc896b163a1dfc555898f000a333c043807b15da11ac05a80530df61c5c00888b5012a26b2008c5db0eee253c4b9877912d62bb458e87810cb61dfc357898f005200440d0820515923514006c3d10842124c6284009800222e42ed8777129e25cc0028779131e1d5400484e50f0619643c0865b0efe1c3455589930fae00bc4358285001a226c01a83d10842091c01988a70baa007c216809d0646061c1a482350ae22ba403482ef054e008a00fc001113621ac00f8aff012500ce000842112e61f5c24689f30f4e161c0ab806f02461cd411782cb08dd00360008cf7000a176c3bc898f0eaa1ddc4a7800909ca00cc4538929126600342a58223103500ce00083f5091a03da004c001117222fc6608751055e28ac370820b07522c040a9810c800b00bc00285db0ef225ac1588b1d0e02176c3c0865b0eee253c3bc80330f9602bc2318487018a070c04d85af17d5001600088b90bb6031412687790efe1ddc3c085e70b3a2aac4a789c50cb622fc00084e50e32121c3eb800519ee2b4c00480b711350026000833d0012229c2ea89291266) (ReplayFast.packedGroup 2 0x3cc01084dd0e422d2c007855b000e0052001c613000200ec02d800f00ea008411c80b101c613bc36486d5005a1bac374896b129e23844f58b1d059e25f40a88573025e092a000c001001621fc2ed8777129e00ac43980df13450006009801d00062d2c00485db0ef21dfc3bb8aab129e23ac4e282390046)) (q (ReplayFast.packedGroup 1 0x2d2c0208721007a0f5c02e8235000a238460c81550f1e1e443ca86c90daa1b04555865900b219f40698185140e0bbc1d383cd024e009a002c0010006) (ReplayFast.packedGroup 0 0x36008426e84ef000200ec11c800301e60064007807100b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398605 : (runProg 6 (evenMask 217) (s2398605,get4 s2398605 0) p2398605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h28 h32 h48 h52 h56 h58 h59 h61 h64 h82 h84 h89 h91 h94 h96 h105 h106 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u112 := (R u48 Z2435 48)
  have u51 := (R u115 Z2594 115)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398605 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3965,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1110,(R Z2195 u59 59),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z313 71),Z4078,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1453 u61 61),Z2382,Z3417⟩,⟨Z580,(R u65 Z1676 65),Z2573,Z3642⟩,⟨(R u1 Z798 1),(R u6 Z1918 6),Z2787,Z3863⟩⟩,⟨⟨⟨Z35,Z3987,Z35,Z35⟩,(R u71 Z1152 71),(R u48 Z2240 48),Z3245⟩,⟨⟨(R u1 Z385 1),Z4125,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1490,Z2419,Z3495⟩,⟨(R u6 Z638 6),Z1742,(R u115 Z2643 115),Z3716⟩,⟨Z860,Z1958,(R u115 Z2843 115),Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4013,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 (R u27 Z1229 27) 57),Z2278,Z3318⟩,⟨⟨(R u106 Z463 106),Z4161,(R u106 Z463 106),(R u106 Z463 106)⟩,(R u32 (R u27 Z1540 27) 32),(R u48 Z2448 48),Z3539⟩,⟨(R u7 Z688 7),(R Z1820 u52 52),(R Z2722 u61 61),Z3762⟩,⟨(R (R Z977 u28 28) u52 52),(R u71 Z2004 71),(R u57 Z2927 57),Z3916⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4038 u84 84),(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R u27 Z1343 27) u28 28),(R u48 Z2331 48),Z3353⟩,⟨Z527,(R Z1586 u91 91),(R u121 Z2522 121),Z3593⟩,⟨(R u71 Z727 71),Z1857,(R u56 Z2756 56),Z3828⟩,⟨(R Z1053 u69 69),(R Z2086 u42 42),(R (R (R (R Z3077 u28 28) u52 52) u59 59) u64 64),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3973,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1122 7),(R Z2217 u105 105),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4085,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R (R Z1476 u89 89) u94 94) u125 125),(R u48 Z2386 48),Z3433⟩,⟨(R Z601 u5 5),Z1693,(R (R Z2591 u82 82) u122 122),Z3653⟩,⟨(R u1 Z806 1),(R u6 Z1924 6),(R Z2800 u120 120),Z3873⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3995,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u32 Z1168 32),(R u106 Z2251 106),Z3255⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4131,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u32 Z1494 32),Z2424,Z3508⟩,⟨(R u6 Z647 6),(R Z1769 u51 51),(R u115 Z2675 115),Z3722⟩,⟨Z898,(R u7 Z1973 7),(R u115 Z2849 115),Z3900⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4018,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u57 Z1235 57),(R Z2301 u61 61),Z3323⟩,⟨Z478,(R u27 Z1546 27),(R (R u48 Z2459 48) u64 64),Z3566⟩,⟨(R u7 Z697 7),(R Z1824 u52 52),Z2736,Z3775⟩,⟨Z1022,(R u56 (R u48 Z2019 48) 56),(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u125 125),Z3922⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4045 u84 84),(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2339,Z3375⟩,⟨(R Z550 u28 28),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u121 (R u115 Z2529 115) 121),Z3614⟩,⟨Z739,(R Z1874 u5 5),Z2760,Z3832⟩,⟨(R u6 Z1060 6),(R u106 Z2161 106),Z3095,(R Z3945 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3977,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1129 7),(R Z2222 u105 105),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4103,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1480 u89 89) u125 125),(R u48 Z2390 48),Z3439⟩,⟨Z619,(R Z1715 u42 42),(R u115 Z2623 115),Z3660⟩,⟨(R u65 Z834 65),(R u70 Z1940 70),(R Z2805 u120 120),Z3877⟩⟩,⟨⟨⟨Z88,Z4001,Z88,Z88⟩,(R u56 Z1176 56),Z2258,(R Z3259 u125 125)⟩,⟨⟨Z433,Z4138,Z433,Z433⟩,Z1500,(R Z2432 u112 112),Z3514⟩,⟨(R u6 Z653 6),(R u115 Z1778 115),(R (R Z2699 u84 84) u120 120),Z3737⟩,⟨(R u115 Z937 115),(R u7 Z1978 7),(R u56 Z2863 56),Z3904⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4025,(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R Z1292 u28 28) u58 58),Z2311,Z3331⟩,⟨(R u27 Z490 27),(R u27 Z1553 27),(R u57 Z2493 57),Z3572⟩,⟨(R u7 Z704 7),Z1841,(R Z2747 u125 125),Z3783⟩,⟨Z1034,(R u56 (R u48 Z2028 48) 56),(R u121 (R u115 Z3036 115) 121),Z3930⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4051,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R (R Z1426 u84 84) u91 91) u96 96),(R u106 Z2360 106),Z3382⟩,⟨Z555,(R u1 Z1644 1),Z2548,Z3618⟩,⟨(R u48 (R u32 Z749 32) 48),Z1892,(R u56 Z2766 56),Z3839⟩,⟨(R u6 Z1071 6),(R (R u106 (R Z2168 u105 105) 106) u122 122),(R Z3099 u122 122),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3981 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1144 71),(R u48 Z2230 48),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z373 1),Z4110,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 Z1485 32),Z2395,Z3446⟩,⟨(R Z628 u69 69),(R u106 Z1727 106),(R u115 Z2636 115),Z3675⟩,⟨Z849,(R u70 Z1947 70),(R u56 Z2810 56),Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4009,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 (R u27 Z1220 27) 57),(R u106 Z2265 106),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u106 Z451 106),Z4151,(R u106 Z451 106),(R u106 Z451 106)⟩,(R u32 Z1536 32),(R u48 Z2439 48),Z3521⟩,⟨(R u70 Z670 70),(R u115 Z1789 115),Z2712,Z3758⟩,⟨Z963,(R u71 Z1999 71),(R u56 (R Z2882 u52 52) 56),Z3908⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4031,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R (R Z1318 u89 89) u94 94) u122 122),(R Z2326 u125 125),Z3339⟩,⟨Z507,(R (R Z1582 u91 91) u96 96),(R u57 Z2506 57),Z3578⟩,⟨(R u71 Z720 71),Z1850,(R Z2752 u125 125),Z3823⟩,⟨Z1041,(R u57 Z2078 57),(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64),Z3936⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4058,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1445,Z2365,Z3390⟩,⟨Z575,(R u1 Z1656 1),(R (R Z2565 u52 52) u58 58),Z3633⟩,⟨(R u48 (R u32 Z758 32) 48),(R Z1902 u69 69),Z2771,Z3859⟩,⟨(R u6 Z1077 6),(R Z2191 u59 59),Z3158,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3966,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u7 Z1116 7),(R Z2196 u59 59),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4080,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1454 u61 61),(R u48 Z2383 48),Z3422⟩,⟨Z590,(R u65 Z1679 65),Z2579,Z3644⟩,⟨(R u1 Z800 1),(R u6 Z1920 6),Z2788,Z3864⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3988,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1153 71),(R u48 Z2241 48),Z3246⟩,⟨⟨(R u65 Z396 65),Z4127,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1491,Z2420,Z3498⟩,⟨(R u6 Z641 6),Z1746,(R u115 Z2644 115),Z3718⟩,⟨Z863,(R u7 Z1965 7),(R u115 Z2844 115),Z3886⟩⟩,⟨⟨⟨Z161,Z4014,Z161,Z161⟩,(R u57 (R u27 Z1231 27) 57),Z2291,Z3319⟩,⟨⟨(R u106 Z466 106),Z4165,(R u106 Z466 106),(R u106 Z466 106)⟩,(R u32 (R u27 Z1541 27) 32),(R u48 Z2450 48),Z3542⟩,⟨(R u7 Z691 7),Z1821,(R Z2724 u61 61),Z3763⟩,⟨Z1004,Z2005,(R u57 Z2928 57),Z3919⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4039 u84 84),(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u48 Z2332 48),Z3355⟩,⟨Z528,(R u32 Z1590 32),(R u121 Z2523 121),Z3596⟩,⟨(R u71 Z729 71),Z1860,(R u56 Z2757 56),Z3829⟩,⟨(R Z1054 u69 69),(R u106 Z2154 106),Z3084,Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3974,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1124 7),(R Z2218 u105 105),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4087,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R (R Z1477 u89 89) u94 94) u125 125),(R u48 Z2387 48),Z3434⟩,⟨(R Z602 u5 5),Z1694,(R (R Z2592 u82 82) u122 122),Z3654⟩,⟨(R u1 Z808 1),(R u6 Z1925 6),(R Z2801 u120 120),Z3874⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3996,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u56 Z1170 56),(R u106 Z2252 106),Z3256⟩,⟨⟨Z421,Z4133,Z421,Z421⟩,(R u32 Z1496 32),Z2425,Z3509⟩,⟨(R u6 Z648 6),(R Z1772 u51 51),(R u115 Z2676 115),Z3724⟩,⟨(R u27 Z900 27),(R u7 Z1974 7),(R u115 Z2850 115),Z3901⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4020,(R Z190 u84 84),(R Z190 u84 84)⟩,Z1269,(R Z2302 u61 61),Z3325⟩,⟨(R u27 Z480 27),(R u27 Z1547 27),(R (R u48 Z2460 48) u64 64),Z3568⟩,⟨(R u7 Z700 7),(R Z1825 u52 52),Z2738,Z3776⟩,⟨(R Z1025 u5 5),(R u48 Z2022 48),(R u121 Z3026 121),Z3925⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4046 u84 84),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1417,(R u48 Z2343 48),Z3376⟩,⟨(R Z551 u28 28),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u121 Z2531 121),Z3615⟩,⟨(R u32 Z742 32),Z1880,Z2761,Z3833⟩,⟨(R u6 Z1063 6),(R (R u106 (R Z2164 u105 105) 106) u122 122),Z3096,(R Z3946 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3978,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1130 7),Z2223,Z3211⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4104,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1482 32),(R u48 Z2392 48),Z3441⟩,⟨Z622,(R Z1718 u42 42),(R u115 Z2625 115),Z3661⟩,⟨(R u65 Z837 65),(R u70 Z1941 70),Z2806,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4002,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u56 (R u32 Z1178 32) 56),Z2259,(R Z3260 u125 125)⟩,⟨⟨(R Z443 u42 42),Z4139,(R Z443 u42 42),(R Z443 u42 42)⟩,Z1506,(R Z2433 u112 112),Z3515⟩,⟨Z656,(R u115 Z1780 115),Z2700,Z3742⟩,⟨(R (R Z945 u84 84) u91 91),(R u71 Z1991 71),(R u56 Z2869 56),(R Z3905 u84 84)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4027,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R Z1293 u28 28) u58 58),Z2317,Z3333⟩,⟨(R u27 Z493 27),Z1575,(R u57 Z2496 57),Z3574⟩,⟨(R u7 Z706 7),Z1846,(R Z2748 u125 125),Z3801⟩,⟨Z1035,(R (R Z2061 u112 112) u120 120),(R u121 Z3037 121),Z3933⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4053,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1428,(R u106 Z2361 106),Z3384⟩,⟨Z556,(R u1 Z1647 1),Z2560,Z3619⟩,⟨(R u32 Z751 32),Z1895,(R u56 Z2767 56),Z3840⟩,⟨(R u6 Z1073 6),(R (R u106 Z2169 106) u122 122),(R Z3100 u122 122),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3982 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1146 71),Z2231,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z377 1),Z4111,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1486,Z2396,Z3452⟩,⟨(R Z631 u69 69),(R u106 Z1730 106),(R u115 Z2639 115),Z3677⟩,⟨Z854,(R u70 Z1949 70),(R u56 Z2814 56),Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4010,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 Z1223 57),Z2269,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R u106 Z454 106),Z4152,(R u106 Z454 106),(R u106 Z454 106)⟩,(R u32 Z1537 32),(R u48 Z2440 48),Z3522⟩,⟨(R u70 Z674 70),Z1794,Z2713,Z3759⟩,⟨(R (R Z973 u28 28) u52 52),(R u71 Z2000 71),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3911⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4032 u84 84),(R u70 Z274 70),(R u70 Z274 70)⟩,(R (R (R Z1319 u82 82) u89 89) u122 122),(R (R Z2327 u105 105) u125 125),Z3341⟩,⟨(R Z521 u91 91),(R (R Z1583 u91 91) u96 96),(R Z2511 u51 51),Z3579⟩,⟨(R u71 Z721 71),Z1851,Z2753,Z3825⟩,⟨Z1045,(R u57 Z2080 57),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3937⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4060,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1450 u61 61),(R u106 Z2372 106),Z3412⟩,⟨Z577,(R u1 Z1659 1),(R Z2566 u58 58),Z3635⟩,⟨(R (R Z789 u96 96) u112 112),(R u6 Z1909 6),Z2784,Z3860⟩,⟨Z1079,Z2192,Z3178,Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3969,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u7 Z1118 7),Z2201,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z315,Z4081,Z315,Z315⟩,Z1468,(R u48 Z2384 48),Z3425⟩,⟨Z596,(R u65 Z1685 65),(R Z2588 u122 122),Z3645⟩,⟨(R u1 Z802 1),(R u6 Z1921 6),Z2796,Z3866⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3991,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1155 71),(R u48 Z2242 48),Z3247⟩,⟨⟨(R u65 Z399 65),Z4129,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u32 Z1492 32),Z2421,Z3501⟩,⟨(R u6 Z642 6),Z1748,(R u115 Z2645 115),Z3719⟩,⟨Z866,(R u7 Z1967 7),(R u115 Z2845 115),Z3896⟩⟩,⟨⟨⟨Z162,(R Z4015 u84 84),Z162,Z162⟩,(R u57 (R u27 Z1232 27) 57),(R Z2297 u61 61),Z3320⟩,⟨⟨Z468,Z4166,Z468,Z468⟩,(R u32 Z1543 32),(R (R u48 Z2456 48) u64 64),Z3563⟩,⟨(R u7 Z694 7),(R Z1822 u52 52),(R Z2725 u61 61),Z3764⟩,⟨Z1013,Z2011,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3920⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4041 u84 84),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u48 Z2333 48),Z3372⟩,⟨Z531,(R u32 Z1595 32),(R u121 (R u115 Z2525 115) 121),Z3602⟩,⟨(R u71 Z730 71),Z1866,Z2758,Z3830⟩,⟨(R Z1056 u69 69),(R u106 Z2156 106),Z3085,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3975,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1126 7),(R Z2219 u105 105),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4088,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1478 u94 94) u125 125),(R u48 Z2388 48),Z3436⟩,⟨Z616,Z1696,(R (R Z2593 u82 82) u122 122),Z3656⟩,⟨(R u1 Z811 1),Z1926,(R Z2802 u120 120),Z3875⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3997,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u56 (R u32 Z1172 32) 56),(R u106 Z2253 106),Z3257⟩,⟨⟨Z424,Z4135,Z424,Z424⟩,(R u32 Z1497 32),Z2427,Z3510⟩,⟨(R u6 Z650 6),(R u115 Z1775 115),(R u115 Z2681 115),Z3733⟩,⟨(R u27 Z903 27),(R u7 Z1976 7),(R Z2856 u120 120),Z3902⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4022,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1286,Z2304,Z3327⟩,⟨Z481,Z1549,(R (R u48 Z2461 48) u64 64),Z3569⟩,⟨(R u7 Z701 7),Z1828,Z2739,Z3778⟩,⟨(R Z1027 u5 5),(R u56 Z2023 56),(R u121 (R u115 Z3027 115) 121),Z3926⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z4047 u84 84),(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R (R Z1422 u84 84) u91 91) u96 96),(R u48 Z2345 48),Z3378⟩,⟨(R Z552 u28 28),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u121 Z2532 121),Z3616⟩,⟨(R u32 Z745 32),Z1886,(R u56 Z2764 56),Z3835⟩,⟨(R u6 Z1067 6),(R (R u106 (R Z2166 u105 105) 106) u122 122),Z3097,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3979,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1132,(R u48 Z2228 48),Z3231⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4106,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 Z1483 32),Z2393,Z3443⟩,⟨Z625,(R u106 Z1721 106),(R u115 Z2626 115),Z3663⟩,⟨(R (R Z840 u82 82) u89 89),(R u70 Z1944 70),(R u56 Z2808 56),Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4005,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u56 (R u32 Z1181 32) 56),(R u106 Z2263 106),(R Z3263 u125 125)⟩,⟨⟨(R Z446 u42 42),Z4148,(R Z446 u42 42),(R Z446 u42 42)⟩,Z1534,(R u48 Z2436 48),Z3517⟩,⟨(R u70 Z664 70),(R u115 Z1784 115),Z2706,Z3746⟩,⟨Z952,(R u71 Z1993 71),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z3906 u84 84)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4029,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R Z1295 u28 28) u58 58),(R (R Z2323 u105 105) u125 125),Z3335⟩,⟨Z496,Z1576,(R u57 Z2497 57),Z3575⟩,⟨(R u71 Z714 71),Z1847,(R Z2750 u125 125),Z3803⟩,⟨Z1037,(R (R Z2063 u112 112) u120 120),(R u121 (R u115 Z3039 115) 121),Z3934⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4054,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1433,(R u106 Z2362 106),Z3385⟩,⟨Z567,(R u1 Z1649 1),(R (R Z2562 u52 52) u58 58),Z3620⟩,⟨(R u48 Z752 48),(R Z1900 u69 69),(R u56 Z2768 56),Z3854⟩,⟨(R u6 Z1074 6),Z2170,(R Z3101 u122 122),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3983,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1148 71),Z2232,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u1 Z379 1),Z4112,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1487,Z2399,Z3488⟩,⟨Z633,(R u106 Z1733 106),(R u115 Z2641 115),Z3697⟩,⟨Z856,(R u70 Z1950 70),(R u56 Z2815 56),Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4011,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1225 57),(R Z2274 u112 112),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨(R u106 Z457 106),Z4159,(R u106 Z457 106),(R u106 Z457 106)⟩,(R u32 Z1538 32),(R u48 Z2442 48),Z3524⟩,⟨(R u70 Z677 70),Z1799,Z2716,Z3760⟩,⟨(R (R Z975 u28 28) u52 52),(R u71 Z2002 71),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3912⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4034 u84 84),(R u70 Z275 70),(R u70 Z275 70)⟩,(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),(R (R Z2328 u105 105) u125 125),Z3351⟩,⟨(R Z525 u91 91),(R Z1584 u96 96),(R u121 (R u115 Z2516 115) 121),Z3589⟩,⟨(R u71 Z723 71),Z1852,(R u56 Z2754 56),Z3826⟩,⟨Z1048,(R u57 Z2081 57),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64),Z3938⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4061,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1451 u61 61),(R u106 Z2374 106),Z3413⟩,⟨Z578,(R u65 Z1670 65),(R (R Z2567 u52 52) u58 58),Z3639⟩,⟨Z792,(R u6 Z1912 6),Z2785,Z3861⟩,⟨(R u70 Z1093 70),(R Z2193 u59 59),(R (R (R Z3179 u58 58) u61 61) u64 64),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3970,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1120 7),Z2214,Z3198⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4083,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1475 u89 89) u94 94),(R u48 Z2385 48),Z3432⟩,⟨Z599,(R Z1687 u105 105),(R (R Z2589 u82 82) u122 122),Z3651⟩,⟨(R u1 Z804 1),(R u6 Z1923 6),Z2797,Z3868⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3992,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1156 71),Z2243,Z3254⟩,⟨⟨(R u65 Z405 65),Z4130,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 Z1493 32),Z2422,Z3505⟩,⟨(R u6 Z644 6),Z1751,(R u115 Z2646 115),Z3721⟩,⟨Z868,(R u7 Z1968 7),Z2847,Z3897⟩⟩,⟨⟨⟨Z163,Z4016,Z163,Z163⟩,(R u57 Z1234 57),(R Z2299 u61 61),Z3321⟩,⟨⟨Z474,Z4167,Z474,Z474⟩,(R u27 Z1545 27),(R (R u48 Z2458 48) u64 64),Z3564⟩,⟨(R u7 Z695 7),(R Z1823 u52 52),Z2730,Z3773⟩,⟨Z1019,(R u48 Z2016 48),(R u121 Z2936 121),Z3921⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4043 u84 84),(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2337,Z3373⟩,⟨(R Z548 u28 28),(R u32 Z1601 32),(R u121 (R u115 Z2528 115) 121),Z3613⟩,⟨(R u71 Z732 71),Z1869,Z2759,Z3831⟩,⟨Z1057,(R u106 Z2158 106),Z3087,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3976,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1127 7),(R Z2220 u105 105),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4089,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R (R Z1479 u89 89) u94 94) u125 125),(R u48 Z2389 48),Z3437⟩,⟨Z618,Z1705,(R u115 Z2621 115),Z3658⟩,⟨(R u65 Z830 65),(R u70 Z1938 70),(R Z2803 u120 120),Z3876⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3998,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u32 Z1174 32),Z2257,(R Z3258 u125 125)⟩,⟨⟨Z427,Z4137,Z427,Z427⟩,Z1499,(R Z2430 u112 112),Z3512⟩,⟨(R u6 Z651 6),Z1777,Z2687,Z3735⟩,⟨(R Z921 u51 51),(R u7 Z1977 7),(R u56 Z2862 56),Z3903⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4023,(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R Z1291 u28 28) u58 58),Z2306,Z3328⟩,⟨(R u27 Z484 27),(R u27 Z1552 27),Z2488,Z3570⟩,⟨(R u7 Z703 7),Z1839,Z2745,Z3780⟩,⟨Z1032,(R u56 (R u48 Z2025 48) 56),(R u121 Z3028 121),Z3929⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4049,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R (R Z1423 u84 84) u91 91) u96 96),(R Z2354 u42 42),Z3380⟩,⟨(R Z553 u28 28),(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2541,Z3617⟩,⟨(R u48 Z746 48),Z1889,(R u56 Z2765 56),Z3837⟩,⟨(R u6 Z1069 6),(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3098,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3980,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1142 71),(R u48 Z2229 48),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z370 1),Z4108,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 Z1484 32),Z2394,Z3445⟩,⟨(R Z627 u69 69),(R u106 Z1724 106),(R u115 Z2629 115),Z3670⟩,⟨Z847,(R u70 Z1946 70),(R u56 Z2809 56),Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4006,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R Z1214 u84 84) u96 96) u120 120),(R u106 Z2264 106),Z3291⟩,⟨⟨Z450,Z4150,Z450,Z450⟩,(R u32 (R u27 Z1535 27) 32),(R u48 Z2437 48),Z3519⟩,⟨(R u70 Z668 70),(R u115 Z1786 115),Z2707,Z3756⟩,⟨Z954,(R u71 Z1997 71),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3907⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4030,(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),(R (R Z2325 u105 105) u125 125),Z3337⟩,⟨Z504,(R (R Z1581 u91 91) u96 96),(R u57 Z2505 57),Z3577⟩,⟨(R u71 Z717 71),Z1849,(R Z2751 u125 125),Z3806⟩,⟨Z1039,(R u57 Z2076 57),Z3052,Z3935⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4056,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1440,Z2363,Z3386⟩,⟨Z574,(R u1 Z1653 1),(R (R Z2563 u52 52) u58 58),Z3632⟩,⟨(R u48 (R u32 Z755 32) 48),(R Z1901 u69 69),Z2770,Z3858⟩,⟨(R u6 Z1076 6),Z2188,(R Z3102 u122 122),Z3956⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3984,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1150 71),Z2233,Z3244⟩,⟨⟨(R u1 Z383 1),Z4123,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1488,Z2401,Z3491⟩,⟨(R u6 Z635 6),(R u106 Z1736 106),(R u115 Z2642 115),Z3701⟩,⟨Z858,(R u70 Z1951 70),(R Z2832 u51 51),Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4012,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1226 57),Z2276,Z3317⟩,⟨⟨(R u106 Z460 106),Z4160,(R u106 Z460 106),(R u106 Z460 106)⟩,(R u32 (R u27 Z1539 27) 32),(R u48 Z2444 48),Z3531⟩,⟨Z686,Z1814,(R Z2721 u61 61),Z3761⟩,⟨(R (R Z976 u28 28) u52 52),(R u71 Z2003 71),(R u57 Z2926 57),Z3915⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4036 u84 84),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u27 Z1339 27),Z2329,Z3352⟩,⟨(R Z526 u91 91),(R (R Z1585 u91 91) u96 96),(R u121 Z2519 121),Z3591⟩,⟨(R u71 Z726 71),Z1854,(R u56 Z2755 56),Z3827⟩,⟨(R Z1051 u69 69),(R u57 Z2083 57),(R (R (R (R Z3076 u28 28) u52 52) u58 58) u59 59),Z3940⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4062,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1452 u61 61),(R Z2379 u112 112),Z3415⟩,⟨Z579,(R u65 Z1673 65),Z2570,Z3641⟩,⟨(R u1 Z795 1),(R u6 Z1915 6),Z2786,Z3862⟩,⟨(R (R Z1105 u82 82) u94 94),(R Z2194 u59 59),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3962⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398605 ok2398605)
