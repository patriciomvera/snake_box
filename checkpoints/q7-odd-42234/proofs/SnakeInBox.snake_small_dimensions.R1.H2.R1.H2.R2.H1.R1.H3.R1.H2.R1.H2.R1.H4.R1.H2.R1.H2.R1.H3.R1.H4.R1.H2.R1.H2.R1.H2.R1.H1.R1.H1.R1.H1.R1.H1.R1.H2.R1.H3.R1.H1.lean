import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3391797) (lf 286725) (lf 286725)) (node (lf 3288719399) (lf 125358956118106) (lf 3288719399) (lf 3288719399)) (lf 128107668906183) (lf 128108608413863)) (node (node (lf 12013756563) (lf 3539301) (lf 12013756563) (lf 12013756563)) (lf 846777897163571364) (lf 16040714439) (lf 68726792429645)) (node (node (lf 123705863954589) (lf 15301640197) (lf 123705863954589) (lf 123705863954589)) (lf 68723570810925) (lf 122610379350227) (lf 141303419347177)) (node (node (lf 1384489) (lf 123156577386536) (lf 1384489) (lf 1384489)) (lf 5033730115) (lf 53332690051153) (lf 141304358904033))) (node (node (node (lf 565253) (lf 3522881) (lf 565253) (lf 565253)) (node (lf 16040583343) (lf 131956697071716) (lf 16040583343) (lf 16040583343)) (lf 113813212455107) (lf 128108608430249)) (node (node (lf 270357) (lf 3441009) (lf 270357) (lf 270357)) (lf 66524816023605) (lf 123709085556937) (lf 1080994217999302828)) (node (node (lf 12013854883) (lf 11275395112) (lf 12013854883) (lf 12013854883)) (lf 1564735) (lf 53332555817045) (lf 1728691)) (node (node (lf 128105521160357) (lf 128654940913716) (lf 128105521160357) (lf 128105521160357)) (lf 55531042021443) (lf 8302034753247350751392) (lf 3227907))) (node (node (node (lf 1417361) (lf 3211601) (lf 1417361) (lf 1417361)) (node (lf 106114751783081) (lf 16644014200) (lf 106114751783081) (lf 106114751783081)) (lf 6241787981) (lf 9150666052578913616040)) (node (node (lf 120409073868947) (lf 3391869) (lf 120409073868947) (lf 120409073868947)) (lf 136901614280873) (lf 51132995510293) (lf 132507192090831)) (node (node (lf 95119098552483) (lf 12080021521) (lf 95119098552483) (lf 95119098552483)) (lf 17114325179) (lf 123709890977949) (lf 136904768684216)) (node (node (lf 102815948431523) (lf 139650460008506) (lf 102815948431523) (lf 102815948431523)) (lf 7822338331541218279556) (lf 59930162274341) (lf 3260685))) (node (node (node (lf 1433759) (lf 3277149) (lf 1433759) (lf 1433759)) (lf 1532083) (lf 1695823) (lf 1071986469458493610)) (node (node (lf 14832378013) (lf 11274616837) (lf 14832378013) (lf 14832378013)) (lf 855787295844221098) (lf 990910679573217428) (lf 8855513644349823500462)) (node (node (lf 56627600613411) (lf 15435874321) (lf 56627600613411) (lf 56627600613411)) (lf 141300197744829) (lf 8523604059) (lf 1711436585126035516)) (node (node (lf 4094009381) (lf 126457259802696) (lf 4094009381) (lf 4094009381)) (lf 127007486189767) (lf 1044961022799544484) (lf 3195173)))) (node (node (node (node (lf 1597573) (lf 3522869) (lf 1597573) (lf 1597573)) (node (lf 4228243495) (lf 136354072559706) (lf 4228243495) (lf 4228243495)) (lf 119310502109321) (lf 1044962122311188646)) (node (node (lf 3557007381) (lf 3457383) (lf 3557007381) (lf 3557007381)) (lf 846777897163456660) (lf 53331750412361) (lf 110016824868412175078228012)) (node (node (lf 1008894837821505680) (lf 15704342533) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 106115557187765) (lf 121510733439131) (lf 141303419347121)) (node (node (lf 10920724719606218145828) (lf 131952670539816) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 14161584323) (lf 1585320401457348640) (lf 141303956250817))) (node (node (node (lf 1613957) (lf 3227973) (lf 1613957) (lf 1613957)) (node (lf 62125695688745) (lf 128658296356966) (lf 62125695688745) (lf 62125695688745)) (lf 129206375243971) (lf 136904835899593)) (node (node (lf 2214764553) (lf 3539313) (lf 2214764553) (lf 2214764553)) (lf 4362543145) (lf 8265082710607389065360) (lf 62129856929871)) (node (node (lf 8338730055520019054755) (lf 13422878792) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1432213954964701230) (lf 68725718605909) (lf 25233924152)) (node (node (lf 6789194545579406164104) (lf 139650057355316) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042086981) (lf 9445746396616225063072) (lf 3449251))) (node (node (node (lf 1679493) (lf 3391829) (lf 1679493) (lf 1679493)) (lf 132503030833321) (lf 7315628109) (lf 131407546245347)) (node (node (lf 1286173) (lf 3506557) (lf 1286173) (lf 1286173)) (lf 4094124075) (lf 1531274456545656852) (lf 132507192058031)) (node (node (lf 125905692565667) (lf 12885426193) (lf 125905692565667) (lf 125905692565667)) (lf 17114325151) (lf 123709890928797) (lf 1024091)) (node (node (lf 129204361715875) (lf 123158187999296) (lf 129204361715875) (lf 129204361715875)) (lf 8412670172896167501956) (lf 1603340847750348836) (lf 3211535))) (node (node (node (lf 1187857) (lf 3375457) (lf 1187857) (lf 1187857)) (lf 12550824083) (lf 6375989323) (lf 62129722712165)) (node (node (lf 8117414157133615939732) (lf 12482723845) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855786745484361882) (lf 778311) (lf 62129856946257)) (node (node (lf 1324114368627269666) (lf 16107315312) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 106115557171361) (lf 140202833862875) (lf 141304358887647)) (node (node (lf 11879686315) (lf 13422788680) (lf 11879686315) (lf 11879686315)) (lf 1035941177416278150) (lf 61029808136231) (lf 3309863)))) (node (node (node (node (lf 1335443) (lf 3277119) (lf 1335443) (lf 1335443)) (node (lf 11879702695) (lf 126458870415456) (lf 11879702695) (lf 11879702695)) (lf 7969930299079227113608) (lf 136904835916005)) (node (node (lf 99516339626131) (lf 3178861) (lf 99516339626131) (lf 99516339626131)) (lf 104465954128038) (lf 62128917192777) (lf 130307900350669)) (node (node (lf 2617548835) (lf 16643981317) (lf 2617548835) (lf 2617548835)) (lf 103916399665309) (lf 122610245001371) (lf 9445818464107210014928)) (node (node (lf 97318121824421) (lf 102266661453876) (lf 97318121824421) (lf 97318121824421)) (lf 15235342531) (lf 123710025179345) (lf 1157564758855909568))) (node (node (node (lf 1122313) (lf 3408201) (lf 1122313) (lf 1122313)) (node (lf 62126769446957) (lf 139653412798566) (lf 62126769446957) (lf 62126769446957)) (lf 129207314800843) (lf 136905372803241)) (node (node (lf 102815008792731) (lf 3424633) (lf 102815008792731) (lf 102815008792731)) (lf 12953526453) (lf 8855446076609772716176) (lf 69826438324327)) (node (node (lf 55528357404707) (lf 15301927012) (lf 55528357404707) (lf 55528357404707)) (lf 140200686117051) (lf 68725987057741) (lf 25233924152)) (node (node (lf 8560118009301034107016) (lf 119859250413626) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125907571876035) (lf 15369789603) (lf 3383707))) (node (node (node (lf 918828892453732484) (lf 3539285) (lf 918828892453732484) (lf 918828892453732484)) (lf 8855234388183685070992) (lf 15906480331) (lf 130307900334251)) (node (node (lf 6241361941) (lf 3441023) (lf 6241361941) (lf 6241361941)) (lf 105016045559963) (lf 121510330785989) (lf 131407411994831)) (node (node (lf 125906229469349) (lf 14227767313) (lf 125906229469349) (lf 125906229469349)) (lf 35738221944865) (lf 995415378645057692) (lf 1040443)) (node (node (lf 1053937981860438178) (lf 131954281152576) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630151028807) (lf 130307497681093) (lf 3326223))) (node (node (node (lf 663569) (lf 3490145) (lf 663569) (lf 663569)) (lf 1387141674337476644) (lf 14027448523) (lf 68726792478821)) (node (node (lf 12819095707) (lf 13422362629) (lf 12819095707) (lf 12819095707)) (lf 33539064504365) (lf 136903762026697) (lf 1657386792661942320)) (node (node (lf 11745435815) (lf 1187964) (lf 11745435815) (lf 11745435815)) (lf 7121298999747529801888) (lf 140202699612367) (lf 140754603065566)) (node (node (lf 11879686309) (lf 125358553464916) (lf 11879686309) (lf 11879686309)) (lf 1477220814650114056) (lf 196819494158374) (lf 3506473)))) (node (node (node (node (lf 1089541) (lf 3408193) (lf 1089541) (lf 1089541)) (node (lf 12819226795) (lf 15033401440) (lf 12819226795) (lf 12819226795)) (lf 8560262142083443753096) (lf 132506789404873)) (node (node (lf 810733704834072708) (lf 3285391) (lf 810733704834072708) (lf 810733704834072708)) (lf 12752142502) (lf 132505178595533) (lf 1080994218402152652)) (node (node (lf 11476967587) (lf 17046683653) (lf 11476967587) (lf 11476967587)) (lf 864795044787683484) (lf 999920078253801626) (lf 9445818464106941382832)) (node (node (lf 128104984289447) (lf 119858847760436) (lf 128104984289447) (lf 128104984289447)) (lf 1613893) (lf 141302345490593) (lf 3162371))) (node (node (node (lf 900799099506311300) (lf 3539273) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 91882494649641645491191824) (lf 139653681234026) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 5436448843) (lf 9150666052579048063144)) (node (node (lf 120409073885339) (lf 3539321) (lf 120409073885339) (lf 120409073885339)) (lf 16711688377) (lf 14698569923) (lf 110621361578709332567638062)) (node (node (lf 55528894308389) (lf 16644104312) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117039) (lf 105180088500219139439820828) (lf 136904835801273)) (node (node (lf 10994520702001000833058) (lf 128655343566906) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 117111747322053) (lf 15772442819) (lf 3326217))) (node (node (node (lf 1695889) (lf 3473751) (lf 1695889) (lf 1695889)) (lf 1482931) (lf 14832738501) (lf 131407411765419)) (node (node (lf 12684861595) (lf 139269) (lf 12684861595) (lf 12684861595)) (lf 105015911276715) (lf 119311307415701) (lf 140203773452495)) (node (node (lf 8412526037914533249156) (lf 15033171985) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 11806208975238511067168) (lf 69825498701915) (lf 8389501021)) (node (node (lf 1417261) (lf 116561655005256) (lf 1417261) (lf 1417261)) (lf 6912860231) (lf 128108474179749) (lf 3490073))) (node (node (node (lf 1712273) (lf 3391845) (lf 1712273) (lf 1712273)) (lf 11363464596172608667668) (lf 13893198023) (lf 62129722662989)) (node (node (lf 1318945) (lf 14630469637) (lf 1318945) (lf 1318945)) (lf 35738221977629) (lf 136354006204616) (lf 141303419363561)) (node (node (lf 127005338427555) (lf 102265856147496) (lf 127005338427555) (lf 127005338427555)) (lf 9445602264933327044768) (lf 1144037465621479582) (lf 140203706269886)) (node (node (lf 15906218149) (lf 136353669906516) (lf 15906218149) (lf 15906218149)) (lf 119310502125765) (lf 128108608643271) (lf 3178801))))) (node (node (node (node (node (lf 141841429446660) (lf 3424565) (lf 141841429446660) (lf 141841429446660)) (node (lf 4228259887) (lf 126458467762266) (lf 4228259887) (lf 4228259887)) (lf 119311039013061) (lf 127008828350631)) (node (node (lf 14161240211) (lf 3359079) (lf 14161240211) (lf 14161240211)) (lf 846777897163571348) (lf 16040845519) (lf 68726792429613)) (node (node (lf 123708011454623) (lf 15301910628) (lf 123708011454623) (lf 123708011454623)) (lf 68723570810909) (lf 122610379350219) (lf 132507057856721)) (node (node (lf 26940786663461) (lf 125355600674856) (lf 26940786663461) (lf 26940786663461)) (lf 1450199766641705027) (lf 53332689952801) (lf 141304358904001))) (node (node (node (lf 1122437) (lf 3547567) (lf 1122437) (lf 1122437)) (node (lf 8781505959783715651750) (lf 136354743648356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410416455883) (lf 136905372803301)) (node (node (lf 172041) (lf 3457393) (lf 172041) (lf 172041)) (lf 3825639465) (lf 132505178579145) (lf 1957999)) (node (node (lf 15235080355) (lf 12080701492) (lf 15235080355) (lf 15235080355)) (lf 35738356244527) (lf 53332555817037) (lf 15168323762)) (node (node (lf 101716705222793) (lf 131953475846196) (lf 101716705222793) (lf 101716705222793)) (lf 46734412161093) (lf 9445746397716005191840) (lf 3326211))) (node (node (node (lf 1679505) (lf 3244369) (lf 1679505) (lf 1679505)) (node (lf 132503030849705) (lf 139654620758136) (lf 132503030849705) (lf 132503030849705)) (lf 7315529805) (lf 1925227)) (node (node (lf 837756402579759250) (lf 3416479) (lf 837756402579759250) (lf 837756402579759250)) (lf 136902151184553) (lf 186923151433796) (lf 132507192090799)) (node (node (lf 99517145063587) (lf 12080783412) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866543) (lf 121510733455565) (lf 1153058409375531192)) (node (node (lf 129204227498147) (lf 109964048269376) (lf 129204227498147) (lf 129204227498147)) (lf 8412634141899923931268) (lf 195720318328900) (lf 3293453))) (node (node (node (lf 1695903) (lf 3342685) (lf 1695903) (lf 1695903)) (lf 1466531) (lf 5436465223) (lf 1062978719843958954)) (node (node (lf 12684861589) (lf 11275378728) (lf 12684861589) (lf 12684861589)) (lf 855787295844221082) (lf 972894631594852500) (lf 9372026984762365821102)) (node (node (lf 56628003282983) (lf 15436226662) (lf 56628003282983) (lf 56628003282983)) (lf 141300197744825) (lf 8523604047) (lf 2089087)) (node (node (lf 7315234853) (lf 128656283091016) (lf 7315234853) (lf 7315234853)) (lf 127007486173379) (lf 1062975421309026468) (lf 3227941)))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (node (lf 7449468967) (lf 14630748250) (lf 7449468967) (lf 7449468967)) (lf 128106595131529) (lf 1071984270166769830)) (node (node (lf 5704491029) (lf 3506535) (lf 5704491029) (lf 5704491029)) (lf 12819308723) (lf 62128917192783) (lf 132507057873125)) (node (node (lf 1008911880453079184) (lf 15704563818) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 106115557187757) (lf 121510733373595) (lf 141303419314385)) (node (node (lf 10920724715757726105608) (lf 136350717116456) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 15235326147) (lf 1585320401457250336) (lf 141303956119745))) (node (node (node (lf 1122439) (lf 3342661) (lf 1122439) (lf 1122439)) (node (lf 62126769446959) (lf 131956831289446) (lf 62126769446959) (lf 62126769446959)) (lf 129207314784459) (lf 136904835899561)) (node (node (lf 1261038684136964104) (lf 3252619) (lf 1261038684136964104) (lf 1261038684136964104)) (lf 66524816023593) (lf 8855378520966094717072) (lf 69826572574823)) (node (node (lf 1351717) (lf 14228185172) (lf 1351717) (lf 1351717)) (lf 12953575611) (lf 53332555767885) (lf 25233924152)) (node (node (lf 8560081976655523119240) (lf 105565599039546) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 97926090784102505085681668) (lf 15504023779) (lf 3482023))) (node (node (node (lf 1417373) (lf 3424597) (lf 1417373) (lf 1417373)) (lf 132504104607917) (lf 14027432139) (lf 131407546245323)) (node (node (lf 2214830101) (lf 3539325) (lf 2214830101) (lf 2214830101)) (lf 11584834534455803985946) (lf 121510599237843) (lf 140203907735759)) (node (node (lf 125906229436579) (lf 12886089792) (lf 125906229436579) (lf 125906229436579)) (lf 9371810785588751483038) (lf 1008927827197329612) (lf 1024059)) (node (node (lf 129205167055019) (lf 125357211287616) (lf 129205167055019) (lf 129205167055019)) (lf 1630279) (lf 130307766132963) (lf 3244303))) (node (node (node (lf 139273) (lf 3408225) (lf 139273) (lf 139273)) (lf 1482805) (lf 6375989319) (lf 68727060930667)) (node (node (lf 10805829787) (lf 12483338298) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 22952001606) (lf 62129856946225)) (node (node (lf 96218610196643) (lf 16643981329) (lf 96218610196643) (lf 96218610196643)) (lf 141300197728441) (lf 123710025195679) (lf 141304358887615)) (node (node (lf 11611234469) (lf 139651399532616) (lf 11611234469) (lf 11611234469)) (lf 1035941177349128326) (lf 196819964190790) (lf 3408169)))) (node (node (node (node (lf 1597587) (lf 3309887) (lf 1597587) (lf 1597587)) (node (lf 12819243183) (lf 128657893703776) (lf 12819243183) (lf 12819243183)) (lf 8560226109437932765320) (lf 128108608659657)) (node (node (lf 117108525670547) (lf 3309933) (lf 117108525670547) (lf 117108525670547)) (lf 12752191666) (lf 101553310987325458780586000) (lf 130307900350637)) (node (node (lf 2886000675) (lf 16644087928) (lf 2886000675) (lf 2886000675)) (lf 106115557138605) (lf 120410684874907) (lf 9445818464107210014896)) (node (node (lf 92919941079177) (lf 105565196386356) (lf 92919941079177) (lf 92919941079177)) (lf 14161633475) (lf 141302345490649) (lf 1157564758855778496))) (node (node (node (lf 4899282953) (lf 3424585) (lf 4899282953) (lf 4899282953)) (node (lf 62126769446953) (lf 131957099724906) (lf 62126769446953) (lf 62126769446953)) (lf 129207314768067) (lf 132506789159081)) (node (node (lf 120407194837147) (lf 3449251) (lf 120407194837147) (lf 120407194837147)) (lf 12416622761) (lf 14698586323) (lf 61030076833839)) (node (node (lf 55528894275619) (lf 15436144742) (lf 55528894275619) (lf 55528894275619)) (lf 12953575599) (lf 68725987057693) (lf 141303956185305)) (node (node (lf 1400875) (lf 123157785346106) (lf 1400875) (lf 1400875)) (lf 117111747289283) (lf 15772475619) (lf 3178761))) (node (node (node (lf 148439304618000) (lf 3359063) (lf 148439304618000) (lf 148439304618000)) (lf 8855301943827497320592) (lf 14027432133) (lf 130307900137643)) (node (node (lf 6241624093) (lf 3473791) (lf 6241624093) (lf 6241624093)) (lf 103916399648939) (lf 117112149942421) (lf 131407411994799)) (node (node (lf 125906229502117) (lf 14228267092) (lf 125906229502117) (lf 125906229502117)) (lf 96716463925156082222497824) (lf 1008927826794610844) (lf 876635)) (node (node (lf 1053944579064430763) (lf 136352327729216) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6912811079) (lf 125909316706469) (lf 3408153))) (node (node (node (lf 1187977) (lf 3514795) (lf 1187977) (lf 1187977)) (lf 1387141674337476628) (lf 14027448519) (lf 59930565189709)) (node (node (lf 14966579355) (lf 13422862408) (lf 14966579355) (lf 14966579355)) (lf 33539064504349) (lf 136904298930377) (lf 1657386792527724592)) (node (node (lf 127005338443943) (lf 17046683665) (lf 127005338443943) (lf 127005338443943)) (lf 9445602264933595545776) (lf 140202699612319) (lf 140754603065534)) (node (node (lf 12685025453) (lf 126458065109076) (lf 12685025453) (lf 12685025453)) (lf 1477224663142154248) (lf 1612349146650951718) (lf 3522857)))) (node (node (node (node (lf 73733) (lf 3440961) (lf 73733) (lf 73733)) (node (lf 16040452267) (lf 139653010145376) (lf 16040452267) (lf 16040452267)) (lf 1663051) (lf 132506789404841)) (node (node (lf 954848892909928580) (lf 3342703) (lf 954848892909928580) (lf 954848892909928580)) (lf 1515577) (lf 123709085573321) (lf 1080994218402152620)) (node (node (lf 12013838499) (lf 17046741118) (lf 12013838499) (lf 12013838499)) (lf 864795044787617948) (lf 990912328639266970) (lf 9445818463007429755056)) (node (node (lf 128105521160359) (lf 123157382692916) (lf 128105521160359) (lf 128105521160359)) (lf 55530236715075) (lf 141302345474265) (lf 3187075))) (node (node (node (lf 368669) (lf 3195211) (lf 368669) (lf 368669)) (node (lf 97318524526761) (lf 136355548954736) (lf 97318524526761) (lf 97318524526761)) (lf 5167996997) (lf 8855486620552901755048)) (node (node (lf 102815008776339) (lf 3187075) (lf 102815008776339) (lf 102815008776339)) (lf 16711622825) (lf 14698569875) (lf 110621361574202983892762670)) (node (node (lf 55528894341157) (lf 1106044) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117023) (lf 105181121531399715726917660) (lf 140754200363224)) (node (node (lf 96218878664867) (lf 131953878499386) (lf 96218878664867) (lf 96218878664867)) (lf 125907840344261) (lf 15772442787) (lf 3178765))) (node (node (node (lf 1302663) (lf 3490135) (lf 1302663) (lf 1302663)) (lf 12550840499) (lf 15906480325) (lf 129207851638955)) (node (node (lf 14832345243) (lf 1187845) (lf 14832345243) (lf 14832345243)) (lf 105015911276699) (lf 121510330671253) (lf 140203773452463)) (node (node (lf 8412526040113556504708) (lf 15033573472) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 11806208974138999439392) (lf 6510338127) (lf 8389500989)) (node (node (lf 3288703013) (lf 119860189937736) (lf 3288703013) (lf 3288703013)) (lf 12027736546106405347394) (lf 130307497435301) (lf 3522841))) (node (node (node (lf 10403094675) (lf 3424613) (lf 10403094675) (lf 10403094675)) (lf 103916265447589) (lf 14966972619) (lf 62129722662957)) (node (node (lf 4362346525) (lf 14630821978) (lf 4362346525) (lf 4362346525)) (lf 68723839311925) (lf 136354476007624) (lf 132507192074449)) (node (node (lf 15503515811) (lf 105564391079976) (lf 15503515811) (lf 15503515811)) (lf 9445602263833815416992) (lf 1144037465621381278) (lf 141304358969585)) (node (node (lf 15906349229) (lf 14228095060) (lf 15906349229) (lf 15906349229)) (lf 128106595147973) (lf 128108608643239) (lf 3211569))))) (node (node (node (node (node (lf 1204357) (lf 3473717) (lf 1204357) (lf 1204357)) (node (lf 7449485359) (lf 128657491050586) (lf 7449485359) (lf 7449485359)) (lf 128107132035269) (lf 1071984270166999238)) (node (node (lf 945853788618653843) (lf 3408231) (lf 945853788618653843) (lf 945853788618653843)) (lf 828761849185206420) (lf 8781650092566125297862) (lf 110016382146554406048989228)) (node (node (lf 123708011454621) (lf 15435874309) (lf 123708011454621) (lf 123708011454621)) (lf 95507501207548606221221916) (lf 122610379350171) (lf 132507057856689)) (node (node (lf 22542605918217) (lf 126455112319016) (lf 22542605918217) (lf 22542605918217)) (lf 13356277955) (lf 53332555735073) (lf 141304358772929))) (node (node (node (lf 1220741) (lf 3490115) (lf 1220741) (lf 1220741)) (node (lf 1450033) (lf 15301836900) (lf 1450033) (lf 1450033)) (lf 129206509478091) (lf 132506789388489)) (node (node (lf 466965) (lf 3482023) (lf 466965) (lf 466965)) (lf 66524279119913) (lf 132506252353741) (lf 62129856929895)) (node (node (lf 12013887651) (lf 12483354682) (lf 12013887651) (lf 12013887651)) (lf 69823350956091) (lf 68725987057755) (lf 2039929)) (node (node (lf 128105521225897) (lf 136351522422836) (lf 128105521225897) (lf 128105521225897)) (lf 55530505183301) (lf 9445746397716005126304) (lf 3350935))) (node (node (node (lf 1286277) (lf 3342673) (lf 1286277) (lf 1286277)) (node (lf 132504104607919) (lf 17046683772) (lf 132504104607919) (lf 132504104607919)) (lf 6241755205) (lf 61030211084363)) (node (node (lf 981871590655615122) (lf 3441021) (lf 981871590655615122) (lf 981871590655615122)) (lf 1116998273120764072) (lf 186923151433748) (lf 140203907735783)) (node (node (lf 125905424130211) (lf 12482723857) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866527) (lf 121510733455517) (lf 1040509)) (node (node (lf 129205167038635) (lf 116561118134336) (lf 129205167038635) (lf 129205167038635)) (lf 8412670170696942895236) (lf 195720318328868) (lf 3326221))) (node (node (node (lf 1695919) (lf 3162463) (lf 1695919) (lf 1695919)) (lf 1466515) (lf 6376005711) (lf 1071985919098699946)) (node (node (lf 14832345237) (lf 12080021509) (lf 14832345237) (lf 14832345237)) (lf 855787295844155546) (lf 990909030104334484) (lf 9372026984762097385646)) (node (node (lf 56628003266595) (lf 15704342545) (lf 56628003266595) (lf 56628003266595)) (lf 141300197744817) (lf 12913288357932669026382) (lf 8523735103)) (node (node (lf 7315365933) (lf 131954818023496) (lf 7315365933) (lf 7315365933)) (lf 927851487757353094) (lf 1062977070777794724) (lf 3211559)))) (node (node (node (node (lf 1335431) (lf 3277117) (lf 1335431) (lf 1335431)) (node (lf 7449600047) (lf 139652607492186) (lf 7449600047) (lf 7449600047)) (lf 128107668971721) (lf 1071983720075411622)) (node (node (lf 5704687637) (lf 3391851) (lf 5704687637) (lf 5704687637)) (lf 12416606375) (lf 53331750395977) (lf 132507057873101)) (node (node (lf 1008911880453062800) (lf 16107044869) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 106115557187741) (lf 122610245066955) (lf 141303419314353)) (node (node (lf 10920724719606218145800) (lf 11275305000) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 13624729795) (lf 1585320401323032608) (lf 141303419248833))) (node (node (node (lf 1368199) (lf 3162439) (lf 1368199) (lf 1368199)) (node (lf 35737416605737) (lf 136354877866086) (lf 35737416605737) (lf 35737416605737)) (lf 120410416439491) (lf 128108474212521)) (node (node (lf 1269787) (lf 3375481) (lf 1269787) (lf 1269787)) (lf 8120705081) (lf 8855446076609906966672) (lf 62129856897103)) (node (node (lf 29139809902627) (lf 14630838362) (lf 29139809902627) (lf 29139809902627)) (lf 106115691405487) (lf 68725987057749) (lf 25233924152)) (node (node (lf 8560118005452542083208) (lf 109963645616186) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 97926681079912863791333380) (lf 15772459235) (lf 3514795))) (node (node (node (lf 1679517) (lf 3473749) (lf 1679517) (lf 1679517)) (lf 132504104607913) (lf 13758980293) (lf 131407546245291)) (node (node (lf 6241394717) (lf 3359103) (lf 6241394717) (lf 6241394717)) (lf 105016045559987) (lf 119311307530437) (lf 140203907735727)) (node (node (lf 99517413531813) (lf 13422362641) (lf 99517413531813) (lf 99517413531813)) (lf 1581121) (lf 1008927827197329564) (lf 1040491)) (node (node (lf 129205167022243) (lf 126456722931776) (lf 129205167022243) (lf 129205167022243)) (lf 4899528771) (lf 128108474425541) (lf 3260687))) (node (node (node (lf 270353) (lf 3440993) (lf 270353) (lf 270353)) (lf 33538930286629) (lf 7449731143) (lf 62129722712141)) (node (node (lf 12819112095) (lf 12885426181) (lf 12819112095) (lf 12819112095)) (lf 35738222026805) (lf 123709622493385) (lf 1657386792662171728)) (node (node (lf 11342766243) (lf 16644186232) (lf 11342766243) (lf 11342766243)) (lf 141300197728433) (lf 140202833862863) (lf 141304358756543)) (node (node (lf 12684992683) (lf 119860995244116) (lf 12684992683) (lf 12684992683)) (lf 1646665) (lf 196819964190758) (lf 3424553)))) (node (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (node (lf 16040468655) (lf 131956428636256) (lf 16040468655) (lf 16040468655)) (lf 8560262138234951729288) (lf 128108608659625)) (node (node (lf 117110136283283) (lf 3342701) (lf 117110136283283) (lf 117110136283283)) (lf 12349489318) (lf 101553901283135817486237712) (lf 132507057823949)) (node (node (lf 1306066984232058915) (lf 1015813) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 106115557138589) (lf 999920078253867210) (lf 8892402629997261095088)) (node (node (lf 128104447402149) (lf 109963242962996) (lf 128104447402149) (lf 128104447402149)) (lf 15235375299) (lf 141302345490641) (lf 1157564758318907584))) (node (node (node (lf 9740205152083120300036) (lf 3457353) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 91880723694654925561987088) (lf 136355146301546) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 981897982156300482) (lf 136904835670185)) (node (node (lf 102814874558611) (lf 3473785) (lf 102814874558611) (lf 102814874558611)) (lf 16711622837) (lf 14295916739) (lf 69826438291535)) (node (node (lf 29140078370853) (lf 15704580202) (lf 29140078370853) (lf 29140078370853)) (lf 12953575583) (lf 68725718556749) (lf 141303956185273)) (node (node (lf 25841543503907) (lf 125356808634426) (lf 25841543503907) (lf 25841543503907)) (lf 125907840311491) (lf 15504007363) (lf 3211529))) (node (node (node (lf 1302673) (lf 3408215) (lf 1302673) (lf 1302673)) (lf 8855301943827497287824) (lf 14832771277) (lf 131407411962059)) (node (node (lf 10805813403) (lf 1105925) (lf 10805813403) (lf 10805813403)) (lf 103916399648923) (lf 121510599237829) (lf 140203773485263)) (node (node (lf 6641602578041397330052) (lf 14630469649) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11806208975238779568176) (lf 1826911) (lf 876603)) (node (node (lf 1053944578930204834) (lf 12885917760) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5302181955) (lf 130307766132933) (lf 3424537))) (node (node (node (lf 1319057) (lf 3539297) (lf 1319057) (lf 1319057)) (lf 1387139475112755220) (lf 14966989007) (lf 59930565189677)) (node (node (lf 14966841503) (lf 14227767301) (lf 14966841503) (lf 14966841503)) (lf 68723570860085) (lf 123159866671304) (lf 141303419363565)) (node (node (lf 15503532199) (lf 17046839422) (lf 15503532199) (lf 15503532199)) (lf 9445602264933595545760) (lf 1144037465621479630) (lf 140754602934462)) (node (node (lf 15906250925) (lf 128657088397396) (lf 15906250925) (lf 15906250925)) (lf 1477224663142137864) (lf 1612349146650951718) (lf 3195179)))) (node (node (node (node (lf 172037) (lf 3473729) (lf 172037) (lf 172037)) (node (lf 12819226791) (lf 126459138850916) (lf 12819226791) (lf 12819226791)) (lf 12175256455500821782594) (lf 136904835915977)) (node (node (lf 954862087049461892) (lf 3375473) (lf 954862087049461892) (lf 954862087049461892)) (lf 35737953542185) (lf 132505178595529) (lf 1080994218401956012)) (node (node (lf 15235063971) (lf 1105937) (lf 15235063971) (lf 15235063971)) (lf 851282596235411612) (lf 999919527894007962) (lf 1859795)) (node (node (lf 128104447402121) (lf 125356405981236) (lf 128104447402121) (lf 128104447402121)) (lf 46734412128323) (lf 141302345474257) (lf 3195139))) (node (node (node (lf 9887797121271134814212) (lf 3342667) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 106114751783085) (lf 16107143280) (lf 106114751783085) (lf 106114751783085)) (lf 7315497035) (lf 9150634525732254580904)) (node (node (lf 120407194820755) (lf 3219847) (lf 120407194820755) (lf 120407194820755)) (lf 106115288703145) (lf 981901281160872082) (lf 132507192090855)) (node (node (lf 88253503491431971867082756) (lf 17046757502) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12819325103) (lf 123709890978005) (lf 140754200363192)) (node (node (lf 102816082665643) (lf 136351925076026) (lf 102816082665643) (lf 102816082665643)) (lf 125908377215173) (lf 8634112179769926238370) (lf 3195149))) (node (node (node (lf 1433735) (lf 3539287) (lf 1433735) (lf 1433735)) (lf 12148170915) (lf 15906611405) (lf 1071986469458690250)) (node (node (lf 10805813397) (lf 1089553) (lf 10805813397) (lf 10805813397)) (lf 105015911211163) (lf 990910679573217476) (lf 9372026984762366017742)) (node (node (lf 8412526040113757855876) (lf 15301640209) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691421873) (lf 8523620447) (lf 8389369917)) (node (node (lf 4094042157) (lf 123158724870216) (lf 4094042157) (lf 4094042157)) (lf 113812943986883) (lf 1062977070778040516) (lf 3195163))) (node (node (node (lf 12013707411) (lf 3457381) (lf 12013707411) (lf 12013707411)) (lf 103916265447573) (lf 16040714443) (lf 68727060930637)) (node (node (lf 53330676293661) (lf 15033171973) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311917) (lf 1794139) (lf 132507192074417)) (node (node (lf 15503581351) (lf 116559507521576) (lf 15503581351) (lf 15503581351)) (lf 1597507) (lf 1144036915530023070) (lf 141304358969569)) (node (node (lf 8707709976289488486564) (lf 139652204838996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119311039013063) (lf 131407277777095) (lf 3309873))))) (node (node (node (node (node (lf 1335429) (lf 3506485) (lf 1335429) (lf 1335429)) (node (lf 3154468903) (lf 131956025983066) (lf 3154468903) (lf 3154468903)) (lf 128107668906181) (lf 1071984270166999206)) (node (node (lf 1220629) (lf 3424615) (lf 1220629) (lf 1220629)) (lf 846776247694688404) (lf 1712209) (lf 110016824881924623630434348)) (node (node (lf 864779649745649808) (lf 15436128358) (lf 864779649745649808) (lf 864779649745649808)) (lf 95509714830349899919622172) (lf 121510733439179) (lf 141303419347153)) (node (node (lf 26940786647049) (lf 128654135607336) (lf 26940786647049) (lf 26940786647049)) (lf 13624713411) (lf 1585320401457348688) (lf 141303956250849))) (node (node (node (lf 1351813) (lf 3178821) (lf 1351813) (lf 1351813)) (node (lf 35737416622121) (lf 139653278580836) (lf 35737416622121) (lf 35737416622121)) (lf 120410282221763) (lf 132506789388457)) (node (node (lf 270345) (lf 3506545) (lf 270345) (lf 270345)) (lf 8120639541) (lf 132506252353737) (lf 69826572574827)) (node (node (lf 15235113123) (lf 12886007872) (lf 15235113123) (lf 15235113123)) (lf 69823350956079) (lf 53332555816989) (lf 3080313)) (node (node (lf 128104984289417) (lf 12080611380) (lf 128104984289417) (lf 128104984289417)) (lf 55531042054213) (lf 9445746397715736690848) (lf 3416479))) (node (node (node (lf 1417349) (lf 3375445) (lf 1417349) (lf 1417349)) (lf 106114751766697) (lf 7315497029) (lf 13355938164705535279146)) (node (node (lf 981886983952621714) (lf 3473789) (lf 981886983952621714) (lf 981886983952621714)) (lf 1531963) (lf 186922681532436) (lf 132507192058063)) (node (node (lf 99517413499043) (lf 12483436602) (lf 99517413499043) (lf 99517413499043)) (lf 17114325167) (lf 123709890928845) (lf 1024107)) (node (node (lf 102816082649251) (lf 119859653066816) (lf 102816082649251) (lf 102816082649251)) (lf 8412670172895966150788) (lf 195719848296484) (lf 3162383))) (node (node (node (lf 927837191354318982) (lf 3318163) (lf 927837191354318982) (lf 927837191354318982)) (lf 12550824099) (lf 7449747535) (lf 1941613)) (node (node (lf 14832607389) (lf 12080685108) (lf 14832607389) (lf 14832607389)) (lf 846779546229620890) (lf 990910679573102740) (lf 1974385)) (node (node (lf 1324083581899038754) (lf 15704662122) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 141300197744801) (lf 123710025195727) (lf 1720444884026638398)) (node (node (lf 90673421238059478307651620) (lf 136352864600136) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1035937878814244998) (lf 1892455) (lf 3227943)))) (node (node (node (node (lf 1597575) (lf 3309885) (lf 1597575) (lf 1597575)) (node (lf 11879702699) (lf 125359358771296) (lf 11879702699) (lf 11879702699)) (lf 8560262142083443769540) (lf 132506789404901)) (node (node (lf 46732801187861) (lf 3441003) (lf 46732801187861) (lf 46732801187861)) (lf 12819308711) (lf 62128917192781) (lf 132507057873069)) (node (node (lf 1335331) (lf 16107217008) (lf 1335331) (lf 1335331)) (lf 103916399665325) (lf 122610245066907) (lf 132506789224625)) (node (node (lf 10920724719606218129416) (lf 139649252048936) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 14161600707) (lf 141302345490653) (lf 1157564758855909600))) (node (node (node (lf 1630343) (lf 3375433) (lf 1630343) (lf 1630343)) (node (lf 62125695672361) (lf 15436054630) (lf 62125695672361) (lf 62125695672361)) (lf 129206509461699) (lf 136905372803273)) (node (node (lf 155035032059931) (lf 3408249) (lf 155035032059931) (lf 155035032059931)) (lf 8120639529) (lf 8855446076609906933904) (lf 62129856897071)) (node (node (lf 55528088969251) (lf 15033491552) (lf 55528088969251) (lf 55528088969251)) (lf 106115691405471) (lf 53332555767837) (lf 25233924152)) (node (node (lf 8560118009301034123400) (lf 116560715481146) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 117111478853827) (lf 15369789635) (lf 3547567))) (node (node (node (lf 1679533) (lf 3490133) (lf 1679533) (lf 1679533)) (lf 7084346957107568115856) (lf 14832738507) (lf 130307900334283)) (node (node (lf 4093878293) (lf 3383707) (lf 4093878293) (lf 4093878293)) (lf 105016045559979) (lf 119311307530389) (lf 140203773485287)) (node (node (lf 125905692598437) (lf 13422960712) (lf 125905692598437) (lf 125905692598437)) (lf 35738356162593) (lf 1008927827197264028) (lf 1040475)) (node (node (lf 837765199746654370) (lf 128655746220096) (lf 837765199746654370) (lf 837765199746654370)) (lf 5302198343) (lf 128108474425509) (lf 3293455))) (node (node (node (lf 401425) (lf 3473761) (lf 401425) (lf 401425)) (lf 33538661720085) (lf 7449862223) (lf 62129722712109)) (node (node (lf 14966595743) (lf 12885991488) (lf 14966595743) (lf 14966595743)) (lf 68723839311931) (lf 136904298930389) (lf 1657386792662171696)) (node (node (lf 127004935774371) (lf 1015825) (lf 127004935774371) (lf 127004935774371)) (lf 141300197728417) (lf 140202833862815) (lf 140203773386943)) (node (node (lf 15906218155) (lf 123159530176596) (lf 15906218155) (lf 15906218155)) (lf 1477224663142154308) (lf 1612349146650951718) (lf 3457321)))) (node (node (node (node (lf 873787397950718084) (lf 3375425) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745452199) (lf 136354475212896) (lf 11745452199) (lf 11745452199)) (lf 8560262142083443769480) (lf 136905372803303)) (node (node (lf 117110136348821) (lf 3211631) (lf 117110136348821) (lf 117110136348821)) (lf 12752191654) (lf 101553901350691461298487312) (lf 132507057823917)) (node (node (lf 11208532131) (lf 1089660) (lf 11208532131) (lf 11208532131)) (lf 864795044787683500) (lf 999920078253867162) (lf 9445818464107209818288)) (node (node (lf 101716705222823) (lf 116560312827956) (lf 101716705222823) (lf 101716705222823)) (lf 8338874188302428700867) (lf 123710025113761) (lf 1157561459784024256))) (node (node (node (lf 756683911430455428) (lf 3490121) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 91882494582086001678942224) (lf 15704490090) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1053955576194228418) (lf 9150666052579048063176)) (node (node (lf 120407060603027) (lf 3506553) (lf 120407060603027) (lf 120407060603027)) (lf 12953526441) (lf 14295916691) (lf 69826438291503)) (node (node (lf 55528357437477) (lf 16107233392) (lf 55528357437477) (lf 55528357437477)) (lf 17114341567) (lf 68725718556701) (lf 141303956054201)) (node (node (lf 58827831877675) (lf 126456320278586) (lf 58827831877675) (lf 58827831877675)) (lf 125908377182403) (lf 15504007331) (lf 3227913))) (node (node (node (lf 1433745) (lf 3424599) (lf 1433745) (lf 1433745)) (lf 8855301943827363070096) (lf 15906513101) (lf 131407411962027)) (node (node (lf 10537361557) (lf 1106053) (lf 10537361557) (lf 10537361557)) (lf 103916399583387) (lf 121510599237781) (lf 140203773485231)) (node (node (lf 8412490009117514285188) (lf 14630920282) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11806208975238779568160) (lf 6510338139) (lf 745531)) (node (node (lf 1053944579064422562) (lf 139650862661696) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6912794691) (lf 130307766132901) (lf 3473689))) (node (node (node (lf 1450129) (lf 3375461) (lf 1450129) (lf 1450129)) (lf 1387141674136010772) (lf 16040730831) (lf 68727060930661)) (node (node (lf 999903581619609754) (lf 14228168788) (lf 999903581619609754) (lf 999903581619609754)) (lf 35738221977645) (lf 136354476007636) (lf 132507192107217)) (node (node (lf 11745419427) (lf 98967321215016) (lf 11745419427) (lf 11745419427)) (lf 9445602264933595480224) (lf 1008928926708908190) (lf 1153061708313116862)) (node (node (lf 12684992677) (lf 131955623329876) (lf 12684992677) (lf 12684992677)) (lf 114912455614661) (lf 131407277777123) (lf 3391789)))) (node (node (node (node (lf 303109) (lf 3506497) (lf 303109) (lf 303109)) (node (lf 16040452263) (lf 128658162139236) (lf 16040452263) (lf 16040452263)) (lf 12175328519692063703115) (lf 136904835915945)) (node (node (lf 954862087519248516) (lf 3408241) (lf 954862087519248516) (lf 954862087519248516)) (lf 4362543157) (lf 132506252353743) (lf 1067481769849749676)) (node (node (lf 11476983971) (lf 1187975) (lf 11476983971) (lf 11476983971)) (lf 864795044384964764) (lf 1810525) (lf 1859763)) (node (node (lf 101716168319113) (lf 126455917625396) (lf 101716168319113) (lf 101716168319113)) (lf 55530505150531) (lf 9445746397716005191888) (lf 3219847))) (node (node (node (lf 1286289) (lf 3178833) (lf 1286289) (lf 1286289)) (node (lf 132503030849709) (lf 139654083887216) (lf 132503030849709) (lf 132503030849709)) (lf 5436448837) (lf 9150666052579047833768)) (node (node (lf 120409073901723) (lf 3375485) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184565) (lf 1744981) (lf 140203907735787)) (node (node (lf 88255274378863047984037892) (lf 11275477032) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12819325087) (lf 123709890977997) (lf 140754200232120)) (node (node (lf 129204361732267) (lf 12483264570) (lf 129204361732267) (lf 129204361732267)) (lf 125908377247941) (lf 1876069) (lf 3244301))) (node (node (node (lf 1695879) (lf 3391835) (lf 1695879) (lf 1695879)) (lf 12148170899) (lf 8707854109071898132676) (lf 1071986469458690218)) (node (node (lf 12684894365) (lf 1187973) (lf 12684894365) (lf 12684894365)) (lf 102816351084699) (lf 8117540287063797563540) (lf 9372026984762366017710)) (node (node (lf 1368103) (lf 15302008932) (lf 1368103) (lf 1368103)) (lf 106115691421857) (lf 6376087631) (lf 68726792364093)) (node (node (lf 7315267629) (lf 125357748158536) (lf 7315267629) (lf 7315267629)) (lf 127007083520195) (lf 1062977070778040484) (lf 3359011))) (node (node (node (lf 14161191059) (lf 3506533) (lf 14161191059) (lf 14161191059)) (lf 103915996881045) (lf 14966972615) (lf 68727060930605)) (node (node (lf 6510092321) (lf 15033475168) (lf 6510092321) (lf 6510092321)) (lf 68723839311901) (lf 12765570287955624935450) (lf 141303419363537)) (node (node (lf 8486285992611741450374) (lf 119858042454056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 4765294659) (lf 1843297) (lf 141304358969537)) (node (node (lf 1433647) (lf 123159932829786) (lf 1433647) (lf 1433647)) (lf 114912455614601) (lf 131407277777063) (lf 3375413))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ac3eb87ab106a1fbc010801f0e7e2e1c15d88f111c22b9c1f8818b031e089c1e98000974f1c7c32f4ba581821472584cb0911f92e8e1908b5497432124461886a973f0ad43a04b9d81820ba25cdc69500a11fce3d787f28fdb22cc3f64b998042007c2e34b97877a17725cac32b05c52d0619b8b4095ef2bdc4454b9394a2212a5c8c6ab0bd52e3e1e985f095db008400d8b510c6a2bb44824b8d8d5617b25c5c32b16b12e260ba8606955309845544b878042007c00d873f0e760aec15c862f0c522384476890d120208cc0c785c716e21faa5c2c6d90ee12e0e10e806697031ea44364b7f8c2e1cea5bec2b50e7d2dee5ba881896f3057c5754b77857e1cfa5bac8c310012dce4188b71918621e23ecc8730fb12dbe317873a96db1ca45b5c7a911612da645888b310352d9e31a8b1a96cb096c17147dd917a1f725b1c021003e006c5a1873f11ea13c40c588f111c20fc41e98b5112092d8633b85c496bf0984149836b05c52d763a5874511d20d0448c4b0585662c144704b5b85762d66130829296af1cac45a8ab50bd92d5612c82b505252d4e3d587ee96a3187c5a7c2c30e792d363628772969722bc5a4c8c311812d1e1598292968b1e2c39d4b43804200742634b4184b20ac41494af395e60a5a582c01f00362c140c54b3f849a0dea59ac4b316692cf655b827096771e9c59cc8af0e552cde219851c966b14f428b4b3396622392404c7af10112cc639688af165f230c4008274965b0964159829496571eb44274b29898e2c9e43e88a510992c963bf88d89647213c590c873100d2c7e4188b1d9186212258dc2c10e812c662e38b17953e2012466c8cf11992c562f58b1395c622b2588c021003e2c3e2e38b0d95721cb2585c8b111662282584c77d11b324643a2891482d30994131801680032364000805302d21f2c3f3c8ab0fcd2c1e15c873c960b1fbc3d58afa96070ae439f4b01877a106257fc8370fe12bf6308873a95f722d43964af9916e2bde1f888378f5a20da57ac4f10e752bce19b891895e30f64275846f0bd52bbe15f87890e792bb647883d307e1157e2af83d909d52ade3968ab710012b9e010801b15cd2bae12c82b505292ba63c3873a95cf0fc423183f495cb0bd41384ae3919e220a570c3a70b8d2b7e073854f089e11743314add8626014256dc5e10bbe116c34b805095b317842ef845b07812b462408ad095af1b6c240806695ab07343324ad38d7a1992568c22100cd2b3e3bd8770959b16dc00b4acb8866073400b4ac988a207bc0284ac782be04a2562c1c705d12b0e3528a109583114428d4abf8e420b5428b4a7d94fa2af6509874714312aee2d88722957321e455bc8c3115d2ad6452888894ab29540014ab3810e131254ec12b0bc529fe25b872294fb286453e8a7f039607340e2895b125e23fc3a28749143627fc219843108562a3400b806700a22a740608269068a2ac607382e2955f0b8c07a8516953b29f453f81cb039a256c49788ff0e8a1d2450d89ff08662a7400b8aad8182145a555c32f05c52aa61a082e2953f1eac43e4a97874e130a542ca9710a529f647f892f14fe073453e8a8d150929be0998a6e94fb2a1c54f8a7f039607144ad892f11fe28643a489ff017e030405c8a9d14fa29cc0288515154f117432e4aa186821dda54fca9f154214744ff874f14362a961a08778953f24bc4ad8a9f154214744ff874f143629f41a28aa2954329fc0e58aa113fe1d3c50d8341153e2a8e13082e29543256c4978a9d150d2a7e53f81cb039a256c49788ff05ae2a0450d8a190e9227fc546851d153b15cc2b880669537195c3b94a998b661c8a3cec79d00052a5e3d88846952b02341394a93915a1ec44418a918bda2a3e0af829894df000c09d8a6e951b12ec25c801694ff2a1c5478a7f151a1c7c174871d12b624bc1a2834300ce28643a489ff0ae21472547ca7f151a1c7c174895b125e2a0450d83450686019c2188a84951b24bc4ad8a8114362a3c53e866514fe23fc5468a190e9227fc218806706862a241744a8f9502286c53f892f11fe0d14174872104ce09a400b8a8d14321d244ff85730a392a362198a849513099c134801694ff256c49788ff1512036454280bf018229cc53f8a8b8cbe19940fd845100a12a2654480c104d227fc170874f0682286a544c95b125e23fc5398a8d017e2a3c00b826705c22a2433284311432019c3a28a8a951b23fc49789ff0e9e286c546801704ce297a546ca9111fe24bc539826105c22a245468664952327fc3a78a1b068a29aa547c95b125e02fc219866514ff28643a28a7e951b256c4978433085e27fc033874f15170d0c50d4a8981e2256c497822100ce1b54543ca8114352a164ff8a838e922862540c745143129fe50d8a7d8dae1b5403347c98f9229ee01e87bd8f3e1ef253cca1114ef1a942f647998f361e640014a758b7210cc3314a738b7216ec00b4a71800629be01e879911761eea536c0530926299653287c694d709841704a6989d6299e42987b1115a1c9a532c8bb107d298e3d883d314c3220c2f54a5f86820b8252ec4310ae2145252dc25b06120b8a526c71f149929661ee8a57885a0e5a52ac0530f3a22f43e44a538f92014a528c7a91189293e1c583870cb929360ba86089497050c1424a49855a1caa523c02500f6035c061805500a1) (q (ReplayFast.packedGroup 6 0x17f41cb455184c2132c02c8043008200fc2a8831f0f061e142a9854f096631ca2a8c7a70f02132c02c8043007e1de440085511792010c01f855112e2247c46f8a8d0a120ba40e68ca6900320044b84ca58cee170a639c77917931c8c54d8013018214741748659086d2a6e02c8057123e237c5668a730dc11e9e184897109961de45aa8ca90f2d132e65287a712da2a6c265876d16a9132e54d82590f4e25b415a8bc9194a31cc02c805700aa010401f8b7d09de135c265857705060a14282831b0e460d043b9811d05d2317e32b81d095372f2465280550086010401f831f18be251c5548261068214140628c4f0a9e00442c7805700821c8c1708a9b03a132d633b895e996732b42c44bc9994a1e9c4b688b18efe01dc03a833705720de23d3cca51966252c5a087a712e231cc400c53d0f531d244ab47a7994a147c39388af0f4e2f2445887a910da20042aa805900aa256c2bb85890a0a25c44a1874b128e2aa417580a104e52f264a18cb31296329403b807500b20154020803f05362f242c7876d0aee0dc42828b5f063932ce652851f12e215543a489570ad2316c4ad4cb18e96251a657c3410ee532b646c88689957259c35f871699531afc653c74712cd3296639805900aa15ec29e857c917f2b8c45f4ca3919e2272650cb4910d5327e3a082b90f29326664c8358993b0c843b94c9b879630fa3d6c7ad10e132661908c978d461dca64ac095050d324e6358722992304e42e24c8f87321042646c6170e31322e02b8041002a16e4332872304c2073a644c263039d321e33385c2990b31fc641cb810e4d3206046827498ff12442c348879166221a63ec13904e22c5c5704c7b811a2cea63cc5b30cb931ce6398c7792ea31d63a2897098e7010c01f85530ad215423d8c49109d6214c3d888690b0d1eb660f87ad114d31c602088df02360552637c259128531b631484f498d7004400985bc98d321243d3886b0b112a161e983a709d62a142614c6780f201cc02c891f0086237c1f583c708252b3648f88df0b6a2b32632c25918c716ac3914c61928e317e3a5897098bb2d044a14c5b855a316607f872b0b122e065c088b098af08cc0c64c5581fe1622629c8d911592cee2628b3b10913146396896c989f015401f8083018931364a18c4b84b21c8a624c2330ddd311e2b485a4988b12442ab8586988704743914c418a5a25c261fc6a30bd530f603b807305762eea61dc5550d461dc261cc2bb05291f1e160873c8f371e6c3e38052986f2c942e24c3580ee01cc14d8bba986705ec5754c3182f61832617c17b0c1130b639588af0f4e21e42e24bed97da259a410c4370a391ebe3d7882098571ea443d85c498530ad44a14c27857624fa528ca5110f5309615a8c109847256c610c4910dd9307e24886f297cb01dc0398be4983b1ac42f64c1b85620dea60cc2af0e61305e0c18354982b0e942e14c1387360f341f84c1184b20a02607c08717fd30362ff82989817147c604c39909c9301e296895a980b097412f8016980719cc1d485c2980300fc46f82810512097c04d4bff84b20a125fec8db00d2022c5384bfb85d60a025fcc341128d2fde33485c297eb03f43e4c7c900a52fce03c807700860104362869f0e292fc60f081db06b52fbe1e984910dda2274530c8cf14c12fae5f5896697db1d344ba4beb8e8e25c25f4c2c103612f2603b807505422f244a54be7811209ca3f2c08d098d1e7e0b387e50f3b1e7c3ce4be5857606c25f1c15f0bd92f861a0829897bf0a84176827097bb0c8414c47bb8f7600f25e7c3370ee515662aa8559179d2f6e198837697b302342624bd78c422f56157893e97a70e9c2e14bd1854e1caa5e7c51512ad2f3659485c297970f4c2754bc5978a21225e4c33706f1298e53188ac978f23045e2c7a7178722bc3934bc1874e170c59384c2977f2c5c2e24319870e11341e343178632012c18b4bbd8966145a5ddc175035d2ee622b84530bb92ede36481790c0d2ed615b8290976711641e04bb188b20f1a5d7c6c90e312eb6020804300f21a7c38d4bab8b5617825d4c2a3006602aa5c3c3370ee92d8e1f0860496bb18643034b3f8e5a2bdc5a14b3385421cb2592cab90e4d2c265b58726906b229441a4b058aae162257bcb1d115d2bce0af860695db2bdc2f54ae78f62214c27549118d7e2b3a476cb1704f1215e459885691b3233c42948658466063a3f7cae310ed000600089110fde0a9c15688e511da2d0446c47ef8002244400f801d16661fbc43248fd8f9a226440848f187a617aa432c25910c923862d6872290cb0a64149815f16091fae15e8b3e8faf22ec43247d384b60c2414047d1857a09341b847a580a61e943e8400191e22384472800105360a7c15187d711d9000647088e511e2007c00e801b04ea000440088070f4e1eb43e987eb1062213c0558b4311ea13bc47e80ff11da0ae45c58b6311d2057c3a88af291e3007c00e801b164a23b447088e5053e09d440087a70fa602ac07f8b0891c32d543f7cb5d12291f5e4708021003e1cf4576862b106224043d388790b8d1eae248858a86a3220c467882e800300043eb8b7d11ca007c00e801b0e7e1cec15d88e106a2063c3f587a7100209e417d891486a3007c00e8351046609e448688050c461eac480887d1731000600087d7960623b2000c01b003a) (ReplayFast.packedGroup 6 0x1dc129415d804e05720bfc02d02fd0f1e01483c6878700a41e143c980520f220adc02702b5055e013815682b3009c0ac4155804e05526a2c0751a892b2e2268aca863300a418c4d878c561d026c2c0ff053e0d5a6c1c0e70aa63606027831e9aff10c428a4d7d8862198a6bdc4f90b3d35e6218865c9aef120c23a87189aeb10c42d986d10cb935ce21884849ae3057c1e58608916709c4401c8b310052236461888c9adf03541ba4d6d8d22197422685dc9ad703cc1714d698d1a1a3c0284d6783de07426b2c4870b15358e044830304e51f0e01e88670f85358639082e29abf14944f64d5d906a0fca6adcb4910a923f647e80528f7b08d401e87bd0ff52e9e5d382e09ab300f41d587bf105322ac4144d578232056a6aac121023e0b826a9c71f0b5a16c40e882e09aa307ac1704d4f8d9e1de26a6c6a30ef1352e33385e494cb125453280529a9307341704d4782a21f4a6a0c3cb1a81351607580d50211350e58987269a83121c2084d3f8c561cf2651c6ed1107328c4414d3d856e2e2a69dc3bb0bb934e63a289fa99270ba417080d915152e6e18483708d371a5c5cd46998d32013c34d48bb8106324a416c8bb105934de0ba82909a6b16ac1f08608985f16dc6174d3384360742698c55b0b16118c2754d2f86d60d841484d2d81ea0d2a695c4910d4a19ac3764d298e522c4c2f84d27850a0a04071809a95b32b6401485e09a4b115c2544d238c621f1a5b9cb7307e12e0e0168b829a430d046804d1f8d9a0d0c3b94d1d8c46179268dc3490ee9346609c8b171921345e49c80669a1f145c28c8393086d2c5e58b827095970e1c21b4a73941213c44ed47ef8bd61fbc2e148c1804a00a4272484992c631d44ba8cbd12e221a44b684cb0082237c48f80430a3e343c4b486a11a2e14f44a98727115e1d2c3a388c3128e259c42488c114e61b3c262865f0cba1de404382d905ba141c0428aca9a2f25c43a389670e961b3c4a38d158ef21dc419887969a1f258c63a897512e2132c362877917f31d2c5fc4b2789862c9c2e34ce5874e0fbc58f84c299b3142439140a18b1202842624a898ef61cea434c86912d2132c5448970991318bc6724a898e8a25d46548ace90fb057c2f8487984661bca434c971099632244b1886919b2343a434cc8912c621a44a783d3151121a6644896312e221f44348b0119ca18d44af893f0cee2a245a583990b8621e4461889f0dde08cc689c7451a252a264b88c8912c617ac3a2888512ea230c4608cd715112d2e03c807307960f4c5a54d13929634464588974951325c465e887d0966132c46f891f0e8a1d2c3a38975128e259c3ba8a730e462a2416d8b369a1b20bc452c03307e521a6644896310fa13c44a783d3197a14f44ad849112e2132c28f8869114a17ac66cc6ab19b1342e12c8282914b0f4c68848699106233c434882f07e6029c2c6487d92e232244b184cb00f201d401f80430a3e254c2a98d0b0b4e13cc4a783d310fa257c45289691a1a34462f58d0f8d461aac3b889749a1b015c48f8885118621242628087011a250c5758259056a1cf4142862b029605fa452c96307a621f44af807900ee188c38d868b194d21f603c8077074e130c4238849109a233c46188a5110620c443e85eb07e233b4351803312d224fc31887189a171df46824d098a0e1c8a680c261053133c60bd8298980b237c48f8c04991325c45f58c891a0216cc65e84cb007e010c2a984b30e461d144ba86cf19e21812580c4f1160134065f584cb12e23404682484b9166212a683c2df0e4534063be8d02991332f428f86110c2e18744af8969129e25c433b8c8912b614f46804c898c22185c4b8804100861a845f585b3197a015c01f88df123e15fc2a984b319121b3c682c74512e9340e36787709a032f044a94cff964e170a5f9ca8d128d21ee459887a97db2fcc5f647d591661f52678ccf102d20e3428e4cfd8efe1cfa67dc65b0a3920ce459883299131c8c32e865f0866322267cc65b05cd33de32d82e899eb1aac35389630b66259a679c055007e33ba0b4c8df123e05a2678c055007e0984677c265018533b633b8bd299d7237c48f8c050e4533a65c8896299cf03fc2c64ce580f201cc48f8059082e10641d783ea99c703fc1ab4ce1927e18d420b4cdf81fe0d6266ec2a9127d336e308860699b325d466bc55119612c063148b0099ab1cc4669c8ad10a7233c4298bca98a713ac6298730960301e40398b0099a31bc4451c8a51145333e1e9849107dd333612d87229997015c02c85ad0b561b82664c399198f1c9c662caf709852c86311871a909f213c590827299871b3c5f54cc18022005425e47cb8f96014a58ac3d3162a1c9a65fc60f0bb932f64ab8cbb8e9225c2644ca89191132e6458894a996f1a8c362896318e70f4c444c4eb10b2229444485ea97032e043984c35855e30d449f4c5f8b1a21c643988708aa30d042a84a738e3e1c74265851f123e237c3a3896714e616b4060895f0a3a19dc32d876105d60b9a627c013018220825a5c411129d2a3613087228aa315442658043007e2a343c0854f0aa612cc5a58bc98d7e1de25a5ca6b00ae01040e88127024a1c8a54dc6690b892a362a884cb00ae0154020803f0ef2098417082e3151a0314627801118be1c8a546c50901822a6c391480196961d823d3c3b70bba))) (q (ReplayFast.packedGroup 6 0x2cec04587bb073a1e7273ac46d09d539ce2d585ad14221ac45094e718ea22912737ce3117b139b640387d91656201441a808d00660e9c54b8ba90b0a0fd2735c11f039d39a61768e549ccf213c2624185830a17c2732c26304ca22aa731c4310cc93986035806f031d397e102820b0311397639588af163a1e6c3e58a530f7638c43d0839d873a130a72dc3990bc539661d384c89caf1bbc37682291bb939560468d8516f609ca729c5bb0386197a728c52f011e1312727c29f12f539361798e4b811e09ca724c00f001600b2723c0330319388e2f085dd022e388a722c5ad0d26178a721c03307e9390613280849c7f16ac30785de9c7b19e424786ec9c7704e459e4e3996e204e42e44e3788f62b2a71ac6bd0c0938ce308862314221aac50a4e318a5e14ac53d4e2f854a3872716c1190bc538ae343803d112938a64b087c89c4f1e6c4134e258bc21774711c1f902a938865dc84a89c3f08cc1aa4e1d85e204d609a82709c3708cc48b4e1984661bc270bca330922278a573cae71159028643880a09c2b0e640958baa9c27023429084c49c2312243e44e0f8c46177a706c233053a0d52705c611160d382624083e49abb216424880331ab9381e2d586110c0938164f58233183d380e25a83b7072d38062d585dc9bff0c946fec2ed1b0937ee38f82929bf30a943944df78c2e1cf26fac61d0e7537ce038806d0b1537c60b1816114a9255e4ab800f001600344114def875a000e001882a9bdb19d44714deb84c605fa6f4c52b1bcf0ea42614b23811a09d459184c49bcb379415582a112ed37964bd82a5132524a617689288ac337942ae856113fd379650d85571419378e0df86609bc311d423f84169bbf07346494ddd891e122c3e44ddb8806101c38a4dd9812e0c541414dd781e603126eac2af0066063a6e9ca1b0a4a28326e8c0ef0211373e34d8051077e178a6e6c21b043e04a26e5c1790c1937266b4865c9b8f019423d8dc58cca24740e74dc38e961d1c4dc4dc188fe11ec1cb4dbf80b6017c2bb4dbd88fe0faa6ddc7491b731d1c5024db39b6636de51c8671144d36d607980c29b67170c5134db18ce2170a6cfcd9f146619c45104a47801216b449b8a46914b12444524daf89061b94030857a9b5b009c01282848af316ec12e87228aeb15e403185749b57017c02d857a9b531be4380865c9b4f1d2c6d2c7451381368e25a85b90e4536862da860495872b0c5094d9f8cd619dc50f4a47896616b41db843309ca197448e851b0d22291a6cec4e301ca137253fc25f14fd366e02c80550aed24de2658543126d36663a48d978e9626c26cac8230a4a230a6c9c387076624f249ac01104be24d26c8c6070c1a10043204d8f805a0a5a6c6c04d0185355e017802d0c1924f632e891d0d4124ee2f188fb823223ea49cc13915c924de2818545123a014249ac09512670a14141893183ee055a497c4b3086610ac281892d87861372495c4f10c3a1d02494c29d124f04e4138492584c60994439492388660e5a490c4f1123f18a43a0491d8cba07bc332491781fe0aa41ad48fb83d60552471c1370b89005e487801691bf23dc48e48d591de2352467c917119d230e47f88c2917b244c45e48ab923622aa44cc90b113121ce479887290cf239c433485f920e217a42dc90310b520ee471883a904b23ac412482391f6208a033c8df00cd205646f881490172374405402b804600aa3fbc0190fed235e0138d56806f008c01b4039804600e201ac06b0069019e46b8066801f003c033400d801a019a005c00b00cd005e49b8016923b24ac00b48d5924e005a467c93b002d230e4978016917b24e400b48ab927a005a44cc935002d21ce494801690cf248c00b485f9266005a42dc931002d20ee4908016904b249400b4823925a005a40ac91f002d202e48e801680bb017400b405b80b6005a017c02f002d00b60168016805700ac00b47f791aa005a02fc05f002d00f640a803c8007205400147b9902a1ee2029c86700a51f0644c87c08f4722643d147a191561e823f1c8ab0fc51ede45587b68feb22f441d47e1917a1fd23efc8bd0fc1079e46181e68fb7230c42f47cf9186202a08ac8cf02291f3641187da870721cc1c147c590e6216a1c1c8250705079e3fb81e6822b1f7c08a40538f9e014a3e0c7cd00a500f63e2803c8f7f1efc01e47a38f8200f2001c7a300051e863d0800295ab16ec56a47a78b6a1e9a45dc081117531ee1538c7a989f12ec6274d6d8b5a35b2644c4f119112eb603b8bac9b171a944784b5f86822d7a69ac6131a692d3e3158b4e99e3098c6784bb78b6e2eda56bc02f15ad08e6037823895a716cc569423780de08da11ac06f046904f600f813c827f007c09f43ad80420eb21d5c0210755124e0388492892f01c424b449580e2125201ac01b0069355e0f58d569b130afc3e94d47857a351a692c0791a492ece0148bb2987b187c61e4bb180522ec2257c079095d0fae01783ea87cb00bc1f243e7805e0f9a1f4c02f07d10f1601483c4896301e425844a980f212a2256c079095912ae03c84aa8133009404c409d804a027204dc0250135094603b8250849f01dc127425580ee095212bc07704ad041e03a8106821701d40854037805600da086c075021900e60158038821301d40844ad1805e2b421e0c0290781027e012809e84a7) (q (ReplayFast.packedGroup 6 0x178c33382b70046009c7f1887d03513dde15b86271eed3f9635186ab12361e145e74fe39ea208940cc86ef176a1aac19b891a9fc3002400280071f06217c0148023004e17942f081b10cce16b4112890b0d4a1bba7d0c007000a00247f0886705423e827f0cf51004a009c15982849f43002400280071ea200940138fa11f6b0bac1438fb510cd1e7e7ee879f1f5f08247d74fdf91ba00645384fdd822209c27d7c20106a93e860048005000e3ebc00b8fa1119d3e0e01480271f053e8639588af1692002400380051e961d143a58749083a147c3a3891b104a208c44c8fc506823e843bc4faf8012001c0028faf0d163f6e4858fd98e8e233a7ebc463092d3f5607f8c5b0b1a119424a4f758052009c7ba4fa19ea21b5436b8fa100cd3d2e0048007000a1d847d987471e9622642d689029ef315b47bc4fd38f0e2dfa7e8c2331f9f1244378413585ee04d27e6c34305c13f2e35f87969f93072c174413f8f7e1f8c09f4f898db23e227e3c2170cbd3f167a880450012001c002856d0ade15a46eb806710461d4c3ab8899104a3f0e0e5834305d13f060e882e69c970be47254fbf8f021dc27dec72d16d20d5a7ddc61f0e813bf617d8efc9b2b0bec046852d1ccd107647f8009000e001420e8d949d0f156c7434fb984360ba27dbc08d1ccd3ed617d88ce9f6719dc3b04e6d811a39b2407c0450052009402484e31e0612cc2a74307819e0d3446e801903ca0c1c40787c3088e171a7d8c21703a13ebe01480270c4e17927d6c4b309c93eae18387a310193e0e30a8baa883b002400380050a5a3e0c25988de87030e0420e4fa98396019a7d3c2e10cbe0bac33387609f4b1e8c40683049f4715cc28a4fa1817e146432c82e89f3f36b44734ddd91ba006407e8ddc9f3b08541284f9b8aaa1de27ccc2a71df93e5e21f844109853e567c98357019a032c2624f9381a63e4606784c49f1f0b4c0e74f8d8482088a7c5c5690ee93e2636d80669f0f05c419982969e9700a40138f4a9f0b072c32f4f838012001c002851f0a5a230446f4f818ae6019a7bfc2a51ef93dde01180271eed3df609c8c2c9ef703d407982e49ef315bc0334f77849a06c27bac68b0bc53dce36686cb00cd207e41b881e9ee3181c108824e9edf04e45704e6d827239b413a4f6d808e008c013884f835a06c410882528993213c2644f6b87a600cc04688050ffe201c41a88d916561f641f98bcb098a2ea424385550a3e03e47b4c5a50e6616827a8c005000e00247a84c2b827208cc615881b06a93d9e146860698d303fc6348bd89ecb0e9c7b1c139164d3d862ff82969ebf181c306861d07c9328665087609ebb0cc43bf87749eb71d1448d4f599be217c27abc3470ee53d467a888ce9eab15543ba4f538cee005a7a8c2611e9f1d2c4754f4d8c6a1d0273cc3a91cf13d2e33386770bc6240a7a4c47b0a353d1e34182fd0ec13d1609d85c49e871a4c34880509e830134025869e86a7089c1068e5f06a604ac79fc2eb050d3cf61e980330be23cee1a883f29e7318bc20c438f871e11cc1f54a5587ae0f6452a4f3183ee3cc279bc0b90a353cd6046884f098d3cce1c283ea9e63036418f4f2f85c607b41744f2d8dda081e5858728837303ac2d04113840e044c0dc4f2b82a2177a794c13918553c9e391807d04ce00ba792c6a70b863c8e6248f2196e2227a78fc2ff01f60d6a78ec4b31df214f474d8517125e146a78dc0ef020d3c663a58a7d13653c5e4ad800d0016230a71ac5b31c693c5615a82909e1b29ec7864f1391061bba788c6d90ef13c3e2da85b711313c362358a529e1705d415d81ac91670bec14f88b29e131e247444add9bb22b726e2c71f1b893c1e1528e3a9e0b1af43034f03804a00a42734f0189de2c0a65fc3bf197d3bfe12587169dfb023455b4a95853e2a5277dc3fb070a0f0a77cc4b30a7a138254dc13915353bde3c584f316053bd6038806f0de13bce1d38bf69de3398409c895c9ddf3bbc03a8079099616a2777c07500f2169a776c03d10893bae1768e1e9dd313b429e84b31d013b9e6f287289dcb185c3a04ee38bba0e642614cdf8552337a770c67b0ddd3b7e0b085ec9dbb0e1c76dc44d07853b6674d84e48913184c2444ed787a60fba76acb751032245a75fcebf07dd3b4e24784470dd93b460958e5a879b0f342754ecf81fa03442c44ecd810e1392765c5df0bc618a41e04ec985462a52763c4b30ac13b161de84e29d8708bc33f86ee9d8301c46ee4ebf91b220ba734c29f1cd13af613282929d77099413188d49c1b0bb47064eb988e612b275bc9e90922390a75ac3cb072d3ace6da851a9d6313c47404ea19d421452757c68b0bb93ab647d86629d5712ec754c2650e453a9e1318ea58b761c8a751c03307e13a86079851a9d3f162c22085889d3b05f43064e9b81ae01ec04c4e999c62294a5f3c12d04e90bce1798be69d2f1a0c4714e95812603a2671c2ef19c53a4e4a1800b001e00344334d5f8a5a357a244c5ab172d0f3e24483cf07e53a462ad8a5290c3160427545398a721e8c4304ab7956e09ca747c00d10753a36402883507dd3a2e00688bc9d13188c5834e878912162a742c71f0c0d3a0e1de85e49d030ef426e4e7f84e238740968a709cfb0edc26e4e719ce20b1c6d34e7b8ea226a273cc7bb07421e6273bc3a90f910e763cd8a531c62) (ReplayFast.packedGroup 6 0x24002800700ce0ad44338f4b1eb523060028009000e191447f8307117a1c9c45b88b910e21ebc4678009000e001445e883b11de019c6d68f5111ba009401382c501fe10742c6828718b61d2c23282eb0aba245c1ab82270cdf23f419446458012001c00286451046002400380050e92233a322c8c111ee061e024890309fa0024003800510760c1c47780671b5a19bc15a88bd0e4e22bc45a88ad16e22c745a98ab511b22bc421e8f730bda3e84322812f031606240518187098a14dc4674fa18d461adc357891b121e15a47df4e77845a04dc0c441878092240c46e8019045a089c0c38e770b8d3dce21e8009000e001441d816302c2191646e801914a910f602489030012001c002883b0e4e22d455a88ad11b22bc44578b71116e36b446e80191a5217ac0b18df114a60e841c187f50b8610f4322841e8dd7012401480230dd519be0048005000e20ec18380671b5a01244818867058a023459788311ea621cc279866e9ea70f4c1d38ea28cdf36b418388ef0012001c002883b10ce0234597889f1062019c16280491206179c7a98017046619bc24386f30cee233a337c0450052008c004841908221cd41f58dbd00c619ba7a9c02900463ed479c48c18a7a230220ec57f08392cbe024890302722cba375c411082a129c31c43078092240c0048007000a019c15c88bd0562219c6d682b710763df409c8727115e2dc445a8ab516a62dd47d0891b0dd6208c3ab8b3d0e920c1c13a46eb866e01244818009000e001437585730eea233c3c18f528dd70cdc0048007000a20ec7a8829902be3dcc2f681890ee61bac3c1890e81130c0c04482789f8f05fc10f8fc69fc30e6c2e34fdb82be06b27dac0491206121c25388f3074e3b5a7cfc34105253e261908d849f031d6466348eb86420d0473488ea9ef318742094f5584563b027a5c8ff0012001c00282fb083a203c27888f31eaa3d2c3a58747121e209444c877b0d7e32ba7aac0ff1192232c43887af1b0a16242c6832109223d543bd890e8cdb13bc3be873e80cf00240028007119e019c3368f5a9eef233c7bac74910453dce0038f8918193d3e29684c29b5b001c0028009053636b44338f4f053e23ba7a7cf4f000e0014004832b11d63db63a588ce9e9f0a6c0334f0b8d8219726d6cf511b593a2630f8f0a9baf14546bbc4830cb9305e36a85710ef1244e3bc86f90ee9242e2968bd88cdf041c2d34251843a05fa033cf51052501267f082511226011c01480270092243c3bd8e890c461cf45d582bb1fca0d1c1a4824f00ce3dcc6bb8ace809319bc0048005000e094448986e7119e00a401380490bc616b43a3890a981b087c0bf4049982e18446068f51008e01242e5869d0e460a640048007009205fc032821f042e1de46eb8664982f011c0148049004e17942f085ad0d39303615d8d3f0c561dfc7b6466f800a001c00488cf0cdb0d047a742518cde0c84128866d120e009c0148bab0012001c002860f002e3ddc41d8f9f0e6222e43d78fa112360cdc70f88ee8cdf305c01480270cda241c5d58f51181a19ba6eec6cf1235305e33689070b563d44391466f8052009c33689070b56178c5d5860f008e002400380490cde305c0e7869d1f42199448d87791b8e375e286843499433d4414c4c179ea229b60be82988cdf19bc01480270cda241c2d58bab0c263d440238009000e0ba453681d100ca085c1f2860c94db19bc7a882e904a200a4013866d120e16ac2f186671756184c4798009000e001430780170396233c7d0891b0ef215547bc88ff083a328463f466f8cda241c2d58f510e46375c3bc8fe084a319b4483802700522eac30988f30012001c002860f0b56178c7bb883b1f3e1c947a88047004a0bac143886714da226446782fb05ea2354412832b11c20b8417181cb0c9a09443378dd70ef2305c3c74dd7808a00142878dd6982f002400380051eee20ec7cf866d120e009c0148bab0c1e184c4798f51004a0bac14388670b56178c5368899119e0bec46a82f5104a0cac17080470396094433787851fc119be39488b5116e2d4c3ec866e94db011c02486430d3919be1758f5106ee03e401980ab04de2a3c0c5466d8012001c0028f7710763e7c3928f510052009401385e71f0223bc7ba801704661ca445a88b911462ad43d78fb50cce178c2f285ad0c7e242c1f686a50cda19bc37885eb0bda118c0af816314da0bac1438867182e0a62536c8dd06b637745364fb58012001c0028f7710763e7c39488b90f5e22d44518f8111de3dd400b823311ba3ed437783550d561ab435787c11022233c3a583289f6b3e044778009000e00147a88025004e3ed27bac009000e00147ed8f749fcb3d4400387730d9a3f8e0bf8298982f22e43d788af16ea0c843a6891b068223ac1768c1717bd3e067c08fdb8b5a242c0048007000a3f627c0c009000e00147c0890f1eeb3dd47ed4fa78f062f3a7c0c009000e00147bb883b1f3e1ca445a8ab51ea23e8448d833715223e8448d83370012001c0028f7710763e7c39488af16923d4435186a51fca1de444c85ad119e1d2c20e8749104a3e9c41181cb0ae23e027f0cfa112353e7e7a8829b054a3e7a7d0c009000e00147c1c745119d3dde0148009000e00140138f8310be3e8446a82b71eee005c39388b511462ad47f0862d11e60f4c6c588990b5a)))) (q (q (ReplayFast.packedGroup 6 0x2a2a1cfc08d01fe0e7c0558e6f0f6a00d2623c07900ea311a6b2c0e701b60b926a0c09909c9328622d83c29663096404c4b2f8d4a31ca594c3990b852bde226843494df07b47c7491b83e6094a487c0051b55241e06c80c2920707ac0e748ff81ba0dda47ec0e1021123de2328a5291e70a6c14b48ef8466337a475c5b30c19239e002802d15d5237614182870582055a460c7511049208e3a68898901f15742c347e985f61d8220fc3a9074229ba1c1caf107ae107c1c1479d8c8a10f4375879c887b1714471843c8f3b37c4529818903be29ea375c1631cbe17b2322c137087b04bc538441d827209d20c3c13304e9019e19b8049856e0a5a023c4f31be9011657b84c6804f02340c340258c621d0a011c78b1e0100662d986d31f0900263678772800f08cc6248879122e119c2494005887a239c7a88025004e3cfc00280070012233c3228dad00ce10f447382b5117a012448182b310761cc445c87af116a20d44578b49056223bc011890711ba00643a38899008a1bac78f8917083a19dc34085c1008e29ec47988410066390c7eb83f0883b10743a28ddc808f008c48385b300ce10f447382b30562012448180470cce19dc48786bd0c323dc43ce46eb8012001c00288cf00ce10f447382b111de36b415a88bd056620ec39888af16921d1c44c8023120e08cc48786bd0dd610760048007000a1d843a2874b083a246c41288ff06823f143bc46eb8012001c00288cf0092240c02285c10fd21bac46f47e98012001c0028067087a239c15a8f8111791bae01189070012001c0028747113216cc7a8872309663dd2022c023120e00240038005119e019c21e88e7056236b415a88bd0092240c159883b0e6222bc3a388990b6622d45a98b711ea2011c0228025004e17143338677121e1af437582250f3a23cc019818b02be0a1c18d865f059e32823cecdad0012001c0028067087a239c15a88bd0e6222dc43882b111de008c48386190e2a121c25388ff01fe10742c646eb8012001c0028dd5031221cc0af8b5c8c8b36b40048007000a019c21e88e7056a22f40248903056620ec39888af16e204dc46786830b890c061808b3c887b00140048007087a233c0048007000a1d1c44c8047008a09ac1a6831f1ea2002400380050e8a1d243a5891b104620941a08aa914be305c05f8fa8897b186c5c4443d800a002400380491206019c6d688d505720adc45e883b02721cc44578b7504e20024003800511aa233c6d68009000e001403382b9117a012448182b710761cc44578b7102721d6c2e2430782722cc20c3c3a716523dba07dc4f30e75008e02489031b5a0c1c4778007000a002403381870566219c15d88bd0e4e22bc5ba802311ee02341cf88b90f5e22b446c88b5156a2c7446e801915e2131c1d483a104ea04cc7ef82f91f2a03ec1ad879d0406294a1cfc2f7027609e21a9c3d30053155c275402386a623fc0048007000a019c0c382bb117a1c9c45c87af0566219c18388ef119e0bec6c28321073e0024002800700ce061c18388ef01fe0aec45e8727116e21c445a8ab51b5a3d4401480230532057c0cd8d290bda0f2c3518413090e162c2aa855d0ef2246a1cfc067030e0d4c15d84fb101d0d4e0048007000a019c0c382bb117a1c9c45688d9116a2ad44578b750566219c0c0830711de36b446e83531e0613b447983d31a5217ac10588cf05f63f740b387e915e2014a1a9c009000e001429e8f76830f002400380050c8a061c46f84b31eed061e0048005000e019c1a982b510ce1914024890310760c1c4778dad097e023425e8b2f030e20c442a886b110a23fc7a980ff10e63d2c27485550aba17ac48d86a311d61de21a9c6450bce00240038005117a1c9c45688d906a623fc1cf84eb17960f2c375439f86a623fc0048007000a22f4322830711de179c0338f51004a009c162828705d610f407d839f07960f4c375c8730dd613b447b818709790e7e02489030012001c002883b0e4e22d455a88ad11b22bc445c87af115e2dc418388ef1b5a3d4446e80191a52057c0b18a53053237c41908355045a060c53d839f0b8d10f67a88025004e019c18382c5050e0bac0048007000a22f439388b90f5e23bc6d68357064213a45478d2886a719140048007000a22f41a98557104612cc47b84e908790d4e3228009000e001445e8727116a2ad445688d915e222e43d78b53060e019c6d684eb07ae230446f84b3104601244818009000e001445e883b11de3d4446e8025003203fc62d82c50a4e148c6f885ed1cee0d4c3e448c18012001400388bd0e4e22b446c8bcb10e613ac1e5857f116e21c418388ef0052008c25f84f701fe359420846458012001c002883b060e23bc02489030052008c32288ff118212fc47e88bd0e4e22d445688b7106a236443884f701fe3d4c4398f5b09d635042c54f5b801200140038049120620ec46088fd117a1c9c45a88351ea621cc25f864509ee23fc2f38029004615542ae8557123610f41e58411082a18e438586fb0ee123f6460864511fe0024003800511fa14b44674f4b80ce00a401184eb0b160f2c24384110e72104a47ec009000a001c03388c1056a219c0468dad0c8a23fc18388ef10762cbc0248903110a2154578813911ba00646348b2709d20e847ac48c18c8a00240038005060e23bc46f88c1119e) (q (ReplayFast.packedGroup 6 0x185c5f645f98dce16fc434871d0086180c4a1884312e219dc3a2897517f640442fc895309ca2fac04a85bb0b7220522fcc6e7108625c433b874512ea2fec4a7886900ae015402c85f919562f044ad8529188e255a5fdc5bf000e01e4039804309e240745fd8c6798ce0e442094bfb800e13c44a984f312b614b4434871d00ae015402c87390e6618d449f8ce917f615542ab877112ae1b8432a851497f721ac2c480ff1971180e5f585b30c0522fe39b87330361180e4b1860304d616fc00380690082236c2dd85b902b62fec4a783d312e219dc60a8ced16c2170c6488953027604cc1cd893f09de1e8472f895b0f7e057c29983030be222fc3b04c278b76010413585bf02b6199c648893f1e062f925fdc5bf000e13c46338635127e407c64846038b7e001c434804310fe2cac3018acd12a62fec4a784f312b631045ec4bfb808621a400385bf0c062b344a983a710fe2cac3f24acd8e3a13c480884e48c0721fc41b887715c609ac2df8007008200fc5f585b30b76258c0ad8603129e2b34277895b07a612442f883f302be00cc72f893e959b00fc135809e8c0713c404f400790d21c7403c807700e6015c02a804100b2010c003895309ba13841c5808717f625a4807895f0786309c2d985b7159a18744958967012a105c14d8e9302b6180c80381ab127e2a6c09c88ec984f010c38e8869000e254c26e838b201e0f0c4af8bfb12d213840438399184e01e4039805700aa01644b18beb0b76205404a8e93203225d48008cf511a221ec44385c7172204e467050198efe252c4b8829f0cee0bec2e18881101209ca670c3cb19c12fee80c8c26800f309c80d900f12be309c81080070bf2253a469c963108716cc5f545f98bf2256c3be8c768bf332ac4b84007a042010c25f900f203a257c61388690e3e01e4039804107da106420887350c6a17e41e5893f12c6234c4ba877f0efa252c4b8895b0a5a33a440c8885113e17ac43c86a5091e259c2dd8157000e2a7c46387610fd22fea003c93f12be01a446d85c50b8604bc1d087a1087a210c17f800699d31c7c5b88b490b8a32443b0812b17f5234e8008ce9156a234c67a501d87160f1a674c07900e6106420885f9079633a267accf50e9a259c3a8901d128d4086807895f203f19dc4b8501d8b7616e440a871f0e3a015c02a80590ece1d3c1908957018233dc28d45598e3a156280dc96920331dec63b50178182146a80ac8a1110e362a809c5ad194d2fee5fd8942a01f16b45f5500d89220e9c3768f210b85309e6138c7699970f4c3f74c279dde256c39d88690e3a010c61389690c4618bc4af894f202213744a98971185232ae2968bc0985301e403b86670ce232aa613ceef12b61cec434871d0dce25c461385ab199616b431485cd12c61dc44b3894f09ba15546958953114e14b44388c7e984f1cfc614895f201a25c439f829b201e309a808c38b0785403e33b874b0272251c2e2888110122f6c4a582fb04e12f6e03b807517b5403639f8041007e0ad4458831ea01715546395009871632825e7c6a3179d401e02085b70b66015c0e889710e3e0bac17d82f51296251c19582e0a00b14a44a9500384c2368c39184b71029400603c80750aaa15742d0895a9fff157462d4ffd882e3ccc20c4b9b80ee01d45cd43b58d220ed432e8481072d3fee1958ffb01ae296a7fdc2b105052efe09c8bbf12513fe63188ff785761cf276dca4f1db53fd614a825105253fce009809a9fe307343314fe9850a0a040718fe89fdf096c1408fed861e0c440284feb84ba16c414282810bbe1784071845b1fd307ec028489b8f4a226a7f3c3430dae1de27f2c1cb05c2088432f4fdf858200da7ebc30d017203a27e2c03708253efe119872f16161bba7dac45d01ce01427d4c4a709da167a60ac68118293e8619d87749f1f1b6c7bbc3390ee52da65b4872a9eeb129c3c685a89ee7008400f85c8912b181c44a86049ee3186435e8e350c0e22561ef817b005d1a165ba8b4905420bec3f48747167a3e0472581e3083e111c01e88950d093dbe3948ab917ed3d262598f4917793d6e0478f4b174213127a8c48f0a56203a7a5c0fd0a5e16227a1c72105290e3e20c838f0829027603f809c9e7f038c04c4f278d4a268278fc40717653c0e3188041008618ac3504f01850a01fc6934c23910a221c5b888a10b860e9c4a9866d1845397e03b807303561ce40d4482d84621f22180c13b06010f6e1cc872d116e21c43ec88ad11b222d455a8b53115e2dc407f84bf0afe1c94034805700aa236c02c84e509ba021c27d80ab07da397c4ab855709d634c462d8e6f088a149c1d58827105620b43dc83db0f3a00d272fc39909ba13945f5872d010e1c942bf84fb07da22b446c88af16ea12fc46d8e5f0aaa316c2228e6f0756209c3cc810f030e250c04a82591b462052737c37f09d5397e5de851509ca2fac74d807b086615e440a4e4980ae015402c84b309d6155c4ab4add85d60d6a002c00515b9377e0028f429bbb00147934dcf800a39226e4c0051b9d36fe0028dde80bb001402e4dad800a36fa6d5c0051b9124de002893680b7001402d4d8f800a363a02fc00500bd00b6002802c805f00140174d57800a355a34dc0050d35324e0028c929ad300146b44d27800a349a564c00515912b6e0028ada80a300140284a8b800a) (ReplayFast.packedGroup 6 0x2cb649f815f18ea25d4596894b176b0cdc5da4b2d80b2015c02a893f165a3a4c63a89752092057c39888b90f5e0a6465d895b06420d046fe8946965b057c596504985360abc15682a7127e252c4a1833704b234da822c15f17af41144b68bd71976256c0038c7512ea2d744b4904512da1cac45c87af208e0f7c0b4829906420d0419b8947129637f407f8359128608cc596893ea08f001c63a897519861832822c00718ea25d45ae89691976256c4588c3d0c3a252c49f86070c1208cc35186cf07be259c0b486690dde22a43d78bdd97ba337a821c6690ddd41063348c3696bb1b145ae503f80ee01d415b832b06e12e6e1588b9aa07b04ac61b503b85620a2281cc4e709c212d41e1492d802612dc496503780660aa407f82330922162c436886f0fda20cc451818f1c86170460f50358b1214848108956a0672dd413c503183be07941ad502f8892110c2c6502d853e3652815c2e9023e0a62814c4b312ad409e12c8f14a04b0aac39450239ce2251a810d01b0e45407e17582ef1a92251a80dc4bb09722052809c00720252f5e5eb8c34997725c465d8cb0a03303341ab501382d21c8a65dd01312e2015402b80591976254c2598ce0a0270984809501580b2010c25984b7096a10d456a8814a027001c3914d93876e364a807c6e50cbd2e6e1958b9aa0171ebc1ad50078a6a0e8c261482d845620b2802c67f04621bba6f5c2931bd60a5a646c07900ee1b1464650018c221cf2674c34116a92fe62aa8bf8997731d44ba8cbb12e233a45fccbf90ee933a663a897519d225c27cfc4b90e453d4e1598f9e9e070adc69b4e7588de39d2556c4bb15593bf662584bb0972026c40a814b050d32ee4b8805700aa016465d89570e8a1d2c3a38975128e259c2b487850efa252c4b682ad14923bf445a8943156a096c1a087790d461b3c548896290cb00cc154886499e7001c28b872304b633ca777c12b03153bb60408cf304ce205267cc09b050d33d6232846f0dd9335e219851499a708cc1ad4cbd872610d425d8814800f001c4b84cb787220faa654c1df06a9309e14c819b0525301e3938bed9572171a301cd431b1516162c2835a89971c9c4b64007984e001c4b68603197a132c28f871f0e8a1c9c4ba88af16922fb460387610e961d1c175894712ce15442dc8771102a195c653c0c105cd301e301867712d2335c6144bc5978a13125fdc3a7129d2fb62dd8ca68c072fac2dc85bb102a180c02b805500b21d244ab8cb10e3a2ab2566c3031679180e3018d048d3f1c7c15b82928c0701040218603196e258c6698ca9129e33d434f85bb0b72193c40a8bed159a1c7403c807300aa016402183eb0aee104428d901d00f613825f6c6030086010465b8cd312c632a44a78cf50d3e16e42dd8815000e25b44af86670aaa1c9c45788ad16e22d2446c85c317da0e6460389531cde13b45fd895a99eb01e403985af0c4a17446de841299a70104021869d0b5a1a8265bc041008616cc2d5869e99531554003896d150b334c39348d389f61372301ca8511a625a43018cf5196e256c65487831296001c4b6855518b532a603c807719521c5a65bc55500f201dc3c08cb70e2d33d63018a8511a625a42aa800712da1c7403c8077180e254c26e8727115a236467a87810e2e1b145e5896299eb001c1f684fa8c072a1446989690c06001c4b6871d00f201dc02b805500b2253c312863312be24fc67a8c0712a6137427284ed17d6256c39385bb0b721afc15788af102a1c5c5b880950f063a4c4a5813907b6171a67ac00712da2a1446989690aaa01e403b8ce912b62fac35f8c5b0e2e1e0c4a54ce980ae015402c856919c31d244ab4cb58196319e7768494988f210424a48d38e3a234c26e8953188e301e02b805500b214b4294895b0ad2255a469c555000e25b4603894f0e4e22b446c8bcb11a5311e003896d178e1d1c4b385ad196a2fb2603cc07184f404c4af4c07800e25b42aa805700aa016433b8727115e22b45b88b4911b22fac2e185bb0b7239bc40a8bed17f6256c2b484ed200a255a5fdc44507da001c4b6871d00d2015c02a88db00b214b429989530756139404a882b1d2600f4153830097db16e42dd88150e3e1c7402b805500b21d843a4874b05d6255c4a380c119f2146a542c38b0732001c4b6871d0086404c4af901d07862a144b486030c66101c49f84e10e4e22bc5b885c30b8e19c409c8967128616ec04a8814959b1e047774a85800e25b41cc88438cee192659285c28c0701e403b87150ed21c6a2fcd0150dd9156680a8d2a800f001c807895e800f001c38f85f912d2180c5f585bb0ab2192439c86311fe9156602c805700aa15640218869000e16fc5668beb0b7616e440a80951d2601ec301896309e2253c1e984ef12b61c743278c270a3621dc4ab88d90051192603c80770e2a1afc63b45598c0617e44b485bf00f201cc0218953203a15644a7862f18cd15665f585f912d21924318893f000e1ccc1d3860312c601e403b85590e2e199c2e1887f106e3d4a2acc5f912d2192400387330c06258c43486a30d7e19544ba89711086256c2ac852d1509210e434807900ea402c2d246498c06258c2fc896900f201dc5f583d310861a8c35f8649111225d438d855d0f0e256a421c07900ee1c5438c86670f0e2f0460389708c0717e44b485bf0b66))) (q (q (ReplayFast.packedGroup 6 0x22c59d41879976256c39388b710e222bc5a48b1d0a5a04bc03488db195617142e18761075207843a584c517b2022c53d87a3108220347ea8304825f25c433b85c307322d840958cbb12b61b9c003807900e604bc0c3879710d20c04391839d127e1e7c26e89531956253c31a84188f3f01dc03988be873b04e46374301997605a44b189710cee2d842e1812f0dce061c3cb886912960e64095805700aa01641808e93192224fc3cf815f17ca0e6439986351696253c2f883a711160e744a943018e4201dc0398301127e0b040d881a9050a1ccc0af807f169617c4693888b073b1f1459643019976256c07f823305520ad43908281050a0bac03f835b1a4e206c267885716962cb20c3c12f12e219dc5b08c7512ea1dfc4b68727115e2d240c387610e960bac4a3903f127e04e45cd8942830f04bc63a89750efe25b44b886770b860e6465d895b00ae015402c851f0a5a14c4292895312ae12cc26e84fb07da061c62e412f98ea25d4097896d06020e745a0894a873b04bc4b68cbb12b625c433b85c318ea25d41ce8bf918b50e761568cbb12b6015c02a80590a3e14b4292895312ae12cc1ed43019976256c4b88727115e2dd45a486770b862d8402b805500b23a4c153830102660e743f48531030e0e6c496439d80b2015c02a8e9312e205a44b18727115e2d245ba82a71ac619dc6488301116a228c2e18c7512ea252c1ce8187088a1d2c3b0894705d62f6a0c3c97102d2258c39388af16ea0a9c6b18301116a2ad433b85c300d2236c01e882b15f6061c2f5837f07552bee4b8816912c61c9c4578b75054e358c46d806906021eec35786ad0f350e7633b8cbb12b601a446d8c150922307c53d8f2d0ff61abc11a412f82d2258c4b886770b860e645b0812b1976001c02b8055007e0164434812f1d26324449f879f02be0aec39e873f0c6a253c27a83d30be2222c3e2839c925b01a446d829f1093358c538412f82d2258c4b886770b862d840958cbb12b634444a580ff109224fc74b812f056a1b9c0b485bf1976256c39e873f0c7613c44a98c0107520e8429682eb17fa13145c98fb2909331d44ba8cbb12b601dc03982c103521cf40af8635129e12441e985f11116308c4388c8c8f3f16fc03b8073007e010c0d58e5f0c6a253c1d38953207224b404c45fd802230121cecb2d09ca026403e87228007000c1d5418782d2258c65d895b0e4e22d455a85ed11461bb4377848b040232ec4ad8727115e2dd40468187163a01a446d85c502760e720b4c79f129e05a457d896d1092188430c893f055e1cac4578b710bfa2f5c5988c3c97af1e7c4a788490c022f5a61eccbb00f201cc61ac4f70821301608b8d26966325a42df804307320f1c18c8bf70712322c4b345fd8bfe17f4823484995f605a43cf894f18ea25d42df8cc310912bee63a897519861e7c4a78afb128630f430e8c7512ea001c30283df180a181c2df8041007e22c40bd8895056a055c499828100fe377418d4afb95f625b4736816912a60a8c09c8cbb12b631045914afb98ea25d45f586cf02d2254c3cf894f0b7e1c9415388490c4224fc09c872b115e2dd464048499976001c03c8073008618141ef84f7078e10620b4cbeb0f3e253c2df85e7109200fc0b48013096a0ebc6d18b3109c905a663a89750d9e1e7c4a7800700b2010c0b48a99096612dc21a88150cca047c5eb479f8f3e2bec4b48c3512da36b44a58e491cdb30f449f4e499976256c07f849100d2236c1548033046640dc0c687f116a61fb43ec8837103a22840558e4307e6245c66f86f30de2033c1d281e5041a3c326d6cc3512da344663a8d10986b32ec4ad8afb12d21c942488c7512ea25c433b8c3512961e5c07f82ad0e6222d445b88a310e21bb4646cc3b0b1530d62df872507da2bec61a864118ea25d403b8073008205d419b82b71e0606a412c826302b530d657d896912e219dc65d895b0922001c61a8731116a228c41a86ed0d4618141e583f300662e2449f4afb98ea25d400386c515f612f449f4c4d97e2171257dcafb18ea25d4646896d0f06252c1568731116a2d4c4578b1d12e21b143cf8033031604e44a18c4d12a61d2c3a3894712ce096c80a8a98989b32ec4ad852d152d2bee63a8975191a25b4362800700f201dc38c861b127e0abc57d860d161a01dc03c8c7512ea1b1438c861b127e1c5c3338cbb02f617145e9813912a6250c12c8e49096612dc25a8dad0ee12bee01982af0f3e0f2c62683f1106a2bea626c3cb074e254c003872d116a22b45a988d903162cb409c8c4c9c932a645f54c8d8ef63232596ccbb1c92256a547c1110b891aee44d86ba8f3f31d44ba8cc3208a253c3cf896d187a24fc0198c7512ea22c44a58cbb12b6057c003860d0c0e0f2c30b896909220fcc41988a112e219dc43c479fa08a253c0af85bf0bce212463a89751976256c003805700aa00fc02c90490f3e2a3c390825902d2099474980991cda254c2728cc3070a1832547cc7512ea2cb44a58337151d2cb63cf8c7512ea412465d895b02be03fc39888af11722dd43d78b2d05320c841a08357128e0bbc4b84b2d80ae015402c825904c23a4c49489468f3f31d44ba904902be16fc03b807300ae015402088db00b224fc596825902d209841318e9306fa251c0ad81a9056e252c176872b115e22e45ba87af0f3d) (ReplayFast.packedGroup 6 0x1c2eb88fb15f62b8c6c58967187e197a57dccbb12b604bc4af861112c60f4c31189690c5624fc2488d0c90a704bc4af88530c2a183c4b48afb0bae08bc4b38c77025e257c00380570082016402186cf0cbe197447d8119039e096c65e88e087270e4c21a422f845e19ac4b84afb825e257c0038974956714b463d4853825e257c003885312eb203c2f148539976256c57d872507da18fc4b1812f12be05440ca81a10e4e22b45598b6d12ea15744294b6d80b2015c02a8e930542252c03b8075008200fc596c33716962cb2559c96315f6016402b8055025e257c39283ed0c7e05447498727115e2dd40d0819502562acc4ba8b4b128e2b944b84b4b84c20d041484afb901e04bc4af862712c6001c02b805500b22f54559897515f63a4c39688af16ea178c0958c7111f625c4572894714be2cc61758b3c95f7258c65d895b025e257c313880f17aa001c02b805500b2178c0a58afb12ae155c66a4afb800e406c6254ab39976256c2ae8cd49163004404c480f8cce08ba395c6af1d31132e12c8d2700223fd2117c971044f22fc4a98cbb12b614b402b805500b22bec113822f12da2c2446287490ec21d1c3a5895705d6259c4a38d05000e0cc417081cd204108be113812f12be08bc7848968845f132c117894e8997089c39582bf025e257c314873d0efe3412117ccbb12b622fc4a982270a5a1244117886d114231fc40786ed0aaa25d43518b30845f32ec4ad84910e5624b449f8227057e22fc4a98afb0a5a01a446d884b10ae1314803808705060bac3b088c71192228c4388c1f0dda163411782051cea032c3e44227899622c44628b6b18a222c446587af119221c4462884b1976256c4a5872b15f622fc4a9852d025e257c003805700aa0164113814b0e46406c4ab855718a9089e496893f1296254c65d895b00d2236c55982eb01fe245c26284c30b1a1624113822d011610fc53d88f69567254c5598286916332ec4ad872b15f622fc4a9852d007e04bc4af800700ae015402c87490ec2255c1758efc899732ec4ad872b15f622fc4a9852d025e257c003805700aa016414d84cb0e921d844ab82eb0502052c81044cb918a2dac265894b125a3372395c05700aa0164749872b11620a7c4a548b19162016402b80551d260a9c4b6472b8e5625b45a5805900ae015474988bf12a632ec4ad852d109623143f48d12916322c46824b4b80b2015c02a8e93117e254c65d890b12b51cae658805900ae01547498cbb12b62bec45f89530a5a04bc4af805700aa01643a287470e921cac4ba896712ae22bc5a487e90ec2252c175833105c2073480d88e096631dfc3b84b2d863a0dc257dc74b04c2251a496c12f12be18ac03b80731259250e1598280925b05445f441dd83c207740c448bf825e257c02b805500b21d1c3a4874b12ce255c4a384b31093098447047a98c221d023cfc11902ad1546043828887b71a8c2f64187963a130a0b4c16d052104be0b482eb030e25c463a89751976256c0978a9f116a1c9c4b6886910fe21c42df800700ae0154020805900861d1c3a4874b0eba259c4ab894717b6252c07f82fb0b12250c2aa8259122233cc350901b039a3fc428982e682d3061c4b883db025e2a7c46380070ec205a43a58bf287b731d44ba8677185225a2182c2b50e79061e0978a9f118e22d4440880918ea25d42df8cbb12b6015c02a804100b2010c4b8872712da21a43bd877f12d21a844a58677030e3a4c14f82fb0fd234646ca816904e209cc49f89530256021c3cf84e0830f1dfc4a5874b128e001c02b805500b2096439181690e8e1d844b3874912ae406c0e6901f0ed6197a0b4ccbb12b6015c02a80590a5a14948148952825f31d44ba800700ae01040978969030e25c40b483050ef61e0c4b6894b186e199c33889670d7e2bec32f87a912860f6c2bc81ce87b7061c63a897512e205a40978969060a1e0c3bd896d1976256c61b867112ce252c57d8c07055a15441ed47a992960ab44b8837d85f62cf2182c97118ea25d461485c482d325c4097896918ea25d4034805700aa236c02c816912961e0c61483050b860df47498139027604cc49f86310c6625b44a78727054e30541cd88af16ea21221bec97118ea25d40b4894b025e25a43c18cb106122f6a0b4cc7512ea05a40978969030e25c45f58afb1976256c07f800700d2015c02a88db00b222fc39182591d2604e409d8133053e0bec3d48b2d0a3e14c42998a7b0ff608dc40d8803125a0df477685170aaa215c5b6896d079a32244a74b2d85f632ec4ad86bf0fd2232446588710f5e0d5c1908f9b0b112bee65d895b00ae015402c84b31b36255c2ab89110a4a316c4b648bf825e25a463a897517d61afc0c3800700ae010402c80430cce197c32e88bf12862bec21a80151b46096c0e74afb800e12cc2198cea917f04bc4b48c7512ea25c4614877b12da32ec4ad872711721ebc4578b75055a1a0434180ff00d2236c09c82fb1ac6203211bc35706b6080c11b480d86ae0d6c53d82030ff608da3d1c6bf0f060e761988772830f254c097896918ea25d44b881870ef630a4182862f17f6170a182cc7512ea16fc03c80770e321afc5d6418792a632ec4ad852d025e25a463a897500d2236c4b68727115e22dc58e8871030e1a0c3408c290f06252c1808a7b10822a5c7ea4301855a)) (q (ReplayFast.packedGroup 6 0x343651e8745147d3416331865d0436073a679ccc10af133ae1188ee099bb001c006800b001e2092662c65d198a198266ac0070d7e36ac3308773198b16ec661c219039d32fe0728282997b001c1de8e810bba17846ce845d03f2014265dc88b0f8a15745e5402585861e240124cb988f20e3421a4cb1802a10bc0e84c8f800e10ac02885410166145a646c61f0c0d322e36d877899130e9c1f74c778c26181a63ac0b905cd31c614d829498df1abc52a4c618d5e1bba62ec349068e3a4a17ec2fd04620d5262cc8b90f5e22bc5a482ff20321d82628c6cb0ee1310619d83391d2530fe07280848347001c0d18036987b196428e4c2b87ca1812614c1e9049d165e0038597020a35a438b4c2381d6041a602c0bd010930060be860697fb045c7c6815c97f70ae41484bf988660f925f9c3a719952fae227843697d326d409c897897cb147428a80db01852f76025855297b726ec33b89b497ab268c793899e975b357c4f7852913fd2e6e0e382e097272e0c28e851501b611542a94b8388e2112c2564b638632147428a80db08b2154a598c17105212cb6071831e96470aec174811f02fd2c864948b7b1dd529be1a38a6e96031b543b84a6f8dae1dca52fc3d3074e124475f8bca92e3001c006800f0016233a4b6c415082e114c1e3496982722c8a4b3c29d1a31258e10f8055800e01524afc02d0531256e3348f248dbf0aac62c43b58b720ed233ac6751e891b7600380d700a1153636e80650dbd152e2a5804d0a99191614e8c2a8843007c322441f803e107a1dac4210769255e1c58d92920b24147144135853a04d24a9c695197d253e2418dc68f4f12d43d3494b8b663dc247bc07111ed251e2db8dca927f16ec7f848eb8d9e23aa496c2b71f0d240e1308a5e91b716bc7014869842e39aa2e8c5d12011214e0928a6e901f046448142278b663c3a097c41508e6106203cc007001a002c007885e80ef001c006800b001e235203acb6300b101ce1a4829880b3001c005800f001a355a02bc007170501560068dce808714b401fccc50e61001e65d895b007e04bc4af8043129e001c314896d0c4a25a4316893f0466016402b805510a63a4c1a68de50e5222e43d7891705f625c2034c6e31129001e4b882270cce001c4a9803f00b2015c02a88531d2632ec816895a807f31dc01f8cb912d900fe4a5803f127e25c403a805900ae01544298e930e96251c097895f0086253c316807700e60adc81f8069036101d602c805700aa214c1538e92807f00fc4b88075115e2c74434407580b2015c02a88531bf23a4a003c043129e04bc4af8007172d01a60958b30807f31dc01f894b025e257c021894f0c4a25a402c805700aa214c74982a50c261ca44578b75030201a446d833712e2089c5d6867f1ac61d2c33e8967128e1efc130807506d60b840e68fe280eb04bc4af8043129e016402b805510a63a4c152861312c61ca445a8ab511b61dcc3518edf0f4201061eb85ea807f04bc4af8043129e184c0c0894b10a601dc03a8057008200fc03c817f165a04bc4af8043129e18943928e71128e0cac65d807700ea1e3c1bc4079825e257c021894f002a01e44a983bd04c604bc4af8007101e178c08b829480f304bc4af8043129e016402b805510a63a4c15286130e5222bc58e84bf1976016402b805510a63a4c3928043129e01e403983eb09ee323c3f24853925a25b44298bd510a60a6c021894f025e257c03b807302a218b40d8492d825e257c021894f10a60a6c496893f0c521cf4154894b0efe2e6c811485390a6252c5cd8c6090d3089c3338043129e04bc4af80070bba255c1de895290a704bc4af8043129e32ec4ad800710a625b443483bd12e2089c33385dd0bc618b4312814b0e6224fc4b488b904662eb43d789672006251c177891690d325c4113866712a632ec4ad852d10a625b4097895f000e1cb44578b1d12ae130c72d885312da1cc445c87af025e257c021894f0c2618b449f862512d208cc12c8057029605fc65d8bdd12b5214e12c812f12be010c4a78cbb12b621a45808629056a254c07f88bf10a621b4425897112af04bc4af8cbb12b6001c113852d0cce3b8a45fc0110296349a429ccbb12b6001c02b805500b2255c81a404392e2214c4b68043101e2c843bd8d0490a722fc4b8481587a63a8a117c2670e45010e63b880f10a60fb4003805700aa010402c8043045e259c5c9896d10d225c440a83c1002a0e241c387230cc6073c16f851b19c12056407812f12be08bc4b38853076e2f6c25b8be510292f6e097895f10a60edc8094b939976256c4b4880f045e259c5c989630922214c1cc8bda87a30f445294be5802a001c02c8043096610d47f88c6097b71c9c5ebc8b5106a3b5a5c9c85307da001c02b804100b2010c3678a4f0cba197c1e0843509662e4c54c422f845e25a25d6c66b044d2e4e092881504d2073a590c12f12be01e403b8b2096db029c2c54afb89223cb245fc22710a60e647c088bf12a50df6150837c92eb00cc154818e90a7214c097895f000e203c2ee45f989221a942fc4853825e257c003885312da21a4311862b0c2225a449f896307a625d440785e30296255c27583d3197635744ad49579976256c02b805500b215542ab8957203633ca4bac85312da04bc4af800712ea04bc4af862312d218ac308896307a6) (ReplayFast.packedGroup 6 0x30742f983d313c52cbe2aa86290c222cba875ca45146e28645178cbb1b152cbe86f89e9147a28dc5978a2ea1d30d0418c90e7927e439686f90cca1c71d3450f50e18e8a26a286fc74520471d1c51c419b84ce066c2d885d920463d241de82dd1f1a04a2811c3410732408c23d8567127e4372811c19b06820e64129840707f6101430984710862408c86ed0cd217a1c9c4578b1d0e8a430e50d8f4f13f942d62968cc688e324fc2a6848484a717642d8834104ce00541e090b9089a24fc28c854d05ba17fc094419b868200541298f4921b2108c28884710786101c0cd90238b3e16841b3902283370d0412984b31e920b7416890d90a22005421183c30172014421882670732435c31c819b028207f412390b3218642d44d350c3a1861c9a86dc989144228ec7bf89a2a1b30d041cc893f21a3434486650c3915e2dc486150d78b6e1c8a868d0c3153e22d439390c1946a1d345214253868200541cc83c706320f14026804f127e102c1fd90d10e3a43042878483219a099c0328d9f186218e4195816d21ae0b9c08c8252a1af0c7c1678267028643560b68128a1830e641a08319002a0f141e3804f080e102c868871d127e114c1338519216e0b74168854d0c4217fc094812b02ba43042cf85a106ce1e42869c74513f9434649f90cf219a18e4869812b21a2301c86250d380ca05b46cf82528e6314b450742538656094c0d4829b0e6243463a28a268e63170c54f88b50e6243163a28a42a183433486890c9218a131c26180870a5a0a0c14d90c0a1a328846038a3aa19f16dc11750cd948a432e3a68a36a19327f4863c74d13e943164268a9f21871d146d950c1941e284c7b78a16a17f331c85ec747146942ee2e188ef0f5e220285cc5d90b62099c00a83c1089a114c28c848505ba0f9c30081288337050c0cd8f4907720b7405c8eed00a206940fe419b8286099c18c8b630a321c7416e8281033604a285bc51509660f1c1e2845307f6121285aca3d13aa28dc51282a11edd42ce51a90b18e8e2902811c42304ce005400890af0a2e0b7416880b90f2218a431a8723023a408a857c4b3078e18a43c840ed8ad603b42d050ad8172038c17350ab8e8a41a2854c74512e1429e028842b1b55429612d865f0d1a35a463ace0318e90c76026804f0639010e4d48a1b02da263c1528042a14709a41744cd78972335a850c151057a0a22359c1630d6617b2834c00d20d1427e33b8c36830f0e9c0c3509d82120dda84dc4b31e922b2c28d509989ca425e0438ab6a12b1c5c388820f03d2189c12750938e3e0a12103c2ab0466081a848c7f90469081e1038c1ea11f16ac30a8606a11b0aac70f40758b5601d2845c3490ade1de2844ca9b0cd23c8a843c0f304c20ba46b581ed03a1421651e88a514313b3628f8ecca107098c02d5081842e0a6283fc039035141f60b88298a0f70d1c1a4800ea0f3138c6ce8098a0ef05c414b4a4d8c420f7c5264ebf8db23afa83ac4330cb941ce17d8356a0d7419c835507192c61822837cdd106ed41b61098716a0d703d4241822120d3002c00788aaa0cf120c07a82210019419638c871103ea093a3f1c7e30f7d418e2198d04a0c309641598d36a05309641599028a0bf1e5c3ba4b6996d223ba82ec1af035a07c4129505b8daa1de2598c25905662cc282cc051077e137282bc9e90e8e278a82acd270136414e0258156a0a3052c142504f82fa0d1c148504d81ce1392825c7970ee141260a98efd0bc5323e2b58c8ea08f1b0c822c2430e2940fe090811b035540e612f825d115540d63588c72a05305d414a502380ca018c02880c508620c5412a869903f90c56386870103f90c4e18a831300a1407e80f8516a04312cc5de901f8a2a02e480dc42b00a1406615680ff1f79405638e8665123a21a2809c4b90976217a804c2bb006d400e31a84f105761d027f8c2b304b23bf278dc5a91e36167a7f7cf4302da00b27f6c4f10c5e2a227f5c34719153fa60a285e09c13181c70486089fc71b2c0064fdf839200327eac5770ef13f1608f81d300ca37347dac60d0c0e184c1f24f9b8db61dca7c6c17b02da18fa7c3c70b0b453dc6186830b00a101d630980749e231c7436c877908fe1832654c56d1e2107960f28ca89e4f07041704f2585ba330a787c6c10d86002a003c0071f693c360038fde9dfb001c7f44eed800e3fba775c0071fd5001600380049bbf001c6ef4dc9800e37226dfc0071b7d36ae0038daa801b001c006400b800e002a007c007001d1a6e003869a9927001c6494d69800e35a256bc00715ad2b260038ac895b7001c56d4037800e00da01cc00700712b460038ad080a3001c0284a8b800e2a2a771c27104ea171c06784470f7d3b8609d85c503ca09c275fc3e10c153a8e505874f14893a6600380550016003c006802f0c153a3e00385450a860142745c5b70b6a22f273ac1f9050d39b6003800f1d15345e00385710ae6345a735c13514f5397e3b98e5b92c60a62724c00702a23cac2f0845b1fd138a62d185a708aa12aa701c0071fd937e6073831a98cf161c7678c669bbb001c30e8fc49b9f001c0078e8e9b970d0c170821b0ef135ae07a8d6a8a93138427284ed0785151e00385470a9201426e3c5430a3536b66c984bb0972366e4678d958e8a22aa6c9cd111abb2914689c749141934463a2874f1415))))) (q (q (q (ReplayFast.packedGroup 6 0x3634007851b078e1c748cbc04f1a0946561108de319893c4e11986a50cd63c4a8c9caad22be14528c8c00b08f6405a8c7c2611f3d405e25d9016a31b26f43a58a40992b097c64a400584b20ac4002828095db00cc5764af9948627ac4c789a914620f4c5e8803315f120564f18987102a28a28c5c74b136d46268118a44a30f41a43a88cdca30b1b8c02c518385ea3e628c0c44d070e0f02589cb1314ed45fe4de8751148545f604a8093062e07f4028517b812202128bcca390cd628fa8bbc4b922eb12ec8b9c8cf22e31d1c44c516f99ba1d2c4b8516d938627346c589d0a2d712e425d9169919e237c46190b51179459e3a389a0a2cb39c44e05163934e0bb47cc51618f261c5c31b515f95960e1c02f515d97d226428adc2651fe945666658a30a2af1e245815155a266454e27d84e0a2a30fec8a6514f8b22164c38b514d870a0f928a5ca370d6228ba322c2fb0c89452620284530951451e38686330f06056418b81fca28b05640fe514393c645065e58a28a27f002c00b513da1f644ee1a090e4904741a4007800b104536c645e802d1132216c00b829505363dba55cc727157236c289cc5710a2a44de25c84bb00bd3636007800b1b1a0f1a1afc35f0b5144d609581a8a26701ec886513181aa041a897c4b909760172896c06100ca15ea895c9bf134e2754494898ca23b101422983c8a22b0134027831a81db0fec1c283c48087445402180ed224e442288ac04301da449c006821900ae44542d885d9223944a64f48a37145e180c51e512781ea03c45de51258466272a88cc3e5128d367e6cf91191449445688a85bb2235445603080ed09660054008909b018644340269107078503b6021801501da44542d885d92242449400680bf01ea1464565842b039a0f0432f86130c4a1b92892c267043a448e0e38128a2430d0c1a2800ca22b03b40218319222a03d48845119946e19a451e4db3948a36cc87c51158a3202fc884c33d001943e64c7902513ad03b600a801101da1c742e683c706320134759851481db010c88a8405080e0e6488c85d90c524424565911b001a03b40e990f8a23f26f47cc89aea237088410c865ea213442488d80f5001a015c10c911d84c604a288dc5190166003402b821902521c8428a511980860c64889800d044219740e98abaa22f1e3438b5115802a0f141e085b10bb201342269109a212444e07a80f10a314426008800d00ae030c10c851b0e4204a20e9c349068e0032021c04303a644242038063096600447a4910d09c144466d3910aa21f098c87f8097028e0142886c0d7018544260e991090966440a885ce71137d4426031804303a6005400883c3009a030c7a44b8f94622e3c4f55107880e1382695ca25147a2fdc51b4883910634aa882c99f1342362c4ca51038b624406131872283a7010c0e9843121f7370c85fc9bf0eaa28da85bc9bd0eaa28d2022c0450e4d412e29690be96d30cdc82541d3a16e17642d8804300c600540088b6903a643ec765804d018614642b384830cba18a4875c6231b4e43aa87dc043216e2da42d8839921f6159c241865d21b943fe18982b1050143ee031801500220e6428c80c3009a03541e08407080a168487ccc1d21db369c86cc751137d074e13185d90b62019400a8d750c2605ec1e08129009e074a5b4d0b70bb216c40218063002a00441908571033614540618721009a035c06c80d51d960f04143840707f6101431686250b42121436a83371b86290451e8a19131a27546f28b68a16f010c031801500220f1c18c804d009e030c0cd85190906331455dcda721991cc639889f0833715c428c404384ce010c2598abb0086066c00a90b70c5e0f0c027844d08a612cc28a848304ce08bc091832b0c62019412787170e6a0a52865c5c71b62268409c8986a16f42dc23d90d8a1731d1486550b780860d04259851508620e648684db3957236ca7dec7810b3d010e0cd8015008618bc31183c48087066c00a90b70c4a189c1e0804f08a643e48768042983b290c168ca4513fa42d450d4043833642dc87c80150c4a0f04226893f08a6013430786270bb216c4133801106420e6428c90b905ba0b4435186f9025233e419580430b4a03e460e90df219530765218a4513ae26a46f282fb1f79010e0af804321fe2ad460e8b2e8087290c522804313f943e631285710d9642e285bc19b002a0f1c18c83c5009e114c31990fd216e43b62b390eca1eb43d44d450b7802a066c18c90fd07320f1c026804f08a60f1430c863321f61c7449f84070a3242dc16e82d10d461be42cf91010256437c87c510184ce004467c812902be0cac87f8ab50bda2cbe5978a2ea1ff22d486f8a41134e2ccc4ea50fd8ae21b2c85b50fb8a2a159c2b890ed890643b287cca4121ef301c51250f59486263c51390f38272301a876c0650656310e12787930e2d2cbe5088a2d13e62acc4cf42539efe26a20cdc26704a612cc55d82670336094c25990d71e920b4405c82dd06820044876847b0ace24fc87884070c6a0ee4270805118862cba878d0df21d727a48758a3ca1df0b0414050ed8336094c2598f4905a202e416e80150022145421183c300a2101c31a84e1165e051c04c50e9948a157450c4d89947e157450a4b2f80ca07f412a8d890131094e0cd8341002a43a431483c104a6113449f8b2e983b) (q (ReplayFast.packedGroup 6 0x47048cf8a7d0e8a3ffc4ea51c19436290c4eb8a45238226a2836c6270c660f0a40ac81505b221248368366a22703d4889506d8966098483690d18b9a1c8a836c2610c721c8c57cc5b321c920561b3832b0086212422c836709b643442ec8d950c1e0ef42e6853d05b23a3c28f83990f2641b419f8af9102a07146be86630cbe10c478780771e2e3ffc45e4815a1821c9c45a88350e9a2052836c065229241b2868c3670656010c22c83c30c32101416c88491d1e136c29e836707321e4c83691e921a147161338158a1a30cfc13082c521a235f48e251e99d1e096c7018d95025607ac0a382e70182216c60388bca19315c436a8d729b2b096c6ca484980860d9c22c839917622ecc2e686130c4a0b64424854100a243248f3d11b038a479632f866321bb10c437250c98a3e42cc66390c890932ec41cc88490976141c86e911b127e197402f86e4a3c7331c46f48499092439216cc34106cd0b3616c82cd03f9230613288c0a3c3140c32e84830dc93c7e26a8f1e86cf0d9c88851df805606a280ccda7137d0d9e87d83670b9a446c2ec804308b2476c1af90191d9612cc3918349227a45ba8edc5030ede197280cd0fb06ce173402184590a3e0e641af90190a8214f40288bb30c5a476c25d85070cc6070c46f8cc7117947763a589bca3b7446c8ed5019808643ec1af83670b9a477425991df22360c841a483370e4644f41328ebb18ba39b466e90191e2d477e02190fb06be47741b384b30b9a312a1afc4b906bd477687d83670b9a446c021851f07322ecc31691dd0e4212ec283865d0daa0d240e989631cda31c401f88dea3bb446c28f839923b70d2419b8723227a098c1328ebb1b9e39b446f82ab007d4766391857904be016a1afc01308660d7a8ebc54100a147563938a42a3a742cc8e8d0ff0e4e22bc58e91cf8e96130c4fd4edb80ba3b6a4c5c2b5099513264de89a505ea27e44c589a5011a0a8c26451cd998e27ea8e5c0e501ce0a1a8e4c2b317fd441688289a2a38f28dc4f48a2f1b1628f28e1c313214146f6677851ca37745fc73890ff998e26ba720c25921fd102e094805c86cf010c87d836701ea140c8ca840b149e120c007440ba1f6010c1b38503232a03d42058e8f1afa136c29e85050a0239048dac0f50ae245ba720c57b121e44f4042440b88b22ec480e8015129e003a1b3d0fb0086116477d91b3081610141b384b30a7a136c74783af237a46d472091bb0c6a18748e18221235a0d2c6be913d057247161288294a38735cc72991c3230d46ee3c791bb0d4608841a58d7d2352002c6ba84310c72147412382b71a8a0dec0fb81a902be4714393917ea38b22d455a85ed21da28c26bec1c3001a16ec6be51bb9ca6470c8dd51b59d1e14f4259862f238a1b0c36091b5066a461a8dad1b51c833a9c72051c59ae6394c72091b50666461a720c0f11c82016a8dec04321f646cc20284591df646f28e1d11b232a017438f850b010940661769018a3830bec80c51bf85ea0bbc4c951bd86920d1c8dd86d522dd46ee6b9916ea3731e0c77f51b78e9626d28d9c45923660f228dac34b0f2641b6110906ca36712cc76e83c300260d7a8d8c9711a2e46be007800d0016226455c885aa34f07f45758316a27b098c132805e86bf0d7c28e511380c603c4565851ca0d727c46638a22965721fc54f8b2b116a1c9c26189f886cf0c645d8801306be12e428e435f81b603c40614043808644f41af83670b9a446c83583b7224e469c88991911b35469e25991130ede197c16c8722a22712cc5de82db11c141ae89e83670b9a446c1af80432226469c07a919120d60ec46cd506ba34e03d41af913d06ce173488d9113230241aa8d3d113227a0d7c0218cd7155a366a6cace03050d0d9e8898367224e0d7c6ca91a7232244f402191af075e366a8d7d1271dba41ae8d58483215241aa8d3c33d06bd36561b3912706be44f40218cd7155a017402f89711b2a444e1a0835e86cf0d7c89e80430632444c80b8367234e46ac3b7906b0906003c7c151ad8c5e187437251ab8cba198438e82dd0a35469e1108a4f00b90d9e28a85190e3a0b74331435f86be0d9c1db8043224e44f42e6911b234e253c7b6c00b1eda33728d3d11b1afe46967b6882486cf44f41af85cd2236010c1b380f5129e25c407a91989db7002c736800f11be15a476d4367a27a0d7c2e6911b00860e6466b9197080e1014316862923360d9c6bfc4bb1afe002a8cdc0f100b612ec28b43678642237c467805f104a20ec45e8727198e22e429687af1e2e16842cf80f906ce235417782ab06ad465e8c0919707813b6e85a8f1686bf0d7c021913d2336449c259919d234a004c0058f49090644cc8838edaa34b010c89e919b224e469425991a7075e46a66d388cea34f3b7428d80c3009a012c8088d04a34b0d7c021913d2336449c2598a5d12e2010c89e919b224e0d7c2598a5d23331d2c66e4edb9db646641e1519d8966145428b8edd2266441a1afc043227a466c89384b300ca088410c8213223646545278edb0e3e10ac02e8407080a1384899809501262ef402883470af6467431a815903fa45f43c5835ea33b12cc8ce84e0a3472adc4d451a19486467e3a28a40a33b02541098219043a0ccc14a917d03420b128cdc319222646546c691370a2a253c241901d2333013c6624d8d8632) (ReplayFast.packedGroup 6 0x1c846e6912e91ff038c47f5255809602dc02e81cea49b06e42e6924d0e45494e0468044a4a337cc4ac524d84c6492613291a4a4831d2c412523b81c6021291ad181232e48dc0064edb8ae23b6c4675229959636342b88776a23f447c4c847e38fc604f2892d12513052d1e5a38638a42f01644a38d568373010c87d81b90e3a12cc1e38319009e198c6829215823e485a8d4c56b2469461e9148518961f14b4508423b81863f7c2418518837308ec8fc8b0f0ad6482c28b8407080a06e2587cb0f21f608ec92080432492159c8c386370c7247c420391a90e3e41f28d4d1f123f20e6491b831923e246842709215043e46a44798728a42b48dc215922f0cbe06fc90a52378cba086c3315187a1f608ec92092490ace2c3c8fc92372476190420383b9230e16cc369922f0cbe06fc90a84e0a49308ec8fc8515233a0c62920d1f90ad2482c28a8517080e101418c85a101d6467211dc23b222147662828084a35322bc5b890ed23d108ee11d918c964b2c94652423b961e43ec8d4923b0c6e010c8ec83fb080a43249248573073208ec7478503178649044b84bc38dae378a11dcb0f21f646a491d8637080e0fec20290c923b215cc021924907720e64270924d00a22f0c021839916e2329436b823b037e493e0b88222994b002c652524d81261c9c4578b71194a1b5c925d22f00b932964b8800d10b6329400b52498ae62ec41e38319009a146c677920ea48f27ec3f289a6a3b32c3c8ec8399234249048855245829a47223f3c1410251059e3f38166a447018437251d9961e43ec8d4923b0c6e2d8c20283fb008647642a29222a4831c9c4578b712481490e3b0874b17b5490691f874b194a26d291fc74b137548f636b81bf0cbd488e86487790dae488c2dd86550a3a47fc05e805aa4471dd43cb877921921c8c911908384ca420a911c9630091476687d85170a2a46a491d8b0f0c6e101c5b183b909c24674911865523b23a6a91dc6211aea16cc91b8edd0786482c32e8dc7009a1b4c07991fea35343ec58780430732190431c83fb246e46a491cd23b1a9d46a631c85b3247242ec53f91a8a47716cc6ba80090ae61da4475865f042e016291cd10b1ce245fc4da897922ba26445ed85c9054a2c3291bc5b31aea2ec41e38319009e198c7508fdf1a0948d628c85a101d6030a907d07d241d48ce36d81730c1948c63bc8d8d0a291cc66cf8399063214542b490b311fa1c9c4578b711a56170c3984c238f22308c2d250bb84ba435a6c6c47d15951f3e0f6828685971f3c1654b0fa1760e646c6871d0e4212cc25d83c7078a0c6402786330cba198c68286bf02322c3c91882b11a4d48c6026911519f12c3e73889bd136a25e48ae8991054a2c3a917c5bb1fbe197a916c25f010948862dd81c30cc5310e750842b00c248ac5de856b010a4884621522b816602f49108050a45302f414c811f00b536366c69110a44f48944b8521580a2073c049805ca373145490a851aa28f3b7431e86bd18f1363685d86bf1b1a11645d88e8f078610148dc90bb1b1a116477d83c3080a43240218bb11d1e41b48a352258016373c66e8e6d1d26216c8df8f06a28f1afc8a389130ae6140c6f1920ea447145c8ce86dd00f64886729805a8993285c4fc852d0991486e89982869b1b42ec90d86330d7e3e9c8a38d8ca43f3f1c14c521d821603a28a3c25904c6099475d8867119e20ec42d882505de3c1c45e4d8d808642ec48985730d7e1dcc7d3921b080e18cc52e87230b7648746c683b909c20144899851b243e196c8a3521f812a257a6c6c3191b1a4204330521d809a0f1c2708097058a0a4a90dcedd078a482c28d8fa30ad2455290cca2f179627a285dd0bb1575485e3908298a42b03cc8995213a42218f415991c9032a0a5a908c7230bf60a62907c0550531483620384050b3d482e76e83c308b21452904c9bf064a275285dc043073242ec4899201225e481e39081770531481609c89a6a407091438b52018ae215cc8d851ff8016030a8fecd4506ed47ee2b487810b3e47e629e8bb0a3df00440ab50bb808642ec48985730ae247bc8fbc5bd024e003409186cd0ee61c3411151ef87321c8c89e826304ca22f402e805b235e233a89dca2313e21cc466350bb8c321b1476e83c3078a1dcc3bc804d009e371c38685730ae2030c67780110016075411185fb0e450d9e4df8a1913aa37f44d342d985b21aac3538a2885b328ac3588a3280870d9c1bd8042859b159c242404385b20d9c021845923d644ec85d85cd0bb218443158ecb09663a3c16691e6a17744ec021845905b247ac1b383991df60f1c1e184b30a7a3a3c20286350c3a071485d91e70b7647bc8fac43123e70cfc19e91f1a15241a28f7c661044246b42418ba500bd42ee190834306620d148648d7d00163c5c4b880771b9e005c42d8677217547b62598a8c859b0d0c1988255059a1c8a89dd13b06cd471612d91c4a3d7188c31783c2a0d7086410981fc9f830cf41308fc09fff147406d855291fb367c59585c320d521261a18571001d20560e2866285b30d9c16c837b8716463a16cc367008611644248e8f05b22054836837b0b9a18548f390e486f7010c424853d05b2116440a906d0f1e3a3c26d836707323ffc197830b048e43940e281fd034223f41bd51e9944e28fc6528a449fff14f428f832123d2))) (q (ReplayFast.packedGroup 6 0x26ec1e9849107de20bc57190fb252e48dc91086a31b893c563a591c29daf140c3bc8d8d0dae1964746c25503f923760c2831d09661734311862b0e46010c2648c4b0c520e6446e87330e723adc3ba87731d4215c493748dd8966138404388dd135a25e44df89b3136e26ec4c889ab07a6124417d8e8c91bb01f446e8263119d237603e88dd04c6005a46ec07d11ba098c42f4eb78e661ce43ba8773245215cc2b886d7251523768df88dd00fa021c75d8263124a20ec43383d309223a3614e8e8d04e52376131826511850c76021818509920e6476b8bb1078e0f1418c804d009e101c317863511ba1dfc5bb87750ee60c742b98f9d213923768a488dd1d6e26d48ae8b27135d3ade79a874b144a26347b189a691bb44540268cef009e2374027872309763adc0ab81171e2945262649281229246f44f889fb13ee25f44e28997239f19dc5df51bda37a14b458cca25131a27544d38139163224a28dec74b1431452688a804d19de013c8a488dd8e3a46e4143811d11b94526027872309763adc0ab81190cc643ea76bc185008617342ec86230c523b2c5d99181009a33bc3918ed70efe1dd43b985730ae2495c91a86e09daf0e6402181850992188c3148b1f1dae452258fc9ad137e26cc4db89af163e26ea8a4d1cf109a20d43a592989daf061402184c91dae4a02587cb0f13e53b5e0c285d90b9a3b2c02680430c4618ac3148bb3230233bc39184bb1d6e3b5c79a50ff8e720a4a79ac74b13f53b5e26483991dae3cd44c04f8b947a14b450a4b0f961e28ba76bc4c907323cd476b89c89e6b14b494c8831163a491a76bc3991432266c8df8f349d6f013467c9115057e349a677c7210a363a8467744c98efa3e2a0dcc75513e90616888918d008613240c281b90b9a184c5d98ed70c1e14f430a8727116a20d46e18399131a28f475b8a189daf353c3678936830b06148884dd18e9643fa0c2d18d008613240dc91bd23a20ef47478545096617341cc8ed70c4e1c9c0c288b5156a45243518dd12536497e517925d91e227a26e8c24b0f0637441bb51498f063bfc3bb8475229137466e88b86830b061439191c384c6099446741858e4e22d455a883518961d2c4d68979136e26444d583d306fa06141f84ed7808613240dc91bd23a20ef426d8459073218fc258851f24ba470c39388af116a2d2441a8ab5253248fc76b925f05ea49a276bd2970ec21ba43a589ad1dae26da94dc1ed252e1a8c32f8dc2a4bb1e5c1f38727116a20d455a90fb21924a6494d857324b94a6e3bb86a3252d4a665178a3d1432333c4f452978e9626b447889b6a3a30e648c6851f23a146f626481b90bb21734021853d176618b431284590a8201442b492970eea15042b4878521f648f412a81fd03863f1c3bc82990cb21c8484191bca52f15a43ba84590a8201440f68785062e43ec331850718954a5655b88b5106a028c1f852938aaa2f2a948c9b70e9628ba066c0cd06b54a3628c928d01854a3e51b8a131e9e27d2946c4bb0a294a2e02a8296a5130bac943c087050d4a1625d9186a5071d444dd5281937e26cc29689aea4ff13e42d0527d8b26164493dd0950cbd49e63a88745137d49de2b5851901d616926ebc4311bad08f611e81fc88173f7c20552759fbe04a2264c4c9222135de2188d76a32f26a415089d6928709644a14e659e7e138211dd1810782465c32e8663246e0134008823b00c61b92460c7231cca098c46052738862159c28a5271816e0212205c65f12c6102c372526f92c60a5a936ca2913c6385c76b526b8a2e146c2b88acaa4d326b44d98ccf136d499650888f113b9497e4ca899b199e267a8c3c72105320154903802ca2ab26cc3aa8a12a0171de46c685189e6b0a7479a41df8de2077c3764fc592fa386c4e244c983721764021915500c215cc9268fc524ca1c8425984bb0eea1de402d84c90f0a461c20384050c5a0eec2d0825524be03e4080805103fa0a4c175829b24d2290451e898d13aa1c9c119900b117149a68ee872711721ebc3a589791376334c4d55183939a334c4c244c9837217641cc8797230e18b41dd8e4123061324520525f8cb2070c28c80b300a1460e39388af163a39049238727115e2c7492f92691366460c4f752699e9e499e3a589aea30f06e42e680432302461c3314b1f89220f4c7a78b1f07dd49968aa81b90b9a49868418722a4bf265c7a7899a9f8b15cc03080630bb2173456585150e4212cc25d877900b61b8430985ff078204a40278fc4a49b15cc0218912a2ab010c92684b322aa15a4930925ea4c7002c05b923d00a149862598a5d0ef21b5c8b7525f8ad248c2924c6bf0eed2f5e393849117ad4556924924d0966455452e81b9077a1734021872324ba1e5c92f876922a248bc91c863f04ca0adc6c7525f896629743bc8d4f12c6012431f525d80121dd43b986a30dae002c68b800d00f22c544395249a2aa06e42e686bf249a12cc52e922f249139ae7358a52a49349243914d6f81b235ba8aac1b9249a0ef4259915521354936021924d0ad2497439084bb0ef2497c28c8e5b88fa396a92fc0c3009a03541e08407080a168292ed24d0ad2145428b9181080e1014906925b8b421e14898524d80860e6492684bb21f6305c85a86d7245e44ba85ace6d001a3c5c4b890b511bd49664f98bcb13b129e653c8a12a4af) (q (ReplayFast.packedGroup 6 0x2ae602284b309c2025c02188dd0332319404a88c720c21902463c25b07320ee4701805105c22d940e081c5037a02fc45e85c9919e017c8d74199918e011425984e1012a025c46e825b00860e642e48ab9089a14540cc890f0fa300b45f0419991ba011425983990086138404b8095118e172455c844d0a2a371c6a283b9007218f475084531d6e096c0a191c321fa120c0cc87d1050206948b041998c7a0c2413e916103320a5a55cc25b1c06014417081c1038a22f455c885a8b933adc12d85cd0bb20efc6e48e030b913ade12d83991d6e18dc1dc92691c063ef679380509d6f096c2ec83bd077e3bb4701805105360b840e281c1117a21cc46788c310be005c44c84910d4a19ac79648c78086237402288c70966096c90848c78966138446380951d6e3ef476e863d0072482c750856723860174159928aa387096c0a1800d038e05ac12182e104fa06a27dec4b309c23adc04b825b080a0ee47de8e0300a20b8487fc1c521c93ade4638095012e12cc12d86370772380c02882e1038a07046cd85692325231e04a809704b60efc70180510b930b840e281c122e5011646e825b0086011422c8bb11c0617645b282872396030404d4045808a101c1e285d911ba010c75b901704b6172439c8d268b93011420384f884af00340b59122808b23740218eb7202e0e6402283c7078a4474076804d009e172431786350c3a095c5a3893f23860bac1848d9f2016170c54f8b71118e227c87f898d145e28f451b89d5241b1a9462451c384b60b8408c8cf8a1ff1d1c3b08a7d21d714b44fa500b944a36ce3a38a1e99ff02fc2b9900a968f237c42d8017119e230c33b8cff1e9d095e80b825b099245dc6cd893f0a9a0b348f881c705c20c2412b895b82ee088a2e4c8dd00863adc80b85c921fd1cc63a28a248b9301141e28b470c3223744ad83c7009a03b40218eb7202e096c1cc92392166367c39887270e3a44ec45791c321d62dc409585c892b701141e28b47078e013c02688dd00863adc80b825b22ee4934654895b06120b846d9805d03a136ce12d830905c2405c08c90ea92b7188430c83990f2236cc906856724de20ec44c885b002e256c46a526f84b616dc00681c705d2143c391524d91ba010c75b901704b648a649f895e968f23740218eb724522d1c1cc901721ce45a28dfc00d224637341088716968f011402188dd1d6e0e6480b9229168e45a449f90fd249a2cac09591f7237d2cae89d85c7180e2cac4fc8a410a5a285a8dfc00d04b646fa89dd13b144949a645e805d00be48d602d8b24a453011446e911d00863adc80b8b471f7a43fe87f90e4a42b16f48e7c12305312ae644c8ab9119d46fe0bb91229b6736cc5214b4791ba010c022825b168d45de05f856b0a3145ae3c28106808b010c5aa80449daf0b5c0e3900b033646fa71fc747145101162ec85cd11ba010c75b901704b60e6476b8e3f0c260f04026845321d6470c8e7916b04b63adc2e686130782405c2ec804d21d6470c0228a8d04b645dc287921505d101163099189202e17641e0804d08a6173412d83990a2a14648bb80bf216648a491a84850c0204a416b8287010e011469c523584b617fc09482d719f148a62ec85cd22a248a28b5c93f22d623828e7c5d91c7e1e442e688dd202e167c93b856722a2473c9148a8ca247448c0065229a42e495c8c251cfa46e47c28e1c72319521e5c00487730eea3e6c8bb86d9237f15cc0064ca9a02e15a465485191a9e322c05f91bd801a45268b889709daf23740218eb704b63b5c85a90e5202e43fe49f8d9aa16b18941e084531f7a42d2875c25b061233e285ad24d0b9a237480b804307321c8c8b589130ae2143c56290b49f7b15a47de509d8d7e429a76bc8dd0b9a010c75b90171dae3e768728f1f927e017c78ac65d246e1b9276bc8dd00863adc80b8ed70782013422985cd07320f9c78a8f1f1ec742cc39388af116a2c7441a928f0e8e4a6278fd0c9246e24fc02d90b49e2b010c75b863f1a8e15a428c85a1017e041a76bc5d90776380c6ca8b650172026a75bc25b089a0c6470185d905c22d946ca80c10dba07140e0915e963312cc8dc84e094a305f414848ed931e26a48e789d691bb0c74888423b80862d520c2c1850b9a0c7411d48c1896646e484d8acb00c644ca2fbc735052508ee25988c0830b061431486110c4617642e6831d00863b2c5d9823b08a618a48c08bb30b9a0134677872319de188c308854d0c5212ec87583e7059a43fc8d49186863b0614021831d0c22187476e83c3078a013422c84b319de46e439184e10bee294218ec043030a0c7446e8b19080e23b467ec2b919f936d632a8722963312cc76e83c32416013422c8dc70ae615c48dc8db523fe138445d86d714a31ccc3b948ed91ba010c0c28b55073218d44768b19137d23b60c2863500860c7446e8eb716aa23b428f874b136a45744dd8bdb132226ac5b08a510fd123b631a84071d6e2d5425984e1010e1d2c4da897922ba26ec4c889ab16c20bec14e88ec9d6f12cc31791eb0ef6244c76e804d1b8e1dcc2b985710d9a47fa6b7c259056a2ffc391811d126523760c2831d0966010c2e6872311ba1dfc581877f1e3e1ce475b8cef1ade146a46ec185063a12cc2e687230c5218ac31185d9008613241cc8c4b062e23747478ed71e2a26b44df89b3136e) (ReplayFast.packedGroup 6 0x42be80b8d9aa0971afc32e8f9d8a222aa2429c5cd161a17fc11d88dd00863a2c31288531f1a1134288918103323e34288826105d23e740e2805b247601427cecf8d0a220ba40e281cb0cb201448c8830d01c6243c93e84e09f1b146c16b866290a708ec2e68dd711ba1afc2b98f110cbe48bc02e885311c13a2e2ec85cd161a17fc076823b11ba010c1cc863f077a375c7c68f150a223a2c0ccc26703313e362b98f111db6099c7c64f118ae609a40608fc323212c362ff823b11ba010c1cc8aad0a2a145c80f844d086202fc0e28f111f3a41b482582e104ce22f402e88f391e62c32825cabf017e483a586cb0d19493e7678880450bfe237411d901f038a145c05f8515086203b402183990c723e741708ba7238a1bf40fe4f9d955a2afc18581f717da16ec7c6cdbf1b9a00325f6c8bd10ce216c41d8ee702722fb2788c8dd0bfe08ec80f81c5008629ac2ff88dd04762afc470495b849e1c5a2ffd0e50bfe3c4411d88dd008649ac05f8f8d12b618cc76e90fd001a1b340e3816b0486088a4adcf8d11ba08ec2ff8f1101da0114021863d080a3e7493580b904ce0e6490086cd038e0b847de831f047e256a7dec6cd0f06480a7cec23b008648c27c6c8dd047649ac05f85ff04ce3c4407680430c7248c42b8920e8bff08ec46e91931c6e405c44c85ff11ba08ec78891931c6e405c02e839924013e2e28a8517089a02e40284f6384ce3e3459f4f1191ba08ec2e6822f047623748c98ed79c6e405c8b948f3805a23ca75bc0bf05d13a2e6cd8cff84d21c8a595cd75008648e41fd83e481db08ec07688dd06df16cc54640ed84762cac46e80ed0c32482c76e8ea1008a186c80b836f0786013c0ae82671aa21b1c67f4e39980e170c3388b1299ff11fc618c5b718610dbe1cc825681db2cac11d88dd008603b484d80bf01820dbc8678cfe9b9311fc241860c86df0e64918857122a20dbc2db800d0db6485a1b7c05d240103b6595823b11ba01141cc83c7078a0c64076804f0c42405c750851502ba0dbc8724d7b84ce35462db912302f2003267fc8990bff1d34455436f8ae217fc38f836e8bff36c42db91230bfe485a59fc1c102512cae46e823b16071734546447184ce17221b7c72304ce3b6a11dc8dd00861c8425984bb16560c6491484b304760dbc59f8b2b078e013c02283c50c6a05743178407009a03b418c911d09761c8446e80431b3633fc58182e3017e11c2581cb03063d33fe11d80430e6a1c841494b3f847612cc59583c50c6a18bc1e3804f009a0dbc46e804500860e64264815d096612ec390871d167e2d1a595c4b3047612ec39088dd008618a48c092290e3a08ec25985d91d96013c026836f11ba01140218b2b19fe4392238c7210e3a0b8c6aa850f08e2448a67fc6230bb21c8438e8b3f967e1cd43bf831f1aaa2d2a654d29906a2471a59fc7750ee615c46e686e0965712ec390895e86df184430e83c484af22f4433885b21e620ea0cac195044508ee259823b06322374021825706de2cac49f8dac9657010c46e823b04ae0dbc8724b13a40a26321b7c4b3078a101c1e3804f009a447425d87210e3a0e648fd8913213a45a42878ac52401095e1b784b304760f1420380ed0632447425d871d008a237402186391f3a12cc18c84bb0e3a0e6412b893f246e432491a88bc84af12cc1e3804f009a0e6467f917509662c4c12b85710eea42cc6cf8b2b0c9244ea595d16b0b412c4e25987210256235c59582e10ad20c7c3c2859e86df08ec2598045078a188430c8319097623741cc836f21ca24fc45e886710b6233c00b883b0e4e19dc71c88ae957328944c68f7f134d172602e805f00b646121b7c23b008a12cc1e3804f078a18840ae80ed063212ec46e8043073248e4654836f1186237c82588ce89f32cfc47a423b8476101c25984f8847712ec25980450732172411d84b30c2646042ec88dd008624fc1b790e4918f3e2c4fb436f8e421c7467f836f1aaa3c44891436f8e421c7476b82e90252143c2ff87788477176425d8721008608ec1b7895f11ba12cc8c091770782114c027804d07ce1c8438e80450086231c55c831f0f1a35ec2b391be957345dc390871d05c6355428791230b3e1be416648c78966460446e893f22ee0f0422983e70c7e095c16686a321661c9c45a8ab5238e1d1c4f188f114510dbe25d84b3073245a4259823b230223741cc893f1ec64394259823b23021c8485a42578e421c7412b423b8966173446e8043077618941b784bb073245a446390e70e4208ec6df90e4918f1c84463850d0a1e24fc1718ed705d1231e39087751a2a1e5c11d8519017201441858f2686df12ec022839906de172645e88df24a6219a1b7c625077618b420287210bb2173402288dd008617241b785670ad6143c562800c86df101439088dd008616842cf90af06de04147de45c98e4215a42d087750ef203e43c2823b127e146405c805103820b8409482eb02be17245208a2f147a28dc58987268b9342f46f2872911721ebc3a384d99466273c669898684771c846c6851303330734174404591ba010c12d80450332116426d8e8f1c0635446ca4199847601142598199080e237426c85c904b6010c90945c98bb20efc6ca419991ba011425980430732138404b8095033231944638edd1d422ae430d9147151a16dc745805d0b91)))) (q (q (ReplayFast.packedGroup 6 0x12cc077804322760e1c1c5851d21ca092c53a8da903da47f289dd0f301da3a3c22c804307322374022906d1ee2098417182e10182070412b50f381da010c2e683b711ba43cc87290ff9d1e198c2858f8ca1fb092c7b881fca1e743fc7474daf8c2218741e44d078c4618bc1e44cd183da198a60ed23f14792f5e7b882e49607334443740ef81de15cc2b88043183a132407685050a061164581855301ce2f5c80e83c7001e48dc55190fa97af03b422c8c1d01de2c0c2b985710a0614042e685d921a23b2c007923704c243ea581c0ef01da3a3c2b98571008614142818f8d063a003c5e190fa95770edc58188dc81df341c60e80ed08b2010c879913b225a03bc1e3901d0792154c00a861d009647840e88d6521f503be89d80ed0a023a3c87e80ef17ae2aea077d13b01da3a3c87e83af183a36bc30f838b21e6341c2aa804314ea35dc0e281ed03d215ec077914124f228fc50d8a2713d6275c81b898ea2830ddc39a83709b5f44ec0768e8f21fa0ebc6838daf228243c287ec0ed0a0a010c87e514181da140c5278661038a237289dd0f301da140c8fc838b1eea48dc87250f39a0e307407685030a0211642e686110c5243cc6d7865d22760f045eb90faa27703b42828043076e3a3c87ec8dd1f3a3cbc134890ea1e7307430885cd1a0e03b428185671f0f3c548724d07983a03b422c804323d63e1c3bd8d069f0f03b460e862308b218bc80885011f0e43ae54690fa9f0f03b460e862308b218bc1e48e8f23d63e1c53a45ff842e17fa60ec0ed08b243ac879855301ce307428290e5155243ea879cc1d0ad24392875cc1d21f6010c07690b58a0a3a3c7c6c2611e5d3b6e79488c4983b3b6c1c580ed0a060e646bb92371eea003c7c685730a3e30743a2907fa39a29027c6cedb01da140c1c592371aee003c2b98a751d1e3e1e0e291109db703b402188dd1f0e116428083991f1a0f1c868826904ce366c02d8eda9f1b14142808e8f0a7a3e74797826907322c0c7c64f9d84ce07041744f8d80ba48044874f8781da010c46e82610a0a140417490d1038a3a3c5d84f758ace15ac0074f278a5a499276bd16d139d3ace8758a129ccb096c18482bf06e70b8410783729aa3278c4c389a1004e27d2683c5710ae61dcc366800e988701347594bd787162a325cdc4ab24fd2d1e483921a86f73e1c2d040ed81da0dec1c3838b047643ea595c6db1d390dee1bd80ec91e748cc320440b88160c52440c727115a236490c45ff842207f2205d1c505c108f618581bd04790b5e4f18a67228108ee25c8ea11bae48dc00740ed84762374022840b01da2ab428a8b032416220418c4241997623c2076c8dd081608ec16b8e370a360b5405c8ea1202e03b40228ed721ae17fc2b8800d21a21c8c08e812310a609041e383c5009e101c67e831e84830904440c4071cc909061e1863b009e0c7c12082c320fd214e3bd8d1e8bff0b5c872440b85ae08ec46e80430816464c7c582671e4d102e71b90171d42102c2b8917304ce2e6c006440b881638dc857440b84ce0b840938a8c85af03b411d88dd008617fc16b8aad0a2a145c80f8abf017e07dc2058db50ef1102e22691eb086223746cd85bb1aa2102a16bc04311ba43cc16b85550bfe0bac076823b008a0e6442984c916563c4442f801710ce233c5818b4710b619dc2e18877110223644048bcb10e6101c31a84e11076021c09c827690a7010c46e90f3215e214c02188dd21e603b411d847b19ee3b7430e82d30e45214e02188dd21e603b411d85cd0c22375c16988e08bff03b411d88dd008a010c6a485ff10a62ab428a8517203e219c02e805f119e02e40e28ba711e613247ae877511862354399809909c22c3681688de91e71b948d686111db9214e02188dd1a9208ec4798f11005a3e7428d904b10a523ce02188dd1a9242d2429cd070cc517fe02188dd1a920b5e076862311ba18bc76e9017119e017c02e802d04763a848f5804f009a010c7ba40ed8bfe03b411d88dd00860e64586885321e60b5c5eb8c4319ee405c75088bd00ba017c4794c4387323e3422690f321ce3c449344bd790a60b5c02188dd0bfe2c34879839917ae405c9344bd78bfe214c16b804311ba2c3487983990a220b8c134926885af010c46e85ff161a43cc11d8bd7188641b422690170a360b5c33086bf1b35310e5eb804311ba17fc58690f310a603b411d80450c7a101462150f3927e14440cc4c4398861c7c67b901712bd33de38f851119ed310e1cc8f8d089a0c6462186bf1e22197c5f681c5061a0142621cf8d0a22098417481c503961964028830d01c62fb4621919097af17fc11d88dd008635245eb906d009a013c22690171d4200b402e88cf00be3dd67ba904b8e3e0a627bad09d215535261338d4897af03b4429863d080e2c342ff88dd008a010c1cc8bd70d7e3c445f687830ee52f5e1cc90af089a144417182e504d207144878bed00a204147ba4853961a17fc076823b11ba010c1cc85cd0bb2375c42986270c5a412c7c6844d1f1a14440cc8bd721cf3e3428881991bae0b4c17481c500a2038c0428d9a85a709a4169900f80ba403a825d0e71d162f5e2b48f11118622f442f801717ae21ca745cf150a220b8c1348d9a90a717642e68b0d0bfe237402188531d16412c873c267039a3554094504ba09642d685785111545) (q (ReplayFast.packedGroup 6 0x296402f45a38b4a10342d140ed8086189c8728dd101d93bee2aa8a8481db16b45ee8c3d20d23c2c2d68bdd187a41a405f833f0332178c47d80ed02a9374687285ad187a2f7431380431ba239b477d8f0b84b6178c0a58f0a9df716b45ee8c3d1cda178c05f88fb14ea3bec0aa833f03313bee0fb814905ce09a445e4e6d801639b26e8d0e50b5a010c6e885e30296096c77d8f0b91c212e425d805a9df716b461e8bdd2151374687286250c4e010c2d687271ba2178a714cbed203d374647d8db18cbe1a8c6a94daf8e420ba26a9c8b5156a1d1492f4d339aca154a61ec6c31f092fb629f91d697bb10c47854bb38a7a137255dc5431b2923f67978e8e82c304b40b0811491bb10b402f47e7885a003a2ffc04f17b9169e2d785b100ba354a203d1cb19f10dd6699909486a32d94173821903a10c7677f8050830b35541bc40ef83ee0c7a076c1f705c9010e022818501de010c07687750ef21cd47b040eda22201140c280ed08b236bc25986110c3a1f9a0c2c043008a03bc0c28d4f0ef2363436c8c8b01da0c7487d84590732313c1698bb10966147405f914712e10c76021804501de06146a787791b1a1b6464580ed0a3e0e6418e88dd076e474a18ec61308b2313c1698bb30966147486880bf04ce4522169c4b9001e02fc28e4185a22203b4077804305a612cc74781850a163cbc8a0871f06a1061616984b3008a03bc07681851d1e0e6428e80c106ea0c7438f838b0b6616dc6d8437585a612cc02280ed08b2061430c87e685a70614076845901de147c1cc8319203a0f1c25c8b6320fe1504028881521bd061607780ed008617340c284b31d1e0edc46e82d30a1645041a8c1c521fd0b4e0768185008a0edc46e84b30b9a3a3c30780ef0a3a2054060847121a1061602286130b9a03b422c851f07320f048c791ba808b03b422c8045030a0f1c25c80ef00860d4416984c916c50b4e169804501da11640c283c906a218d41e384b9002a004c203911d063203bc0218b630a3a1504061806101d605fc2d38735052d0d4602280ed0a3e0e641a8804301da11640228185078e12e40778b631df60dd42a080510632147480e851f073202fc40a88fd22c21e0400786cd0eed0dd60768459008a06141e384b901de2d8c2a083190a3a004c1e48407223a407428f839905a6030c03180eb0b4e0dd46d48f1486eb2fb486042d381da11640228185078e12e40778b630a82014418c901d0639061655d82d3030a0e1c25c804501de03b422c804306ea13247ff43798bfe05fa1bac0ed08b203bc02285d905a6061425c838707622aec683862b002a004c2e680430a3a036c06180510aa6018c03080eb1e2a05fc0eb8c3d0f1638a439c837503e60de261ec255234d2fb66e8907e95770b4c076804523a10d4683f8dd123b90b4e2ec85cd008a03bc076845900860b4c1a886291d9613248c084b91ffd0fee39085091e5d0d4616985cd008a03bc076845900860e645f683fb080a0ec455d90c906a2154c05c80e71aca0b8c3bc872118790d467f3851f0a82014440a850b1f3a3cbc13483509577147c55d4e8d8f0a2e1a5f6c5cd008a03bc07684590a3e0e648c083c10972147406d8051102a2aee83f874705990b4e2ec85cd008a03b422c82d3231e3b2a169c04501de03b422c851f00860e6416980510172039c6b282e30e42099c134851d22be10cc21881cb06a3016c5f642d3808603b42e6835115760ec416990e497db39b400691e2957701142e6918106390d46077804312260d422a6c09b1b290d4602285cd0c4a4604076845901de0f0425c851d01b6014418ec81521c90b3651a8cc713e906a624f82cc808b03bc076851f00860e6425985451d1e14f4022854d0eea244c3bc87350d462aec5f6831d00260e1c1d7851d0c76030c03180610dc229d401c81e903d606a40af8e8d13d228bc478835125313a368db918b0bda22145b88b490b861d6c9214bed808a03bc07684591576153402187750efe1cd44898e8f09661f9c1d786351f1a030414991c504ce0b5416f805d1d191f9e8088a8c8a9b03bc07687e70a8a12cc2a688dd00260e1c1c5851d0186018c7c3454d81de03b422c8abb1df614f43f38e8f0966010c5f6854d21e2450420283af0182142c05f8d9b090a099c0e091f105c205dc0f9822297db3a3c87981c514e92aee2598aba8fcf011407684590c4618bc80884b321d60114311862f1dba03b422c901117da3a3a022c0ed0a7a3a3c25980ef08b2010c1cc804522761f9c31b83af11ba3d8c8a080c124d2099c0e082e11ee2417a7b1ce8f1ec61c7c2dd8f2f018249a2527c6bf149d458636587770e1612128a3d1af1cd944ee02280ed0a7a03bc22c8043073217341de83b711ba1f9c7b18ca921661c9c45a88350e8e49b453e4f638a7a3a3c0e288150a162f5c82f47e7808601140778912808b03b402180451ec618dc1d788dd21e643920b5c16b0fcd43ce74782d30e3e16ec79780c11b353d8e02280ed0a7a3a3c25980ef00860e642e685d9077a0edc46e82d31ec64504060906d91321d1c65442d3902a071428584311f3a3cbc16982e4808b03b4747804521ca0e2c1c38bed902a4442022d13b01da43cc22c804307322374022906d17da43928a0c51d1f3a3cbc134915e97db3a3c0e290ff0e3e16ec79780c117d944ee076853d1d1e) (ReplayFast.packedGroup 6 0x7140ab86dd050d158e4578b71173222e43d78b1d03ca158c4fd917ba0fe3e543e441e591721ebc4578b7103c941fe4fd83a920fe112622485c29cc30abc192ce61025609641928e4112910c96037806d064a0d62082c4a70f1a04143478efe820b014408285a29ff70c4c12c832b1ff60b84778c1c500a1321e346842b0a7e117a192c06f00da0c84192835b128a0bac1708d4905c607140608bed19ae202a01dc8b5156a22bc5b88b9916a6190c3738be70e8a269c4fd8b13054a3b8c7bf86eb0b8e1ad422383a100752f9e4a082a51de12ece076873091c710ac22f4891896613b45d940458732321c022479f83d61e7a0f2c1e511c511a61d486810b850e0623483808d0f0a94343889111261f0c0478be70f313b8e09c82a50e5222bc5b885c7074222d455a8b751efe3b7c7708ee2a2eb04e41528729115e2dc42e383a11efe111c45a8ab516a61bac8ba86b500770a943cd88910d0e00ec3ce517582720a9439488af16e2171c1d088b5156a2dd47bf8edf026a3b8e3d08ee2a2e714f47d4437b966a13b429e837b22db03ac898516b82963fd2824c04f209145a63a589d4a2c302547d651479466284c70b86ec9db312cc76c4b2f80c615ac68740ed965e291407691418e96270280dc321052d34162d686670cfe19f42f18a7b028a053c064901b1a0944ee28e80db1bbd437686e865ea1ff09642f185b11fe93f1e2eb86911df92bee7e38afb02ee4792868c0db0a393ffe6e88e8f1db1180e4d689b71376180c4dc4f85816e45ea6a9c4b3012e3e12597c0ed21d9125e3d28845092d2bee08f8fc6892f0fc41f9843f092d2b1e2ea804481db03b433385cb0bae3ffc87286911bbe1a4c06480b92276098478a8ac70c5a2bec87f82eb23423b9c45788b511722d245ba88a30f5e2cbc4b98919146229144c789d7135228fc3b088790466423422086ef026a083435687c8965f22d44518745145e26344ea8a3d04661aac3774afb8172147c073854517da0b8c1908afb1dce468257dc8af1692434445688cd0e8a2cbc51e90e90d561d9a563c0b91e2a44ec3338afb234244ec05c8d53146227ac8cb8729116a22b455a88d925262b1a6a9c745145e269c4ea8a3d0d56354c5994afb8172039c2a28b9523422fb457d8727232e354c59786ab1a1944ee05c825b1c06472c87fc2e70ca643fa884d0f321fe194c2188bd71ef60cb48f850ff8a361c8417381cd1b5943ce80f85190e42194c1734ac7a03e14643908dad0ca62b1c5c74afb8e5222bc5a4851f17da2bec868ca4513ae1fa44d44afb8e8a28bc4f48a3d14321aac57d50c185621f4a611cc230a3142562598c4aa03b07bc1704fff81da3f9e34590e49e2b3dc45cac26117293a2e2968a1a9ba33a3c5de4a63922615a43128a630b9e16c42d7871f0e3a37444698e8b1e2a03044af4e8b80963cbc18780c119f137464898fe30a0a0c3c78a49dd93ba27a2531c3410b6216bc38f86250c4e244c2b885731ba21e0c68f877302fe345c03c800b0d4631c43968a6310e537462d7871f1ba2030479782e3063e01340738cd9886e405a4eec9d90a5a27721bac0ed06820dd246ed19115590dd602185e31ffe052c0a9825b19b218940768e8b1c060c2413d83750e16117c46e8fe705d123762898c4a86eb03b446e82e903a20dd4897844b0a35237606080bf11ba347c9454e8b84b60d4417080c10172074446e8051225e01742138e8a9fff010c2f18cd90c4e03b447d901d02aa099c84a8fff0f0603bc05c834105d13ffe0aa88fb0682045c13382e9017202fc07790c1001a15c47ff50c18d9a0914111509584ce010c84a82e70e1602e439180510a26117a46ec8dd227131462b88c509fc70b8c282891299b303b402185e31fc633640a9814b21a24302873c3d313d1434612d8fe783a244bc3914cd98f061e0431388fb1fce055474782671b0633641734fe78c4e23ec7f342db85b610b428e4fff8d961dda7f1c0430bc603b47f1815302963ffc701830908aa0dd4860c34104b60ba42848c4a9fff096c66c83509fc7189c07688fb1ffe40740aa8e8f04ce42540738d8300a20cc422a82e91f7a141405f8fe30eed425613382e705c202e41a183312242014412786cb0933126438b501d8c4e23ec7f380ec9fff189c47d8bed1fcf07dc4814fb191f6197a7c6c33f22113c561748fb10531329e1348ca69d170fa41cb40ed808603b487285ad1f1a407478a8fe7115612ec7ff8d771d16446c07a90689fcf12e47f3501da03a35dc745911b01ea39b27c6c5ad04ce24fc0e68f8d085610c432f814900a21b9405c911b0331407680e84b9097622f280ecfe71ffe22f278ad0e50b5a03b480e8d771d16446c07a90a89d1735dc78a84330a221434281842b0332439c745501da1ca16b407680430e4e22d455a8d0d0e8a28bc35585ed02be407425c84bb1b5a3c7c0e684310a26425280ec5ad1fce3ffc78f88cf085610c413381cd203a04a284ac1990cbe446c372501d8292197c80f80510dca446c6b24fff84d203047b08aad0a3a479c2158c3f00a13f9e21983970cba120478a4f8d927e073409484310cbe087c3724f8784fe02127c2ce8f09c93d8e25c85170a2a02e421380509ec303045568f2f05c614747478bed01ce3c2e22785529ba316c42d7871f12bd35062598e8f1a81168e5f685a294b3))) (q (q (ReplayFast.packedGroup 6 0x263a785c03b148a369c076803b1e16484401d9188a4232ab466b88ab039a099c6a482e701e202e46b491ba9e1729144eb8a27148646243a58f0b1381480e01d8b0914853c2e28f8a45123225cc3738f0b0cce1a3c6b480d301ca27f439388af0d0a30dc4d4812b04b60a1a785d2030dce408478591bb242222ac218913717493c2e05f8f0b1ba2071465382e704ce22aa785c0bf0a3e291448c897313fa1c9c45786851352096c17381cd115612ec042851d01ca3c2a908d1bb20d222ac0e58ca6a40715045f68d692406071481086c10d86329c83488ab017e481613382e6a40707148108e53194e22aa900c21905c5390672081471fe947f60de82e0a3f7003c78b51eb9ad21b0c6f14cff98d633fa8f2c2a12131467e04391c89e6f3b8472587c8917b2f2c439403b8076467a0b4c26302d11ad62d484b30d6a22f43478d6908663a3c79b404982be01228a7c53d096613747d680971ad201445d98249229d248e05f91ba910312cc21991af0172151428d403b924600ec3198745110101c6038806b07a60fca8f1c74513d147867b88be69833010c46944a5894a3062491c923233d3eae3478faa9247248c87251d7861e053412d8280a3a70c3c8e8c14d1285473602f8436a3873a3c6e8851508561b747d651bb8b762f748dd800c834303948e581a1050515460958550a0c700542dc9062a37f235403b91bb8d8648ba491c92321d946be2dc8433072e326c6d551a78966234a8c8c74b136545ee361800ca2eb16e4219891ca1e71d2c4d650d584be01ec14349238aaa03b401d86331246199c34780d30e4e22bc5b887451f0728944f48bd313f53d8605c8bed21e6037c2d2492381da248c3984db1885624fa643c42b01ca0142491c0ed007618cc4918c870aaa034c0e290d50aaa034c12481c5009e12cc8108f83018209a47b08ca70a3a0c2c218879309521c5c19f8f0e990f12cc2aa90210a7a2cd4556901f017214f42598fab0086321c04c8548924736c4491510d91be14b4461510984d20212883cc750856198a810c5b908662f7461e82d298eb096c63a80509b63155401d863320422fb480f871d0e4e36b40e68db0a04315540e28a7520422ab47c190d58b76050483ac26721a940962dd8c3d0019408628f87452041141e38e8507102940864f489fb074e331a643c4a5190d3eae1878249038a05340fe4fa99e96320e2c38a7b08c6294a01dc03b233d2a0605f8f2f1ba11ad62d488bd0b7241d22d4c5bb04ce36fa1bdc2691ec1058e35a83d90bd5037673783aa807703b401d873081a73a3c810403b81da18f4872803b1dc61b9c1bd81630cce1a3c38087031ad23a3c06e844701a626147bf899e81a703b431e84471ce23a3c33386870b52034a343c9911efe25e22d4c0b9061a4422223ce8f0966354c04b910681bb13b42d480dd1df1058e73090e500763ea41bd80ed0c7a3b8c37380d3069a43b43a88745122a25bc4c68ffb134e2c4c1528f7f0e5222bc5b88b750b8e3b8413a8271088e033c7d541059ee20cac64140d38c861d14540891512de26344ea9025116a2ad40b180d3134e2c4c34340d3931a275481288b90f5e22dc43882ab12de24548c88c5b01fe3a7c1ab80d3020940ee12d8e0317cd3ea602180ed112218f2771c68d0856128c1dc854308bd0dee076863d007615541bd8922990709845f34bb3977a335c8b08fad245644321acc3591c06096c1908be686f714f47d4878d06f500ee01d8e6094cb002c6e747658b86107c2e246879efe0aac81288af16e22dd413881350b8e0be42238e2a864b118c2f541038856128c22f403b81da1cc45d9803b02060c946419250864b34e4192810301da439431e90ed0e8a2a0439389d5115e2dc458e80451bd21a1c14d82a5134e3fec1958309009e35240ab87d28d0f22bc5ba8b710c861b9c2cb83091ff6013c346842b0946117c49f851f02ae2cec043903a8b2f24544d38b1319223b842e383a10d0d0c96081803b01da439431e9025115e22dc5b88871008a494469c9025116a2ad40b188af16e22e6445b8871163a0aac1a6864307da1b9c3a28a8122ea269c7a58de9020a1d948c885eb0d1a10ac251845f0a3e161c0f2c46314c9041645688cd0ece079435a87c882070abc87280ed0c7a129c60c81030ad6159c19281050b2d0c766b4831c8b2f43b43a289d512e21e347b886c3048a0cb42cb8376864b1d144b741058dce34e439488af16e22e6432190ed0e8a45d44b889a70396380c12d833d05c1040e076872911721ebc45a8b5321ca18f401d832522f634e439488af16e22e642538c190e8a27540818105134e1a8c7714be785c60b8405c8ef0864b129c60c832517cd45ee69c834d0e5222bc5b88b99094e306432186e722f63a5c8d381e4a2f71ca445688cd069a22d455a8163115e2dc45cc88b90f5e2c742538c190c861b9c3a29175134e46443b386b522f5469e8c89175134d40be45b8871115e2dc407f902f0b1a10fc2e1403b807639863a28a2e98331a340218c86807700ec5d9c745131900ee01d89238e8a43a22b1c5b9124500ee60c80ed0c7a129c5d9855521ca22bc45a88b916e22d4c55a87af008a00ec6438e610e8a058c08189d523220aac2b141038f1a0c4c08286fd0d821b0c4b881031835058e0b186b70bd94646190920904b6380c1708d4905c6) (ReplayFast.packedGroup 6 0x1efc53d882907560dfc8e084eb0be208247484539804204c450d803b147e03b45138a451462468431b83ed0c7203fc39382ad213e22bc45a88ad116e22e40958b71156a23643ec87af008a1d2c4e0853913fa2bc42b2808715763eb22b2c973030202ac01a87b312861e6c175822b06b514e639388af16922c7484f812b0a5a13147d9808705d60acc1444131a34204c439344a7855a275a098c57f0076008451f80ed144e291433b91a10c6e13f44578b71169247a45b08045026226a43a5813b138214e4153886313fa12cc29e84ed09be021c74d8ab705d62e52098c021148a03b4513803b147e22bc5b88b61025618e409882bd06031f4c6d34131804229140768a27146200ec51f88af16e22d8445c87af115a236445a8ab5114615fc33b891912e6468431b83ed13ae1e4425389fd08d22bc415683010aca13ac3eb9005026231ba3ebc7bb14f61e6c42086af09263cb22b2c57f09fa15542b281d917e203e42d143018a6e0c022b2c7bb0fae1592431cf990eba31ea29cc9a9123225cc4eb919705f61fa455b844501a2130429c4049a3ae3a3a010ce61004200ec07691a10c721d144318727147a1aac45a88ad156a23345c6876706420122431d1a10e4e00ec3a28a3d116a2ad42748b908a7700f4431853a910312e425d8fee8e6307340944021807603b48d086370c72008449187311cc20fb40c08745147a24544b789d514321aac44089a705422ccc45788b5115a22dc5b88b7511462ad446687d910e238f477090e90ece0c9c0b1879b0f661eec01a8ecf01fa02aa440c7270e8a28f435588b5115a2ad44668b8d21b2057c85c8a970aaa220254bd1d301a5248e076873101da00ec31c91a10042248c7308d390e4e22bc45a88ad16e22dd44518ab5119a1d1451e8a190d5638f44ea89a7054225bc48a8e4b1dc21eec874876702c60c9c3cd49239cc21d1451e87270d5622d44568ab5119a2e340af90e911031d9c159901a86e716ec094402180761e4407691a10c6e008425387310e8a27544d383731665129e276853d09663be426e8097080a3c6a010c03b01da468431c80210ace15ac73084a70e6234e439388af116a2dc45ba88a3156a2e640b18d0d0e8a1aac77a89d520fe269c4b882a103fe3cda253d1a10e4e22d455a82b31a1a43b43a28b8d12e2057c19e829680433984076873121da129c01d91a11a7200845568727115e22d45b88b7511462ad45cc8d0d21721d143558ef51722335c4ea907f134e0f5c6cd82a1021e3b847258a708043468428f8bed03b21c9c66388af116a00841d483a1163a228c55a84c502c634343a286ab1dea2e344d3808f0f761e640b2879a894f43b4076803b234218e431b8727115e2c7469c84a71102380c18884a1184610ac8724881a1ca2ab412d8cd71b36050c0e68cf9215a0a1a253c25b0a3e14fc5f684c51c06053494342539c4e0eaa01dc2530076248c31989eb14623bec5214253807629141298da686e722bc5b880451121094e076863d07da00ec4c78a45124615545138a43123225cc54b825314360dcc25f84a7135204e41528f7f0e521a0434188af115a2dc446c85c71cde1e365668d58894f289c518825b061235ac3938f0b115e22d45b88ab5008a45842bd847b0906437c4408ad511550dce49180ed0076289c5188a4313fa14b439388af16e201143a38a3906e626a41528ffa86e71c9c45a8ab504b60c246b583730a1e02e40608d69235e46ec455437386122e52129ca97007603b431e8a451246290c2b3856b0f1a129c8348e8b131e289c1b982529d1709143338db70d86445a1b9c5670ad641a4196825b06120ac41b94a9781da18f41f6803b131e29144918555144e28c4521891912e61b9c4eb920321f221b445788b516e22ad40228e97152e286c233cc5b01fe14c4299858b14f6210424a846706492a5e52190f9115e275c52288910ace15ac83486e713fa437c2528e8b1c062a5a745ca2716ea263c52182ab123225cc4d490f50d0a130420e4a9784b612940e582e718ea144405c91ea924700ec5228da7007629144918a9721be2ab49088cd71ee222ac5d2c68d1b612a5e01d8a45124603b454b89fd1d1e150c86f830b0d1e07148108ca721fa2e944558141238a0b9a54bc51f00763a2c4d48a4501da289c52187271ff622bc1528b1d131e18cc54b89ea9ff7289c5218727115e26a40c389eb0c66263c7bf81390eb62cf2785ca310a8a3a3c39388af116a2dc455a80450e8e28e44408d69038a2e941734e8b92460c2401d8a451d1648448114e8b8076248c522874714720c241958ffb172a352422e80c1204222aa55fc157023a04648834923807603b45138a31148a480c4628f0b1b4e291417587471472290c55f80d30d1e07dc0f9830f204226a48cb8e8b155a2ef449188aa9d17290c39488af16ea29143a38a3901a61a3c810804f096614f43c98ab704e2021c09c898f0c662e9428e843109521c5c35186c30caa2d5c834910902be016c59fc267167d2e9628580c1244222aa55fca4505d61d1c51c8a4313fa2e9455f86670e021c0c0fd8d690ec23d847454abf948a1d1c51c8cd7155a22ac0e68abf237602fc909c33f05d12e9652282eb0e8e28e428f80e71ad240849098e03089e24fc6d68ba51155484e4d491970e5222bc58e8b75152e09c44f581390c66)) (q (ReplayFast.packedGroup 6 0x2aee0488bb30fd6008435f8d091576306c06d80e519aa1dca684c5bb0cbe19740928d08983700840488bb30fd6418c8d284bb1576036c0728cd51226140c60d8da899ab418c8d284bb0d7e330c32f8c1b8e3e021255dc0910fd62ecc31e8bed15752ece0488ee7115e2dd43f580210d7e2ecc0ab80b9195e008466a8b951e2215cc2b88de50d7e306c3b682eb19f2072c0078e931b9e249c42d4cf98cbe1c7c1744cd5a3760d140cc4c1b80421afc5ca85710ae63c443b68ba70396003c4b88e9300ee373c42d813906f92ece01086bf17da360c65780210d7e2ecc026842b1b624274330871d0e3e250c7f14bb380422e543b6850317ce1c7c6d44b958042248e1a089128fd7008412886bf1ca6056418b87eb18a21dc43b9857320d623360078f6c8fd7008446685ff04a20c5c35f8e5302b20c540df84470ae215cc4b8800f2449111e66b8913234a466c6bf425180421afc0e2865f0cc20d04084ccf7122502460108091096604246b4868f0a8a025c233844709c23b7428a856909f50426048804302120944233c04b1aa50946319804309660084128804f0856150c0ab87d284a312cc35f80511f56453c4698fab0d7e394c25991d103da29d45458661234a1c7c285809501090426021809100421afc31e8ee311220f1c02582510f061f44189824b0212306a1e3c44700a1094601080910c7a010c39388b710e222d455a8ee30d7e076472981a108ce09443b9877118a2476c2b983c688cf224477183ed09661afc37384e514ba45845d991b90aaa15cc2199251237e233c3fb88c308ce217a128c70b00421afc729804304a2305c4898573126e0f1e28185b917863db2128c63d096600843b6825106be469404a84e304be01cc1a384012192002a0d0c3412075024601080e10121050e005800f0fd5038635f8fa68123008449186bf01c21c0439388ad11b222bc5a48b710d1a1a3c6b487030cce0f1c3198b9503423e0c63d82eb0122005412e81430b760f9c86487730ee215cc02b9274812302443b98771198615cc08580e90a2202dc33285b9234902460488cd50972469266ac091237210cc8d241a18d1e35a438086bf03421dcc3b88c510ae6140c3328fdf19852e5631986bf04b602e481d8c751f860734588c3450ee231442aa884900161fae45e8078878f008449186bf01c21c04346868f0e0618f43f58b11172a00541e3803709ee10446de877098f71d84616c74b25012e5601b84f7172a16e4219866519861dca5cac3c7234a104425d8a5d07d52c4635f851f14de1dcc3b88c5120f60d2458847eb8fd635a255fcabf00a11f4619d85730eed158e25c856281c3008435f87d101c2012c8318b950cbe30b461a801104ba050c1598d26986b4694048804b039e49548d2912f245930b601086bf172a197c5ee87d101c2012c8318043124630b48dd857303a6244a616c0370c7a012c6618c34972b1f44070804b20c61c7438f85bb1f0a4692070c7d101c2010c0108b9500a210ac471870b19a92e5601087d101c21afc7298b950e3a16e463d8a5d234a30b448985731662002a5cac6bf1ca62e5263dc63d006e008435f8e5312461f4407080430e3a16e452e8c35185b30b4637d1a5068e002a61ac02112261dcc6de870b186930b62b9919a972b2f7432f865d247a07b40f58433234a12ec86a800b0ae6145a3e8c0210fa21fae18880b915511f46070802102ae0714187890282af010c35f80510856238c8d5870b0ee5038649180210d7e1f442ff878312b62e5407380e10fd6055c32f865d0a061ddc661833b23752e562ff8abf0aa5256e19887770a0a296a3e8c92300422e544fd895b0c7a1d2c4d7825b0fa2096c02680db01ce06845f38fc317ba308e1a29121001e002c46f4b959246147c010895b0c7a2e546638b99074e46dc5124b99a1e627a20d0c0e70e3e06825cac25b0fa2039c0d047d18bfe147c35f909d0aa61c742dd85b9085619840e587d1068a3c944a1851d18a22c462aa807718b63c5a3e8d09d0b7216ec60b89130ae6002c3e8495b924617fc01086bf0c66256c55d815717ba197c32e85031226074c6614abb8bfe00842a98abb157f10ac66a495b8c6617fc0108abf12b62aec06d80e715512aee3858633006e17fc02180210d7e42742a9871d0b7616e421586611286244c6de8c3482af1c7c2dd81572395256e12d91cb0bfe1afc2a984a31a3e256a54bcdf316223a5c5788c6692871db4792851c92470084466c7810d7e15a43b84863956a228c35785ed04021bba1c1c3830f311f5e0e2813114ea22aa3e9d1b91f591ee605c8f148acb1ee441545399d36138215ec2a7132104c60e28ca681db030402f403b895a1042010c0ed007618e48d080211462289c51f8a450cee04c450d8539057a26a418089fd09660a9c5e88c2d0e9622bc45a88ad025627045b88ab511b2011487285650fa622ac06087d71ee210ac6e347d784d2030465382e3043207141978e8f11b91f4e25985b908660e5c1e584eb0bd615543518791923a034a2b2c5bb039a41d2180c6770a5a1c9c84f88af163a2d24262826f0ec10af651f8a27148a468415e909f02560c0229cc0210262286c01d8a3f01da289c5228677146224644b991a10c6e0fb44eb85391352465c5998c2d115e22d4456813b16e22d2455a88d923d21fa429685310a66) (ReplayFast.packedGroup 6 0x15c438080430e161e04259872323ee0e5400784c111a6117c31983c71c0606f420544c18a0a23f216bc0210f4615543c080910dce19cc39388af116a22b445b8b7116ea2ad446c887124a2061c1f686331bca0b5c3a38915145e28944ea89fb1432269c83f898d1c72107433a8af10982319a16bca37134224244e789f50e1a1a120c3c727115a236445782d7030e27743a388d48ce700843d1876d0aaa1e040ab8091097e1c9c45788ad116e2dc45ba88d910e2202c1f686330f1a0fb425f86730e8e2892339cde50aaa1d1c48a896f13aa28644d3898d162619d47bf90f70ce639bc1d5882b007a0be476782788f1b37945b88a1f146e26844b28909130e432c74b8f7d027239bc340878c901718f41308c268fef3eb44998285028e3a3a3d1c02102ae1be4552470d9d6628da0c3c70d030e28dc4d089651212273c34289f48e1b24044ae8a2513e2272c342899c830f1d1c4fd818713d11c0e4db8bcb13591a1e47888728b2f287447889de89f30d2426fd1ff001e20821e6c34912e1055e04890fa82070bb48f2409180421afc081870101221e8c01087d10ee215c47bb916e8123040c3478d690e061c040108157012215a47b040918042040c38081571a3e1afc33380910dce0f3439388af16921dc42b8857309be3c44007807712e23a4c006910d0fd1137e2b985710a3e140c3b98ad5068621245d943cd820635a40ab80b900421afc3478667012212cc2a280d314ba146c2aa85731e2210cc20680771d2600341e682a110b618cc7be8dce879b1c9c45688d9079910361a185a900b90f3603c800d1179055e08180210d7e1c04333809118a21dc42aa8573079a18cc206874b02ad103634389b4879b1c9c45688d9243209363a589ad115a23645e589b6832b4674128415794de25c2081c15709f2008435f81570f061f448dd81030966010c04887eb032a08ec52e82510ad2093431983cd063a25c21e6cfbd081a137218ec00b19ba3a4c6e7885b05ea3c1a126c0210f061afc31e8b11049a1c5a128c4b30a2e44cc272419580421e0c3f586bf0fa214f42a28e8f063a2c4424e8b870a062f0c8b74157820612cc04880210d7e06540ab82510c66137c11d8a5d0ee215542b985691e2246ec3938873237e202c43388c310b61fdc46788af115a22dc15082fb16e22dd446c887104e22adc7708c15079a04cc7678a7089bf1afc29e8e8f0a862c44124871682af00840488103032a137c0ab823b0ae646ec2b485710fd61afc2cb8633244e46ec0ac8317047601743868c6f157d1c3618b86bf20d61dca2cbc63d09521c5c121916e82af15cc8dd85690ae21fac35f8e8f187e18cc0ab44df80422aec0cac1030086024401086bf0f021c2c5d38317183618f42cb85710ae61db48dd8c2d0476238c8b784b300ba06540288093062b13ec26f41958e1a0c540df8194985b15cc2b88e8f0a062f0c4664597974e1c2c08184b30086008435f859719ae145c4718c2c8b2f2e9c60d80210e16040c35f8e8f1ca633542cb88cd21922f7467dc39107cd33560108bc9868e2f2260dc02101222e9c18b878102061afc3198c1b0ae215cc8dd8159187e08ec9138ee300ba0c540288c6f816e024c90e4315837e0c5261fc5730ae23a3c2818937178616e49134c1b82063b8c5d384b30086008435f8c1b19ae145c616d22b22663eb260dc0211226040c747802101222e9c18b86330d7e394c0ac8315037e1c2c1af91a518360d240054c1b8966010c86484310802147403d84e2974f008408186bf04a218cc49385550ae61db48dd8727115a23645d38f11047621cc5e5885e974f3a3c28281c519f1249e1a08bc884a3040c259809100423b9c6f28251115e3a3c80f8b751e2208ec52e8573237e46ec433885b1076233c17d892696232aec2b884a88fd701340278abe888f15a45c34157849212a438b41038042111c0ab81030c661c9c45688d917321fac55dc6bf0ee1111e0ab81030c66008439388ad11b22e6422389130fd715543f588d5979628ba3f5cbcb231508ee2dc84330475111e0108447069246ea223c0210eda055c3c087eb068e111a3f5c6bf0bfe34241af91a5198a330c25d842b0a16197c028871f187d055e01087a3020618cc04880210d7e055c39388ad11b21dcc35f8343068a46ec58841578d7e1b9c3c08727115e1fac55d85a9174e055c05c8cf90396244c2b885731e22003c46a8970974f1afc2d486e70a3e360c5d381cb122615c42b9800f1767002c5d94abb8f021b9c1a183450eda46ec8108abb11ba233c46ad10d11a92aee28f8d83176612ec1348abb0e452ece46a88ce95771c740608cfb194d2356405886711be23543fb86848fd71afc3738e53038a29d432f8661086204241a183451d26002c4b880771016237c3fb910d0d09040e01080e1020513e63d18020820702443f58bb320c6008435f810318a21dc43b98573237631ba081c021012218f45d98abb0fd6010c081805120c61afc37387810e1a13e48d291bb0ae6165e1a4891289f312ec05b8a5d0a36145c2aa85730eda002c27c865b1d5113e66f28ee7115e07fc45b887124a22dd45b886430446057c27c8c2d144a27ec4c6907f0b2d13e66f28ee7115e13e445b887124a22dd45b88c1b145e28944fd89d51432263483f89a71a5204d47d44c1b8e9645744c8837d1355)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8412382bd0ef21d2c845834719b9091e12390fa8c6f12e4942424781221e5c15e86390042091c35186d70ed61c9c45788b516e22ad431b8a2f144a25c42f685eb008a057c1e585630eed18de0488141048e1c9c45a88a3115e2d2458e8b710f2e0d343a589af2502490c7c8863690170dfc2f546378d4626d447489bb128a26cc4d78b611c7a0c04200c1e11f49091e0488797057a00842008091057a091a1eec0cf1f490dc62158aa6848f18e412380208283050487d424787ba1de20a0c0910c6e05042768b350a7a091c07585a1080a2242123c53d0329050615e80910c7200843cb8141145e1c9c45a8ab506d6091c66b87790d461b5c2f6897102be1dda123c36b145e1c9c45a8ab509663a3c12384010d461b5c2f6897102be0dc43bb81fb03da29d23bbc2b721060a42200c77906d70ce419d8970828300840488639057a1e5c1ee84b30ef21b5c8cc840119ae2ef47d180bd016610ac325865900b601440a0824703fa0dac0b444018ef21b5c8cc8e8f048e147c2598727115e2d2492182eb06e30adc1b880eb05261474219908287bb1e5c19c833b06ca0d8c007800b00aa003442d802b002e44d484f42bd857a43ea1bac49b00c612140cd928d080203542d042bd80c6024401086d508620dd415e87d1127a1a8438e8a5d07ba1e142ff43dd804210c436a809100c60af43e8893d0ef20dd431b8797093643241ee877725211f46026845d25191dde031913d06420f2c3cb84310e3a297428e851f17da44cc0fd81f9050e1c9c45788b5163a2ad42f887eb02be31c43e842bd81220dd421880210daa0194031865d0cc21c7438f85bb101e073c0f6877914ba1474190851f0bfe44cc3c282870e4e22bc5b88b1d0fd61d2c5ed91b7128a264415e87768fd727ec5ec89a68fa322bc5b8874b17b646dc4a289910eef26bc4d58c590ec90dd601086d50966297429e810996d21de2048c02101220dd452087771a2e042485e47778042248c1ba46878be2222c3e28bca86eb02448c641438d9a0ce43bb40918122008434387d10aaa15c42b98727115a23640a183750ce5050e312868b021240940a1437580422b1c380876d14c60dd23e8cb950d0d1e8e1a2805b06f712ec1bd47918b5a2f72343c0210d0e15a404886250ae615c43c890fb0b5a1afc34587eb1622197c917927b1dfe3ef40e7479180421a1c0488ac70c4e1c0437c90fb0ae615c42d6865f0cba48bc21991a5001606fc84e8c3512751a1e010868712251e3676c8bbc8e0b054c74788d28d0f008404887050d0d1c3e06c831a8d0f189439388b5156a0d241a386868e17113c28e468798a21dc40058079001a003c351868685eb3a4c17a8cdc825b0aac5ef8e2f1c9a04b472e47058df21c040488ac70d6a43ea37ecbbd1f5a03c489946b58b5a446c223c65f101e178a0abc30920dd0246048802102ae111c68b90b3021304243808d1e8213072c3668343187a042433046b39a2e1b341a186b51e2218f613484c0888f00844918156883b10c40c390d114b9102e2188790859b46cc8ce41879ad22f720abd18d012302448058021030e1e0c22381870042055c04882cd078e15c42b9874706ee25c21e3c783170d0b3639388b710e222b446c88b5156a20d44578b1d16e21e0c3738a2912ca24244fa8a3714261c3494782cd08d213141d3863315e2261c74b8b870aaa162465a858686ef1b347d342d78e8e25c20abc1870042055c16b87830e8e2e1c2b885730e150b5e01081870f0612cc0488a2905ae15a429e91730a2a278c76e8727116a2ad447886a30fa21ddc198825085af024401081870f0628dc50f84bf0dce1d8c39388af16e2011416b863d07da102c198841d0612296c6a283770e0a1bf4387824b0eee256c1e3851108bd10765148727115e2dc44c38e97115a236445a8ab516a624244b289a121960a9409c8f7f159a1bac3408a7b007a225c41583ab06fe2bc435c85ea8817261c5ba8a37143e26e42058b411341102e152893885af00840c3878301221c9c45a8ab5145218cc4f188f10d460e7487d407192c201c44a6418780420b5c0ab818704b61acc2b885730682397a0c3c0210122102c35985550ad2061c319841d0f191e76006800f10b51e366f28727116e21c492888ad11b222d455a8b53115e2dd458e8a1f1452268448489cf142627d44c381391e961bac5788de91cd5061e010840b0d6615a42aa80910dce061a20ec747144a3b9c45688d9116a2ad45a988af16ea2dc46f287471c7224544b78a2f13f6269c4c6907f07421074578808f0f390b3650f8a29142627d44f1914307a60e9c64485810599102e01086b30ae615c416b815708161c2e68f8970881702442058633097e3b9c45788ad11b20fb435985550e8e1e32359c0211246055a205c02105ae055c20585710d0b15cc339c34104c2397a205c0210e4e22d455a8157012219cc3a38a2f081627a2339c727116a2ad451489e3081723c43518aa485af055c04886e700421e043d185550ae215cc3b682d708161c9c45788b5115a22dc5b88ab511b221c4928867307da18cc3428747122a28bc51289d513f6286483f898d1e961acc5788ded0f911a1639388b710e222b446c88b5156a22bc58e8b71143e28a451b89cf142627d44c3870d08d20aac54b84c48ce718f412d920e8817096c010876d0ae6) (q (ReplayFast.packedGroup 6 0x122e7c259056a3fd22e5c5cf0b9643fa4a6c25900e220942598bc318de1c8c4a686990086119c63e85bd02462baa63ec63f20f62d524a6c259096615e455f8da30c6a482c4a6873309c60254473494d929a1dd2637c259056a12cc6378699008631c463e84f1200613742718b7d0a861e548878ff498fb31bc34c804321e231c6259853d09de1372637c259056a12cc2bc8abf1b4618d49058d9b18b3458404a8e8f029a2ffa61fc00d227d30d679d85ea904b01c4412862b04b20ad445f8ff4963f097445f4ae1874e27aa52fc1f103e60a1a412cbc300e213f4412857f14be24544b78a3d144a27ec885877d0ee21a8c0688ae113d103461d388f11996221433d867901a1297e52f90fa95c313cc5be4a5f904a01c46d384c90efa25363b886d50692258c5754825978601c44128a2513f61cac31a894d21f51cae50c8a3d12de24544f483a707a6124452f929919ca156c418882f16e22b8c57085c311e2078c395494d904a2f0c038910b157e1c7425d84b9119e253403186d5086202b43e888fc929b074c5aa4825a1f62f0c03888250c6a1d2c4d789ad136a0e9c58f479d80161e72412c745178601c43a589bb13822f6c94089b512f20ad455f8c2d0e3a12ec25c89ab104a30d443d884b16c2303c4a64c3584b222844628c491f661a8c17587790502074c08c8e62985b1dfc5c34c0f8256303a60dcabf056a12ec25c8d9b0996045c7a14bc380e243ec488916521f601c448890ec976712cc55f4ba79ed63b225cac29d18f92c4615a8abf097612e42658f43159b045c0164abf856a15e455dc2591fe92a9e5bc8b8e800b00142a18519018603c45aa40d1963a130c06884c68a77018c026853f08464a32068c0d10a75298e53184e2902f2b8c40b4a97898a023c20f407180e24632531d1330a3927764d08bdf139d258623e843692bb03fc509495b82a247224a6c4c5135d238e1a387788e071d544d046b586921de231fc063002610b4061851c8be726745ea90431345175e0fb80d900a1168e245846b0b0d12ae1e58562889310ac32e4447888a11221e8c9d105da268a1b1c48108fa0e5c02f424780c60184370407180e243ea0a0c7851f4101c60a083d1048e00842d6809100e218fc1b186d7088e25c417e8ac70bc6203c53a84ab24c1111e01082470dae0f440a085ad012201c431f8363158e466422384ab05fb377c325854105f912ae25c84bb00b61b5c2d685e3101e0524331842b0a26014408085a30ed603da223c5ad0e460b2c3498e4503d629d4841424780420f440a085ad012201c431f83632116238c01083d1028216b404880710c7e0d8c56387710ef21e1419086b5048e015c2eb854119ae111c625872109762d1c28c865302524902223cee711721ebc3a589bb12f226444d5837585f642321b1c6d5086220845f68374815b1b546bc4071828218b404883d1129a16b4563802112b62fb466b80ad00e228bc4f4872707a622d455a88e30d461b5c2f9897102be0b2c39084bb119e0514094864d0bc50b2e5f68c8f0a2901c601083d1028216b4563895b0c5a2fb466b8091129a02b416584bb00e21b5c8cc805b028a178c6ef864b05fb02cc28c407180420f440a08ac712b618b45f68cd70122253405683630ef21ad42eb908b048e032435a86911fe201c2165c02107a20504563895b0c5a2fb4048894d015a145428b842b0956014406a927e80e31c9c45a883500e222e43d788ad11b2228c4578b1d06421ad4333874b11d226ec4d689af19ba1c0c4c889ab200e07fc67a82a105fa1f22056ccd70b5a2b1c031806508c21b549398431088e35fc39087710cca146494687790cce175c1f38785036602b40648321168e1214243895d137e1c9c4d389d5115e0bb4165495d8e4e22bc45a88b9163a228c3d7874b11d226ec4a289ad135e26444d586f3200e0a8417e822b0f9125365638ee912ba18fa1e8d0fb129a298c0a083d10c5a277401086d50dae25c4563809112c1298e4ee814107a218b44a680210dae1b545638091233225862d6834912c21c8425c84bb07d6016c27b8037082212b434885e3022e0a624b0c5ad0e46420c66b85ff12c127760a0894d00421b5c36a85ad158e12cc45e89dd24c225c24eec02102822b1c4a686d50dae466445e84b30b5a498245ec4b312c21a4c72281eb14e90f460108141158e024431f894d0dae1b541f4856307a225c41a488bc87a32b1c048863f0d460f424b0c43319ae44ec831495d8966470c4adc14f1c890f463a58f1911d226dc4dd8945135a1c9c24888b511462ad437886ed0bd617b41008d0507a1253604881090041111e2d68446927748bc931805c9273002c92043638ee21de419d833906ca0d8c35a8057001a002c2eb91de924725147d249138a8a3a3c6ef8e4503d6197a410c4311239091e6ef86b4828300840a088210ee2091c1e6c77504420f3247ec431127920860108141057b1dd43b88221048e0d248cc42478daa43ea0a0c727104228940108247028227ec04882bd0c7222bc45a8b71156a0114517878513aa26fc47186a30ed617ac2f683cb02be43ec36b856312e2420c14882b322c5238e3bc88d5a1160d1c4b84821a31643ec01082bd012218e4410876b0e4e22bc45a8b71156a46dc36b86a3008a17ac1e58563233222f68418c26912f2a2c0f6831a9043) (ReplayFast.packedGroup 6 0x10ec1c04d798e3a495a6acc47f07c932c612e905095ef019465849538b56254a4b5c38715ed001e0fd8006907b29ec3dd8a53107a1e62037ced3075901b6036806f06b520f635781650bd91d963578faf0bd91ade3568a52870728ec4b58a230cd21d9201ecde91dc204cc20f803d0f7620f41c14327864e1adc3b347918d161e4268cd02d05da3e645204ce797fe334e0a88ff4997f19a48064c5d88a21772166c14b1dd50af63bf873c81a303440028b070efe442c0688005160e1dfc6d340d1800a0b3462e82bd13aa27ec4df82cd000a269c17680d1152a201455a910b0efa2c3439d84f3238d034616680d1000a1e1c7fc873b09e6101487d4c5d856a09641828d270e82175c2cd8516857b0af46d34c2d8e9626aa15ec2cd0efa0af2476c5a522621462202c5ad0d1617742ef91811d590b3620282cd22160b344ea89bf134e27ec50c896f122a23b4544ca3d0fff0bb407f808d053e39a454a8e6706461ffc4038b7511b221c440c8d3106b6294c1188e3091db2b3c3bd86cb079922fe2488ce68e1f13d45444671a46e12ae4078662880b0ad412c8d270bae32fc28b42cd9b4e0b34202800501a20ad412c88bf0bae349c25586458b5a312a255c5170a3a17fc22785531bf21a7407282830e3e097c8af85dc859b1dec3ba8acf0d961b34002830503a641ec1a482cd18b90346322910b0c8a28bc51289fb12de2454255857f000a13f43be87710d461cec27989e901a228f462883cc8c8b001425586450f162c1a322d1b724ce19c4255874b136e2f6c6d2877d0ee21a8c5f989ad09e619122cec59d185a1062322c671095600143a18b7d057623b426483210c8919c6255870f0ce21e1c00282b505761d2c4da899112f2009c07d89ac985b105c1c291f88ce30ae44d789c505de27c414d82b50576265c3a2897d1a3227f4338891113e91c3e25580050f0e1cf22f7c887116617c40958fda895744446168d791bda27ec2558d59147a275450c89bf05da0a6c07f808d04e62dd415d881919a62632255cded13aa44446bc870f137e269c1768a2f147a28644fd80051cd2023407f829f064209cc3bc8805100e2dd43518ab50fb22064055835b006208941198293052e263438f8721207e09940af817116c60d8c6c785ef09561b826f6c405056a1014387c2591a4e1c3c2eb8cbf8a3a17fc2278df9197e154a6e7cd270a2d35e6888891121f535be3a28a1a9ab30ad44d345d781360a0c14291150bad354e0fb80508e1f096428b87230136424c1418d6f029a1c3a693c259097612e47a18acd1a4d026e03d80d7013534a63a589a699973cd44d74cb5948a32d44ea4caba1d231a44ea4ca3933a19a44d04bc389ea1cfa563c0130976258428e498b8f5e3f1244eca61113a1bc2441c9a913d63d944c74485947219a46248f210b890016002929081d704ac4c540719346266c4ca910511062682002c07101d62b1c2428c71178618a4888862b000a30b465589bf13d226344d389d507a6328a655c0eb158e121487d8ba7896616b445e872304c60994920448580e203ac31491110c562b1c0028485185a32ac4df89fb13d226344d389d505da2e9a655d0fb0efa1dc4264834915a2088436a856318ba074c17a800b11be21cc5d3883a890b2f0c03880eb0c524444616848513d218ac4c689d507a600144d389bf19470bb4637ca3d04662864842881f903e245a586c7710daa0f32242c071222230b4002840584ee1d2c4d789b3205a26aa166c07700162c3446142778e962642075c07118de00145e182770c6a03ac88882cd137e26344d38a19144a28f46168d28859b46dc0388bc3000a09dc31a9111247e19dc616874b12f226444d5829d032b0bec68c40eb8a7a22442028f69166a03ac0ca4277859a27a45e18a3d00e231bc6658cab143212444df8005134e28942598c2d13aa0bb424288f1110a222c4438b7116ea20dc43888a1008a4a6437685c101fe09dc766858c890b2f0c1668a3d00e231bc6658cab0d461a943bc8a37068e0d2465189710a860d7c21884b107ce1212166c2cd236d328e8938194859b354c0388c6f199619dc655874b135a26cc24882cd14c7328c47842cd89661a8c35287710ef226e4399834706923374166843114c5354e5e1923e999701c46378bc31b4e28f451289e9148a0f4c5c8888519762dc450c804518e132ae259853d18e2065476e8ea098df44440388005178613f46168c6f0afe13243be83210ee232ac31a8ccb137e28944c689a713aa0f345df86d51b3d332e8db8645a47e19dc3a58979135619144c84cab8d46332c65591b69a8b002c42d4cab8d46499c91f86770e962fcc4d64c6f98de18d465589bf147a28944c68a19134e34a64ea8d09925208cc1768ed4995746dc31a923f0cee1d2c94089791356264479488c50fd131be63791b724ce48fc33b874b136632ac4d648ed9a12442c6d2875111da289a684d283147d341648a896f147a28944f480d119cb28f43558a4499ab018c9114ccb922a25bc51e8a2513f603444f44cb5a41239a2644c45d0d4131be512872b13f50de61bc91950531253602d805f00ba137a412c5630c7e0fa201dc02f00be00ea2e7c2d90d4a28e2002c82500e20ad412c894d158e18ac23385cb2092001418d916b0501001612c82b520923a3c8b0846700a2173c0a585e308a2))) (q (ReplayFast.packedGroup 6 0x228c6b186f3026a3b024a8c72506d627cc3528bcc8feb15743fa48a9811e1c941b588a91a71224e2478b031d3d223e5f1888e8d13254447a87c311261a2432190c691531bac4548996931714cc298882c9153308c4e289fb05f627bc675897d1892262c4544c2393f6199c33589f50b5a10340568c231d93371c7544ceb84c23b4a375c9f713f61bac8694cb59d5e32ae25d8a8c979b27d45adc5ad11030aec4408a8c8dd7214c3bd8c5118463aa41bfc5730ee90d3e46888a110da162c3b3834f0de1094e07f8e9f1be5058e35589490cf20a7443d87ed110e171c3758b9102c60dfc12949499e463242447c26118711fd63b3832116b51f862f6815f1a410e7e6358eaa870308ac377408f99561c941b5808f134e1d144d49167081a3cdc089cd451d25023e655872506d6023c54387951e4a28bc4fd89d5122a25bc6728a25147a2914874852f0e5633ac4018887171a057c1308cb5052a2c4c14d8c80811f32ac392836b058e13f44a48a19145e27ec4ea891512de289451e872b1d9228dc6cf839f0d4a223c45086ef0dda08c4115848b0d4a294c76087e10fea023c2978e51179a0e04423864715c6044c53b4ec99e6e10344b88d45868a371a1cfc8030faa212c43d83ed144a28f450c896f122a28dc54d839e929332ac392836b129236cc79b8d451b8e1e74206c40d04d203047e14dc7817e066454b4d45868644841a2800f1a8925266558dc70e4a0dac79a86771292231478c87470a5a1d843f482eb139e3cdc4ac8d49152e01dc0e58ca708192a5e03085731e5a1e8a4acc343068a01da4a4c67710f6212c5b085c312b227244a4852d152d256633b887b0b862d84425902d12b23b2279aca15205a2742796c43305a5371e392836b138a27c44fb82fb0e8e27d479b8c231e5a23147d9851f1b8e10347548573017e335c79a440d8dae072c20685b908661992796c74713ea19dc43d8857110e3ca42e1897d07323cb279bc571182e10c436a8ad5226e44e428e85ff19120b743304f2d93e61c941b58c231e5a1de41bd86a30dae17ac75483cb017e158c79ac19911bd3cb62aa85731df64962713c5eb1e5a0f647134c238686308a796c8f10bd638f41eb83aa99d722241ec886d114223447a883270f3633ac3dd4f258e8a2a1c4fe897313ae289c51f852d05f619dc3b088c510f6212c8f48a9716c13bfe2ff8c889da70d0473dc2bb052532ae73d8f071dfe01940318e7b0e4a0dac7698a4513f642e421886c115aa36b4655851f11ba146c02f80b91e3716e40c34f1788621b0476c8ad500bd3bfe73d872506d63bfc2bd912d01e603d45914f1184d235ac7978b2d01092c8e130829316460a6277fce7b1dfe3c1e87089a690cf16a476c88669dff39ec392836b1da629144fd90b904c232ac76c851f155a233c7c685a91dfe0662655ccab14313bfe05f917a9da739ec3a28ed29db316e47cf4ed393fa286c81689d69cf71c941b588530ef6314473d85731d263b4c7544e7b8ef6214c3ba83451cf625c276ac061017e145c28e844f1b0617fc2a982e701ca399c7578437002a0742757c433039a016a73dc77b10a61dd44889121068a002c0079170988331040688569203134a6279891e98833b54068436b86d629041b591dc8e0716b4757436b86d634a43818c41203239c4620c0d10ae215cc3bf82bf066e409c76c928a8e07264473d80d1132215c42b9877f18823a4c3b986d70e050076231801c9a5303441b58d2913223bac06885710ae63bfc66e4d2986d63c1c69480d09e170b0431a873c9e0f03442b985710e96269c4b88eff868e2d5277dccb5057634b63b69077251534a68968d2d16aa34a2775d12d1a5a2d5276cc21f0ee539ae5988abe86d74634735836b0ad23b6480c4ee18c6a1cea76cce6b06d63b562b48e709a7334e44fe4d258e3234943894ed380ee47ec816897095130d1c74b436b9cd62a241b590191ce20dae2b9857106d633743bf83390ee61b5c87d436b8ae615c43bf874b06d63b3e3b9896305720a5a764cbd90a6e107a754c00b001e3b3a74bc77b0d9a1dca544ce6b15123a5a64ec00b001e00344394a899cd63aa464e8ec91432275448a896f15113b3e00688de996b18d47fb4c9d9cd63aa44df8e6b1d923aa464e8cb5143132767358ea91d921dec2b9857119393b361768a949cab1dec7fc4c9d943227544b882ed1caa1b3464e4ec99d5227ea759c45709593ab6006826303a6481c3914ea98e963a5e4d789ab250226cc745c55518d139ae068918c98cf19ec7a2401d803a319a5fecbfd02b539a61558fbe8b9717342e5447184d211c2726c0f51c99173e37385ce80e70994039439f853e0e7a6f9cdf30f91319e6f98c66887b3dcc21e4e579dea395a626c683189932960078ca48e0b12cc3824e6781824422732d1772351395614f8e5480e3179c038403b805600ea731c04b1ec12ff646b8bfc8b3b166c2ce45cb8b56172a491c8e91245101e12c840688e31c7c238435184b60d42726c061210d14be2978f5a85fb15ac17e49138b5a244a20ec57108391dde19a87769c970cb47324a59a26e2962460c4db118138e607a919a9bf3099c8914ded809647aa206c6d7081905062b781408b9f179c2e74dc79e222ab21afc35f19ad212607a884898ef16ac63b4da588ba1a7221dc4b31b8d050e3c181428703) (q (ReplayFast.packedGroup 6 0x263a3b3c431226e146a374c0b91bbd0006392836b00021a1615c8b8a89b31a241d641918ef6348a09ac9cf12ba1362000c001032204d2328caad1ec622620c8c72519d20daa09ad0e50e4a0dac00081350ca20644206877b122231442b983ac8ca3096c2dd81cd0dd24294360800d017e0b9c5d28e0283230004342871d157e1a1400081350b721c74392836b04b61d9c0c8833d1cd506463d18f0f04b6002c46e8431032243bc0038661059e2d520c8c7a30016030438e84310a3a11d478786310f66329c328871503222baa3d9c0c104b63e1a3d1c33f16a91d9e78b88ab00ba016c85446e98d86072c8524135826a1c941b586e9081a3cdc387c6eb0de32a5c1d646eb881a00348908dc68dd300043ca8c1b05823c2c5e146858e4a0dac000825b0d091ac61b880508d2b1a846448ac08d0b3aac76c88e68b4f15cc3d145658d2a34ea245c04d0915153651e89e90bf228da247c5df0bc2116c2a6848b80961a7209ac72506d600046748134830b17e44e141358002061409a43bb8096054c56d43519c06014405c835086ff405c45541858c461c941b5825b056a0b343a084f519a63bb434a83bb1a3904d6000879516fa31b418241138d2231d2047c5e30086177a000c08f0e4a0dac0008113145e38fc2d6840d026a0d1403c85710daa208421887710cca2b548098942826b103460b8dc700f1044e7308a308003023c392836b00021a8c08981351436061450a88530ef62b3c628857323f506163518ac30b5a09841a08eab1db216a446141358d461aac71986b11ce62854509868b0f22177c61e865d0cbe47ec0f580bf1d5e429c25d82691daa48ec6b541138e4a0dac0478001026a275419381850226274435289ce864f1d144eb429198a225c209ac72506d6023c00086a3026a0a44193837f0dd614b47458aa4875b0154690406d85f61abc40d886d118a01b43f486e90cfe19f42c38a7b1d210dfe352872506d61a8c81689a10b5a09841a08eab10cd0c9e3518327147a214c3bd8acf18a215cc4b843278d461a9451b85ad04c20d047558ed90b52233a148c135064e1d1414843278e4a0dac04780010d463394522914b0b5a1a2c3c88c3d0cba197c65a8970852340b44d44001811e1c941b5800113aa1d144eb81130e8e273a0c2c8530ef631444ac837f00ed044e2d6811312b215c436a882108621dc456a8665226e250a089c40d182e371c03b400180021f52051cf2f03a10006392836b011e0a4400080a3114206144bb86eb134e31248b386670b5a10340568112830b023c14880010146228409a8185205a0fb44c68fd1064e28f20c2c08f0522000405188a1103604d4392836b205a0612193c6230e1d06164c689e90c520d040c28a3d0ef631443428774830b0d0413082331892245c33382eb1552240c06088fb0532177c0c285a685233c1c09a80010146023c392836b11a20d3c1488326869f40b452243278aba1d143b390b9147a0c842d6868b0f2230f43fa89708523206c1488a45131e0bde17d8e1a8523228477a88d110da206c2ae8745064e3d441a7852f122a2634245882d1d820bdc48b40018002023c392836b134e2d6c8b34001811e00041f684f5031b0aec6c34001826a023c05188a10e4a00041b5406b84c20a42000c18119d6023414f80ff00d6211c4288ae30f9a20240208001015600d43d987990bda0444640406b81fe0a7c04681810b7e01ac42c885d156a1f34020880a80d740b45a181810b7e023414f80ff17b21f942958399031a223c44587d9015601ac01a83ad0f6a39bc718858103be36220c6c9512199028e09a884b014627244c9890b13a9028e09a808f0e4a0dac440848f0aca26a44cd88e5128216fc3788977110e3b7c11988570aba13ac1eb83d917961fb442580ff0552224c6f88def031a028c263480b97b21f94055852b075915962b287d58e4a29f41b54565826a123c04785bf0aca215c4258b43110e1f54046829f01fe2f643f280ab0a56202c4528bcb175215744c748a5875a3b7c6f74565811e04d40c088870faa212c2df808d053e03fc5ec87e5015614ac40588f1075b00d42b283ac891f220409a808f0e4a0dac4be884b134e266c7a7852d11ca221c41985bf101622a44bb8edf01fe123c413c3d31149123e3cc88271bde01bc2478c5f114d22a644388a892fb1c941b5808f026a25f450c85bf19d626344438edf122a1f5442587eb248e023407f852b10162ea46f7497d8e4a0dac09a902d14f922a615d8be3169522064408f070e4a0dac4548a7c92a3188c38148a9826a2204047902d109628f4923862307321c0c87248818e4a0dac375872506d6200c09a888114320bec54a4881a05a28f4429877b18a225c41a087f5817e2c8a378c887111d1bae4d188530ef6314474986898ae616161a28774826b023c392836b13e627144cb86eb026a206c45088c511a21a2435286ab13ea27f42d68c2313f61fa44f782fb110225f414e82330b0a21e2344c9c50dd61fd44f789c512fa08cc378848f1892265c2df8fc511520bdc17c82fb0d1227f23fac9ef132e1fd44fe89fb05f61d1c4fa840d1b0a0c8460b8ec89153265c47a89fb18461fa480286ef0dda14cc7aa41358e4a0dac04786eb132e200c454872506d627cc35589fd184627ec357895113de27144be8233053a0bec47a8fc5103a) (ReplayFast.packedGroup 6 0xdec8c783c494d7187c0b98608878b01ac23885c9078a1c8c40486e317861c6c6bc80b90a260b8422f8d5292d30dec0358a9519ae250430e8949005e257e2d486d300192526838921692830f9490b86d323e123b603585b30b6e16d438e8aad0a2a464c353802f17063772441c60702f2047c75b8e989013183490b811f1d6d1c5e5568515232600bc01586e99706104a353c5b70b6a089c45580171186237c42d88730d4e32fa2d2c60912c6181216fc06b0c2216ac3ca837b0dd210142d2817b05bd1ba603587950dd21692247c6110b56123c0a585c88dd30dec30885ab175222540308a950dc5169603584f515f9113623e84790c09101630384810c11034628c8d0f089a3172035c06b000215a4068834109910d8e23e822f0a3a03042028362894b0d141a183ac85b311e42074107809e14fc80f406b80023104000806b1dee041a035c001020e13cc035878716dd03ae01b841880d712940358b1121c901ae2d28001020e13cc19f833d10ce1ba48f8856700d60b64075406b867e0cf48f882611db2257c218806b0e3a12ec89b828f1e3e073440481288dd3000408384f310ce00dc2d2833d067e18a4694828f21ca09842d688e11db23aac1c7871711061a4c5f690ab0ace10c437448838b5a177c78f88fb21b91c5e2d68971119e10c40e681290bb624fa16ccd9f05b21d1437d406b92be10c438e913715aa01ac35186670df61d1451f89d7144e26a44a4898e8df7289451e89d5134e25244c645a58002041c2d290e500c2019413081cb1db20ba40609187111e01722d2c4f310ce09844b491f10ace126c5918299017245b40bf8d55063e168409183fb15191296000810709e6219a24fc5af0b620172202c5af0b62017a1e4c48b0fa90b7e52c83b100bd06a61348b9c820f00046208685080a2f340d4810705be088410f8d0085bf041c19e85a5020e01941f482df000210143c3849f090e164439d83c9080a2f34130829902be2c0c51889eb1e7a263a24fc10705be00043c382610532085c10882e105d2127c38b43c9839612941e48d0719f2030444143c98d1a35a41e480b92146220a2d2c107067a1bec083806507d20b7c000840506f6169488e888321c9169603087870b4a2fb40de823f0e2e001c53546fb820e0b7c37d8000910716a42b1805c8df71e1c130833d0532085c10882e105d21c4c24fc0b90fa9041e5e68405020e06a612d8b11056a349c2658a8d023a2502083c00105be10145e68c1b16b6041c37d878712d22fac5f1847d11da147c3a289fd1106289a083c00105be10145e68c1b16b600043c3826112d22f8c24f81a90e2e093c0f9804b03d2041a0d4c49f12d21e1c1308c231e822b243ea8107820e0b9c7b4850b0a1206a467d8a8c9593359c5648015001a0f9c0d44c239cc635a260dc56717e715ac8f84b5b85be00043c3830505be00042028bcd17d61e1c4b48be3093e419435186c10e8a2d6c4fe4beb93f628944f489a7004e26325f1ca650f3a327475480271d252f3616f80010f0e3fe25adcdb716b52f0e38d8daf0a2d2bee03080650436258c17482e1035602e40774823802a3892405c68b0b5a30f22d2c5a522da041c28b80df1ac11c6e55681c7037a3d8c02e440585be188c000878710a20c14202871b0aaa159c2b58823067a18dc405850692b3098454685070b5e03044ac901690472bec834471b80020b7c3c388510c4625a44118065093e419423e88ed0a7e15045f6869b0e3607c468e8adb07160f02411c00105be25a4311878710a20c142028ba9067a3e344114ba986f618dc2834afb801e002c0068c9d00f240d444c42df8002310400082df0ace2bec2828bed04c247cc7974ba58b5a07146ef866295f72bec8724b03a1c61d346a84afb84c2000416f85671db247cc57d8cf70b7642ba4acc4371e5e256257dc00105be15ac2b38261151a3aac76c8afa95832b0c2ee845100a10b7e34282de8dd3335c55685ad1e3e1ba428c42dfa1ca098427e80010afe0b7c69c8ac11db2257c38e84bb1b36073458191f308623c7c33286670d461d145adca3113d62fcc5134b038976366c38e81991a9202e42898f1f0faa0ad4693495f84c23b644478d9b01820dec8fa851c85bf0b7c8724507845e098454685af12bd0b7e00085ad05be15045f68ddf0a0e20540e291e7045e10c4285843319f20dec02e86e485bf16b40008aad19ae0b7c58180b90a26377c78f4b0380020b7c66b8aad12d214642188afba30e3e346cd42df99ae2ab42d692730a2e407c11788e105be1a4c8074ac38bc207e42ee4ac19a0a28ba54ac97d017e0dec0cc805a92fb01840318f2c92d302fc030833f16452566026831e9287018c76a494192661c8c635905491cf013402586a091bb087c332480b84d2030400580851016224a468c90912ca1f22454c2c30f1218c439e48a580c6018405f805b05a607442278bd6845f16c41174893a4020b9a447c2671d49114e20b841508a612b2445caeb00ae2d52440c05520b9219e15d8f4c90bb07441724851857634fa423c51d17d6145a242ca37134e275451e9089131903ae51889d7144e28fc4c78a390b9e422424280eb1351202e071809e82bb07dc0ae406b839a2bec49f865f00d610c411086e4901307e40ae47f5842a06ba3eac1fb063d1ed60fb8fe48f6700b414a47a392d2)))) (q (q (ReplayFast.packedGroup 6 0x15ac13d419f910608f474c416f80d601a407b8e4d0c2e0f24441816f14d6002c0ae81a882df185c1e4800f0af61b240cf878702de1c621e4c47f0906181207bc0f700d201ac54687210972143c1e483fb00c203d41748199023e1b8c7af43fb801a071c17488830442187488c43c9951a12ec25c80f700d244bc5f9890e85bf14441cb427b81ea09ec53584331d42360c551427b81ea3c42051c0a305d108f636981cb0cca06a4219802e833f0854108860682df16442ca873a82bb085c10d860681ef01a40358dc9151a05ec89b406980d62be403440df87f62fb2034c06b01ee01a406f90e4820f121451240ef806e25b206fc50908621b44410913717da1452034c0f700d601a430b878701be005439d84f307ca30ba06fc06b00d2185c4528a8c813f0714347865e80d303dc035809f020e0054034878b16a203bc308861d07ca05bc0068d7b1c96057406f416f84ce00540088061065e1b8c40440ef895e1cec27983e481bf099c08b811901be1832034c107002a01ac034861d07ca027c0778d7b00c21b8c61840ef820e005403580690c3a0f9404f81170c1a08f46784069820e099c04f806b00d203bc6bd8061017e1b8c173811f0c0d03be13381170232181c06fc23d05c101a603580f7020e005404f84af07ca13cc3a0801101be01a4701831104f63c3429f84a11af63994565841880d3005425783e5002203bc0ae8d7b00c201a2077c26702de323437182151b9a08f40cf8afa81bf03dc2798015002201ac24783c90bbe17740a480ef07ee2fb406f85a0820f027c03585c91519027e035809f1f1a041a098c3f70b41041e54a895e813f36b403582df0c3a184430f80f7020e38a4666809f02620da43698be282632ab4098800b000e00621b4cd57086624f204fce290096333404f42df81ee01ac45281071c52333402582df013f25f402d809f1ccd0b7e441837b15fa29ac3498433001e1b4c49e40f780d603dc38e85b70b660b7c0608aad05b614742ff806508461a9a16dc0c108e22ab207bc06b05b6185c1b48b1101ed0f561ea87989287360c6878941809a36021b4c06b05b6185c45280f70d8e1134302851d07c603b207bc2db01ee01ac30b833f11050b6e035836900ca0b6c38e85b50b6e16cc02f80c1155a1474227870b8bfe1a9e2a981d101ce329a284c4310a110b6e16d836900d623b487285098da22b5216dc0f706d244dc655872305b6017a1b4c06b06d21c742d985090d4e0304238c70b189d0da607b8f8d06d10f164eb8e1f131d0da607b806b06d20cbc1968883078a46121b4c06b06d20f1423885c9897212ec2e4447180d60da41e280f708e202fc19e918488e3333407b8369078a145c2ff8d831f810f1623884b90976016c1e2447180d6187430880f708e202fc06082dd1282335c77f8a7488e301ac30e851d0a2e113c219855301ca399c02d894086d303dc035888306d212bc23888a5897212ec5354471817e01ac66689430a3a0e342384369817e25f402d84bb06d1220e2d2805715a2181a1b4c06b0a2e147422784330aa629ac0728e66847b088437140f7847a0dec035861705be03dc36384050c0a0f8c0bd805e85bf16d4169c5b71fb2089a07bc06b0c2e0b4c3c482df04ce2edc00680bf05c61cf41b480f685bf1e241bd806b0c2e252453584b914ae17fc45285a5001e0f7c12286c91a490b4e035861705a6099c5db8883001a1af405f82e3021a01340738d0e821b043407b42d386f601ac30b894914d612e452b82df071a0b4c28e86c90172181c2a9821108ba115438a4a6b805a00bc3044a578a2a145c05f85a5071a00ba4a4c37b152a2bf435e8d6900b2355c05c912f166d0b7e2ff806b0c2e1824302802d0d92258c25c81d1017e33346c182e4847b01ac1bd8509047a0b7c4a48b6e92d30f8c52b494980ca17fc3088405129236942ef85dd022e11640e88d3292931b442d48e0707c6355a284c06b0e3a16d42db85ab0a110b7e872823d00d60b7c1bd8a9512923bfc57e80190c3a25a24a4c61115fa1a446ef91e10172359439086530a3908f60358aad0d4e08f45648b5b14d523b623e847918611a9e556806b0e3a16d42db85b30b5623b4353861f0e2d08f6035823d09722ab44a48a6b99e217224a4c23d155a01ac54a895f078b12e4035912f005e355c1e28948847b0b7c556806b0a2a145c05f8b03230a08f423890d70b9108f638d8f63071a0c2c2578a6b05c218448e2869904792c0e28b80bf05be2ab40358cd7203e0c2c6a4802d005e355c02e8609078b46b44a042df878a0b7c0358b0316df2dbc8724b938e8e451a5b7ceff1ae92c0e1e28b0316b7019403184b90fce1452588c17b08092c0e556806b19e2017a013c9fd13d626a44c78027144d2b2655686d119ae16a402f43c585be01ac1bd83c50e3a16d42db85098d4e2d8c5c9802f00563de21e2c37b05be01ac1e28eff1592187457e84af07be11c42e48723110614247dc86e295fb0dec54a8019001e0034017894895930b7c1e28eff06f62b2457e918f07c92bf6035918f08e2172439188090a122b143714ac986f601ac54a801912d3003c4a043c586f61e540358969078a187439e84af07be11c42e4872311061b8c6bc8bc30e3602e4170827b01dd12be3048605043e1b8a1e2c3c507ca0e3425c8514878b12bc16f89690d32) (q (ReplayFast.packedGroup 6 0x10c33382fb0fd22314465887b0f5e01145079125122e260a250cebd20f10a2e278891f0c520ef4804812f1605012601884b300920ebc14590fa86f327544c68a25137e2efc4d3428b86822a34130921480930e7c01884f10966012483c4071800a2a945468b4b02463032018c4a50ef61df421684b300e228bc4ea89e907a600c44c58ea7137e0a2c32285ad134e3aac17688cf09420edc45e82bb16dd0a2e03884a50062262c4df877d13d228bc1e9877b085a12cc14582bb16de12c2145c9d5157e128417689a6806312943be807114321dec51e89e9092228bc1e9842d13aa28dc8e3854d19521a944438d9f073230d445080311fa23f3c4c682250c560aec5b781b102a22562038c4a50ef61df421684b300e2061475383790c8a16b43918eab0c760aec39a828b15a2389460b805d21063aec49280171076230c1cc82f5092208cc40f8e428c770de403885ad1d5612cc75384a5030a18ec3b68769148e363a31dc4b30b5a3aac7538185174e0edc9204379896601c475384a5030a1dec3be842d0c760aec39b82b502b20c5c33585550ae215cc3b4892f1632147c7478937183a1c7c2dc924100160de43338c2d0de2266c4ce8995206e25da378c74b0fd226d476d89788cd7129415a84b31d4e0aec0ac877b0e6e0a6c0c2842d0a72482c66b851f04ee30b417d9243118a200c138874b22b914e629c842d096612940c283170ef6138c83c8e9b1d56147432a864f0cb61de40fe834704a918ee03884b31d4e12940c2877b0c7615c43b48b6f07d219ac4ab86f08cd7158c378463b894a1dec2598071030a18ec3a08ea70cd612c455f850700962094378d15b248112c6252877b0966061431d87410cd63a9c258825918b2368c3d9466b8966482c26a8cd6896310b4252877b0966061431d80390efa141c027804b096220941f390c90de219ac84182928de30d241a388808c7718ec5b78004830b0d04206888f182e1bc2038c071030a43ea4acc507029e06c40fa85e48a0f12cc7ff4185885a12cc1a08261030a03041bd8aa90ae213044ac909b22c106161a0850680e310b4252877d0ef60614024807112ce0aec87d8b5986822d625b7c5710ae634b24b3c2fb1b3e402c3a38967130d01262598259056a1c8c6358aeb024600b41ca8ff502e20e2c2338b5b18fa012428a4b5b8ae215cc007498b89661034447898b162225c25a8c38524152c4625985710daa10c4205851d0b7203b254bc00b001e00aa4c5c063152d21ae248886b113e3a1c2c6898b183d1fd62d68cbc8a7312cc6e88e8f0a7119ae3bc80050cd6305c23e851d11762f92335c88112c61fd20c2c9d1139e19ac0c24b03896613c475883bd197a150c65b84ad081d2bf62788b66913b15c457e44d9995a162a252c4d914de129425984d914de22743ba8c1715fb15cc8b7489d94de0d248da8771000a1b5439e800b051636d45f2471787a6124444e44a58d12129460b83ac894b103434484a50e2e1dc2252c6d50949174676e85d10cc12bee2b1916100b92be63a587e91321174676e85d10cc9136626c85710eea0d0487d418593a206144e74aa3875a45ba26ccaa309b243ea57ac5d100852a8e7ab84b3154643aa568c3b71c4a1ce483c4ac99e7e0b92551c0610442258c825494989e23b82038c071133d06164e681851391237e2b88b84885b1dfc2168571170d10b64a4842d0e3e237c3bf800b06721dcc4b18bfa94af18a457a494991be1dfc25989490ae23d743b8847d17c910b621684b3220110b6755842c92bf1a64021442d91be12cc4a4857100be10b47ae8be49293237c3bf83371d9d243e19b82b91bd511c630b847091bf1dfc2b98fa0914b097c391485d8da223f2429c3e50b490f0656c8e2502aa013c1e0480982ea30e2264c44d071a169216bc6d30cc9043628e851501b618fa034c06b00d20b5c0318573068a02fc7ae8d4f0992164413382e312860c440864591817e0d142b9806100c6169c05184b904b6145c4a185ff10b90b5e034806b05ae185c3bd885318a211c63628e9885af01a4035880908e209841a0848f05ae004c060859105c615c41d6904f081a0ad413d448f868233c216bc06906820984035848f05ae15c41d6904f0e6a3e6a247c06900d6123c2b883ad0db601740be85b50c0d2026034806b0efe0cc47ae8f9b0e2f15c41d6470b93aa26344f4903714311b8e00a800d07ca1b6c4a346c98cd23bcc79088788d4f05cc71245c98db601741ef8da085af01ac30e861108e21644034853f0b9216d4113805f05ad1726238859100d601a429f85c9001e47ec02c8ea90f3a327400b86a30d9e32fc44c45c980d644dc02f8b6312d1164603580690a7e004425d80c1155a002c28e843108461c2a29fc343191512be4f78fc513ed12864ea898d18de27a2247c47100d201ac247871d0b6a16cc2d58227002e230c017802d0056237c02e805f0f3a182c3518cbf10e61c5c5d8841308aa12b2247ca6b090a220c645800e890b1b641f1860488e301a4264806b0ad21df45c284a487f7001c38a427b9282360c66c406980d22be403540f7842e06a2034c06b00d203dc30b823d8f122c1a0cfc06100b609a4051416f8a22109c5eb406980d201ac07b8617079205bc5db800d01ea33c20b7c06b00d203dc30b83c9114a33340b786bd1c6a027c85380b9033e) (ReplayFast.packedGroup 6 0x43ec29c85051d1e15c418a91211f390c56022857107d20c5429c850311b615a42b985f90c7a002a29cc02b0ad212cc29c86f08bf3226400b88c310e6217c2ac88ce8a730c542b48045005612cc11791a7073238dc1db901720d90c5618a90fa86d300ac8d34315805601142b4855506d2147c18a872714fa22d445b8ab510e2471c2c387471c2d0da601580450ad200ec1cc8368870b15cc2b88b5b001a16f218aca351476288c334831486d3367c18a8727115e22d45b88ab50b86287451089df1b16287a18ac9e7146a285c51d85f9145909de05e8846808b12cc38280450a7a15a459a8a5d19ae353c07883e500ae23aa022c7050d9e16cc18a8277008a1514489833b030e45341b440458e0a011413b8d4f06be1b3c2d984b314ba1bf41f28369891a181213bc70509662a6436785b3008a15c42b9893704ee291c1f29217091a01f47d643158e0a16cc02284b3062a353c1af920b06d210741f288eb0692015a1b4cd4f0dfa0cee36787711a9e16cc0158e8f10420e143cb833b00b10c5638286cf0b66011401585710ae619ac49b83690b4a0c5429c45a58d9e16cc2d2843307ca23ac02b821700121c0432f45a58b660b5c6d4821900110da62b885730dc61c142d986cf126e19ac022802b096616941f280130866310c1b445a591e616922eac7b31bca2ce2264c5b50b6e016a246c5d500850e1636d8c8b0ee20ce43cb4315896616d42648da123720e1418a40fd916e21c45cc8dc324a2245450c89d50b12161c07e848d1c21207e3c18f8e8f672dd46e1912b14491c1602290fa885b1b6c0b98607085a182a13bc5710ae61b8c2d58277076e14e2378c03b0d1323048a9466d947a286464289e88cd715c42b980588c8302542584045808a18ea300c5b512d2003a022c0450c8212cc2b885730dc619ac74785030c020eb431ec3430c7a0172300c6c50b6a21245ad8b4d037a08fc3808223008618041cb466b8ae615c42b480450c821b1401584b30cd6016457a88d28cd700ac2598d1f0e023062320c63b096619042d58a8c8c8315c4022802b0c8219ac8a8804315ea32849198b5a8cd715cc2b883ad005615a425983431f36234c327ce8f0a8614140de8bd70f2d0116022863a890b16d4242463b8a7e2a941a082610db22a041d645fb896616ac11785dd15861c8c6d28f6304d229aa2a6c4a90e290fee74785430a0a06f411f84a907f60b9213bc5690ae615c401585ab1586178429c85a50e0a05545ad8ad702e6423a022c5730ae20eb436d817d04ee181a01dc02b0ad2469a018ca35142632144f1402b808a00c430e84b3125600ac2d986cf1ece2a62015d0fb008a13c4018861d0e761df47f684b3219e15342fd802b0db22a92015c4b305b600ec1d7802b005e114a01dc4b309ba150c01d84ad07be103a2fdc54d096600c4867804509e2187439d85710ae61db43b48e990b9209a406084c1213613722a6c03109662a6436785b3111e10341348b111aae2d6c79645398ae215cc42944f982e6182a1abc0fd06ad12c612d8d95061e07ac1734471871a3682216c5b507c90f0e3bd8df6851716242c380fd1d8109de30585b51ab101263628ace808b00c4259828b008a16cc3678a991d562a346ab84331b8a24745448e8f12ae1f4a022c4b300620a2c02282bb056a01242d586111d562b445354049808a00c425980491dba09dc21685710ae645341e1804d0a8610ec58c91ff0e6e01c21e1c3c320222cac5ad442d9dba2d4490585b5021a41ec3918775051a1cd430442779dba12cc018828b151a16d4808920b0a8615c42b9901703af01741d64049856a0aec2598031051610b4638804903ae1cdc46f8071096215542b98b5b001601dc8fd8a65193a1e742388276896300c403888df0966141c3ba804f009613e20ebc4b300620a2c0ac84dd09c641e42a18e9b04ca075c2b88573001612961a38a6c83af004c21684b3108e2b1c0328acf03ae095434c917c80930ad4018834104c2012439b88df0d1201c41d640498966137483c84c106f501162598031051600e402285ab0c2231947558a6b0e7a0edc7128b6f12b1011625980310cda0a2c21680451dba012426a85151d4244e4252914d0e7a16943b68dfa80933b944af8740808b12cc0188b59007219b4145842d008a01242b88573094a1cf43b68769251605f47428a50894b15cc2b885550c3e185c399807116b601dc8fd8a65193a1e740058277a06e005a038c3471f3501262598031051610b47f580710e7a1dec34c818504aa012412c8467126a31f43d94049862e09dc2834045806212cc3a08049008a15c42b9888b20f10a2e13190d684ef075c8a2418582ea4172038c0310e66237c3ba877120f6074c1a489390799012601884b30e823674022907904b231f486b87b2808b099475585fb052900c6252877b0efa10b4259803109e2400c1458049030a2afc022829b0e6a4024038837914ba305c28f8321183a09dc250c9d5131a28944df8b21134d09de13b8c2d05f6490c46587af0e960d5c07f89b286f33ccc2294071808a402425287350efa1dec018828b200612cc0248abf1d4e056427890790a7210540098dbc808b12943be877b00620a2c259900300922afc753818509e210b43a080710ae215cc3b6928b09420ebc021805d0cce3aac3278b190a3e30741bc8277185a))) (q (q (ReplayFast.packedGroup 6 0x7cc21b8f7101f907ce3cb804f17fa35ec02e8269018206a444982171a5d05be25983af07be16d43068397042e05ba0a1d081035103f680b81c700b9005e0158017231a005c07e802b081a0ecc022cd451cd9005e0f980170966191407e401783e603f400b81430a7a335c59a80450966095c002854d059602f4349831500b51536022801704ae001407e81f30b5a12cc0a1853d0a2a29742a686d70c9625c466e8e930bbe2f44153812b115e2dd4572454d828612cc00b853d0a2a095c59a81f301fa29742158cd70a9a46642d6893b1bbe02dc2e0d10300b915362d689711276377c05b9103119d095e00b814301fa14f42598a5d166a10341b441f3896603f40a1853d002e335c59a81f3017a016c2bc8017028612cc07e853d19ae482c3c641f3802e050c259853d03e61ae407e41f3828603f429e84b314ba09320a1c01701fa011401582570d7e024434b814303e615342d6868b0f221c0c1dd8d6d0bbe197c5278dd11276203a0f9c4b300c60f9c2a28e8f0a8635a472984a90e2a07a40f981f114ea325402d454d8286095c34b80fd0d7e005c37185451d1e35a42a6810d9ca612cc0328431021a017c3308dc5012a203c3e7414381fa095c35f801702861de21f3ccd70a2a145c21580b31ad248aa0a1c0fd04ae1afc022802b01221a5c1f3834902850f9e2d6868b0f2238842ef865f0e2a203c12188fa8287050c07e801704ae1a5c02284b30d1e1c9c45788b5169220d42a68a5d0862043428f83e718a243243c18487173246dc3a5899113560f4c1be8af90b820fba2a6c2570d2e0114015809101fa005c35f86e30a8a3a3c6b48e53119a03f435f80170a9a1de2371c4b30d73335c90582508a9b12cc1af821324161bf42a285431ad21532347c14304ae1a5c022918a8287011451789e907a61c9c45a8ab50286095c0228a2f0be21ae40af80fd002e1afc259851d1ba210cc3478e5300e6016a35cc25701fa005c35f853981e21de20a1c02b01fa005c12b8045145e1c9c45a8ab5115e2dd434b89bf01221afc0a18a250b5a1a2c3c88e210bbe197c4b8904711f5050e4f483d312de1b9c321876311e217c40af820b028625c4230889b0d71050e4d3814313aa2f7c0958b13048614e234bc0fd002e249a344c1531c8919b62d68ac287671b542188ad51621095e1d9866d0d461a2439388b50d2e095c87946b38d4623c234bcab524b91a2602283b3252119b601580170211026604c8fac87670ecc00b80fd01a619b4198830b152a352458883ac8cdb03f41d9866d0daa1c3a336c02b002e1e5c55043b38056005c07e81d78dae042200bc02b002e03f468b840d2319005e07e801701c203f42b4866d076615540eb90f30aaa2a1433641d78e4e22dc43888b5106a28644f48a3d07a612445b683f2802f00ac07e801703ae1acc8c641d78e4e1a5c07e85710ae6075c3368689076643ca34bc555115a23645e5866c8d1327a44b883d30e4e22d412c8347156a21f414c466d808a28bc07e918b076715cc2b8824d881a0eb20ebc3b3073203f4022855503ae19b4344824d0e4d1a264f489d5137e269c1e98b3305420bb494a466d939a267c517824d16650ece07e85710ad2005c35f8045005602448d385451d1e150c2818d69095201e633081e90e29005e015856901fa005c68b803b8f2e29ba00bc02b0ad215cc2b8855501fa1e5c00b86890cda15a4015803b0966234c39388af16e20e6407e85710ae600ac2b48797096601e43228ca480f329bc07e4017805615a42b985710aaa03f402284b3081a1bac5ad91fb0016327403c801707a612443938c85116a147c41a83b2807700ac2b48797008a15cc2b8855501fa075c3448697007619b628f866d2322321491f46978ad2011407e81d70e4e22d441a85550732093494c468994de3272081ccdd00ee040c74941d78ae615c42aa840d193a01e403b8e9307a62b9c59940fda1f612cc07e81d70a7a2cd428a80bf04c22a941a08e5a8903054c34b85e483af00ac0eb90b287f7092c74743b387de0e64469424b86820eca0a6c249029a06c20ebd0fb0056011407e81d71d1e150c12583fb06620dec1859129021209844818f151b961a8c37081c10a16120402f88db1b3e1c9c45a88a317250fee19887830ee9092e0eb8e8f04960d041fd4539807206aa1fdc0fd076709845528f2f0d9a1b2c1b4c0bf0759092e0158797068203f43ba41d783ae00ac259824a83af011401581d7012212cc07e85170a2a02e41b484b31dba464c7c5869b062b16c40a485de84971a241b441d7896603f428a802b06d2363408440fd805642cc18a8045005602442b4857103ae3a3c2b980fd0f06092c29c83b31a4903f618a8045005602442b481d71d1e076428f85550dc607fc1fd80fd0e4d1b8e2b985710bf32d6c00591bc87f715a42b886cd06860fea0ebc1d7005615a4259868911a5075e01581d7216514e63668783048a34920ebc3150ae615c402281d70f060cc468f8773076701e464e82578d462c520ebc5730ae212cc01d8e372136405c12b83b7045e075a12bc0450966095c12d8723070a0e2c2de812306860a6212bc0b9062a011401580910ad215cc2b8834104c219cc90783ad0ed2095c254853900a1095e1cc83b31282071c12b4539847e349438a876d0faa40720e3c267001a071c89082e0862b) (ReplayFast.packedGroup 6 0x3f6121924e817b02f42b48017166a13b407e807b1df103f607e84b3017a15a429e85150856005c7748b3519ae04342a4849b034244ca086c0bd0ad212cc07e853d002e2cd477485150856335c74d8548817b03f400b84b302d60ef41dc80bd03ae109c12f8095067612ac1288c05001635fc36a810d1d1d094607e81d704a112ae1c886a083af02f400b816b077203f425985710ae6075c12f809500161b5c0428511016e01446f1839183f607e464a41d78ae615c400b816b075e0ef41cc802b03ae2c9468b41d781fa005c0b583af09660eca05ec391084e03f401584b303ae02f408441d780560e440eb80fc8677103419d44778dae238a1c8c0fd0ae2109c2b9800b081a005c0b583bd073200ac8c6847704ca0e4425584b18e962892255c649180e12ac58981390cee268a255c98d0cee262223bc9bb137e210c4da44278056005c0b583bd075e0e6407e84b31d4e49a2211c5730ae216ec00686d7126d0ece753805c84ab001c73a42278bd628ba0b5c42701fa05ac259822704aa02f636a800b017a147432a8eaa86770ecc6a2800a844f089c25980fd02d6108c16d802b067609548b784270d4611dc1e5856309373a9c02d447788ee1c9c8c64477916a2ad42f59290884f00ac0b58108884703f40b5825507661c3a16dc06308622f9212ac0fd04a300ac0eb422782d603f42598a5d19ae145c113846722c209541b482510af2016a12ac061081a030a113c78d02d703f4113816b0a06095474785450b5a244c6ef8e450dae12aa12ac02b0ae205ac2a184ad044e03f400b889d0dae24dc38f85b3196e0e44347416b844e03f4259825505b6119c8b08fad237210cc2158b830e06014434485730ae203f400b802b0d1e45bc02e81bf0b7609740b5439182e229bc5da879685eb0134025893d0d4210cc92542db844e15cc2b8802b09660b6c68b89711d260bd432743638c5a3fa216dc0fd044e12cc7d691b908660b6c2d6872300fa170216dc0fd0dae095411384b31f5a46e43818b830866005c01585730ae21a3c16d807d0dd50b6e2598fad1d3602641b1805c84ab03f400b84b30b661b3c33582db04aa45842bc8d5684ab03f42d986cf0cd6089c2b9825486c7012c34a922e85b7004c219870484ab03f436785b3002e00ac25984dd1f5a2a6435391b900fa10cc02e86f102423642113c5730ae2093407ec017096603f429e856909da2cd428a82271596018c24d925b0b3d089e07e8891002d071e841829881fb03f487d41c18c2616ac56141a588f20e3442341a3848e14e2097c04d084e016c06140fd81fa0d8c01590b30c7603f400b812f075e0ee46cf81a31d1e136c2588d95018204ac0a38c3710b5068e00b83b9075e00ac25984230a2904be31d825b002e1a640e38e8f0a861a7c097822701821902097c25b061e0b6c0e08147001a0b840fe8eed1b2a0cc412a81a309ae069409742278c76096c0e38e8f061e0b6c34f802b01fa089c00b853f14b2017c1c88d1508ee4744347453f801e452216dc34323f9071e01580fd0c76096c25985150a2e02fc0e3804f061e0b6c3f3842392c2345216dc71b1f99071e2598517017e14547d6916100561b7421182db2242071c184905e85b73d8c46787470ca1089e12d802b096614fc39185b70b6a34542d386d905b625c43a3822686c717ec00b83bd005612cc084826106821c8c1b186e106f6127a2fdc017077a184c2fd469f868a02fc797463b8ed2150c74780fd005612cc31d826106821dd439187971ee2372c48182990d3e07040bf463b81fa18ea3b4c4b301fa145c05c8515155a026410dcd8d154903f687d80fd068242d207ed0fb01fa12cc10d8573002e0ef48b0857104b60eb424f87228437086c87d464f854e426210dc0fd0966005c1de8fad1d36146c32785730ae20d0c10d876904d22d7c72f4769877a3eb474d82cb1e29086e01587970435193e2b98571002e2d6c00582cb086d086e00b83bd0686193c10d87728d4f184c5d58c77022e1a9a327c1a90c9d1a9e30985ab18ee1a9c03a45f98c0e1c7c0abc347053103f601580fd146a00ac85840fd8ae615c42fc801701fa1dbc2b9857109661b6c3e78157075e0ee471b883b0ed2146a41dc8bb00ba0974391811d168e209670181c68ed343ec10ac25b0981055e3e7802b01fa1da42b98467042a1dbc2b890fb04b6055c12b47cf81fa1dbc41287ce8c7b14147478f9d0c79209685a90fa8f9f03f410d876f0f9e06a487d47cf81fa005c3b785730ae21f3c1cc83af0772017487d8267038e3dc441288af241e3b9a412cd9f16e2170c6d98d2a8f9f43ec07e821b0ede193e7d68e9b159103f607e85710ae6193c008801300161ee631e90fa8c9f15cc2b8864f0f672d6c8de464f81fa193c87d470583e60f7a327c02b0686193c3b94703871a36f2222c445087e161a378c62102e617242db86068dd70d1c83e46e38eaa26fa35cc58714310f7e1ef83968d2f0d1c149907d058901c63cb807081fb03f487d468f8c72153601b8412859701341dc809881fb15cc2b883ad01fa00ac12d83430ae615c45a082578f2e397a0f9c5b50b6e017207ec1f301fa12cc12b8cff002e15c42b98f71038e01741d787b90131095e07e80170772013c02684b319fe35020f9c02b02df0d0c3cb877281fb0d0c2b98571002e00ac3b9879702de)) (q (ReplayFast.packedGroup 6 0x5bc4b18d00805f1c842878ac5225d00ae4fb89d91b1627ca00bc017017a00ac2b4878122e500ae05e802f0d7e020435a802f0056005c05e816b0102030c08180d70d7e3a3c2a28d6900f2394c4664079893a10c403c4103896600bc04080bd0d7e0f9c0618a5d001a2334017808101af249c05e40c3810202f45e4802e810300bc04080e1017902062b985710aaa00ac00b80bd02d600bc35f80811a2e2d6c74c91fb12e201dc6de800d152e3a641568c5b01fe1cb445788b711722dc443887af0b16121c2098ffd07320ef43ce85c30cce1d7c6ed822506b5020601780bd01ae12cc0408017005600bc05e816b1dc61afc2bc80c3075e017412f809509c249c46b48051047e376a061c4b30af2103400b84e522c22bec8dc85c90e05020601780bd0102030c06bce8f0a0637b2040c0811139030e2b98017005e030c1d7810b01020c5c25980d7023a0eca06bc02b002e02f40178ee31ad2014491e871f0d2d030e2b985710056005c05e816b005e1afc04080c30a8a3a3c21189130a0635a48ba8ded0cc2345c02a8971152e203c0f481ab0639030e040802b0ae615c425980d7018629bc01740c3810200ac2b985710966030c06bc1031a2d030e3b680bd01020c5c2b98017005e3b8c35f80c301ae35a402891bb037e48f40fe85ad01fa056208ec0b71d29035e0178081096613948dc809308660eca061c4b30e1208fc8dd823b00a2017404984e4810315cc2b8824d005f0204017802b002e02f40b584b301ae1514747854301860ef41d784db023a0964625825514be048c36286cb0b7a074c8e74123817a005c25988e30ef21c54889849d09bd030e06b8e8f0a8a02040158017017a05ac061869b0375030e09180170102035c2a18e8f0a8a00bc01580bd02d612cc62580c30d8a1b3436584df06921dd437f8cb7081e104c26b9245006d030e12c85430a8a02f400b84b311c61de41a484df01860e7c04a8ebf037a0a3c3fb40c38a8a12cc31f849d0a863a3c5f280c3129a06940b881470826135c097d1c9006d048e06b8e8f005e047612580bc81af0204017802b002e02f40b584b30a2a145c06b83bd1596018c09188c1025e22ec8af890704b2312c08e8286825f230425980170a2a2b2c23c8d8d077a30c48148ebf246209641478932824712cc01785150436035e2598081002e00bc28b8515005602f40b5916108ce035c36286cd0d960da437e8123158216c42d7812f2399048e12c8c4b05320e5409185bc81af00bc06b86fd0ef1020687d8081005e02f425980d71b1a0fec28a40d7805e2a92040c02f017a0f1c0d080d7005e00ac00b80bd02d612cc04085451d1e150c0ea869b062a2b0c2f285af03e225340eb86cb093a1c520ebc27709bd07560408e8f03b2147c0d0802b231a1c9c45781d516ea370c48a896f143228944df89a713aa316c1538323205e156c17987c883ab22e43d78dc306cd06f60ba8ebe834302f401783fb010105c624e82d881af02f401780998d9a238a040c78d005f00ac00b80bd02d600bc2b885730016035c3668e37010202641dc909b202e2c6405b8051047e0e446ed40818056005c05e816b005e15c42b9800b01ae020404cc0bd1d1e08fc00b83bd0d9a0d1c1cf817d0c16088c1fb81ef0e29020606b8e37002e0ee405e85710ae600bc00586cd005605ac84d8099016e014411f80810f061c642018b1882d7186404840818ae215cc017800b01ae426c040802b0d2d035e01780bd002e035c312816b04be458404a8e8f04aa06ea0b5c02f01ae15c42b9800b002600443dc80bd002e18943668013002212cc04c8fad012646e434d84370bca013c251904502a9035e01784b301ae097c8b0809523b1035e05e85710ae600bc00586cd0056035c2a28e8f047e05c440f8783067202440b5417782fa2d720b8c5710ae600bc005802b04ca1a5a06bc02f0ae215cc0058fad00fa12941cf4099802602f400b80c1202e09a41a182e3086e128c2288fbd128100be2b98571002e00ac0178399077a46c40b8802f813215cc2b880bd002e00ac23380d716b60154006802f152e05dc04884130946014424081a08377054c2f241a189660e1462541778d8a186430540d78132005c01585710aaa02f425981770a3e140c06b809103420964625834705261bac65b829b006e104c24381bb0e5a42da0ddc8b710e2370c35c41a1868608520bbc0991f5a12cc0bb91b9189604341ca805c82ef0d0c12d8293053209f410b82e0813315cc2b88017005602641cc83bd236202640b8c017075e0174086c34702ee098c14c40998ae615c43d98571017a005c25980990c4a127c2f0856515863a3c7d68e9b1e7e146c21b801502aa15c474784b31f5a3a6c28d8437002a02f408681d50d9a0d1c07e410d9d362aa204cc0bd0d9a005c01584b3013215147478503047e035c048810d0f060ce40b5c713000e41ba086c4b3002e02f404c850301ae00ac0488e8f021a463411f86cd0baa0d1c0b880fd11ae06ec0f786eb0356017438a871f07fe0e5a06bc1f301ad043605e80991d1e08fc28185050d9a005c01584b3068606f4260863d05ca1c7c3828397000e024438a83fd20f1035e1ef8b5d02f2017204cc0bd0ae2005c01584b301320b2c7d6804b1e7e035c28d8437002a2aa40ea810d0f06091419c88fe821b463436683470baa) (ReplayFast.packedGroup 6 0xac0368a15118e01e2036c06d14261c3403cc72700e322bc45b8b1d014101b639388b5156a035c018c747023a28ba017d0fb21661c9c015801700061b6c40f83390aaa22b446c84eb0796251c01780310b9203dc30540318aaa22b446c84eb0796020430986991b3e010c01890db15721d1c4d08ab300e100c64a3825b14b6030403c402f805e28cc3868030805f1b6c3a388ad11b213ac1e588af16e228f44f48ef3144a16ac74e402b802e02f2001c571002e000c366802b00d63a5c3bd8617043a084c5bf860b1a4a0ff45d7402ba1f642cc00b8003020600ac0488555005e01b4393834304b602f40ff88af116a22b445b8b71163a2d245a988d910e22d0c275925101861d1c50989cf143e1c347a584691e8e320a061c1ff146e27545178a19144a3d2c1ec8c030dd60a4c14c898d0536057c73b8df280db030c2b98571093e15941dd882506a100be2b98571005e3b9c396829b16de19ca017c0170aaa000c37380bd02060fb40ff88af115a22dc58e88d910e213ac9288a7d005e14b47a78587088a0792017c02b002e155405e88af163a2d0c45688d909d622dc438925114fa0f2c5b8810303fe28dc4d389d5145e14bc1ec812d144a15c40918343005e0984086806d0532017410b83b105be0ba2096cc030cea1f22081d0b3005615540818726824701b424f4103915a23648a187472431030e3668343018206a45b2820f1c06128c38a800708a2405a05ec9f50e8e27ea03cd12f03e601743068397042e1444174406d8026005c060826904f6224a015d0fb068609845364003800601b400b806900d615cc2b880bd13ee274451089bb005601e451089a31df6262409c8929100a2a7c6cf85c480572794015898900f227441e88b95134501b600b806b0db601b205ec003017a005c03489b90e9628da05ec003002e01ac2b88069017a1b6c061861d02fa17e2061c02b1732367c0618123020645a2091cef30961040e5b8889f0e962af460f82331319030e4d589b3136a25e424886c8817b005c0018069199501e615a8259209d01b630885ab180100ae30f842c800742cc001802b002e155403689f50e4e24244b28a331426273c51488b5115a22dc45c8b53156a236443887af09d63d2c1ec83d704b20d1c14982990dd60a6c0af8987026a25740ee8e9f107901b60158003002e07fc2b985710aaa01b44fb890d142a27445158727115e22d445688b711722d4c55a88d910e21ebc5788f4b04b20d1c149807905321bac14d89bb02be262407f8253036e0774818822d17e2079a036c02b000615540368727115a236445c87af116e21c445a8ab516a607fc12c834705260a64375829b02be29dc53c89cd130a3d2c62d80ff046606242958d3123060784482406d8056000c00b89f30e4e22d455a8a7702be01b203cc34304b6095a036c25902ad00ae00182590949000e00b8003005628d450b89a513a60dac1a1802f147628b400b89f90aaa14bc05e807900d902f6442811c80db2dc41c1402b8006005c2aa84fd005601b4519875513760d0c017807984c202f2036c06d002e01e48aa85550e4e22bc45b8b1d10e22d0c92880c301ae273c3ff89b881af1d1c85f4079837226ba036c34300061c9c45a8ab500da2f544cf81030bd901b600b85550e4e22dc43888b5114622bc58e8b6b000607fc03c89f51426273c5148e510542284c484870d146e161c03690051d8102f63918143093d01e600b800309fa15540158727116a2ad41a18079023a273203cc343054200bc1308723093e0304449808505d6425a015c1ff01ae01e439388b710e2494445a8ab5114622bc5b8802b132e2684472899b17aa328c4c9899f133a17cc2f68e3d00823d2c1188a8f14e100ae39388b710e2494445688d9116a2ad44578b75163a2dc401589f51212284c4e78a1f145226e44ee8e51054200f2015c727116e21c492888b5156a228c01580bd0eaa26d205ec727115e2c745b8904117ee02f48aa40d78e4e22dc43888ad11b222d455a88af163a2dc40ff834301ae27dc4868a151466268c5108a2b1ca237a457886751be5035e39388b710e2494445688b51146035c4cb89a111ca266c5ea8993133e26742f98e3d14c23d2c1ec882c81af1c9c45688d9115e2c745b880d713ea284c50f8a291ca213ac63383d91bd2234206bc727116e21c492888b5156a228c01580d7143a047653b810382be340206bd0410e4e22bc5b88bf7163a29f405ece51083d00ae4f789c513e227cc1508f6f0d4a389a001c0bd216e02f436d802b002e000c0be8c768007000c03cca330eaa26ea001c5550e4e22dc43892510db6000c0388079018726843aa899080f31c9c45688d9115e2dd458e81ff00f2242450f89b913ba39442758133027637a43dd8a7b07aa294a03cc727115a23640ff8079116a228c4578b751bca030c48089b51396260c2978e1d025a3b043548e18818741043aa8be880071c9c45b8871115e2dc40ff88f513de27d44e2899713e2000c33a828a817b1b6c0b740818c4213e2038c8ad11b222bc5b8807100f318840b984eb0796182a001c727115a23644578b7107da23d44fa89c5132e27c41508f6f088e41040998e6f000501c65098a0f13362a6c4c0402b802e155403c807106d6180c39388b5115a2ad446c8ed7220a450c1768f99005501e62b985710686))))) (q (q (q (ReplayFast.packedGroup 6 0xc2b4834506f613243bc86a3017e1e143c08aa9151a037c59780d11282367c83087471466273c7348986813300c405e80f700560a4404c40f7800615a446f83cd0ee102f60018781017a026651b86e3147a28dc51786a501321c9a05ec0bd21f503be00185690ef20c8484589bf002e16ac020898d05561cbc45c87af1c1a42344d382eb04b2312c25d913711da052c2038110817b00c40018a370f0a27543c0856906822a94130837b0d461b644b880bf0d3e13241748bed0366034428c8a491b3e106c457888d0c8d01e636d8770806343ec001856911c6087c1a38d00805715cc68d4003802e000c015803100d601e436780ef1c0e016400b806b07c202f2077c017006201a4015800300d601e402480cf8b66353c02c8349086235d43e8885c817b005c03585ab0c2212142028ad91d562b32040c61f0f8d01e6018801700d243ea01ec0bf108d00c6001801700f202f4018836b1a9e1b3c3b8803d01022da201ec079017a000c00b803106d600ac02c4031817a01e432180170056000c27e80310daa305c3b8835f066e1e5c89e8791010203bc38e80ad019e199c01e874b250226ac5e38af8807b27ec4b789151432275451789bf144a00f44d340ef88621b5400b82db14ba14742ff80b71ad23312067c4310daa018c332841d030e203c25d91cb022100f639388ad11b222d455a88af16ea2c745b8803d116d020621885b315a620846d488690c0d00c600b80bd00f200ac001803100b2049c19b80cf0ef21a8c6658005252203bc8c8852d0e961c9c4578b1d17b202044c840ef943226fc4b88a3d0e4e22bc45a8b1d16ea2ad4077808101ed03be76f85ed0bd626340af83cb01de1dda07bc9a71ca2228c48a896f0b7e1fac2959247054e02347cc8c81073203dc178812b1a96395a040c6450562349a018c0bd00f2005c015800300b2049c19b80cf0ef21a8c39388af2522332c58e834d000a00c43a58727116a2ad44b88a25044e1cac2f683cb02be03bc3bb8080806300c44d94127800600ac03c80bd02460d7c0e983491ed9048e3bc8fcb0ee900c64df928100621312067c783249100c64da8727115e2d245b892431376033c018403d8542394401e8bde823b0e8441e4111968e066a084c6a31521040e2f685eb02be0f2c07781c680b3353c36785b306920162077ccd70ac6147c66440bd80f200ac00180a18682305c54a83ac80f342cc87d80bd0142000c19b877901de057c3518727116a2ad42f6807881df098419b8298814300ac05e8003170e03bc08486d90142370c08140a181420eb2081c003017a03bc0158b8702121b644b890fb01430cdc13080bf0142028c0bd8d2e81ef2adc13a82f1027d034628b80d10a32343c390848d08a2028c71682e881df1b143c18770817b02f485940c3989617840a59136817b43ec00b802b00062a941a082610d461dd43cb86f90d8a1b2c1d68591017e028400a82e912860c441f58119023e049c56d8b4b09ee02f414d82b30e5a00dc45788b512da2c7455a925f1e4e415c26183a70b2d028605f834505c5026645a8ab50fc10246416835480e30824337406f9dea2d0c37786ed1f2e20b2036c3450ef101060ba908e80770e8c3e4402b802e00ac01d806a8057005c01d802b06d61034859402b800611dc01590fa806311a45b0830103c21d2c491402b8056000c04c402b802e000c01d840d068600ac038807914fa00c4519840d002e1c9c4578b1d12ca22b446c8b43116a2ad445185bf00060d0c0ff8af111c61a8c02088f100de01b2018c0a10e4e22d455a803080e30b1c0ff8d9f0e4e22bc58e8b49168601e453e8091069a01c44b2928f0e1a28dc5198a1f07521d8461b83011f261002038c07101431d1c51e40718e4e22bc58e8b43116a2ad43528a770e8e01c451240918686417a03cce3f145d00ae206802a80e31c9c45a88a31dea22bc58e8b71208219a460181110dde060c0ed82350f7a1fec72887df027901be3d28a53105601bc663858103be38c201dc0031fd500be2d58fb4800715cc2b88aa3000600bc00b806b0076002474b85b30dae10342b9857102fa3a7430386110c3a1cd41f28eab209e10cc8ba82f5246e3224677403b802e01ac2d986d70ae615c410e8219110623ac332861d17f100be0018091081a005c017836b0aaa03bc01d80710e4d00ee2aa8003002e00ec017840d06d6024407781ff12de28bc48a89bf0e4e22bc4568b1d16ea236427583d907ae2d0449689a7131a39441528e2f0fd614ac73f8e5d05920582017c003081a00bc8c6403b802e000c206855500f20dac048803b0e4e27544e480718a5a01c201dc01700f2000c206836b1492005c2aa8003081a01e41b585710ae600ec04883470142030c37388af116a22dc5738b71163a2d4c43883d70c6e49445a1834701de3d2c3a5864301ee2cc412c8645131a0a6451282ab02be37a473b8e2b087903de68c89a681df103406bd1911431030e4d9928118b502865088b0f18b5024600b8003081a332a040c4f701dd01e600186d70ae615c42d9807902ee05f42d2860680f3000c2d98017081a15543cb8009043a446c475866707962b9c39389d3137a290427582ef1ab631ea017c727000622b446c85b30dae155427583cb1d39000e00b8003005e01ac3bf8f8e805f42cc0018377005e005c00183390aaa) (q (ReplayFast.packedGroup 6 0x197c32e8cc3009e32e20eac0030d221a4c65c8cc30cc9071e74787d2837f18ac15e41bb801615b458041b996a620d462b8d7107e106de1a4800a818f031c90e418984660aa40c441b39bc2114a0d5c2b5050506a64ba8ed11c85069615d873e8017003c006800b23e2000c67088ce8343185c71a417d82fa1cfa0cdc2c10059060e1e98cbb172105f63a086310f2905de3b887730ada23520b9c555243105c64fe852d148905be12c8e48813f349404f906482c320043934159800e039c2dc8459070e3344028415784760dfa070c003138e281c0708a04828f2554001897281ef03dc41341438466124401980ff0b1a21b443787ed1066228c62b83f30bd23f3a09fc48d18e104be2778ef8824f0ad4016409f8952013c127404b8096153a016c3c3024e00b4874809f01ae15748a0409f805a04bc1e1812700d21582016c121025e185c016812715de04fc04f83c3024e35ba04fc61715de0484093802d078604bc09f83270c2e2bbc0908127005a04bc09f8c5504b2049c772812f09ea04841e1802d10da212c3a5874513fa27043a384c51472021c2d986bd1296027c5ff880923dd04fe50c89d513f603fc12c858910da212c42b84c509d6021c1e58bff050640a46178930825f04bc1e18d930c2e048409f85b5212904fe49a82d3096624d485d8a6a826b11c409a844d185504d62db84c903e6017c74c412d89661c8a016c2b5024204b40978935026a132412c829502f600b425a8722827b374c5224135856a0484096812f126a185c12c888b052a1b1c0bd802d07c63682097c259101104b609382b501be01a41e1861715de3bac30b81270a3e0ad412c80df00d22bbc2eb8dce824f185c3c38304824b27a41d38a248243048430b82b5059904862d58617024a004c0938787025a2e7c090889509e904860938787024a1bd4090412d824e04942d586170776254c1db84b500a217746ce80970e6e13940038d0a824f185c18241258c2e0c1430b85ab14d6097c391877b1b59048635e85ab0c2e17746c68b9f0f4e0ec427a411d9e5e2cb41714111936626b463f89ba8213158c64d917482070d4c50640f7905e23641a940ef89c6106438e84b70dfe22541c740ed88aa1c7475840df975a282c50c852113f5034630f873c819f303c26340c390d22372056c9fb1416148458240a18aee000c2bd40218006008203bc4c5175a1484505407184b201c403b4091896a12dc4554077812e0ad45cf8bff0506176407384e680e3096404889d7012e01342778a1b01fe256c15a898f050601c41548e03141a158452289c10a4a162443a87af1746338a038c25908ce12342778a1b0122025c142873d0bb61e5403b807081230afc12c8dd880f30afc6ec407180f228c40258071056a1c7c38e809721260a0c2e9904c80f32e5c27883bd0e3a367203bc623012e16ac7f385dd0bbe0edc0a59039115612dc15a828301b20212038c9eb07a6177479585df07320efc1db898f0296014481c88ab012e12dc01983f1105e23641a99271141901b615d8fbb00d501662d58611080a00ba022c29f05f614a47db403182421c8438f84050c0e1b4c3258ea1001900ae0018665024a3714661806500c23f5200bc9fd15c2289a001c031000615a43be8771002e01ac46f807900d200ac8cc83cc806300c402c804501a24632022c059231a0164018840d0089016601880030ad20164580803100b201b4001856914de00ac3b886bf012101b6018805900da29bc03b406d814201b40018569002e1d2c038406d800615a458640598062000c3c0805901a23074018805901a2000c3c280c3185a00c402c80c30e9600c402c80d1000615a43c080c300da001439388af16e2033c00b80d1135e000c03185690daa14ec2188781015a2f6c47e89b50b8a1c74676812b0a2a14744d69133025e1672067c031002e016406180d113220bec88f406d80ca034400185690daa305c19085b3019e01044108bed0e4e01b445c87af0e9625e41ba89908187030c0018785055a2752061c01700061e043c280d10ad2305c4ea80df145e1c9c45c87af116a2ad44578b75163a00144df89fb06423e5476689a701da02b606880030ad21b5460b835f227a10c403185ad0c8a02b441080c30976176c5f6811081db000c48a896f002e27ec2b480d10a7610c436a84610f02289447e871d0a2a147c5f6803f03b20ea408e40df81a21b5403280030ad203bc06740d188621b54001856915aa44dc714851d22ea03b202cc0030f0200c40508059183902460078c3e80b300c400180a10f0a016461689d480b3000c2b480310142005c038874b000615a423b8059145e25c439388b5156a005c4fd800321161a8c1a48569020501c623b8059135e26fc4db8cdd00e2422c35182ad0e4e22d455a88a311721ebc45688d9115e2c744a288e91f2a2bc4037867d0eb60242038c727115a236445a8ab5128a1d8c19087790d462bc403885ec80b3353c1a380588143000c2b4840d014102f630a8f2a806300c48594077800615a4746802b00ed00c687d8031000615a404cc3410ee900c601890fa80db018c2d58c4b04b23aac89b814b11da0442018c03100da28a439388b5156a000c2b48341154a0984084406d8e8e0262018c0310db2000c2b48aa48063000c3c080310ad202f4370806d075902f60188099075a) (ReplayFast.packedGroup 6 0x4a2061c77d0eea1dcc36b8248816f29fc6d1805a8167096434882b51f8e094c77e409382e2286a03eceab1d4e016a02ec6ab143209044f44047816e016a017c003007e4442006c04700fa10c4325802f001a05e4059402f80fa192c218805d008e0054018869317da377c348868b0b5a04042b5802f022e024c56c8bab0c0a0fdc1fc85a08127184c5cd407d80ba011c018869317da00fc6ef85ad00fa024c33288690166018c2b3851901aa183403a847324fd02ce00a802e8127011c36882fd001901f60e482d680bb011c3498bed1bbe16b4259927300fa086c02e407d8d262fb42599273008e0054647864b001a05e40174047800600c43498bed007e16b4023805b19ae10cc7ba855501861b4c03e83cb14d245fa03ec563091a182a023c5ad1d5500c63498bed007e377c2d680310022004c25d80b70a2e49cc12f856b00d6184445288530e46011c03e878b0b32016618b80e880631a4c5f685ad0062016c25c8cd708663dd412f806b0c22057416b403180b21a4c5f6803f1bbe1a442d686dd016604bc035861100621c8c289805d0da2405420240598d262fb46ef85ad220612cc035861101261464218864b026a336c703805909e6045c0068bab020204c2049c56b0ace143402ec00b1fbe0b5a02cc01502f2016201fc6931bbe02e4089803f00d212cc747805d025e097c0498f3f049900fe1e18ddf017200fc2b58567079b002c145c261051500fe001803f218a017401f80030226377c3488667079a1d1450d817102c10f3605c80031e2a1d144d482fb13ad02160cc906715a901761e18ddf01721a4c02e403f82261a2c1e18ddf01721a4c34885ad147a2864520803f13f601762598e8f0a363d243298261062a0ba201fc9a70aaa02e41e68f1504c201744ea91370ece0a8428f80e5007e32141cc89e9010a296202ec0b904c20a2c0058d6b067e039c17486530436405c02e43cd83320734833866508f63e321e1cddf01720f0c0cc824d01ce14641e3c4311f190f0e6ef80b9049e095402d80e50976399a089cddf01721a4c3488e030226093432983c30a3a093c25d805a8787377c05c86911c06093412d88931ad60f0c00541138b5a044c88343c384b644dc47043bb8762016a1dcca3d0e9234340018a06876703d444142d989e20b621d3cb790be107c63a082c30f2907665dd836520c1056e1cf84f10072187c15d81751d122eec0ec81f102b50e8e4eb8a1b1c0a263a1cfc2bb1f750e560ba860a87230b04525438786fe000c872437f9b760dfc51b403b845200ec721434f869e275a1c2c3850546393a1c2c993055225da1c1c74514190dfe3a98a0a86f728f44ea8a19117e27a21bbc9a312ee266c0a1899486eb1b5436b800a84f709ec4fe436d939a280c51589f3142227841b68521174222fa1b6ca031422384c4cf436b87a61a1a1b4c8f114050d8e4948b7b1bfd0d7e042805a86a3002c05086cd159d0cee3d189a8864f0b0414143258efe0e72191c71506da1c420facb87028207d218ec7ad117d07d62b6800a817b16ac1608151017a06c40fa8151109d0c5607a80a085eb16c40aa42498ada0922117ccc1045d091e3ba8773048e0bc624180a084f316b43458e0e849315bc0054237842a46220ecc0150b6e38220d7c4ef15d1024631882f10dce06044b98ff920060aec52287890f0e27ac01c89d714360bec07f8091144e076451883d3035e17bc40d886d118a36141ad8e871e8e080c3cd87f9046d076610a902281233fe43c38a1b0f12275c07f8a4505f618c415d8741200600e44f582f101223a240d881ad14620894384824902da0d6c68e85df103613541df83b70b5a215c028805b06a6283405b909a812329140a280910e96270413088e1204506be7fc87871436291429985311ba6147c3c489d701fe0bec31882bb200627ac17886e703b20bd413c880516ea2ad440c835b044a06bc5dd815f171d09e609584b315ca09e44e08087151a174c27242f59ff21e244eb82bb0c623a240d881ad044a057c1ad881b110e2e3a0ecc0ff05f60aec4b9891903b23a240d881ad146208940af83d306b6205c2f841d981fe0bec0c0826b025622cc40d8d85064205a40ad81d910190bc6153829f148622a44eb42ef89e21fd2176c1450bc213340c642df8b5a17742ef867111f625ac23e865e84d3289c15d8a4504d609a42598d1284d316b444788e11c4a09a416dc3b700b50b663a0873f0c5e1e52169c4050c1238248a6882285971b04361800a85931ab419286ec85231c7432f847d0cc50a3e38e8e0304fa138422c84e285170cf47e441a9846621e433381a884f714845064001a052000213bca1b13ae22fc51f42758a8a01aa12fc4ef048a138473e82578126016a12accd7155a016a129c2b5059a054455d4251859a09647fa85ab1756177c22d8efc849f12e459b424d839a4812125c4b7096a016c38e83bd06c509162a390588487177c2ee8153077e014211fc7211e0108d60fc86a0845b1b4c005421999860864113c32f0015017e25d805d8972016e02d805f00ba002a10fc4fb09cd0876225865c843702cc28d421582ea186c0f9420f93fa14a450641fd888221e20f9c5b31e0907a62d98daa83cf1dfc58341e5940e1d2451e41df8e8240246f041dd8f0a3e3a0ebc4ed1d0106f61a38349037a002a0eac00303aa))) (q (ReplayFast.packedGroup 6 0xfe630286070796057c1fc412d84c204b21fcc3f315fe315a1fbc2bf0579033e5b88b1d019e171a1f4c5cf14610f9e2e684e286f713bc1bd874087c7098476c83e287cb339451743e389662a34753825501820a2c28d8f49001638e467b43e18c22380213bc27713d50f461e888930a2e146c1eac47b00150f4605f8aae87871c8426e43c19d3604720edc6ed0de6076c10287bc845f0ef431484f108321054239822e825b04b4034422d833216a428480bf045905760ae8c290e2906ae12c81aa877709242c2800a87633c4c6c5439d8d5e1ada11fc7730ee20d0c124407f8e4624cc11f807f20a63fca061c77d01860e1a1cac08d13d90e4630f8b8887131e1c2778742841717c410585ea86f7010c638437981e62c8a1bbc0210e210db6060835e86cf1e0468f82490ee10d7630d839486930c4c1ae8498866b0e646e0433386660cd4005402d805a09640278e40862f1e0c362839c85630ac45c543158b0e16242218bf485fb185401042f58c3a327c6fa42ef88f60c52176cb7f077a12243838f3885b713bc7e942b7917e06e4437407d8b6601f2134c4ef168909962bc805a84bf011c1af425389e237d20aac11702a9090e0a1880883730aa401985ab16a606e470a8864848318a45cb422f877a3acc2568b970bca013c17a40ed883210542398eb3095a03b45cb416f82de256c16685af00b508ae292855719660d4a0ffc3d3106221542af849683eb26fc88880031b3107a622383a9198d079623782050f35077e55f838683ab021c1af41d39bbe090a0e7c0c50e45072650c84911479017602e8a4480ef12fc03b4059818a01620abc00302ad071e00187d68377031412f41a38966071a0b0c52d02c1067e07981a2832702ec0cf40d584ba03520bcc25d072105de35e81e882e712e430041698d9e31e20a1ca4d0129031625a8142812b098c062405b812a016a05ac0b500b502ee05d805a8183030402d40838106016a03fc07f00b5050e25b805a80f701ec02d40c584ca016a009c0130189004600880c4815f0aa40a14067816605c445688d9005e282c0338ea3068205a2033c0b314821c9c0178a0b145e157c033857f0d1628f44b78ddf0192199c45788b50fb6228c55a874f148a05cc37686ef02ee23c42f584e9015d05de0ff822b04923a344ea40af94a61e943ee8845015d05ce517855f0afe25bc35186af1a9a05dc52987a50aaa09240b987850b2616543ee8845179613ac08689d5079602bc43c898d0c5a1bac2078265077502be2498439088213fc3ab80ae80cf02cc520802f14161a2c51e8a2f12de24546ef80c90cce286409780670f2e275406382ad1492316c45a88ad1172148c45188d90f5e364c2af882d19321bba033c02f025e286434580b3141628f4517896f122a199c2d68171115e22d44568b1d114623646c9802924320f2c5a08337026a269c70989fb00ce26340bc829902fe043c52a822918c105e613081698eae26fa033c3bd066e0adc125862d00ce05a414985e104ca363c0c986e9072d05c63938a40826b019403080a108ed044e3c28a6f03e902ce0178d93005e02cc01580d702261df4428411381be044c09881351332282c08089fe826b2a0c3a489a713aa04bc634413193f61d244f6412f9416155c50c4113858606fc6c94101a05a271a06bc02b01ae13bc0c640d7805618ac01780d703ce364a06bc02b020216b4546809d005e1a2c0f280d70222155c089810b1731044e43688571b324862088cd971415042e2ab8491188a162c29280c6820300ac31585ad096e12d4176805a81d309a48b2409d8c56092c17740738ea226c2015c02f0056364a02cc3c107123892015c02f01d200ac2a580b31bbe16b408081110c52079c0978e250762016c1328723013a020c7fa873714de05fc14c80730682042c02c4111820200ac07484f4820303a4015868b19fa00bc06f80b30cce00dc0f2810106da044c08889c7139225ec07b89c282230e141bb87e905f62314465884b0f5e2f642574101805e00ac0978101022104be6609102822318a407480b30d261a2c2d68e2506f2019436a894f039e1de433281d51706105a080c629005603a4059802f0d1616b41a0822f1c4a0de40ef905a818f286407f89d4805703a40178ddf0d1616b408080c700561c8425b84b5099a016c09781110e661ce409a87710ee63d0c756847b06824052088c05b01d202cc01786910d1616b40f385e102320444089412f8262044a015c0c7020203a405986930b5a2a343918ea704ca016c1db8e250e6600ac36a864b07d2236a015c02b0ee610bc83d40c79bbe16b406387231d4e367413282da818f1a2c0748cfd020202cc0178ddf0b5a1c8425b84b500b604bc26884d3022604c406383411b7d031e18b81710692031a0b8c7210ef20a6480a847b12d504be25a84b70e421a2c0748101005e377c09784b5096e016c0898131021a05c41a08d9882e31dcc39a8dea826b0d242fb877282631b5c36a81d3001636640588198825f016c34580e9016600bc34885ad03ce1cec2f081170232044c088876b05310446332843508f61de455283210222365c2929190822728f45178a0b131a286407b89e88223044443a87af1b320d9a088c37b0e9626c44d985570221040631484f1077a00dc1c782ee81d31df4061c0c314de0d240dd40d58296) (q (ReplayFast.packedGroup 6 0x127408e80cf8516022619f800a80ff01e40168195135101e6522804500e30e1c3a48a0d0e9607d4082854307c501164c7802d13520a8c513802d008a27f4035800d143609ec19d4045948a01641c38045005618740f9811b02f60312022c02b148a1d2c0fa840d09e200ac00682f4805b00ac01682b5125601fc1c3402d805a00ac00682b5148a0b6402c402d80562d5412c82bf052a3fd42fe811709e230941b08b76805702244d480fb005603a4417402b811226a44c789eb001a00ac03880fb1462096450d82bf008a01e41e98033104e0fcc1f88a3f090e0e643c4915716aa0e1c1998d690d820d2401681ab00a2135c212845e808b289c4f589fd002e0114067885481f703541c385b3212a3572038c2bf13d6286c07d85ab0c221ea41c3807109e903ee5188f09147e0e1c07b8a0d00d612cc322402b811226a40068a1b13d6263c4eb80ff148a03ec0158a310456283403584b30c8a0e1a015c1210b56184451f8387005601c603881d281f7003452289d7011226a44f58a1b131e289c06a8103024e28fc81b86771d8e03ea081c00d011226a406a8a4513ae286c07f89eb146208ac50684b303bd03a65718aa680ff16cc03f408981aa0e1c52280890b5a263c151826b13d600cc0068a1b01d2199c081882f107223643f9812d14620d4c8b291ed141904b630882d30bbe057c7774103801a286c4f5898f020628fc2488827025a390a081c98f13d600cc08140e98112263c4f58033001a03a441b813f0207040c4a8839907e104fe50d8a3f092235744138e43005e04b60de8a3081d302242d6826b13d6003450d88a7100e03a451f8d5d184200bc3518fb1011d03a604485ad131e0a8c135868b04f2254409588fb076e0efc57281f523da108a044c98f054627ac019800d12e624645138139148a03a4373812d10fe1fc44038fe1031e062c0448c9104021a0434187bf0f861ff411c82fb1fba1e82096c9eb131e003451380e902062914151826b0066286c3ec88370f8a0fcc24383f1073204b4333813f0aaa3b1c2b085830e9602ac28381f5010e07141308a751d4e0db209fc13f0b66185c35e823d02ba197a09fc9eb179628c2096c7c513d6263c0068a2701d2040c096856109d504b64f5898f0066003450d8a27106e304c1e780e9020625cc48c84b3023628c4648887715c63d6208dc5b30e4609848b2410387960f4c0d08a3081d3291450d8a3f0e9635740fa8103106e209c0748a30820719dc09c887f0b8903ee4f58a1b131e275c20083a281d316cc09640d5948a016620b8da6808b28c40358102805708cc50d8a45012602bc18e8a310cee289c013c611056d008e50d87ab147d00360068a3f0f0e009c2778b7d01f627ac4c7800d004e26a451f82db14620f4c0d78623144e04e4522857f12e600cc151802313ae0bec015839918e2283413883d3100a2dd455a820b03fd00ae5b985c6804f27f40068a3f148a1e1c07d802700d62834294802b13520c1415a86230996289c00b812b164d00ae522843d008a275a013c0fb001a28fc3c38617024e009c2d5900105a605ec14680590e45003607d89eb131e0e1c2168a270b5a291409f878b13ae003427787370b26166c39989fd085e06e4426841308e22c7c2ee83992302130c2948a0d00be1452006c387085a289c006802b01aa119c00a813f0f161b9c1c3842d144e16b407d911100d2099c0e6893f0cbe108c8c0847d12820f847f286e480571b9c1c3842d144e04fc3c580d508ce16b4074802b038623ec8b2811b127e197c23e86e504423f94798819881d326a4513861101d21ea20e1c42d144e0e1c2d685e3077e04fc2ef8735011e119c00a82630846047c14a40d588ce04fc3c589d7070e10b451385ad01f627ac4c78471029609742ef85e30e6a32c414082eb01c611e42698245038600cc15480d502be315c5a9881d17460f1223cc5ad0bc600547659181127e4452238c387085a289c006c02b001a364a233c387085a289c52285ad22ca103420dc0c5151910360348d12827f10b4513840d09de1cec09f8d9285232a341308da3018a073421182910835103607d842d144e119c4eb89eb13fa0e1c2d6898f085e184418282d3037226a4711884d0819119e522843d85721d2c21e442d948a03ec33b842c80ff0ad412c8c3300fd10e61cc85bf13d6072c2e886a30da64562216c5bf070e27ac6d38d9300d212cc29e927318e20e6476e85c322ee21dc0058ae30396174435186d311e228c207dc42d087203ec3c58787032a0e1c4d48d93089b2ecc03540fb89e603ec5be89a881e303c4008428f84b616ec147805b050d112e12d80b7039a1106545824c81f710e407d862f088206564c789d7053a28fc5138a450cee0652220c42d004610ba21ecb8b03e910e621683870b5a00ac120842f80d6364a216c3870b6629146d3812d1b25109e5cf89a88847197c331847d0869107e0618d928837250420d441d9b9a1b9220dc2e1067e0cf4005441780d2364a209c9a905a6388c206c3990fc9101e51f8c21143510161608d868807295c4908795057e0b0c01b822e88030fec45341bd87320f820a1c1bd0576050c69b43ff943204bc4fd80df015a31a44368875134e212c3d784c5010e06ac1758e1b131a0ff60de906087f70aa401980ff09221f6441b88710156390c45f80871815) (ReplayFast.packedGroup 6 0x444400190e504c215045f68ba5038a142c21880cf05d100860018a4500421844307802317da15043a38045228228e41308ba5038a35d400c850b2426002a065c0c105cd00860018021001a18ac01040018002011601783868003000c00089a9008a01f4047814f1d1e291405482a7148502a60018069228101f62d68386808b00344c782a51485000614d8003000201140a8800d131e0abc5214045a1260a24003808e80030a6c001804514860034315873d080a166c26b8000808b000c0228151055e263a022c29b18221c940018007011e16ac01085e508b20ab418989d6807702fc55540358c360082011c023069a290c51f8a1b12e62464522803b0cee47544578b71163a00d44fe809302c230dc3a581e903c2131418083dc806b28fc011803b23aa22d445188af16922dc4522867714860d3450d8973123200d44f5849100fa26a4022909f1efe30540ed407d948a28fc01d802300fa290a01aca45147e00ec0118a43006a01f684f812b2182369a01ac0230076475445b88710fb222b446c88b5115e286c5228a3f0cee2d244d4804516e2290c61b8139006a263a022c3030a661d8201ac91912e619dc25f83ed186e04ec0c088a3069a170c022876104de09b401a843f1c7a111408d81e5040a424201ac18107da12fc451834d12e624643df81db0f6e20a401a83ab1cde160c05540458a621efc0ed88290b02037201dca45144e01148bc803b00fa16b406a407d8076289c522804522f2290c39388af163a01f40778d9280fb16b433380fa808f0cb491b842b23c100ee51f8023008a29148bc803b0732290c51385ad0cce364c04780471f0227f2023ca45008a45e450d8a3f148627ac39388af1b26289c011803b091a22d441a849107320fd45ba85ad0cce0edc1df812b0066263c795814f028a26a402882a715ca011c78a89c08077289c2d68a450cfe199c01d851f027a024c11d84b30bba01f4010403b9436290c4f58727116e21c445a883516a622bc58e8491144e32142c685550b5a29146d38d9304c200ec4fe80d3011e07dc0a481c6807725cc48c84c5010e032c04680a913520fcc18490a1050e11ac4c7812b00763752022ca451a26289c02280f901d229145218a3f143625cc08789eb231212443a38c850b5a1c9c08d85dd116a008417e88a30bce263c2038cf504521aea07cc02f2311011651380e90a3e04f404984b31f5a137407c89eb01de04fc017812d02321a7438f85af0b6207ec0f7804500f60b9a09fc5dd0b5a4392096c04f0126289c074851f027a12cc07c89eb01de3eb4011845108ae10ec0d18515025a3a6c23f8d470a9904b675080a10a29046e3938b0b0de503e65138093027a286c3c78023148628fc39388b51146101c351811b01f24394017844881f328fc5218a270a3e4394017823b01f104662ee8ac30d3903a63c78023148628fc50d839901d204f4049848d076e0efc1de89eb09221c9c45a88a3106a101c1f78119023716ac2d683e882330f2c35180f90c0a0fa207cc727116a228c60f8225116e21c4259851f005e023c32f8dd7023207ac10c805111fe011c5de85550f5603e47eb911081d30e64521813f148a28fc52180231612231486f85ad14361d24506802f0ec20bac6d388a1077e0ef41308be713d63f941978c85080e002c2aa86a30815008e521802313d603a4513811b025a0ef4168413f998e27f2096ca27021f043c522411b93d6289c5228399021f1d2450690df01de16b401785dc81d328fc01180e9148a275c5218a1b0e4e22bc45a88b711722dc458e8b49114621c43d7874b0e922704506810f023630dc3f4876121be04ac4d482eb05fe04b44fe846907421314043828912e61084159898e825b096c4b9891905020a6c07f8c5b0b1a155467a843f01a6013c41683588237275c39388b90f5e22dc3ec88ad11b222d445188af16e2291450d8093096614c4299852d0a3e0e644b9891909ca0ab407f8087189a02ac3df87b7105200d41d588790b0239ba087c6491485040e2598a9881d3008c5228a3f22f2291433b8a270b5a199c4f58a4301d2364c39388af163a03bc07dc5dd0732430a077c613004103a65228677144e03563338489172e00846c94023948a275c5218a3f07da1c9c45b88710046289c06a866722f216b407489a901de023c09e827681df16b450d8727116a20d45a988a30922275c0a881a9131d03a65218a4501d204ac1be40e9811e364a06ac023144e290c52289d70e92283406a89a9232e0bec3a38b3d147204ac2d6802f011d03560118a271486286c51f8727116a228c1f683a302a229143a48a0d05fa307c1128039056606c2011ca43143628fc39388b710e222d445188af169229144eb87490cee1d2c5068c1f040e2704118884307360e9484f80d50046437a06ac2310cee25cc48c87e9026614cc538402387da275c50d8973123203fc13b80230a3e14cc2aa87e3021e095203fc05f01ce038c10d843306bd01e600a85bb0845011606284d7237201ec7a48436805b1d14505402b9b2601a4888400d801a00ac016804508060352022ca45005a00ac02c8921077a295c278862920120bb420a8419093a1c1c65b8240805b00ac4c78a27005a011403c807f006e0e1c8b2862f1352275c52282fb09e21cec14e813901d20e6458b85c681d3098407784191d36)))) (q (q (ReplayFast.packedGroup 6 0x1dec5038491069a16ac30880bd12fe00cc15483f90ed62d52013c3ed01ae26640048d11000a1dec50380c313fe0d3406f810112fe02bc0138a02820300e40d540d79a22001406189ff14160d3406b810113d9035e688800501de0e1c0d485ad0c5603a406b85df028a106a0d4c3870b5a09ac0048d11000a1dec50380c313fe282c4bf803705ee08bc40d881d13b61fb441988a3092206a20d5c1510c560b040d681b10422246c61240099416002402340d3813207d2059c3410ee6120c54483790ce501b63a58a0a80130e1c06189ff00da271c2d68009140602cc4288a6f12fe034c03982f10ede1a8c35f80f3140e2d54591823305be1c5c31489da81a7026448881aa801316b430880091a0501ce3b982ef0cb901b65a780731c16033c7058a03037e276c03980c313fe0d34502806d140e1564505400981a600220dfc0730c52079a0dec383141501ce15c8b8b00e600120d5ca6f0ee206ac3ba41bb89b22f2a0b3c06500c2028209fc167027d06e616181be835706ac36a8194836f0ad465841af877a105420c8473196e0e3c65e409f8ef62b3c04f847520c906ae66a834a809f0314272404b809e012a0d1c6670146367a0d0c05b09c106561a381b6831b27a48738aec823f2e0463f40a38b76198a01ec0a3007a12cc4be84330b723a8474781c5102a07ec7bd40a3807a005405f806104c20cfc0514063838a2f5a026ca4316ae28c201ec0bf007a3744130833f1e5d00f601e8261096603d4260818b1d4100f6259826100c600f407a84c11d4210dc02680bf05d2064c08f909b1ad61394458827d052d062e05f82e31e5e10ac0cc807f00a10606357838082fb07341b9417780be030428d416f85f20d5a0b5c63105820e2201dc03b0629058e01d839c82c300ec435415d807620f20abc03b02c5053601d882c828f00ec210413f80761f2a09ec03b0f3504ee01d87c080a700ec0294133807629ea096c03b0f7504a61658daa82371dcc17480f305e10466319840e81f70fec3f840f99516073444b40ef83ea36643ab8a0a81771d242f58a02816307340e280bb016210a402840e98b661b3c1c840dd8a6a379a04ec03b00361f2204ac2c30579024e3c083671a3e1b2c1dd409184963a02047c0b500a101c604a83af078501ae15a8250808f1d14002403b92de1d243a28146804b04ac84f401780be097a006cda721be364c00b806b00760984006893f004a011c5f6403b9b4e437c00b806b1b2600ec0028a430cce00bc513807104ce16ec0e6808f0e4e30dc45a812b156a04a40af809115161a8c4b186d10bda28c2048c15f1a92093402b85130a122b541ed8a30811f0014521802f144e023c1958d48811f07342dd8667000e2a2c9398963207a37e2038cd9321be00bc6d3801700d635a46d6807106161a5416a8ed9018101c66d68d9321be00bc6d3801700d635a40388261011e38a47ba81cb065a0b82047c04f020901c613080c105ce07bc34a406b9b26150405c830d049a36b407740478616071a01dc56b065e2a52010c5b9086608ec40a8bec802f01c44fe8e711b26437c6d3834d000a290c50d802301260084035808f0e4e331c45788b50732005c58e8ab502d613140438261000a008c6c9800d127e05dc0128dad1462154c251803b0d460b2c2f580bf0796158c1af403b86e21c5438883230b720d9406082e2801b10ac0068f7100a2011c01d8d7d038d023e000879110160094834826108560cbc8f0406ba1be369c6c9804d020900860028a43123225cc333802f1ad2289c0648c37198e05841d481e11f4a04cc010400d8b7216ec060871f0cb610ac7b882e6800b001400680fb01f100165228005081a4502018c67717810016002841f000a01ac513808f00620e1a047c00d000a14f4048808f070d02460a2814f037501ae0028c71096614f427785bf070e3b749398b191d42002c21c8667004b24fc0ab4005801a03741cf806b004a0e1c51f80dd143600345188005144e18ac06b85ad013a177c2ee89eb028a053c1cc83b7077e03140288ccf04ae20d4270886f000203a2002cd5d004a28fc5228677146201ac06e8a1b000a12cc26e83990b8621fc41b8ccf13d60034801806b801a03741cf806b1489009606e8a1b001a0094318809113fa0d3c2134091801a046404889a88233003431880dd173d043e315816e81bb037407dc387148a357400283e3228103e6522824300d701ac68940dd81ba2912077c26107a103a650d8a0d027a311206ec4f509e20162047c5ad011d03563b9877106720922069c3c90765033e537890e81531c741f3406d9e12271a010c727115e2c746638e511cf10016001800d05760014318823700d63a3c8018039012205344d44005800600141309110800b000c51f800d0042187c035853d143618d41c384b31d4e28c44f5851f1b4601b41e987b10aaa0db4002406d8006003415d83870042187c035853d148a150c26b817d020a4502022cda300b500860108003001a0aec035806d048603442cd84f48043000c00683870576150c29e873d0f2a04148884001800629140108001001a06341c385ad005e177426a80a88003000c5218a450002147c02280230e5e22bc58e8da721be09842d6880b0f2241a419f80bf152a06642aa85010a0642d44fe90c31676314c1cc808707960e5c1af40458006) (q (ReplayFast.packedGroup 6 0x33c19b877f0186091a01cc3870066187400180390e6a18d4314862f018604d404a80ef018604d40018341169605fc2dd8ea7198235540cc829101b21f5204acabf013a33a404a409d957e1c743cf809b204e1dac332865f08a208d204dc11702fd025638e82590006309414280e3222a225c18d8efd0daa07b41c9866280d70d042d4404993aa26344d38d09144900e6019861d0c5e18d40618039137e0d0413080990ee6091c08d864d0cae073490f403980061d5c00440338066395401c8049047a00ca024c039018627a4001812f00660124517921910b22ad454486b3013d012606186c50092059c04f40398186000c09780330ef6185c51790e711121a8c56780b301dd00ce01c877f006627a40618003025e2f3c63940398066030c4f481c90006031c50c812f037500ce0018a2f06fe03bc3678325145e00cc5128a3d0186000c074812f0e1500ce0618a1913d200e44c68a3d0006002401980f7145d00ce01c898d13d228f406181c900d6269c30885ab05a6057c711839900660a8c72188390fe6315c03ec1e713a901ae3088039131a27a40618a1907ee04844ea8a3d00d6048451e861107ee275401c898d13d2030c50c800301be0ada01cc0390006030c09789e90372486442b886d10a2030c50c800300121dec0858a3c80b319840608431079901161528306804f08fc6c94009941636e46c980090efe009c3a581f5064a1b3c06740099b2636e402c80c3140e27fc013897f0012271c11980ef00fa0bdc48b8cdf13320bac190825b05c60b846a4879f050e011404d407d81de01645038009140219dc6c980c3004e25fc40d881910f6212c7948b490b8a2664095825b00fa27b406f87612512131203ec059140e009c4bf89c70466364c06189ff0012280433b881d1146307c4ed8879090e3124351881b10f6170c1cc8f29133220645a48857006e03bc6dc872514e601f4208876107962182040c5bb01f101f612d8da305d617140958281050e0a3c04b805b089603c46a44059870e282c6c9877b0d7e1dcc3a5834103e9011e3bd82c70166034a01cc0e9070d009e01c802701be030c02c8a0a8073011c01c894913b601f450180811a46281c24880ab000a025404e86a3192e1dc42aa8337138e03fc0dd409d97de281a040c07d140600e44a489db008e009c4cc8ff9140e02ac0028081192e2fbc04ac009140219dc505408187a612440048a0106420cdc0ca8341138e11840fa829f1bfa206c43d88031066221c633844705e60fcc105809c80fb00e4004808102b500e603e899905822bf401c80950336187c83081d91776084c0c2409580fa26641608095004e147c0048a0114060f4c05e81792392031409584e50732171c43b8ae3074d02f603e899904b20e1c6d1805b02da2baa03ec00904d601f40ad8a0280fb011c0048a0100fa281c0558005141619dc15d80950e962fbc0fa86a316960d043bc815f0aaa0daa055c0470306035a03ec77b1b25011e05e89fe804f009c4f6804700fa27fc27781a480fb009c4f680471292276c068861f140602ac2bf807c81a3011c7fb40ab9ff2011e023877b0155011e5058a070012280433b80471332009c4f68745000a1dfc4e387e9119221c406880d7a006276a068ca070e8a001406188bf13fd025639289db14e63d32023c095004e27b457e89db008e05ac3c4877b033627fc4e38561140603fc1e9858910da221c1d34047808e02f606180ab805a0012023c047141500c601881f4808f025405589c70efe011a055ca070156280c04a834d0f2a03a46dc40ab804e27b457e89db13fe124404a8009140223e40c180050efe282c4e3867714c6058c33b80ff063a05841188b71169230547d982ff0265025601389ed15fa276c16080d10e7e348c50184ef00fb282c0048a0113fe281c0c1800507a619dc3d88c3b17dd009e0138a0a80631d440024027804e26641608009140200c44ed863516ce13cc4ff8047057a06444e38a0700fa280c33b80ff11f2025443688a1118a16340c08fb31e8e0bfc76040958cee21ec42585c5098a04ac8cf407d804e266401889db0c6a0ff40234031804e26640188a070322364a018c00900622802013c08d0012280403e89db1cb202544e38a0b109623140048a01004e0bec3188fb3140d02560048a01011a01f44ed8e59109a2a7c4548a0719da282a03eca0b0c6a2f64013c84b118a009c3a28e550009009e0048a01140e19dc3a287e9000a02544e340098012009c4e3877f0379009e00487251a220014061877b004e276c31480ab006e01f453983bd01d901f606b8999056a01f2057cac30bba10640578bb90d3902be2ee8419082a1a4475c407d9a22001406189ff01ae266401389db13da037c314807d070e02bc58e8077098603bc043839904b6177414183111bbd02be6888005018627fc06b8999001202ac4bf877b140e20645d188ee8157035c4cc802713b618a4688800500121dec1a68b6702a206ac204807d0bc1009e06b8999004e02ac160810e8157002468880050ef6281c0578a03018627fc06b8999004e03fc505897f00660aa405e873504b2172c1d88827140a20e43e680b70156021c0db40bd81ae2664013897f00123444002877b140e030c4ff806b856a01ac166812b018a03ec43240af9a22001406189ff01ae26641f680390012) (ReplayFast.packedGroup 6 0x48346248a050d461aac0358a0c805b0ef40048a0909da02bc4e3802d0a8e02440eb84e712fe1c7406280870556178c095814b13322ccc45780dd141500b61de84ed015e271c0048a0900ba25fc15580d701d2178c38f85b10b5e02a40168ff481d313b405789c700122824095814902a603144cc8ec51666282c04388af01bb0bec81940d7877a19b40658a0480bb18b402e40d39a22033e00d8a0d019b282c3a589b1154a1b3c1bf401b803e006a016c05b0589006e0168a0d049202bc4e38a07019e033406985930b1e282c3a589b104c20dfc035828b039603546498a010e3a16e400d807b09c227b206ac1cb0b5a324a069cf57141903465498726819f033c1a380cf00ca03d42be40cf849206f2066cd11141a092436b837e813b02bc04e40cb8e8e282a05ecef1084502ce11080b181ea120c005401f803e282a057ca0b1b26044c6dd408f83960714058800b084a2bdc04740ad88ae0872052c095014902ae1968226814f1e140ee814101aa1b6400540a580121cbc504409d8012027450440958012282404e8095013f2d046c9409d855a271a04ac00914120a9c4cc408b916a022a038c2490f2d009e1a0826105e203cc038401f804e366200dc009141219dc39388af16922c7404a80dd097e007c00d84c3186e0e840a3401f8012282433b8727115e2c744bf801f05d60bec4cc82b30eba13142a88c36803f25fc0048a090e4e22bc5a4874b136212fc3b08745041e02344cc82a1003d025629b8f931f65023612d8f52811700245248a0880fb28c40018a0280f328040018a26806f099c39840318c2616ac1de803104b2098c71240318b561c8c12583bd0382184c5d5807902aa31dc25980310d7a0dfa018c72100fa00c4309824b077a07045d5807902aa34d401b808b09e20232045c3bd0382184c2d584e70a8e02ba018c7210c2616ac5cb824b077a07045d5807902aa31dc267808b00fa34d447d80c511623a6c07182e709161b3c018808d858a0ccc14c408b877a1bdc075407d852a0ef40e08613175605d40bd8155018a319203cc3bd018a052c5d54077818a0682038d02b1c9901be4bf8003131d007e5ba8395003d009e6c98dbb0f021afc0134053801228244f6808d163a0a9c5ba84c5003f1d74139401b85561cbc11988b90f5e006c3ae835480370aac119872f11721ebc03888b51146007c5a9801b1abe014c7618e19026601dc42088f708ca0824037849280ef0aac119872f11721ebc45a88a300e2014c624875f06b6007c5a9801b1d8604b470c88ad11b213ac23180a7027a082462b407185fe033200fc67d03f9006e00d801f031d014e10682ab00e2014c409874b0e8a0ca2038c46f08da314a037c2af1c8d01661e084e100b2138a02ec14f1d05016622c854f01b62ac2024c0490cc1010e0e68d49128201e2019c77b169900ae019802a807305b40be4033808600cc01c8a45070e49e4688826107c600f42598ed904ea3a3c1658ea71ad2071402c40498862002a021c04900862632024c03900ba066c0ad40438066291401c8127134e017451282db1432185c11e89d506c626fc13083870206344201cc033148a00e46c984b30e9a28dc1b79278807301240198a450072478c278804300de252431a81f080df010c50c803300ba00e45128a3d131a01bc4d38b1322160e1c13084b3145e00cc25f805d144a291444783e3151a3a3c2a185b9038a041406589d505d6386c0ab881a80df113403740438066291402e803923c60f94638900300e21a64021837b04d20ad40834071806614f41f1910a807301745128a2f00660f941f68039150e31c48738399031a26343f78c7109de199c6cf804316363c7201cc3ed145e00cc2bf8038805700cc015405d80660174885406f946e00cc3a68a4480bb09840198a450e9a28dc4708033005600cc2598ea2809300cc6c9403980ba28f2019c033009201c401c806f09e2400c01b81ae80df030c50c804900e2000c097803903ce031c4ea80df13f602b4634886d134e212c15a825900ee2c7c0438ce6809300e401980c3070e01243bd89110d7e1dcc0b380f506a212740f38e5520c90126019803900e2079c51e806f0d460e1c0618a1900fa13c48018b9f006e01244df8261154a368c6f083eb036501f60618a19007201c45178003070e04d409781e7018e275451e806f0d5a289448a80df13f602b4634886d10ea269c42587af060a0ad412c80771bd20254043808b029a029456e832680df28940388a2f147a0e1c01c80330186000c0f389d500de19ec33c812f00fa13c48018889173e00dc1c283cb08a606cc82d83210682128203ec12f1432245406f89fb11120f641eb8c5510da212c443807701160572037c03903ce275451e806f0072079c0198867173e1bea037c071145e030c001812f00662864278888901be27ec1ec8c5510da21bc42588a300ee022c0374071807200cc038807d09e22e7a03ec0c3006600e403e877b0efe031c4ea8a3d00060ffa038c0c30006027428f80df070e16cc367803309e200e4303807102f60e1c0628a98813b030c50c8003025e01f43bf80c713aa1dec51e803900661624436814307fe1fb44c68037045e28941c38b130b661b3c579818880fb00e401980c31432000c12980df13f604bc18289a718d201f201cc0330c3a18bc31a80390efe))) (q (q (ReplayFast.packedGroup 6 0x245423086c10f2210c43b3802b144a147428f898d0aaa159c50c8727115e22dc5b88b1d10e2161c018818717ba24dc064866713f630dc5e981e9026e007a018c00514821c7c2dc835f010e131402289fb00b6269a015ca452172364c8888037059600ac005843115aa017c01e80310ace1472018c0052222364c01b82cb0056002c2188ad5007a1d9c5208215145e1e44512803b0e4e0f2c87388af093a2dc46b9803517ba24dc3338b29006100d60028d9300be444413080350b7234f41af879301ca35a4388403d81723c6c060403b800a29048748a68806f001410a8a2f04c2290419f803d017e2a5417181991e5e15542b5805f031601fc7508d6900a2116422a803118a613ac14d8859052e37ec55a815f0cba1a8c2fa4031800a0f2c87384f7023100ae0e5833d01f900460028a410dce27541568915000600240088a19018e04bc3968c5b115a22dc45c85270a46236443887af1a6200a42c583cb005628bc5e583d7003e12545f8883f027a1e640b281b5022900ae362835c8023000c04980ee800b00440fa800500061d5c0044027896602ac3b384310a863a3c28e8f71038a02cc173871f104100460088003000b00143a2802a802309846c983411cf6009c00880c50076364c1a086850186012c0188b5500b100c61a0826112060a6410b817f15320742008c03b1b2600c41a086850186012c0218037008e0164554819f01b6004202cc0e7063d011e6748d92808735242dd81cd15bd00ee6c983410d0a00ec0238d49033203645aa87d50085011e0138d9304c200ec06180c51532025a01dc03b1b26009c13081cf018a0d0434280c316aa0a4c1e0805909ca1cdc1c580990ee6064c178403b9b2600c41a08261006e0a640868d55164603640cf8010806f123c6c940338b7600da018c3410066011a013c02b00d21d24004401d800a290a00dc2ad1675002650580311406366400e899904b6364c6dd80950012282400d89ff004e271c47c806d00ba1a8c35f8375140e1e5c1a287290eea22bc45a88ad116e22e42aa8d6b1692228c55a88d910e21ebc1758761200a1d9401d405d80ba01b66cc801d1332096c6dd801b0a3e037c3ac80a500da22bc6d1808d16e209945008c090b85017604d8555004e271c00d89ff0012316c504401f8266311a00ecd93003e007404a800914121cb445688d9116a2ad45788a02803b00245048095004e271c39688b90f5e0bec00e805d06b641cc101813c80bb006c4ff802701fe271a00ec01b13fe00742988533004e271c17d80950012282439688b90f5e2cf447c812d01fe2fc200ec08b0012282404a872d003a276c45688d90e8a026c2aa8bcb00b9026e6c98aa51b31022e01389c705f602540048a09003627fc59e872d115e2d243f481e311721ebc45b8871116a2ad46c98dbb0e961d1447c86a30d9e1afc5018a070cfa1d9405d85a3027a04ec0968811065205ba00ec027138e0bec04a80091412006c4ff872d11721ebc7c48dbb004e271c0048a09003627fc04a872d115e2d243f483ed05f62cf40f18b7504e622dc43888ad11b200746c9403b8b0e13ac231803a803b048c3b985550f2e161c27586e708860072036c08b018901760368a0c804f282c6dd8a0b004e280c02e874b1362364c048c3311a9d01760138a030036007c2ba40279416365c6c9805d140e1e0c1a6801b01c23e9c04c8643004d01760048a09013e266404a801b0e5222bc4ff805d13da2c74485405d9a7a01740af826106560a6202ec0091412025439488b5156a29dc502805d16ae179c00d86a30d5602445064097826a013a048c32b154a098414c816702fd023612d88e0811701741bf406d803e280a02ec0091412025439688b90f5e282c04a8d9300ba0c8400d89ff00da26c419b8ce3138d01b66c9834100bb0024504806d140200c45018a0b012a1cbc45a8ab5115e2dc402e85bb1b261de435186bf0bda281c0af8b61025600dc6cc406d81de06f401885bb002a099c2d48d4903321b5c06c8ddf017a0efc2f1814501360a6202ec1111a92066407980d9002100c66c9801f8036282c01880df00da26c400f8317140e2d044cc826106823c0c4bf8009141201745008c6319e20312018c009141201b44d882610682007c781897f062e281c5a089990036033450580950e5a22dc43888af163a15544ff8c7f13b62f644f680311402017609c909e803f002450489c7003e266402e8a0b05f601b44d8834104c202546788299018a05d44bf8c631c76280202ec01b141627fc81689ec803f271c0048a09003603342aa89ff003e014e06f8c5a803f01b44d8834104c2032c50285b30d9e16a405b401b9416364c04a80091412007c39688af097e006c0298998803736e400d874b13620d046a7826108ee007c25f808d19e6013e0bf8be0803f02740048a090e5e22d455a801f13b63444506801b01de2a9406786a306d100b670183bf0bc6052c13f804e803f034c00f802d001228245008a03140e02bc4e3801b1416025433b808b0e8a2a7c4518ab510c62834164874b13622a943518e6916ae2a3c09f402d81a627b4016805d0d2607ec0f78a0b140a1d34506874b120626c202ec9ed01a6007c503802d0cce0ef450180af138e13b42a3809103ae139c4bf80c500ba266404b8ddf06fd01760048a0900da2ccc4d888b51146) (ReplayFast.packedGroup 6 0xb8c1758013134e380c227802d00a5004e00280090e9229044ea82a1153a2cf2007c00101de364c00385ad0cbe000c32e808f16be32ba003c005000600040048749148203bc6c980071bbe1a4434580670772003c18680a7012229f42aa826100820ac478a8903026a35ac4c689a7016a023c0508075054a11fc4f488db01be047a007c0011b2603bc003868b04c20d0406a800c800f00143338003000200243a48a4101de364c512800711ce09841a08aa5195e003c006879700ca01840e5828b0b2a163c2c989031926004c90781fb063e16cc65b807700a204c422d86490d1e0492007c005000203bc004874914820ac469e8ab8801b00143b980710ef1001e346800100121d24333800301de364c1a08fa70ee61c040038011000a09845208ab91c06240c0e5804e800f00140008d9301de2a9413080090e9229042d98c01097a0f2455c83ad1c0635aa001c00101de01ac6c9400180064444003800f04c203040e685bb000219941e38c928003000c8888007001e03040e680010a1600540514001800a000c8888007017e0b2c1dc801f09fa003c13080c10e8a000400b800d0046006c2dd9273001600946e64001817e02e4000801c803f001c0019111001e030413080bf017200c400f801d807e24fc289801c803f001c0188003222202fc165801b001e03042dd8261017213f400b800d003a199c325851520ce120c116903d083900762dd8db11bae014400587b51b9900360019111000e02fc165801b001e03040e685130346003200dc0052341003627e80170006444400380bf05960ee400780c10b76098400687450e4e22d461b8ab5025600cc6e6815f00aa2e342848a2e801b13f400b80032222001c05f82cb07721a8c00780c104c2291400689d71cd2427c037812b00710056002802f0006444400380bf05961a8c00780c104c213f40188c890e8a07e400e800d006600e44eb815f02f601bc155804c801f00140019111000e02fc05c84fd086612e40158017001e0074522801b0a2a1c9c4578b71003e1a8c16583b90046008433b80150b8601f41cc86d302e5007e2dc91750d61006e0028003001e007427e9111000e00ac00b84330b7202e4282823b1ad2008c7ba81cb05ae199451886a30e4e005633384b9086616e445a803b156a01442f5845b1d69003e27e80032222001c0158017097210cc2dc8015017e02e43a2803104aa08ec3338d690772006c45788b516e22ad42e18399072e37041e5800f1722072c16b8a2e803700140b84017944a1d1403c40078006444413080050036000c00b801f0e8a12e4219851b049e15542dc911105c63cbc0ac800717da0e5c32e802307961a8c35e88891461006e0018017003e1d1400e84b90866146c28f824f0b72444405980f50cca24dc0e589fd001e0cd4663401780064444130801b004e0b8c173824d038a017c1e88037006a005a01bc05f01ea1474643835e806b000c8888261004e0b9c0e2824d00be0f44747851f0e8a00744fe8727115e2c740ea84c4804f001400d80032222009c3a28043006a0c3c7018311085602040bb800717da11541b88793004616cc1bb40358006444400d803700be000c0138745222200f4175826103aa00d2021c003001900f600180270e8a007401e800d232d00f600180270e8a00748888309094d009e0028a41004e275415680050006009c520801b2222098401e8e03062210ac21d808102ee27ec02f851f03aa2cea013c01b000644447b8842b15aa009a01ec01b00064444130828b006e017c1af80e3023a1f54167833f009100de56a83c70331006e001911104c2006c21886550cb2192c174911b011100d600191a30039006e00191110036147428c805f039a028c003824c80370014001911104c200dc042805f02ee147c74791a106be021c01a8745001a27f400d89d6806f071479782e7044207ec331871d0162147200fc4330972007c28d40318006444405c850b006203042dc8036807722bc45a8b71156a170c1cc8108806300142858003222202fc05c8a451482099c0e685bb15aa028c165845d000e28f40288be703f22cfc0af80570a1228bc6a18b8c802f007c0019111002e03042858ad4802f000c888801f04c200c407380e5049a005a018c003222200c40e685bb088100c6002851f1482017c01389d5007610c428e85550ace00c201dc003079a444200fc003222216e4219801f017200de05f8129000a000c888801f0056141425c84330b72147c5208727116a2ad401b8bed0a7a27ec6638399024a04241ef8a2e806f00140018a410e4e22b446c8a3d097228648748c8509d627a41e58563075e2d8a00fc005002a147c5208027049e27542aa801f0ad600c662d8a18803f093c2dc8015000644440189175126e2fb400f80a080630bc45f68f75004207140fd822105c900ae05f80b9097210cc2dc803f174a48dc02883b50015009e00191110062009c01b802a804f3a3c013854300c500de28f80348057000c8888261000a00c402f8003222229041af824f003e02ac171815914ce00aa00fc24f0b72000c00f85671aee00bc77f4035800a27ec5208087178900c6002805f00064444520851b085610cc130835f07a2021c1758f711c0627544d382a1156d00ae02f855509d60f2c2b1826106bd007e0028d9300be291485c86e71482)) (q (ReplayFast.packedGroup 4 0xbac1868e0313aa1e5c4d382a10c362c4c1384003801e001c0008d9301de004c2dc865f0396092403980090e92197423d80a1068a002c00185e7000a09845af82990f2e00440bf401380160004003800301de364c13080130cba1c741af8341195e2aa45af829304fa0472009c0011b2603bc003800f0016098400a80090e923f0c1248a7d0aaa000c32d847b12d610d4050844f015a0d146b58017003222b446c8013000a29040048029079609843028b5f0526309c4ea87971282263430c827d043e037c36f4019800a0004004874902e1005e0778caf1b2500567e182e90cc20d141ea400b800203bc0018007002a16e400540158cbe023c32e400b800a003c0798555001a001c001800100121d2452080ef1b26020c03d80150142002c049823f0b260d0c0e580190b2a163c27086610e061c9c18c88ad11b24864208840f0c72069c0ce8222802b000c00080ef04c2003c0038d9300ca11ec23a856d02d2198416e877300270014149829902fe34f461381970e2a1e5a007c00101de2a946c9400d800203bc6c98aa5001e000407780070b5a197c0e5865d1b26092423d80a112d60d14009825b0bc61774006862711f5004e00280011b2603bc00385ad0cbe072c124865d08f602841a2896b14fa15540048749001e2754001808f1482) (ReplayFast.packedGroup 2 0x387000e000400487491b26000c3678a2f01de0dd41a280050d4603445204007800209840774003800a0004004874914821c9c00288af16ea003c0008d9301de001c00985b90cbe072c124865d08f602840e2842900a20e340048749001a28945208073000628bc30282611ad6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h11 h12 h43 h44 h52 h58 h59 h61 h64 h91 h122 h123 h125 h126
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3564,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1116 7),Z4133,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1833,Z2630⟩,⟨⟨(R u65 Z411 65),Z3783,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1317 u122 122),(R u71 Z2003 71),Z2770⟩,⟨⟨Z769,Z3925,Z769,Z769⟩,Z1499,Z2303,Z2896⟩,⟨⟨Z951,Z4040,Z951,Z951⟩,(R u1 Z1647 1),Z2437,Z3298⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3619,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u71 Z1156 71),Z4149,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1879,Z2683⟩,⟨⟨(R u12 (R u11 Z528 11) 12),Z3828,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,Z1388,Z2048,(R Z2805 u126 126)⟩,⟨⟨(R u65 Z832 65),Z3946,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1534,Z2330,(R u121 Z2944 121)⟩,⟨⟨Z992,Z4058,Z992,Z992⟩,Z1701,Z2483,Z3321⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3690,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1194,(R Z4165 u126 126),Z1194,Z1194⟩,(R u6 Z1920 6),Z2699⟩,⟨⟨Z625,Z3874,Z625,Z625⟩,Z1416,Z2135,Z2835⟩,⟨⟨Z872,Z3983,Z872,Z872⟩,(R u91 Z1573 91),Z2359,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z1035,Z4089,Z1035,Z1035⟩,Z1741,Z2560,Z3376⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3746,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 (R u91 Z1255 91) 121),Z1958,(R Z2750 u125 125)⟩,⟨⟨(R u70 Z674 70),Z3905,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1476 u125 125),(R Z2166 u122 122),Z2855⟩,⟨⟨Z902,Z4003,Z902,Z902⟩,Z1617,(R u43 Z2394 43),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u6 Z1074 6),Z4107,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1778,(R Z2591 u122 122),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3570,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1127 7),Z4137,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1840,(R Z2644 u123 123)⟩,⟨⟨(R u12 Z433 12),Z3789,(R u12 Z433 12),(R u12 Z433 12)⟩,(R Z1321 u122 122),Z2016,Z2778⟩,⟨⟨(R Z787 u76 76),Z3929,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1508,Z2309,Z2900⟩,⟨⟨(R Z973 u52 52),Z4044,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u65 Z1675 65),(R (R Z2458 u44 44) u64 64),Z3308⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3635,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1170,Z4153,Z1170,Z1170⟩,Z1884,Z2687⟩,⟨⟨(R u12 Z538 12),Z3832,(R u12 Z538 12),(R u12 Z538 12)⟩,(R u12 Z1392 12),Z2059,Z2809⟩,⟨⟨Z840,Z3956,Z840,Z840⟩,(R (R Z1560 u15 15) u27 27),Z2335,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z998,Z4062,Z998,Z998⟩,Z1710,Z2487,Z3333⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3708,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1202,(R u6 Z1925 6),Z2727⟩,⟨⟨Z633,Z3878,Z633,Z633⟩,(R u61 Z1437 61),(R (R Z2143 u44 44) u58 58),Z2839⟩,⟨⟨Z878,Z3989,Z878,Z878⟩,(R u91 Z1579 91),Z2368,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨Z1043,Z4094,Z1043,Z1043⟩,Z1745,(R (R Z2567 u52 52) u58 58),Z3384⟩⟩,⟨⟨⟨Z315,Z3758,Z315,Z315⟩,(R u121 Z1261 121),(R u7 Z1973 7),Z2754⟩,⟨⟨Z682,Z3911,Z682,Z682⟩,(R Z1480 u125 125),(R u43 (R u11 Z2188 11) 43),Z2862⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4008,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1625,Z2411,Z3245⟩,⟨⟨(R u70 Z1086 70),(R Z4111 u126 126),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1797 u107 107),Z2613,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3610,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1142 71),Z4141,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1847,Z2675⟩,⟨⟨Z453,Z3810,Z453,Z453⟩,(R (R u91 Z1370 91) u123 123),Z2028,Z2785⟩,⟨⟨(R u1 Z795 1),Z3933,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1513,Z2317,Z2906⟩,⟨⟨Z978,Z4049,Z978,Z978⟩,(R u65 Z1682 65),Z2466,(R Z3312 u126 126)⟩⟩,⟨⟨⟨Z141,Z3653,Z141,Z141⟩,⟨Z1178,Z4157,Z1178,Z1178⟩,Z1892,Z2691⟩,⟨⟨Z609,Z3860,Z609,Z609⟩,(R u91 Z1402 91),Z2063,Z2817⟩,⟨⟨Z852,Z3966,Z852,Z852⟩,Z1564,Z2343,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z1003,Z4081,Z1003,Z1003⟩,Z1722,(R u121 Z2523 121),Z3341⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3715,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1212,(R u70 Z1941 70),Z2733⟩,⟨⟨(R u6 Z651 6),Z3883,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1457,Z2148,Z2844⟩,⟨⟨Z886,Z3993,Z886,Z886⟩,Z1601,(R Z2380 u126 126),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R Z1053 u69 69),Z4098,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1752,Z2573,Z3390⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3762,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1291 u25 25) u58 58),(R u71 Z1988 71),Z2758⟩,⟨⟨(R u71 Z726 71),Z3915,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1486,Z2263,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u91 Z929 91),(R Z4012 u126 126),(R u91 Z929 91),(R u91 Z929 91)⟩,Z1634,Z2422,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u70 Z1095 70),Z4116,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1823 u44 44) u52 52),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3514⟩⟩⟩,⟨⟨⟨⟨Z35,Z3615,Z35,Z35⟩,⟨(R u71 Z1150 71),(R Z4145 u126 126),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1851,Z2679⟩,⟨⟨(R Z468 u76 76),Z3823,(R Z468 u76 76),(R Z468 u76 76)⟩,(R (R u91 (R Z1374 u75 75) 91) u123 123),Z2040,(R Z2800 u126 126)⟩,⟨⟨(R u65 Z824 65),Z3937,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1530 u126 126),(R Z2326 u125 125),Z2910⟩,⟨⟨Z984,Z4054,Z984,Z984⟩,Z1693,Z2471,Z3317⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3660,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1187,Z4161,Z1187,Z1187⟩,(R u6 Z1909 6),Z2695⟩,⟨⟨Z616,Z3864,Z616,Z616⟩,(R u91 Z1408 91),(R u121 Z2107 121),Z2830⟩,⟨⟨Z860,Z3974,Z860,Z860⟩,Z1569,Z2351,Z3098⟩,⟨⟨(R Z1025 u5 5),Z4085,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1730,(R u121 Z2531 121),Z3359⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3721,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u121 (R u91 Z1246 91) 121),(R u70 Z1949 70),Z2742⟩,⟨⟨(R u70 Z667 70),Z3899,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1465,Z2158,Z2849⟩,⟨⟨Z895,Z3999,Z895,Z895⟩,(R Z1612 u64 64),Z2385,(R u61 Z3166 61)⟩,⟨⟨Z1057,Z4102,Z1057,Z1057⟩,(R u43 Z1763 43),Z2583,Z3437⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3776,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1295 u58 58),(R u71 Z1997 71),Z2765⟩,⟨⟨Z739,Z3921,Z739,Z739⟩,Z1493,(R (R Z2273 u76 76) u107 107),Z2890⟩,⟨⟨Z937,Z4034,Z937,Z937⟩,Z1638,(R Z2431 u107 107),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u70 Z1102 70),Z4120,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1827,Z2623,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3566,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R u7 Z1118 7),Z4134,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1836,Z2636⟩,⟨⟨(R u65 Z412 65),Z3784,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1318 u122 122),(R u71 Z2004 71),Z2771⟩,⟨⟨Z775,Z3926,Z775,Z775⟩,Z1500,Z2304,Z2897⟩,⟨⟨Z952,Z4041,Z952,Z952⟩,(R (R Z1661 u41 41) u49 49),Z2444,Z3299⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3620,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1158,Z4150,Z1158,Z1158⟩,Z1880,Z2684⟩,⟨⟨(R u12 (R u11 Z529 11) 12),Z3829,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,(R u12 Z1389 12),Z2049,Z2806⟩,⟨⟨(R u65 Z834 65),Z3948,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1536,Z2331,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z994,Z4059,Z994,Z994⟩,Z1704,Z2484,Z3327⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3691,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1196,Z4166,Z1196,Z1196⟩,(R u6 Z1921 6),Z2700⟩,⟨⟨(R Z627 u69 69),Z3875,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1419,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2836⟩,⟨⟨Z873,Z3984,Z873,Z873⟩,Z1575,Z2360,(R Z3104 u122 122)⟩,⟨⟨Z1037,Z4090,Z1037,Z1037⟩,Z1742,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3378⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3749,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 (R u91 Z1257 91) 121),(R u7 Z1965 7),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z676 70),Z3906,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1477 u125 125),(R Z2167 u122 122),Z2856⟩,⟨⟨Z905,Z4004,Z905,Z905⟩,Z1620,(R u43 Z2399 43),Z3211⟩,⟨⟨(R u6 Z1076 6),Z4108,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1784,(R Z2592 u122 122),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1129 7),(R Z4138 u126 126),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1841,(R Z2645 u123 123)⟩,⟨⟨(R u12 Z434 12),Z3791,(R u12 Z434 12),(R u12 Z434 12)⟩,(R u91 Z1349 91),Z2019,Z2780⟩,⟨⟨(R Z790 u76 76),Z3930,(R Z790 u76 76),(R Z790 u76 76)⟩,Z1509,Z2311,Z2902⟩,⟨⟨(R Z975 u52 52),Z4045,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u65 Z1676 65),(R (R Z2460 u44 44) u64 64),Z3309⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3641,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1172,Z4154,Z1172,Z1172⟩,Z1886,Z2688⟩,⟨⟨(R (R u12 Z553 12) u44 44),Z3854,(R (R u12 Z553 12) u44 44),(R (R u12 Z553 12) u44 44)⟩,Z1393,Z2060,Z2811⟩,⟨⟨Z845,Z3958,Z845,Z845⟩,(R u91 Z1561 91),Z2340,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z1000,Z4077,Z1000,Z1000⟩,Z1715,(R u121 Z2516 121),Z3335⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3710,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1204,(R u70 Z1935 70),Z2729⟩,⟨⟨(R u6 Z644 6),Z3879,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1449 u25 25),Z2144,Z2840⟩,⟨⟨Z880,Z3990,Z880,Z880⟩,Z1584,(R Z2376 u126 126),(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨Z1045,Z4095,Z1045,Z1045⟩,Z1746,Z2568,Z3385⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3759,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1269,(R u7 Z1976 7),Z2755⟩,⟨⟨(R u71 Z714 71),Z3912,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z2863⟩,⟨⟨Z925,Z4009,Z925,Z925⟩,Z1626,Z2412,Z3246⟩,⟨⟨(R u70 Z1089 70),Z4112,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1798 u107 107),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3611,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1144 71),Z4142,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1848,Z2676⟩,⟨⟨Z454,Z3816,Z454,Z454⟩,(R (R u91 (R Z1371 u75 75) 91) u123 123),Z2033,Z2786⟩,⟨⟨(R u1 Z804 1),Z3934,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1518,Z2320,Z2907⟩,⟨⟨Z980,Z4050,Z980,Z980⟩,(R u65 Z1684 65),Z2467,(R Z3313 u126 126)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3654,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1181,Z4158,Z1181,Z1181⟩,Z1895,Z2692⟩,⟨⟨Z610,Z3861,Z610,Z610⟩,(R u91 Z1403 91),(R u121 Z2096 121),Z2819⟩,⟨⟨Z854,Z3968,Z854,Z854⟩,(R u91 Z1565 91),Z2345,Z3095⟩,⟨⟨Z1004,Z4082,Z1004,Z1004⟩,Z1724,(R u121 Z2525 121),Z3351⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),Z3716,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,Z1213,(R u70 Z1944 70),Z2736⟩,⟨⟨(R u6 Z653 6),Z3884,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1459,Z2152,Z2845⟩,⟨⟨Z889,Z3994,Z889,Z889⟩,Z1608,(R Z2381 u126 126),(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨(R Z1054 u69 69),Z4099,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u43 Z1754 43),Z2577,Z3433⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3763,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1292 u25 25) u58 58),(R u71 Z1991 71),Z2759⟩,⟨⟨(R u71 Z727 71),Z3916,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1487,Z2266,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z931,Z4013,Z931,Z931⟩,Z1635,Z2424,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u70 Z1097 70),Z4117,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2619 u52 52) u59 59),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3616,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u71 Z1152 71),Z4146,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1852,Z2680⟩,⟨⟨(R Z469 u76 76),Z3825,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1375,Z2042,(R Z2801 u126 126)⟩,⟨⟨(R u65 Z826 65),Z3938,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1531 u126 126),(R Z2327 u125 125),Z2911⟩,⟨⟨Z986,Z4055,Z986,Z986⟩,Z1696,Z2473,Z3318⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3663,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1190,Z4162,Z1190,Z1190⟩,(R u6 Z1912 6),Z2696⟩,⟨⟨Z618,Z3866,Z618,Z618⟩,(R u91 Z1410 91),(R u121 Z2109 121),Z2832⟩,⟨⟨Z863,(R Z3976 u126 126),Z863,Z863⟩,Z1570,Z2353,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z1031,Z4086,Z1031,Z1031⟩,Z1731,(R u121 Z2532 121),Z3372⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3722,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 Z1249 121),(R u70 Z1950 70),Z2745⟩,⟨⟨(R u70 Z668 70),Z3900,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1466,Z2161,Z2850⟩,⟨⟨Z896,Z4000,Z896,Z896⟩,(R Z1613 u64 64),(R u43 Z2387 43),(R u61 Z3167 61)⟩,⟨⟨(R u6 Z1069 6),Z4104,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1769 u3 3),Z2586,Z3439⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3778,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1306,(R u71 Z1999 71),Z2766⟩,⟨⟨(R u12 Z751 12),Z3922,(R u12 Z751 12),(R u12 Z751 12)⟩,Z1494,(R (R Z2274 u76 76) u107 107),Z2891⟩,⟨⟨(R u91 Z939 91),Z4035,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1639,(R Z2433 u107 107),Z3295⟩,⟨⟨(R u70 Z1103 70),(R Z4121 u126 126),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1828,Z2624,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3568,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1120 7),Z4135,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1837,(R Z2641 u123 123)⟩,⟨⟨(R Z417 u75 75),Z3786,(R Z417 u75 75),(R Z417 u75 75)⟩,(R Z1319 u122 122),Z2005,Z2776⟩,⟨⟨Z781,Z3927,Z781,Z781⟩,Z1502,Z2306,Z2898⟩,⟨⟨Z954,Z4042,Z954,Z954⟩,(R u65 Z1670 65),Z2450,Z3300⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3629,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1163,(R Z4151 u126 126),Z1163,Z1163⟩,Z1881,Z2685⟩,⟨⟨(R u12 (R u11 Z530 11) 12),Z3830,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,Z1390,Z2051,Z2807⟩,⟨⟨(R u65 Z835 65),Z3952,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1538,Z2332,Z3052⟩,⟨⟨Z995,Z4060,Z995,Z995⟩,Z1705,Z2485,Z3328⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3696,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1198,(R Z4167 u126 126),Z1198,Z1198⟩,(R u6 Z1923 6),Z2703⟩,⟨⟨(R Z628 u69 69),Z3876,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1427 u76 76),(R (R (R Z2140 u41 41) u44 44) u58 58),Z2837⟩,⟨⟨Z875,Z3987,Z875,Z875⟩,Z1576,Z2362,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z1039,Z4091,Z1039,Z1039⟩,Z1743,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3380⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3750,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 (R u91 Z1258 91) 121),(R u7 Z1967 7),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z677 70),Z3907,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1478 u125 125),(R Z2168 u122 122),Z2857⟩,⟨⟨Z911,Z4005,Z911,Z911⟩,Z1622,(R Z2406 u15 15),(R u61 Z3226 61)⟩,⟨⟨(R u6 Z1077 6),Z4109,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1794 u107 107),(R Z2593 u122 122),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3602,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1130 7),Z4139,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1842,(R Z2646 u123 123)⟩,⟨⟨(R u12 Z437 12),Z3803,(R u12 Z437 12),(R u12 Z437 12)⟩,(R u91 Z1350 91),Z2022,Z2782⟩,⟨⟨(R Z791 u76 76),Z3931,(R Z791 u76 76),(R Z791 u76 76)⟩,Z1510,Z2313,Z2903⟩,⟨⟨(R Z976 u52 52),(R Z4046 u126 126),(R Z976 u52 52),(R Z976 u52 52)⟩,(R u65 Z1679 65),(R (R Z2461 u44 44) u64 64),Z3310⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3642,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1174,Z4155,Z1174,Z1174⟩,Z1889,Z2689⟩,⟨⟨Z580,Z3858,Z580,Z580⟩,(R u12 Z1394 12),Z2061,Z2812⟩,⟨⟨Z847,Z3962,Z847,Z847⟩,Z1562,Z2341,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z1001,Z4078,Z1001,Z1001⟩,Z1716,(R u121 Z2519 121),Z3337⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3712,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1207,(R u70 Z1938 70),Z2730⟩,⟨⟨(R u6 Z648 6),Z3880,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1455,Z2145,Z2841⟩,⟨⟨Z882,Z3991,Z882,Z882⟩,Z1587,(R Z2378 u126 126),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z1048,Z4096,Z1048,Z1048⟩,(R u43 Z1748 43),Z2570,Z3386⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3760,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1280,(R u7 Z1977 7),Z2756⟩,⟨⟨(R u71 Z720 71),Z3913,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1482,Z2260,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u91 Z926 91),Z4010,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1628,Z2416,Z3247⟩,⟨⟨(R u70 Z1091 70),Z4114,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1799,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3613,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1146 71),Z4143,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1849,Z2677⟩,⟨⟨Z457,Z3817,Z457,Z457⟩,(R (R u91 (R Z1372 u75 75) 91) u123 123),Z2034,Z2791⟩,⟨⟨(R (R Z814 u25 25) u49 49),(R Z3935 u126 126),(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1519,(R Z2323 u125 125),Z2908⟩,⟨⟨Z981,Z4051,Z981,Z981⟩,(R u65 Z1685 65),Z2469,(R Z3314 u126 126)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3656,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1184,Z4159,Z1184,Z1184⟩,(R Z1900 u69 69),Z2693⟩,⟨⟨Z612,Z3862,Z612,Z612⟩,(R u91 Z1405 91),(R u121 Z2098 121),Z2823⟩,⟨⟨Z856,Z3970,Z856,Z856⟩,(R u91 Z1566 91),Z2346,Z3096⟩,⟨⟨Z1005,Z4083,Z1005,Z1005⟩,Z1725,(R u121 Z2528 121),Z3352⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3718,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1214,(R u70 Z1946 70),Z2738⟩,⟨⟨(R u70 Z661 70),Z3896,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1460,Z2154,Z2846⟩,⟨⟨Z892,Z3997,Z892,Z892⟩,(R Z1609 u64 64),Z2382,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R Z1055 u69 69),(R Z4100 u126 126),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u43 Z1757 43),Z2579,Z3434⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3764,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1293 u25 25) u58 58),(R u71 Z1993 71),Z2760⟩,⟨⟨(R u71 Z732 71),Z3917,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1488,(R (R Z2271 u76 76) u107 107),Z2887⟩,⟨⟨(R u91 Z933 91),Z4014,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1636,(R Z2429 u107 107),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u70 Z1099 70),Z4118,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2620 u49 49) u59 59),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3617,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u71 Z1153 71),Z4147,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1874 u5 5),Z2681⟩,⟨⟨(R Z471 u76 76),Z3826,(R Z471 u76 76),(R Z471 u76 76)⟩,Z1386,Z2043,(R Z2803 u126 126)⟩,⟨⟨(R u65 Z828 65),Z3941,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1532 u126 126),(R Z2328 u125 125),(R u121 Z2942 121)⟩,⟨⟨Z987,Z4056,Z987,Z987⟩,Z1698,Z2475,Z3319⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3670,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1191,(R Z4163 u126 126),Z1191,Z1191⟩,(R u6 Z1915 6),Z2697⟩,⟨⟨Z619,Z3868,Z619,Z619⟩,Z1412,(R Z2112 u107 107),Z2833⟩,⟨⟨Z866,Z3978,Z866,Z866⟩,(R u91 Z1571 91),Z2356,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z1032,Z4087,Z1032,Z1032⟩,Z1733,Z2537,Z3373⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3724,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 Z1251 121),(R u70 Z1951 70),(R Z2747 u125 125)⟩,⟨⟨(R u70 Z670 70),Z3901,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1468,(R Z2164 u122 122),Z2853⟩,⟨⟨Z897,Z4001,Z897,Z897⟩,Z1615,(R u43 Z2388 43),(R u61 Z3168 61)⟩,⟨⟨(R u6 Z1071 6),Z4105,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1773,(R Z2588 u122 122),Z3443⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3780,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1307,(R u71 Z2000 71),Z2767⟩,⟨⟨Z755,Z3923,Z755,Z755⟩,Z1496,Z2276,Z2892⟩,⟨⟨(R u91 Z942 91),Z4037,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1640,(R Z2434 u107 107),Z3296⟩,⟨⟨Z1105,Z4122,Z1105,Z1105⟩,Z1830,Z2626,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3569,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1122 7),Z4136,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1839,(R Z2642 u123 123)⟩,⟨⟨Z421,Z3787,Z421,Z421⟩,(R Z1320 u122 122),Z2011,Z2777⟩,⟨⟨(R Z786 u76 76),Z3928,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1505,Z2307,Z2899⟩,⟨⟨Z963,Z4043,Z963,Z963⟩,(R u65 Z1673 65),(R (R Z2456 u44 44) u64 64),Z3307⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3632,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1168,Z4152,Z1168,Z1168⟩,Z1883,Z2686⟩,⟨⟨(R u12 (R u11 Z532 11) 12),Z3831,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,(R u12 Z1391 12),Z2054,Z2808⟩,⟨⟨(R u65 Z837 65),Z3954,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1543,Z2333,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z996,(R Z4061 u126 126),Z996,Z996⟩,Z1707,Z2486,Z3331⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3707,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1200,(R u6 Z1924 6),(R Z2723 u49 49)⟩,⟨⟨(R Z632 u69 69),Z3877,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1428,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2838⟩,⟨⟨Z876,Z3988,Z876,Z876⟩,(R u91 Z1578 91),Z2366,(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨Z1041,Z4093,Z1041,Z1041⟩,Z1744,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3382⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3756,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 Z1260 121),(R u7 Z1968 7),Z2753⟩,⟨⟨(R u70 Z679 70),Z3908,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1479 u125 125),(R Z2169 u122 122),Z2859⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4006,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1623,Z2410,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z1079,Z4110,Z1079,Z1079⟩,(R Z1796 u107 107),Z2594,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3603,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1139 71),Z4140,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1846,Z2674⟩,⟨⟨Z440,Z3805,Z440,Z440⟩,(R u91 Z1353 91),Z2025,Z2783⟩,⟨⟨Z792,Z3932,Z792,Z792⟩,Z1512,Z2315,Z2904⟩,⟨⟨(R Z977 u52 52),Z4047,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u65 Z1681 65),Z2464,(R Z3311 u126 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3652,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1176,(R Z4156 u126 126),Z1176,Z1176⟩,Z1890,Z2690⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3859,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,(R u12 Z1395 12),Z2062,Z2813⟩,⟨⟨Z849,Z3964,Z849,Z849⟩,Z1563,Z2342,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z1002,Z4079,Z1002,Z1002⟩,Z1721,(R u121 Z2522 121),Z3339⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3713,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1210,(R u70 Z1940 70),Z2732⟩,⟨⟨(R u6 Z650 6),Z3881,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1456,Z2147,Z2843⟩,⟨⟨Z884,Z3992,Z884,Z884⟩,Z1595,(R Z2379 u126 126),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R Z1051 u69 69),Z4097,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u43 Z1751 43),Z2571,Z3388⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3761,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1286,(R u7 Z1978 7),Z2757⟩,⟨⟨(R u71 Z721 71),Z3914,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1485,Z2261,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z928,(R Z4011 u126 126),Z928,Z928⟩,Z1629,Z2418,Z3257⟩,⟨⟨(R u70 Z1093 70),Z4115,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2617 u49 49) u52 52),Z3512⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3614,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z1148 71),Z4144,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1850,Z2678⟩,⟨⟨Z466,Z3820,Z466,Z466⟩,(R (R u91 (R Z1373 u75 75) 91) u123 123),Z2035,Z2792⟩,⟨⟨(R u65 Z821 65),(R Z3936 u126 126),(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1529 u126 126),(R Z2325 u125 125),Z2909⟩,⟨⟨Z982,Z4052,Z982,Z982⟩,Z1687,Z2470,(R Z3316 u126 126)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3658,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1186,(R Z4160 u126 126),Z1186,Z1186⟩,(R Z1901 u69 69),Z2694⟩,⟨⟨Z613,Z3863,Z613,Z613⟩,(R u91 Z1406 91),(R u121 Z2100 121),Z2824⟩,⟨⟨Z858,Z3972,Z858,Z858⟩,(R u91 Z1567 91),Z2348,Z3097⟩,⟨⟨Z1013,Z4084,Z1013,Z1013⟩,Z1727,(R u121 Z2529 121),Z3353⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3719,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1215,(R u70 Z1947 70),Z2739⟩,⟨⟨(R u70 Z664 70),Z3898,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1462,Z2156,Z2847⟩,⟨⟨Z894,Z3998,Z894,Z894⟩,(R Z1610 u64 64),(R u43 Z2383 43),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R Z1056 u69 69),Z4101,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u43 Z1760 43),Z2580,Z3436⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3775,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1294 u25 25) u58 58),(R u71 Z1994 71),Z2764⟩,⟨⟨(R Z735 u75 75),Z3918,(R Z735 u75 75),(R Z735 u75 75)⟩,Z1492,(R (R Z2272 u76 76) u107 107),Z2888⟩,⟨⟨(R u91 Z935 91),Z4032,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1637,(R Z2430 u107 107),(R Z3261 u125 125)⟩,⟨⟨(R u70 Z1100 70),Z4119,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1826,Z2621,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3618,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u71 Z1155 71),Z4148,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1876 u5 5),Z2682⟩,⟨⟨(R Z473 u76 76),Z3827,(R Z473 u76 76),(R Z473 u76 76)⟩,(R u12 Z1387 12),Z2045,(R Z2804 u126 126)⟩,⟨⟨(R u65 Z830 65),Z3942,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1533 u126 126),Z2329,(R u121 Z2943 121)⟩,⟨⟨Z991,Z4057,Z991,Z991⟩,Z1699,Z2482,Z3320⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3689,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1193,Z4164,Z1193,Z1193⟩,(R u6 Z1918 6),Z2698⟩,⟨⟨Z622,Z3873,Z622,Z622⟩,Z1414,Z2117,Z2834⟩,⟨⟨Z868,Z3982,Z868,Z868⟩,(R u91 Z1572 91),Z2357,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z1034,(R Z4088 u126 126),Z1034,Z1034⟩,Z1736,Z2541,Z3375⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3735,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 Z1252 121),Z1952,(R Z2748 u125 125)⟩,⟨⟨(R u70 Z673 70),Z3902,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1471,Z2165,Z2854⟩,⟨⟨Z898,Z4002,Z898,Z898⟩,Z1616,(R u43 Z2393 43),Z3178⟩,⟨⟨(R u6 Z1073 6),Z4106,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1775,(R Z2589 u122 122),Z3477⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3782,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1312,(R u71 Z2002 71),Z2768⟩,⟨⟨(R u12 Z758 12),Z3924,(R u12 Z758 12),(R u12 Z758 12)⟩,Z1497,(R Z2298 u41 41),Z2893⟩,⟨⟨Z947,Z4039,Z947,Z947⟩,(R u1 Z1644 1),Z2435,Z3297⟩,⟨⟨Z1110,Z4132,Z1110,Z1110⟩,Z1832,Z2627,Z3563⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
