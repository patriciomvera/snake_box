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
private def s2173072 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1153061708313116862) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 16644104312) (lf 1417261) (lf 1417261)) (lf 117111747289283) (lf 1585320401323032608)) (node (node (lf 270353) (lf 3490077) (lf 270353) (lf 270353)) (node (lf 8855301943827497287824) (lf 136351925076026) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 120410416439491) (lf 1071984270166999238)) (node (node (lf 12684894365) (lf 3359055) (lf 12684894365) (lf 12684894365)) (lf 1531963) (lf 123709085573321) (lf 130307900350669)) (node (node (lf 8412526040113757855876) (lf 3449251) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200551866527) (lf 999920078253867162) (lf 141303419363561))) (node (node (node (lf 303109) (lf 17248952513) (lf 303109) (lf 303109)) (node (lf 12684992677) (lf 15033171985) (lf 12684992677) (lf 12684992677)) (lf 56630151028807) (lf 9445746397715736690848)) (node (node (lf 5704687637) (lf 3195179) (lf 5704687637) (lf 5704687637)) (node (lf 1387139475112755220) (lf 126457259802696) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 7315497029) (lf 132506789388489)) (node (node (lf 53330676293661) (lf 3490135) (lf 53330676293661) (lf 53330676293661)) (lf 855786745484361882) (lf 14698569875) (lf 62129856929839)) (node (node (lf 15503515811) (lf 1105925) (lf 15503515811) (lf 15503515811)) (lf 106115691421873) (lf 123709890977997) (lf 1859763))) (node (node (node (lf 630801) (lf 3449251) (lf 630801) (lf 630801)) (node (lf 12819243183) (lf 105564391079976) (lf 12819243183) (lf 12819243183)) (lf 44535120453641) (lf 195719848296484)) (node (node (lf 3825475593) (lf 3309885) (lf 3825475593) (lf 3825475593)) (node (lf 846777897163456660) (lf 128657491050586) (lf 846777897163456660) (lf 846777897163456660)) (lf 6376005711) (lf 61030211084363)) (node (node (lf 11476983971) (lf 3391845) (lf 11476983971) (lf 11476983971)) (lf 103916399665309) (lf 121510330671253) (lf 132507192090799)) (node (node (lf 101716168335497) (lf 14227767301) (lf 101716168335497) (lf 101716168335497)) (lf 9445602264933327044768) (lf 1826911) (lf 140754200232120))) (node (node (node (lf 918828892453732484) (lf 3211535) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 62126769446953) (lf 123157382692916) (lf 62126769446953) (lf 62126769446953)) (lf 8560262142083443769540) (lf 1062977070777794724)) (node (node (lf 981871590655615122) (lf 3342661) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120639541) (lf 131956831289446) (lf 8120639541) (lf 8120639541)) (lf 16040845519) (lf 1071985919098699946)) (node (node (lf 88253503491431971867082756) (lf 3309933) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1432179870104240174) (lf 136354006204616) (lf 9372026984762365821102)) (node (node (lf 10994736874783114616866) (lf 17046683653) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8338874188302428700867) (lf 140202699612319) (lf 140753327849660)))) (node (node (node (node (lf 1335429) (lf 17249067233) (lf 1335429) (lf 1335429)) (node (lf 7315267629) (lf 12080021521) (lf 7315267629) (lf 7315267629)) (lf 125907840344261) (lf 141302345490649)) (node (node (lf 1319057) (lf 3195173) (lf 1319057) (lf 1319057)) (node (lf 12148170915) (lf 119859653066816) (lf 12148170915) (lf 12148170915)) (lf 981897982156300482) (lf 1071983720075411622)) (node (node (lf 14832607389) (lf 3260753) (lf 14832607389) (lf 14832607389)) (lf 105016045559963) (lf 132505178579145) (lf 16175177957)) (node (node (lf 56628003282983) (lf 3162491) (lf 56628003282983) (lf 56628003282983)) (lf 1581121) (lf 1810525) (lf 132507057856689))) (node (node (node (lf 1351813) (lf 141303956119745) (lf 1351813) (lf 1351813)) (node (lf 1433647) (lf 15435874321) (lf 1433647) (lf 1433647)) (lf 6912860231) (lf 15369789635)) (node (node (lf 117108525670547) (lf 3178801) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973740197) (lf 139651399532616) (lf 101716973740197) (lf 101716973740197)) (lf 13758980293) (lf 128108474212521)) (node (node (lf 1008894837821505680) (lf 3244381) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 35738222026781) (lf 186923151433796) (lf 69826572574799)) (node (node (lf 26940786663461) (lf 1089553) (lf 26940786663461) (lf 26940786663461)) (lf 141300197744817) (lf 14832853205) (lf 3080313))) (node (node (node (lf 630813) (lf 3383707) (lf 630813) (lf 630813)) (node (lf 16040452267) (lf 123156577386536) (lf 16040452267) (lf 16040452267)) (lf 1477224663142154248) (lf 128108474425541)) (node (node (lf 155037179543579) (lf 3350935) (lf 155037179543579) (lf 155037179543579)) (node (lf 12819259559) (lf 125359358771296) (lf 12819259559) (lf 12819259559)) (lf 7449731143) (lf 131407546245291)) (node (node (lf 15235113123) (lf 3539301) (lf 15235113123) (lf 15235113123)) (lf 106115557138605) (lf 972894631594852500) (lf 140203907735759)) (node (node (lf 128105521160357) (lf 15033171973) (lf 128105521160357) (lf 128105521160357)) (lf 5033730115) (lf 6510338127) (lf 1040443))) (node (node (node (lf 1302673) (lf 3326223) (lf 1302673) (lf 1302673)) (node (lf 106114751783085) (lf 131953475846196) (lf 106114751783085) (lf 106114751783085)) (lf 8560262142083443769480) (lf 196819964190758)) (node (node (lf 2214830101) (lf 3342663) (lf 2214830101) (lf 2214830101)) (node (lf 8120639529) (lf 136355146301546) (lf 8120639529) (lf 8120639529)) (lf 53331750412361) (lf 62129722712109)) (node (node (lf 125905424130211) (lf 3342703) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405487) (lf 12765570287955624935450) (lf 62129856946257)) (node (node (lf 102815948431523) (lf 11275395112) (lf 102815948431523) (lf 102815948431523)) (lf 46734412128323) (lf 9371954918371161129118) (lf 8523735135)))) (node (node (node (node (lf 1597575) (lf 141304358969537) (lf 1597575) (lf 1597575)) (node (lf 90673421238059478307651620) (lf 12885426193) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8412634141899923931268) (lf 123709890961617)) (node (node (lf 12013707411) (lf 3309863) (lf 12013707411) (lf 12013707411)) (node (lf 1466515) (lf 128655746220096) (lf 1466515) (lf 1466515)) (lf 1679437) (lf 128108608659625)) (node (node (lf 14966595743) (lf 3424597) (lf 14966595743) (lf 14966595743)) (lf 105015911276715) (lf 8855378520966094717072) (lf 16175177901)) (node (node (lf 96218610196643) (lf 3277179) (lf 96218610196643) (lf 96218610196643)) (lf 35738221944865) (lf 51133398294605) (lf 141303419314353))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 16107044881) (lf 7449485359) (lf 7449485359)) (lf 127007486189767) (lf 15504007331)) (node (node (lf 954848892909928580) (lf 3391797) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916265447573) (lf 126458065109076) (lf 103916265447573) (lf 103916265447573)) (lf 14832771277) (lf 136904835670185)) (node (node (lf 2617548835) (lf 3375457) (lf 2617548835) (lf 2617548835)) (lf 35738221977629) (lf 119311307530437) (lf 61030076833839)) (node (node (lf 26940786647049) (lf 12080021509) (lf 26940786647049) (lf 26940786647049)) (lf 141300197728441) (lf 123709890928845) (lf 25233924152))) (node (node (node (lf 1417361) (lf 3326217) (lf 1417361) (lf 1417361)) (node (lf 8781505959783715651750) (lf 131952670539816) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128106595147973) (lf 130307766132933)) (node (node (lf 102814874558611) (lf 3473729) (lf 102814874558611) (lf 102814874558611)) (node (lf 12752191654) (lf 136354475212896) (lf 12752191654) (lf 12752191654)) (lf 14027448519) (lf 131407411962059)) (node (node (lf 55528088969251) (lf 3457383) (lf 55528088969251) (lf 55528088969251)) (lf 12953559197) (lf 22952001606) (lf 131407411994799)) (node (node (lf 8560118009301034123428) (lf 15435874309) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624713411) (lf 8523604059) (lf 1702429935492874298))) (node (node (node (lf 1433735) (lf 3424537) (lf 1433735) (lf 1433735)) (node (lf 132504104607919) (lf 109963645616186) (lf 132504104607919) (lf 132504104607919)) (lf 12175256455500821782594) (lf 131407277777123)) (node (node (lf 6241361941) (lf 3457353) (lf 6241361941) (lf 6241361941)) (node (lf 12953526441) (lf 139654620758136) (lf 12953526441) (lf 12953526441)) (lf 62127843418185) (lf 62129722662957)) (node (node (lf 99517413531813) (lf 3457393) (lf 99517413531813) (lf 99517413531813)) (lf 12953575583) (lf 121510733439179) (lf 1657386792662171728)) (node (node (lf 129204361715875) (lf 13422878792) (lf 129204361715875) (lf 129204361715875)) (lf 55530505183301) (lf 53332690051153) (lf 1720444884026638398)))) (node (node (node (node (lf 873787397950718084) (lf 17249018097) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15906218155) (lf 14227767313) (lf 15906218155) (lf 15906218155)) (lf 1630279) (lf 9445746397716005191888)) (node (node (lf 945853788618653843) (lf 3457321) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 31339638464533) (lf 116561655005256) (lf 31339638464533) (lf 31339638464533)) (lf 5436448837) (lf 136904835915977)) (node (node (lf 999903581619609754) (lf 3359063) (lf 999903581619609754) (lf 999903581619609754)) (lf 855787295844221098) (lf 14698586323) (lf 1957999)) (node (node (lf 127005338443943) (lf 3441023) (lf 127005338443943) (lf 127005338443943)) (lf 11806208975238779568160) (lf 12839366271999406669852) (lf 9445818464107209818288))) (node (node (node (lf 756683911430455428) (lf 3285391) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7449468967) (lf 17046683665) (lf 7449468967) (lf 7449468967)) (lf 1035941177349128326) (lf 1876069)) (node (node (lf 466965) (lf 3522869) (lf 466965) (lf 466965)) (node (lf 846777897163571364) (lf 139652204838996) (lf 846777897163571364) (lf 846777897163571364)) (lf 15906611405) (lf 9150634525732254580904)) (node (node (lf 11208532131) (lf 3490145) (lf 11208532131) (lf 11208532131)) (lf 106115557187757) (lf 117112149942421) (lf 110621361574202983892762670)) (node (node (lf 10920724719606218129416) (lf 12885426181) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 7121298999747529801888) (lf 15101304989) (lf 141303956054201))) (node (node (node (lf 1679493) (lf 3260685) (lf 1679493) (lf 1679493)) (node (lf 62126769446959) (lf 105565196386356) (lf 62126769446959) (lf 62126769446959)) (lf 128107132035269) (lf 1062977070778040516)) (node (node (lf 120407194820755) (lf 3490115) (lf 120407194820755) (lf 120407194820755)) (node (lf 4362543157) (lf 131956697071716) (lf 4362543157) (lf 4362543157)) (lf 14966972619) (lf 1071986469458690250)) (node (node (lf 29140078370853) (lf 3391851) (lf 29140078370853) (lf 29140078370853)) (lf 1564735) (lf 136904298930377) (lf 140203773452463)) (node (node (lf 8560118009301034107016) (lf 16107044869) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14161600707) (lf 123710025195679) (lf 15906611389))) (node (node (node (lf 1695919) (lf 3162395) (lf 1695919) (lf 1695919)) (node (lf 132504104607913) (lf 125356808634426) (lf 132504104607913) (lf 132504104607913)) (lf 129206509478091) (lf 131407277777063)) (node (node (lf 10537361557) (lf 3195211) (lf 10537361557) (lf 10537361557)) (lf 136902151184565) (lf 101553901283135817486237712) (lf 16175177963)) (node (node (lf 6641602578041397330052) (lf 3252619) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12819325103) (lf 122610245066907) (lf 1657386792527724592)) (node (node (lf 1053937981860438178) (lf 15301927012) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97926681079912863791333380) (lf 12986944728738600452128) (lf 140203773386943))))) (node (node (node (node (node (lf 548899) (lf 140203706269886) (lf 548899) (lf 548899)) (node (lf 3020251173) (lf 17046757502) (lf 3020251173) (lf 3020251173)) (lf 125907840311491) (lf 123710025212121)) (node (node (lf 401425) (lf 3359011) (lf 401425) (lf 401425)) (node (lf 8855301943827363070096) (lf 139650460008506) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 129206509461699) (lf 1071984270166999206)) (node (node (lf 14832378013) (lf 3178833) (lf 14832378013) (lf 14832378013)) (lf 11584834534455803985946) (lf 132505178595529) (lf 130307900350637)) (node (node (lf 1368103) (lf 3473785) (lf 1368103) (lf 1368103)) (lf 17114325167) (lf 999920078253801626) (lf 132507192074449))) (node (node (node (lf 565253) (lf 17248821441) (lf 565253) (lf 565253)) (node (lf 15906218149) (lf 15033573472) (lf 15906218149) (lf 15906218149)) (lf 6912811079) (lf 9445746396616225063072)) (node (node (lf 46732801187861) (lf 3244331) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387141674136010772) (lf 128656283091016) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 7315628109) (lf 132506789388457)) (node (node (lf 6510092321) (lf 3539287) (lf 6510092321) (lf 6510092321)) (lf 1548349) (lf 981901281160872082) (lf 69826572574823)) (node (node (lf 15503581351) (lf 1106053) (lf 15503581351) (lf 15503581351)) (lf 106115691421857) (lf 15101305051) (lf 1728691))) (node (node (node (lf 237573) (lf 3482023) (lf 237573) (lf 237573)) (node (lf 16040468655) (lf 109962437656616) (lf 16040468655) (lf 16040468655)) (lf 44535120437257) (lf 1603340847750348836)) (node (node (lf 1261038684136964104) (lf 3277119) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 12819308723) (lf 131956025983066) (lf 12819308723) (lf 12819308723)) (lf 7449747535) (lf 13355938164705535279146)) (node (node (lf 12013854883) (lf 3424613) (lf 12013854883) (lf 12013854883)) (lf 12685107381) (lf 990910679573217476) (lf 140203907735783)) (node (node (lf 128105521160359) (lf 14228168788) (lf 128105521160359) (lf 128105521160359)) (lf 9445602263833815416992) (lf 6510338139) (lf 136904768684216))) (node (node (node (lf 385041) (lf 3244303) (lf 385041) (lf 385041)) (node (lf 91880723694654925561987088) (lf 125356405981236) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 7969930299079227113608) (lf 1892455)) (node (node (lf 981886983818403986) (lf 3162439) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362543145) (lf 136354877866086) (lf 4362543145) (lf 4362543145)) (lf 8781650092566125297862) (lf 1941613)) (node (node (lf 88255274378863047984037892) (lf 3342701) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 11732696719620923932718) (lf 136354476007624) (lf 9372026984762097385646)) (node (node (lf 10994736881380318609451) (lf 17046741118) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1613893) (lf 1144037465621479630) (lf 15839494332)))) (node (node (node (node (lf 1597573) (lf 17249067201) (lf 1597573) (lf 1597573)) (node (lf 4094009381) (lf 12080783412) (lf 4094009381) (lf 4094009381)) (lf 125908377215173) (lf 123710025179297)) (node (node (lf 1450129) (lf 3227941) (lf 1450129) (lf 1450129)) (node (lf 12148170899) (lf 123158187999296) (lf 12148170899) (lf 12148170899)) (lf 1053955576194228418) (lf 132506789404901)) (node (node (lf 8117414157133615939732) (lf 3342673) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399648939) (lf 132506252353741) (lf 132507057823949)) (node (node (lf 56628003266595) (lf 3187075) (lf 56628003266595) (lf 56628003266595)) (lf 35738356260913) (lf 53332555817045) (lf 141303419347153))) (node (node (node (lf 1613957) (lf 141303419248833) (lf 1613957) (lf 1613957)) (node (lf 3288719403) (lf 15436226662) (lf 3288719403) (lf 3288719403)) (lf 12027736546106405347394) (lf 15369789603)) (node (node (lf 117110136283283) (lf 3211569) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996995733) (lf 119860995244116) (lf 103915996995733) (lf 103915996995733)) (lf 14832738507) (lf 136905372803273)) (node (node (lf 1008911880453079184) (lf 3277149) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 33539064504365) (lf 186923151433748) (lf 69826572574767)) (node (node (lf 31338833174565) (lf 1187973) (lf 31338833174565) (lf 31338833174565)) (lf 141300197744801) (lf 121510733455517) (lf 25233924152))) (node (node (node (lf 630829) (lf 3178761) (lf 630829) (lf 630829)) (node (lf 12819226791) (lf 125355600674856) (lf 12819226791) (lf 12819226791)) (lf 1477224663142137864) (lf 128108474425509)) (node (node (lf 87421711769747) (lf 3375425) (lf 87421711769747) (lf 87421711769747)) (node (lf 104465954128038) (lf 126458870415456) (lf 104465954128038) (lf 104465954128038)) (lf 7449862223) (lf 130307900334283)) (node (node (lf 8338730055520019054755) (lf 3359079) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115557138589) (lf 990909030104334484) (lf 140203907735727)) (node (node (lf 101716705222793) (lf 15033475168) (lf 101716705222793) (lf 101716705222793)) (lf 5033746499) (lf 8523620447) (lf 876635))) (node (node (node (lf 1433745) (lf 3277077) (lf 1433745) (lf 1433745)) (node (lf 132503030849709) (lf 136351522422836) (lf 132503030849709) (lf 132503030849709)) (lf 8560262142083443753096) (lf 1612349146650951718)) (node (node (lf 4093911069) (lf 3375433) (lf 4093911069) (lf 4093911069)) (node (lf 12953526453) (lf 139653681234026) (lf 12953526453) (lf 12953526453)) (lf 62127843434569) (lf 59930565189709)) (node (node (lf 99517413499043) (lf 3375473) (lf 99517413499043) (lf 99517413499043)) (lf 106115691405471) (lf 122610379350227) (lf 62129856946225)) (node (node (lf 129204227498147) (lf 12080701492) (lf 129204227498147) (lf 129204227498147)) (lf 55530505150531) (lf 1144037465621381278) (lf 8523735103)))) (node (node (node (node (lf 1335443) (lf 141304358904033) (lf 1335443) (lf 1335443)) (node (lf 11879686315) (lf 12886089792) (lf 11879686315) (lf 11879686315)) (lf 8412670170696942895236) (lf 141302345474265)) (node (node (lf 14161191059) (lf 3375401) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 131954281152576) (lf 12550824099) (lf 12550824099)) (lf 5436448843) (lf 136905372803303)) (node (node (lf 12819095707) (lf 3473749) (lf 12819095707) (lf 12819095707)) (lf 105015911276699) (lf 8855446076609906966672) (lf 15906676941)) (node (node (lf 11342766243) (lf 3416479) (lf 11342766243) (lf 11342766243)) (lf 35737953509409) (lf 51133398294557) (lf 9445818464107210014928))) (node (node (node (lf 1122313) (lf 3195139) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 16107315312) (lf 3154468903) (lf 3154468903)) (lf 127007486173379) (lf 15772442819)) (node (node (lf 954862087519248516) (lf 3424565) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 101716973625493) (lf 128657088397396) (lf 101716973625493) (lf 101716973625493)) (lf 15906513101) (lf 9150666052579048063176)) (node (node (lf 2885984291) (lf 3408225) (lf 2885984291) (lf 2885984291)) (lf 11658630518499585654812) (lf 119311307530389) (lf 69826438291535)) (node (node (lf 10920724719606218145828) (lf 12080685108) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 141300197728433) (lf 15101305045) (lf 25233924152))) (node (node (node (lf 1679505) (lf 3178765) (lf 1679505) (lf 1679505)) (node (lf 1450033) (lf 136350717116456) (lf 1450033) (lf 1450033)) (lf 119311039013063) (lf 130307766132901)) (node (node (lf 120407060603027) (lf 3506497) (lf 120407060603027) (lf 120407060603027)) (node (lf 12752142502) (lf 139653010145376) (lf 12752142502) (lf 12752142502)) (lf 14966989007) (lf 131407411962027)) (node (node (lf 29140078338083) (lf 3506535) (lf 29140078338083) (lf 29140078338083)) (lf 12685058221) (lf 123709622493385) (lf 140203773485263)) (node (node (lf 8560081976655523119240) (lf 15436128358) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14161584323) (lf 8523604047) (lf 17248919773))) (node (node (node (lf 1695879) (lf 3473689) (lf 1695879) (lf 1695879)) (node (lf 106114751766697) (lf 116560715481146) (lf 106114751766697) (lf 106114751766697)) (lf 12175328519692063703115) (lf 128108608643271)) (node (node (lf 6241624093) (lf 3490121) (lf 6241624093) (lf 6241624093)) (lf 16711688377) (lf 62128917192781) (lf 13429734148749316948012)) (node (node (lf 125905692598437) (lf 3482023) (lf 125905692598437) (lf 125905692598437)) (lf 17114341567) (lf 121510733439131) (lf 1657386792662171696)) (node (node (lf 129205167055019) (lf 14228185172) (lf 129205167055019) (lf 129205167055019)) (lf 55531042054213) (lf 53332689952801) (lf 141304358887647)))) (node (node (node (node (lf 1089541) (lf 17249018081) (lf 1089541) (lf 1089541)) (node (lf 11879686309) (lf 14228267092) (lf 11879686309) (lf 11879686309)) (lf 4899528771) (lf 8302034753247350751392)) (node (node (lf 1220629) (lf 3506473) (lf 1220629) (lf 1220629)) (node (lf 33538661720085) (lf 119860189937736) (lf 33538661720085) (lf 33538661720085)) (lf 6241787981) (lf 136904835915945)) (node (node (lf 1318945) (lf 3408215) (lf 1318945) (lf 1318945)) (lf 855787295844221082) (lf 14295916739) (lf 62129856929895)) (node (node (lf 15503532199) (lf 3473791) (lf 15503532199) (lf 15503532199)) (lf 11806208975238511067168) (lf 12839366271999406604316) (lf 9445818464106941382832))) (node (node (node (lf 900799099506311300) (lf 3326211) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449600047) (lf 17046839422) (lf 7449600047) (lf 7449600047)) (lf 1646665) (lf 59930162274341)) (node (node (lf 270345) (lf 3391803) (lf 270345) (lf 270345)) (node (lf 846777897163571348) (lf 123159932829786) (lf 846777897163571348) (lf 846777897163571348)) (lf 8707854109071898132676) (lf 9150666052579047833768)) (node (node (lf 11476967587) (lf 3514795) (lf 11476967587) (lf 11476967587)) (lf 106115557187741) (lf 121510599237829) (lf 132507192090855)) (node (node (lf 101716168335525) (lf 12885991488) (lf 101716168335525) (lf 101716168335525)) (lf 9445602264933595545776) (lf 14832804045) (lf 136904835801273))) (node (node (node (lf 1417373) (lf 3293453) (lf 1417373) (lf 1417373)) (node (lf 35737416605737) (lf 109963242962996) (lf 35737416605737) (lf 35737416605737)) (lf 128107668906181) (lf 1062977070778040484)) (node (node (lf 120409073901723) (lf 3178821) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524816023605) (lf 136354743648356) (lf 66524816023605) (lf 66524816023605)) (lf 16040714443) (lf 1071986469458690218)) (node (node (lf 55528357437477) (lf 3441003) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244527) (lf 1117015867454554312) (lf 9372026984762366017742)) (node (node (lf 1400875) (lf 16107217008) (lf 1400875) (lf 1400875)) (lf 15235342531) (lf 140202833862863) (lf 17181802716))) (node (node (node (lf 927837191354318982) (lf 3195163) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7084346957107568115856) (lf 126456320278586) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 120410282221763) (lf 128108608413863)) (node (node (lf 12684861595) (lf 3244363) (lf 12684861595) (lf 12684861595)) (lf 136901614280873) (lf 114912858317001) (lf 132507057873101)) (node (node (lf 8412490009117514285188) (lf 3375481) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12819325087) (lf 122610245001371) (lf 132507192107241)) (node (node (lf 1053944579064430763) (lf 15436144742) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 97926681115943859833552900) (lf 1585320401457348640) (lf 140754603065566))))) (node (node (node (node (node (lf 141841429446660) (lf 17249067257) (lf 141841429446660) (lf 141841429446660)) (node (lf 3288703013) (lf 11274616849) (lf 3288703013) (lf 3288703013)) (lf 125908377182403) (lf 141302345490653)) (node (node (lf 663569) (lf 3522851) (lf 663569) (lf 663569)) (node (lf 1482931) (lf 109964048269376) (lf 1482931) (lf 1482931)) (lf 129207314800843) (lf 1044962122311188646)) (node (node (lf 12684861589) (lf 3211601) (lf 12684861589) (lf 12684861589)) (lf 105016045559987) (lf 132506252353743) (lf 15906726093)) (node (node (lf 25841275035683) (lf 3506553) (lf 25841275035683) (lf 25841275035683)) (lf 17114325151) (lf 990912328639266970) (lf 141303419347177))) (node (node (node (lf 1122437) (lf 141303956250849) (lf 1122437) (lf 1122437)) (node (lf 15906349229) (lf 15301640209) (lf 15906349229) (lf 15906349229)) (lf 5302181955) (lf 15504023779)) (node (node (lf 10182981059645553156100) (lf 3309867) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 11363464596172608667668) (lf 131954818023496) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 100344827939109294114947140) (lf 136904835899593)) (node (node (lf 123708011454621) (lf 3359067) (lf 123708011454621) (lf 123708011454621)) (lf 35738222026805) (lf 1744981) (lf 62129856897103)) (node (node (lf 8486285992611741450374) (lf 139269) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197744829) (lf 123709890977949) (lf 15168323762))) (node (node (node (lf 368645) (lf 3514795) (lf 368645) (lf 368645)) (node (lf 11745452199) (lf 116559507521576) (lf 11745452199) (lf 11745452199)) (lf 1477224663142154308) (lf 1603340847750348836)) (node (node (lf 1269787) (lf 3309887) (lf 1269787) (lf 1269787)) (node (lf 12416606375) (lf 136354072559706) (lf 12416606375) (lf 12416606375)) (lf 6375989323) (lf 131407546245347)) (node (node (lf 15235080355) (lf 3457381) (lf 15235080355) (lf 15235080355)) (lf 12685107373) (lf 8117540287063797563540) (lf 132507192058063)) (node (node (lf 101716705222821) (lf 14630469637) (lf 101716705222821) (lf 101716705222821)) (lf 1597507) (lf 53332690034767) (lf 1040491))) (node (node (node (lf 647185) (lf 3260687) (lf 647185) (lf 647185)) (node (lf 91882494582086001678942224) (lf 126455917625396) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8560226109437932765320) (lf 61029808136231)) (node (node (lf 981886983952621714) (lf 3211591) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 66524816023593) (lf 139653412798566) (lf 66524816023593) (lf 66524816023593)) (lf 1712209) (lf 62129722712165)) (node (node (lf 95119098552483) (lf 3211631) (lf 95119098552483) (lf 95119098552483)) (lf 1432213954964701230) (lf 1117015867454554312) (lf 9372022478413690945710)) (node (node (lf 102816082665643) (lf 1105937) (lf 102816082665643) (lf 102816082665643)) (lf 46734143692867) (lf 1008928926708908190) (lf 140753327849660)))) (node (node (node (node (lf 1204359) (lf 141304358969585) (lf 1204359) (lf 1204359)) (node (lf 7315234853) (lf 12482723857) (lf 7315234853) (lf 7315234853)) (lf 125908377247941) (lf 141302345490641)) (node (node (lf 1712273) (lf 3211559) (lf 1712273) (lf 1712273)) (node (lf 1532083) (lf 125357211287616) (lf 1532083) (lf 1532083)) (lf 1053962173398221003) (lf 136904835916005)) (node (node (lf 10805829787) (lf 3375445) (lf 10805829787) (lf 10805829787)) (lf 103916399648923) (lf 132506252353737) (lf 132507057823917)) (node (node (lf 1324083581899038754) (lf 3195259) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 35738356228145) (lf 53332555817037) (lf 141303419347121))) (node (node (node (lf 1122439) (lf 9482770504547611443392) (lf 1122439) (lf 1122439)) (node (lf 3288719399) (lf 15704342545) (lf 3288719399) (lf 3288719399)) (lf 113812943986883) (lf 15772475619)) (node (node (lf 117110136348821) (lf 3309873) (lf 117110136348821) (lf 117110136348821)) (node (lf 99517816152213) (lf 123159530176596) (lf 99517816152213) (lf 99517816152213)) (lf 15906480331) (lf 136905372803241)) (node (node (lf 1008911880453062800) (lf 3342685) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 33539064504349) (lf 186922681532436) (lf 69826438324327)) (node (node (lf 22542605918217) (lf 11274616837) (lf 22542605918217) (lf 22542605918217)) (lf 106115557171377) (lf 14832853197) (lf 25233924152))) (node (node (node (lf 9887797121271134814212) (lf 3211529) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 16040452263) (lf 126455112319016) (lf 16040452263) (lf 16040452263)) (lf 114912455614661) (lf 130307497681093)) (node (node (lf 102815008792731) (lf 3408193) (lf 102815008792731) (lf 102815008792731)) (node (lf 12752191666) (lf 128657893703776) (lf 12752191666) (lf 12752191666)) (lf 100949364644900102929465414) (lf 130307900334251)) (node (node (lf 1351717) (lf 3408231) (lf 1351717) (lf 1351717)) (lf 12953559221) (lf 990910679573102740) (lf 140203773485287)) (node (node (lf 128105521225897) (lf 15301640197) (lf 128105521225897) (lf 128105521225897)) (lf 1450199766641705027) (lf 69825498701903) (lf 876603))) (node (node (node (lf 1695889) (lf 3375385) (lf 1695889) (lf 1695889)) (node (lf 106114751783081) (lf 139650057355316) (lf 106114751783081) (lf 106114751783081)) (lf 1663051) (lf 196819494158374)) (node (node (lf 6241394717) (lf 3408201) (lf 6241394717) (lf 6241394717)) (node (lf 12416622761) (lf 136355548954736) (lf 12416622761) (lf 12416622761)) (lf 62128917192783) (lf 59930565189677)) (node (node (lf 125905692565667) (lf 3408241) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117051) (lf 122610379350219) (lf 62129856716849)) (node (node (lf 129205167038635) (lf 12483354682) (lf 129205167038635) (lf 129205167038635)) (lf 55531042021443) (lf 1144036915530023070) (lf 8523604031)))) (node (node (node (node (lf 1597587) (lf 141304358904001) (lf 1597587) (lf 1597587)) (node (lf 11611234469) (lf 13422362641) (lf 11611234469) (lf 11611234469)) (lf 8412670172895966150788) (lf 141302345441489)) (node (node (lf 12013756563) (lf 3408169) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 136352327729216) (lf 12550824083) (lf 12550824083)) (lf 5167996997) (lf 132506789404873)) (node (node (lf 14966579355) (lf 3490133) (lf 14966579355) (lf 14966579355)) (lf 105015911211163) (lf 8855446076609906933904) (lf 15906676909)) (node (node (lf 127004935774371) (lf 3359103) (lf 127004935774371) (lf 127004935774371)) (lf 96716463925156082222497824) (lf 53332555767885) (lf 9445818464107210014896))) (node (node (node (lf 4899282953) (lf 3219847) (lf 4899282953) (lf 4899282953)) (node (lf 4228243499) (lf 16643981329) (lf 4228243499) (lf 4228243499)) (lf 927851487757353094) (lf 15772442787)) (node (node (lf 270357) (lf 3473717) (lf 270357) (lf 270357)) (node (lf 103915996881045) (lf 131955623329876) (lf 103915996881045) (lf 103915996881045)) (lf 14832738501) (lf 9150666052579048063144)) (node (node (lf 2886000675) (lf 3440993) (lf 2886000675) (lf 2886000675)) (lf 11658617006051033448476) (lf 121510330785989) (lf 69826438291503)) (node (node (lf 10920724715757726105608) (lf 12482723845) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 141300197695665) (lf 123709890928797) (lf 141303956185305))) (node (node (node (lf 1286277) (lf 3195149) (lf 1286277) (lf 1286277)) (node (lf 35737416622121) (lf 139649252048936) (lf 35737416622121) (lf 35737416622121)) (lf 128107668906183) (lf 128108474179749)) (node (node (lf 120409073885339) (lf 3522881) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515577) (lf 126459138850916) (lf 1515577) (lf 1515577)) (lf 16040730831) (lf 131407411765419)) (node (node (lf 55528357404707) (lf 3539303) (lf 55528357404707) (lf 55528357404707)) (lf 12685058205) (lf 136904298930389) (lf 140203773485231)) (node (node (lf 8560118005452542083208) (lf 15704342533) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15235326147) (lf 123710025195727) (lf 17248919741))) (node (node (node (lf 1433759) (lf 3490073) (lf 1433759) (lf 1433759)) (node (lf 132503030833321) (lf 119859250413626) (lf 132503030833321) (lf 132503030833321)) (lf 12175328519692063694914) (lf 128108608643239)) (node (node (lf 85837127663781805736280084) (lf 3539273) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16711622825) (lf 62128917192777) (lf 13429720636300764741676)) (node (node (lf 125906229469349) (lf 3506545) (lf 125906229469349) (lf 125906229469349)) (lf 140200686117039) (lf 121510733373595) (lf 13577312605488510795824)) (node (node (lf 129205167022243) (lf 14630838362) (lf 129205167022243) (lf 129205167022243)) (lf 55531042086981) (lf 53332555735073) (lf 141304358887615)))) (node (node (node (node (lf 73733) (lf 17249018049) (lf 73733) (lf 73733)) (node (lf 12685025453) (lf 14630469649) (lf 12685025453) (lf 12685025453)) (lf 56629748359235) (lf 9445746397716005191840)) (node (node (lf 3557007381) (lf 3522857) (lf 3557007381) (lf 3557007381)) (node (lf 1387141674337476644) (lf 123158724870216) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 7315529805) (lf 128108608430249)) (node (node (lf 4362346525) (lf 3424599) (lf 4362346525) (lf 4362346525)) (lf 855787295844155546) (lf 14295916691) (lf 69826572574827)) (node (node (lf 11745419427) (lf 3506559) (lf 11745419427) (lf 11745419427)) (lf 11806208974138999439392) (lf 12839352759550854397980) (lf 9445818463007429755056))) (node (node (node (lf 237585) (lf 3350935) (lf 237585) (lf 237585)) (node (lf 11879702699) (lf 98967321215016) (lf 11879702699) (lf 11879702699)) (lf 44535120453701) (lf 195720318328900)) (node (node (lf 466953) (lf 3440955) (lf 466953) (lf 466953)) (node (lf 828761849185206420) (lf 125358956118106) (lf 828761849185206420) (lf 828761849185206420)) (lf 1695823) (lf 9150666052578913616040)) (node (node (lf 12013838499) (lf 3539297) (lf 12013838499) (lf 12013838499)) (lf 12953559227) (lf 121510599237781) (lf 140203907735787)) (node (node (lf 128104447402149) (lf 13422362629) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933595545760) (lf 14832803997) (lf 140754200363224))) (node (node (node (lf 1679517) (lf 3326221) (lf 1679517) (lf 1679517)) (node (lf 62125695672361) (lf 116560312827956) (lf 62125695672361) (lf 62125695672361)) (lf 128106595131529) (lf 1044961022799544484)) (node (node (lf 120409073868947) (lf 3195205) (lf 120409073868947) (lf 120409073868947)) (node (lf 3825639465) (lf 139653278580836) (lf 3825639465) (lf 3825639465)) (lf 14966972615) (lf 1071986469458493610)) (node (node (lf 55528894308389) (lf 3178861) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956091) (lf 123159866671304) (lf 9372026984762366017710)) (node (node (lf 58827831877675) (lf 16643981317) (lf 58827831877675) (lf 58827831877675)) (lf 14161633475) (lf 140202833862815) (lf 17181802684))) (node (node (node (lf 1187857) (lf 3244315) (lf 1187857) (lf 1187857)) (node (lf 8855234388183685070992) (lf 128655343566906) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129206375243971) (lf 131407143526567)) (node (node (lf 14832345243) (lf 3342667) (lf 14832345243) (lf 14832345243)) (lf 136902151184553) (lf 123709085573325) (lf 132507057873069)) (node (node (lf 8412526037914533249156) (lf 3408249) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 17114325179) (lf 120410684874907) (lf 132507192107217)) (node (node (lf 1053944578930204834) (lf 15704580202) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 117111478853827) (lf 12986944728738600452128) (lf 140754603065534))))) (node (node (node (node (node (lf 1204357) (lf 17249067249) (lf 1204357) (lf 1204357)) (node (lf 4094042157) (lf 11275477032) (lf 4094042157) (lf 4094042157)) (lf 117111747322053) (lf 123710025212065)) (node (node (lf 1187977) (lf 3178789) (lf 1187977) (lf 1187977)) (node (lf 12550840499) (lf 116561118134336) (lf 12550840499) (lf 12550840499)) (lf 129207314768067) (lf 1071984270166769830)) (node (node (lf 14832345237) (lf 3244369) (lf 14832345237) (lf 14832345237)) (lf 105016045559979) (lf 123709085556937) (lf 15906726061)) (node (node (lf 56627600613411) (lf 3539321) (lf 56627600613411) (lf 56627600613411)) (lf 9371810785588751483038) (lf 999919527894007962) (lf 132507057856721))) (node (node (node (lf 1220741) (lf 141303956250817) (lf 1220741) (lf 1220741)) (node (lf 8707709976289488486564) (lf 15302008932) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6912794691) (lf 15772459235)) (node (node (lf 99516339626131) (lf 3391789) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447603) (lf 136352864600136) (lf 103916265447603) (lf 103916265447603)) (lf 14027432139) (lf 136904835899561)) (node (node (lf 864779649745649808) (lf 3195229) (lf 864779649745649808) (lf 864779649745649808)) (lf 35738222026797) (lf 51132995510293) (lf 62129856897071)) (node (node (lf 1384489) (lf 1187845) (lf 1384489) (lf 1384489)) (lf 141300197744825) (lf 121510733455565) (lf 2039929))) (node (node (node (lf 368669) (lf 3547567) (lf 368669) (lf 368669)) (node (lf 12819226795) (lf 119858042454056) (lf 12819226795) (lf 12819226795)) (lf 1477220814650114056) (lf 130307766132963)) (node (node (lf 155035032059931) (lf 3326271) (lf 155035032059931) (lf 155035032059931)) (node (lf 12819308711) (lf 139652607492186) (lf 12819308711) (lf 12819308711)) (lf 6375989319) (lf 131407546245323)) (node (node (lf 12013887651) (lf 3506533) (lf 12013887651) (lf 12013887651)) (lf 12685107357) (lf 990910679573217428) (lf 132507192058031)) (node (node (lf 128104984289445) (lf 14630821978) (lf 128104984289445) (lf 128104984289445)) (lf 4765294659) (lf 69825498701915) (lf 1040475))) (node (node (node (lf 148439304618000) (lf 3293455) (lf 148439304618000) (lf 148439304618000)) (node (lf 97318524526761) (lf 128654940913716) (lf 97318524526761) (lf 97318524526761)) (lf 8560262138234951729288) (lf 196819964190790)) (node (node (lf 1286173) (lf 3227975) (lf 1286173) (lf 1286173)) (node (lf 8120705081) (lf 131957099724906) (lf 8120705081) (lf 8120705081)) (lf 53331750412365) (lf 62129722712141)) (node (node (lf 99517145063587) (lf 3285391) (lf 99517145063587) (lf 99517145063587)) (lf 12953575611) (lf 1794139) (lf 1974385)) (node (node (lf 129204361732267) (lf 1187975) (lf 129204361732267) (lf 129204361732267)) (lf 55530236715075) (lf 1144037465621479582) (lf 2089087)))) (node (node (node (node (lf 1335431) (lf 141304358969569) (lf 1335431) (lf 1335431)) (node (lf 7315365933) (lf 12483436602) (lf 7315365933) (lf 7315365933)) (lf 7822338331541218279556) (lf 141302345490593)) (node (node (lf 10403094675) (lf 3227943) (lf 10403094675) (lf 10403094675)) (node (lf 1466531) (lf 126456722931776) (lf 1466531) (lf 1466531)) (lf 1053962173398212802) (lf 128108608659657)) (node (node (lf 12819112095) (lf 3391829) (lf 12819112095) (lf 12819112095)) (lf 103916399583387) (lf 8265082710607389065360) (lf 16175177933)) (node (node (lf 1324114368627269666) (lf 3219847) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 35738356162593) (lf 53332555816989) (lf 141303419314385))) (node (node (node (lf 1368199) (lf 3162371) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 15704662122) (lf 4228259887) (lf 4228259887)) (lf 127007083520195) (lf 15504007363)) (node (node (lf 810733704834072708) (lf 3375413) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103916265447589) (lf 125358553464916) (lf 103916265447589) (lf 103916265447589)) (lf 14027432133) (lf 132506789159081)) (node (node (lf 1335331) (lf 3318163) (lf 1335331) (lf 1335331)) (lf 35738221977645) (lf 1531274456545656852) (lf 61030076833871)) (node (node (lf 26940786663433) (lf 11275378728) (lf 26940786663433) (lf 26940786663433)) (lf 106115557171361) (lf 14832853149) (lf 25233924152))) (node (node (node (lf 1286289) (lf 3227913) (lf 1286289) (lf 1286289)) (node (lf 16040583343) (lf 128654135607336) (lf 16040583343) (lf 16040583343)) (lf 119310502125765) (lf 125909316706469)) (node (node (lf 120407194837147) (lf 3440961) (lf 120407194837147) (lf 120407194837147)) (node (lf 12349489318) (lf 131956428636256) (lf 12349489318) (lf 12349489318)) (lf 14027448523) (lf 130307900137643)) (node (node (lf 29139809902627) (lf 3424615) (lf 29139809902627) (lf 29139809902627)) (lf 12953559213) (lf 778311) (lf 131407411994831)) (node (node (lf 6789194545579406164104) (lf 15301910628) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13356277955) (lf 6376087631) (lf 745531))) (node (node (node (lf 1302663) (lf 3408153) (lf 1302663) (lf 1302663)) (node (lf 132503030849705) (lf 105565599039546) (lf 132503030849705) (lf 132503030849705)) (lf 58829979639883) (lf 1612349146650951718)) (node (node (lf 4093878293) (lf 3424585) (lf 4093878293) (lf 4093878293)) (node (lf 16711622837) (lf 139654083887216) (lf 16711622837) (lf 16711622837)) (lf 53331750395977) (lf 62129722662989)) (node (node (lf 125906229436579) (lf 3441009) (lf 125906229436579) (lf 125906229436579)) (lf 12953575599) (lf 122610379350171) (lf 62129722499121)) (node (node (lf 102816082649251) (lf 12886007872) (lf 102816082649251) (lf 102816082649251)) (lf 46734412161093) (lf 1843297) (lf 69826438225983)))) (node (node (node (node (lf 1597603) (lf 141304358772929) (lf 1597603) (lf 1597603)) (node (lf 12684992683) (lf 13422960712) (lf 12684992683) (lf 12684992683)) (lf 8412670172896167501956) (lf 141302345441441)) (node (node (lf 14161240211) (lf 3424553) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 139650862661696) (lf 1482805) (lf 1482805)) (lf 7315497035) (lf 132506789404841)) (node (node (lf 14966841503) (lf 3539285) (lf 14966841503) (lf 14966841503)) (lf 102816351084699) (lf 8855446076609772716176) (lf 8855504637150434525356)) (node (node (lf 11745435815) (lf 3383707) (lf 11745435815) (lf 11745435815)) (lf 11806208975238779568176) (lf 53332555767837) (lf 8892402629997261095088))) (node (node (node (lf 9740205152083120300036) (lf 3227907) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 4228243495) (lf 16644186232) (lf 4228243495) (lf 4228243495)) (lf 1035937878814244998) (lf 8634112179769926238370)) (node (node (lf 172041) (lf 3506485) (lf 172041) (lf 172041)) (node (lf 6936804533563976614036) (lf 136353669906516) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 15906480325) (lf 8855486620552901755048)) (node (node (lf 1306066984232058915) (lf 3473761) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 106115557187765) (lf 121510330785941) (lf 110621361578709332567638062)) (node (node (lf 10920724719606218145800) (lf 12483338298) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 141300197695649) (lf 15101305037) (lf 141303956185273))) (node (node (node (lf 1417349) (lf 3244301) (lf 1417349) (lf 1417349)) (node (lf 62125695688745) (lf 102266661453876) (lf 62125695688745) (lf 62125695688745)) (lf 119311039013061) (lf 130307497435301)) (node (node (lf 102815008776339) (lf 3547567) (lf 102815008776339) (lf 102815008776339)) (node (lf 35737953542185) (lf 128658162139236) (lf 35737953542185) (lf 35737953542185)) (lf 13893198023) (lf 129207851638955)) (node (node (lf 55528894275619) (lf 3359083) (lf 55528894275619) (lf 55528894275619)) (lf 7084401006900703232156) (lf 136903762026697) (lf 140203773452495)) (node (node (lf 8560118009301034123400) (lf 15704563818) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624729795) (lf 140202833862875) (lf 17248788669))) (node (node (node (lf 1695903) (lf 3522841) (lf 1695903) (lf 1695903)) (node (lf 132504104607917) (lf 123157785346106) (lf 132504104607917) (lf 132504104607917)) (lf 120410416455883) (lf 131407277777095)) (node (node (lf 10805813403) (lf 3162443) (lf 10805813403) (lf 10805813403)) (lf 106115288703145) (lf 101553310987325458780586000) (lf 132507057873125)) (node (node (lf 125906229502117) (lf 3539313) (lf 125906229502117) (lf 125906229502117)) (lf 140200686117023) (lf 122610245066955) (lf 1657386792661942320)) (node (node (lf 837765199746654370) (lf 15033491552) (lf 837765199746654370) (lf 837765199746654370)) (lf 97926090784102505085681668) (lf 1585320401457348688) (lf 141304358756543)))) (node (node (node (node (lf 172037) (lf 17248952545) (lf 172037) (lf 172037)) (node (lf 15906250925) (lf 14630920282) (lf 15906250925) (lf 15906250925)) (lf 5302198343) (lf 9445746397716005126304)) (node (node (lf 5704491029) (lf 3162411) (lf 5704491029) (lf 5704491029)) (node (lf 1387141674337476628) (lf 125357748158536) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 6241755205) (lf 136905372803301)) (node (node (lf 6509830173) (lf 3473751) (lf 6509830173) (lf 6509830173)) (lf 846779546229620890) (lf 14698569923) (lf 62129856929871)) (node (node (lf 127005338427555) (lf 3539327) (lf 127005338427555) (lf 127005338427555)) (lf 106115691421881) (lf 123709890978005) (lf 1859795))) (node (node (node (lf 368657) (lf 3416479) (lf 368657) (lf 368657)) (node (lf 11879702695) (lf 102265856147496) (lf 11879702695) (lf 11879702695)) (lf 40136939708425) (lf 195720318328868)) (node (node (lf 2214764553) (lf 3277117) (lf 2214764553) (lf 2214764553)) (node (lf 846776247694688404) (lf 126458467762266) (lf 846776247694688404) (lf 846776247694688404)) (lf 5436465223) (lf 1925227)) (node (node (lf 15235063971) (lf 3375461) (lf 15235063971) (lf 15235063971)) (lf 103916399665325) (lf 119311307415701) (lf 132507192090831)) (node (node (lf 128104984289447) (lf 13422862408) (lf 128104984289447) (lf 128104984289447)) (lf 9445602264933595480224) (lf 8265136760400524181660) (lf 140754200363192))) (node (node (node (lf 1679533) (lf 3162383) (lf 1679533) (lf 1679533)) (node (lf 62126769446957) (lf 119858847760436) (lf 62126769446957) (lf 62126769446957)) (lf 128107668971721) (lf 1062975421309026468)) (node (node (lf 837756402579759250) (lf 3227973) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279119913) (lf 128658296356966) (lf 66524279119913) (lf 66524279119913)) (lf 16040714439) (lf 1062978719843958954)) (node (node (lf 55528894341157) (lf 3195245) (lf 55528894341157) (lf 55528894341157)) (lf 69823350956079) (lf 136354476007636) (lf 8855513644349823500462)) (node (node (lf 10994520702001000833058) (lf 16644087928) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15235375299) (lf 140202699612367) (lf 17181671612))) (node (node (node (lf 139273) (lf 3277083) (lf 139273) (lf 139273)) (node (lf 8855301943827497320592) (lf 131953878499386) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129207314784459) (lf 127008828350631)) (node (node (lf 10805813397) (lf 3457357) (lf 10805813397) (lf 10805813397)) (lf 1116998273120764072) (lf 132505178595533) (lf 15906726117)) (node (node (lf 8412526040113556504708) (lf 3424633) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551866543) (lf 999920078253867210) (lf 132507192107185)) (node (node (lf 1053944579064422562) (lf 16107233392) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125907571876035) (lf 1585320401457250336) (lf 140754602934462))))))
set_option maxRecDepth 524288 in
private def p2173072 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1845458a6116d62dc440287a50da61ff25bfc62d0f492dc656882db06461eac4be883f11620a7c04d8b7096fb20cc0024b7193ee272c3d2809916712dae3cf86d90e321d345658b710fb616ec5568b7b14c22dcc5b588ae96f70b541664b798a522dde424890c96eb197c32c86a702f12dce050829e96e320145b7cad115f22db64bd8b6b9092252c5b4c66916cf060c1694b65800a057c59a4b6396660c3c0fa81ed144627dc4e587c715760d1c5adc06116a716b42c28b498a42147c00c4b339446272c5998b490f3e1e8418f8b5316b62b4c3e38abb068e0d142c28b618b5a01825adcb5316662d243d0831f0642288c4fb89cb07022d1c5af86dc96a72ccc5a487a1063e0c8451189f713962d2c569838106fe01ec23c8b5a96932ccc51189f713962d245698b61168e1b845b1831f063a0a4c14a8b5300312d8e4fb8a2316922b4c5b08b470db6272c5af4b6196922b4c5998a2313ee272c1c0831d06420a4c14a801916ba1b7c5afc34716292d7651189cb08fa2d6e1a3834500c12d265998a2313ee272c3e38abb1692121c5a5831f16a30a4c14a801896970d1c5a54b498dbe2c541a385af063e1e8c2c24b33944627dc4e58b5101f62ccc06d80dd16722d645a38ad316962c545a44b598db61b8411284ad00c12cce5a880fb1446272c58a8b3296a32d4406e829515760c643e38b5786fa2b4a5a8ca2313ee272c59c8b5901aa2d5c00c829306322d4458a86da96b3272c4fb8abb0f8e2b4c5ac801905262c625accb59139627dc59c828d06322d445a986e096b32aec3e38ad307022c9a5abca231396035458a8b3a96ab2aec07087c701fa2b4c40287de96a7288c4fb848709062aec03d87c706fe2b4a5a8c113144627dc4e5824f00f61d4c26d8ad316921f1c55d80d516292cce55d87c715a62d2451189f713960c8c18480fb061a0cf41a2834315160184530847d095611e459980d7022a006431a86db0e321d345658b4d15a22d3e40287fe969b0b6c3d5897b12fa212441f894b116219a414e8183029a052a599cabb0f8e2b4c51189f700f61d5436d86270fb62b244028ad105b61eac4bd897d109220fc4a588b1053a05745998a489697288c4e587c715760d1423f80609693288c4fb89cb0dbe1b7431986350032037406b8abb0f8e2d1c5694b339396288c55d87cb159a2c5459982d2968f1d543a9807a9667288c4fb8183166611e40cb807a968b21845a1c04d10ab20d442a4b338dbe1b7431687190cd22b2a597c30f01f60c2406d80dd165e0c8c51189f713962ccc00c8b3b159a1f143728ad3067a0d141a18a8b00c229842d6847b05b615fc3d585df12fa25fc03d883f108222c44a0896f053a18f40ae83e3149212ec27287710ef21c6438d8253159606641284b33944627dc599814b16862b3436d86df09b6093403d4b4383060c8c19e83431516298416d87ab12f625f4424883f129622c414e815d149206545a0cacb167f1c6c3344b33825e288c4e58a21139218c431a8acb159a1c6c372833d068a0d0c545806114c2124416d87ab12f625f44bf8849107e21044a5894112de199c31e8771078e10f425f8b32967b20c44178004967718cc24386de967318cc31a8018965f03ec51189cb044a018425684b70972124406e830f064627dc51089c9067a0d0c5458a6105b61ec44be883f11622cbc14e829f0032055c0af809b078a152c55680a3166f001459ac04d105e262c4294b2f9396288c06a8b15159a04bc3718a21139222c44a0863d0c7e2cbc0a5879f0c622c7c2bf8acb06460cf41a185c10e362a2c53082db0f560a7c4bd897f01362124420854b123225bc55685510ee20fb41f98429166713dc598c0051206262c4174b2f9396288c06a8b15159a1f1456980db13ee2cbc58f857f0686177c530807b02ba06445244b2f9396288c06a8b15159a1f14569857906fa0c643ea87fe963f1f1456980d501ba036c51189f713962c7c03d85df0afe120423b801900c20a4c0f48b18965b019c27b8b239646217a58fc7c515a6035451189cb06fe2c7c256806104322c9e1468318963f1f14569837f01aa03742b38a2313ee272c2bf85c1164e0c643d08293050e1f7c00c8a61101620143f98a8b15a22be44bd897d109220fc48c894b1282154458f841900c212dc1f04b2786fe1b8c51189f71396076c0f2824903de018400c8491096e1c3c5678b2715a22cae40287fc964f1e9c5938b298aa22464424897b0f512c9e1e28a2108320f843178acb0e3610a42118b0f12f625fc424884112ae25bc361877108e22c9627b88f71647262c4814b218832154258fc6e30e2a087c56482510c7e18f40c1815d07c629241f08199083219b45654b1d9092108c58dc94b0ccd2c5e28c8a2313ee272c58b848509b2120423b8acd0b021f143e68ad314ee037406a801900c20a4c0f4834516330df418c4b178a32288c4e585850afe177c2708ad30f921f1453b8acd01aa2c543f1830f0db92c56383870500c12c4e24285df0afd2c46143833706352c3e3d48ad0961b1e8457f4b0b885a12041f04b0980ce20cc4c78860960f21840334b0587aa0f4436c4b03832a1a12580c80910162be45454aff83361a1257ec16f05160ab400c84050a912bee0b382bc95f30b9c3d64af782ea197257ac0df000e0182579c027011e03e406f806900c1) (ReplayFast.packedGroup 6 0x2c96127807a963f20343fd49578c620062249c4ad04320182063c0c7159a1f14569895709262e1a4abc957164a0c3458f4b25818e2b343e58abb0f8a2b4c4fb8a2316d60dfc24987fd018e2b3458f834314c20c8c3e58abb12ae15e406e87c515a627dc4e5880b100a201c5458ad1159e1e9457c897d107e22c416d829d029a2cbc5648629172d2c7e0638acd0f962aec4ab8579164a2c7c3f14957818e2b343e28ad313ee288c3e58abb16d60dfc4e589570f462d2458bc1ef0641255e0638acd0f8a2b4c4e58a230f962aec592849313ee2dac1bf87fd100a202c5458ad115f225f441f88b10b0a255c3f18323068e0d0c1a28a6100c20b6c23d829f01362d44190809903de00624abc46d018e2b343e28ad3100e2b3c402880b15161f2c55d8ad115f225ec424895713ee288c5b5837f0bbe124c37187d5095a0c7418d848b03b609143d083d70d861a24587c71b1595124e59280c7159a1f1456987cb1576288c4e584930fe61f7c1a3834500c21f6c2568b0f0f460c342c24b0f818e2b343e28ad313ee288c3e58abb09262dac3fc824d05a5124e59280c7159a1f1456987cb1576288c4fb84930fea2dec26d858306121f7a249c719164a031c56687c515a61f2c55d8a2313ee272c5108b95097a2c5c3ab84db0e922ab4565857f0b062b3c3cf87a3169203543ff880b100a2a2c5688b0f12f621244a58667084e2d343f1831903b6086424980610e262b225a6c32306860c3c5a68a60972b2c940638acd0f962aec5ca8b9b17312e7625687da97371e8c18685809733031c56687c515a61ffc4058a8b100a2b445ca834314c20b6c3ea8807159e2e6451189cb068e018438c8b250f962aec4fb8b9b0b020c842c1879f1692076c23684a902761eb432f897b1592212437289570d852e6e0638acd0686298416d83230e321f1456987cb1576288c4fb89cb061e036c03d875915961eac4be883f11620a740a68b9b0f3e2d345a44b9b818e2b343e58abb01ba2c944fb89cb0afe1e94597847b15922e5e3158018972b031c56687cb1576288c4fb8b9506320c6c1248b969733031c56687cb1576288c4fb8345172a0c6418d81e5172f036c03d4b95964a031c56687cb15761e8c3f18b1f0b012e4e0f2831c96f70e041bf807a964b0a345924b578dca2b22592c0c7159a1f2c55d85ad1446272c2d78061068a16a455687c515a627dc5108b5706320c6c0ed821903ca07a42b980db01ba15bc00c807b078a12f43ee8805100e2b3c40187a50e3218a45648b0f09271b944bd897d12fe212441f884112ae25044b786c30c7a1dc4249847107e62c925abc0c7159a1f145ab4b5d8c561e925a5c749100e1fea5a3c9411667264c4be4b0981422982580c97312a115a658480048383026c29540c78ad22b4c51189f7166607cc5a3807b07022c0455681c1018e2b2436a86d70d9e200c3fe8b6b101620145458ad115f225f441f88b116961f8c1918b5d06160d0c2448a6109522dec14e8b63829a197a5a5c56915a6288c4fb8b3303e62d1c03d838103821b5440187fd022a1f5c5c04b478ad22b4c59981c103ea07b451189f7139611e4241806100320d1c068829517152c060e08b3303da288c4e58b01095616f40304b019666070436b86cf03ea27dc4e587e316ba0c2c00c89258a3a1e922b4c1c1166607cc0fa81ed144627dc4e587c716962aec243848508fe2d2400c807b00c2037414a85af1721031e5118b33038207b44e580c7068e0184255834314c20cf4545830706160c8c5b1880515a22dec57c897d107e22c45b940c79666070436787e306fa2ccc0e081ed1446272c255806101fa16bc55d80e71602162436a846d03b60c0451089c90ffa0c6c401880b100a201c14385c115162b445678a610a522be41fa897b12fa212441f8925114e15a406388791062214c02686f1065e057c12f821096032ccc0e086d503e607b451189f7139612ac03085af15761f1c5698b010ffa1fec1c08b469603243c41f897d160220145684b918636045c2c04b8f81ba16025c6c36b06352d8e59981c10daa1b3c3f0830716961ff45694b4789b201ea0e0cb3303ea27dc4e58b6303821e8c5a48abb0f8e2b4c5a38b8b86fa0c6a5c4c3ed0c792e164c1863d16ef210c4a24b6f87e614a25aacb7712312d1e4e589f7166607d40e08b4915761e7c5a386d90dfe2b245118b1501ce1b8c3e38ad30f462d8c51089c9062a025c06680f90ffa00645aa880b078a146c5688a8b155a2be44be883f128218f431f83f5029a0afc5308b5382ae2d925a3c9cb13ee2ccc0fa81c116922aec3e38ad30f462d8c51187190d922d1c3a687dd07022b2c405880516de2a2a0e0cb3303e607b451189f713962d4c0e08ad30f8e2aec06d80dd01aa01ec59c8b1500c21b642d684e10afd07065998b53062e2d8c5c28b3316a60c5c0e086d30f49070659981ed1446272c07e8061062a2c5425a84b1062e2d8c0f981f513ee1b643168b390fba200c56580d7100a01ec26e8b0f12f60b4c1668849030606940e181c1129619b4232842315392e1e1be8802970b1f8c5c1c6cd0f492d4e59981f503da2d4c55d87c715a60df45b18b81851a0c6a5b8c6c90fe61f725a9ca2313ee272c2c28b530b5e01825b5c5e10bbe01ea5b1cb6315a62ccc183830f06160c8c0f68a2313960d1c19e834316be)) (q (ReplayFast.packedGroup 6 0x2d542a84bd9932e24625b5c2610371190e5d4893e8003269c00d800113ba190c16a82e105ce26c44dc8285192a27845b587c90f8e1f144da89c513aa0d0c06a80dd05762c545d580b096b732744e6464380022774010801f182a1ebc32189e1134e268400f801d130a2f6442289b910ea030c09189c916b60e141be838300f626d440485db0f9a1fec3a989d48c87008400f87c90f8e1f144da89c513aa3054011802106861eb44be883f121e250461189c10b521f8c37186ff0c8627321b0c06706c2230e432896711852f661b98c211362008400f8c0e9793108c3334b5b850a2d6a5e0c6270f492eae2d487e296b70b4c1668183183d21a61438337057120f6033883d10d100065ad8bc91362000416a82d905ba2eac4dc4001979226c45ad8021003e00741508001116222dc41f884510de225447689150186308c4e085551392048c4dc82f3190e314c4da81830f922f025e4cb5b186e0bbc5ec8bc91372321c1b98c5497b330dc5d8824b0306007c00e8c3f13922f6442188730186046c0918c5113712f6644c88f118792d6e010801f003a20744dc8b5b13620b6415088b1107e21bc0618123195d2d6e40e89b9134e268400d8c3717620a141778819100a27644f087c90f8e1f144da89c513aa0d0c5ec848505760ae409c8b4918821e941718b39135a0374053817116b531065d88183186e0d6400f801d1882272409185cb018621b443888491082265446789350fe22ef61cd876d0bfd2eae4d6802300421efc5de86a711da273441f89410c8123ce27a85fe8723252c4cb88ea800300045d581231392046c63a89b10046008400f801d0f821ef464282f5137a26b41c881b9112a226c41f8845121e23cc22584e50c4616242d9852f13810e46010801f0722098415289d9116a1a7c42189cd128a3272000c00117572f444dc4001803a007c0618873108623c444c802300421f0464282f5137a26b45d58447036a06e412a8423000132be40d89c898fb31f42974cad921e264c4994cab85de1f0a654c0dd0641329e3858060994b0d343ef489d908e227244bc981112d316e62d88969947172c3f84ca198062e9264fc5cd0fe1327601180210c81326e205865899330d9c18d4c978e1e31a264ac3731841324e0618c8d90ea21144c287ae97930b54011801d05b20b8c4d889ad1762066c3df89d10d6226f464684231792254a648c423191f1c8c3334c8d8306066c35889d1137a322e211866c977b008c00e8c2f0d622ef44e84c898e4619a2643c367188d310e0cd8682987b008c010801d17620bbc0c187bf188606d461e89bc97170a345c54c858046008400e87c10f7a0bd417986ab0d4a26b44dc89d9139a09840dc8641190731ac44a4c818eae1fea63fc24b00f531f6488860118f7210449a4c798d261ef263bc4190ccd31d617787c098e731b44664c7183062ec2621c021003a1ac46214c6f85f21f02636c993116131ae4c9894098d31c440304c67927621d2632cba91261318e203854298c3265c4654c5f908225fa43cc98b10f131764bf8c5b9302233a62cc6b117e9315e143831a90f7263c43d4b6b96d60dcc1b38c5593c21f244da4b6b934e268462689b50f921f343e789e113aa271440587fd0ffe1d545b54c4d851a3132629c0230042007461187c11382155c0da89bd135a111c2118c2f13a13146179881d0f7e269c00d834d050a2ec415c83c3027206f410d827d0d3e05ea627c6930349313619e831a983f0bb460f89ac98970d0c18d4c4985ea311e14682cc988b0ad432f4c43836a26b2620c81b187f008c010801f003a2ec417787c10aaa15644e089bd0a5a243c41f889511da06d461ec447135a108c0cd89d098771eb44c18c39960219a261bc28505de0b3261ac843113130ce200854298631c540304c2f8d3630b617e87be98571d0c3fe4c298b761f6a613c2ed059930965f888ae9847008c00f852c98430a1417582cc97832f041684c1f804200745ed81b497c72f8c44c4c1d8e321a0a60bc519182d306e5da829c983320fc4be87ac982f167c2c04c15982226c245cc8471171304e1a7806098231ebc607c97d181b264c45882a098170a14604c2ed059d301e4228914980b20743e04c038a5a30064a2897312252ffe1508bfd922a2fee49d88b697f323b45fbc993121d2fd617d87c297e72ddc45a4bf1932e26525f7c66717db2ea44bd4beb804600843208be9968e1eba5f3c97f130225ba5f2c4210ccd2f8e4b98982934b0a441478018800326940008067031e218c447c979111d2f8640e8bdf85e61efa5eec021003e0a825edc89910862f2a5ecc9a713420dec1bc807a97af25ec3d74bd5850a0bac1674bd390161f6a5e8c2f30f812f3e205846a979b1a343de4bcb93061eba5e4c447178f21144794bc58dfe1f725e1c5570f792f061b989e0977f10a42a884cb0ccd239e4bc88e6977b26f421184469777173c214855097730bac5d94bb78e861e6a5dac7af16672ccc4584bab804600745d54bb3869a0f0a5d8c28505de0b3a5d7c80b175b0d343ee4bab888e12fc2254ba9932e252a5d3c4b500c12e961f98640973b12ac5ce4ba391ee262c46d4ba18cba196c25b870d00c12e7e32e865b096e103a592c4df16492e663ac84df00f52e5e0fa86e0972b1cec3704b7b921e25042968641169b026c597c14d057d) (q (ReplayFast.packedGroup 6 0x201c3fe87190e8621d63348a2a90c306a41cb48398cd6281c0ae8a0b029a20e4429c285057d20e66b68a370cd6281c41982d50f5e261442288751306210c4788b7b02ba282c0a8815b128228bc4d3807d01360bac50988390186048c08e8a230aa6285c417c861000a20bc4188853009a1bac59ac3f10c7921861f3841b088d20e63358a0702ba282c4198d6d146e2dec16a87af01360bac509853d12fe210449a88cf02b618e401a81b10176285c2a98a231b120e6c1ac8a2f134e01f443085fb0bfe03cc24d804d10b220e445f87cd0669218602980510b82172c51d87ff0fc6201c38b48338cd6281c0ae8a0b029a20cc41ac285057120ce5bd8d6d146e19ac503814d02ba282c17487af130a211443a8983108623c444c8151134e01f41a68a131b0e288c2a98a17006a0a1415e809b166a106c20f800510660b3c41a818310c206dc12a8066966b00d4223844909322cd26c3c14d1b2235fe04d8d80966b0ba40ae8a0b02a2056c4d3807d069a36445098a230aa6285c01a83e70186001408e8b3496f735b451b866b140e05745058941121e05345178a1b1b1a0a145bd8d7f057a0ae404d83230a560ba43d7897f130a2104422834d119e21d46c38a1296f728bc487866b140e056c0a8815d1416250450d8d8d050a05344d3807d00da014c02789ab1b3e16246cd82bf16f602c41f680150126023c002848b105e20c4429804d0b26161450f4d9f9b1a14a429583ed1af9366e51789410cd6281c0ae8a0b1ada28dc50d8d8d1b360b541a68a1306461ebc4c2884510ea25fc42088cf144616246c38d6f0c7a28cc3718d9d903e1f6a6c3c15102b6269c03e83ed0a4e0014417883110a6013408e8d869b3717bc2af4d998cf20b4a6cbc5891b2b0f8c2a54d938dc61f8a6c8c323069a36245094d8f85120a2c00c4d8d8dd6362e1fa863c9b130ba409187b312fe26144208845119e21d46c3c39d0362030a6c2c04f13560ae4160828b0161360e34988190f7d360614282bc9aff0a14296809b0579344e046808b0dc61b946894d7d934e01f404f8b369af71a4c5db4d7990321f6a6b6c66b140e05745058d6d145d35de0918a129aeb1f345074d7386460ae26b6cd6d186d35c640287da9adb1f143e68a3b11630df4507466b8cd628ac4a0814d145e022c04388b11ada357a6b7c6e50c7935b634b863d0dca28ca458c66b145622c40a6808b010e066c0e981cf0d3a0b5417882ed142e284c50583f107ce055c0af89a700fa0014417883110a6013404e8331053d35ae091839c96fb20d41f68b7c9ad304845a2cb4500cd359e10582050739357e0cd81d28cd728bc3358a330dca1c6c6af4d65872211126afc941029a18f46b08a370f5225ec424894b0cd204c46af4d619ac2285c1f98a1b0aaa288c6b1c42309ea1dc44b58b1b932e2c6a6b0c08b010e1ac46a54d5f934e1ea44bd897f109221044a5896f0cd2199c3b88773078e12fc6a7822d00fa2c1a335ca2f0cd6201c6aec7c51475356617d81d88cd7198c0a6808d0116021c036806b0cd61b8c3cc879d0e321d9435686af146e1f746ac81cf030619a44a5884912f61ebc6ad8a0b069a355a6adc08b01120b6c6878a129ab328dc50b82d5163a1eba6a6c09d053d3436050852c8cd725040a68a2f0c7a353451b866b05aa022c04482e7142634341e04d5785ce284a6a9c1230bfd19ae517814d07c619ac50b8d4d146e1ebc4bd884912960f9c5e48d531915355619283989aa71cc409881a7134e35460c6888d1a9f20d45be4d4d8116021c3568d4b85ea0762335c08d0116021c357879b03a611940ec87190306106416a866b129621244bd87af05ea28da6a4c7191a8f060c3344d4586fa0b4a6a1c2db1a830c9414e4d3f829a34f6371863e9a7720242af4d398846285a5dbc08d0116201c5db4d3786b20b4a69ac0a1054934ce0cd82d29a63214c0264d2f86e61ff2686c7c50f9a343451d4d2d8dca28cc3a18667145534ae0e98a069a530db41df4d2790822444692c0a10a55348e34e8d2185d2281a68fc3f30c79347617087ac9a370d6418c4d19980618f268bc4230aa13456685890e9a2334444c24d138f3a28ca688cc070a55343e1b983c09a1b0db45074b1d963a25ea685c83f12fa1ea2684c465142d341e1f9863d1a0b30042944d038f4a0f7467585710fb534065f9863e91ef262c47b4cff87a212a420a4cfd8a321602614c82119f6304c3878c2899f71f7c3ee85bd192d33e61788cf78336075a609c351182533d60cf868499e7067c3414cf185e20b2a676cced19df16dc38987da99db30c43ed87dd0b72304a675cb9d091133a63fd87ff06ee2c92673c4b919cb16e40304ce3896a103a670c4b50829337e3a3879a99b33354389871519b13376312865c99b73354388870f19b32d840308cd786a21f7a66ac7db0fba0d3c5b04cd385ba00d40614b618b5e2d82668c4db099e1e6a667c3730ffd33361a682ba999710c43404cc9850a0b32663c6950d0533163d78cb3184531a608184b918d1330e13c83ba99830b6c3d74cbf968e1ea265ec9991977317c3d44cb992e623c265bc5c30bf532d62d9840b0a9932ce5fb897c996308840304caf908a251a642c62d0d0131560c182ce98a72124628c9190aa131061b982cc987f190c3364c3d8e7a2c7a60fcbf3054930564c0891c981f) (ReplayFast.packedGroup 6 0x106404680870846285c3528463144e0f8c701c15d0c8137fe13081b69bef17042c4806d00d2288c2f588051bee37ee63a8a0a9bef286c050852b121e20fc49982f31426226609185fa90831624036806900a6013c2b585ed0b7e20243018df5108222626f8cbd912f5226650d87a31bf60b543ee8df10a56026c0508a0b057e05346ff8df71306210c44c80b705a60bb40c181b5140d37fe3ee85c10ff237fc48c884912f637da6f8ca1b0f4637ec701890f107e25f40458089077e0c6c5098a0f1bee282c1928df09c07243442489190b821fe46ff4e0194260c945074dff8f3e023404380531356154420c82c70d1228ac2118a1708c611a432883d3082937ee04580890f820f0c51b8a1305ce37ac60cc52b1832243a6f5c09b01420aec50548418ad6014c02785bf0c0601a403685ed101237ac50f87a30f3e286c2e085890fb221041668dfb123221244868dff1a4a282a6ffc3431bfb1f3c5074dfb85aa1ff40368d0306460234043806b13ce01446f88a0b06860abc0fb86df145e154420c8c7505a60bb451b81a50e8619e4519865b08d2289c50b87ad0dca37e64c18b771a3d37de16a8c750f5e28da6f8c0a10a562ff46f84df580d2013c6f9c09701c137c616a829e9083286c028804f108228dc3e08def98ea0e7c6f6c37d06ad2106191835910820dcc509484185ce1eb44be897f107e210448788cf0a5602d41cc4deb802e004c2b585229bcf01b403580510ffa1fec3ee87db1bce0c1c0fb8147029237a668186d89bcf01b402986dd0db615b41ef84889bcb0234045873d0df21e626efcd251bbe282a6e4ca2f0cd634b46e4863f127e21244a58daf1a2618e4046808b010e014c4d5880d176e1e6c51587190cce10642118a170aae119450d841507a602841ea8de39416378614287a49b931b946e48a329bbf0bec17c8a071426377613087729a5b28bc6968d5c9b8f175c30f4d2d8cd628bc6e3863f0dca28cc3558a17174a34b450d4dc7927e21246e386ab0d26285c6e98a2a9b8f251442189130f6a18e402980510e2e1f6c2c48dc7144615642aa8a1716de286a6e3c7b500a218e402987170fb616245198941107e24cc2f78dc71436155c2d48a17143e376e27a8dd98b8617da6e3c589128a210c48987bb0f6a159431c806d00d6014c028804f1356149429485bf07e6285c34c86b11a4a1d7c50587fb050a0af42b5817b027e1e92689c66b145e18e402980511b8e155c50d8d130f6a1aac51987170dca18fc4a28843122614ac2c487da9a2736bc4028daf1b8e155c50d866b145e18e4046808b010e014c0288d130c7e24fc4a288491086252c489852b0a5a16241f1846508321f6c38b8bb70f3628ac6ebc7190ccd3756045808705ea33da6e3cdc7142d374618680de9b8f28bc3358dc7143618e402980511a5a1c5c6ae8a2f100a1f2c3ed85a9143d34b65178d5d0aaa288c6e8866b145e0234045880d0f7e1a4c51584231ba6212449f863f0dc61e6438c8da51a5a16a44a88a1f1086170c48f85509ba7108c40689191296154433385c10e321fea6e8c66b145e023404587b90f76344c3cd863f0e3224fc424894b0f8a28ec5db8db69b9f0bcc5094dcd9aee030a6e5c2f5059d372640c8d129b8f0fcc6504dc586461f8a6e1c2fb0f7d20c6418885f00cd36de5e48a2a9b4332fc31f47e58116021c16a8cf68acb1f946d0866b0c7236bc6e18a370aca202c6db45658c7236846d78dc300a6014402789ab0fba1f7c38b853d016602c4009801501260a2c3d28637176e1d0c34a87fb0c0615926e1c05300a2013c4d588050fba1f7c38b853d016602c4009801501260a2c3d28d7b0c6d37060d08bb09b7f06843444dbd83421a126ddc5a30fbd36e609188f29b6f284c1738db58f5a25f46d9c83f128218fa6d8c7170fc536be6ae8a2e9b5b19ac31f47e59b4228bc37186e514661f9440c881f0fc614f42af4dab8916161a3f2cda10dc628bc3728a331b520234045806d00d6344c3cc87e50eca14f434a86930ac136a640387dc9b4f14ac50d4da5900e1f6a6d1cbb50549235668f83f31805211e42388d49b4328bc0368053009e26ac3e687cb141e287c1a180b3015e14f42998015011e122c2c24d9f8e5a199a6cdc841128618fa335ca2f029a19ac41f886f112a23344a68d0b146e367c6d08d9b140e05745058da3050e0d0c15c4da3829a366c503815d1416313e5098a071b46026c0a6806b00d2279c02789ab05c60a1415c832317620b340c18359070e20143df8da5024602ec51181b70aaa09840588a330026313a6d2c2e3018606c41ca4da3829a36026d0cd0b146e36841778a0a9b43057417a8a069b3f342c51b8d9f05fa0be4503815d1415367e517814d0cd620fc4a68d0b146e366c503815d141621a46ba4d9b8116021c0e781d903061ab434d8a33167e28aa41ac2ef106936465118d8989ea1dc26c3c4f50ef1352e04580871a95342e685866a9adb022c043819b039d2dee1df833d141d23c6396866890670bac1e1482f85d21eca335c66b140e05745058833105e0bac50948398b12152a417ca2f0cd6281c6b68a3716f620cc41c815d14160c8c16a87af1306210c478897f1082233c4bd8849129605440ad89410686283c6c389a700fa048c08e8a230aa6285c01a882e9b0f0e641ce835906ba09840d48a3b1466)))) (q (q (ReplayFast.packedGroup 6 0x3a56728855095fb023404380511356279c20586590cbe118c3548e9302f23a541ec8afd0f493a564f3806d08713a4e0368053002e04ec24486de9bfb287c6fe873d1d093a463508c9a9d1f1c24046808b10321a7c3ce4dfd943e35563e58a2e97f724545fd829e916335543098a1f062216246fe8a370aaa156450d8a171162289c1f98529121a244c4cb8973129625147428db78ff61c646db8e8d8e861d345198e8b945e19ac73048b1943e22c47424c4f86860e1c61b48b19bfa28dc72c88b09767022c04482f9176522c66aa86131bfa28dc2aa83110ffe156450b8a1b189e22c2707c013002e148a627ca130b120c04707852b121e24544c9893b10de225446688b7189e282c16c8325053d313e50982ef0f7e1a7c3538a33140e0b8c1308035189e06e2707c3110ff601ac028806d0136028450582ef050a0aec15e87bf0fb205bc34f868d0c96340c0fb86df0ebd37f650f8d550c260c4470785d114761ffc1be8dfc9a1728bc3728d0b0c7d3a26348865890c7218c0334bef88462fbc3d44e0f943e383c7424e138d161962420c2e705c2284c4208a0a9c1f35543098e1305ce383a743c2d51d01384e6aa8613062216243d7897d1326243c2d98a1b0a5614a41f1809b143625ec4cb89190aa210644bf8981119e1e9c04680870ac2384c05a80a108ca284c50582850ff61ffc1ac839907360c8c3ee82bf1bd61dec0e48a3304c2281a740cd0f1aad383e7078a129aab287c02780531aaa16fa73bc97f130224d47138a33100e3a043fd4d5594460c442c48e77146e170c6aa8e858f8e28ea6aac557142e20143fd87ff0e323a045198d551cfe20143df874d1a5b1a346968a269aab3554741ce591425355616a8557142e13d41ac81230bf224e449d837d05de234c5078d5514153a0638c87431cff28ac73ec4231cf7154448f897312a2199a73cc7091b5139de3e38a3b144639d618885890f5225fc4c089350b8617ec0918e6e9ce70bac1dc4e7198f61eca737ce6d14251f9617487e5140d39b64058cce9cd724ec49c4e69802a03746d54e6788c6285a731c28d0f4937d64038df49cc31b9431f4df58fae0c44035806900a2013c401828d06320c6c73180e11bea004c73087a49cc715cc06e8e630f4939963d1848716760c5c2c34e6380da01ac4f389ab12ae2ce43af4e618da607e272fca0704c202d41ce4e5d829a18fa72dce510bf53966408808b01120dcc17983c09caf02d414f4e55829a20d2729c37d0ff939465ec893086230c4403680690b5216cc2f24e4f932e25aa726c71b0ccd392e1918e498dc61f7271ec09b1c79211642289389c8f0d6472187729bcf20143bc87770dc61c6438d8de7145d39161ac8e438e321ff2720c897126938fe05582be9c7b0f8c2a44e3b9c4a1e9271cc15d0c7d38de1f1846296f7022c04487f106b21f245bd4b818fe21f241ac8b81141d38d6046808b0f361f4c3cb4e33811a022c40c86930f3538c60358051002e18cc37087a51c5f0a340fb4e2d8dc618f2715ce2718f61ea2714c0a10541389e27a85f69c472664710c981129d38460ae829d17e62e92706c6f90ec92ee60508c18908718b436c4841811602245dc431180da01a418885eb0b4617b2188c06900da210c2f2856d1c2221042e08e0d0abe286c51185891c020a3c40287bf0f4216244f389ab1c42289c69683110e9a28ac5aa8a1708aa116c1f0829100310c463d0806b00a21ff4370831103ed38862c4868d0d4a1a7c5158a171466212621184f50aa2246442489310bed21166c3884512e9387602889ab027a05e2700ca1b1c020a145054e0185aa34940508915108a22dc14f82f3051a3802706c8410f4a01a403688430bca15bc70885c10b12279c4d58e211c463834314862b0032157c02789ab1a1e0be405980989a1f202c04580891a1d3836515880b1436210c70885c10b12022c0448a2716aa285c70e8e0d146e34b43dd83c107861fe43ec8de69c1b210c7068e109c4b004c00a86369c47388c3d24e218f4a284c7068a371c42388e5bf862512ae289c2b280989c43286c511806d13ce387c31484390aba023404386a508ca048c1f18529107f243c41f89330bf5387e5158a1b144e2d5450b8e1d0f761ac43558123140e28cc17182610bf624cc49c883f108a243c469852b073a0c8c6f54b5588460fcc2a88b550a51387604680871c360f6c1ea84649c370234043806d13ce014c4d58439082a119270cc0a1141538363d3855e92af279c4d5862f12ad210e4208a1b0b82162404680870c06210c7068a3714260b9c3d7897b12fa212441f8919121e1544295852908320f8c2318a170142108c1f98a0b1456289c70bc2851c2b18943d24e0d9c1a286c4218a370b121ea4709c08b011225f441f890f0a5602845dc8a0a9c23383450d8843146e17042c4806d00d2288c2f58e091426383c3d7897d107e243c29580a1192a282a707c08b01120b546874e0d908628dc2e0858900da01a43028a230bd6202c5098e0985ce37de09187ad0bf631ee63d897e908701b403488430c0a20142f548438f82286c2e085891bee18144214c0f981e14aa421cc7514160b54050852b121a243c4898849107e210c48c8895128a0bcc17a8a13140e1ef470485509c1705741524e099c0a28ac34c868d0d26285c5138a331c0f00d40ae8b6a9c0b) (ReplayFast.packedGroup 6 0x28cc035806d14761d8c2e58b7b0fae1f4c3da8b39133226546848981132e0f8c48889311e0a14ba59ccb4914562de451987230182168c51185cb1356279c5c087c90aea283c36c80dd16712dee5a48a2b16f228cc51d87230182168c51185cb0b1216a450d8b8314262ecc5bd8d2714152e0e5a480c10b52286c2c4831116f23b6c51d8b831416349c6f48e0d8f92283a693cd27133137a65a480c10b52162418885a314462de476d8a3b00da01ac3b185cb051a38346f486271c3d383651d8b4914562de451987230182168c51185cb0b120c442d48edb0fb21bfc5c08e1f0ae61e925c1cb49145603042d48a1b14762de42d18a230b9628cc39185891c1a1fc43e48359141e0d0c146831b0fba0c642b98b829e0b02d42fd4edb80d601b4517875f1ba63572706c999132a26044cb8911126217ec05a852a9ba720143fd4b799d1e20645138dd31bca37245bc4dd3818216a450d8e8f144e20642d18a23169228ac2c48a3b1c1a172c3558b55142d2de651780c10b52286c7478a27169228ac2c48edb0d56285c1f98b791ba53c0e40687bc9e031aac6e74eff9266226277ec1830cd93bee3718ef984c21de2733c08d010e10642118e669def396451d4ef589ea3bce2118ef18cce252c4cb8eef91d63bb601a84489dd7199c772c7190e461fec51d4ee38d4a11ac23483ff087138062b887a49a5b0a341694b499a5a0c447718d2d018218b470087a31356279c5a485710ae63b9450787c914753ba60d082d29a1302340438999132a26044cb891d1262154471384191a113b960fa86df0fb20c7a700c0c10b523b94696862d062216243d289a5090e161c7658e650fa638043df4d8f9356279c6c74ead8aae3ab2773c98112213b9634c8a170d1a289c3498d2d01820c442c485a30b52288c50d83f30a52243c4c989331dbe3b8e4028ee18e9a1fea76fca331476172c7134d2d818216245178d2d0d1a1a4c34c8a271466285c37285a91a0e286a696cd2d1db628ba76ece63141d3b6e76b87bc9a5b28bc029806d06220304696879f12ae39a46ba4ed59302250a696cd2d1daa3b665db8dae9dab28bc76a8ed7900a357276acd2d0f7e0bbc2c483110182168c2d48a1b1a5a3b5451387bf05aa01ac0368a0b0aba02846928915127622dc76b865d089e1a143408761058e1ffa76bc14d05413b563df8d131c330bbc70c4871930221c2763cec7134a0f5c2c34ed390221f02768c261073523be4c088ee9d9f1b5c1904ecd8e461c74515862d145d37d61888df50ffd3b2e034804f1d893b2617883c2934b26ac4f389a49d8f01a4027828d1d8b0a4406f4ec38dc63b0638c86da9d671c643b84e999356279c6c787a49ceb323c5154e358e3628ba458c1230c010306188808d0112013c0298a1f116203042df8e991d0937ee40387430ff537be580891e9b9f023404389e700da11a423583fd0871030650f87c71476030451b85b3144639d450f439f811a022c38c872d0f321be451740c18b66288c06088b10622014402785891d6638d451d87ff0f821ef43fd839f0ef637ba1cfc7fb0ffe1f043de839f0e3201440278dcf0dc637be6f787dc9b9f28cc3de87c1144e3b043588a071bf626044b78dcf0ee537ee3588a07128638e46fd4ec19466285c35b84f505fa1dc45098971024625cc49b8600873f28cc38c8359144e014402986990e9a285c517871709ea1b943ee8323073e284c75d87711d7f3a8c4684e358f8e287a706c08d011601ac0368e351c1a1e7275ec08d01161c643cc8e330df228ac3968a2e9d770b5475cc12307313ade50386b108d13ad6091839a9d67287c4028e849d631ac41718a069d5f26044bf8af89d5b1a945e74eab8e4628ca754c64b0f493a9e3d98e7792f62d464cb89191a2d030650f8e77142e3a140608b51146e22c450f8311011a0224043804f00a63a644058a230b7e284c2058bcf08c61aa420c8a0705ca170c6f8c5511be21eca73bcb51146e03044588a1f06221624753880b1cee284a753ce85143d03060608a1f06223a9a5e7c08d010e2f3a753c7fb1d092d460608a1f16a235526e7c2611b9d3a963bb8ea392e625c2749c4231bfb13d42224b5180d601444d5806d00a61bfc31386db0db2122400b83d107ba07dc5ba82870f490306458831100d6014402789ab13ce01b40298dfd1d42030451b8afd1d46340c3b1868d0cb2196c3de8e93103616fc202853509121e9436f8b5103ed340e028804f00da20143ee87c10ffe0e7c63a8357060e0c1468186de9d4701ac03687610ebe20145e64afd80d601b43e986ff179a1d7a060cdfd1d4228cc38c88b1143e0c440468089010e01ac027806d00a6162457e86e30fa61bfc310875f144616fc0608ea3142e1a3c2354ea389ea1dc44b88973126e376a060c58907c6102c50b84f50ee225bc4b8898112e623bc4bf893708961ecc06086009d4301ac03686270c4a1d7a57eca1f15fa3a1274fc3e31d3b1ea474dccb30a5139be22181b895fb0c4473788b106222bf45158a1f0b123a7432c868f1d353a764588053009e022404683111d3216fc50f858908163a6e50b8e778112023474c8a230b8639dc57c4afd9bfa22c4188808d011201ac027806d00a6198c3b18afd0b7e3a66404862095fb01b46fe806b0cc61d7c51988b1143e16242d98a2315fa285c74bc5c31091)) (q (ReplayFast.packedGroup 6 0x336a7a0c6271e813c062ab8f009dd31c6c5e44e1f8062387a630c68f18c130b63538c2c9ab70a3c7744c4b850e312a67ac63119e92e6616a8d5a972b00c45cc42658c5a2e52052c08304c9007e00f80a484c7020c1314161804205820b1c02102c50fe601183f887ef008c1fb44f7810a13da27cc08509f100de00e80369e4308547904f63903a3c927afc08b1ebd2ece40e8bb29bcb201c6f24ce38056338a6eac69b1ba933860158ce08a2b023428a4439806210e221ac031086910de0188436882700ac2094517811a145a287c08d0a1d144e04685128a23023428840af804e02ba058c027016109f6045827c84f7022c13d428181160a02141c08b0505049e0448126825702240954039805a00e2096c089025900ee016803a825302240944b2580622c92207c02b081d02ce01380b284ff022c13f4181805206020d2c02f034910560158414882300ac20844178056105a0bfc02902fd05ee014817a82fb00a40be4179805205e2784c0891e1125fe254897e99ff00ac67f4f618d4e1f0a7afc21304fd3d761468ed09eb7048c16c83989eb312142bf4f57890a1b7a7aac6f90fb93d4e24286d89ea31e5426a879c9e9f1214316874f0db13d362e0861a9e97060c7a4c4190d0926063678584916726044594f47852a0c6a4acc99312b13d161ff83e09e8710243304f418e021b6425486589e7f03f418d4f3d822a0c6a634c7dd18d21f7a79dc6fb0dfa018279cc6e30ee53cde0f683189e6b08640fc4f33896a197a798c4e50bfd0fee224844b078e0fea42dc04d125e216a797c5d10aa13cb6371865e92e325c44b989369e5704441e04f2999721122461c8c300cd2156131804d10aa22aa46fc97911bd3c9e191809b053d23764c788dc9e4b0cf43ee4f238dca2aca790c13b02fd3c7e20c84688287050c0a083189e3b07e418c4f1b8e323c6620c86809e2f16242fd4f15842a0c62789c74d10053c46283861a86c71c94393806711860d8a591c4f91646019a787c1f506313c361918f0b829a0a72783c4191e0d3c2608680f702512fb65f687a89e0f13942314e4f8d4e1efa4a5ce4f12953bae1788c869dcb20ac286879a9dc7102432c4edf86420c6407d8b589db71b8c3bc4ca78e1a329a71dc0971c75217e131806710be22a2471c98b11c53b460cd82ca9d8f017402d87169d6314642d487df19fa3a862bf822501f62e740304e958b86297a630c62508621a1248ccc61123136f63188dbc9be70a343d28319063e0dec6f94e83886a134426f87969c3f0dec5924e058b7a16ec0304ce58b6e33926f5c58b0b8e38226f4c5c90bfe379e25f85509bbf0ec41d282ca9b6f017402f83569ac3045c1c34d278f562fb43364d09857a0ae408280b0973f2e7c681c02b0cb932be3568dc298ff05a432d4c51805e31fa5fcc37d1a592fce3a5837f0ff92e0e013802b0a912e0634f866096f70e143ff4b7982ba265471c4b49940201ea59cc5810b060f742454afd81f6161242fc98b10bd26565f9829c92ff0f442454951958a155c54d49158cce190c31e490f804e041464b40b9804e00ac2a540b5944e24541888911146e03042d18a23145616a450d808d010e16243d48e9d12fa25fc4bd83e307e6157c4c98981132e285c231846b121e233c48c84190cee1a7434a852b0aa2281c51980b50172172c51d8e6d1006284c1ac8ed0922b03042d489110b46288c51b83110b12157c48a494385aa343a4a0c5291802190248aca271436245451d8663011a021c034804f13ce01b43d48e9d13060f8c1f989731cce285c4a884630cda10e40c180150a3e0f5c2c38ec71a8a037a48ac5cb0f523a744bd83e3132e399c628491196f228cc5a48a2b1282244406085a90b46288c188806b135601b40298589122a282c4a18a3b0ec6172c3918e7b1cce1f1420a8a2f160a1f4c63a4943900a31d248aca27143601a402789ab00a6245451d88050ffe3b944a18e67129f199c4a689459326243c6924943882a33fc00a83d50a3e161c3d2831301bd245604680870b961c8c5aa8a171cf61064733846907c61ac42948a07122a32bc702494192222de406085a314462d24515808d010e279c03685891dc6285c211894114763b7c2e58e94928324445bc8b49062201ac0368dd30ebe3a8457e8d02922326544888e8292730fcc48ec44517f214a2488c995100a030418887ff06b22d245158b7914663b942c485a3144616a450d8edb122225344a5894f1326265c4c08941121e25ac4658b81144e14a41f98a171a4a282c59c83230fba1b8c6ef863f029a3612488cb79146603042d18a23132a201418887ff06b22d245158ee51db6247448789111226264c4c08973119a25b45c08945144e36dc50b8b3906461f74371863f0c7a1dcc0a682611ac2281a48ecb79146603042d18a23132a201418887ff06b22d245158ee50b1216a450d8edb170626044a1891d16f615442118a17024617ec1be8939141e24ec4698b3906460c943ee8a0b0dc61bfc1778d851cba289a5c1c805011a021c46786670a5214ac20c842307c6285c692846514161eec59c8323050a37aa5c0c96f119e201437f87dd06463aec3df86a50d4e285c50384f504c2379a5bdc9950a9e0c445a48a2b16f228cc4028eea9673048c75d83991d621efa4cac58906222d2406085a3144616a450d8b791db6) (q (ReplayFast.packedGroup 6 0xa7a82fc63503d61b6a82ec0a10545416e2cb9059814614aa82bc2d914814156196905381460a7a7eacfc106021f243e68a3b14aa2ae457585a915fa1f7c3ed8fd515e20c8c37f82d720822b72828c111077d413e008800d005d413631387030cbd412e01a844aa0930a4404c50478c4a1a2c32d50458dde13cc3b8504396ce06ca820c15d183540fe0ae8644a0730d446098b9d096e161481c854aa07b0134496859c9d431f7c3ed8ea10b013f367df85ad0b5e3f32758cb150fb92bf62d487df0fb6089428c80b91d622bf437f871300c203ec08285850a9640ee26c897e95fb16a43ef87db044a146405c8eb115fa04140308b9d0b0a40e60478f8095fb089428c85a90172151c2a58557096e104403083d115f940de39d8680a06b165c2ca8b42a0670b7c19550318d1a337280ec595203940be379804d12c540b627a871d0ee140ae5148b44a0531aac5775027887a17da71ecc6b18da190471e82a0a04b13943cc50239062236a810c14d1a85407e2c6901d89de17da80dc65d0cb2088c0bc501984c20e5a195c32b202f056414e418f837206dc098818ea02b238c46d501384c2279a806c6ff201a38143ed501184c21dda807cae709ea2a8a806c7150c4e1f7411082170cbe1b6c36f840509b633aa805cc5f105d40262fb9007995a14a2802cc5312f5400e2c58bb8a0030f8c0a68cdc9fff189c37f87db0fba196425a8ffd821216fa7fdc55d0f793fe6050858b0a553fde13082d7072d3fd634686a515413fce3468bde9fe304e46de86831fdf137c21a4f29923e13d401a8f289fdb189434686809fd72aa47f4c2611b0d3f9e12b8b449fcb146c20283e09fc7189432c4fe186ba3f7e1928f5a9fbb1e841664fdb85be1eaa7eccb3319813f5e1308aee9fab278c51d8aeb1f9e2a5a7e9c6990f793f4604280810bfd3f3e7df85bd0b763f3658a8fcb98261f727e4c6691f8f06240c385689f8b093c3a98385143f287c008800d001e23fa7e1c3f9000b00144704fc18f921f3c5634fbf8fb61f7c1a88b149f7b0a3c0d24fbb8b123ee637187da91d310ac00288e89f6f16541fa85289f6b02841508bfd0a553ece7d982e505b628f27d9ca4105be29624f7c32513dd3ec63e48faf8f8e29d27d6cfad0b96174455d4fad95a6170c5634fab83ce1b727d4c4d309ba11a27d3c1f51dbd3e9627984ed16893e8e056834b05753e8608a80e09f3f0ba401a81b89f3b04440944f9b994e01847ccc40d0cbd3e5e124824d02953e560cf86889f2707d479d86da9f233cec36c4f8f80f213647c6c6e113d207da7c5c4dd09b20f827c4c06f00e617927c3c4d30a293e1609185fc9f07137421c4f81822a037a7bfc06d00d217aa7bec565144d3dee31e89209a0700a46814f5f8016189c4fc8f5e9ddb13d47764f7989c21d8c03a85ea9eef00a401382bc9eeb18d42f3c2890f49178e2f380770bc53dce039806f0bd53dc63c087850db13dbe28d86330f493db620384629ed718bc3404b0f961e2b327b4c2890f4a04fc15c4f6785760b04144817a9ecb277c51b80609ebf14643138405090e152c36c89e90b0a1c045794f218a92041c2a14d7985162492676c06d00d217924fcc3110b4e27e2626c2130db527de009828b13ed280e341868908aa1af2500c02f05a127fe02e80de93fb00c4017868893f71b6c32f89e5827627924fcc56d0b5627a403049f7815627d615e82bb044205ea4f9c519090e11fc2b684110a8527c62ab86990f8527be16b815d053927b61478291127527ae24383e093d31b6410c86e093cf048c171839c93cb08540bc49c782b618fa4d1c5fd134325c43bc4997904633b24c9c9111af100664ed80189317270c4c54989937626224bcc9cb12f125ce4ef897292cf278c4b3495f93ae257a49dc9bf127524be4d9892e924f274c4934921939e2482484c9af121124064db890091ff271c47f499186ce313203dc9ab00f523e64d588f891b326a446c402d804a00b2464c01b1191263e0148f20931b08f47af4039804a00e201dc025007500de03f803680f7268c03d4011802201ea007c00f00f50036006807a803327fc00c498b93e600624c4c9ef003125e64fb801892e7280400c4967940600624afc9fd003124ee4f88018925f27ac00c492793f60062490c9f9003124264f48018920327b400c48ff93ea006247cc9e7003123664f2801880e301c400c406f80de0062018c031003100be0178018805b00b400c48c993420062039c07300310136464804c800b232400248c79192231a428c8c910a1019e497806690b3259c42c483b92ce20ea46bc967121120de4bc8836911725e4445484f92f2213a433c98f10cd22ee4c7895e914f263c49348a1931e23e244fc98f114122264c7888890cb262c43248859316227a108c9930421220e4c988ba899b265c266485d932e217209bc8d7026d21de46b8876879b24ec1e640f5927603d2440c93b124112964b984a48fa326443e84867931a1f42432c9890fa1133648084cc894b23fc25243cd91b20f32108c8a7042104de442813690bb220c09b40f5910203d2033c86700cd21664328066809b2174026485790ae013241dc8590099001641d8004906f20dc0024b978c6a2e5a1b1c72306c531a60448c689d0700c47414e3b812a38ea5dcc2e1177139a62908e6899d300c46744cdb9042) (ReplayFast.packedGroup 6 0x42a6042807f2151463e40f87dea31b028485d42038266080c0f044a589e212925b9c2d916e5462e40d85b30a9a188c30e84d3095e1ef422c8510a31304048c3c22506ad461622883cf0821460e28c859f0a8d4606191829ca2ff0f5c26b8434a2fb16e43ef517b9c422f22730c15d1cc145e64148bd0a2ef41b488a5175905215645e85173920613da8b0cfbf0b7245828b8c3e3013614b28b7cea30ee145b604280830eed30c63898c30a2d70fcc6b75169a0ee0574512516787de11128aad15522c7189c37f80290056197a8afd16322bd4596013802b138616cc2a65163811202341888622a2c33efc758834f19c9457e044808d0c41457627b915b809a242a8acc591166d455e1fa86ef207d45565e28351132d454e24f8b36a2a30c9480c514f93de2af265ac553196945362a9859f0a3242928a5cfb30f5545261f18528a28f08c411c81b6a28b02ec0db51438b1237128a0c2e31d6944fe86690a0a27b1bc43b9513b830e19a289cc62d0dfe1a3c878d0f10db544de1e891058952104287fd0cf0a95430e34790c2a19b1f2452a8ad31faa433440e8819152e2bbc1928261226e2b4c52a881d152e20645778261064a44bc52a881d152e0b5c192829f01362b4c882881915de43fc88a8ab8a243108c22250ff94aa2b4c889912121fd441652a881d152e20645778261064a441489bcadd226b44bc4f75127909e215a882ca55103a2a5c40c8aef04c20c9489791051572295440e9126a20b295440e8a9710322bbc1308325220a44be63688cd13cd441652a881d152e206457782d7064a0a7c14e809b029a441489785a91f8144ce423893ca26313b4279835b168944be87f879f0cb6197c352868d07c62aa457284f508461544887d10f0889441637f90e0a1ff09842a589e7119e23bc87f50cd8f92295457882df219a2ae47ed897d18da441456e912d82ba38a2893ca97064a4452799c6271e66449a882d0cd220944ae2c48bb8a25313cc2508770a20b1f2488251278c4e197c32d87810d422c14207510594aa2bc455c8fdb12fa31b488a83231772162486590e18f9a2baa866c7c914aa2bc416f8fd521c2208454b832520822b743d5897d18da441454b832514aa2bc416f829f01360c0488985c11f5a16a487190cca20b1f245698a5515e23f548708821220a2a5a892c41b0aa1448e09080f10bf5441616f83251472278468e8e09024625f44bd8985130e31b45ec8e6b108e17fc1cc849b06b644146f48b06a1c31f2452a8af105be1eac4be8c6d18d6448c56e815d0542026c7e0851921c1448e3e48ad315e2295416f8aef0f56260c65c897d18da3f5487f912306461f5c3ea829d053e053404d865f0f3e152a891c7c914aa2bbc57882df0f56260c65c897d18da0cb48198ea30f9e2b4c52a8af121fe0b7c56385190b52150c2a590cb0fc6026c8678aeb0dc61c4c1508cfd0b0a053426c848b0c52197452a8a3913c22b4c831871b15ca1a3c2b151218b523eb288fc6250d7543fe1f1840b21fe2aa2870c5a91b2a4382871d0e30a9544768678580a23714642d48546a23312a42c251178cb6197c352840ea22b0b745b951138a323eb2888c0851f49443e5ec88eaa1030b64840510d89ea1c8c3b8510b85220a3c4c451098db2441e3e9857ea20b0b74196832b1685440e1ae8ff7864a3fda880c4d10a2543fe27a904aa1fb3e042c250fb8aae429287cd0d70afd43de37b8658a1eb197c879c9e50dbd43c64f2865aa1df148414887a4a1db1a2c31287090cb541be371906ea1d713d471380ed0bfd43a627886e70ee1439e14790e58c6a1e92871c40b0ac5438616f9041207e437e1918d92a1bb00d422350db822a026286cd0cf0b09435e08a8584a1ab17fc24d85faa1a7127c2fb50d183461a22867c0f9011e02ba866c5190b5202e42a1854719fa15fc04d80f9011e037c1e884a9053e01dc034832309162c543f150cb8dfe1f8a864c14f0541353637f865e865b0cb46a650c79042276a862ca0b001a0044007892ea187189464d50c195621c8c55a50bf89d2107c22450bd8b922c1a85dcbb5053d42e60078908a16f003c4b950b59cd617ea05ec0bd089142ce34f8bdea16313a42ff50af817606e2856c7ad146942ae2058660a153112c50a50a78c5a1a0a852c40b0a85428e202854287d320c41f48b069fab3f54850c7c914d940e62d487db0fbe146481c8ea0a13f34c41f68b3ca13b0fd45a2509b94d21c8c532509994ce1c745345097813e030a84ac58920d9424e3ef87dd0e2a2d825becb07206a2df42945091813e0fa669883e91a9d423e26485509fab3f54846c7c915a5422e3968acca11340d46925087916e319c60388b51972028401a83f316de334c2fa844aa10b0f8c32e50838c4e196a7ebc14103ed3f567ea8fc10f921f344f18a3b14aa2bac16e80a1210622dc6368c07119a34942c48fcd0fbe1f6c54b83230df23f5c4f35083853e0a84191815d178a2b72840c32520c141fe418825b1a6141f65fd852aa0f70a3c1488966a0f30fcc296507780fe020c0dc5075846208e40d950718f5a25f45fb9070a0e720c45838d31206a0fd429750719062218c5838d31206a20dc1f4c3e90a5141be1f1865ea0db0c8c3ef506b8e462a3a834cad90e3a2b5a833c3f30a5d41962d78cd6a0c71dcc3b882571f4941860508f5b18e6))))) (q (q (q (ReplayFast.packedGroup 6 0x260c7518777071e1802924c30b03ed491e005805909b215b4244524590161f72921c5d70ffd4906170892ea47f1d6403d523b90461f7a91cc009000e002c1429239125d48660cb836f05a1484e0af9205865e0a72161c2c3242947f61ae91fc9e57002c0048007135625cc16d92048c0707cc36d42c3900e180c79592130586278a903d18d13853cae0058009000e3cac90389e29e57180c3a587490e7a01ec4eb9219001600240038f2a85870b0c3fe5233a27606248ed522f8a4e0a82915c2a10c7614ba907c11f0c01340e3d689728c07002400580071a06262c30189e30056009c3d1920f0a95481e3e491fc8c0748ac1c2920724560dcc4dd802b004e1e8c003800b0012340c4c5854b0b122e0c4d589730e921fec2e086031c12272a915c007001600243fe87ff0e961d2439e807b13ae3cae2f08ec38f9623fa681d22b1a06278c76183730ffa1ffc3a587490efe3cac03d4ec3a456340c4f1852500aa01643ed923306e639b43fe922f0e9616fc2f0807a9c5f0b7c91b4d038016002400389ab12e648ac142892f0f42015c0128029247625f44c18c6b1602340c16f89af04f248a43578697051a073c35189bf124e060c0cb89cf07e623c433481f70c7a3b0c4af4d038012001c0058285125e48ac91d8983160225f463587a100ae00940148d03247e1a8c13c86af0d2e273c0e789bf124e060c1f988f10cd218f44af87190dc61b6c1228e2ea47f0024003800b050a24bc91d897d18da1e840158029121248fc191829d02ba273c32f86f70f8a275a91fc009000e002c142892f245648ec4be8d03121248fc4c28c6718da0f0c08d80a119a60a8449d815d0d42273a91fcc6d0f4200ac01487890cbe48f689689ce9a070024003800b050a24bc915923b12fa31b43d08d03139e48a48968908a45300940149228a477002c0048007135625cc3d5800b0012001c91cc9ab05c225ca915c00b0012001c142892f137648ac19291fca46f05746da5235822e045418e523380aa01645a592310bbe16fa918c5db169548be3fe87ff0e961d24916c5dd00f548ae004800700160a1449789bb135625cc16d918ca45309e40ec522782ba2e92843c15d210e0a82912c057004a00a40ea81d9047e09fa911c00b0012001c3568e0312112fee5fd852ea43f09840d9521d8c3e1ed430d49ab93561e8c0058009000e206c90e80b90fb61f7c4e186e30646487c3df87c10ab226fc142892f0142488c16e89af1c9e23544e752238142002c004800723a20a7c1f988b5139e2c04346869f0dfe249c00c8ee913ad487e4d5881b243a487c3ef522182ba09846cd88cf072d487e153805700aa0a341798356a43b26ac90dc00b0012001c2d188ff051a1f3c4db521985861ffa90bc2d9064a47424d5c9ab242b278c909c28d24231f244db520f8b5248363e388fea417401c71352098056009402c910188ce4404235483f824620fc6925205850a26ca8f2c3f315eb05744a049ab851a479400589ab100a1e8c02a8059240a1ff42708af50eb201ec2f085bf1706155c21a92090f7e19e416852098f420b143dd868495eb001c004800b100a48143fe871923ca26ac4e58af50f46015402c8927241217842df8b830aae39f44df5209a3ca26ac40292050ffa13844db807b0eaa1f344eb5205a3ca26ac08b9205240f0e0c03d5205936e002c00480070bbe1f3c47f52038d3210d24d5c8051ba61ffc12789ab0eae48024d5c28d100a1ffc6e9824f13962bd42c487a300aa002c0048059000e249c4d585bf1706155c4df8d17182a24d471389db0e9248061c2807a95eb1e8c0058009000e17042e585c313c623fc4028dd30ffe093c4d583810626480403d49ab9ba620143ff824f0f4626ac02b805500b20e1403d8af52403136c2c351ff86da20443ff51fd851a24028fdcfc70cd947e61c187fca3ef044c2c351f58b821ffa8f9c6b10f8547c60af815723df028c84fc3f5213d47b632f89cea3d70d7484051e5851a26dc8f291e98f92278a8f3c4d90b0947963d180b900ae015440287db0fbe0a1414683571cda0dcc5ef8bd10ffa1dec179805700aa3e742ae82d107821ac4126827ca3c70a1c480460b825a049c305810f0ffd1c0e0af863e8e031c0c3808060872b095411d9075072a05348f0c323057d37be6f7866c8723108c01a866d072211228efc6ab08d547762688438a3b7109c2148568a3b30d4c1aa8060974f1f743ed835306aa2e9a658c7dd0fb6196c0848cb0a3af0d141a38e0500c212dc3ed51d595fa16a43ef87db068a0d1c25b8060a3a717042a851d181422fec29651cf8a1a11a28e6c3cf0871472e2868622a39303f418f51c784320c7a8e2c31b042e0c828e1c77123832f9c3d54233821a186a09ac233026a077a8dfcc57063e091c79a51bd82ea196a8ddc79f232218f28dcc71d0c7a46de6ee91b598d625b28c5c5b30fb61f7c112918b00c212cc30c8623075e46ce0888126a3170404082918aa36312541fb51af818e1f3c53b51ad818e29da8d5ca23001e00344bc51a998aa19b281bc62d206d469e17782caa34b2d0c8d051a38c5e18c44af51a1898e2c1a8cfc19b05ea0752859c82721654676329865509753e363d08f8ca337107c2a8504185be41028ccc73b0d05465e013802b0a9946562aa8bd0a3270bcc166519187c6150a709c40d1c25) (ReplayFast.packedGroup 6 0x2c004832122c607e403c8245086a1a227d0c86113a6189413687a51f42200c95c520790c2274c014802b19ba1a3c4df800b0012001c34586250cbe06fc4849215240d3e8602a80070af23e8290ac009000e002c136802700520c8c15f892f0dc600644d587b313063a8c90a898924e21dc427a89cb104636ec76152718e321c7493089e2a42b002c004800704c20c946c387731202272c38c871d13c60df440487fc90c3002c0048007037e24244d587a704da00ac01380290cc64aec4dd92c1003209843d58983130e3a8c580884724e21b8c32f86610c4e1aec4eb843b0e361b9c37487770cce19a425f81830312485419182bf125e2184169521593520e7490a8b2ca4e34aec4dd800b0012001c0df89092582006413089ab0f56260c8b18ea324e14b060158029258a4b02963c32313760d641c18385073201ec091923113954b160df862713ae198c91489e3258a0df43e689b6a58b201c13680090ffa1d2c961c1a505a521864c3884712fa31b41ac87c513c60df44db832510c2350a960c7090cbd4af640a8d2ea577002c0048007037e24244d587ab13062c04136922913c60dcc5b4922913c60dcc38c880b0ff94ae691489e2935709b416a82df135548e63b98cbb997625ba914c00b0012001c3e29207a2c6257a0dfc02b0016002400380292472249c903898905e248a400c87a913063a8c58092b90d5226fc2118ee912be189c32f86e305e2009401481bf1dfa073a914c2f10d4648a20dfc26d04a606fc3b98cf10e460dcc4f152b98016001c0049239124e00ac01280290cc219740ec86e30c4e094c938c9d70e361dca903c009000e002c938892f05b6481a938c26d004e00a417682bca40f002c00380092472249c136802700521eb44be898318da2c049038323057e24bc197832522c6275c93880190e3619a400580070012275c4808639257a4aec09882a10016002400387cb25714aee0d392bb257f22340c652bd93ae09b402b8009045207e43e28b1913c54aee003800b0012069c44481630f960a8495cc8ff24de02844e152b7a5624ad66a892af846e4aba959c9a900362cda958c13105394abe1168396a55b0bb41655207a2c6481c4eb5239805600a491c52078016002400387cd0f96240447f92a524de481c4974d4d8c4e3532938c70924e14aae30084c109f14aa630092a78ede0e72952c26d004e00a4951c343057d4a862ed807aa45b176c916529f9352006c336866909922c1c5a183f50c7a4a762518528a537206463c529984c24a5e27a8776a02f0cbc80b5295865e0a74949c205072d4a46198812125094a3e0f98320a51b131c333523f8eae48fa945c2450db54a260f9837f06414a1e0fc831ea0a70cc4829481390261fea942c7af18ba0e628cdc5d323354a0e34d87c2a5030fb441b51658a4a015c02a85b322ca20243ef87fb06ae182c3ff861f06fe0e0426a807aa4ff1724858527d814241f293dc32310361f7a843c0a1210d49e63569228a4ef03bc1c489a90036083c19988c110b612843205275848a07e2939c3f109361112938c02b00521a8c330526f8056009c936c5a924d714642a55269814226a400d8bb90a5a03cc24f925f8666493641d88be9987208466152398d22337290dc00b0012001c4c5855522c947b61e4847091cf239c21551318bc215fa796c33d06313cae1a682be93573ddc4d942c385aa073a136c00b0012001c16180190f4200ac014921b139648e44c18ea324d23cb44d7826d139e197432f86a90dc636244df426d8016002400389ab12e6486c4e5923912fa31b414689b7050a24bc13689bb1a863cac93489831d460b0c00c801b02be44c412c91ed0ee20cb488852159352006c0908fa4a3db0024003800b050a24bc4d589732436272c91c897d18da0a344db826d1376350c0af91310586006492f8589130a39ac5fb863b0ede493429489c2a2630024003800b050a24bc14689b704da26ec1928f2b24d2486c4e59239130e211c4c18ea3058600644d4801b073a1ddc1cb812122613cb613689bb24d248e44c18ea312fa31b40058009000e0a14497828d136e0b0c00c87a1005600a413089ef0ee63cb44e7426da4be162490d89cb24722614735800b0012001c4d58973050a24bc16187a100ae00ac0149215101639b41b992610b8217ec08d826d1212491c1df83230fb241048f65247848609f2136d21b139648e44c28e6b24be1624003800b0012485473685c10bf6046c9238373101649a44c18ea3051a0b0c00c87a100ae00ac01482f1077a0f043ec825304da197c3b981f7139e1b9436f895ea4d31c649349261242949a614689b723d2002c0048007135625cc90d89cb24720a344db8285125e26ec192871924be16244c388471eb63824933c35924cb17044015261901634ba92fc7a30172270c91c897d18da002c0048007135625cc142892f051a26dc17080a1053e0c8c19287df1312202c90a521b8016002400389ab12e60a14497925f1386486c93087df0646498e170918ca4c30a344db880923d148e60058009000e26ac4b992390f65497e3d1925d8056009c2d9854aa4b716242954c9f8e52327a92cc7290ba61fc292bc39b01d60e5a92ac8090ff5494e24c849b0a514946927839901da03a4295524f81e603bc295524d8f4600ac013854b0b1222c2925c9851cd6)) (q (ReplayFast.packedGroup 6 0x1194233850d0abd4b5e14c826d18aa349a96ac1bf139e139428689bf07e6448291ec3230012001c00592a5125e48f40df89cf1f42270c14c8c7d12e61eb44be8c6b1fd200ac012802925aa1b8c68f9237127626bc28681d5033611940c189270832349a96ac009000e002c952892f247a207c14c8c7d12e61eb44c388471fd226ec13682cd06b20dec1bc839700f6094c7a8523d8532002c004800718fa25cc3d68987108e272c4dd826d059a46a61ac8f5a9fd309b4013802925720a640058009000e31f44b987b312fa31b40df89cf1f42270c7f489db235226bc35789bf07e6488e050920797ee14b28d4c1bf247942560df9227139d3fa614c800b0012001c63e89730f66260c61a81bf139e26ec7f4890902ba09840d98183240d3fa614c800b0012001c63e89730f663e844e18fe90016001c0048767212a249c4c18b011376015c01280292326073c0c18c8913c60df44db8325231942561368057004a00a495d4c7d837e273c7d089c313760a64136800b0012001c7bb892f18fa272c40d87c10f7e15644df80a107e614b4486891317522ddc61a92230032381c4d792c5124e108c8d44c7d98fa278c004800700163ddc4978fa1138626ec13682cd193f0d641be9081136d31f6004800700163ddc4978fa1138626ec1368c9f0f7e0b341678359030631f449d86b10d3240c263ec007001600240df89cf024602841f9909519a626bc96286ad124e006427a8c8918fa25542c488470fbe4b4e1918f5aa12b0284437887117ee233c83390951eb5327e2e58fa11386002c0048007103200647bb892f1376048c41f8597193e17fc0058007001213d449d84e50b963ddc497829904da00ac01282cd059e0d640c192d1119e30547108551191210644e9869908c94b46091801b1eb60e6c197927984b2444264fcfa11386172c004800700163ddc49781bf139e26ec41f85970246028440c8019053209b44d4801b126a24c449e8ee717e2211c16683591eb60e6c64f832f04b241ca7d0c00b0012001c7d089e324de48327d0c00b000e002493c8f77125e26ec14c92cf1396048c402926f0f821efc47f85570b8626fc96888cf126a17ec2ff858909ea1f6c3ef89db258e3e82968c1bf139e002c0048007112e305468b89d3258a1a4c4848e0700314b3e2aa880f0f814b061af8b44a4f33ddc93c826d059a4a86003800b001249bc47f87c713c60e148b28383254149e60058007001225cc7bb892f13760a64136802b004a272c09187af12f626144c38bd91cd6211c93788ff0b8638242a885ff0b12106427291970ac60b342328359250a3f7c19189010fc61f7c1be8785105949061ac82cca47f201c3ff4299801600240038299131648fc4b982d51eee490291fc2d5001600240038f77125e0b7416c89af13124b14493881d232a0024003800b04da272c91f8557137e108c93788ff0b86154448f8b01235148fe40e8bd085330b54136800b0012001c96089df1eee24bc14c894d247e278c16e82d9135e26249629279124e0064644818305964b363e48367120148fe004800700160b547bb892f259a0b541368c409357002491f89aa85330024003800b05aa3ddc4978299259b0b644dd4299a582277c004800700160b547bb892f103a1efc14c82dd12114b2e40e87bea5931cfc36c4f7784da3dda14cc1bf139e002c003800917ee31ac16a826d0d6226fc1f98ba51eee24bc14c852ca58b0094014919f8d36467a960c2d504da009c01482e125714aee0cd8ed12326073a95cc2bd136549c62bf922989c21b62900c7530bbe200a8c9c24104fd458e40187810ffd3e863bd87fc929710742108fc690c30e0c9004621824e18820dfc02b005206fc4ef886113b61c245c048618016001c00481bf13be3e84493916313ae00ac01487670e36218433086e323261efc40e89bb244a252c4845193805200ac43086610dc6458c4eb800b000e00240df89df1f42249c38d82f505e624244dd894b84c2464c3b94861837e277c7d0894b06b2458c4eb800b000e0024493871b10c224bc35386a5121226fc91482d505e61edc4dd826123261dcc3bb86e309ea272c90d87db0fba0284191925b072e48b64238916a45300240df89df1f42252c3539031240f09b416751938012001c00581bf13be218449782d71f42252c1ac8977108e4544480837d257140c612581a49f4300ac014903092973e844dd876722c6275c0df89df005600a44a586610dc64aec8c982f52449464e0c1800b000e0024493871b12120694130824d0ee625bc71088f11656278a4a5d16313ae002c0038009124e3e840df89df04da1a9c3528909258626ec4df826d05a60024003800b10c224bc16b8261030609344a58035036e224c5d488f10ffa278a7f4c26d0599252e38d881b100a272c4f184f511e2252c3bb4fa1837e277c1369192935709340d2486184da009c01482ef057906fe7d08359240e21844e98029005633740058009000e1a2c00c81bf121226ac3d98987108e48a44f18373203226ea7d0c02b005221844e98cdd04da366443089d30c4a00a40158cdd0d1e49c47d089b70cbe1b8c4df800b0012001c3458019037e24244d587b313063a8c8f488030ffa48b440589cb1fd226ea95dc26d05a549c6136921583460b4a7d0cfa1005600a443089d30c4a3374347826d00ae) (q (ReplayFast.packedGroup 6 0x62458382d31f8e0d641cb825b03522d0c1f58640892f09b4013802900f6205417f82bf0646002c004800712e61ea44c3884713760a641cc83590a9e2d9c69343958172002c004800712e60e542e188ff0a32270c2a78496872b02e40058009000e25cc3d48983160225ec5ec8bbf130e211c61a881500f60a642a884270c42262c28c88ff037e273c0058009000e25cc48489bb04da26a4013801b0246382417f858f0b1a3f1c334923d072a2d12310c00b000e00244b987a912f62f6468b893b0aa210642f789851cd620544dd802b004a14942af81231e62118a05cc00b0012001c4848815137606fc4e7802b004a02e44e586210a4a2e0c4b987a9130625ec4c28cb917b239ac2af812321ba24ec3c185511e0e17fa3c1c00b000e00240df89cf121218845c189730f52260c65c90dd1276149405c855f1396198c01580250b82172c2e189e3092e106423184670d6a1e3c3c187fa9707188405c89cb001600240038909102a26ec03d829905de24bc050812323c221bc48d893319a624ec46185cb13c6327c40291f4918701ec01580250aa217fc20c84e508c61eec23246218172272c0058009000e20544dd802b004e262c310854b1706048c2c48557137e108c93788ff0b86396c2a84621800e002c004898b017220543108839a4de23fa409c8c306c918860058009000e25cc4e589bb0056009c2e188391c1102e60058009000e02e447f862124ba262a310c1bf139e002c0048007121201ec14c88130c42251c4a48b77180e22e44c187b313be0bbc497815d01423494152858924f5204e03d8299001600240038895186a260c3d989df05de24bc05091e08c4306fc4e7800b0012001c4848815137601ec14c89a9003618840ae815b02a226cc17789730f5225f44c1897b130a261c5fb8b0117b2319c4238bbf1026349c3348427212214ac2c99158a12326a400d91db04aa08ec0db80bf0735204e0df89cf02a2056c4d4801b031206b458388312446027c8488591168518860058007001206fc4e78909102a26ec331807b053226a400d8641174a0fb449d881313be0bbc2ac892f0c42028428691e10032246c4a68261177e3f1c0d94813837e273c0058009000e242432083ed07ea20544dd82991352006c3d4897d130625ec5fb8b0117b22efc8ef8669247a204c83a852b160e164c5a151df8f5225ec5ec800b0012001c484898316022efc4d4801b1f8d204e05b81b4817302e44e186c1837e273c2b3800b0012001c4848815137601ec14c91df05de25cc3d4897d130631ac61a8cb91602125c91286690e32204c36081510c7e06cc371825304c2276c96a881f0f31204e38c87350e4e278c4ed85d7102548f612d815b0365489624b800b0012001c4848189030e1b064d4801b23b5125e0df89cf0016002400389090f52260c580897b17b22efc4be8c6b130a0a644d4801b1a4e199c0c48fc7160e0fb41e688a10c7a125c36084729eef06fc01580251eed488e0df89cf0a5a0fb44d4801b018604747e381b5036e056c12a929ea3bf002c00380091212205403d8299037e273c49782ff0142478447690dd127615648ef50dd88460fcc86e51df853220544dd800b0012001c484892f014247844b688ed00f60bfc33191df0032098431084e50eee1c6439189e30bae374a310c05500560094005846b08c61edc21c8f8300ee18828efc02b004a4b548ef40b98b3e02e28f0c1bf139e46060ae8c0c93570c944d589b29eef118c233850d0d6926ae13680270052478240ac1bf139e002c004800700f60bcc4b982eb125e0a641788909246e05743d4897d18d6260c5808c3518da3ddc4f1881511fe1f3c60d92770541205640a85e11cd920561b9800b0012001c484826d05a6060c4d5866903661ff43b5881513b53dde0df89cf00160024003807b05e625cc3d4897d17ee0bac497829905e2242491b815d07123dda7f4d1db0aa13dde14c800b0012001c3e487c7183623fc10792691eed3e868c087dc990b32140d24f77a4de262a642c24d251501ee03d826d190e0b344db837323d131f63e289e290c306fc70189ce87cf13941298796856f0f9c320407b84da009c014807b137e3e8495c407b9376002c004800718fa25cc7f482b7244a242414c87b313063a8c136807b13c6321420c92d713a60b342188860990b002c0048007003209840df89cf0056009402c846508ce13943bc90110dc61b9438c895f190a218428986150ff9321602b800900f2134c26788030dba0df40fb407b9376002c004800718fa25cc7f482b70032489448482990f66260c751807b04c206fc4e7802b004a002c004800708ca13943bc90110dca1c64391895f190a274a03dc00b0012001c63e8973056e006414c87b313062c041368419191e274c21882cd00f63dda84ac4e508c90ade15b826d059a3dde4db89bb0012001c0058f77125e0c947f48c7d12e606fc4e78299004a00a41ac87ad2082261c4d7884703b2094c1cb407b86f60de403d4fa1801600240038c7d12e63e844e18299037e273c1f987b3244625f215bd23d0012001c005802904da009c15b892f1fd231f44b98fa113860a6401287af12fa31ac96c89bf212a26bc0ea819b124e108c96b52d99f42002c004800718fa25cc7f4826d25b2106496b89d3059a0b3c0d1843106f601ea96cc02b004a) (ReplayFast.packedGroup 6 0x1c177897305da24243d98987108e0e641ce835d04c2278c01389da8053130c27b4027803626cc136802700520afc14c800b0012001c03d82ef12e61ecc4c3884705d602e44e98743258e009640387fc803702e44e98299037e273c0058009000e00ac4c5801b02be0094467805513760cbc02b89d70dda01646da897280b3002c0048007258a486c48489cb04b6279a02ac1bf139e057c03d82990016002400382f305e225cc48487b312fa260c6368c35206624041b3826d00aa001c937833d1322038408682d3030606cc129825d218e0efa012c07b0532002c004800718be00944c482f31a05009662f88b3112e06fc4e7801b02be001c00580090172274c14c84970f5a277c962890904b602dc0dc401b800e002c004802b0172274c14c8815004a3b54438889711de317c6818007001600244c581bf139e4b1490d89091396006c00c8e071276155c34c92088037048c0df89cf0016002400392c5121205744d4801b2536155c4df803519a6218485f81b5037202741f8822d1689009640a802500af233c003800b001200ac4c58389052e09b402c805705a60d647ad92a11395015e0158389052e02e44e9807b00ae066c0d182ff04f6230c4ed86f90e761a4c40c879480b3001c00580090056262c13680b913a624d493788ff07120a5c03d8323064a240402c82ff03360b4c1be87c713c50166003800b0012262c93788ff00b201ea012c935000e002c004802b1316205493788ff00f6230419183251202009402cd21b1396170c09185fb0b12465c3dc87de804b001c004800b0056262c4678389052e02e44e9807b037e09b402b805905fe066c4e189cb0246009438b87dd1a8a20b2012c0b913a6066c14c826d00ae009400480290d2e074c129826f073607e468d49c3837e015c02c85b30fc61f7c40f8716918306fc4eb88cf000e002c004802b131620541c482970172274c03d805700b2230400c871711860bfc4e189cb0b661f6c4048c7c938702e44e9819b119e09b469b8f5a9187002c0048007258a486c48490131395230649a88cf000e002c004802b1316205493788ff0172274c4d4801b11824b1490d929b1212272c2ab81231eb6279c2e189bf045e407c2fd927f0b1e2d12460c8cf07120a5c05c89d300f60a64136802500520bfc0cd869703a6094c69b8396902b001c0058009037e273c03d829913120bcc1788973121205743d9897d18da0a7414c800b0012001c03d898905e625cc0df89cf05e224243d9897d18da0574015898b05420274191829900160024003807b13120bcc4b981bf139e0bc448487b312fa31ac0ae89a9003649bc40a86410942216c46088c31f820cca461c6e3248920e641087dc902b06fc71c89ce805706fc4e7807b0532002c0048007014200ac4c482f305e225cc484839582ba3042015c0a1037e273c14b80b913a601ec14c802b004a002c004800707120e541978497116a31b45bb8ea3186a23344be881512120bfc12d89e7135e272c49d85590d3211ac272850d107200621cac0a1037e273c14c839502ba2ffc05088c30a5926be1f98c03244d230e14c80a1037e273c1ca815d071201ec14b81a705fe0a8445a8b771a4a162446187b91a7a1f6a461c0a1037e273c14c839502ba02e44e9838900f60a5c0d382ff0016001c00483f312761a6415088b516ee30344b688950056009423584e510724a6c4ed4839837e273c0ae80b913a60a640058009000e098473087770366257c38c8183214d0e5614c89af102a0e544be481580160024003807b05ea25cc14c87ae872b02840df89cf18da0a848298157240e0fd41f692b2817306fc4e78299102a26ec0048007001601ec05c82ed125e0bd44b987a912fa31b41ca89c30142125c4c3884712f62f644c18b0117ee26a400d8bbf0a5a0fd41f682a102ae4acc1989251023a0e746a78783845e2c1a24bc32f02be0a921cac00b0012001c03d80b905ea25cc3d4897b17b20e544e5926f11fe125c4df86c1884618862e18550892f001c005800924de23fc03d80b9102a26ec1ca89cb02460bd44b987a9130e211c4c28e6b12f62f64176892f053209b401580250b8638242a885ff0b1e1064272846503861abc00c8d3725a10e560058009000e01ec05c82f512e61ea44bd8bd905da20542d991970aa626fc41c8d170b8217448b289e281730e5424b80b92436272a05cc0070016002405c84971316146447f81bf139e242403d839505de24bc0ae881513760a644d4802b004a006c09185c30c422eec2a88d170832109c49d8fc71186155c49a8467112e1aac0d9826100311886003800b001202e424b898b0a3223fc2e1807b072a20544dd812305de24bc48481bf139e246c60a8c6b126a38e42fd86e30b12465c3dc87da892f002c003800900f60e54177892f017206fc4e78909102a26ec14c85250142148c8f086c111da246c499894d13964374091893b1186153c2e085cb0cce278c38c8c9f10050e5605c86630016002400389730f5225ec5ec83951396125c2a88d1708321e0a24bc3951396002c004800712e602e440a89bb0cc601ec136802700520bfc15f8323092e0474310841908461e0e49d8f770aa6270c36085228c4306fc4e7800b0012001c48487a913062c044bd8bd9177e261c423897d18d620544dd829904da26a400d8d270306)))) (q (q (ReplayFast.packedGroup 6 0x309408280f90fbe158c2c088091a353dde00387a300e6257c3e588ff0afe3cc6256848a9c0f18e43d18767184a30343718e0712be3b1c3d4897d18d63dec3e683e31202152c14380ae9c0f1e8c6128c0d0dc626ec4978e070a860f8c5c28d1c9c0f001c47c8c0d162a039c4dd892f0e0a1e8c0188767184a1b8c016807311b223242a987a912f2144c4be898312f60b846358c6d1d462f64659854b08ca026c07c807b054216040ae815f11fe24242e1869d0aa2249c21391db167a1c9c8228d3099670f8c31e4c9f800e18e43b38c25181a1e8c0178071005a23e43ef8323044a0aac4dd8fcf162a24bc0bf89891cba0414703854b2082116c0e98908855708943d187171d8e101c155854a984b001c60688f90fa61f642d485bd1d6223fc3e5895e981b001c6068973184a16cc4bc87a9130a39ac2d488ff0b12170c7c485fb024626241468e6d12021f244b34c0d800e30942d988f90b7632cc4c4897900e6303428985a911fe162400c8031005a170c64f893b0aae11a4358890904c2048c17185fb127a211c1ce9141064647f43ee880512cd32ce003881d1f95327e0038c250b5223fc2d989790b86162460680190f4200bc01888f909ea389c49a8937182a3a8c68b89270d0a1a24346869b0e321ddc3b8892112121b94130895f131220747e74c258fb6309447f8cb3100a327a659c00700e21f8c7838c25181a00643d187a1005e00c403989731cb6152c1f187a912fa260c6358b011e4e1b7c4af8d6f1242102c49d8ee9124e1a2465989ab0ec132ce00387a30fc625cc60680191cb6152c3d4897d18d60f8c0388f070f4201cc6128f270dbe257c6b78cb312413c9e2548488996725cc3f187db196626247038e5b0f46438a783c2172491397610e827e9cb70414155c2ab015d381e3d185470556396c7ec892e984b001c3ed87e31966262460680190f4201bc70385c11cba26ac40d860912ce25cc8c189d723fa396c61287f09cbb001c03787e31c0e1f6c65989890f4623e472288050fee25cc3d4897d18da396c2a585471e0e39748ec8355095243f2783c0070f460d1418683470b0a12a40304e5d800e25cc3d4897d18da0c8c4c4892f05b60a740a68987108e25e4017802d1402158c17f812308b60e7412981d29cb70c8c04d82ab125e0b6c14f4e45800e3dca659c007074a0ec45004c0d800e01bc0398c0d19661f8c6d28d1b0bd6381e3d18581173637ae07d80de9a3748344b34cb38b5223fc65980070b5223fc47c8e05068a340e3e78900996736a464fc7c712cd31f60ff8226981b16cc6ce49df800e00bc4ef880b12ce0bac96682d0980708540fb49d7800e275a4efc2eb000e300c4ef834d00e223e465287dd1376087c25c827d00c21c5c08381750581300e1a687df000e300c1a6806f05d60f0c14282bb025216cc0584c03869a20cc5ffc34d02061f7a5c1c1030251277e17589de96cb03f407049df91f220841a689df04f209dc3ee8007192e1c247b381070fbd277e0038821069a31a41e149bf85aa0b424ddc0070dc623e437f8707162a274c4b989df12ce26fc4dd89890b7a33945b0898b12f237ac47f49df800e1bfc4e9897311f22c541aa87070dc62e0c3ef89df13120b9c5b24b83800e0a144e9897311f22c541aa810705760b545b2c7b3000e0a1437f892111f22c541aa87050e0e1be4018802d00e625f45fb8b650b1216f467281071316105428982bb057e05ec0e4852908ca0fcc49d4b65800e261c42382850dfe1be400c88f9162a0d5438386e30fbe277c404898912f2001c0178c0b05a624245a9c35913c709848a049bb800e23e458a835513a625cc37186ff0e0e1be400c87df13be2624173802f0062259c3d589bb0e321c8c4ed89269377259c4bd8bf11375277e40589be93b718b434449d78e321c8c4fe892693a7001c0178bb0939f0aec15f82fb02f5272e358855c937f001c4b3802f137e2ec44b949bf8f5225f463589bf13871f2448049bf86aa0a1c4df82f702f60afc08380f90fbe0e9c62549bf9242397443448c1800e23024ddc00711f21f244808287068626cc37f8707162a26ec3f887c70b8223fc06a831f0d9e2d842c149bb800e0d0c143802f06b2312c07c82d1057e26de176817a93671f144af49af8b9617da4d5c8090fb526a61fa83ed16a511ce2d485190fc63c9c2a543cd977e109c23983cc920f205414c88c3120d0a6631f89c70531241e7e38b07036608245a148c3831241d433448c190464582430c63f02b6054443087790362030c0768b3690c32cdc07680c3036220dc3b98907005120560ad829982a22cda136c15d054106fe17883671eb902e617080a118da01ec5fb852d07da0fd48c682a1249e2d9203dc1570541015e1b9805585e20b42015c5591fa5009e659852c803702844d7400b90524652004c62d0ea2180a003c0b913a601ec14c81bf139e002c0048007003626cc17782eb05da25cc4dd89090f66261c42392a5136e26ac01581231396015402b89e3004e202400c82610dca0e5c4af835900b31d343fe4057803626cc952921080ab006c4d992a5136e47a403d801b13660bac4dd802b0246272c95289b713560a640058009000e0bbc4b982ed12121ecc4c3884713063a8c0138809003209846ee8e45072d00ae03d801b13660bac4dd92a5136e26ac14c800b0012) (ReplayFast.packedGroup 6 0x2d1c6b751e3815602b407051e18a32479c67e51df8146475c656ccad0a5547662798595135d475e09085970bf547563d182cea32f0414057519594b629a42118e7b231b1c6c5334d9183061a9c513869b14561ac450b86ad14661eec6c889110f6a1ab402880530d4e1c5c3ef81bd144e1ac450b87bb1ba61ff48c68ded80a2013c1b98deca31b1b8c03580510686064c14281f7057a026c8c5863311f202ac46a8a1aa3171b843d283dd012614cc2bb85229b231b8c38c8d910cd145be15e80931a1136464a68e2118d625bc31e83f314364b3c6c851658116021c0e987bb039d346e4048d1aa2c318e405a82e702461ecc4c3884722b337141cc515384be2d12849c3e30f5e26147358c6712f62f644c18b01186a25f463581230a4a17bc3d3807d00d601a44d3806d0a96150c04d8563018610ec8498a1f0b8615446f48e0921f6127c2c783f711b6238447188510856241c01b509387c6150c2a585650f5e026c3d385ef0ac610ec4bd8bd912fa31b429289a721261704704849f21f60fdc46d8b3d025e01ec50580ab050a3dbc47c50fb878e1542849ccfd0afe152c2a18565219e023c2438f7511f14226035806900da14642a8854f8b86287a21fc3e30f66261c42381231ace2614735852500fa01ac03489a700da0f1c21f809b0a96147428d851911f2287c09785c31bee448c8a9443f878e1ecc4c28c670246269c061854f087e37dc24f83f711b6238459e885102a200da827c6e30ed62e9e3f183230739001e0038ba6a073001c8ea500d800e475a7e7c00723b130c60038c308e03001c3804eb1800e3ac27e6c0071f9d32c60038cb09f7f001c8c54ea1800e3a827d3c00721253e6e0038fcc99ab001c66a4f93800e413a7c8c00720713e260038f9a9ef7001c7df4f77800e40327b9c0071f253d960038fa680e3001c0384f3b800e3e2276fc0071f2127e600389f880df001c0374a01800e2802039c00700e500be003802e8063001c01849fd800e27f2634c00718d138160038e04994f001c6534ce5800e3392761c0071dbd396e0038f3a9a13001c6844cfb800e33ea673c00719cd325e0038c969853001c6144cd9800e33624cbc007132d304e0038c1299b7001c66d4b61800e2d82249c00709252e860038ba096eb001c5ba4061800e01825acc00716b12c560038b1496bf001c5af4e0780fa269c6e3c0a10246125c0619089109a00da5ccc97d17ee34942c48b989a3702340448dc69967014c028804f1eca0c445ccc0a117321ebc4be8c6d20da0a7a64fc5c11732319620c8df0984b1e8c2c283110b0d303608480fd06391e36057854a876b47c429542ab800e1e8c018802d11f230343718c251c0e24847bd82ab076a155c4b9878d00321ea44be8c6b1966152c232890f0f161f7a3c6c0071c0e248401882ab1ef60ed42ab8973181a1b8c0168c9f0f5225f46358cb308ca12cc76143b5800e00bc01887a105561a144938f7b184a24ec72d87df076a25cc2aa8819103a20144bc80191312259c21184f50246172c6478c650bfd0ed60038c251cb61f7c3d18c0d1c0e438c2a5802f055624843718071005a1ea44be8c6b0c7e053468d805b015a24bc71c890903a607543c683b504fd346e003802f00621e841558685124e3dec6128e5b0fbe381c49087a913063a8c49d8c0d0dc623e464b8b150032257c68d871b0c123ddc3b84e5b8f4630946068e0721f50aae7bd8e07184a30343d182ab0aae1ed48718e5b0fbd0aae0038f7b1c0e309460687a311f23dcc3ef915908b6152c4878105162a0aaa8accc251ee61f7c7038c0d0f4643ee8718e5b9cb6152a871c4b7082140f68b789829ee7001c7bd89731c0e248460687850032346c30489790b821ea44c3884712fa31ac61286e30a4a1e8c3d088d911923e247b985670fe6202c4fe89890d6618fc22d863d0a96048c70482e71ace127c81e80e7214f0a140574f7b800e381c4908c25181a1e8c47c85470a860f8c25b84111ef6325c58a80190556257c3ef90a712e632fc6b750c793061ea2853c80512ce1f248f180ae9ef7001c60687a3184a150c25b8e0708220f8c2a389210dc600c401681050fbe3b0c2348785003218f44a48b77108e260c3d48973103a201440d86b11312259c4bc890904c247f48a04ec3800e381c4908c0d00e61e2c00c85131036183468d89729c0f001c6128c0d0f461e84017803100e623e438486ff18621c4c00c895f0916381c4b990fb1276144476185470a863dec07f86510afe186c34288ff12f2249c2e190918e3639f2761c007184a1e8c703897321f624ec60686ff12be1c2400c88f918621c543d0802f006201c4016855512f213d4761854b07c6194434289271f97108c6b28e4c9d871e8429f80ad020a1f7c40e87b90f6a09fc0eb901a9c0f001c0398c0d0dfe1c4c24588f9186230943d18e071ef63b0c20585530a963e2407c85849ef7001c0398c0d0dfe1c4c24588f9186230943d1806f0a8e03e408285850fbe3e2440485ec9d87001c49d8c25181a1c2400c86ff12be1e8c3d0802f00621ea44c18b011d86152c32886851dd2249a7bbc4f512f13b0e0038c25181a381c3d388f9186204143ef86090ac5381e0038c25181a1c4c03986ff0916257c3d1857f1d85346e00386390f46309460688f91c0e3ddc58a87050822152c2a187a30f4e)) (q (ReplayFast.packedGroup 6 0x288c51d82f5140e252c50b843908d1252e27a86251456189c517871b00fa269c130877712de38846cf894b0cd14b963128a2b0c4e28bc38d86a50d4e285c503881d1036284c511826109ea1ddc705c96f1c423ba263cc9110f7a31e432387da98f31f0416a87bd12221e7c035806900a201b40298a2718f21f7c3ed83230dc61c5c31982ef218a4b9450d85430a8e46ec208809b12921ac445c8e0b140d4b96513806d00d601a43de87c118f228cc48887db0dc64b9451d8ecd00a2014c38b862d05de4314515863322be288c04680870a4a105475e8a170d62118c50384191c72190c6474ebd89ea0fcc3b891b50c7931e651387bd12221e7c02986ab142e4bb42a18a1b07e64b9451d8c7914561ef43558a1712221f6c75e86e3122b108c48a52e58f7a24443cf805325ca28cc63c869f0d5628ac5138a1725da150c50d83f30fb61b8c3bd863d0ff624fc2e08b50a5df026c06152ed87aa1042694c08b011234a2972c7c105de24443ef87db00a21d9c02987bd0c8e1c5c3628ded0ff9369e2aa85591436285c2118da6a5b7170473e52d78bca1fea91bce8f1b92289a6d3c3f30aa218f4635891a9abf0f548714bcf8ba2287a579c7191a5d095e02886310c4a0a5c0bf862d016a289c191808b010e014c3ef87e30dc61c5c40c88210f0a28dc50982db246e357c503418595e628ac5908a1708364b6c3488a0705d21ecc4c28881030a4b5c892418588362bcc51592db0d22281c17487b312f6260c65c8c350d1628cc5908a1700fa01ac03489a700da369c04d803525c64b944478257106e43140c2809d014220c40c78a1b04ba2f3c2a68d3107c613c482552eb851a3dbc974c7a50a3a23e2972caf31456106c96d8691140e0ba43d9897b25ae4b926d3c41b15e628ac96d8691140e0ba43d9897b12fa2fdc3458a331642285c6d3841b15e628ac96d8691140e0ba43d98983186a25f4636868b14662c8450b806b00d2269c03692e504ae4314973d0c9106d095e44789a7006a20dc0c2818f04c2284c61083671c19061612b8185036d4b965798a2b08364b6c3488a0705d22c8450b8af31456106c96d868b14664b8c5f88691140e01f43d98983186a00d4431872b04ae1fc411b81b69b4f3f242c48bcf1b4d4b8e5ec919aa5b7289c3d480b5164225f463592db142e2fdc97183f30a5a343404d8a0b050a1f245d28a0f029a4a8a96dcaf325b628aa20dcaf31456106c96dc62d25b9106e5908a1715e628ac3f287ad12f62f644c18cb9186a25f45fb8c6b25b6289c05a8fc908364b8e50d8a2700d601a403680530f8e1f243e28a1f141e28bc28c854307c6104431e83d10dc6161436f92e1861e1f8a20dc07d134e0fcc2a885290a5a106420d80f1016e112c24d86850306066c503881503694b6e96d92df8dfe4b763e28a2ea5b72c845798a2b0fca1eb44c18c3512fa31b45fb806b00d201b432c865b07c6053496d90c51a1a286c96e809b0a82371415252dd80d601a4036911b25b14b6e32d814d0cb21f9450b8053237a05bc50392db081e0f3c01a81b503061a1296dc40511f214740558547223603025e7c5890182167c51185cb1c552c865798bcf25b61ea44bd8bd917e225f45fb8c6b14561a54519869d140e02d47e48a27011a021c03e89a700a62c8423183e325ba286c20a85290a5a0f14078863d0c821bbc40a52dd8f8a28bc316869d140e0f8c1fe845125be1fc41ac8d5b25b94b7e31687190d12068496ec8f90c8205746bc8a0aa5b72bcc5e780b51f9228ac046808708d210643f28df09f93023404485c10b96186c5114bcf95e628ac04680870d1e2f3c234846b143610641f192db110226147e452db95e628ac04680890aa217042e58a230c3616242948bf712fa3f263f287ac95e70234043807d134e4b5c3d4898312f62c045ec8af316a2285c2a88419084e10a423486a90d42281c51987231f912bce05a8af2a5af172c511806900d601b42e88a1f0112170404685a30c352bce51392d71446172c5138af325af4b5c8af4af3944e1ea44bd8bd912fa2fdc3f3806900da288c2f592df25b64b748c887a912fa31ac035806900da18f437187c7143e014402987e319fa2bcc1a190cea5bf01ac034806d00a6286c2a88e6707c6105467f852907a6162c2bf8a1ea5bb151c96dc06b00d201b428c92d98f8e287a96bc7a90f4e260c580897d18d6208c509808d010e207c5198c89191e10642118e67142e0f8c2348641026225ec5f889831602198c31c808d011201f405a881f0c3628cc35a85c10e46322464781a70fe210a41af806711220632693c7ab1a4e260c2118b01142e32243578a32a5ab0d4458a4d0182ba34044f752d18d5a4b1e17a87bea58b0d0c1438318a20b2c1488252b9859e40c416652b3802a02c2952c1f50dbd4a6e15e82b9020a4a6a950c28705720d0619f834100c14a7e144862b057a0ae432d865d020a12dc94dc22500c14a2e41e8968a4ff07cc18c824f0db52fd634d8bf4a4f700e4232527784c21ec45f38772a4df18ac32f526989720424030525da48a16e46728c9724930d143ee52458fbe1f6c1a38c96a44f2c541aa87dea44b14342a98618a4470664341521b885e1a12908c3770ffd483640592098eb20dd43fe51fd902230ba8facc5d0f5947c601180210c8947a63418681085e068401851e78f56) (q (ReplayFast.packedGroup 6 0x18b451587a912fa31b403d897b17b2260c580807d134e288c67685630b8610ec2a891db084e2cf44258dcd1bca3a1439a8a3a9b9b34e412b8a370f522614633897b17e202d451986b525ea069c51d80371cda3732676cced08e734e405a879f0a96289c2a185650c6a18cc47c8257146e01b403580690156431417087a912fa31b404785850d9611ca8adc5a90181437604680870816119269cc05300da189c314848b145e18945158257146e1e7c046808700d601a497c858921ba15fc50f8d3925e228cc21c8bed142e1194205864d14361f6c2c592fd1445437697c85890c4e28bc3128a2b04ae28dc86e8647246628cc8ad8bed140e1aa450b50dd8c4a18a403684390b824be42c490dd1332095c51b8a2b0c4e28bc046808725e228cc97a8a3b17da285c2328469081619344d5855e97db2fb477452f387c64bca97ec627145e4bee4048d5ca5f31894314806d0872189c69c92f11466095c51b8a2b145e023404387a912fa260c5fb8b011dd2285c23283e308164bce2948a1aa5e30234045806b00da1c243cb879d100e1d9269cc257146e18945158627145e023404586470f52260c5808d3914661a8450b84230cce367c38c8a3b100e1e62919c627145e45966d28d5c9a7318945158257146e1ea44c18b010c4e28bc38d866722b6281c3548d38a2b718945158257146e1ea44c18b010c4e28bc38d86690cce01f44d39232a1bb317c12b8fc98f5228da76cc0dd063d3b5e1f98a169d0b01f44d386670cd2108c5dd8427142e1abc7e38a069cef1e8417882cc9ceb39dc3d44e0b8ac6150a6e4c5c11c1135d6074915b09f12f3e48284f89297095c2b146c5997e18f212bc79f00d201b4029891104ae1b1451386270c5218ac517848b11f2252c50b8559179e17942c280dd1ae92f3e3628a270c4e28bc314806d12221e7c029848b00d601a42bf87cb143d255e2e0857f0a9d252e5e78a3b129628cc4ab8a2309ea1b1451386251456189c517871b122220143ed86e318f3382c3b84bcf8d8a289c31392dc92af1b1451386251456189c517894b14661c6c029806d0c52122c12b89110f3e01ac0348dc9084639ec304880f0afe2f3c51d494b8d8a3a3c51346c584ae24443d080530c72252c5198e850d8a255c7be86351cea31e43dd86ad257139d6036806b00d21b14029891104ae18e44ab8f7d0c6a18cc47c80ab218a023c7428a2b0aae285c211855514464bb43cf86cb1cea161449f8a1f1d9b2f643104c79811a022c40c879c8d8b3a144a58a330c720234043805314364bdc3628a170d5631e2362c94b14661b143568a0704ae1ed41f98e85145602340458ecd0f321b8c31e8947178e4372766c94b14661b1412b87b512221dec3ed4dc99222023404492db0c3d1b167428a2b129628cc12b808d011637242118eb70e321cf43628e7b14761e742e5882514453ade046808b0df21e5a742c94b146618b43498ed898f3386c1ed846493971b442bf494b98f228ac4a58a0b0ece18e412b89110f421e7c034805100da014c74287db0dc61c5c36586c50c6a18cc4dd8eb71476374c2e08da705de17943df8585011e4ae44ab89ca9d6f252c50589111d0a1f7c745c3431c193a1663c8a2b0c72095c488808d010e014c3da881b100a288c51d8ecd0b964bd44cc8e21191e2f2420c8a170aae4bdc2324c798ece18e4488805100a618b438b8d711b5d252e12b894b1d1618b4515894b052e18e4029863318f2285c97684231cea2444028804f0fb61f8c40d8805103a288c51d83571d9a323c2e58e2325e539d631a8051052e18e40bf825712221e7c035806900da1b8c365863d1c720fcc5038a1b22ca152c8678d4b0b0a36447428a1e98f318e412b89110aae386c35887b5140e3ee471c494b8c72095c488807d134e014c4a38949180e22e44a58957143631e450b85591446349405085970a5a344c31686331c361ac43da89a9140e1f7c16e8e6786460a9263cc0531222095c31c894b12ae286c1f98947183f301c68649578f3e155c976854a9297251c5e3893f17520a5c31c825700a2013c7be862d0c6a28ac0bf867f142e252c2aa8a23084613d43368449030600d48b28a069297013c14b80b28cff155c059425792221e7c046808b010e01ac034805100da014c7338a1b0a86151c1ea809b1cea28cc4a58a27082231e4316863112ae1a644f88a2f015611a416a90c502fe19fc12b81d3140e39840ae8c1e98f3014c3cf89111cce286c2a183d5129610445138e751466151c1f18c79011a021c035806900da28ac76b863511f202ac862880514763f2497a89991daa38843208c8f02ba3ada76bcc791dae28ba75bc4191d6d39d640c8c789ccf31e4978894b144e31e47338e75142e4bec5118ebd1d9a4be297dc81b18f139d6029852512964bdc63c89111cea4be64028a3a9ceb3f2473a8b0113364bd297bc3d5082939d6046808708d6118c33984191ce94bd676687c5145e1f249798a0e9ccf252c513852518f224443cf806b00d201b402986e5145e206c402862d0c6a18cc5118a3b145623e420a8ecd1cce323c580899b0f92283c97985c10b8e2e3c50f52f38c6a18cc47c87a10f3e01ac034806d0fe21f1c1ac8a1f01ba3b3c2c2494b98f2252c978c81914654b9606e8584929731e497287c30c4a18a4046808700da207440d88051426) (ReplayFast.packedGroup 6 0x14b43d2809b1c1e27d246aca1b142e1b8c035806900da43140508e1d11aa289a70eca1b00da01ac03490c504ae1a343df82d51c3a19741f191d09c3b1a3432b8dd504ae406c70e8e0f16b90a9e15782a70cba2e7c73fc3d30f49313e8af85551436156450b8e850dc602340448d570c3e1704034806d0bda36ec73f8a2707e618f40358069128e301c29680a114162ecc6274e19928e301c70c852c9cff28ec50b825700d601b474786ff14661d84517871d1cfe39f45158fed0d0610d43df851f079e1e9432e82a70376387273fc68d1cfd3a166ab87da9caf1a2434081c30d7919ce6ab87e28acb355c1c985c11476159450d8cfd0a3215fc96e86ff2196121c51d825700d601b43e48a0f0612037418788f90db6356c3b1456594764b7451d8e0d1aae432c191806b00d201b41a1926321890e4e4118a131476355c035806900da0e4c513856506b20d7450787c5145e432c1918343218a0b6c3d5897d12f631b43394d6d87ba122429088f88ce71f14517806b00d201b49318a1b0f8e0a7c50f809b0a32151c3398a2b0aa62d4450b4d578b46030269cc6e31bb9159651d8393144e208c50982e700d601a403681850c262be44be898718da211c3e28a2f0f92432c507832306860e6472b90c4872728cc3d48987108e25ec5ec8bf1130630d44118a130aca0e4a339c2571ab64baa2b2c7a913062c04509835d141e0d643f58a1305ce0a3431c80b50f4e0b4c16681830cd228ac0cd8a0705fe49dc2a7c3431b250e4e51982570fe21c6439185511456106434481830336281c1728261228a0e6a161c15d2189095e2b28a2b0c5a28bc742825725f6457a12bc2c3143634e45138673142e0fcc12b8a370aca28ac3168a2f016a288c1c98a330a9e1ecc4be8c6b0c7a1b8c8b2454f84ae28dc6ab8a23072628cc16a8565145618c469c80b5011602240288943104234ec1e0817f06ce35b47ea8a0e8727095c51b82c3143634e45138673142e153c2b28a2b0c5a28bc3728d1f09ea251c5bb8c6b1cd6260c4b685ff0f660e4c3e282d51426343c51d43938726361a339ce850aca28ac0298d3905864bdc046808708d619cc231454f9d0a014c0368565145618b4317848b1a7202d43cf808d011201ac03485c10c3615fc2a78a229d0b3a142b28a2b0c5a34e4513866b04ae28dc6d08565145618b45178d39016a289c37186e51b3a28ca953c3f312953a1616182570abd3a0695385fe8acb34e45138257146e0b0c50d807d134e1ea44be898312f631ac5fb8cb916022f645df8565142e2e9468f83f308460834294852d0cce19b493980f104722d122b2c06d0cc634ac69c82c300a64bdc046808708ca15942314d3b90423292695c3db0871159612b8a370f52260c58086630f42159416a82cf059a060c0a290310d5e28cc6448e81147515962b28d2b1d0a282c69582c31a7202d437187e30686283c3ed82570f9234ec51d4e859a7202d437187e30646095c51b8e85183548ce10483969d0b34e45138257146e0b0c50d87a912fa2fdc31d8d0c9a5734e45138257146e1ea44c3884712fa31b45fb8c6b0cc61e8431e863f05a634e4513866b029a0b0c50d83ed07ea095c05a807d134e0d646958a0b1d0a281c35a88150df249443ed87e3074a284a742c08b010e0bb40e74d2b8586286c69c8a2700fa269c1da89a90a4e03cc14f4d2790121f7a2b2cd39144e095c51b82c314361ea44c18b0112f62f645df8987108e25f45fb8c6b0cc602d43d0807d00d6269c0c181450cd2069435781bd0386349c51982cd14761c9c1ac837314264944239863f0aca18f44d482bd1415159669c8a270586286c92887a100fa269c04d852b0a5a127c4d48a0b05720c8c8a9839688e71b8c3b587e306460e5a161c257146e34e451380b50f3e01ac034806d08e60f8c1ea85650a8e026c161863511f202ac86282e10f5625f46358c6d0c7a1b8c3f18ced86460a7a5a3c37d13970b4c0e182cc858728bc2b2847307aa0f8c12b8a371a72289c05a81851476272c5a38637027e05141618da50dc61b12161cd39144e095c51b808b010e28cc35a82c323cd2d1e4e58d39144e095c51b805308e64bb41f187a90d2a25f45198c6b1add272e12b8a370aca061451d80531a7211cc97683e3144e373c5db87e523ce28ca2b2cd3908e60f8c12b8a37144e1594335894b8f522d1c320456584ae28dc0298d3908e64bb42a98a2308b60f8c51380b50f3e0234045806b00d201b43d4897d12f631ac5f8863d0dc6159451d85eb0b964bd43e38a33143e272c3cb45659a7202d45138257146e18b4515847307c61ea44be8c6b0c7a1b8c3f183230fb619040a68987108e260c580805325da154c511845b0116021c6f2880b1466284c1738123209e0e743348261030634aa239cd39016a289c3cf808d010e01b42a585430aca18b43198ced08e610e4232447388e634e405a879f1296150a239cced00d201ac0368473143e34e45138257146e1e7c05a85430a9615943168a2b0f5225ec5ec89831602014431a863311f202ac0bf87a10116021c2a98a17084619b42a881830ba2074c16982cf14760dcc17f4ced9a72289c05a879f0a96150c2b2862d04ae33b42a986b31b9b1be46ce4ced80d201ac0368473143e34e405a879f0a96289c2a185650c6a18cc47c80ab218a095c51b82e10136)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a6429091e8a2cb3754780c39f1455386e50d80b91446048c43a8ca30e321f9c31c8ecb1e0228ac3918a330d56386c00b92b89e0302e451185cb04ae01ac034806d0d321a0434184190342154460a89351c3b17ec2c58e1d143d3aae5158f011d55328e05c8a23146e328c51587a9130a39ac43a87230e6a1ccc03e85cb030a45948c585ff0ac610ec591518b8172048c51151658f52261473580b91446048c86a515f8412083c1ce51538946127430050b18b9a42c275bc0f31685328e05c8a23146e21d43d48987108e2614735897d18d601f44d385cb194628cc395812305ce38242ff876d0ed20e740798fa5041618fa651ca37030a02e443a871919461a542b14ca3946e023404587971d6e1b8c3358da090eb02e451187e70c7201f40358069134e01b4651835906ba0d7c507828d22a628dc3d4898312f62c045ec88750b9617ac3e387c5143e02d42a88a2f0b0215fc06e848711f204bc6ad91db145521d6035806900da1f1c50f82d31c32060c6ad8874a2a7328c1ae8a0f06b218e414682570f4a0a343f3825700d601a4028806d0f8e1f1450f8a2f1c3207d419092c50afa1b7c5cb86f90ec637540d091458302052a723c3211c0f05041694dcf84ae01ac034806d0f8e1e9428c8a1e994702e45118e471456328c51b85cb0fe226644ce899f1daa3b9c43888971166388473588471792199c3348429084e060c50b80b91456288c7038a1b1e02155c5198dcf0d62278c5034e078172288c2e5807d00d601a44d3806d23ae2ec4862883f05b216544838e069fab0a148d34ca38172328c5114e478172288c7238a071baa28dc651c7a912f62fc46514e85827205ea723c6391d0a266462f908f146e267c423899b1d4602d4035806900da3f54507914506460d0c8628e4705ae406451951458fbe1f8c40c86e31bba28ca847c2e50f553f56034806b0fce0e241808387034e30dc7dec0b9227d3b2e05c828d050a44fc5074e858172328c5114e5f8de234c2723ce330e764b721cfc723146620641cf4e1d8f4a3866290851f11f136b60ec81d7027205fa6d3c6f90fb5355e49885fe9a47348c3f24d1b84722c1a659c5d11a2d2f5e3b186da973300d46ff4b8f84b2454a5b5c2cd1f7a0b42494c68d0f7d23ee28f87a491ab0bc476848618996423a339c521171d16660b782be8acb00d41718b6a894b095c2c087a5050e3b2a246c29311f10e4e05882be859313042658770817302246ab808d0592206c51b8809103e0e4c2e0861b147628cc12b806b00d201b402985d1143e159451387a912fa31ac68580b9143633f42a985190afe121c208854b1d32433a05cc2c91046284c40d8a3700da01ac034881f10120e4c51d85d1143e159405c86730112355c04685c10c36289c3d487c9141e0d0c86282db064614942b0843b091902e625282c9103628dc404881f072628ec034806b00da174450f8565144e1b8c3ea85250f5225f4635807d134e18fc0a68d8501711296164881b146e202440f8393147601a4035806d0ba2287c2b28a270dc63684164881b146e208c50980891aae0234404881f0726170430d85ef146628ec034806b00da174450f8565144e1b8c3ea859905ce10ec3d4897d18d6342c4c28c6713063a8c5fb807d134e0534252852d0a560fd41f68861140e0bb405cc0b92189129604d80a1094916662928560894b282c15f87a31b1e11d6243857e8593235451b884108ea0b2451d92df1d0911d66ab82c90fbe28ec23a8e8b141511d646a8a37144e02340448d570c3e0b2403680690bda1f7c191856714763a1437185c122be17bc5eb8b991436154c28c8a170f5e25f44c18c6b18da18fc5ec91250dc6269c335815702be1afc37c8837146623ec9718475053e24a450d807d134e026c04e854b10ae16641f184a4993f07dc3704b9991aa28dc3d78d570fbe0c8c74286e312fa31ac68f848d930a319c4be8c6d17ee01f44d380a11a4a14b4152807b07da26a40ae8d4f01da213401b80c28593355c3ef8d57011a022430f88d5146e3a14371915f173212344208a270b821ebc4be897b18d62f642a884191b5a095c035805100b21d344ed8ded06fa068416382c903363f5c0bd918b057912365cc8e85064601a4035806d1aae346c46a8a370dc60234044861f0b82095c02987090dfe28cc2468cb31082369c509834d218a327c7f28373134a356c9744da784ae1ecc4c1897b130e3a8c5ec88470aa2355420c8261140e2bfe3488afe99673a143848a33173223546ab808d0112187c659915e9aab391c1cb4cb3946e286c19185c104ae02340438561196621043478a0b069a284c3d7897d12f6261c5fb8bd9108e154420c84650d0a0f8c0cd8e5f0a59313e130839c97333a14034806b00da355c68d8a1f1732289c37f8d549733235451b8a2b1aae0234044861f0b82457c5cc8553142e21047534b999436235451b86391aae0234044861f1d0a1b8c2e0915f04ae021c2b088410f5e25f44bd8b9918d62f64505863d0c7e15441f1814d0cd610646f2828508ca1ad43d282ed22dd235674286e3011a02246ab861f0b82457c2aa8559142e313c68d87df11aa28ac68b891f160238646d38a269c33108c74786ff1466393451748d58646285c12b88d51c32289c34682a70f7d386650d86e304ae18e41f9863d128e38646038dd5050a) (ReplayFast.packedGroup 6 0x2fa6519863900a60f8c20a8cff1ade0f4c7188a2e8cef19e433b8e368fcb21d451b89a50f36285c0448a3b0c72023404387e517d21d0c3a68a331a1628ba43ac79b142e21d45058699011228ec69dc2ef1a2720143df48759a2628dc6ea8089147621d43a682570f36285c6898a370d321a0420c89a514360b740ae80a1054222bc5ec8f010aa1344e0448a3b10ea1d344d28a1b0f36285c31c87a705c22fa434e8a0702ba1eb44be8c6d1c512fa605c8257011a021c0298681085e157c20a846a90eb269450d80a10f36285c0448a3b011a021c5178875146e0b845f48a070d3a2edc5198d0b8f5a1b944be8c6b0c7a342c69d48758c72023404380530d32344c43a846a97d30b743cd8be9142d26963cd8a170c7202d40448a3b00d601a40368de3146e26945178d231d9606840cd8a071dee43145f4cbe902ba022451d808d0116398431f8a330dc61d0c34a87969def18e412b8e8d1af223e2746c51b07fa3cea4d2c79b142e18e405a804f134a005428d83fd1ede429c2a549a5811228ec3a6879b142e095c0368053134a2dfc28c851d091223e437081411a45378e3cd8a17011228ec4b2c6990aae20143de479b9d1a1e6c5198965146e378c5098ef71bab37545034f3b8a863df42a54ef78172288c09184f500fa269c171803504c224940db889b186a225c6338bc711a225bc061904b0892279c8a087790eee03bc1f8820f047646926f1c965146e35ee0448ef692cb02e4511879b146613d40448a3b12ca284c4a1880b0f66260c7518d7b15e61dc26bdc0891476202c3728a2f06e601624b2c089147602e4511879b146613d431c80b502460b9c3d98985130e39ac42385ff0b82259437186e5145e1d34401835922b1259605c8a230f3628cc27a812305ce1ecc4c28e6b0bfe17040448a3b13063a8c3b8871910060d643bc82591df2281c3008987108e32e431c825700a2014c0cd86890832458493989650e2d2f2e6b3863e8f371e6c044880714751e6e0448a3b1af628dc3a18257011a022c3cd8697140e0ba45e5868917d2022c046808914761d0c3cd8697140e1e6437180b9034218fc31e8d1f02ba0f8c50d8a0b050a422428c851d0a363cec3fd4bcb806a0ba474684191bc6111c65c8bca9bc710641f98de31435422631c80b52112150a6f1c2570f5e260c4bd8c3517b206d475b815d1bc542265bf866a9d6f02e48448a229d5704c431f4739a5161ce24b2c77914761afc33180b9144601f44d3812304be17fc30085c10592200c39c835912ca3adc1cc4e8d8172288c7558a170c7202d40448a3b00a63a3451b8e591baa284c503812305c600d48c587190e861d345198a2f09ea09843bb896f1daa21c444b916b018606e450d809b0cd6386a8c5ceab142e3a3451b8dd5140e022451d8e59142602e4511818304ae1a0c3498a33124a3c062e08dd29d1b3aac50b81830c7202d40448a3b0172288c12b806b00d2013c0368ecb1e02462c50991e90f460a144d28291218a02bc84391a7143622d42a3854b16ee3a341e78688a3d3022451d918b14260dcc5b351a782ba022451d829d0646202c3ef518b9e02022451d8ecb0172288c0c18639016a048c3d9897d130e31b4423918b05a60d641cc839b0646098451988070fbd462e035806900da0a1414690c513de283a780c08914763b2c0c186390116021c035806900a2269c0368a071e020a144d2828d051e43141e28a0f02fe073c1788a13064a1eb44be898718da211c95b4f01940e060c0448a3b1e02284c8b2c37319e13c06036806b00d2281c78090c5011228ec76581830f66261c42382d3219b02e4511835906fa3f7c5074f018306302a765c2d505d20b9c1708a071426282c1b982851da13aae0c18d239d5628dc69180b91446095c0448a3b073e28cc7558a370f5a25f44c38c6b108e38dc21789a505a60d641be8373141e284c7ef81230736282c1308c0b140d38de12b808914760e7c519808d010e1a243a68a2f1a1638dc6b74eab84ae022451d839f146602e45118e591baa1a645098a070d061a1413087190e9a10bc51789a50dca1dcc4bb88471ce734dc8a04d3b87c611aa663c6e50ee530fe3728da0873f1d0c663408980da01ac0348d3b218a02e43f38089219a283c5038c3f12fa31ac1cf8a130c7238e437180b51c670cf43f140898f92283c1cf8a13067a02226e7c4ed0e52470a044c08b01120bc41b383b89b0b128492f4c3f987e3f2269dc39f1426022c044834d1ce630fc51b8d3b073e284c1a68639016a373c3718ca5074e363c6c24dcf873e284c1a68639016a1f8a6c7c14d1b4134ee1cf8a13069a18e405a87e3073e284c31c80b500a2014c69d87171c66363c6e74e33850a3dba70dc54d0a8e146c2084e0d802a02ba651ce230fe130fe1cf8a1305e60e7c509881d011602241e1833d1c1921d623483cf08290e7e70d839f142e328c43a8719011a022c0438dd505ea28ac391842314661ab46a5879703ae05343718183187e18fa70dcca3073e285c05c8a230b9621d438c8a07124a28cc7198f00924b00d4171812304c213d42ff8935126e225c4778ea30372412c31d8d86873f328c43a87190fce0e7c7558dd51d96095c34c892523d10e7e05c8a230b9621d465187190fce095c035806900da286c8b28ecb1c360bbc862883f0b16287c1cf8a2b0f4a)) (q (ReplayFast.packedGroup 6 0x1a4028806d105e43140bc82df1fb6005c09c897d130610d46368ea30f8a28ec34487192022284c4058fa0905f02e45118089144e01ac034806d02de3df437486e7105e260c4c28ea31cd61f1451d904f0b863b2c50f504f8172288c27a807d134e389c87585891a62255c50990110e421c7c418500b817a02245138691140e1a2c51982570cbe1b8c7e48a2f1dee282c7becf7d201625ba7bec0b9144613d43b88ef9205a1c645098a3b12ae202c18887fa9def02e451184f505be3f6c8e189830e321c747518a3b1df2498450940bd8112289c12b8a2b1dee28cc7be80bd17523ba4517865f1f93022437f8a26817b02e451184f5084625ec47580bd0f653df605c8a231dee1e9c21d86bb1456022451381750f5225ec7be8fc91476172c5a84fc980da01ac03490c505b6250c5094f7d94563bdc036806b00d2022451387a708761aec0ba90c50f5225f463681c9037a05347468a3b1e76283c6a18d0f14253cee146837d05953bde71b8089144e1a8c5158d211d1a28ec77b88071b4a36a41888ded0ffd3c061918c1a9def28ac05c8a230112289c3518e371a42095c035806900da197c0b78ecb143e3b5e2e18ea69d97095c70c8de09d1b02e451185cb1d4d3a1e00980ae9c6f02243848a269c630a1468480132571379600a80de9bc70224513825700d6014437f86db2196197c09d833d03ed3756036806b00d243144a2897c9a53202c19e8d289b23170c44c4cf98112289c04580870d2233e26acc089144e1a9c04580871ab135f622285f11a2d35ee17682b89aef02e47054b038112289c348825700da147447c84351605123614a848c9ab305d46ac4d238ac60612685c20b040e06ca60ec1831839269634687c29327281c7518ef890eb04ec0bd479b86861f8a19ad24d066919de63b84628cd707d436d443f97ee14a205ac193059502260448a3b0c7202d4335843f16ee260c4a488470172288c3d48a370fb61f7c191879b1af6284c091839906b21ff433b887514661dec420c2ef0f7d19de3358089147610fc5bb89830f5228dc4a48639016a1f6c3ef879b064622e4035806900da431414e815d140e19ac04489a5147519ae21f8b771306022451d88051f9102961cc839d045e029221fc841087e28cc33b8a2b011228ec31c80b9144601ac034806d016a379440387db0dc619ac50b863d07c63cec28c8a1f0bca170c3fd87191cf919ae31c80b5011228ec6f28e8d100e1f6c371808d010e01b431f863d0cd60f8c21c8462908318e405a80b91446286c21f8a33011228ec40386771456264c51b88410f5e26146338983160237945178d8d011a021c6918a171a1618fc31e866b07c60fb423584630d5e1064503866d1c72271c0a881ad141635f406189571aed342e0448d0b1475348e50d843f1466022451d8d1f1a171b8c6d24993811228ec6f28993246e1b8c78186ab1dae18f25f4c72510be1de221fc089147618e405a843f146e20143ed88750dc6022451d806b00d201b48628e390c7e281c4d2c14d05ea022c04387bf0f8236440e74875811228ec31c80b5100a1f6c3b38089147619dc31c828505de31d43df8bb11b221adc95c85570fcb004c685479b900a0b543df87c11cb2284c16c82e31416281c6c88bb0887f022451d8e870172288c33b8a2b0f52261c42389831602022451d8639016a1e6c3f289571426048c43a86690cce060c21f86e30fc60c8c1ce839904c20d645038285255910fe31f843f0c79255e4058ca490eb1e6c05c8a230f52261c423897b17b218e405a8123209e18fc31e843f1d6e424a21fc0b9087e288a3f2c0b914461ea44c38847011228ec31c80b500d601a403690c50fca21d437187db1016284c091904e90eb01b40358069218a1f9438c879b0172288c33b8a2b0f5225ec5ec8983160218e405a863f0c7a21d43368957087e284a4abc08924c228ea43ac3e30cee28ac31c80b504ae013c3328eb70a9602bc04887a48fcb1e6c29280b9144619dc51587a913062c0475189a70cd2199c82287e50c7a1dc475583c709ea001600283f68fcb19dc51587a913062c043338669130e211c4be8c6d011228ec31c80b500fa269c37187e30fb60c8c40592b114264abc8ed479b8172288c33b8a2b0f52260c751879b0e32411458086670cd2286c4c38847130a39ac0448a3b0c7202d403e89a70fca1b8c37887db0fc6202c1918a1302463a04957839d234a1dbc2cb86008fcb19dc51580b90f52260c58086670832286c3d3808d010e347c31e8875142d1e6e50d80b90f4e0234043879b0fca282c4d289570f4e18e405a87670cee095c046808700d6014437186e50fc628bc1a186db0db207dc67f8013051204ec2328d0905da1ad24d2c0b9144619dc3d4898319721e9c31c80b50ece095c045808700d6014450b86b322d6347c5d284f507e628bc371814d20961b6c3f18a0706863f5c0e947e594361ea44be8bf701421f9483c8a168fcb02e43cd87a7011a021c3f289578c7a21d61f18dd48fcb02e43d3863904ae023404386e30dca28bc36c8cff1ba91e6e33b87a912f62f6431c80b5083202e4511806b00d201b421c855107b20f5c4ab46778f36285c4d28875146e1f9434e8695140e0ba43d6897d18d619dc6918be91bc5348e3cd8a170fca19ec6914de3817202340438dd58abe118a685c1391a11) (q (ReplayFast.packedGroup 6 0x211c4a1882f0eca45c432f49438dc63f2471a8772905f129451b87b3130e211c0448a2700a6285c34786a9140e1a845198261050a01ac0b781a5017239cc5114765850a02e451182bf08370c8c4f340bd894a28dc50d80b914461ebc4c28e6b12f62f644c18ea312fa2fdc1428089144e014c50b8257011a021c036882f0eca0bb42af8a070246106c2358469017a28ec1f18419239a05bc5db85290aa2196c51985f11df520be0448a2704ae1624060852907c61e9432e816f1c311d9651b8a1b0172288c3d789851cd6014c50b8089144e0234043855f091a048c23580bd0ab70f8c6f644a5850a02245138053142e02e451189111d5a35641778a1b140e048c24680bd127a211c7478a3304c249048a0448d802605bc68440bd8172288c12b806b00d201b42528e1c80a7014c71b80bd07c602245138e8f146e123451d8da50b12456c74e8a1a891b022451380531d1e38dc21d848d0ab63a2c3f1455b946e02e48ad8942891b022451380531d1e28dc3b28a1300d601a403690c505b6348c0448a2700a638dc12b865b029a1d945098089144e014c7478a3705b61ea44be8c6d017238dc05e843b030a156c29d8dc50539014e0448a27017a014c202882f091a1d9421d80b904ae0144027915b0fc61f6c4168c250d1a196c6eb87a51d3204f41ab829511f13096519882f147628ac39180bd0172288c27a83e31607108c2228b1b11d520e614987a480a702f4029843b081e0f441e980150172288c50d882f147612343b28a3309ea0f8c12b806b00d201b441c8a1f16061e94034804f1ba23092581c0b90fc61f74488882c9287156c0c248398b8e162c804482f891a20bc41c8a36905f02e45118a33091a20bc5178943145613d405e83e30f52264e4c18cb92241250e05e843b04ae01ac028806d00a61d3458286d90db6103c24485191aba2dfa417c48d107228dc4178d770fc520be519848d107228dc41786e70dd202e45118089144e1d9450984f5017a0f8c12b806b00d201b419189431456264c5038691237a431466089831972066c7a48444932702e4511807d134e098417287b31306261c751884720220e74390871f1ad1250e05c8a2309ea02f41f18fca907324446b8482f8172288c51984f5107220bc5154839946602f421d80531072103c1e780b914461d9450984f50112289c4a187a90d22264c4c1483994660224513806b00d201b46b686911606281c77b90c4891b28cc05e8089144e1b8c7e48651145e123451b88391adb022451380bd080a10ec036843512852c0e0448a27017a101421d82571efa3a645818a06928702e451184f504ae2fb43d48a2b13061a047518eb2907328dc05c8a231f9228bc0448a27017a194427a843b1ada2fb4515448d891a20144a1448d922201440448a27017a1944519876504ae013c4a187bd0f7e1f7c41c84050a621e9474c848d06ad20e605e806d1f9225fc0448a270ca202e4511876507c610ec12b806b00d2014402780531436103c15383d306ae1e9418683050b0a1ffc50f85c10b16482a3b2c83912861d944888a0a9abb051c47c829503ed282e40e87da92873f246d748399cb21d9220ec41d16791d963b28943146d1d9651b8a3b1aba28ec3b28a0b1d1a28cc1a688389d1b28dc05c8a230eca282c27a87a9130a39ac7468089144e0d3486592dc9d1b02e45118589135d1d9651b8297128628ec6ae876514663a343d447658112289c05c808d011601ac03688210f321e74351868b227e1d94507833d17893a3605c8a23017a0f8c4c18cb909ea112c4c28e6b128628ec2e580bb0bfd357605c8a230dc638dc7e48a33145e13d43d4871d2079250e0448a270172288c05e83e304ae250c6f68bd31c6e19446ae8a330e3213d43d989831972111420c8fc9145e1c6c3408a2a9bdb16248ad87af1d36286a6bbd15b1436162474f80bc9abb02e451186e31c6e28cc27a91c29a471a2c7468a2a855b00d417181b8817b02f421d8089144e02e412b8d23145619647e48a2f1aee35744028ffb04ae02245138911100a1f7c32e8dd70a961e9404882ad232d35de05c8a2304ae022451380bd0cb238dc51984f51a4628ac21d8d6d04ae0224513915b0cba35dc6ebc25700da147428d843511f204e43424d6d8172288c71b8a33146e1b8c12b806b00d201b42ad87a90836260c4bd8a3b1d462f643b887190d02106421a855107b20f5c2e085c30ff6441c50f4d23817a022451380b91446095c32c86e31c6e3f245198a2f18f313d4417c71b18f102f60448a2704ae02f451b89110d3e1a9c3468a33140e28ac211882f1a46197c0b784a50aa2108c05c8f291445129605c8a2300d601a403685c10b86287c70c84a49a4702e45118a3309ea1b8c7e48a2f1dd22ecc7108a1312de3be2417c0bd146e0224513869f14661a9c503868d145620bc51d891104ae01ac0368d230cbe3f243af88050ffa37b43ef4d238112289c34f8a330d4e1a34515842304ae194c4f28d2317523ba45178dd70db5348e05c8a230112289c3468a2b08461a7c51986a7140e13d4777482f884602e451184f50e463bc205ec0b90876022451387a7017a1a443458a332016194c4178a2f1ada348c51d4d6d8112289c12b806b00a201b4029874d0db61b644f2813b03ee0a1c6b68bc0905f053450380b9144613d421d825700d6) (ReplayFast.packedGroup 6 0x13c23f80610b4a033c2c04e998eb2200a747c0ff024d3a361f984449d171a3c3414e7381aa0c7a72cc1170226160271bc2e714b138d616a82ce9c3b13b43b84e19870a0e0c8624e1389e20fc42224dfd8abe11826fbc7490ff537d6357879c9bdb09ac3cc4de386ee0dd486241cb809e072c01c4dd79dce14a26eac4dd0bd537460d186829b8b058459e88869b5f088418c4d7785e60b2a6b8c487086935b61f989149abf08b48ed4d5d8956122a6acca7902ba28fa6a5c5870afe03f406f4d2987e637f2691ca69231a2992690c4cf094e144a687c197059533e617a832102820692665c1db0dc131461c18c2498731d4c3fd4c258eaa1ff260fc42307e613d48878d169807093c3af4bb788ce11a42578414976705747da4b21849a014e0278052963300bc1694a3b85ba421a51bc6e5237128ce1728df6945f1bb4381475d809e03e4030475b8eb601e43ae4a2b85ae488240ac021102926a601089a88def1bdc7994a2793a240aa511c2d7202d286e3858e12942f13847c74a0f8c623e52503c6352549269e3a689da92870bc490c43c9879246c2488c28d1631095e3148fe4830b09147eb40c18c9a357a05ec1471e0d02e609d8c02811b18b48d1408b809e003c0068011124d0226027800f001a00444c44087999601b6027800d0022003c4fe406b94a6066c5714069809e3142029c00f1f25014674d87b2809f014451d80b91446022c0448a2700a6285c02786a5146e1a84519868f14561aa4503826100da01ac03480bd218a0e247d987ab13063a8c4a18987108e279c8668323064a283c6fa87e280fb05e432f40518112289c0298a17009e1a9451b86a10d1e1aa4036806b0fce0612027c08b00da01ac03480bd218a0b6403e8a3b00a6285c05c8a23011a021c0288bd90b96013c78f855080fb030451b8805164101460448a2700a6285c0608a371d5a286c036806b00d202f4862807d115e38a2027c0b91446022c0448a27018228dc036806b00d202f48628053142e3ab450d89110712095c028804f164220143dc8a3b1efe172c3e2883f145e162c7e490cb143e196c1ab8b9b1782269c1674b218172288c0458089144e030451b8e8f146601b40358069017a43140298a171d5a286c050891100fa1efc3ef82f50646281c1528a1384c244ba060c07d011601b40358069017a43140298a170112289c12b80c11436437420c8cc112fa25ec6368bd91a863adc76e49a782723862060c08b00da01ac03480bd218a01f40608fd9053903064d387a701160e24036806b00d202f48628089144e095c1928a0f051a1e94060816902720bfc8ea40c1811601b40358069017a43141928a0f051a095c3d283230112289c028804f1c3203046f990cb03f1269e036806b00d202f4862807d134e38a203ec14d00fa269e036806b00d202f48628089144e014c50b82570cba102c50d83e3183e22da03ec089144e014c50b8257029a19742058a1b0cb63f245178e3714660f8c371807d142628da03ec06d00d601a405e90c50116414c05c8a23029a01f44d38d4b140e028480b920712da418c77c87211f49284e036806b00d202f48628089144e014c50b8257029a19742058a1b0f5a25f45fb83e30a5a0a6c12b8089144e053432e806d00d601a405e90c500a6285c2059263143523e643b891686230cf43ef408b8112289c0298a17011628dc3528be11425022e036806b00d202f486282e114260c445038089144e014c50b86a911f228cc045808719f20bc45158d0f03ae1ecc51d818313061c8c61c49fb87c61982417c14d18350c46188806d00d601a405e90c505be069c5098053142e0224513825711f228cc4178a0f13f6202c590840b22b619743ef8ba7829a3c02590c06d00d601a405e90c505be069c4fd880b14361ecc4be8c6d22ee02f42c48dd493f702f47de48f9811a022c71b88210f3920be5098d2914760cf4188806d00d601a405e90c505be1eac4be8bf7105e4b740448a2700a6285c12b8fc921961964861858925e520be3b38a3b0622069c05e8089144e095c035806d0ec61f145178fc921e10c46036806b034e014c50b8089144e1a843478311147606163b18089144e014c50b80bd04ae1f140c28a2f08b63f244fd43118622284a3b2c4270ccd0c461b98089144e014c50b868f0d4201ac0368e6d10160c443ed87fd1f921d7a252c40b0a9502f62528a37017a348405e82d500a6285c0448a270116021c0ba86a903b1129605e8d59140e0b8c5d98a12817b02f45098bb30949156e0d28bb0894b02f4509855b094a0bac68744a5946e02245138053142e1a3c350806b00da28ec3b18765094a1f14517915b1bc512962528a3a8ecb014c50b8a3b08b62c822adca3700a6285c0448a270172156c51d81850eca102c2af47658112289c12b87650cb1156e51b80bd1426014c50b80b9011a021c2ad846b12ae456c2af455b817a284c2ad8956894b28dc05c855f030902f614284a5017a02245138053142e102c05c8a23146e095c8ad882f0cb21aa435087b3140e28cc4c382610246211c5d3482f8112289c0298a170816095c71b8a330f4a35e428d88f902de1974354868f0f66281c515898304c23a8c4a147659f924b7205ec4a5146e286c0448a2700a6285c12b80bd0d521a8434787b3140e28cc515897d1306261c1308bf71d46)))) (q (q (ReplayFast.packedGroup 6 0x4952853c757214d4cd60918ad2a6672c843424aff8c4a2bfa998c6910d094cbe0cd82f1059d4cb660987e081ff03fc094518f8fb64a2c8c7532b801a00444b35097823a425a5eac37100d22f52994c88b10ad4c9e2438f949da30a141768ed0a64b04040935323850a0bb498553218652444298fc5891b254c76418884b006d47d68fa89e284ff075c0ea821b04fd4c6e3a988029a1f0a141768d0ea63301842068542a62f016c0bd531583460e0c1654e9b8bb23a6a989c4b9103a4c4c1df810300c2086418e83191e12043414a85a301c14c4e25c821f00c203f4606831b047a0a4c13e86f903f14c4617e83bb077a09cc0818060a61f1b7436c814903ed459e9299166a61b1cb473e530b83360b3a1a5c7910f0a089a1a4c34b06920182983d3070b014c2628c8cfd260f15fc06a847f00c14c16173928582464a12981c79f0dc227a40c253018a3e148449352ff872e31cc14e52fd85ea00e279bc3451e6d349e2d98d26a5f71ac42ab82f50f854be6176828522a94bd61738a90a367188c8d98618a5e71f343e58a74a5e347540c9802ea5d733ec94592dca5d3155c3558f02a5bf0c8c1928b8b14f54b763ee87db0b763f3a96bc58b07e6401c6ec52d582960ae495bc21703f54ab61c18e98a54b1a6496552a182d2197294fc81d1f994a6e0b382b8a5271f7c3ed928b8e1e3f3a7f7c6831fde1a1293dc03908c507c60f8800ea4e716cc4d5526984321f72930c7a302d60d4c15f525f828207ec03c8f9724bb1a24341868f086949163ac87fca46f06840c986baa37b48dc1a98355237948de3d182bf067614dc61887e2a4670c7c08980e086771e8c05682be86730cec19c8060a44f1a3c04352218f3e197c206853524331f8c903c34723d30d1403051cd8fbe1f6c1a38c30a37b1e7c0308f9998623e628dcc3451c0946c640390dca1e3207c87851a78f3e1d5c40184dd0d11468e1079232a31b082c949518b81c201840899177868a07a418c51718ffa1ffc12484e10019458639f87410019456e8ad86330c6a24228adc6d90dbe092439f8fbc809f013c96a5159809e49a28aac04f253544f602792a0a21f013c91350f1809e497286ec04f2489436e027929e9183013c4604007809e001a81cc04f20714036027900c9f9f013c7e74c31809e30c2380c04f0e013ac60278eb09f9b013c7e650cd809e4552658c04f19613efe0278fbe9d43013c7504fa7809e3e9a57ec04f15f93e6e0278f9a99ab013c66a4f91809e3e427c4c04f1f113dee0278f7a9eef013c7bb4f73809e3dca7b2c04f1ec93b7e0278ede801f013c007400d809e0032008c04f002138160278e04994f013c6534e1f809e387a672c04f19c93b0e0278ec29cb7013c72d490f809e243a67dc04f19f5339e0278ce6992f013c64b4c29809e30a266cc04f19b1265e027899699d3013c6744c13809e304a66dc04f19b52d860278b60972b013c5ca4493809e124a5d0c04f174100e602780388077013c01d4b25809e2c92030c04f00c12d660278b58962b013c58a4b5f809e2d7a5b2c31f0632044c5b250c3853a0a8432080ef0942215a85cc15f0c7e083c14e50b78d2a1d14853c4310d0d424e0278053001a004400780310d0d422637c86dc8b57013c2d585a700c1421e314862b12e541e60278fcf0fba418e11182bea09f013c00890b69693013c2ef85e1169140ae5118b42a02f1ff4805cb2105a540260278175237a197425b929a8683013c1a04fe5844a088c1604fd9809e1a6493d4fd7809e2c5436d4fc9809e147c0308b6108f615fa7e2c04f068e0d14184806116c211fc2c14fbd809e004485c4fa586fe0c6412488029e7b045c79e44e9884213a42244f7f8a8e152c2a984109ddf013c2d885b500c1388e3f88e230cd1328e3918ca3191126de2d385848377013c7788f7f0dfe1f6458a870701fa041c0dd82871dde0c7c15f81f5136d3e4e56287c715e13e3e2e18e089b93013c0068011137506ee0278ef11dee3dfc58a85bd1f1e013c6e48ef11dee3ec45418f7f162a16e40dd807900ea1d5496b41bb809e37247788f7f162a3bdc7d88a830dfe29e408387070fb21b8c0dd87fd0ff6045c78384d91f1a273c15f8d8f150106ee0278dc91de23dfc58a8ef71f622a0c08387d90ea61d347838385050a0b4c15f82bb037606927bfc04f1b923bc477b87dd06a63f3c1a184ab1f622a0c7bf8f931f2a1e8431987ff0ffa24042708755001a3adc7d0c2b105993e5636f86d9049207da7c9c04f0fba3bc477b83531c0a3e3e7078f749eff013c6e487dd06863bc477b8fb115060d4c7e784ab1e52093c7bec7531e930e147834f3384be44f2783c04f001e003400889009b93013c7788ef70b120c047e087cf1e0e0d341a98fcf0fb22a2467284ab15763ccc5628dc91f8a3ca636c8f290db937267e08dc90ffd3cce0278ef11dee3f043e78f0706a61f647e784ab186e013c1808f330dbe1b641248f1f0ea60e140074f33809e0c0431a863311fe3c7c36e824f0ea60e140064f298c6a3c7e12381f69e0f013c3e78ef11dee3ac43ee8107178a2af43718285057e0aec0a682ef1b422b1277bc04f0b5a16bc7e78eb09de3013c91387da9ddf013c1a18eb10fbe041c15d4edd809e20747cd4ecb92a622042e58d169d6f1e843cf90da9d67135c1eb84889d5b005c24181f89d37) (ReplayFast.packedGroup 6 0x50362ef940b8afe502628f852100e527fe008800d13fe10521d1c3a30c45501e4108798a80b33fc47893f50afe4fe4a00540395e232fc9fd5401a1c24ffe3e493fd8f8a29f2870d0e115054fee56e8aeb1ade2bba9fcc7f70fb54f6e04793daa7ef03dc09353f58a3e148403853f380ea4f9603c85eaa78f11642578416a1fb11441e7841291e34f1c47890fd27e24de29e3c8f121fa4fc4007824700d24f1c315865527c94fc608b811319f94fbe1308a8ca7db10d450753c7a78e18d49f153c780ea43f428c801700264da406f93db00ba4f6420850fd91e2005c87e93c70c5619549f093ed001e036c08b858312fe11fc0fa840f0db61a3c3508762a7db0a4c12593eb83de052a9f0c37f0702003a9e3d0fd11e233fc9e3811726f14f7e3cf938ea78f160c06d937986f2003a87ec01700264de43cf8649082a33fc02e90fd0afd4de647893df08b2116c9f086550d4a1a849e3897f27c6003c9bc93e3001e4ef41b893e9905a1f6a9f3ca8124c629ca9f1c24f048e1b6a9e3d3c727c6045c0078069048e4f96147814aa7c7160c067800f00d2091c0a587a30afd4f8647893df08a2116c00b841519fe4f7402e93c700be004c00780df049e160c9de8a0f0bd64f843588181103631d29f0c7e30fb6207c41186b502ce36da9efc0170826103c315865500ba12a49e3d3c727bb045c0898582a78f004c007806901be091c2c287a302954ef61c28383001d23c647893bd278e116c03b8519002647842a393db81f2037a9e3d3bd27b614649e353db80ee23c49de80170026104402e80df23c1322e5728c8b15514f6622d85469f9713d47e553d79dd229f29eaca6514ce3ba452d53c78c564f0614787a4a77b23c403c8077002e4ef43158655278211dc2429117081e1a3c35486a1278e4f341c353c793564f1a9e9ca8127a31f345744027804e1ea29e3c3590fc63f3c5e9828f256e052c0c193d1156a2adc9e3914aa7a34f149e3914b15022a5456893cfa10229aa9e3c983130e2c0442393c7167e2a445338a4f1fee29f29e3cacb14f62a3c7ef8a64a78b29fc5498a6921022b3a584cb090a594f0e55a8d0d14d14f06478807900ee4f041c38a0b11e24ef403b807927820e1c32a862b27864f1c27086d9278a10249e6cc130fc54f2e1a493c985d60ae29e2c28f002e103c91b93c4a78f01dc00993bf0b054f160a5805f03f54f0e03b88f100f24f0466d8386a78323c403b801327724efe06f80fb0fc54ef6478807900ee33fc0098017082a017406f93b9070e4eee3f183a50fb54ee62ef8582a73b1edc1674d9f95ae2b5454f84231b3d4e16533938182ba293a478d39d11e14dfe75a8acca50b2b5c3968ad491e323c400b92850d561a7c209528591e2005c1ac93810d421a8c20784a9140e4e149bf85d50f36336c3f18323250a4ed48a593b6a50b2bc454b8ad31f664a129c2c6a10bbe1d249c2538191e2005c1f18cff0826281c357938126fe17543f1835906460d9c3cd93b1276a1ea49dbc7c515d14ed64c388470f8a031c5488f5b14cd4ec69d88a6ca703177c3a49380a7672b8c52693af15a94ec65788a5515ba4ebe0ae894a91e34e7447853ad85f64a6a9d0c2fb05714e5e2e58aca946f2bbc2e58ace91e34e5c1be8293002e0d6451b862b0d4a1954346840f274212a42e08a070fc60c1c0a5818327524eb471187230fe2266471088f10cde108c55153ad95ca4eae3e28adea7532bbc5708ae720524e8e3968e7aa0532b842118aa49c472aa45778aeb21222b9251bd39706fa0a4c00b835907c6105467f841300be12bc503845b08ba114434c86b10eb64e8c2e0938f0f3e3d8c3cd87e303020c8c183814b030640a47118a37274f1f1456b4a3799462a3c5268a3715bd388e5708ae70e5a388a814c41315de295456e902914da28ac54b53a5a46e052a9d1ca070eb6138a9d0c6550c560df41498017081e4e142548a070b061d6c18a867902954e7e2e58ad0a73b4df48f0539b8c621e929cccae90f8a2bc29cbc37d26fe4e562ea93938fc61f6c19e882ca723172c564538fa6fa16129c6c63110714e2e55c93898f8a2aca9bfd37f270f4df42c153858caa18ac1498017081e12a4257858309c60c5421b93838cf6052a9c0c57f0a32105420984af08a2138a9bfc47724314df618487e2a6f70d1c03053798bb2043c30d537788ae4dd6257840e93af275c391871d011a249a9b9c287219d4dc6931898a9dbf018423f8ede9ce70d04739517d852a0c8223ac51f08e9265e411917d132d4dbe0c487318e6219a2995c00f26554db61f9843ea6d70d4c38887dca5470a1c95150298dc62b7467f84150db212bc57584690dca40a29b4c51923c225fc2c253678a964d9604d90baa6c716a428c8fa70fb61bfc61880fb020a47842c2897f0a954cc6312819526614d86312869102d22e7a9afc2e504c24d72462c8c506c94d768e08d86a6b71a2434386250d794d6631286910d0540661729018a6af33fc2325355900e4baa913c625244d4d4e148828f05554d4673086e5236d4d3e08a828d06423cf410b81f8a69b0a3c037534b81b6022a9a4c33107394d1e5e987df06a230c29a2c24505a54d0e3a58024a683065c169533f87060e14008533d8a923c84057533b832e0b42302c6090c094ce634e842f161918163028542a14f1a7485353378bb6)) (q (ReplayFast.packedGroup 6 0xe8c71a8ce119c61a8482485a3289d52369f181ed29171b6c36f84850ec5522674e938aa89f513c67054819d3a262a18ac3150b0d513e1b3882d22332d841a28fa6a0930df471ac3a3096a513c324865522324f8c71a94892902445c2a085ab0a324f8c82487a51eae41ec14889c2a913005ca2d8a17022e0042a40c3a32912167ca405489874638d42c483e3290f51a474e9438a90b15b436c84e10ec5520671a9119289e0e8c2d49480960713d45815483805a073aa40c655096a0f8c67186a90d4251fe2c4947ba8da4f2c4168ef69c6b4464a2786490caa0e8c25a947b28b638d42d49116a8f715b43fc86d89c6b4464a278649074612d42c483e328b638d42d2859f00c2338c354947b0a4215c436f81eb28fb262c74e8972a8f74f8ca3d546385720b0414580b09c6b0e8c88c945b289e192471a851928fa4f8c1ac838506e61e94a2e8291221638648278f0728c646aaa3ec3a32232516c71a944f0a3219246f0545b8a3e516a71ad119289e19249f183a30b120f8c67186a928fa1e8c29085710db21d4c1c293bd1642413c71a8051131551f69f1858907c651ee1c283730f4a5174147829122163ef4827898b05ca0142a2dc015090e516aa3cc81d19b151de54c8aad1c4e2ad2a2bcad3157229b441f8a96a2334464a0053718b4a018288cd3712232515a9b8c3a30b52515c1d1944f0caa192425a911726e25002a2fc007279620b29b8c1170ad61fdc2ef87a51f4e001c191829107064ef470c9371209d515e1d19457002a147ca2f547585de38c2a39c7c515712fee55b8a5314d6028416e8bfaa8e3041c08482bea8df0bb46c05457874616a4a2b53d5a7aa29a2a2bd44f0caa19241d18ce30d521a84a2b9400a8db50e489f946b9d3a29ca9e5c285279551a653994678f922ae2a32c7c92655515e25a911728ad51664058cd8a8af168c2d78b610b120f8c1b9838328ae1484058835928b22adc5408ad112e62a5493093cea8b33a7455a8aad148a2a1c8fac2e723e9515ea2c945d0f49513ea2b83a3289e15b49be81170b5212d467092f7002e285c008544f874616a4a275031a0620b3a7abc1eb001e18d47ab5049a1ce044c824806ea8c70c94982546183361a22a2bc3a30b52515aa2fc3d128b55176147829100e55166a2c897f001a516e7198586a8b301dc089897f0b0d515e1d18cff19c2005428f8e330b0e4464a005455955e3a7456d5453928e2ddc60389830f5251462948ab6a89f33fc67080151c66147c2c351198bbe4cfa719c0fd0226037a1d1ce3307464464324944da1960d141a3830700c212a436f53f186820afa88cc3a327e214643f18345068e0c2488c8060a7e30e8c7198cff27be1b7c18387e291e31b6436e879f062a16121d1ce33074619249f188f127e21034a2693e319fa3d649df48f19c660e8c32493e311e2513c08b8a1700224e1c204944d8fb64f34a26544f9c660e8c32493e311e20d6423a93870d52102435286a1286a3d6448489730032432c9e683231f9e26248a58c5d20313d662908f59001950d6089806f0a4216029c3d43b270e103a1d1ce3311e250d49f883a30fc61f6c88283a5289b1fdc1c353d997624312882c5190afe160489b93db27b10e8e4788e33286a4fc428c8079049e091c12093e326fa2c1488287a108fe01c422d84590a8e4f6c05580a919fa01841c185eb289a1ac40be82270746206c8d943a390520e8aa26c5190a8e02ac04d824b0fc60c8c167944b85aa50e4a2287ab12fa31b43e4829f14ad511685d8a6ca86b33fc9ee937d27f250242bf8a1709c24bdc02f8f28a7f333fc4ff80110b0a10543cf938780be3e529bec24f1f563ca2719c8f11c661954a1a937d27f21f6c3f18309068a0d1c9b480610952102420193870b821fdca2254498ce650b42bf53f980f2091c12093f512fe4b942c280710612035420193f8a88f003426c92e4a88b1924a1d92e500e64eec345943ca8870a3447d52e58a424b929ddc96712be24ec9868926a6fb4eec9be544195d62aa45778bed15c938fe1458e3ea87f4cac3e48f06a87b1d840365099a13229b2a1dc4a907a2103aa1cca8128571f24578537da6fa50029fcc22700c14df6719864911e24fe428c937d0fee4d8a9fcd3f9285550de5428a8f1dd22a4aa1ac07712fe4f72a19d13f150550c61929262a85f1f14548542b9c66195432488f1070a4df43d1851f0a4200bca1682cf0b064f6c06f805d01f6103c88b82bf0d520bfa9bec7a50b0215fc04a942c9c6738cca15937d26d150b64bf83d100e550ae71993f10a321f8c9b487db27b60e9488d845b226e15fc3fb860927ca0e1aa14cd5914ad509e48a8ae4a84b209c5e85423a26e15faa10c5630a8d506e2289415879e10d2890c94716ee2f1c4c187af154e4484571540f88b6158aa02ca7d14f22a048f38a7ea71f1164257850e9c6723c467f9405270e1f6c3fb8e3310364e3a719d40519fe503c47883e3283638cc9c387db0fee4f7441685d5282a500aa0dd40519fe4e1c3ed87f711e2207c9c7d41b0a3e4e3aa0fcbd90f8a50765518d1715bd506e67f9419a832148472254198b0a03747225417801a0062a0ac011001a26caa09c973005e257c4908019059e0b548f3540f86f250164789405281e5002a08c2851999501e410940707421f82a07ccff27ba50344ff93f90b05) (q (ReplayFast.packedGroup 6 0x3f3c03a94b6a98f29245678c4f151552de17f8b6aa9571ddc1048770a95329148098a8696132c2455654a5951e313c5264d65a876540436f466f954e2b445718aed09ea108c6b2866ea8974d343d2525f8bc201d403b86550c9225fc2bf87a30a321484401806f0ebe1a3c33c840f0296017c92f540f801a034ca768060932713d44c9540397ba26c2500c2f1140140ae8158b06a7df186c40b93f6a23b2ac468b8a9896832d045664ddf8f463e5c9fa4c278142009a161cfd1144108ce16194a304661e7c3d185190a421f6c3f1841508264f1c67f805d08b6309c03794e3223a1b7c0a093ef1bbe20b29f3d3e714ad4fbe61382330f3e146467f911d0dbe528c3d183a32a054ca69948160a587009c0788e9ca23b528c11985210a324f1c67f841500ba104c22d8c2729c601bc16183e325861f6c88e87e2a58701d403b83a30bc2200c6ad875ea0834fbc5254c278466146420a805f00ba33fc290879f2946309c36c86df29fe3e52613c2330a3233fca518521082a017406f85830fb643f43f187a305860e8c82088230baa36dc9618c270d694b0e290879f13fe458659094c2a08308cca5185210fb61f8c16183e32082447641683b125e24b0a820c2330a3233fca518521082a017406f85830fb643f43d1879f05860e8c2ef87f313fe272c35a49ff80da283c4fe4233a9460b0c4ff807721f225fc23f91370fc6304c22d84590fb6410441685d904661602820d4a313fe43e467f913708b6446c03b897f08fe1f8c7e785e1223927fea5182c3074627fc8b094ab281e1f8c3ed9105064618242ea918301365344082847f226e01847e7845d043a088410b90410d6a500c590944b039d4106a51940f0fc627fc8b091050fb618248c194d108fe3f3c2ea832329d2534c006800f218a413c7de90411241503e4ff916129460b0c1d1841519fe539402e857f0b0a1ad476293f98baa52e28b0c9ff29460b0c1d191610d661ad422d93f90fc6101c88d87db220a4f347e78105105a0d5c3f98217280753ec7eb53f9a946105467f805d0afe161476280df29b6004c2ef93f90eaa531a8b0c9ff29460b0c1d18f4f29ca53a435e910508a2539c2f549ffa9460b0c1d194b7280617544bf8585281e10544ff916100ba017c35a87db0fc6208c6878356a81f530430487daa2c3458420a5403a94652dc16194030d66116ca60841519fe0174a548584a807528c16183a3281e500c3f1949326d21f6c07d845b105a3b1446a86bca807503ca5182c307c6104c34e92c38fb61f8c4169403069a4b0aa07d4a3296e0b0c1d185df12fe1614a6894a5281e446aa52d41b082a104c4ff805d00be1a7490687591d8a0a0c50794a4aa0b0504a6154e38bb2538aa81c5e12a0353542c154ff81be07c42708582a9fb1b6412486dea9a718b43a894d90db6079ca698546a95752ac2eb94b10afe160422d845919fe186c0869104a9f71e844e554db99c2105467f805d00be161487c8f8100263de4a6d54f98dba01e40fb54f78eaa3eaaa7ac26703ce065c12854f382ca052aa78c88f031953362bf84850a8e4414a6694ef80ea1d8aa76c75503ce1b6aa75c0d900dd4d36148934ca9d31a747a7862d29ca44dc20894b10db226dc02e8751022a52b2a73cf130c5a3d3c02c85e10fe6269c36d824500d953963168f4f19c2105467f805f0dbe43e40f88f94a9c7160c30d810d01bd52e69a094b8a9c31d640cc8688a9bf200c9f2857ea2c301748b054cf82e20ae2a53c2892735524ea539369297e151a9f2c4db12fd4b0e89f93fca2c33b14a5d42c38586528c6d294cf2586524c357805d00be12a420994b10b0a534487c8f812236369c8b0860927c953764418302a99f1e7c28c8da719fe3dc2961c2c3299e1a5422d83a3294636946d38cdb0fc61e0440f94dd080e446c7e794d1299a04141ab848520be085c7eb87a10bd601d496154dda946105467f805f0afe43e49f2d3e5261d536e36e93e503ed536631a81f10db5535e31a81eb0dbd532e06780d929960182a6ac0d905a6050403754d380c207dc0548070a9a315fca5f8584a99f44dc35c873b108553362c091050eba023ca65d05f00dd53269ed82bea98f33fc9fc93450db9531617f82cc85870b0ca0054c38f460b4aa60d369223652fe08a93daa97b06f416854bb8f4a19d416954b980a60b4aa5bc57f294e33faa5aca7928521902a59ca7906ba2a32a58d137082212d42bf42c3858614646708da4a95f1e8c0ce82d2a95b003406f54ab8b3e3382a53c57f220a44c603b897e85870e8c8b185e10bbe44c435783e326862d240078053001a3ef449082d312960a1416151318746529c89b84110826017425a89b7226252a671d80dea94f1a543a191370822104c3fe880300ba017c4db87910bc2177c06f8ec500260034a52c1fd04a219d43d24e359c6a1c8c38e8ade9c6b2b843968ae6874738d4a4b83a2a093175427143a3874612d48248e35294a192432a91170a32398aa52c3a3294712d42d48414a89f0a1ca2754a186ce20b2a4fc2470482089a943c379051a4a1aa4ed453293a2abc55a8d6f15655276a2994551d3a2ba46b78aeca9370dfc2ef8010a93307b436f50499c6a4124a4bc3d5288552562718010a0930e8c2d49048a9271a8c3578410a923172c566548f8c921e92a27c29302f94fc614393f0a093) (ReplayFast.packedGroup 6 0xe8ca9687da838f148428c87a304663c541d183e3086e105420993c719fe43f402f87db038e1abc3c081812092469c06d8e46a707109c59b51a78f46469ca8284e2a34f1e8c3cf9538a09325cc4978921275e24220e3c2330fc61f6c8d38519086e33fc290879f038e1b6436f952b0fe652da0e3d1a7086e1ad4119851921fa33fc9e385210f463c541d183e328264e0c9c9875b2a8241240c8800f131e071ca9dc1bd04a14e0e1f187a30a4210dc8d3823328261ad43f1851919fe1e7c1d1953b2706052ca73c1c91e754e0e0c986b4a34f146421b841500be43f467f93c7082614843d182331e2a0e8c34a869d03021f8c19e91a72726550caa085210f3e54fca9e85d52705469e28c841500be3c54209869d03021a5487e8cff0a421e7c11983a329ce469c497892113fa0064484895f13121c649a8553f80e201cc037943c998b33144e04437aa7e10da9c1d5490f461e7c2c184e3061e4e0aaa4c7a30f3e19e4270814b296f0c3c2c151a78f461e7ca5b954f0286469c9f5553f8a323c5429083e32a9208cc3f185190d1e103c257943b0d16195429087a30f3e0e8c503954f27265504a9f85d50b060c3c0a5867b0cf24122aa7c7a30f3e54ec190814b0af219e4401466f95462f2456f44378a32553c20784af086e50ec32a85210f3e08cc33790f11356550435d952b0eb641240c8897312764c04aa8c0192a972fb44af41918f461e7c0c8466f8a323c5429083e32a92146411987e3067a1f6c78a954f081e12bca1d86550f460e8c33786a30f02552c2bc832102820bfc165554b886e1e8c3cf858309c6552a337c519287608cc50387e306463c543d1879f07460f8c9c9953b0642052c2bc818310061c6433787a913062c049ea866924c62ac2aa7c2332a9b102490c554b81b654e2aa4c9731316309c4974c4f95ce2a446278a4eaa8f07d41904f1584660e8c14395492a8e12d42a085ab06823c549f8554984660a1c1d19547096a33841a0865518ae0afca3880dd01610646007819127d5551e3cd8232aa8b1c6c6ee54b781b61784a5b5543940e2c62aa0c0db0bb2160aa9dc30f03de52dc9dc953aaa0b15e4a828320aa7f1954324941b2a794fae9f5800eaa7b27fc6ef943caa7717840075539801e07bc0ce814aaa57281c03994cd8db253f43b1549381aa02c2119c2332a52282ca5187db0fc61ed43db881910362074a958db7082a104428c911b29261ac434c94d1020a533426c80611ef217ac82f934d2571545689f95152a2e29e451f8a5714de1c749a854f98afe161487c8f791f0217ac00994f91c7554de0fb86dcaa6b1464a688546aa67068c1654a0b8466192450585190b524d8c3f1840d0f4a1ed47e78547020a02440574a0b84661a9432a86490746445c671805d00be282c3f18c3706ad54c628c94d126d225fca97c07727b554b63db82ccaa570e8c61b8232aa5308cc4028afd0fb61f7425a8ce116c2088432491169da70bcc7695527850a0bbc6c087a5027e27d2a2fc56d10064f943aa86d50502089a921c7a30b0a43e47624d65901e490a119c2330caa35942d48ce30d521a84a9385a30b5216241f1946d0b4612d4a2f5527846635942d48ce30d5216bc5b085890caa19241f194592a4e2a0454a8f4d14d60c945fd552796c216a42c4946b0f5225f45fb95270f4a0a3c14885291315549e2c485210ae23a744c594d72a471f345594f4d86a63d32a7fce9d150d4e1e7ce8cce9e9b0a146f085210725063e01a818e9afb2ae43d4897b17b2260c65c8e9d084635f26b2cd65280253fc1198d650fb61f8c7a6864907464e1c28c9353a6a61e92a7fc2331aca1f6c3f18f4d0c920f8ca9186a329fe1034a1c87e318263f3c19195270f9229c453d8a7f14ae29bc3918b1d1981549e5728aa914da542c21187ab2176260c65c9525816e111aa91c7db0fc63d3432a86490d76336c3c0881f1ee21b6c254943b042e3f3c28c8f8901f61604a1c914b12f62f6489f8a7114f654862e08d169e9b0c8c1f1845b08b2102c34786a908121a847e78c13105a50e4a348f4d2a3f3ecc3d5897d17ee1f246868a569e9b3ecc3d58987108e25ec5ec897d18da28e44f08a8315de2b9452a8a6d152e3fdc14e826106b6053c1ce91db02363d342a8551d8b06547406f53bb801e00349dd551d8a4215faa8dc05305a1546629094aeaa2f1f2453f55158f9229f2a89ca7b06ba2a3aa88d39f15e15106a208af0aa1f17642c1810d0c3d49c6242927083cf079c134c269044d48a62429228aa1b172c53b550b94da0b6c54b506ba0d62a4a9c3cd5b270d35ee1428d7aaa131c8c00c55078be21ddaa81d1970a8d53fea1d840f270e1b6436f94fd00ba004ca7f80770ec553a607d8ec4a9cb12142ea857ea4bf1f245404d65846619241d187e31b4a3594a72925f29d154062c085850bbe25faa74c7a5051e0a44a168deb0b0953966b282330fc61f6c3248b1329ca17843f987a529b21b6c05e829100e153966b28b1304661f8c32485810afe03ec254806129da512ca5654e395962f2454e516194b629847498a649acb1f8c1d185211aca45846f594b70bbe52be3d182d300a652bc01754db94ee534e3e68acca96f200c9f28582a2c308cc32483a32402458436c85771005359611985190f463694a2c86490746178492f8f131aca1f8c1d186a90812))))) (q (q (q (ReplayFast.packedGroup 6 0x55cca2f9498aae70e8c0e38b612aea15aca3d85752ae555d63d18573238955ce134956f07fe54a42b583a30b0e0374a478293100601ccab8c0710ebd55be0e386492ac212d4a21840eaadb2bb474e8ab49d4b1ea474e89831d4a116655684f51531114640b8cce84d319543249561038e12d41349443222d09a6a9486550c9255842b581c7096a16241d18b610b5e168c1a28fa7105a09a4ab8845108b20ffc5eb875b2ade0ffc1f18e692ad955c6a1d840f0a2e526428f83cf0eb6161c27180db002155be27185710aea51eaab6d48101b6557c0375481a09e003ca4055298caa55842b581c7096a1a84a1d840f0a3e0f3c2c380fd01b601841a28fa70f1e1e04a4a834aa96b3a745585451a96a25345808bf71306452ca2854b597922a9c74e8a98a4e34fc4143821524e12f5ea4c81ed0aea1214aaf91c517ae0c72a4ac1e5292951ee2c3955f238a0a54a16546d8b561b7c2ba946ca71f1a3434c8416a4531a7c35584169feb085c36f4ded86720c722b5d38f1bda071c2e084b50b120e8c1f1856b1aca2d842d49569100a001c3ee87fd068a085c38c9529167648a47fa84170d622bd4905852912262ddca5a87cd270b4e1456b520b948a2acc5578a8726a2297257aca51156a2b6457a8a689feb1a94a3d8ff524162a745428a99299320fc52d520b979225344a98bf71cd6389c5844ff59fea2b2c9058ab0a90b3a9449b547b95c240a473d456ba71e37b40e3856f0ad612d41d18b610b4616a4a6493f307aa51ec20b86b10d325214a3695691bc255aea8a9432aad3207466a5385a70a2502a3dc1c70b462d84a6483d527e64e3c6f6868d290a50040e3947b16c153260e3856f074608ccaaf91c5052a3912a3ec21704a14e3e0e38ded0d3e12d435585a9082d48a62ef85e1248a00426f6c1c72ac237b4914858907c652746f681c70b462d84ab0922928fa0f541e785c10b120e8c1f1865507fe4e3c2ef85e1002253243ac92450d121f5c11fc245047d5326a648ad115c62bb44248aa6a9933a7455a8ab315322ab47e58ab097270d145c94ded9bda4e3e0e38b61245215bc1d194c89bdb071c2d18b6128fa177c2f08807271e00443a58decaacf0a141c954c9a8da5002a3dc56f074651b614691c4a45351f41ea8017038e15b425a8589167648a4a7e94c900221784ab095631f2a02e410b9565299a51b420b869d096a16241f1947aa8db0f8c5e28691105a4f2ca3655659ee21f72ab1c1ed16c155862d481c6a8fb071c2b7856b0b120e8c1f1823329462d842d4948f2abe0a54a3e555f852607a4190555da48e1ff2aadc4e10ec153262ea85d9002150dea1b8a90a92f2a8c5278a6700362aca134c33904d20182138c271077d4efe6f594c8838f071c1e8851f002a525c2c290f9277d54ee3ac90d0a92f525c0e3544f94ba057452251e98fc610048f45419a9c21af278acf15069508fe11f8226a4e30d0418c4f15a89e0c62134c1e504d126fe0f2953b044d10de26984e10f310b2e28f90f924e253f400841c7838e08cc78a87e3059619cc2bf93af2962506467f42cb8fc626fc21b81c704660e8c81d92e50b0a0c343ed88050f6e206c3d282cb1c89552654f8add1b3e3b2c564550395be2bac5518acd1c6a3b2c5e4541988b6540aa09c80d17e50b2e0a282ca937f504c3f1843704660e8caac8347068a1f6c0308805103612a4a0c44378fc60e8c1198437137e55640e39548aab3281c2bd9176aa9355243d08ecf25ca2c62767c7a10af63b3aaa7c7a105a53c3e1498f0eaa9354f4aa3c4a9240d2f5e14a830b00e22f5aa9ec58527f30c3c36f52b58812481a8bbc2932a8d26fea098437a7f210dcaa489bf025e54f478a91770b82553c0d386af08261f8c6148323256a4e64aabc7a92aab507c4bd52b595e22a5ca8587ab130e211c4bd8bd913062c0455489e10b82322c89292b4aa9f08ccaa4953d1e2a1f8c1f1833d27624edc8a5897d18d61f1456b8a671c06293a8bbc233137e0a4c0e383a322ee550a9fcc233038e0e8c78a84372a7a26fcaa4954f207643e435a829327f24e4aaa9c193059607240a5554f8afe160467f80d50d66116c00980af0a8d55266d28233038e540406d89bf052654f421b83a30d6a537c2ef94b8937f071c119944920764b944af952d0466071ca9e83a3289240ec97289bf1b4a512481d92e512e6257c49083e323ce0062aa1c57f0b0212a406a8060aa7b08cc0e386491072071c119944920764b944af953d236254b2a9ec233038e512481d92e512be54f4a9649bf805e26faa9ec1c7046610dca8080dd01aa25cc00c892712be2fb449d84092a0a0182a5bc0db0641504e0e382332a0a4c1a9f5c2950f4910de0e38437046641263168e62886f071ca5b8233086e1a54a58913721f23c5434b92e52092104402f818105264fac3a290fd89ba36fe3188dbea0930f8c8244437a96e071c11983a3086e4da406d80dd21fa4e34a9c539589ba138434450fd87c6537c2ef941b21fa18c4007875913fd43f61559412886f52dc0e382331e2a0f8c20a841319fe43f402f869d25ca161487c857f030210dca9c939505264fae31893eb033e003aa9cc95f2a5b1f144b344378bbe54b43d08436aa5b504c31893eb0cf227faa82c3450fc552de11981c7275f192473151a7852654fa21bc7a5061a1f8a0e3c1c70f46) (ReplayFast.packedGroup 6 0xd147d389911059183618287910c1a1aa4a20460d860a2bc40e3865f278e1e4452a89e5051a18349c98b6104423e9ca5083188c1b4f1c53682df029a168c78087e2860b4edc18287910c1a1aa448e939316c20d147d3882d06ce1e8418d80dd2309247630686a9060a18a43cf85a30fc60d1c1a2806129f60c249ef8e590b0211dc2e08379277518361828791038e1aec306939316c20d147d3882d06ce1e8448e8b188c1b18ac3d08e350b461f6c3cd87e310460d1c1a2914b00c225ec2838bf1097618342e0857b0fe20d647c5460d8f3e19cc2c0830916310c163c88e35038e197c1828ae3164e1aa40b48173154e2d843ed93930fc60d1c030860d12e64b6c3394b27860a071c32f93c70f221d6c35d89e523f64e4c5b0822102da3e9c76c882d164e25ca8fdd3c713ca168c3ed87e310460d1c1a2828300c205e42838139097611dca2189b386f64de2182c1c70cbe26cc0b981bd03922d843f182d1060a0b3a306c51f242e11ec306919c9367071c32f93c70f221d6c35d89e5136605b409c8b610fb64e4c3f1882306460d1c7d9828300c21eac28389870976211c23b944306b21f14a178ae72032293a4d9c65f278e27940bc82210fc63e9c76c85a3105a26cc593c9e502f2088476c851f16162c9c1b5836900211e4635186a119b643c43c8879f0f4218a4315864b23f62bc452a8a9715a60b9493a879b254616242d4809b18322ae293aca5515d62b945788a9705ca2aa43d9898316024dbc4bd8bd912ce29b4a9080dd152e0b9457289e1147219cc2c385ad16c216a42458201068a471455c84bd1db20d640ed885d252241c28fdd3b70f22192c3d090f10d4247ec1a182b905aa51443d951fba1e2336c35086a328a53e2e190927505a51e4635181c70cbe4f1c4f2946d1f1605b409c8b610fb61f8c3c787810f220d1c03084bb08ee51fca214f8b99b62bc435181c70cbe4f1c8a589831602295457289e502f208847d38ed90f1e1e044b3851f290e3e2c8fd5487964e51fe1bd947b86f24caa8fdc3c513c228e425e848109c610648fd546da76e1a8c0e3865f278e43c466d86a128a7452ca28c97b283f507c3e29490a8870a4c190825101b6003a76cc2951db14f1e3cd817716c12c9e0bc822113ca2c9a9c7c51f25ed4dc61ac89caa5ef121c1f086d909be5332964c5ab0a9546163158629230948a628f92178b0215fc06a847b00c1461649d80192a96249a58cc62b0c521e8458c478d8a3216ac3c64b0b961601ca8b0c1c70cbd117e30f845f0c3908ce4f2823302f1413e006904e9e2b380c9834ea58f460c82301c7410c05380e2d093709b5f36bc0bc4c7d890a4b22138c36904e12fee2cf8542969f47142d5485d829e061c42e4a0b8902004248ec0dd063515aea388392882f315c18f824703f10e8e18c81e9123908ce110831c838f084c11981c7096a16a49c74233842615ac0e3858907460f8c1198f1322c616a4a4e82330ad60e8c10987ff1016071c3eb85a916c23c4c40193e50eae458c74c86550d1e1a446718281002e31f4134c51f0022036c2c342338426071c2d484b504d2105c34e86950b46282c1198b610b120f8ca4e8b3b042a51fa505c1c70b522d8410984b50b120f8c5a78cff25ee105ca4c8a0a969f0e8c0e38b612aea4eba584caa915a64a5c5774a0b8d2a52724dfced5126909a62b581c70746192413485190b56101411989bf0aea51ec0f6946c937f071c1348213080a08cc28c86490b561a2c2b58587293203748d3948e84d3084c3478649038e12d42c483e3081e510ca4342138ad60e8c1098b4f042655a42b59561038e12d41348417082a147c358922919fe161c2d185af002a4bdc1d189bf01be01dca668c372ad526feab081c7096a09a420a851f25ee398a109d56104d233fc0e384b5082a15ac5b082010b46105c22e92f70b120e8c1f189bf1416458c35a949d160a2cec10b8213042a1f7440587192ada35eca2a945316122adc54a8a6b242e2a02584d46b29fe1ea44be8983130e2fdc6368ea31602211c584916d208a52d464e86670cd2060c0e782d51d3a29741928e09065a4abc8d24a0b868a52646d4949c937f55841348cff038e12d420a851f0ad6161c2d7801525ee16241f189bf01be01dc50594cd2939282eab0826919fe071c25a8415137e2d8497b94011676085cab249bfaac209a467f81c7096a105428f856b0b0e2d849e392f7230a0e8c1a2949901b6282c35a875b09c6004413389be941755841348cff038e12d420a851f0ad6161c06d8b61068a105c9e391850b120e8c1f186af1416001ca298e0317f65152701ca5315b6380c5354bfb8c823a74a274a0b8f02525478a42698ad60e8c1348b4f2a512476169823f847e0692134c26914160ffc1e8851f002a1924ab0856b038e16241d183e30b5e168c2c380c501be01dc03a952928b22fec40187190ebe55b459d81db1bc23a945718ab7154e2b4421184f512393a96a3587a929fe25f44c18985110632e47359161064a0c0c7528e9d071e2ab422c860097f70ffc1f186a3100e36a4400800706461c645fd8e9d28a22ac2a94c269141600540e385af07a2147c2b5858701be01dc3249529299a5002a94d561038e09a4505865516c2500437b8b3b042e1f72a2fcfcf072509a613495290caa19240e383a316c251641a2956f0d52)) (q (ReplayFast.packedGroup 6 0x25f46368c6b140a26b435f876723ae0b6cab0d0b910b6258437995218c7a26a431f50c39b9a1be40e3956d0d7e10ec3b387c9218628644e08a7329422974a2795731c5e0b94847897d18d631b414e8a230c820cc4250902ea9431be47e79529050e06ec5b0878103da55bc84450c3a35a1be435f87670f5225f44c1898518d62fdc6368b011cd632747db82c3218652842c48d750bee53fe39984bf0ccd52863b395292ad632747d98a592172057471794ff129535d62c48b610a5617ec2fb82011ae9430e3d48983160251444be8bf71f6e31ac64e89851cd61f2435f82e52186475ca5083592a425582abbc4bf0bed55ce66d8a86aadf15d418f556d8df211fc28485ad097555ae410932caacb142425d5561aa52295caa5c28d26f7524479b937aaa533f3c3f155218b1228caa7fc3ed12b952d648184f8a94325ec5f887f124721ccc5a2545386920a1ca298b10a9230c6ca29c31901aa4fda9a5d45320fd49fe37c930703da0d1459d8ed9124e18d41498c7d24fe4d2c18f5489930a39ac4be8c6b0246454c30084990c79514e6e685cb235b1f248d653df8df6071c9ef49eb8c6627aaa28c1890e6a19a291cc987108e25f46359238a88f128c31e53f783da01829efc6fb08fe168425d530796c24c1a6e6c5a31b994be623f84baa0ff08fc83f87c525f24f7c2d492eb0f0a1f243cd8a7c97f714642a98bfa84270f8c7168212a7bf293c56f8ad713aa28b455987a912fa25ec4c2898718d62fc473588472192336c5668a9105ca1f248eb8a7d27be1fc4399873527ee48e45a253f787ea1654a4453df850e0d0c1ac92c51896035406e839310eb085443a52f98f8a41fc8649490a473468c4e3518fa06a048430050c98b46207c8c744c5898a47b21e5c3cb08e141fe11f87670f8a28b44ea8ad715be299c5278e2f02ba0b7c37187ab038e25f46358c6d0c8241fc2508ab307da430c548882112ba08048198b6114fa0cf43f0495d85be1bcc4ae896110b6028c8648b3ca187057416f87ab12fa31ac32083ed1c5e12844c18b01186a230c861873305be20c44ae86f3008e241a861c15d05be1eac4be8c6b0c820fb44c18b0118da38bc89d8a23106e430a83fc5a924d61f8c04d8e6699b3028c19882a497ab44ec8ed4b09809a43ec47083f6923b04349fb485f97aa0b32182ca7b0e5a29f211fc91d242e08fc66c882310be189c37f83050cbe0d2ca19817302d22d847ca847f2799217e11f94a1123a08fc66d8aef15ca2bac38d8cd910462b4c1c48af1147241fca1981a70d522aa427a87a913063a8c5808b092956393459f8421045a217a83fc23f060a30c406a8990847f24745789217152e08fc31386ff060a197c541814d069629b4599ccc11666350a274c0ab24d508fe48e84e90d5208fca2044e9923a08fc5778ae515d61c6c54b8af114aa0984274907f0dc648e283fc91d047e2bbc572871b152e295435d843b15e228e4a288fcf092216b43ed882d0bde1ea44c18ea3160240449b78e4d165b12fc59644e9923a2a5c11f8aef14aa09845788ae515d61c6c5368cc113063a8c3b986e3288d08fe48e8af1242e1a8c3848d9d060a50cca29823e869753fca90423f95ca1a8c52a8a9705ca1a845548d9d15a61ecc4c38847130a319c4c18b01197250cc38489e11472485c575936f047e1f8c7e7849106964f7c64582b5179249ac3978ab91afa0f947e3434b8646278451c82b124d600d44f38ab909d2425c83f423f850a1c2435185ad16c216bc2d48fcf02ee4daca2f834b002607fc11f824705a5247697c925f242e52d437f86270cbe4be448e817502d205cc7ca8b6108fe432c0308323020a49aca8fc7c927cd247690b94b50dfe189c32f891d25f21aeca8f88c12a52279436f847f279a16242d49469227e2ee452b5529869a54860bb8b612195547e37f862728a208845b087db105a4534a7f89e502f2545ca3486db0dbe04bc8a58719090a260c3b1951f1d462c04114802322da1f2453d91db0ccd53fe11086ff0c4e05bc7e7847f1f2952d697c9400a9430a14175834d0572194c0bb949596c21f8aa47c7c914e5522e5738acd201e1dc2a43cc5f1c424f546609436a8ff1f2452b54518fc63e9c2d1882ca733146487f52f9923a0c1437186ff18621c4c32980d5068e3e9c9cc913d18960b541d392f9276e38d4a28546d80ee176459c5399860a247437f8e3528da1aa49cc947b8f8a2b7c5f78aa2a8db0c1461880d5123a1bfc37193b71c6a26447d994518f56260c75187c5285e2b9c6ee8a4e923b485c3848305123a5144a29c6270cbe05dc0b78b611f2a432c23f8fcea8a31c24a23c305280124763848305242e500438486270cbe24743ed8fa704422d826cec7090b4636729efc2850cbe18ac95c5275990a49d40ce948aa7773e2c2d590fea71f29c453d8a7f17da29f2964c519015a4b229bcc0d30b0149d60a08c84a42f194410951fba60e160c3d191858d9e0c7a88cc33919330a3464c4f8b8b5633f2780d4470ce537de2ef8df697af0c4c240858689ff13fc3cc4305838e0c14313865f278e183448e938f164e2d84865834700c211fc972952a964f189c110948d17ae432a48ec6270d461e043c8c9e50db5183688c87da860b183431583050c52259c06e87a10f2224749c987e30ce60d142ea85d928f63e2a48ecb610b46) (q (ReplayFast.packedGroup 6 0x278451c85890b5216b45b085af0b462ae41008ad30f5225f44c1898518d631b461a8b011cd6363407a8a6d2a1631f69b68aa90d5e29549d8815d26de0fb43978cd9120d03d61858ab9047e2b7457887a912fa31ac6c68987108e2fdc1008301052e0a1c63e80f518ae0c7c1ac82151d7644f207ac30b15ca08fc56e83011572080457887a912fa2fdc6358d8d052e31f414380c501ba03d4ac686b881eb1ea44c38847130a39ac4c18b010402278451c86af14aa0b949b7872f168a048407a839901360d64938472f8e5e199c263957898fb278451c924f066909a637c8c7d16c209a43c087dc98fb19cc23a896703ea0a4c787831f0226035472d8c7caaab0a4c18f426983da09a482f8ed912cd501e2d190dc8f0f1e1cac48c96a0a3045c82853eb848e0c6a9cfd3cb02d705ac95c4bd5a8a22f52942cc011c7149fe0f28318a23b16a467d890f9b4e1f6c64b890f01f64da49354dcd802246aa285c01301610c5671293ea86170c2c9db830b062a142c3578dcc9dbf0b6c9b34dcd8f521704aaa450b86160c54357823f250a0c2ca0083150d5e0c2c285955691e31f14551450b847e0c54357830b11e219cc285851919fa15fc75080d5226e1e14935879b015d142e35787671b9a43c43d487c512fa31ac64e8a2d159a2acc9538d1f041a142c2cb8595205d3736ad2881f21b923c62c485a90f524e9c4be87c515464db4559450b92fa2fdcad287c516de2aca185c30b11e2142c92f478f8df2071ca948ef10f1e4be2285c6f9038e142cad686f92ac523c618a830b24be1be413495b116c24c1c339879f2b4e25ca185d39f062a1abc11f8dcd061649fa285cb610ada15bc9ef430b8d5e55f41858aa12b6a274451486f9038e1afc3b3879b0a16299456587a912fa26146358bf71cd623c45588c290fc62a3c935832305b64d92478d01d2b410c2e357957d0df2071c185851918521f8c3ed926b06461e3c08292f92a5201841a2947f0f924d9c16d8a6e86171afc357876706161f244da8a0d14e229cc3d483f3254e25f49618e9d18d6568c68f430baafa142c3d4897d12f626146358bf718da2fc45ec8e6b0586447428591ad193a1be435f87671f6e568447887f106b2556418587811b4d0c2e37c830b26f63cdc02e847f280e3b7a478c7190e661cd4478805d00be11fc76f8b97280f4b94319893a91e31be4185879b26f623c4242850f280e5662ad0cb6f1a3e2e942cb95a0ab33296cacc8a852172414c5a255ad88fe12ec3c787da86171e8436d830b0fc5142e37c881f0a16481c3f0557d8df216245b085a90ada15bc3d4897d17ee56cc9efc34503da52643d0831e9b9b4e7c18a86af047e373493fd3df15a93736ad686af2afa373493f95b58f9229ea93fc6f924fe1e7c98095a78fb607d43c086da9b9b1abcad6957d0d7e1d9c6e687a912fa25ec4c28c6b17b239ac64e82c30f9246b4ada8a7114e60fcc68f92a7203a569aadac6af0df21f6c3f187811f8a11d43398f651a2e24eaabec7a912fa2fdc2c4957d2b671f24ad5ca7116de29ca9cfd5ab1b9a4e7aad8c2750df209a41a29592ab5756ac18a55af864a0b6c1cb55ad8df2071c28c85a919fa15fc3f184750fb649ac23f87810eba532c1a293daab5756ac6e69396ab571ea44c18b010d5e3734ad295a98fd22f22ad3d2c32b4156962e58a9caafb2d8437c95812af9568e25195a1841a40baacfc08501021802acecfcf2b1d55f637c8269260e0d1413a81ed02ca55f476c898a816b0a3c05a559b810a01fc2118448ab33296c16d86fb1509524619c9490ab2f14642a15595838e382a9efce75153d142e28593deab2707b476c816512e5564619f8171050e0ae2ac7c1711af54a1656a928517de2a7aac6c171072531f631a8c7d2b1a003a993c0170c664c9aac6c74129b13ae61918eb8ab171464705416582ca07ac11355898202187aac3c47f140d56160ab8b7cab0739cc301c47f0dbd09a6319848718fa180c1344e73850e39cc03055818f3e15c4a4c557f87e63a72abec2271db205340b292a7127514260178c0a862b142418a86f9276d55eea288b06862b142418a93b6aaf3475cab9c5f7168612fc58343158a120c5492f556f8b12226218ac23f0d7214240e3956d062a558e146937b022e0de482784850e7e4224ab188f0862b142411f86b9038e55b4146937b062a0de41bd879f18fa413a7c5c0db238a3e2a18ac37b06f2413c242873f062a1b727b2c63505263d92984c7330852199a861c37b06f2413a83fc5ab2611142611f86b920fe430c28485190b5230a437c8da7038e1f8ca94926b103e433c17f91970b02478400985eb27e63964a7fc1a505a14ece52b8e2f147d1bee19c836727650d0614383412921142637d847f0a12101c2d384baa943080403053b3851a52429a5c08101060e6a861d07f0d7e08fc35c8767218628a44e88a4d15aa2ac437c81c72ada373456587a912fa2fdc63687c91f6e29eca508a6502ba0b7c71793b318360fb4107895ca1874d2c11f907f0d7210ec3b386f9038e55b486189cd144a2abc6e68ac90f9229e4a7f92070df21f8aa7fc7a9130a39ac4c18b0112fa2fdc2c48e9d0bee1264a7f8d74aad744fc53c50c38df2071cab68dcd2186291452487a912fa2fdc3e48fb7147e528451e956b19b629027dec00d1f7955ae3d489851cd6) (ReplayFast.packedGroup 6 0x3bac37181a7162a039ca3195990f525676391897d1306564c6358ea31602327431f87730ee232240af822d22215666ace80f5047e1acc35a81a705823bac3718b1501ce518c7f08d1d12fa31ac109863d2b32146493590cf020a33f48f085850bd61b3c91a9516ab331b8c6d08a31162a039cacc559d81ea08fc35986b5034e0b0477586e3162a039ca31843b0bde567468e95938e4625f44c18c6b1d462c0464e863f0c7a45b43b88c8f02be1264ac9559d94620b843d5897d18d6084c31f863d17f656664d48ab4a8c729a484d8a091362518c53087a91b4225f44c18c6b1d462c043b99045191208147559328a8c726c4504843b0bde566452e855317f6230422e8a5928c62be2accc7a91b4225f44c18c6b1d462c0431e87730ee2323c1fa82052b2712fc8ae4fe18b1216a45b087072af93bae160823f01ea1acc0e38fe11dd6564c9c99400ab272feca8f87e30646498c9c4557daa3e2ee49c4551f8f8a299aa7cc5890b522ee45584fe1838e08fc07a86b31dd63f8402e805f08fe3a9c97c84fb299a1e7c9c994f89fc308fc07a86b30582071c77593cd1fc23a9c9f44fe1a7d22fec3f18323240e547a775c2c1047e03d435a85890b521ea44be8bf71fc255f47758d2528fd3f862d187a9130e211c4be85a90b1220b4ac0947f128a2ab45438fe114e55636690851309aa1b62ac4c2e114ad560e0f68ed8ab0316b490387dca5ef0cf45b082732b02564c31992f6aafb3baca47556d959a2acc2e589af23ae1fc4ab1c35f222155662d687da8cef26644cd8ed51c423a8c33b54638e4625f44c18c6b1d462c0433bc77109ca1c8c1098676a6db2a3c16d8a64a4734e5c3f84e7389b61d8a160c23f01ea1ad491c936d27be4edc17b834d05820bdc0b38e730a3e14844ef4e739ce650429b6d239276e48e407a823f0d6625744168fc91b92497a864c14d219148e611f80f50d6a48e41a693df26d9363e3718d8ea80f0bdc9ef87e30dc636840a682c185721e8c1a682b905820a24739c34d0fc61c1458a87071302029ca68848713bd260606a89811ce54f7e17b834d0b522d842d7817128c54ec64118dbaa47308fc07a86b5247220b44ae8cd927621f7a91cc5a3047e03d435a923926da4ec61a19400a6db1f8c3718da125e305346bd52e78726004c06e91bea47308fc07a86b50d66168c7e4805d2a521b8c6c790c986aa35ea80ec47500ba54a41aa82b9057e070c05380f91376160c31a86cf029537262d1805d2a520d5402d828701aa4dec73991fb048e07d42ea85d91b913f262d18b15038e3bde3f185a31de23f3c3ea8ea78a0e4be266cc5ad2b3a2d8263ec7c515cd2cbe289846292bb3bdc778490f88fe3f3ca9486e30e0e36843ae8b2e8e5f0b9c54b430b809a24b42cd42698a3e148497841b183ea052a0d7c635029503d666d80f50b522c8c0d88785038e207c28c81af0d5e382a0d8c5a9121d03d618581af0d5e2aa411f8add15e22ae41f980f5184e29b207ac23f06162b7457281af0d5e2aa45788ab904d206c456987a912fa31ac68f87670b822614735901d254e08344f08a39152e475c42d89610de61afc07a940083631704864950b1d4d06be66d830b047e2bc413486b926da2b4c21d8a550b822b745728a39152e0b943d5897d130625ec4c2898718d62c045ec8c671cd6211c109872f0a4a14642d4854b1646026c1918123260a279c86a85ff018608bc0d881af0c8219a487d84c30f1f408c1fb472f847e0c2c578936d12ba50cc3c7830b1f921cba4aec30b152e08fc57882690d724db45698a5505ca1eac4c28e6b0b822ae48eb8add15ca25f4635821318da278451c876701ea29b49d88e2f09420fb41468c7d0d7e33644ae8359247131f65788add14aa29b471793b109420b943d5897d18da31ac4f08a3915d631f451792e710ad3366ab6937a81eb09a41a18cd916c215b42b780f50e224f7a9b6ca5515ba432453682df0f5e25f49b68cdb152d4db68648a6d103e31b44f79407150509a666d82689afb05ec09f813b2b0509a6185823f15ba09a46be8fc906462bc49b68a6d2a161eac85d897d013631ac109926b2af94db6134830b1afa3f243c7c78f28013f2657885a90b5a3f3cabe4d7d84d20c2c11f8ae51afa09a41a3834516c219cc903870f038e0d0c3c64d7da40e1c3c1a383451f922d8433989672b0e2bc41a1950b152e35f48788ad284d33aec134872f16474db43ef472f86162b4c54b823f15ba2b9457885890b522d8455c82010f5225f4635957d2ab23634ab187a9130a39ac4c18b0113c228e43b3843b0d5e29549b7872f168a04845918600aafb2ae45418a97286229b2aaccaf104022a0c54b95592ac7563c35c555995a62ae43d48987108e2614735897d0b122b744f08a390ece10ec3578a5505ca52242c4955923ae04841948601073213041ad8b22aab331ac2c4885b12c21bcc21f863f2aaf0fb440a42699d760c2c5698a9715e22b9411f826901ea3364a858d7d19f64db63c287e29afb29b456e8aeb15e21eac4be8c6b145e31b44f08a391572363463e859710ae4b9c3578aa907e635f2973ca6d15ba278452a93b107da149c9734c7d95e22bac3d5897d18d62b746c68a6d145e26147358983160230d463689e1147231f275dc81f1b7533663cd878521b903d61858aeb152e08fc56e8ae515e2)))) (q (q (ReplayFast.packedGroup 6 0x1e626afc5a31b4d2fa639e87fa9153201c02142cb8c66121c16540f5808619dc07a8043229625f463688a916c23692596c6350db61b640a38e0093d70df48b148a980861cf482f88a9100e37dc3fd87fd0bc227ac2b68da493d74df4862801101120034783915b13de2482454c0430e7a07b436d86dd06fa3b3c8b1486980b64b221a0c37d068119de39e92bc81eb03d4021423f8a3e27aa109c0d5171503d6403895c808703d40218aef047e2b745788ae50d6a069c10983890cee2bac4548ab90a3216a44348a6d165a3b1c17091e707c6152c86780af23c2161400a8f30965b010c4348a6d047e03d435a81a715ca084c1c4867711522ae42d4851915e2071c3f1854b0646026c170944490d3010c11f80f50d6a069c5728213071219dc4548ab90b522b74578834d05ee1f8c6c78869280122a65778aeb0e362b743728af113c21ea44be8983187e31ac7518b011d4e4fec3b98b3f07da08141318131167a22a233bc2130712010c5968ad3047e2b7457280f515de2bc44f08a390d6a069c6af8a6d0cee1b8c58a80e705c234746d0898302be3a8c753911117d2470a764cc6b2a413a9e5808ea30e4e19a411687728cef084c59680f5038e19dc0218d5f14da2cb407a823f15ba2bc451c8ab90f5225f46358bf718da02841708ea727262a0c1968dc92a413a9e536912b15710f361e68b3c9b930a8431d852c9b8b07b4ac18b3b12cd357e1098043047e2b7457880f50d6a0d34a03421380862cb4569823f15ba2b9407a8aef15e228e4359843b0d6a069c54b882d04262bac372871b1abe29b4a858cc123ce36d48e1897d1306055c0af84f309da2fdc7518b010ee6393412c83c70f1e278451c8b7c9abf2bbc575871b15ba1b9457889e1052e183c55c87a912fa260c61f8c6b1d462c049fd8773167e0fb412f81311b89084e54b8add14722574536950b198225f463582131abe1b8c58a8eeb1b6a18f407385af15060c94a22809b135249ac55c4d5f92ba29b4660898518ce25f46368bf715a62b744f08a390876069c6e38ab90b521f6a596c23f00862b7457280f515de2bc44f08a390d66168c5968823194a29b417087ab12fa260c6358c6d1d462c041098bfb1572028403d8dc915d61b9438d8e4d167e357c3b94dc99f921b8c58a80e728c52cb62f7823f00862b7457280f515de2bc451c86b308762a5c6e48aeb0dca1c6c7538ec914da542c66091e72386260c24c8b2c9d932bac54b8aef15ba2bc47648bfb07c60b9c8f34ec9952e2bc4a008ec715ba2bbc57586e506860a1c1738db5029a4b9a753caeb0e361b9454b85ef147210ec0e38bfb15723a9c536950b1982479c8e1898307ea2cb67518b010ee6393412c8b2c9d4f168c3cd94009b93010c54b823f15ba03d45788a390d6637243718b1501ce3a9c5368cc112fa31ac1098bfb2a422ae2753c23f01ea1acc0218af11b922c543718a9715ba1ad417390c91b69372654b85a3038e2fec7538ab92a5229b4a858dc90142326654183252889183e2d485190fbe1f6c1a18fcf096e12b4027d4d124d5010e11f8043274e010c11f80f50d6a1acc56d804f0c1e32643828b150582035488c4c99847e03d435a804315b22b6c56a87230d66013c3d4897d17ee25ec5f88c991d924e4c1604ec994c616242d48d25155d32664ae882d069a4f7c3f1870527221fc43e4835928a629e2307c82d0f9229e477595812725013e9d38ad515b21c8c64c8a6305c21eac4c1897b1d462fc43078a8d10463f243718b15009e1dcc09282531d913f2641185a3038e3a9c996460f85c2168c56a8ad90e461f2453c8dc90dc62c543838b5f1dd61dcc06a91fb0b82183c3f8810b07164d926e4c5a3038e3a9c90c4c999f923724160c7c914f1010e02182c1276d11762cb89a88583010c07a82c108ba2c547f0804f24be035464c4fe1905a497c775cb150b5e373e5af87de8cef14642d4926b27264f3423f94d088bb0b0402180f508ba4e4c92f445d8086071c07a823f0d6a117497b925e88bb0b0407a8043105a560492f42c180862b8c07a8aed0e460b04535823f0d66373c3718b151dd6154c8c18bfb219e02a422e83fd182e25cc33b85c10f921fc4540835922ed3bae58a80e70dc617bc51a89dd0ace2adc77588c115293bae0508d1907ea1c8c775894d12da32243b9822d04be34c498488309dd70b640508bf718da349424b830a9b9f168c02180f5047e1acc0e38ea70fc6481c92f404380864eac160804301ea2b8411f86b31dd63f843718b1501ce46ec8698a6505c21eac4c18ea30ee625ec5f88dcf045e48e2869c04301ea3bac11f86b305823f8457091bb0dc62c54073872b1b9f29941708acb1b9e1eac4c28e6b12fa31ac4e88db50c7a057c9cb911121a6289a8ddcb1501ce299417087ab12fa31ac51486e328c62ac428c855323062fec8dd80a907fa56d441c8926a8c70b84598c7ab12fa31ac6da89a90c79010e11f80f50d6a1acc21d82c11dd61b8c0d394631c6a547c63e8b310a4a010c3d4409d8a8e5664acb404392fa260c4c2959d008631ac5808c67009218f464782e1023e02741e380c307ee00dc428c85111c12cc63d48e352b3a010cabe85972711010e4be89832b2631ac7518b010086012431f863d0ee2323c0ab84bf09ee0f1c5985599a19e4da2a31c23f01ea1ad4359843b0582) (q (ReplayFast.packedGroup 6 0x200cae3811b165a2c544dd816720392cb6a94847f0db107c624f94468237571c1ac879f07060e140f886e3162a1f543d4897d034e1afc3f385670fa2046c16a82688237039c08d8a8d14222a1ca318a5882371ea44be8c6d2806039c4c3884711062fdc63585210a3e4d2c08d8a6314c229744978db51f6e04bc8c6885711162cb208dc79f064a0e6485d811b0136042c062857d19960c0a0f8c7e30db63d4c0f8821703ed571e3cf8b610ae227a2ae2c95d2b86200c589838500d2302a596ca6302c218fa487c7a900863cc407a87fb10060e0c1c28b2d1eea0a143d286332b8616042bf8f59121e2482ae1cb610fae563a596c803070a0e0c1ac8987108e25ec5ec8983160225f463686bf0fce159c3e88b2d0b0211d45898f591c32022ca56800f011246ac490801911b223244c58d4305b656bc0738bbf02ae057cadec25920e12cb6401838507060d643fd897d18da2fdc2c48b610fa62cb4a2d82012b7a386400680892b83350ca40892111b22324adfc3b5131556f64be8883097a12142c386dd018a076c18194cb2b7a2a1c5dc8a58ab7b261c423897d17ee0c941948a631412298452e89b11f6e2d0c09182e70736096458354cb95260c9453447d198da2fdc6358a79136a283453b8a7314ae29bc3e882db1f6e42e4829883a9e6314642d485811e6211d42bf80cf08fe2c54a6555bb95ce293c8088a90ab7314843d184db2812160c0b793beab6f553c3d2865f051e3b1402d8178ab672b9c5279019152156c69df8ddf0b06136c3af55ad89be136c1f08072ab5701dc03a875eab4f205c90855a58fea0462ad1c359203156862c394d729d507065fb81c09ea71d4c7a9559d9c063a6c2bf559b887249ee2af927aab3304e41695593842a2ceaabec173209955e63d0864b0571503ea6c940f00e1546624289e883ff413432f81ff044d51569a689caa8a7147ca8c5445878e199aa03c75f100536765bb89831981363e13983b88c1b017425c951c81eb183407a86a1008636742ef85d716921d2c38488071b4a36a45b085ad043a363a8fbc9070ff9220633689531102345a6cec60d00862d2c6ce515b900e44726cecd9d22c60e148274d9d8706458a306c0f51b3a010c38488070c19367607a86a1008636742ef85e10bae1c244038da51b522d842d6821d0a1e1ea43cc89831602456a6cec0f50d42485c02187091b3a201c4f58da51b522d2c5b085ad0b5e0874110850f0cbe1e643cf86290e96458c6d5848b23ed043608680f729594ede9cc8cfca76705dc2d58e0aa5ef0b946a1903320aa053c83852bd99fa49ac08993da83ff18ac0ff4fc98c4e4f8c36d80b90cbd38065b0871124912c2614a8b4e81eb03d40218b0922c64d0c5a44b0981ea2c240214be9848e42242b68da69613201c48349eb900e2fa2483c385070637dc82740f599b603d2454c74b25791ae638c92bc89f328a4acd8a1481eb010c4548fc901ea0a1c4f585df0bc20df480b40f580863f2407a92f713d617042eb87a912fa260c4bd898518da2c045ec8e6b05861ae421d86af1c0213e456a8a4b151a2b24531936f177e241c5844cc5801e00444904b09955e475c4e694550bee126481544f98ece175c2e08e010bc2177c27c89078b1246c227ccfb30f52261473582c312f62f644be8c6b198a13e45328ab1151e2b2c0458a2f1b1a08a4abc855089f33ecc66287a9130a39ac161897b17b2260c5808c3512fa2fdc6358b091b1a14ac74e8bbf07da031c2fd85f701d213e44838905147a28bc5a14b09950e2ab452e944f0bf617dc5178641024212645844e019f661ea44c28e6b058625ec5ec8983160230d44be8c6d17ee2b5c56f8a6713aa2a445668ab3149e05748eb88c3177e3edc81546b9808622a44f585d70f52260c58085e10bbe3f2435c915b1c0246c29bed2c306154cb68d88b610e220d146d452f7915244724f5c04313d63f22973c37d051a405a91cc719170d417e97b8a9e969f15bc5a74fc9808622a47e485d70b4643227e4c043115203d482f86af247217043d4897d18da447499692e726fa1ea44c28e6b058625ec5ec8983160225f46358a79136a29ec53e8a6f14ee29cc7e48a3f23ae36345df86ed26de2d12996c7a912fa31b488e858916c24dac996937da6fa1f3456b537d8f9a4df29cbc38326854df65338a91149e05746a1532d9f661ea44c28e6b058625ec5ec8983160230d44be8c6b14f226d453d8a6f14ee51ac5398a3f23ae0fd41f68bbf120d48e602188a920be03d48648b6126d60804357911d0f5225f463687fb22c61c641ac92390f9a299c5488a4f13de2b5a91ccfb30f52261c423897b17b2260c580897d17ee26d453d8a0d14fa29bc53b8a73147e49445df936f227641c282fc7a912f62f6407a905f0b8248e4a0e52f79a2e2b52973cda525162c8a964c3b51a8548e63e691bb94f6345c5384e0196c21c44700515b8e321d2c045800f001a00445e4893aa0bf010c454911d0f5225f45fb80f52192162482f511995aa2f2454f510595622f2454c50d3870a36aea5680111b5543263fd877b1b49417e82f87cd15ae2acc5b78aa2a0bf56ac53c4edf864a3b7a07ac6f901e93f861bf8f6500e13f269d98a789e6344146afc5190b024f6c2a545458ac6151207ac0f50d5e010c39e88a91abe37dc6d28e0196c216b413a8d8f8a1e) (ReplayFast.packedGroup 6 0x2b9a8a8ca7f147e377453741ff8b5a2d8407a810d0c8e56ac02183b5027e07fc6f0828502ee0d4c31482bf288e4f6c2c341ff808603d408683b5027e485c32395ab087e51649b88b6104021c542c48719229625f44c18bf718da3a8c58081ff0cbe05349c187cd0c97299c6a18a9085031f345738a6722a22a420ffd371008603d408683b5027e485c32395ab087e51645b082010e2a452c4c3884713062c04751897d17ee162438c864b270607fc127824d2a9d07fe3158281034a07fcaa7832306b21f34ad954638f9a293a9c1c9b514f629fc5068a3f14ee29cc53e8a5728d65724726913b2252028c9c14d5184c235429b8c04301ea04341da813f0c8e56ac38c86a926e23a842c0857f0fea136ca5c87a929d2260c9c787e31d461b8c3e6948aa6e3010c07a810d076a04fc35492170c8e56aca2c863916c216b438a81730cbe1e8431494470b0e4f6ca379370a88f136c2455371834e03149b881e0a5ab1f8c618865325a93aa693588691862311662287e2910f30c43f1865f04420d5a323c8871d52160402180f5021a0ed409f857f28b25204acd880314160d64a238b5d0f4a4ae416a87b3130e211c32354479d8a517402e848a8c8f191c3f183232b661f349eb53dfa03229629ebca7f147e4064537488780863aa42c080f5021a0ed409f86a9110d4b5607c82bea593048c56648bd94f629fc9eb8a70910f069c06294590c72520440193db06b20784115c17528dd07863d4948712fa260c9c788bd119e31b458093d5286e0b6c1928d432b5e463418187cd026608ac0b181e1110a221a754c0f5021a010c1da813f242e2df45b087150b5e16b4a2c94812b361fec6d582810fae05240ff945d1d512df65b0871528b2485c35481730cbe1fec40187d706b2527c0ff8253039a55e43d4948713064e3c4678b0127aa56bca1b443f8b52357a1dac8090b464954ad583b50a4236ec3ff8deb25aa300a1dac5a310123a8209fc0f50d6a0434021813f087e202c83287fb0ffe56ac1da8c0309b6547221fc5210a32147c3d1879f087e4b24ad58b7d19b2059cad852d589b6160a66cc5210a3e5024ab84b7da9b6069c66c87cd0f5225ec5ec8983160225f46368bf718d62b5c56f8a2d13aa299c5598a9112be511c16d8bbf025e0d6c85c8b7ca5931464290851f034e200c1ac92c90a13566c28482ed0f461e7c0b3819325a94b2666c94f90f9a511a21fc1a70b122d842d7843f02e20d4c1c9443f887e527209fc0f50d6a0434021813f10163a841dac80b1f2216245b0949d069e4f7c3d4897d17ee518c72487a912fa2fdc63587cd14ce008c56b8a2d15660ed431f413f81ea043409f95ab0d6a4b242c0857f09b6300c3af934129d256fc7624cd999b2295a964c0f50d6a069c08685890b522d84a4e95cb087f1ea44be8c6d17ee10fc3e6802315ae28b45338ab325922a42a23c7a9130e211c4bd8bd913062c044be8c6d17ee2b5c5738adf145a27545668ab31522511c16d8d43252a2efc12c958499b31ea44c18b0112fa31ac53c89b514f629fc5068a7714e629f421f86e5145e30fc59f90351d4e055c95f413f81ea043402195c1027e03d466c86b4ab970d4cac755c98a5629ca09fc0f5021a010c09f95c18b02520471d8deb01be56fe76387e2827f010c09f87d30ff504fe021813f1016335209fc043027e566e1c18802827f16bc2d6810d008604fca408daaa9f31f345335481870a200a09fc5af029204faa31c02314f229fc5068a7314fa295c1da8c3e829301dc00a848101be161a09fc0f5021a1ad40d385890b5210fc021880306b21fec3eb8b6128ba1e9431b8149027e089c12987a9130e211c3e69446998f298c6918cc714d1511e53395af15213546ad7839b0246298221fca79136a29ec53f8a7314fa295c537871b19821b9461f82db12fa260c753843f02ae30ec1f68d50821b03d4021810d0d6a1bfca2385a31355511e07a810d0d6a1bfc3138043242e197c1a589e50dbe2cec7a986bb1a42511c28c959aa897432c2c0822101f60182a23c0f5021a1ad402194590c4e1bfc7a992170cbe05341a589e50db61d548a5897d18da046c59d944a823743140448d431e0d0436021810d242e1bfc313957d28b2197c5b09327029a05d40b490cb0f520d5c4be80fb18da160429089891202350c497410d81ea010c359811b1012168c22f92550ea61d54086858319971b1c4d5411b8086243c08d47d188fe547208dc04302361d4c3aa87d119961e8c885c75322162c543638583019e03eca5c87f50fbd442e3ed87f51395332e28c87a912fa31b4290851f0f461e7c2c48b610b5e15c438386df29ae02e410b890100de26244648393218a442c6a147d182361f442c084750afe1b4436387a50fc602549a68dea8fa31f44ae1895c8fa32d8438385af0b521624021811b0eaa1d4c3e88eb1042e2cec3d4897d18da2fdc3ff83851c324ef400680892b823c1a3e8c5a90086046c35f87e70ace1ea44be87d10b521ea44c18b0112fa31b402187f516c21c1c0e385890eaa1d4c38c94fb0f4a0a3c14894471996350ca3180212215518e5b08707038e4d3411f84190cce53e2885c7a912fa2fdc008948112422364adf4ccb951e332c885544794ca24bc665c667083208fa08dc0430236243e4058f9a8237010c798890f0f3e1e8c28f85210ff6))) (q (ReplayFast.packedGroup 6 0x1f7222fc10d08be540c40d85a31b7640743ed86ff1862543e07d81011672160c267861eaa07043422f93cfa8f21a7c35386a5091a57048f5d3cf28661c8c89f8a3f14e229dc537842309ea09848c4cb1b12d61dda75dcfa7203a3f3a650cdbb0b4641946098b9d0966543ca8e4b0394da2aa451d8a5488bf043422f82f52a922c0a62aca8d14f2298c56e8aaf23d62b22581d59d021a117c35882f51d7632845818a7b15622b945328acb154231545479513210131563b39569103a3e6c3718e351d792c0e2b38b0315522ae4569842309ea34a449c88eb0b1250045d48475191641ec62a4b038e464414a81918907e62c0aa81c9c91442245454e51898f9229c2882ca99155a3b2c882445f9d761d9c650810d0d6e520440d85a30ab236ec22f8bd123121f6aa40d59d25824f3e89f8a7aa5831d9ca3494011dba571c89f9433136a283451f942914ee29bc39185cb1cf610a49e792c106461f8c3719151236a38e2960c26105ae52042cb85952581520613082d70b9625048ef83f525832de497f86f125814f3e2e58589107d3aee0868ebb0d5a570275dcca1021a3aec53d8ae115622b545268a650d56336c5508a8f064a520275dc10d1d761aacae04ebb821a1adc40c93cf1d76168c3c387daa79f043435b8819194255aca1993cf227e16245388a771b4e108c2e583051cf547965368aa923ca29529e7d433227e29cc53893cf14ed3286650948794f64ea63e48ae48c1b206c2d18dbb0fb63f3c25684b32a1e1832650c10d290e0bec35895cf27523284a8195499036168c1348ea0aa075634aa495030dca1f145548ab91d7a2b4a650d3a9290e3284aced59d14f13286086895d2b86206c17d86b119421f245398a7114ee172c60f4ca1850a2aa455c8ca11f9e0d5461b847f2ba14be697c9528a753521c08682fb0d62573c56c810d2b9e2ad45528285194230dc7e783550b5a574423f8b9d10364ea2ae8d3dd2a395726ab4881d05f241941a68ca516c23f961118fe52b920ae2a43d401021a25743db9275ab9e0a149ef879f0a42147c93a89bb0e0a521c8aa55cf90324dac5b09292a5174a2c3ef55cd85ae527c54755c9812202c27bec7ff0ff631447be55c7a27e295aae2c3bd07860dbc13e512f93de0984192912eab83545c57755b7956a2b646838aa4ab672b643918adca9df01dca7755b1a4fa2ad2acec7c915b9179e31585e6965f00c40398b2eab1b38d438d8aeaab0b0a14abcc2ef257155c60a4933f186d556628c859f0aaa150aa7dc00f282d1236353828505de123495c53a9946e4ea2798c3f3155124561f98bc9122a253437886ef1e6153ce1c28b21176153ae02e805f08fe1684ace951ca4eb49d45d84cc5801a3312a4fc811199d522e0a68d7ea90f04e48ea548185ae3842650c3f305760ae404d814d1941515609c802e90bf0a1442f53df85de3dd414292b8a7af31c464553cf8b962d52798cbf70a523cc4296472d95661cb455c52698a3216a4750501d8e265562798c0f106152df61c28088827f0a14169410d821a4f4c09f9217021a03d402186270dfe3d4c32f834b16fa1aec4f28b3b0db61b7c3aa847f209e10e41c2934d0ffe1e9440485192b1a49ea5bec6270dfe197cabe816916c24c9c4b98f950a4211fca254647832653cc95b9268827f04349e9810d027e03d435a80430c8e1e8c28f852112e6442c329cb610ae21c1ca6b4647821a04fc02187550ea6413c07a86b516fa043409f804315c603d435a86470eaa1d4c329904e8c8f2d8438381c70c8d2df64ae8f752b86253e23a94eb0b01194e23a8e5928a9191e2d48ab70b1229ac3aa8753209e1c641c294fb0f4a4d3411f8419129d14263e68a8083ff14ac0f0c0a3135104fe0868a8127a203d435a810d00863cc4487813f0f3e1e8c28f85212b8e25cc0f08b2d02ce407458a41e190060d6492a890f152a2adc56893cf150104fe08680431e622adc07a86b510060d6454a925515a22a04ae293ce821b03d4021810d076a04fc90b81ff0f3e0784ad58cd9055e2d8428495b902de377c3af4509808603d408683b5027e485c0ff879f03c233641578b610e32147c3d194590f52260c7518b01110e0174a23858301f63e9c3f187f50dc6194c6ef81fb0296060caa991512706518c6ee8a8f167e2a42157c71502da197a0f0c1ff0a321e8c3cf804301ea04341da813f242e1fec0f082810a121aec15787130faa4b542c18b391a42135c93d42af8f461e7c3f1865f02de0abc95c45098a42147c284428196c21f4c0bb865e83c3010c0ff880306b21fec07a810d076a1e7c09f9459242e1ea44be8983130e31b4751884703c23ecc3238b7d0dc64dc41409462a74b377452c537194f629fc53e871b22a12df67d987e30cbe0c8c0a693d72706518c14e93de8c8f148428f879f16c21f4c32f814d02da50249fa806f023507860ff804301ea04341da87a913062c044be8c6d10060d643d1879f027e516490b8639034e1aa45be81e1271e4f54a1b8887018a350c02e805b1672053403c940903f64e920ffc04301ea04341da813f0c8e56ac0ff8ea10b0215fc3fa84db16424dc4a40828525a95206a7482d2a6e303d408686472b56010c0ff857f09b62c841da813f1d421fd42c09371242e1c64a2c914b13063a8cadb86e322a2518c9c18ddd28d71f3454853838f9a) (q (ReplayFast.packedGroup 6 0x1c246d286610b124522483c1cb27a121b64038907247d1e1e0e58ab7155a29749c58a87064a2a1c9828359247d18367db9560839704340e58ce90f0e3b7440d85a30c1a36ec3ed8db7162a03ec08087bd0b06187c2ac84850a211e1e0e58ce91dba1e1c750886d021a399c70851eb8c4e1bfc32c94830cb53846708855d0f860bd48f5486d90da399e674895d0f0e0bbc1428d0924ea570c2c0857f1de611fc67fcfcf057521b67508ce9021a21b462ac6270dfe196432d814d07c63b743e48a7314ee29bc52b85cb01420b64686883f122e162445c8e67219521b6750878719d23b740e5810d1c2221b453d89d114522ac45658a8f10e741f4532486d9c22315439192c105ea09a43e489b5141a29cc53b8a6f14ae172c09180a105b220fc73d85890b2e1064214857f1a4233fc2328033018621bc439886d17ee31b45808bf1092e32243f8823720e538467088a7e9d4304346748ea126ee543e31386ff0696196a9bbc78719d23a844ae81cb05de0a1468492750f4a570c2bf8d2119fe1b2c97c4ea18f0e33a476e81cb1d41455697e857f2876197433087a10e26455297ec79f0a3e2e7a84ac3e30066106484a4f438faa3d0c7e7522da1921f8c07d8356a19312b438b4ea19572375c5414e3395162a442828a849c232a4c1ae8f7c9baf278451c8a6d152e2b4c83e8aee99d31e1ca004cd18b4618346dd87db044a32846db950f06ad2c0e5818adc8a0b1b9475e41cb8f0e2064ae78cdb0396369c2c485a325a238ca0e5ccdb2b9e20640e585a31b761f6c6db8c97020203ec30f85051671072e40c810d0f7a072c601c8191f4e1c24aee87db0c522d84110821d17024ddc3ce41cb8f0e206408687bf05aa4b44ae781cb0b1216bc64b87dd064644fc539927d14ad143e3ce8f510a1d072e40c87db1d421f7c64b870f0a3e03ec3df87bd082a160c59c855d19a2135c26781cb08c91e1e08688050f7e0bbc6e988050ffe093c73683850f0e38443a985a31b7600346f58ce88f0f20143ff8dd3070a2c9408687bf25fa0bd473687bd2b8e0d641da8c030aba135423283e321923e9c3c383230b124e946eb8a7314ee29bc52b8d25245a3d6a6ebc8050f7e0b543ff83592a4647445308a59147a278c6eb88cea193374c26d95130b5e4322ae3cdd3100a1ffc12789eb1bee571aae0d5c11e0d577e1f98a70abbb40743848cb0abb712b432c55d982ea35ea86dc16f21b5575e391917aabab12d432c55d390221efa842c0a11dce22cc68690850549574632c865b287643caae3c385277a4cfc783800d2b831f344af50818dc61dc283ec3250246028416c908116e641f41ad88af116e31b45ec8e6b119a37a41ce8b0704be40d2ad8c4f51161520ea1d9475a9fa02e436f46b78d6e295a9e2c6271bc1384670887faa10b053484252ff8c521962937c41909ca1182885d10b14c947562c4927ca2172a8400d8a4c9eaf34242c04ef584420182684c2850a42147c8ea94551a113bce04780f9016138ce89f94332b8e29cc53b8a6f0d6f172c41f4647897212c43ce410d821a117c28c8afd0b521ed42a38cfd0a8603e40e38b152a61117e086845f0c8e1a7c3c385a30d6d1e1e402901d1f4e1ffc6e98ea10fb6147c37f8c31288e300c07d93b88d6f043432386a50d3e117c4028fa706463aec3539459242e1ffc1ac8dd30e3216245b087d9044249bc32f87a125720b549d286b70f0e29ec5588acb21022a3a3c3d27d1532291422c8ef28d6f299451e8a5b1dea2982323c10d08be2014a3a86470b4636ec4d582250f0e32841ab83b501f633a2323d47508be1adc97f86469273108c27a89388c8f043435688051ba6191c75087db0fbe1e8c6db822522161c5a323c10d05ea20143ff83850d5a374c12785ad16c23d5c60193c509b638cc2c3879f0f46191c66c4f5796c216bc127875328b62c547588f5700a6003472e822129054bfe08686b708be1ac440282fd2ad54b7e5229081149133a64028dd30fb61b1c2c1477b82ba4bfa35bcce908be04346e988050ef61adca3a87ff070a2c9401c8e111806136c26a95130b5a4f1471985870a3e528c96f87bb08c54e965288a7f14d22a4ca6582d72b614b7e22f810d100a1ffc3bd8dd328ea33a47088c0309b6544c2d693c51c660d6438c8f7d274a570453292df151d573653c8a3f14ae29bc9a88a7cab83043422f8dd30e322014a3a877b19d238443ff83591efa482c60184db2a2616b49e293a5149a29945658a8f2b9a41829d2d20b1c66161c8ea81830b124e94334894d17ee3494aceca630dca299a9e2ce3b2a914e9690585891c66161c8ea81830cd225347108bf712de34948d5d3a514793df69e28ab49c231ffc1c2824f06b23df43a98e19267e4ef48d5800d011242044c54ce98ef61adc22f810d100a1ffc6e9956919d241947cd83771806136c26a951316c21f6410f8e110f7600e423190c999c2147c0a44e1182520f0a3bdd475021a117c6e988050ffe093c35589eb0ef62d2c8648da90b5a16bc1918e10aad715743e05549802a1484a2385869c2338641c2933f277a36ac006898b0f464ae4490893b12120b54708547588be043440287ff1ba6573c4ae8c0309b6544c2d695031f9e35ec086845f100a573c4ae8dd30ffe300c26d95132a0651d2a89c8050ffe1f6c76395d0aa0716b45b08fcf0446) (ReplayFast.packedGroup 6 0x3e746488a7e9f3b1b8c5398c030df229e41828d6c9a031b8c40d8a83141a26d42ac91cb0c4629fc272872328021bfc53c877112de3b54710863d0e064c2484e4b518c1a0f042eb85c11f3a2d421d7c5590c460ebc3e04b519036168c3ed87df0646519c68087c915522d449e74d019036156437187c928022a5c37f8add1a022954a40c6b10f79472e2ac91caa79f2dcc54b53a996e62a3262ac6ff210602e436d48b793aa28b483e43c18c1a22dc53d93a90bbe178404593cf18aa0f029e7ca7b275217842ef808b14f62a3c5588a2913a22b2c697907d15c134be1c188d2916f183445b8d2f1f3b3b74a004d2f99b60f02612c37518490f0640885e10bbe0a5c76e90651f3a0f043af8d2e878355a476e947910220dd43fe824307820efc17e8c13069e45640c084ad1bbe4dc62c28e3b1bd53afe3fe8b2105e60b426ebc6a517bd31ce1b9951a98ab0dd44694b79801a004463948d3901a1d2c3fe48b78c1a2de445b8a7714e617045378a7f052e20fc2c488d31ef22a0c6eb9481279e31549fe4dd795064fcc17a82691bae3c1c1c384d9016a0b347c693fc9baf045c87c82cd269a121c9fe48d394ee29fc5378a730b8220fc2c485df0bc2201478387db0fbe1b8c191956b18a228fc13093711d7e279a45bc60d16f2234c45b82970f92375aa35cd17182a24d46dc53a5801a0044007893a9f772b6455283f31a2e2d54adc891a916f18342f085df16f2234c2e088051f763e9c191880528d63eec402956b274a0b645b9927d000222dc2c487cd1cd61f6c16186ff20fa2b329d2c297274a16243ed86ff27053eee4028fbb28d70224628946a9f772014ab58fbb2b4e2b244e68a2520f9569eac688b5116e2ddc3e68e6b193a0b0c83e8acd18a237327ddc29715b229449d28fbb1a01234e55a94670b82234a639c00f1315234e4028a87064a2ab4091956b148a52a463988d111a62abc7518e6b0bf616243ed86e30dfe377438d8ab2aad70bd4a31956a98e72a1c1928a45295231cc4f754638d624b1a5bcc60d0b822de453794632b4d56e66358fbb0c79569e53b8a73103220fc2c48da72801518e2ef85e1272e3c1a5bccb79052e475689f8f0390324b425bccc030c1a2de42f085df0b823c0c9cb80889e07203419294630aba3c0c3e086ad05aa475482f891b2b2f31b45b94b5196a222baa31c80d0d561efc16a902523aa2b2441f85890f9a369c56b51d5864a47543ed8da70dc63404a31558d864a2dca812c80d25a13c5e129902496f32de4601c8190d3e300c3de4b798b822abc40c8a87064a2ab416c812325a229145bc89ef0dc622dc3ed8e6b1e2d4dde2598512994344442ff460da6ee18344118ca119a94dde30685a303962a0454a8325156e2b8c51a89dd26ee2bb42848ae924be2bc4a4187190eaa1d4c8279515025e2dcc16c88b518da2c0446686671d5e476aa8ac47512e614844a7460d83962a04a8a860ca0b33edc3818b43206a4162381c6f10e0554563e48e6d15e118360e58a81052e1832a2fc7e72a295136142945ea4ef1bfca26518b8026462a7dfc2e524ed3aa640d8fbe85030a0475451a7852a469a9c3c5a9270d4d3e9a6934ea627045c98947d98fb23d8aa4dc76729353dde9b18f7699df207c9b58ce52525265e411899719de304aab0c74d101e554e3fd85d70c5a176c3fe811700d21a2403682470dc24f8c2568eb29b8f0b646e35531a6962d12a89cfd116893fa60408fe8853347c414c4d5185d235427a6c05b1e99535603b95b89303260403053b38a324eca830c2d920c12cbe0168b2ea317462c0714fbf8aaa3efa9ccc5a92731469e3d091a6882f0a1c20b54c1851e554a9c3d4c109890ede1db9386a69f044ca6a531380ea4d3a3ecc7d9262541e602f9078a3bf165c8ef51bf850e46fa140c2811d752c2ea048b0aa4e3017c93854e98a8254c2a1ac11728694d8600b93609bb3162c6ec529185b64a427ffcf771ffd3f863aa8fe0a9a71774ad3549b8cc65632a2dd45b08e94eb608b949a9d170a249d64bff8c4a3a2a4dbc519136d0eae1d58bfe9ee718d47b942af8c560abaa41c5d724a913162d49596892b12542624ddf8f3e377aa08c2eb28214de626e84349d5b01e475651ed892a47b250dc6251435433641190cc861b0c34a744f2787a23c9a8acc22522b142365a18d31160e423459e53778f9a1f2457489eb15e14b063bb85f3073549d6040808307394526330865d18621e7c314862b0b5e4de44af50838dfe420a306c60d0396277451a8ab715a229ac54a9143a0fa2bb27f4c5f31fd14236393818b0cd13abe39392af0cd1241e3928b068f0f2bb451a8adb0dca54821e6cfb72172055c4d4804d1a6223f41e6460d839604343b3878713d61be44838a8114e629dc5378a57150633042e582db12fa26146358bf718da39ac8eb8a0d136a1afc3068a790c4e420c32c814d07c63a8614e91430a51399e1af87350fe1241e0e5878713d61be43b3810d2856519c6748907211933a63e48a96920f428435f82db0f5a25f46358bf718da350c5ee9055029a420c3e48a390c1a2b723c3c78714fa1f14541880716961fec91f874b1e911e1e3c394d328d6241c67490a09c233abc4cc4ce99696386491f4907920e0b6c3d6897d18da350c829814d021a1eb44be8c6d17ba2fdc63587670f9a5004516860d15ae))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x43dc522944f05ae098489086f10f1e233c4b789990eee399c888812126911e3e39191210dde0b5c76a88971c4219044618c8f26120f1c3c75121a36e38e287bcab50e46172c7ddc4711332388468ccc89030631261468dca88e31fc40d6c359189106ae47d87a702d620147ce86e31dd606ac56b8ad5151a2b2456c871b18f22a7c69a8a4b1bba25bc710909c83571e9c0b588051f3a3bac37188fb060211c45338d23141226c45328a5d14c229645348d19147a46ac130896f12ee3b544388e21108e18fc6c689c70cd206b40d589e7212e0cd268cca651a4635b4a318a5a88e31e9c0b588051f3a3bac37188fb0ace34642388a8f15262a4438d8fbb1482398449f8ba9213b19a47f0c18317f13eee5478a9315221c6c6b68d35150911c623880c695eb048c050894510de4c7406146439dce21c44598dc688e334644028301213a233c49a895b12de2bd42388adf0c86293416b826126a23be46aa87210e3e13cc1978331144d190e32185950b2e34d455084f50a0a1de4390871f04be289a69ac80528c5190e4029463154214147dd8e2688e320147f086431a6a428427684f3010a17d42f885890b2e1f7c19190f70e364d443b98e7b135a097c23850f7949e0b5c62750a19df21dc438d8a4e8c87201469a9463137a190a815c2590ee53f86850946a9f77170481546438b2e165450a8aa30e361dcc3b8825f09da17c43214d359a4a244c5bb8ea7193a1c0c0918fe10c012bd64028ae115ce2bd42c487df06463eeca318a5105ae057471c8949117234d27ddc8051f762a94850c5c11ada40ae38c8dd295eb42845288e39127e251c4a48ba917b2301c45c905b14a228c44ec8af507ea2efc9b7902aa143518cadb509d9daa3b9c82d88050c7a0fcc84e8a152a41427671c9463140a548268cc80515622ad4559871b1a32482c4b7877128c611627f0c1230bf644442e0833123521ffa7ced5810fb534667108ab31dd21c6c54c9463241523f63b9877104be096468c46439cf611c642d804d084e229447e84710d8604d433486432a413466276871b160e444444f88a10146477c82d8d19092a24343618ba9026a2cfa7abcf57052a03749444f578eaa07cc7f08633090e1b82799c6671e6610a48114f339792199c822842707ed380673d8429126a25bc4cc91d91cce20c47998d3099f30df417a82cc91f71e9c0b588d39032380486e460d851a0b3467c82d28c0718cc47d445f83c20a7220ac41514ae183422f4415882a180c306c81b1d75180e20a845f9036168c3ef8fcf173a3bc40e585d905de34249b844158396175c850416b91a62a040b5942a87231bfc1a5950f242e197a0b5c8d30c1a29ac540816b1d760e445a487f30f9a2ba431386ff0fa22cb21c8c8d30c1a29ac540816b08be543c9e842bd96c216020b5c8d30c1a29ac55b8a811c622bb45688ae3146a277456d87cd15d2180c2e085c9082a0af40b58aa714a60b5427a83f312720e448908189174a2c1c0ad90348c07234c3068a6b15021f3457481bb15b62adc7188aed15a22b8c60f8aa7050a3e7420ac8d30c1a29ac7188aed057a157c01c86030b1211d420a416b82d60af617682bc8fa315b45b087d329ed105622f84148c0700e4469855f08be2b6c568860d14d62b8c55b8939154e180c23a8415976e10e403b84d709a25474235805d0829180e4ae8039050a16bc3e987d70c060afcab38ef30a4243bc2c384851f35180e0a6887512822cec1f18bb723ba11aa0b5c60302d61f449ed8f5682d725741428b610fae05ac15c460392ba0a146c089f5057621d431a8fcf0faa180a15ec95d2b860af27cec7f70bbe17845a48d0f0d6a157c01c8f9b28a61e927cdc6331a562eda3e8c285070a0b3215ec475050a0af43e893db0b02160c290848512e64ef416647d1aa2a0e1405a42bd857a0aec0b383551f9e54543e84eff97ee3bfa718c80726d62d849458da497d3189c87b48d38c1a234cae48be89bc71aac2ae4be994ae42840e58a570bbe17844088de3218a1ff43aa94f891a7072c30688d314ca3e7453281cb0bbe17845f4808a91a7072c30688d314ae3e740e585df0bc22fa478348d38c1a234c7cd4e25a8fe29b2469c8d303964fcc6b08c372141234e46981cb100a42748a18ebb12ba0a141778e311a12540c3d295270fbe389408280b0a2872014ab5509d8b82177c2f08805136228245308a5914d243146288d2314ce465484e8a3d04c239ec214842722863e9c19189e7119e38847e38b3ea28728248a18a62a3970bec35887bea2871b9438d8e7b1bba109c4b789751daa39ac6c6863f23ae205284ed46305ea3f563fb933b2a35234e46995cf23a9234e0e585e10bbe234c69780531761234e8628e1911a53e6e0e5860d14ba3e6c7ced3f31ac230da7cdc1cb0bbe17845bc8be9900a0e0c7ea824d0ff91836182860d17d2175ca1c4be9860a2a045f4942b10161f347cd8ae89a0341645834be9860a2adc5688a351502277454a860d2856450c5a4874b100e47da5a8cbe9268520a62d1881b0dfe1f6a1e0cadd0dfe2baa1d7c0d302150c1630683c10bae521c30683c10bae17542ec85c116a229cc5418f071a0220a42d194791dba55a49d88a79060a1b8c6098d6d09660ebc5384d0184522a0c53982970b46206c3ed87df044a0d5c07381011a0229c468b891f1602) (ReplayFast.packedGroup 6 0x213609182d90142069c31c884d123e248c58088770eca4072426cc23034e18e405082d9024634946868595180633e44a98c67018601fc01b83f9109a43ec81a85f1295628da134c22f026e1e9c0b58ee7182a38841348a8b1372296431c876517aa2a5c2e58d1719f2290489d8d251f763432134c22f026e1e9c0b58c1f1a8e21445368a611362282431c8269147a388489d8261182a172c2a884270852345c44b8ee702460b8c68c8fc71f8606dc05b852ca03b349468680c30b2a0fe2428c8511fd31e9c063816a90a308bc6a381370c72214460a8ee71846388443880a105b2048c6928d0d01861654a228fe91a2e334c2e58a549fd30fe489d8fc290a304dc11781a71c4221c4773863901420b640918d251a1a030c2ca944517920fe601b885107f13bb62118eec983f04dc60f8c0314d1307e3d3816b183e031a5f4c69f17d1307e1178c151dce308c6a38c1f1c4204dc31c8c03278628dc5288d251a2e43ec89d8fbb8b2a3f0a6a3c7a702d62f5409b4c1f8f4e05ac134ce2119f108d62f083810ffd08be09b87a702d62ac411a822f119e25bc4cc8d4704d125ae5c78d8684d308d41348aad150e2914130877709e6377452e863929522f541978331183e2ae2134caad04d225aa117c137046a08bc3d3816b1562351e391896b97aa2ae2238ca23222109a62e58470845f04dc3d3816b156208d45ea8ab92bae2a643528aad0b9638845438a5d0c7209a452282d704c244ec4b58aad0b962a1c50c89c1024608bc1978d190662307a68cc4f3290a4352117c39d11962fc41178b1a92d737743e2896b15662fc431386ff0fe219641ac84092a9509a609b87a702d62f541348ab899f3351c6244c1f9432270442d89610dea1afc9c44269851a0bd41348bc127112f5640289559f4e23ee80e920685470a3467c423598062ad20d6c5211cc506ae31382f504d2398a09bc7a702d623ec0d58137141226c45328a5d14c229645318a6914da426c2e58e7b035a24d48eb8e00835b26c45048e211912060c6248bd5147904de47d81ab0f4e05ac87b813715ba2b544e68a25151a2b249c895b315b2477c0d68a4b04c208d44b7899910de1dcc3e28e670fe21b8c56b911106b20804146937b16c2180c23f958725ca248211ac26105ae477c60a8e210aa244ec213822f133626744cf8ea31cd6211c3bb877323b22cdc8d1915f06be3fa2117ce6723b506b660f91df144a273456a8c150aa210a414682f5059a0d643f882d9024620fc4cf8595171e211c1cd4137a1ee23ec0d581ad151e2a5c54589b914222a4c83585cb1a3229040ae8d1b126a25bc4cc91d90fe208bc37881370146165c82d85fb122e03ac151413782ba172c73d842708522d0c6988b0728a2062411a8955026e2cf2117ce390ee21dcc4a3822f04ba301c82d91109a37172c73d84291daa3b9c71090592af534660d68a8f11f62a4c54581ab152e41ac2e587a71f7605aa60fc99908e1300608f85fa854722e415148fd926a25bc3bb825910de1734583918f171d21be4cc896f126a30042ff41ada1ee06ac0d6886f159623f4526815d05ae2b942e591df14522744896893523b2307c39587291a3218fc4a38949180e22e4050849720e534663788a26983f26644b782610b961fc43bb8ddd06be1bc48884c018fe20e3c3bb48fd95962b942e587a702d61f1456f91b7107d21be3d3816b018e06b487b81ab0f4e05ac4378c0111fa172c39191df183e346449a82c31c0130066118c011939346676a8897193a346450282d722d13466896864291fb0c042b389e11472295416b9105119e25bc47e86bf1a32172468d872722af219c5834d1b84c20b5c89087770dc617cc1ce839b06460d643f18f0f1b8a2d8268cc2d704c205748ef8d190e4e1c9468d91570e062d1268dc93f12922f6444e85510cca06ca68cd1df05ae44144b79121208a1bc4645c8651a6121be87b81ad03561e9c0b5886f1a3224d464585cb0e46477c60f82c3137a3802645c9e114722aa460f89450b9223b44758c6b17ee2ea482c8c8b1a362f2268cc8ef1c42251468c8aa8928b108c694486fa1ee06b40d587a702d60c042b3843b232a233c49a896f11fa21bc2e5872323be0b0c0008e0090df069c4f08a3901420b6409191d50b9225143938b071062212c01b80c310de2bd66358bf720b125162e4812305b2411457a86f1128a165c19892a8928b172409182d9014234c45a18831109a096401b8777018617c44a2886e95eb0b643b887730be2096457a51d5a8ae46de2c4828d05ea312430182cd0496064c017837b1e0123f64b7949b22da23f42e587c523be275470048fd92de526c8b6895b13c22bac37288fca32b10ec0d38ed5193a46542e58723034e190c7e8897122d9465651c8642835b43dc0d588fb0f4e05ac0d68a5105ae2b3c51b91df14622764577912d119e24d43e28ae7228646548d1902f093a128c4d751ab82464354a89519582ba0b5c71c8949117238a28a1c359051a3cdc9bd860316c21c1423f958725ca0062896c2d7220b22cc89641ad91f606ac87b8acf146e477c5709105119e24d44cc88fb035628dc5708aef1cce276456787a702d606b43f8873302463d6c86a832f2a2544160d38a3113b2305468b8642a1ef23ec0d587a702d62ac44e08a19155a2a1c5578ab9156a172c39191050876)) (q (ReplayFast.packedGroup 6 0x15f434c91a70f46147ca9f819f0ec24c346ef8319068a4b140c0419f8d06067c0a094b7212515f60e58b9b0ce64fe40d585151cc61e8c28f8435082654fca4a87611d4a4c346ef857d220a4b147dd54958d1227fc0a094b6a81719cc2bf9449006200b46908464a7f33d740e551a78f4a15fc2c0940b234d2e6e5cd87a326f61c1423f87e327f2160a5cdc7a5260e2e6c38387e29ebb0bd47ae49678c6218bc0468967003225e44c5892112761c74282543d95ba4e442a84e65962a3992a05c3d701b64bf63428b210d0141ce21783ff047d2f362ae8bcc9617147c00b8475289106ae0e5868d0c4a06ac03b8079060a45d48398431244e135497e948d1fb219cc2048b0b240e050a97ec62520b20654a0550738c4a5234839517589b6135c34050738ce615fc28f945525f90c1634184df0d0906ae0e5868d0c4a0c148ba9073078206aa839c68d0c4a41cc5b093b12aea0ffc8d387a4a0e748a406a8c312a9a19620d5ce810dfe420c83987d713ca06ac36f51758c4a4164839922901b60354a1e8c310322196441c9448a0e71bfc86592b50cb10c160e5868d0c4a0c14a4a9073078245d2a4ac1cb0c4a5236a468b60a0e71894339922901aa30c432d865920e65054a2a8684a453160c59c84a92bb545d637f95d0860b072c346862526c24164339830524521c548394305886a00bc34241cb860a04dc2eb81cb06fa359220ac38106fe0a8a182c1370f4e10541824d199a320aea20ac137292a45d420a54f7807211aaa4bc47b0975064603a807927ea05a40c85495826e10542ac881b0b461f7c1a392070a0e46caa46d5751cc5521e314862b00e15216314862b00e52c2e58583ff00e532a614a8ca8882b04dc3d38415060951ae1279467849a34b28f2d1e515b951467de8cc5274a2de400d90c4a88b088c0bf4ea5a61a3a942c053eb802e406a986c67303de0794914807091f723ec9954415826e43c420a48fb8022003400793a501164c344af4415826e1e9c47d8305860a105247dc1370b4623ea9e3c287242d4f0e31381ed0e021b7a47dd3eb278623ec09b881b0fbe1f6c90384ad278d50ae73e910ba2162b52624c28d05ea312403482cca78f0d0c2e08e23051a04dc2ec85d5278e161418494b9274e1f14a4b53eb826e4f4640d8e80a78f147c2909453136654e247dc137103623ec3ef53c3a75604da9d8c65d044619629d5c81b0b4636ec7ce8311068e481c2598b9d0c3e5504093537186da1ffa864c7df069e43249b8534993aa28b45a2531d939a28945a252a985fa209c35687bea51720743ec8310a5130e1ca8d48398c5620e290bd3eb063d482e3ce8793048609ea872c29321c912be2348467095e144a8fdca77155a2a2cac68a60a31f463c54851f795922b3c54e916b159947568ea8bb0a3bb29c494c8a3ea3ab01a461b51b780a609fa8cac2f523e502ce08380b29c9f0bd47274d5d8b0e35742c0518f959a4b2480785fea287119c1ea8bb6a25b2b345738aa3124a293a882c7e30976481a719ca931c662a3287bd59d14d141ce32c87e30806481a82cc5af16c230c480ec1730cb53fa611081809f77088c0c04f618486075a740ceeb1f3935f601782ce9a8f100c32c4d1990ea3bcc18f4cf9a6221f625d9cbb314a904de3d3816b026e300e1798c8690a305d49d0439395224b246274137872604dc3d3816b06860bbc6848f6887271e9c0b58137072621446014c1f9c6a1fc2601c2872af121463d3816b06860a1c17d93a1057605c44284393826e573c1c949d386f630da1c9c137072620144ae43938f4e05ac09b83930f3e18cc31a848c930321d40bd82211db112361a1848d2b06274a246cb610f361c144c04393891a1e9c0b58137180607d4009828706864b14745831f01aa2c541c9948d1af9300e3d3816b026e0a1c877860313a52f563858ee296eb31e45424b2781aa47ea428cef3082d1d6e9728966891b1e9c0b5813707820d0c14382ef091a436c15c93c7186203548df43c18c4e1bfc9e382698cbe071c32d41ab8aea0c7209bc1370f4e05ac0d58bd50f4e05ac5728c0304d20a343ad86270dfe2f0430190ef2a5615c423f921884d30a349d586270dfe2f0436d81f5260106ae09b87a702d609a40d542a380a62fe2134c71918062f541518aef1c6a189c37f826885472f5460187190c721c6c391949b0782189c134c2690db21b6ca1d81ed03ea2dd20d5c1370f4e05ac0d58a8b18062f5454b87c50b962a441348e7d150909a637f862717aa1a94841865907fe10245939207292906ae0d58fe8845f47140fc41ab8f4e05ac09b8bd504d2266409b87a702d606ac53685cb0f8a1fc453383590c4e1bfc14690ef26f6180cac3892e835706ac1348999045e04dc3d3816b054621422fac6e3126a233c2c485f507471f8c1918e80854725bc46782a30b9629544f18ddd04c2279c14683590dc60c8c18c87e313ca0e8c5b042a392de45b449a88cf23be0b64091883f0bfe4354000858909da2e3c3b990df073906ae09b87a702d62f5415181370f4e05ac53687c50356299a428cc0315de28dc3e287f122862b9a151c137054610ec2ae884d85ea3d82425c4f510950a8e117813704d225bc3d382a302d5212e5c787768547069c15180a105b2048c426890d122e2ea443b88b90eca0004061803710962cf433481311c51) (q (ReplayFast.packedGroup 6 0x3f561c192149a27105426287b9046b3afc11a8f2105451f0e28c8415294600ec3e186250d1a385c87793330f7e101480d8fd528151f0e28c841527da4b3ca518d770f8644dca74911b0a7615fc87c940d291a50543df92fd0fee3f723e1d3ed1a261f0aa46c5e10bbe170434d86930f6a3c849e880891b9a3ef49d28cc5001a520649280189e430e0c9224d13a91a344a3e1c4150a321f0c79094810bbe17848ea933ca9470a3c9cd5495833609faa46c7b515f93c8620a85190f863c84a40933d050a55c49cd8d7ca9030a448778675059d10564028414a827048c53b540ba77605cc0ec821f0cc14eee28c93baa7db0df46234fd58bbe17847ea53d18bbe178400853c1879e52c28c4c00d002200b27b0d1b716423d8262cc55718b13b6672885fe882b3b64628841515f9283e21184f52311105611a841524020a8a20acf57046a105450787fa882b1d4c20a539da26e1b7489b80c10dc12dd65498b7515213b6676c85df24d13b6676c911d0ebe1fec2f082a315f94e1606081c69db33b648fc5223a072131276cc075049e3b648b85211880a406c3dd933ca3ff465c18e51718a3216a430787df2072465c2a54ed99db243ba849c55729013b663d0901696eb2a3c5ba8a8a9d7f177c6404d77902235dc2ef8cce9aef3afc84987a11db2204400683750ffa2c846bb4bc38d4a2f0a75fced91022146475f85df23fe1fec26d8d4aa127424c28c93c0a12743bc76c85191d7e177c039848123fe352a75fced910220dcc75f4f9d86e60bcc5b541ad8d2606b276cc8110bc2484274cc7512445399621a92fc973f2e7c80d817900be103a6e5c19b1b95334640d8cd09bef45d41eb92fc9bab1d443704d65806200bc03893330d0e18b43b041498b0e15fc07e8148811b06ac0468805046902360d581cb011a1a4c40694131bee06b63a19092811b06ac0e5837d035a0234654880522e106b61be8d5a811b06ac1be828d039602340d685df05464c543db9244811b06ac0e5808d0bbe0a8c3ac8071034618bc3414a0f8bbe0a8a4c0c017001e10d43ac8a0e833f18c4149800f27c21d640cf49678332406a338c75900e210bc7b541ad83961a6434681ab035a19c46e941ad835a26040e581ab11a6259c0088dcd00da2de466293a500321c643a6850512bd259e0d58967039526060e581ab11a600344b3c7571ba5234e1bf8e9888672ab4a548ab4811b06b40d581cb04921e7c317862d0c4a023400c8979006200bc016898b00e201cc66286870e32141449d940b19c21194258851284934ccc1248e691d320042124c75708661a020d6c1ab1aca072c2eb880f190210520d5c1cb035606b431786310c5a092406d81171fb10926469824889a7068c3434249839606b431686310c5e1e84124836705e654cc6be80dd045d09260e581ad0c4a092434c84d312ce06ac9f98f01035a1e840e5862d0d3218944b3863103564fcc33a8b61068a3b6479a939d1f39134e0e581ad0f4206ac2ea84d301ba003490b881b0b46481c486cb9d25c9134e318862f2a5a0232124c1ab1cca375473281cb035a189431686310c5e1e843cf81ab049201e426984e100e61a1c06e8f01045e1624670819b058e26043df87d716c208044864e65839606b431686310c5e06ac2ea9203086a092612480691cca1a1a124c24921261a1c038824519510926aad8249195201c2901c55923cb206c3de4bdf8d26209c5ef4fd980ea01bc14a822e9c8b21d418f41ad91a606b2719c4dd09c21a020d6c1ab039638cc0d68e45002e0a4c9cd85791fb201d408b91770ec2067c90194949c8b072c0d681ab1cc6147ca9f93d11c893f6600781ef064239a4127869927d908be11783209c6706ac0e593951cc60684a0441aba75606aa5dbc039176d2e6e5cd8ab497af349455c442583da1bf436d41ab91a606aa189c425167906ae1898bd70f3e072c318862f00e603742c384d709b63484312867319c212ac2c4862d0f4201e40d58b61240e080476c8f35042a3d8c7ce890d0cea4e72486c687058e066c04c82b91fb24e2c04d91e5271614ac4898b7711e2243484c9069174a0fcc0ae863d270a1b94528490d97ee24cc4868bf11c661f144ea956d15cd2f5e0d58bd703960a4c3d2831303420c148e293f9061215cc9ce87dea7f3160c14985ad16c2481c986c1e9063d2f5e0d58313281206b43d28bd700e53a9628f8521266539a697e8069164a1a0a189c1cb261a1a6418986250c5a3a944b385ad1cd14c360e583130c4a18b4318862f1d4a16b467085131cd200b4018846512cd0c4e0d581cb13660c4a732c24f0ec10c4e0d683131cc61e8c28f953f005e4e747404313a666147c3d2930d062616bc2c38e6507ae09320d5c8d303554cce01780310d094c362bf858101b64bf41eb8030a5174a2c40e8c2ea38b136c26b8dbe9d4b19cc0e5879f0c5e18c431686251d4a259c34d940aa34f207418841ab839606ac8d387a10c5e18c403980dd0ce647145b051a7a91a06ac8d3807900ee147c505857ea34f19cc0e58d5b00e53eee55c8aa914da295400d8adc849b1a14340824d0ec115f699989fe835706ac0e593f90afa18bc318862d1d4a16b4a5185131cd2259c0188fd89d4b072c31686310c5e1e7c339857f2892259c0188d211fb115f6a46857c97371c74559457da7f206ac0e586731736) (ReplayFast.packedGroup 6 0x7bc057921526d202540a4854507060b349a082fea42b00542ef851924d6534424584ad242315146aecdb70fc502be0f785e1015e35749b451879bd656fa057d26b015e0414adf50d38d6a00e4232504d80ba101c05741ef8bc2177c0f782a28f1b18bc318807083df07bc1bf804f0f361f8c9038345068e101c3c68295207b4d1465441ef86fe3b1c0f78927850e4d1496241ef86fe17842ef804f124e40f4245920725ca07bc038503d8a32101c25693990b09249e00a83fd0f1a4e645c9404f924e503402740f58226200a06cc1772099013e06c814901ea249c81e804f021a14642d4950f08ea52c4705507f89ea52ac94b8c3b208a199c1168d31084220c206cd03d01b13e0638c8bc881b3013c493810d01ea14642d485810afe3e0423f80cf129e03640308b15141644dc057c0af24d540f649380f51f9741fc7c8c5a90e0e54127c0c5190b5210fc23a94b1081a512c8414f0190163f3277ec7252119329e77e82d293f72a3c5328edf14f527ce8028cc0924f03d428c85a9124e4d8c3ed87df162a03ec0828585226e49b2493c0f5062e16a42eb8149124e11fc2b184c5223627cc31390cb0ca2041423b49278b52158ca9a43178fe61fdc2d485e10a323d5c78090e527a20aac3d2937b1d9e1c1436e92e10b0903d618b940d01ea0c5c027814924d2201c49349538a3216a42bf858101aa124c5c3837d258a4f949cc4927954e2b8c5768ae915a213d42d4851908463ba44a98bc7088a0f8c705463782ee27ea07ac5a901e906b606d82a281eb03d40a48519124d03d60278149035a03d428c83170b0215fc06a86370a3244dca249543194e282e315816d0cb5249e81e8636835b05240d6958b29d2158c88d4477986201843f182210cb506b618b8149124e14642c0857f009e19cc06a80db1416502c24981ad06121e943f180c11c1506b65058319240e11dc0d6808a89270c3c24987e29ebf202c93449278292146418b857f00f225fc7054317a2b60c5a0f7c293001e07bc9f08318862f16a40a485d70a324e1418b85d7009e052428c88392b160f8c81d840525ca257c00c897912763f2c49343178b520c5c2f0804f242a37549b44df79d8e461a6eace3b1abb37acadf8f808c6f0524ac5454590163e4218bc5a90292013c2a283170f42357490a83d50c6e07bc18c814525da017c06085e10bbe40345e987f3288652e41414d5d8bc2177c9e8800f0c6d27e65748aed15b61b944fc43178292013c2a283170fe648545f9d00d0fbd15162f085df275a0dfc9f08b4901160034aa893a4862f48449b480d520764b941f18149009e175c28c87a5281647a418b93d108021b8c38b821f04a2060c2a289f9954e2ba45688aed18f22b8a2a2c7a912fa260c6358b010c7a2b5456c8b3f15ad06b69d2800f2aa101a606c8d5c809f14646fb804f0b3e175c60b8b1308ea3c4c089843500d2269a027c04f0b5237dc0d685451e26516c3a6862d0a322c4c95e84350ca21a022a2cdf70a322dfc3a6862d035a177c2f089f927663d7c21a89ff0ca20244935404f9bee06b428c804f1e26516ca588f130b524af2027cdf70e9a18b40d681490bbe17845f989f9009e1e142a290d28f0b1d343168dd5090e10d44d38069048a01643c286da9bab18b46ea8f71048e0162027c5df0bc237dc316874d13f22fcc0d68149009e506497e4df7a78250346fb862528364f040a485190b5215fcac5917512fd5236317863100dd52067d990baa83716a46fb86510a3218943d293c1035a160404a8d5f24d6033c70b80ae8ca319440e34df78b524f046fb940d901249a26fbc519278215fc89b81491c15151628c862f1bee3daca6883cf0a894f062d493c093fb1d640cc868313fa1a1a9d9c5df0bc2260431293b3080a434a9e0c1490bae06b428c9385a42a40f6a7494209f171b9481e87a8809f14649bc83cf07ae013a5f9c5df0bc201b2135c0ab1a2506b67c581ad278214642ef85e113022fcc2d5856d04d60a8c584c37f161201c2135c7430c5e4eb49e88c2b03ca09ac3c28251038e19ec1f04bf38bc2177c2eb81ad27821d0c0a4851917e601b49c28e0a97e7052428c8bf30f0a56529e0d3c11f15502e14982aaa78314649e093ed8c4a398a9e0c5df035a052435e92112836071c9c290e329c24f42908c1490bae48420d6c1ad1f17234c5c3837d051a1d5c7c582a2a767175c2f085df029218949d8865d21a64bf49d9817927a22e540cc9358835b17842ef82a30eb2068c0d68682a42b05242eb958aa423158c2624965a6be293a20acadb153e38ac56441498292259420a50d38bbe17847324f8d83321a1a6bbc1210731344e14393f1067e085418f49fd8c5e10d23e1c5fb0bee048488841ad8d0e18bc9bc4149882a1464a5181490c5a1d345bf90ef1cc627f42438f8d100a31420a4c519082a528c3e182f505de0524312868d21de484499941498f86105428c81ad226e344c0a485df0bc250546bb805d0b4e26dca9a94ad0f723c826bbc41125da54ec9e84149a26e4f04a58862f02924cfc3d287ff058a1edc3424d13a26e146420a94a31cc618bc97694b10b4e177c2f092e500e20a8a0d6c2ef05ea146420a94a31aee556468984c50f723afc79090d30b8217849e8800d011237347de93a5198a06b4a4050d3882a3c8475f851927761ffc02f805b21a5)))) (q (q (ReplayFast.packedGroup 6 0x105230cc7a912fa31ac3c68e2b0c32296a3c6caa51a3e2b6230cc7a912fa2fdc20a81ff1b410ebe22c8ab4861b2a9c5748aed15a22b6c55b8e27137e45aa0e6c5df0bc226049fa875903220ebc0e687f70496134c34886251f4e4d6c3d2830d086a0f5c2c244d38fbe37dc3ed43af8eb2177c2f0898113fa0ebc3128681282a406a1d7c5df0bc226049fa875903220ebc3d2862f086a134a1d7c5df0bc226049fa875903460eba0e6c5df0bc226043ac8191039a19443488625110e016c0fe828304cf068c12841cd8bbe17844c093f50eb2064435e8199075e07340cc87a50f1a18bc3f18db709161614069835704ce51f20e6c6bd03321d640e68251043207f20e6c6bd039a4c521d7c7a10d1210d41eb80150b0a461c92141918bc2177c1bf819103df2c84696419186fe11542ef8579032207bc1d7801501ba0a5465492e50916540425683150cc215144f243af86fe15e422a83af1cc515e65b0856f172511563d18579162e4fd21d7c1ef06fe1ff47c3802f0b821e84a4389f90f5225f44c1897b130a31ac65c8b0117b239ac10984f9286e4f54a0e905f0682475c1d792070faa0f5488294970af62c5c03843d587aa104a1d7c7e3073f1b8ca9041ef83220dfc2ef81ef002a32a421a82450d0d07be0c8878d1ba106462f085df03de260414986b30d7606445ae41ef86fe3e1c0f781c7243212eca4b857b00e22e8c8be4341956a2a647748ab085172b2c68b8a9c842747dc55641ef86fe1ff43ea81ef01ba3d1a0f7c37f0ffa1f549fa821318621acc3c68e6280d300540348daa83a31d2cacd41ad83460e7a017d15b005d05261c1819d051e0b4a04ac1d1131e0942027ca0922d22812017c02f0bae013c60b8553012a023c8c14095812a146401785d70b3e15fc23f804f229a305c23a81491efe07bc1a093da829300bc2eb8519012a167c0278c17229a15fc23f8475219e3dfa017c095009e06b4203802f0516052400985190b52253c1d7428b805e013c0d68407012a14642ef85e102920a2c055800d0eaa02642bd80d300c23eac11282231c7d0ebe05585a91e0254a47e7812b075e2c520a4c02f009e06b420383fd012a14642d495291eea26ea017c149005e004c04a85190b52253c7ac826b8eaa566a0a4c02f0bbe178400683830522052404a8f0104d6531221fcad91592292c82089e7151909ae01785df0bc20034148854481bf29dc6b58a6e805f013c0d683fd012a14640f7851904d616a42c081ad009e101c1fe80950292037c06a802e81bf01847c880de84d705240278095035a0ff428c826b005f3c04873890112f200bc4b9892f05562624169832506b24c1219fd15920c507be873806e835b16a40f780950a322c4c23a8581067e21a4274843f035a357c7ba806e887f01d47ab80de867f07bc9db43178d524a820f7c5e10bbe025402781490a3216a4262926d04d65344243847f03de0c5c4348b152a510c5e78083170c4e221c08290ca862f3e0c69090d31e02439c18b87a50da21b2c3f187db020a465c1ab87f729ea003218bc091055507be5bf862d0e9a0244155806d13fe11540f7426b862e3a0204ac04f0a3202542cf85d70aa6305c2bf826b12fe01dc28093ef0c3109ae04a8bfb009d0256027843f08160254135833f080e53a428c85a90b0215fc8988ec4887f0cfc13580950a3216a42c0843f01ea14642d484e9087e52346f0445ba69a0b4a19fc14904d64f4c027833f081609ac04a85190b5216047af857f12fe48b403b805b01be38ec19f8519012a16a42bf93e5009e09aca74911b08b6113c7af840b07c6052434394df06b2066c7d987af280a261c42387cd15ce2a446a88a4e8b4f354451e45098d1e18949d8433f8b5202549db40f5ab5603d2140c37f24fd09ae04a895284af076c361409582920a04574850902920a0402780950816146412b826b09d2421c6f0425782920a045a4837f009e0254205851919e62d3c14a825684d715bc2d385ab009e0a1c689826b067e485c29e8966850316a414049678bc2177c9e8800f165d095e99e856d0b56013c205837f290e2c249d8845504ad0a0604a8967009e102c274936305021fdc58c49678a320254027840b24d6433c2c285e10bbe0524a2c93630fee1fcc67989672422122c31487a513f64af476f93d1209a065c38d81831f6630ea76fca6714fa3b7c54852bd94d22a4c76f8a7ea4231c4c908504d8a32102c93590cf0b0a1e840488887209a016c245801703fa0b4412882ff23ff07340e2865c92cf1a3c66e8bff0272259a679c09526c61fdc027840b24d6146486785e10bbe20e467993d1001a502c1174cf3809e02549b187f7081633cc12291ff052a0b4a8ffc095009e102c93590cf232e2e2a679cca919e5259e347862517fe259c9134ec5aa523b1c38b8ec51ba947b61c182d297470a549a243c987922e8c8f64b098ade16acaaf8b0899e749ac86791fe812b16a404a41ef8f1a33ca057c78d015d02562f085df03de02549e8800d19eb003cae04095809e025467a828b09d202ac203936901a601846ead5291f9e418a67ac1ef0bc2013c9c392bd07fa4da422d844f00e233d46ea52bd8a32025430787f703de49aca68828505a61e940ce83df005d3e0e1eb8f82893f127c24c85f6a42b1a740cc86710c621a0a2a2c383268102be21783e0812b) (ReplayFast.packedGroup 6 0x37821f0c09512f62f6431687550b82154420c90d0862b28fca14921e861b1bfc5ff82cb0869025604a88a9012a0c3418a945910160dd42f085df23f2514c590824305a2335483283b7219245641df431590160dd419e85790fbd0c369068095a72e0252141c7cd14dd096e3e68a7a84231f3453941dd950229bc4f98a56815f46d46c34095805e02540e588051e410256057802f03ba05ac1bf8455012a084414387a507c2421a108cae3005e2bb4574816b06fe09446358adb0dca18fc0a6828283bb0254057802f0b82077455987a913aa28b45738acd15222b7c4c1897b130a261c61a8b0117b239ac423855123ae10a4213828507060b34169854505aa060c52783932592342c86a908c83bb02bc04a802f045217041868ab513b22b3c5498ae10f5225f44c1897b130a261c61a8b0117b239ac4238bbf23ae0a141c182cd062a0b4c2a282d514fe060c528812323560774685915f04b6359c108430d815e02542e0830d0f5225ec5ec8987108e26147358983160230d4114828507060b34169854505aa060c59f8b41151e29348eb8e09024609840d985951bd252941058a2687c30374625430d815e02540178ab10f52260c5808b3f03060c3218ac37f124d0c3614291ec85070dfc22a802f18964a8c18a9492815f02bc04a426d883e25aa0feca7126be28fa057c2851fa902560178095015e2ba45688a6b152a05ac1bf845515da2b8c0178ab70b82477c12881fd032109464a6832a832331ac3c340af812a00bc2e08567015e064457387cd14fe0dfc22a81fd851a10520c8c30d012a00bc18e94db0ace17040c880af0f5225f44c1897b130a2fdc5808bd91cd6308c2a882c304da07f4548907d14f907f620c802f0bc2177c2368b3f0f9a060c1c182d105a60524a2987a1052224041ff83e10ada221c02d81fd050609443f98fa706464f9a141d1ff050511b6547907d14f50c76a918a72861b0dfc04a87a913062c041868d2314ca0c74334430d8b821ea44c28e6b058625ec5ec8095061a2b7c2a88429060208a43f3856722ad10563d2903d290d0c3601780950ace170405787a913062c041bf830d06270cac547430d86fe0b6c22a828d0f4a521c06e921701320c8c9b240af84520c4c0cf87a9130a39ac161898316023a8c4be8c6b015e297453389b114c2348cace8a5914ca298c6638669208a1d948eb825f1d562cda057c7a9130a39ac161897b17b2260c580897d18da2fdc63580af156627545668a9115ae2b7c53e864b20b60b6c1e640af8f52261473582c313062c0475180af061a1f3453c430d8f5225f45fb8c6b187e35bc18694da86271ea44c28e6b12f62f644c18b0112fa2fdc635822906fe0c4c55a89d9159e2b9c5348ad915c2416c7db8bbf145e544a189c7a9130a39ac161897b13063a8c1898a5d14ce26c45308d2314b229945318cc7208a2c6c8eb8429171d0c4e3d4897b17b225f45fb8c6b06262acc5668ad715be416c2a8870308523edc9a443138f52261473582c313062c0475180af06262b54195cb3f063b060c6964313987e1ea44be8c6b1ade2fdc063830da0b626a2057caad150e2abc55882db23ce1c6c7994095812a4f4c04a8759032200bc05781a317fd02be057819f95ce1f3453f40af8b821ea44c28e6b05861d64057857b033e09b653382678f9a295a0cfc7a912f62f644be8c6d17ee08a40cf89d515ae29f4325905b0aa2055c0af8fb71a622d0c1898b06833f1ea44bd8bd9045210544c18ea312fa31b47d9819f139a29e45468a4b23be0cac97b91110e3e40420cfcc3f0f9a3562057c7a9130a39ac4be8c6b045227045568ab3150e2974557830d145e1f0a04ac759032217041bf8579033e02bc5748aed15a229ac54a8adb04ce2bb456d86e5005e2adc54a8a6b146a27741bf87590876294c34e92150332037414a8ca925ca485c0ed898d08da0c8c04a82d50c86048c467893512b617fc1ce876d0d85099e730815d05ae098449f894917b222740d981830aa21064aa78688833f0dfc22a85e10bbe1a3c0cf8671052a3852057c02f0eb2064411485c10f5225f44bd898518d62fdc6368bd91cd60b0c0578ab513b22b3c5738a9314d22b642a88fb720b60b6c51784192ae609b430c8a50815f00bc2e087a912f62f644be8c6d0eb20644133830d015e2a445338ad70aa2106418e8a4f0c331a747c6431d85b609b60ae826d0a4e252a057c5c10f5225ec5ec837f0eb217842ef80af033e19c46548245063902be01785c1061a02bc3d4897d17ee31ac6b78d0d14c502be1bf84550eb20f8c05794ba8af725ec5ec897d18d6073420ac69d03320c762a884190d0d0c363d4897b17b225f4635843b13822acc5438a5d155e0b6c8f381f1187e00160ab90fb0009099e2e087a906fe1d640c885e10bbe099c0cf86711952091434384192009099e0c8875906fe00bca4e83e3015e1154a5d40af88aa1e8414a829300e210bc05786890af611ec1229207063907365668ac914c239845244191805e17040c881cd02d64e3c3d4898312f62c045ec943727aa507419292630681073601785c1039a16241868b6104ce18943ac8dd084cf189438a87590ca21a4432f822113ca086c7d387f704cd0c3618687a9293a25f44bd898518d62f647358213058617dc80783af125e105430c492f954a409c2a844158dca)) (q (ReplayFast.packedGroup 6 0x2abc3728c3f231a3f7c52e9323148a09847df8ef924ae1c84888467194e629dc53e867114f11416374825d0ee50926312800d001e01b412487190d1e14123b6c6250d22416491480cf1862357423b46cb8b921542338c7af130e211c61f918d12fa31ac37291f11b1a4d2c4bd8bd913063a8c5fb92510ce22d0c3908861160d19c63728f8b24f21dca30cc00d002233d22efc1ef14f915ee04a8161170e0df414687570546036c6ad822e8af34944a98456d81364a8a282c00f0c4a413c0448dcd00224e9473280190f5213d434889831f7a3a8c8084455954e0fcc56d43d596f23734008800f274a33144af850500310586017816107aa072a141ca2105050f863659106857b296c6948a6285072b245988a60849729cc53b8a791a5229c20f7ca7122d629e20e8cba102e601820b0c09507aa07440f782bd021a0584a2c824b048f0a0c5484161857a02540e881ef02c22a4c53f890f270505861ea83e1057a02540e881ef04d60254123802f02d61ea44be8bf71846260c5808229012a11542b6871b167e05847368a8c8adb39b454744559cda2a2a15ec09507aa07440f78f5706fe0af454a8a9315221ea44c18b0106250af61bf880b0ffd091e7368a9082c31ea44c18ea322da25f45fb8c6b187e1b946c681310ee606a4102826310aa22ac82d888902c107be1ea809503de043422a824b048e067a125c07500f21d5431386ff1e825364a769327281e4fd415e4247805e0f540f7816b08aa15b404a810d071201e412887a912fa260c6368ea3186a15e43e68247029a192c0ba817702de293c5b093f52b360e0c14282e504c206e43d2857f0e32537c94b80331a5634842328aa2848f0f8403c809522920f8c4bf8e9d0b1215fc3cf87a327ea377c401824b048e052a2bcc02f07aa05ac3d489831602025408688bd14fa2cfc726818308320e0cacd807500f200bc16994530522352c69093e51bf915b6017816b012a043453b87a912fa31b4a6d950f210640845304455812a09ac22a430d98460c34583445583de067c1ea802f07c207bc0b5809504a215e42b6807500f2566c1c184548adb1ea44c18b0112f62f645df897d17ee308c63582290ad915e601783d503de05ac3d48983160225ec5ec8251177e25f47518c6b04521c6c59f916d00ce22443e68a790dca3aac7df818c84a3096c56f419195c62bb41288bf720b60642236d0e9109507be1bf807500f207bc236456d945a2b345738ad71a02299a236c0952b351156142900a882b34849ab43e187c200bc04a959b0eaa0c721f0c3d5005e2ac404a8f5715660dfc1f08ab5156e0cae3d4898316020caa1f0c74b100e20021eac09525590c36928828ba6962e3c5a18327072d054e312925c812b00bc2ef85e1012a4f44029800d001e00c40a981cb011a269cae041a38d1a189497e4153812a177c2f08b49001e4f44006802f16f20a8c7838153003238c4862943119b602220a9c0950bbe17846e68b4902a6022c00793d1001a00c40168053005e17043b387a912f62f6468b93a503460224a2c80570d6a06b62af84ae834700bc2ef85e116f20a8c783800f27a2003446c80530f9a257c22a90c512ba0a143fb82d2833b43146058fbc82a702549e885e10bbe003400780530062269c4af82a302571f347834095812a04ac01781cb02a6201402c41998c5a1a6c74c4153805e072c31687550bc2177c12582471cd2269c37086991ae104ae04a890f012a0c3404a8f57005e06640b585df0b82054c3d086271a561ea44bd8bd902562a3c68b8a850a8a1ad40ce412b812a00bc0cc81a302a6189c31a863300e23d5c0b587a9130625ec5ec89850f420e0c62887d123a6170473582c3186a25f45fb85df1a561784166854505a60b5435a8183035a475c14583e10abe04ac01c8f9b1f0e0f5497c8b150faa034c053810a851729fc53d8a79147e109c7db8261102a06ca0d6c6b50f5225ec5ec828b033b157c01c914282a7068c04a8f57005e06640b582290b821ea44be897b130a31b45ec8e6b05860e0c0ce81ad082a2a2c4dc8a8f14b21544214856d160e476c5dc8e2902a640d220ac095033a00bc2e08f5702d62ca41f0c383005e1ea44c28e6b0586261c423897d17ee3d5c61183e1082a10a42b6846d14d2532c931456d85aa4cec7d9446da3ae08a45838e090246165481a8b8f064e0e7222ac7a912fa2fdc611907c882b1ea44be8bf7184621cc57043e18f5225f463691fa83bb1bfc8b09082835b02540178199033a17047ab816b0f52261473582c30d7e08a43f3856714f607742149156834702547ab802f033205ac11485df150e2ac4539838303461e8431386331a561ea44be898318da2c046538423035a2a6468786b50abe2eda0d1c02f04523d5c5398a87033a1ea44be81a318da06b20cecc510fa20e0c3aa8b2d050a10548778603033a26ea0d6c423153228644e08a5d1a8605348ed8157029e2abc52286a92105068e4bd8bd923a5066604a87550bc2177c3168199035a068c3c28682861b1d544038b5083330f8457680951eae2a0454a8ad10c5a1d542ef8c5103460e0c4ed87d1061a2b6c0cc8a5304c2105453583252269066604a81a30eaa276c20c83831eae2a040178ab715a23b440cc8a6b11da0c94acb41998c5a3a640cc93590d3a2b6c6948aa687c30f843d44415a986) (q (ReplayFast.packedGroup 6 0x308c1958dcd0cd2199c0c18419047e116a195c0950ffe05840368acb14f6022c56a832b0af21e7c31a86d107c2253cad08b608af327ac5708e6d0af211fc36385f51bc215c4a9445f594f62a3c51488728af315e42c385830ca64c022bcc0cf269e2c5436f432b9cda2a3c514851f08ea18cc2c485291bc229940ff8d42862700bc095809513d6058403687a9130e211c4c18b011d4625f4636825104ce1c645568ab516f22ac455783850cd241140c1866708b600bc7368a8713d62ad45398a191382147c23a86330b122d8416882011bc20b5452e83251d5e0cb48d28e0884cf02540b0806d021a27ac017880328b609249de83850872003404587a9130632e418982671b9a00345bc9189124210544a293a48627352c3cf86e113d23c7a036cf130e9a18b41c2806c847f11d411f85891d3d099e3138c5484b71bfc7e4865118a909460958161012a0df414692011e6e4dec1518b6108fe036c2c142478336015a0fdc385267e00346be41ad94ee2a2c6a18a60832318c44fa412b812a39b4095802f02c207ec0b58095170e21b41be878514d6099c26a84db051a2adc0c886cb0f3e33649fc80d50ae630c488286512b32196a0c8c37d15d20644568412b82c202540d6824702562a4c91f8b4b16f9091e573923f16960e149de933f001a257a095c1fb035a02540958b4b033e06b404a81fb02562d2c123802f02c22e1c1be87190f0a29a4660898316024272095c09502c2094412d923f070a04aa12dc249280d09465c3837d247e1d7a123cadf0c96096a0d6c313048e00bc0fd831304a202540b0810d035a12f4a6d88870f52261c42389831d4615e45168a7d0f0e222431b85f510060d6497a832b0fa2293c448cddd21be40623e8cebb05da1f42195c7270f52261c42389831d460cac239849109e642847e795d8911300bc04a81fb062604341288161035a12f4a6d88870af229f43c387a913062c0456b888906b24bd43d4897d17ee3edc5168c23130e211c9288b8f26fd22264018d49027d1e1ea188a668af312f43d4897d17ee308c4c3884713062c047518095021a1d9c38d8b3f0af6060c3e6938f1112224475d85f50f0e200c51f915106b20b949b786e70af122463b38a790dca302c8a848898f9a295c25e94db0f52260c580871b0eca3a8c2bd916d12fa2fdc611905b0a0a1b9c8464887805e0c4c18e47d182ea1e1c8aa47c3a4ae44422facebb050a00bc2fa8b610b5e16b43eb8177289a0afc0479548835b1d9c3af8803070a4ef499f800d231200c44af8bed035a24ea3c3c1751e8635ea31bcebb0b122d843e986371d3917d626d94d50afd0cae4c3884712fa2fdc186431386fa07ec3d4898316020cac1898a90865700bc0fd816106fa1d9c04a8b870f0a1e1c2fa87190f52260c58087651d4645b44be8bf70ebe12f426a84db051a0cac55989d514ce416c28286e30f861b2c66c93f90ae61f8c8829207092210244258aa28f871ea44be8bf720b627544c18b0118d62b5c3818fb721190cae01781fb02c20df43c2832b0be91b2e3d286cb0b0d1e1e3d4898316020a341be8b67168117d63b38161012a2e1c3af84bd0e3200bc5588acb15be2a3c9b685f514c91e161a192c51896035406e813f2ace05043b6c21503f117d63d7897d17ee416c4c18ea318be28a44e885050dce2e3c3bb8d250be217d2365c0dd2909099e3af8267209d192e9968ae08b4f10a4365457b84be1ba43b94505a2da308c3b9877124a62e3a133c381100507ee04a8e6d012a37ec2bd81fb033d09261c293bd267e505a0fdc57b27a615ec0fd824683fb165c04f852a83f7192c0fd82e703f907ee31290ef0af602546fd81611c2e147c0fd940900de09220fdc2850c4a00bc0d0816f02963d340fd41fd8af600bc0fe8ab313aa28b45668a7d20fa299a0fec02f0f5e261c423864b0af602546fd816103fa01dc1c2876d10061c643c282670a0a169c52b45058f5e261c423850504c23fdca09839a8a0b4b7c51f426784ce1ebc4c18ea30f0e4044282943113063a8c6ee86e304c230d44be8bf70c4a29dc4da905b23ba444434782370cb605340d94787947e29244d68a0520f91e163d78987108e261473589831d4625f463689c1155a29cc52e8a450f0a0c94130903320220d6ca40839d222217cc89141fd8f5e261c42389831d4625f45fb8249097a1d5c401922706b24d2c338878503fa295c5308a5b147a4d7c94c86e70e420c320fec7af130e211c9a589831d4625f45fb878704c23fdc80c9257184629dc19781fd23ba1b9c3908b448f0f1f3451f478594e629747fb8a448ce3066c9ac464b85ce00bc2bd80951bf605843d7897d130631ac5fb8ea30c9618641c288030e3219c4a9187850f9a2b3445b8a671da21f0a3c2c7af070a200c38c8987108e260c751897d17ee0d6c3e689d5159a2b5c45b8a671da2293cadd8fbf0de24444090924f189d19c65398a77136a283453e8a790dca36347c591510ee613b47688b8f20b6295a325c02f0af602546fd875710060d6433887850c961e1c99187cd0f8747d452747878f5e261c423934b12fa2fdc6358acd04262b249288787187e479c6c695571491192e3d78987108e4d2c25e897d18da2fdca6d87cd13aa2b5c533864b24a2055c94a95bd2b5d1e1e0cd90a68f0b1ebc4c3884713063a8c4e08aad1566) (ReplayFast.packedGroup 6 0x25ce0468fac92d74b24548496783420b3a4afc79f0a3e148499981951fdd256e14387a5273618bc4c448f9850e206486e83430fba325ca3880fd1c89031606287450345238647c80c28993236c4708831009a1324a554953832e45924a7c7c50f8e2b024a2c293261924eea678060925f446c2d490d8924f1bbc72f490f8fbe1c1c67248ed8d822b1a45ec8eb116f2f6436048b584c222d461a82ac915715548f248a9829a0a92444c8b316e62ae2443c58f180106a631f87731d5608140d4932890e73bc43f1834d105921b63ee87db068a33923e8d15925b91e1e34d87be8f0b026c4fa470da91614b237ec52d15711b463128c4315fe0dc459246cb885e0ffc232464b80c230c477145e58bca00bc2f54637897216fa30cc02f008517d60b3819303a9178601785e51001095612a835b2281175e312868f0cb115e614280ad00ba0bbc67f445f90d202b402e90391f9e1ee415d445b85f23e8a21cc5ef1f5a212221ac34d103a1f7220ac81b0fba1f6c1f0c5b71f9d0f5617a928303950f368ca92fb0ab2072c55c8ad31bb22b1a1daca6d15060ed454b832503962ae49e78c6d119a360c54b82d902462bbc830839d06b20984168819b14a90ed640e947915fa072c55c92a5185e2c0a1cfc287057644f4056822300c10e464d4852c86571e84a3043138fe65692186c6270e02197c0bb816f1f2a12ac03042bd8a7e03e48678b1525f108d640f9224835b16a42d98a750b8e29da0b0d593264d04ce927829e80db2ae47988adc805f04cc03685d7005e072c046956119a104ce036823502661d4ca414133826608d403685d702c230e40d642838dfa31343ca4267843e08941df41ad846a05840d6426582ee196a0d6c06d0bae06b43ff826704ca2304044426580da175c01785a312ba06b43ff826504ce3c1c5bc94312189099e03685a32906332c9ee42659dd63f143f0425b802253ea0cec053033905ae92991c30942128c028413382d6413c0b0813284a30df43ff424b80220034007895e84930ba4520423582c209240b5806d0bae08d412583b524621862125c24902d60a8c03685d70ffe168ca4184db27720c246dd4235849201b42d1816b0bae3afc11a800d1b7637ac2c18b9d1671092603685d70ffe168c08993dd173a51b211fd053166106b603685d72906093c3ff416b80da175c0b083830ffd0586404806c826717845bd412b8e9647e2086c69b1b8502561eb843480db025403688050ffe0e14086802f00da072c04a8dd30e9a1c644028c811bf602340b0800d00a6003c8c481a307aa1a6420a86850f3e352a086c02f00da025440287ff0396374c1c28b94819f1c343cb40c58c4a1a2c340406d82c20254017812b04a2033c568816b1e261d3431687fb00da12147a79519021a1b8457681850d1210642188aa7090a1b840ed8359150200bc55b890f026608fc3e98a951a5229ac9dc88ed064a0314a6e406d8256094404a802f019e05ac0b0806c8267096c56d411b97ee31b422f8528821b121431682652a323dc40c28682819f04ac067810d0c4e1bfc7a9410d812a05840958251019e08fc3a9890f100600bc08d810d0f5225f45fb8c6b012a058411f890f13d61afc3f38567049204cc5458a11151a296482d81ad0f3e44ac58941ad873e3d4a099c7a912fa2fdc6118987108e25ec5ec8983160231b46358985012a058411f875310060d6448784bd13d61afc2b381ad049604cc5188ad914d20b6c82d83cd1a8504ce4f584bd0ea6243c4018359047e1ea44be8bf7130e211c1258c23110631b42b381331412298c173897d17ee3edc6118987108e260c580875310060d6425e925104ce1b8c3788f530f3e2c4c2c4852907da4232133c97d17ee3edc4c3884713063a9c186413385b6416c1928d432b5e4a549a5825920e22c1c099887b01920c0a125cc2314522b8456a936d14ca3edc928832a835b28845678ac9035a29840af82db20aa2cc4377863b06163a72124c7a912fa2fdc6118c6b14ee283453f8a7914ae3edc381905b191508fe3a9848510061feca2d945d00ee08fc3cf83e11626161c36e87d727b602e415f423f890a1d4c03b95190dc243bc5b080b9277e4ee2086ca730f52261c42383590219046e017812b019e1d4c04a8251121e121440187fb28b651741ac807713d605843168f4f2a321b8488486e3162a1f4c0ed8f1f0172061429080e7277236fc9df80c5083210c43d4897d1306261c63588831972211c16782d51efa092c0868283057a0c0c1928a8d1a3e2a12086caad150e3f7c52e40cf82560254128802f02c201b40868267047e189c37f91eb0cb2102465887f5005e39b4036862707220434841814d04921bfc8f5865908120f8c3d48e9d12fa162463690cb08ee046c0678101023109265398a871666297211fc12b04a2099c38c809502c201b473689eb0f5225f44c1897b130e2fdc7518bd9108e0c4c611823f06b209243fa838522da25747838dcd011602246628e190b4e3edc82d832b971e56ba11fc12b012a27ac0b0806d0f5225f45fb83131846260c5808cb918da09441338719021a0cac22d823f087215e49a6871916d115e60b08095005e0034029800f198a514c1699189003225146a5841513d908fe3d48983160231dc11f445b825602540b087a913062c0412882670e3225f45fb8c6d0626))))) (q (q (q (ReplayFast.packedGroup 6 0x345a021c00f002200343dd898b00ae3ef4016904f05464cac37d808905ca1ecc4c18b0126121f24480828d0f8e23fc4bd8bf10f8a092c4c28e6b12fa2fdc46c88c900a64e940218dcd0bca172c3f8872304b60b4c37c8fc50fc616246ba8891893e14a2021c663054600b4006800f00224cac3e388ff00861f2448080570df61f1412585a311221be440f850d0fc20d149054891801e004400682a326561f1c47f85a3005a413c02b8fbd0df6022417287b3130e211c4c18ea300321c8c44847bb8022003400782a326561f2448087c711fe00b482780571f7a1bec04482e50f6625ec5f887c5049614647c88e81260e17042f287f1103e542237dc00d001e0044151932b0f8e23fc4eb899d12020cf43dd86fa93af0a8c357932a933b0a8ca32490f901226ac1f087dc87cf1bfc31390f480af015c0d1c2a32655067661887150dfe0d1c78e40c5818a21b202bc00f001a00444878019034625ec5f883e71b9a015c0188053033a1f1412589db01161c8c47d87c90b821f1c48088ff051a267479b94af1e2926762d187e7070e003c008800d0062014c4ed808b0e4623ec2e08fc50fc62c543838b26833b003c0068011121e068c4bd8bf112fa31b41f38dcd005a413c02b80890fce069c01888d900a61c643b087630f9223ec3168aff120217043e3819d12420a3447f82db05a6168c7e28e630fc61464371823f1315243e1f38dcd0022003c00687c921e224021f3c02d209e1ea43e2824b001a003c00887c711fe243c3f5802d0fce015c04485cb287e261c42389851cd61c640188053051a276c04580430e46096c37c8d7d05aa048c1cd83e70bfd243e2e588fb1332317c0d149098686576247dc7e700a650fc3f8881186b234b23ddc7050b5a1f8a02bc05726560044007800d259a28023c1cb150fc5015e02980568ebf162c7da46af8f8a092a231c2790d5e3b920d1c02d0f52413a062cb5f121d00b6231802d1b9a206c151932b034602240168dcd001e003400880c50032014c3af8fbd1632275c3c187c912020a3416983590f8e1fc447f85c127551e0e16b801904c226644cf8ee7108e440c480828d05a60d641cb83230fbe3aa42c48d2513151d7e15181a305ea2c6229ac2f50f0d118e8ea90c485570bd43e042a3805e287c007800d00220a8c68141a3834600b48bc8dcc834700b46e6800f0022003401885550ab2118c29a932b0556068c34d91d528a114d623187bb18e5118e0298825018a0044007800d26563594155c02d1b9a15540e592d8805b03140078011001a00c401685ef0bca1e0c9d288110556022c34c84af08c6527c04442ab90221e0c9d285ef018a003c008800d006200b40298663055612bc231808900ae3e72155c66310221e0c9d286b10556118c7ce808888c720440178a1f001e00440068783274a155c4c5858b0b86014c47d42ab8022003c0068783274a1a9449086b11f7a198c40885ef0bca031400c88051ba61ffc3e0875f06b20b54231890919c214d42a085bd05563f347028eb1011241e41918261072e4314466815d1c792426007800d0022031400c87db0fbe3bc47bd86e306464314515808888c700c40168b2f08c61c1425887da91f720fc9ec4811801a003c00880c50f064e9447d8811011523ee34c8d6490234cac2f785e50cc60044007800d0f8e1f143e488ff049624047e581ca8f07003c0068011018a00643c1808b102227cc9954811801e003400880c500321e0c04584f50bde17940178a1f0b861b0448f8c151d4624d42fb8589100a374c3ed871921011e0e007800d00220314016878312121a6c6b291fd05ea46da3c1c00f001a004406280190062068c49085ef0bca1e0c995802f143e170c492808910224dc46814783806a003c0068011018a006401881a3124213d446c88c90b96275c492808911f61e0c82583f1162e266c4ce8ea31cd652ac3bb90eb1fcd2c5e2e587f10f920d6494589008f07172c27a88eb197223bc5f8893712de1fc487594ab208a1ddc5a1878291f74b8c47590be904b0bcc406c37305a115f63499036818b00440078053001a03141798c8705a224041b99464818b03142be8825101a43c4008800f001a014c1c382ab05a52036008800f001a00bc594457d8bca15f461e802f101a4b9c979824a8afb03149958819223a4b62062c819001e0044006898b165a2c6417a932b0112014c5d890c5006200b447d80c50d2651442be8b170f42373416985cb070e20fc2c490dc91f74cac0078011001a262c04581cb143e174447d80a1001e00440068031005a303c21193a5162e20fc6e648fb8396287c0078011001a262c018802d0b12162c6e68da711f62c5e2ac8b16965b0044007800d005e2034594d2e71a06287a592c5b31b4d2c66008800f001a35f41469288962f1aac8e742259a4e16cc11289aa9627141c7b64b098b66151a581c7091b4927fe2a985b3214927f602d81ed1fad27ee4108f5493f30bec6c149f388463b2c64744258c5a1cec21245b18b623c424f6c285201127ae2c589bf8b8e20fa4ddc957086a26b67638636931f12d415f94710a8216fa4c4d159021218cc32f84b507a23fd4030475b85961d6a33bc02f15122b0c33b8ac0930328740178a38917b22f4776497984c213d401a81230c0224d449b889711de3a8c6ff84490cca4a5a328c6512ab1) (ReplayFast.packedGroup 6 0x256e0cd869712611d163a38745001d24c631691989243205c9044901a9a24dcc2c248ff8aa6429247dc2ed2b2238143cd48d98f921f3c464ca97005e2a22428c7c914dd1ee63548c9a8ed7003c2ed8c388da721b461885b9068e1f7a357c5d1274515ae61a8cb91bfe3d2c223455b8c4e1bfc3ed86590a4712d4658451785ea293a274c76b073912361c2800e88bf1f7c2dc8eb082d70a5c192829d02d65634a2743cd9512453c523416ba7522aba058ce050a6e4982045c343050e02c41e684e90d5e022c22f80b10026201440d8287068605ac7798093014e0c7c257848d00c22c543cd84ab09621e94369851685470a8c3f845179f5a178c4e98bb123aa060c27184191bde1542274c08b0cc602c4143834309d2485c00988510ab513a61a182870162023c04444af850e0d0c18f841700b6123602f82190b7e1e6a0b5c45f0162004c357881b050e0d0c4e7805f00b616fc6ea408b811605ac05886af050e0d0c28e80ab1c7e0aec0bb87b903af38142a3416b86860a1c058808b00260bbc15c82bb02ee3bcc0498bc1082d022e357881b100a117c7d680b1050e0d0c0b581d715a62b1c09183cd1572162c04585fa88bf02c400a80130d5e20140d58519102219cc97284e9091a40ea0ebc1d7050e0f36055808884b7098417181b283af0a1c3e38abf05de4c8c68c82b881631abc40c880510360a1c1a1856b0f36075c046825b05de0ae415d809b01623bcc02e8ec7063e315c36686c903ea1b3c43a835908be0dec6248e6307b22ec42f184e30306066c2728517079a2b943e38abe879b3eb42578ab915a62b1c1e6858b195912be65187c715850a8e3e387231585096e12d856b0f361c5437f8343050e075c0468ef3082e005c2918b5c84b70d0c143808883af15ac3cd86af0686075c6188713015a0e7c95187b90cae15320ebc25b0ad61e6c3578819050e0d0c46481d711b20a8c0308717015a07d44e742a38d5e12dc25984c5054600e425787b708d52366357879b1032236438b84b7098a0a8c25787b71955236658a8705015a386a0ebc6af103220744c6828706861ee43da855705720e7c01d813b10ea1c140fc824503ad2326357816b0ad61e6c3718819100a206c1438343258a0c7c1ac811305de0aec1cf91e30e0a12b425b85190afe13142e093f30bd61ed42ab955b09ba3da46be8bb11ed6060c4648ad315de2bac5728c791551232671a8c1f283e26644988e210cd21eee5708acb1b722a8237dc5430a8e12dc3ae425b8ad61e6c1a1805f04b515ae3578805050e0d0c3e9881116ca15ac702821505de0ae22b5c56b0276085422f87bb020e1bec15d86290f6e39fc32c47bb88be02c403082bb139e12d43db92fe8d5f0d0c3ef87bb0d5e00bc408c5a903551eee1a187dd0fbe12e402b828700261bec7588061237e023c83c46fb80b6041c4e746af86861f743ef84b900ae0a1c5b282191c0a01842b581070276273a22fc07300e201bc016424b850e0d0c22f416b903a05ac1258a88895f0a1c1a182b9057627dc43a80ad08bf48cc96242a3850e0d0c17d8e8b299e0aec1cf80ab015a1c148df80e100ea044c0fc92c482d70d0c40e881b100a2a5c40c816b050e16a428c879b0dc60a8c17d82bb073e02ac38284b712b6150c2ab8b748547207440d8805152e20640b585a90f361b8c28c828705461ee422f855713ee2c544ad8b74854716a43cd8343098a12dc12dc2ef073d092e40e8805041f1f1c54b41a39f5212ba0b5c08d0f8e2a22045c9351dce14ac04d808985de0aea02bc28706861f743ef8bc518621c5407e947102de105a029cfef07b21a12018c3530fb9006654f86e5154500467918aae801f068c006c011001e00344e1800d0022003c00c808913be431402b8fbd006224840ae802d209e3f6c4be8c6d18d60b7c46c88c90602010e60d863f12960a84077820f1b0900c63e2824b001a015c016904f0022003c00c808913be43143f390cd227e240419e90cb0b121f1c47f85a91772262a00cc0430116003c008800d0062014c357899d00323314021808b0d5e18b4016904f00ae3ef417282a312f62fc4008800f001a1f2447d87c71202172c47f83c11b9a07740bc85a3068a432a00cc6af001a014c00780110086022c12d802d209e015c7de82e50546261c423897b17e2260c751897d17ee236446487bb1022262c4eb88fb0b9649442e986fb0e7600646ee901102d6468c8ae49d7801e0044006804301161abc029803113392046357804301160034029800f002200c440847bb8d5e010c045800d00a6003c00880310f76262c408c811133b1c644ed48118d5e00b482780571f7a0b94151897b17e20044007800d0f9223ec3e389010b823f2c47f47bb805a413c02b8fbd0d5e0b94151897b17e2260c751897d17ee010c0458011001e003446c88c907e61eec38c873b11f600643e38b6f0b96377437786f126f91eee35786fb8086022c0068053001e004401889da84b70d7412d42a3805a1ebc827425b90222402021c02d209e0044006800f00861bec04482a32656232402b8fbd05ca1ecc4c18b0104b644ec3b2835f11b21eec2e985688f77096c016904f00ae3ef437d808905ca0a8c99587b312f62fc447d425b80860a8c3f5932a808700b482780571f7a1bec04482e505464cac3d9897b17b2260c58080432b52)) (q (ReplayFast.packedGroup 6 0x2af4523801b14bd05ae88585251a2e246c6368b1f14c629e454682d902d52d9637c86da96ab290c68b8a4c963f2d542c48da7026d1e767e08a828e8f01a43498819223a072a1d6c81916ca33ea034c819075a01a486e86f90d3f500401781368cff48c4308812b0919191e544835d14e9026604c806e8c234d0c137923e875b20643df82f50759115e3fe81170ff50eb603484570759143e00785e50e962c7a22bc7110df2325c07e8b6122b22e2c09b43ad80d21be40e283ad0e2238145b085890dc6253c5368a5515ba4a145eb4453976629b21d6c819108104de9798a7d0f9e2b02034c06910321f6c3ee81090f7e1ef41d68061043a1e74308850f0aae114c66c81370d0a0b143d28dbd1d4901a640c87db0fba04243cf87bd075a01847e79207043a1e743ca8f510c22143c2ab867f08a6336409b90370e8a1d1ca468eb700d10eb640c87bf0212017c32385b70b7612c41d6920b075e32bc1ab41c590321a7c38484570f7e1f6c3ee8109043a0eb403084b509622e040e2920a8a47148c3ed44578e121a7c40c879d0f7a1f6c3ee86110c8e0424287806108ae08845c04d4b850e0d0c951831f011e03e41254d4994b645ac52e43778ffe0ddc0074bd58d422f5263dc7a918f623ca691cca30ff934661708a3c99eb333ca698cf49a070d6c19393209a031bfc3138d4d03ba263a67fc65b0cc218a467187e299f30d3441187e08c6f1f7c31b87dc969f0d545a74c8b903a0d347bd84351d621c1c6454cf58bb6003a20acef108be456420a4c779d2a172c0178a6c98e731cc63b4cf3a8ea45d479345e79c1e179a670c1170bc9337e40d8415198e0d546184a37946e170c5614a37805e28da66cc7db1ffa1f7266ac62b02f1334666a835306aa30c46684cd59012331a668cce51355263e4c787e2999700bc40485be861b3bcc951405780ae1bfc7788bc5000e04241864cc78fba1f7c38a8ce4814f029c03742658e2a0992662c4190c411136226937484df176c13748399c1e20e2658c887211932b63ff8ca98ffa329ead58ca389c2179264fc80f0f79323e365842f0a2613547f64c8b820e0be48e58f6698ef189c37f8bc50fb6042403082211312445a639c7050fb62e7425a83e698af1a94325426f8bba003a0e9c19b18e641ec169895b03361a5c0e986850d06387ca0041d386b231cc83d932326160bd457882f1152e29b44ad819b0d2e074c85b8c57001e09bc1bc8a83064a4c14569850d103e337a62bcaeb06f6315a0e9c95b03a60deca0041d3a64631cc83d930b05ea2bc416a87af130e211c178803b0c620d6454b819b0d2e1d143438c7703a6094c137838721e23ad45694c778d2e51140e28e8298e71a5c0cd862f0d0a1a0c4ad8aeb18aa315e3e68a8298ab0a3470f82d2989f005c3188fee8c9f193c2a54c4d8c4e196432d947513ca312679384db0db530e631390e51782406c14a840500dd007e00f80c2983f0c143428fef282a4faa60bc0170026515433c865a8e831cfc3a0800e97f73a6c87c4bb7892e01ec1528331213d2e8e5d1899715a52e8e5d1833d150651e47e04ba3a8f22b1c2e185ef0a4a20745e28ba3179a42cc7114ba3903a375a5d0cd1d12fa31b405086f1004e0284170807b0c760a94079909e972b206c3ed4b93821e0b4a5bec287063d2dee3cf8b798db6136c36f4b758db61b84256848896e7060c6ff4b7186f24a3a5b2d207103216ec86e4b3380ee01e41c34439839610e41dac58b158d06ae5b282f50a4a1ac4599920315a606ac3588b3324063eb41da92cb152d2ccea318b3316cb4bec55c4b33903614945998fad264604da599c81b15a6149499181cb158e162c59943b58a4a0e241da81cb0d62480c5638ad30b161494a2b43b58a4a1e1c40d8ad32646515c2c58ac7035706ac1da4b0d961a4c2a5aec7c715dd2cce402881d10361f1c29285671f822a0c045945683531c0c37881a887c33bc41f0845e92771a9c2aa87b512760a1404582fb059e06f49d08fcf0b6e3bc4a00493b8d5a0bec49d85db0bba475249dc415293e49543ff94f30ea61354763860b243a45642db893a92e74a1c18d43af811a0ebc4028b33011616247d6945712e61f1c55549739f5a1f1c5a4484989563aca1d7cf03075e25cc2c4884928c60bd47278a9d0f0e2b245aa8aca9093518c424869b1ff521261d78973011a16245ae8abf15c22a8427a92d710912d761d789731666022c2c48b5d29922a125aecb551093393c56c884915a92d465b89234969f3b1c3ee4b4994be2a2441f8aba875f14d44b99463075e2a6455685891562023455585f7168324d460a86c092e717041288972967329a45308a592b62296a599c33d1ec6207425c836726212cc619c881d19f12cbe2aa8a2b0a8e428c054c0a900dd2cb623a867300dd2ca60fa9554964f4e3c540427f84fe01d47b04b198a3a146c037879f062f102c18b4b17885e0ff42304a2b9dde4c62500c65b0cb205dc20680608b6b02b42da854693ef088c0bd49df9c664bf24cec6911339275e3d1916e93a718b403c874f193d273e8f889cc93871d3c3a8800e86d70dac007424d8d0256b412645218d060c143b0451f8a42147c037499d8c4a402249dcec71fca1c5a038cabd158230fc561406f80de01c2039c2f71f460d2449d407180e601c4007498d8ac615324c5c4a70db1) (q (ReplayFast.packedGroup 6 0x9844da8a7702b636d437186ef0de21da43f183350b1203ac92b92670bf9056e506908f130a39ac0178a75136a056c8fa812306b2200c2e08831110e43546984813902640625fdd3df013928060b98ce491ab46f40b780e08da31a4436888d4870b20241c28bfa8e031c045004d518196026233ac6750342352607087a491c323842954d3f8aca56c452441a9809606a269ec0ab05a52e7e0708b9e857b16a415e475b805e1d6a697c02f1b892cbe0708b2e81eb045407a492f8a3224ba684c0d71fb1282e28e8a0a826f0a2409b42358b6608d2421c5191a1120a63a688428ca720a404e451d8ca6147a148d3390155039676e809c81c3146c07240ab851e0382037c0ab00dd0346068806e8197032c03740d781ae01ba06ec0dd00dd0246048806e812f025c0374093812601ba072c51d00dd023e047806e81c30a440374015802a0382071c01501c9004e00980e29a2b004c070497985c625e267aca57147e29bc53f901918ba33021f7c59107de3a72135c07900ea17941354c79902e314467a4c6998d22b1a638c7c914e931a65618abf1576443454d4b9f973e0f4c80d4c538fea0b4a3b5cc53070b31441c2876a98a7203c5fdc7ff0ffa1d541374bd79af23dbc0374bd1a1de439c03749d3890a274a043ce99010d2ece182827e9703380c5fd4b71997645b2598c9c11a2a308a069c0d300dd2c7e05382ba9617003c57dc28d16e122a63f18661064622a2043c00f0e9e021a125c1071c0a16a40558215049528de1b3833d06221f7450bc4b9077a0eec081821f00c1238e2f78a368c47255c25c87dc8c3b238c21541458f420b3c0a292b881e703ac07985fa8bb7187431185db0a21282e28d85bb1c0a1c1ca6b81eb16f612224efcd3f029526b6486834516be38143ed490d8fbe16f47584901822e39a247ccacb21162b4a457c1210bfd2206638866c875333dc1d48ed0843719cc2ab803b0d36086a3a2c7450d0d05fe34d82f5233e05fc67b421b85ea066c8cf8cf7189e05fe10d817e90230f0c1dd810f17051d7e34682648d5b2a5c5698feb14a919ce17a92828bd7066c343451580ba3b1ca94424d8a2a3e1c03b951c826f0bec57d40c7820a088415a8356813b04dc017940100d2022c04688110a32469c28b881b018e0f5c04e87b50aae09342f587c515de2b947118aa90b8231e42bf8673276e1b8ca1691371416550a2f5cae715d62b7c551900f1c6a172c8bd886e813b04dc01794011022022c046851901390f5e54887c5152d0a5653387c514d9093609b802f2802023428c88110116027409b802f2802023428c938d0a2e206c40880690f6a0a54037862f0f4a09341e7942d161643e44ef424d80de18bc28c802f24da09341eb8900852b146401780dd052a19cc8f093f30bd639641174517805e204404687df240e24348b84137826e1e640348805115e1ab41288a17248a09bc063851715823d744d645178f32201445787cb0ebe069c28b87868ebf04dc04587cb14ce1e644408a9105b220144578251142e491413780c70b8201a452788f915ae0574896875f1fa6155c5594a17826e0df43cc49ad948e022c52f88f9157a39844a4884711022a2440293510e322d4c3fe48f9900a022c34688190c4a20e480d828d1e420df40ce8522815f098437280af1cc122be3cc8137112701a440287d8910320141888f6306da12e45984819a39a381438a92488fb30a341be82510ffa1384ad590168f33253c57587cb158d1e2640d86d28e8f1e8c6e5472d8e5a0b7482b472d94b20b8c51e46ad95861f2c57346ab8ea61d54007461195922b343728ace89a7134c4d68bd68ba329a46a48a62876b0ed455c450f8c4e1bfc32c908323d650ec04590f2875b29d45398ff914ad071631680590e9a3b8408b85e521fa285a0b5c0690aaa3aa43e04069838a30a43a3816b155601a415bc7cf14e501a60e280690d5a20641b387d921b907160b5874700d21aac34986ad038a206415b90f111f243741d68aad14ba2abc54c8aab148a2ac42e186c102ba108c73d891b0e3231ac69e8cd900be2e74258879904f608f469786dd0e590ade3a380690d261ab40e2881917021e245378a79141a26d451f8a7514f622bca1485d10f3a04ac58f86110a1e29dc25e85c30d82220448d8c6b056e3f1a2e8c035084617443578e7d18a629f438c889311d61be41568f17089122be40c816b25d629ca3c4c16b0e8e1e243e78aaa8f132e043a380690d261ab40e287890f9e2afc52f83cd115e2f647e081371a2e170461e4b1f88ae0e1438c92db247d1846918848d0c21220621188808f132064975416b82d60bcc03488190f121f743ed8b1f0b6e304a3c4c70f0f12304c63483c2963f14940b5881917a2378c034416b963e01a440c812b02d6458c5a5848c82d72c7c40c812b1aa22ecc292874700d21aac34986ad038a1704137855d18ea05aa6a8cbb3163e01a435586930d5a071440c88f904a20df42e087fd0e3250aa5ebc7dd1b6e33620fdd3bd03f52ece03486ab038a2a7c3a38a9b150a28543568a43137a20641718b8121e223e486e8a9d14b616240ae8ff9128302844a0891711722eda5c0c0690d561d1c54d87cf14e12c7e03486ab163e1d1c54d87c715512c7e2928b1f103231d403486ab19de157258fc5250e8e01a435586ad038a2c7c3e38fba963f) (ReplayFast.packedGroup 6 0x1e3c2ac86a5193e194454147bd85e603ac05b878f0d4a072c53a95d305311e3e0348a7f14e203ac0e58a7514e629ec014818714ed194607581cb1f5d061e2c58e9681d7061c40d81870ca203ac5414651830e02dc2aa87bd0ca23eba0c3c06914fe26ec5388a77030e28fc05b8a7b0f1e2e0454149bb830e02dc2ab8bc308161a9401c8cab08d6119c26886b90f1634ac64d46b988164ddc2898c9b0cc2017c66a4187816e1a9c426818715061ae43d080ab080a196437f93fc8d732a0c05b87c514fa1bfc31386590a621e92269c62900dd061e05b88051c9d02de53d818709a602dc402902514fe4bec53882f5259e29dc0178a750b861b0473e909112461c6453e88470ffa0d641b9890d0fa229bc1918f5b14ad05aead88a70816f061c26980b714ee03ae407816a816f01a451f84d3005e29d453d8a7f016e22f453840b78d7229bc53d8a3f09a603ac51f86b914de0b8c0c3855714fe09842f78a7b0f822dac63a8a572852243419180df119e225c45981b9016e0a923e8c90d0fa23bc235cc4d3030e1ae453885571da51ae653d818709a61ae453f8a3f0f1f00bc45e8a748d734ba4538802f14ea170c35c8e7c89a701a45418a7f053229d453d81870a3202748738afd103629dc0728a6f0b52149453c8a0d13e629c42ab92fb098a446c51f8bfb07fa02a41308a5728521e0c3c78323119e279a14cc7c71505061e0e58b9519fa29cc0e58a7514f229ec034880514fe00a453b858b030e29f4372871b053226ec5b591cb09a52dae53e871b05de57324ddca6f0f7e1ac48a881230b8642d44ba429994fa29dc0348a7f14f226ec52b83ad12262ddc7308a3f05fa1ac4ae9418799fa20140c38299184a2014179837328c62daa14cca73039629d40148a770b1629bc1d681231dce341a0c3ca73039629d453d8a7919fa00a453b858b00d229fc40289b5141a322c8e58a6f147e048c6838ed51dce225c7db852b0a52027c1f688150532096c3788187213d341e49a8cb699fb072c53a8a7314f229ec538806914fe33f42c58d05805229da67eca731a0e1b9453e838514ee162c49c4cbf8d8229c25cacfb115052e0646b8fb0969b206c0b548d7813a1bfc2d4851905960af60558bc0847f202433f41ef9e4209bc6408f490ffd077631c8a7103de0fcc68240298d3e00a41c28a828053230411f8fb10b462e5454088d7103e071c15e8a57005229e4313834b03b900a67d885a3047e23045ca8a8111ae207c0e382bd14ae54a423f8a7300523a741f183f30976141c53842bd94e629bc3e382db0579235e11f8fb10b461f6a11fc8c10dfe29e4537838515063ec411f8a8110362bf422f81bb14e6072c1918a5705b200acaef91d0847f29bc1c28a831f621bfc53c86f90e0a1b8c0e38a73005208fc52b8fcf050a0b9c6da8b4d183108fe16d823e805300a465f81f0805316244da8a0d0bde1ea44be8c6b00524b0c320863d0dc6083418587c713562a0a014c7a913063a8c1f183f30a4e00a452b9589170100a65388589136a28342f78ef119de23044048a7f14de2a0c7d887c70052039c58a8ef680530c2c2cd86f104be24ac3bc877311ae00a25c0c7a912fa31b45fb8a0d02660e4415042bd8f5e25f45fb8c6d026631ac4da8a0d0bde29d401785a328020af453c8869047e0c2c0af922f129508fe3d7897d005e500463685a3057a29e45418bf7026628342958e9d023626a41918da10dc608fc3f0486983e20fd474e42bd8c4e077478690ca8267028c099423f8f92208c53782db0f6225f46368bf7141a08fc0508dc8838f1f243f394011f6214642d481c714ee230443487e30fb60af45c0862703ba1034a2580c70c122c225c0c5a90fc60c8c3ed82cb118229bc28c8d3729a233f423f82db170134de2d485191efe2c2430494ea99fb026ca6890bb08fe2e06a948a56857b16a428c926d098a181430a82bd0b0121a64608a6f0b52146437186ff0e0e2c5453c8b8105ce1ec44be8c6b0c7a0f8c93684c51abe04143048dba838f3ec42d485190f9226d450687e728021e9c2f781c724da131404d94d108fe348415e8cfd0b8221cc37186ff162a35c453c80e7020a21a46d0890d14ae56243d490bb105a057c4c283891cd60ccc24f924c90e716a469b41c78b5250043d383e31ae221cc3f187db038e359452b9589064620b460d8c1307660534203840d00760764a144d718dc61bfc3628a789acb1f8c3ed83b1105934de9e693e89027066c14882d2882729d42098d37150216244094d3794e2104c52b8a790bbf0fcc61344138b1229d42ef8a7114f20fcc2928767136a28344ae8d370dc61bbc37882cb082609342f7881b06164b0c5404d3794e2347c53c495fa1f21792409ca7114f20fcc7168a710bbe29e41f982cb0c8214940e5862d28521a6c4af8bd0849b54a497c805d08fe0932075ca7901d6204c52b828514fe09840d38389136a20244028a771502423c1728c3b1306261c0c181891d46211c8a887770de234dc3e1481394fe09840d38a790cc60b5c6ac8809100a29dc54086b5211e25f44c18c6b1d4630d458086410eee47740dc90950ccd03ae3f38a7f14f226d450687250e4e2014540908f130e211c40980eb066238bc0adc831124d03ae53f87250e4e201453c8809141a29fc3f38a81211e261c42388130646261473582e50e32)))) (q (q (ReplayFast.packedGroup 6 0x24be46a892f186202b41aa854b0cae214a497c941125e3114269c62b09a5250646a854b125f1034a9449079c0a05dc48388529233101432f49079c0a05dc2de8c310a82241a327c819050e193c70285a90fa605dc4c782bf120f197c15784d28c9f0a1c46a879b18621c4c05693f10c9e1e92455c5c31e09139e2e2858d09ce17da03ec05f0e2601f2412c58b1c11203e743854c8f0b1c9c483476b8ffa1fec1bf826e88af4cdc22b91f9001d1d7e3d289f513ae024c98b92b28e8f203c3b5809c8e8b015c639434186822aca35bc0a115551a5e3e4800a8bd71a6c621456b8c5a398c0708a07238a14d64d98d5a8a3b19b411c86668a1b20ac13c850d1be913fe34b85ea89930dec3a2442f814223821d0d13f00150d261a483a109fd0dbe1b78371001d104e6c1828500be4e7a1d6c26f100107762fb85fb093a35a20bfcd31124e057c3224161896a10420adc81f164902de29591ef0a51002e05b81dd001629cc0ad802b14ee058453a802f013a03942178a8314de14745bf82850d6d00ae40d802a82c329dc0bf800b14e6159c0b08a7902b626d450682d505de0bcc17a8a5728520eb44a08a6e82ff29dc2b380b703ba1a643df92cb100a29bc7d68161016e002c539815b024620fc2fd8a57126a0a141778dc11dce372c3c2852a82c30774034800b14e6056c05b86250826201440d881d150629dc0bf8a6f14ae05844df8a7482c3104c40d80b70c4a077434c800b14e615ac04e851d02c1104e0ee80b70d3207be2ad809c83bb07745418a7100d229fc0058a7302b602dc0148a770b96389c49a8ee70a521f141f98a7d0f1e29e20eec0b703ba203c0f741dd80d229fc0058a7302b602dc40281c514fa07745e68a7882c31bfc3de81610cb505fe346875f050a0bbc4f68c5721b600e402e8355191e2c7a0b5c81b07c103ae6e58651051e0a1401d817e81bf1364670400b80d202dc06f868d001622ac53b400b94fe05ac01c8a3f016e037c346800b14de104c0ad85ef0a6a29c4ad880eb126d05ae05b80df0c4a1a34005806925f6066c33882f500762eca06fc0df25f60bd401d80df016e104c3c3880515061f140bf874721ce29f206fc413016e132453a851901be24f4034809d14fe1ef40b58487125d037e209942901be28fa3dec62d17a113262099429147e037c49e8b4d00d229fc0058a6f02b602dc53b95b114e21ef4402829882d7002c537815b0aaa155c0b58a7681bf211c44e841314ae002c53782d9016e01a453f82610aca29c434c85570f7a479440280df15060cc4264400b8826295c05b8069103a3f3453f87bd185e29f45388a3f006a0b7448c8a7928521b94730894918d622744b681b50306002c53b902d104a2a0a48cc0b70a7320747f945358d1a155c205846708d610c435c4413816e104c29a853908e914d605b82ef13e200ec2098d83050a056c15d8d81044214d42aa8dc112321a6c0868ed119ee0ea48c9491994e229fc53b84f5029a08841f18a3f02f6412c20688f519720d2444e89371a7e29ba29ac2ef1b020a1415d822117ea26946e0817a882702dc20985351b82038423a854a8a6b0bbc142853d057636041108e048827104c05b4475850a528c3d2862f00dd104e65582850cea2ec20adc02902b50b2e7ba806e82b7056c0348a7e82b729dc2098a730b1202dc29a8a831232056c2c68a750a32027431682cb0e0e439c9a989d308ea121c4af42cb882629cc05b8a770a6a2a0c48c815b0b1a29d428c809d0c5a1e942c482ca9233104c5398589016e039c2c78a750a3202743168b150f4a0b2e16580aa8a6b29dc2098a730b1202dc0178a75100a1f6c3ef86e30646170c3de8a710a6a29bc4ab91fd1e020d4452b8a3f14fa30c416e8d5914f22654730453589ea02dc09185ff126e3a8c77c8535147d1ef62ab8fd282b7056c537881d0b123dec9fe415b882629cc0ad8a7109924bec51f44c994ee048c1c48767016e1a644f889b5034e098401c85cb05de295c26487bd09ca17fc3bb89350e321c7460a8a7d0c5a3c642a847bd816e27c417785570d322c5c235840b28be18b49a985191f611326130812312ea25dc73588470bfe279c4f1832f2ac50fee09c817882b7246420987bd14ee10ec1c48767016e00ec0ad869b05ea52543e2819914f9056e27a843b136a283451f91dd1df200d439589bb11ea11240ad84c907f526ee171803504c2048c43b889d108e030c2b289e722be0a6c19a491994ee13d44ba8e6b0246172c2ff47bd94ee173427a812325c6355a209c589016e26d450685251a0a162c2ca859714ea01a4017809d01ca29fc5418a6f085e29c43c78a79082624fc6358ed512da1ef20adc4f5171e212c0ad87788f7b2f6427a85cb25c61544437826d02b71cac0ad478f8d1a47aa217c02f150602dc04e85cb0bde1a640728a6f00d229fc3288a3f085e147c6de8d5b08320d642a8891913c510be3168bd1085e11d42438f6b21ae328a328c2911b9515ae05b869901ca02740348a7f2196543c83983230ad602ac6e5456b94ae02dc34c8a6f0c5a28fc13082d701be421446740eb85c600d43128c350ad640042b240b7816e03ac53981cb14ea1e3c35286510b16480c53b4651816e1e3c35280eb0396194453b8fb115061ef449a8ee71a760eb23dec0eb039629d43288a770f7a36445374651816e) (ReplayFast.packedGroup 6 0xc8c1058ab90b521f7a22ecaf115de28e42c491cd15ba1ab43ed87df15d61b8c1919207068612dc536950b1b6a479c22e8ab926ce1c3628c87988d5b373c3ed465388fe1c142d6953c8bcf005c31a8bcc8afb08840828060812314643d2813d0122446a22dc0ab0f490e865a78636849b1a9412683a1013a114e31390830dfe279432c83b598921b7a1d0c24d0ca602341d0424d8d4a022c126950f0139093612687a10c4a18acabc424d8d4a099462b8355049a19741ff8285057e179c053424d8d4a099462b805d007205bc1268cdf191e5612126c6a504ca05bc62b8355014e0222072c62721061bfca3a86591e4e10241ff807901722f32015c0e5049a1a9404e8627076a196c015808b0696104e7e0800a8057295403480e5049a1a9404e855b103a00ac1528412876b09341a4c6ff01390a9631386a50dfe326a126c06908a62a5c07283b50aae2b741a48a55049a29b40ae809d08b60a944a48e390c821b8c1f1857d001615e614685790fc6150c7f483470f3e03840fa8b5916f62e422bcc5bd1c0a0d142bc457d849a00ac89f4579851a07b47b784671be60c7c5bd8635011e1522152ca5515ba093453683b501ca114c54b809d15de0b5c0ae802b15a6227445c8847243e27bc0c1800b051a0a947028b531e6d0a962ab85790646481c1528407013615322bcc28d1ede1f8c3c18707030215e43cf81b101c115e687380a90a8d116e0ae85a9098a0f8c32086031292002c45c89ee88a71c041daca55049a29b416e8add049a0d2455c81cb00562b4c1da8452869301a40728699013a18b422d89f106921e949a982c524350d2622d809d0c5a0d240158aef152e039434c824d14da2b745698a550f4603840d083050af244bc005457983ea15ac5af846688b70d24015824d14aa104e5778a9714da2b4c596808d00160c9444488cf20250d26072869917c10936072824d05de27c4356809c849b093456e809d27be295454b806915de0984045800b00562b945698a3913c20d2428c911301c22b1c097812305c6095444385ff21aa13b420988cf13c6340c4f34413912e30547108621084e15a440a88c284ab24d449e8c15108e188412a91da8693022c00581cb1f8109360728c37050a0be416792b90fca04e42ab8835074a31ba072c02b0afa29b412680e506921e3c47543498afa29b452a8aa9005609342bc80e515ca0a1456982f90e1a116c21180351dda11242238aef09ca0f8c4139425186e02741b78e5b0e7e0d24209808900c214f423c84ba8e1b2b745548ab900da23b4386891a81cb0be46c180e50e034a7c04e457985f22aa456987010c4a1a344d2809d0af21572380cae521662bbc04e88bd158e072c28c93c48af315e4380478f97524f5a126ca970afa29b40158ad315522954034808b15de02743c78add124a3eb412684390d5b18b43af424d955229545698aef152e2b7449285c1222616a4356857f0dc644dc126478f813a00ac2be8a6d01162b4c313878f11aa37823c7c069013a2bbc554878f087115f652a8aa9006a00ac569829705ba15f455c8fbb014221dc54b812311c20ed404681cb0f1e027243bcba3157115f604e8a5505ba2aa401a802b15a62dac034929f0dfe2bbc54b857d024623d443b889d108e030c2b2829b202515f60158ad3155229542be8aef09ea3bb44c7904a8afb295455480350afa2fa41f1844697f725dc572498f931e2b925b5ca55155200ac56e815d17f515f620c84230afa2b92356caa915a6295454b8b6b0d592fee5698069253e2bbc54b8565124a2c7e44d9113163d2fd658a91e8973f1d6ca4c85aa81cb2ae45548ad315de13d4072443988722ae2072cba301ca2b7496b8ac691db2b940e588ec887310e4572450f8d1a143a45acad311e62bba015c02b00d22bba20acc1f03420b145cf87a4805702740158add10363ddc3a2402b813a00ac5548a5510362654460841500162a5c536815d116a27ba3afc2ef050a37043af4bd187c618e455481f3273a1c643a894268057206c015809d132a15645c0879c979b1b6c36f84db09112ece3a38fc10052206c4d64b919f2e1d8a5c0d2230395119e18c837b06f2003a1ddc07900ea17b21d5c03908cd043e40e82f9069a0eec1e1810f075604a25b5cb1f12e9263e1f1898e965b2b4c1da8fad28ad2c966e9890116552c7e1718035024613d46338bc71cd6030c82595b10136365a58bc4dd1ba518be03782ba83231e84318862f00de06424fac62f0c6201ba4ebcac30e3a2b02386cc6b17ee1c3432048119c0a456410f881093a72b5456b871b15b126fea4d8ae493772a8438d8aa28c9319242a447bd8a321ef4873802f226e1044a58805f1ef24fcca9b4603851a180c28c8e6321ce2cb406e8afb0b0a478400794351d9d265640d80c4931f1a347f149778e761b6a464c8c9242e16042c284d9001d232606d8b90841700bc10588c914d9082e017876707121e9c5418287041616242d18b61105a1ea483c81c112f9232601786e514720cc416d89a91b69082e01783f50ece0e243d383230ace28e44f087df105a17bc3d4897d187e2fdc105924f066a0c2c0ff48558f46150a102c7710ef20814118885489a3170c2e588c888cf102c352855708d6119c26886b892bf1a746214089850a02224a0c68905a61d5c246492f925e241e7028353120d)) (q (ReplayFast.packedGroup 6 0x7bc51a8be1142208f451886390c5a069c04180851412013c44a8c35112e31b4468896f13de49d43bc916d141a0c8c371871913fa1f8c34086d916c221220f7c23d146218e40d38083010a112c17487b11306261c7518c35108e1de48b6804f0dc607bc3ee444b85d2112c5088823144208f45188639034e020c04287ab130626144c38ea3186a39ac423877922da013c37181ef0fc61624acf444b847a28c40eb862d010601fc17287b113063a8c61a8283a2da30740db423d83ae069c0348a35047a208450882e503ae020c03f87b1130630d40db8183126108f6316873b0df21b6c36c87950f260a0c11e84a704f6304c4fd43d59972431a0ebc1a703ae112c51a83d5118205ac396444b85d2075a1eac1d705aa18b42258a09050a1e9442183d5069a4a7c21a881d282218dc083910e88970b740eb43d585c628420ebc3d5146a1a6450a8693146200fc020806300ca00f40eb931d034e020c040844b1412013c44a889b186a225c6368bc71cd623444b790a907e6286494f8a1113de28344d68995100a1312225c3d5146a1a6450a8693146200fc020806300ca00f40eb931d010601fc2258183036e226c61a8897178e39ac468896f21520fcc50c808301024a7c3e88a11100a206c262c39b22da0b0c3f7802a88970f545d88a348873206c22f43d583ae069c3d88983186a013c102d077029a0a141a48205057d0d261918339069a284219cc7b118ba49d2102c09b00fe020464941ef81020c8c1a684e91421075e346868f142a1a2c0eb868d05d228d20ebca31146a18b4041807f010a1ebc4c18ea3186a32e483b844b029a0f8c76d865e83574aac2fd4199833218cc31a80dd0356075c4db85ab067234ba0d5c6330c6a03743d086d708fe0ce418f4199851a21dc0cc847f090a0ce4102800e8333281c5cf40eb80c23bbc631402b81d606ac01540eb81d600ac3538199103607ba134c81b0f7d03ae01580eb04d2072c0cc809d132a1e72134c19904d22ecc04e426987aa2b741a4802b0332167c21c8269013910e60b48173165d0f560cc95590a32167c2aa8639013a44dca72953521f200b45e886e303af281c3ad4199805606643398439013a066401583d515ba1a9c37f86270cb619640b48173080a103407080610152075a1eacae5087201a404e8199005618e40d5929f15521ef41ea8519098a44dc2bf85852a6a3de406a8b9717ea03723decad3152e048c476443980560664339802b15a601a4577843903562aa20ccc02b1e0600ac17a81988e0326b457e41998f7a00ac04e819911d6155c380869b007652523dec7bd0e031c0447547bd805623ac3de8a6d1e0602742ab8aa915ca2b4c54b812311da0f543018a830a32235c56e88b50b82508c9db48b5952e2bbc16c8ad30246108c4f08a39116a24d476a88b311de3054710917b0e060cb470991251df923b64768ad28f7b2b4c4758a9702462b942ab8aa900d21ef4476cac71f5a1b0472888b48f7b23ac034809d0fa21ed42ab808b07aa1464a878f75050a3dbc037808924d61f543de48eb805606ac2ae42698c4e09a21bac7fd0ff60dd413748e19c662402324cc511f3917863cf8648876b0efc13e924700f201d42f041db83b60ed246fc62d12ed22263d789851cd6172c7e8478790463f32328c7a912fa2fdc74e905b213d184e7b7806e87ab16a4017802b05ea072c1ea86510f0e184c2ae420581b62e32002caf115de1ea44be8c6b04162b4c31f863d029a081444484f509da00144708af10f5225f45fb8ad320b60a5c1f187a9130a39ac5698ab911be159c02487a912f62f644c18ad314723eb431090fb0f1e0fdc753902291bf2b1c2d493b70b823002002caef09ea01240a68af10f5225ec5ec89e10be2165c44e800514d9222657887a912fa31ac31e83e30c7e05344c28e6b11121624076858f0b2e17fc5638ab90b8222749db48898f522614735920e840b2bbc57887a912fa31ac31f863d130a39ac4c18ea304160e245698a3913c2081402583eb0932411424f8835059208c44318067115a098c0a88836840b2bc457787a912fa31ac31e863f13063a8c105838915a628e44f088eb02ba057c102885709ea213c01b888913522ae2444c4f513c228e442b88df07c61ea44bd8bd90a4a0fdc1e388ed01361ea44c28c6712f62f64170888891db49b43108ac691d72bc43d4897d18d618fc0a6820b11c329b444ec34d050a4f22444d0fb0be6030a43bc36929fa11fca4848358f522f9c3bc482f970a1ec2413c0ad1861183e2c58e9c8417082c541860f1f811e3e215901507ed183e307820b105a257434f473f89da1c7c7c5460f84162a0c54b882d15e229b4a8583250c1e2ae4660897d18d631b414f873f013624347bb8db715ba3f04936887307c638b239fc20b0d3d183e5418a97064a498c578445d8dfe2f142ad8d4d0fb626243548ce284172bc43078add04162bac569882d08ba28e44d68ab91d3a1ea44be8bf70e5e14ac0dd8a6d023607841918e491b69183e1058aeb105a2bc48e68bc500ae0c8c9038a6d2a1612d44178d4c841720b457886bf04162b744aa879884171afc54b8aef0c72082c536828706862d3c3ee87df09720184111833f0432352c18f860f1de5082e37286bf14720b6c3d891e71b6a25f41f18c6d0f32082c14f809b24da078455c420b8602) (q (ReplayFast.packedGroup 6 0xce4518871908c6285403f80850f52260c65c8449083213fc27c434b905609e444e834d02e220cc6728125192e33e219cc04f140a0a1438c833914720f541414339902e0dcc4a983ac85071c640278a0500fe021438e8723145a28a40cd862d0d12310c20c869d0892285211ec2910da108165168385147107be35489ec83af0b9c508416b81560ff442a404f83ae28d4174804f047a018c01f8065007a01040b58a2703ae28d45188723238245b2027c1d7146a2f6c0eb8a35009e0814504404f834e020404282970506260c4c28987186a39ac423804f0e1207bc410881f1422288493a83230fc6162430041ef847a07bc51087c9141a255450e85c7058507be11e90f103dd0a0e0eb90ac847b075c51a828314220b943d8833903ae28d41418a1105ca28e411e8a31034e260c4c38c35108e013c3848da9064649d219cc1d7146a0a0c50882e5147208f4518880719de4a4c51087b10b122614735959e8507075c51a82e9047a28c451c8c29143226041418a210b16075c51a8081010a1ebc4c28e6b0bf217047364283847a28c411f8a38847b28e40eb8a35010a0d2c404823d14220b94847833913060c8c7518efb0fb908f651c823d069620244ab834d19ca16dc3ee8223279508f650481d7146a0b7c1a5823d050628440ae899714490d2e51c81d7146a020c0428a2106962844405836514120b7c3d589831d462bcc3bb43659016020c0428957069a16243ee959f0dc626821a5c23d0696075c51a82e517b50d2e50481d7146a0b9483b814d050a075c51a82e500fe02043d88339130a0c8c63392ef057d08f60eb8a3505ca018c01f8065007a01040b58a27010602040428cc11306261c1418ea3108e05743bb8ef924ea0e6c38d83250dea0d94463896283af018c01f8065007a01040b58a2700d228c40eb8a15047a28640e58a1d069628e43a3818714410d2e0b5823d03960d2a11ec23d1442206c0b58555170228741e0c7470f8e28e211ec3c1143a260404e85190b5208f43e48a25141a432c3138653240d0f060eb8a1500c600fc032803d008205ac5138069117a28c2152c07f010228642c5842e83af0a9451c8805005e26040eb8a2100d228c40418081010a0f0438c809d1656374c2e084531432162c4d186e30fba336402f8b9d0dba0c1c7944453854a28e41e0871916560d6404e8805010601940318041007a00fc2ab8bc31e021f4448687c1263a2844504832305aa1dea1e0c2a5147220144c081d7144201a451881a722da25bc4ba88971cd60f042298a190aae31d4769872d009d114e04080850b1618021e0c0851786376450c42a580d2069c3f3823d144a0934152809c847b018c01f8065007a01040b58a2700d228c4391916d12de225c76a81a70c7208f4504804f0f9238e416b8a0d0dc63d8c508423d811607be3e48a0c83af15643a38a39103605ac5c0834a82fb0284669416b82d60f040eb8a110b3e282427481ef0f4600fc032804100c600f40b59349034e05f451884a72296261c4239275064a4fb4506417d8b3e28240be868b08a6167c0d381ef027a05e4110817d0d161e8480d865709d2148c6d4881f14722224510417d8b3e28240f781a702f9075e2cf8a0903de069c29c8a3503ae28c411e817d898a04f40be423d83ae28c438481d7146214e451a84e90479075e2cf8a090a7228d427481ef0f4200fc032804100c600f40b593490106021425381d70f620a0c3478983029a3a8c65c877920de42a229cc59f141213a401f80650082018c01e816b26922f7c5188539094d167e14281ee8a1f0ff42a144e983de0b741428a08857b28742e38a3883df05ac1e082e903de0af21a5c7c714390af615e8a09069628d416f803f00ca0104031803d02d64d240d3808300fe021422984c51462129c312868f142a1ecc4c18ea3186a32e40db8183089242a420c83e30cbe1b8c3ba871926b5114e2298a31098b0b7c01f80650082018c01e90ed263a0574141445385be00fc032804100c600f40b5934908a6129e0328063008200f401f931d22d2320c73044538c4a075a225c5c31fa10f0604e8a34857b0af451a834b82d6027215ec2bd01360ba4646807f01020ba406142bd85d23cac15f8a1106460ce211ed04703df053414141d78106021414187b1029a260c32d8ea31db505ae0eb862d02d6289484186ff0ab6053432c83e303de284440e8a35047a282416f82838f562f8c83b423d869a432c2c489071d3a28620f7c16b144a18b40eb86ff0cb20f8c0d38389012228d417281ef01ca1e6c2c4890700a22862072d083047a099437f865928ea0394254943b1c0a54a211ec3c1069507be0d381d702d62894048855b0c5a1bfc32c908308a627942b3802f0db61b7c4c0873b09521f244168a0d0b460a3493b937a8123156c37f90830c5a01a4402823d08a627940f78b3b01220934287423d8c5a1bfc32c90830116543c67941ef8dfe420c22989e5167607bc09c851f057907be31686ff0cb21a142278c1e82d7075c0f78a3517c2284417181d703de28d45f08a11047a28c404180810896022c0b58a0d14420a0c1cd927506ba0c8c25389808507075c316808300fe233c46888971d460a0a253c083010a129c371877912de225c72a9076894f022c5068081010a1f8c3ee8589100a00ac2e3835d0bfa44cc9a5444b83ae) (ReplayFast.packedGroup 6 0x12e41db8adb18621c5408183bf05e255721dbc6391d8e1c5c1db826684fb202c3ef87dd1d621c1c0818373077a0efc62882f104f9263ea7885aa931318947f8865a8d5f108c3574981874a0b320cac19526b1184e7ba8612870f0e1c3a9848c92ef0a3c16744e3891a1fd43fb84e292eb468c3e14387a9de0e1a4b1c4d112c21bd2236c6e51519043e40e810e854b0484236421f8d5216f461882a4816302c4070410f821e329410f8e0492bb059ca37495580de151a4a9c62d0e9e1b8249bc7e3044e3812498c91526a5249e1a6923a855f15342a48e05055e038248ac0e10342014a480c195189d12361c1848c91fb197c88f866091eb189ca3a865e91db167c8b948eb818e197a46bc6a1215523265e987dd0b76304a463ce711c4d22f644c8ac8916b0e6c103c2070669226e681839c912f13946a948898b3e240a43bc7190ce238d2252cb190949218e03a828d06f608ba42dcaf118762b9242cc727205506be0fa81ae90af2b44a8885c3005e2b1242ac51911911d161988d768d4f3ffc353874490a716ec7028c130e2a1f72380c9c50e022af2328c59f094d00f601e8650909700f46584255807a09522b4c03d0ad105fe01e817e83bb00f40ee40b7807a02da3c2c03d0f09212601e902286c300f41b041a9807a06a2421c03d174120f601e8926907700f47644833807a2eda021c03d00851ce601e8738872300f41c84831807a41fa40ac03d26511fbe01e8af4823700f408d426d807a09b2236c03d08d91efe01e8b368f7b00f4425479d807a42323cac03d11f91e4e01e902e8ef700f47004643807a190a3bac03d20f91d6e01e8d1a8e3b00f45c74701807a24520f0c03d03c10c2e01e830a8daf00f46e34335807a0cd2368c03d102907fe01e81fe8d2700f48d04685807a476a339c03d2069194e01e907087d300f41f445f9807a42f22f5c03d160d16ae01e88628b3f00f44184539807a20f227cc03d10b1019e01e806689d300f441d44d1807a216a026c03d0099131601e8856896300f45a144a7807a34c223ec03d1f8d0d8e01e836288c7134454544618846303a229c343239218da225c6e109b22dd2002c00515b910be6f88a80874300bc1a6880b0741021e34e862d010d0d261a695c5069200c21e1c1bb129d0f062c58c1886930f0c10f95c4819702a4065810a858705d40038660854b42ac0b98e0485070bbc3d1879f0ebe4ae20e1cb491555035e1c0831903da0c6c06680611e1e035c31980851e7a3c4c0178b150db21f7439e88051012202c0e182830b12381425884b50f4a0f641528aad150e3e3c55542a59e1e1ea44be8bf70a56026c15282bb05a60bb464242a58f522614735855f054a49ec4e58460854b2ee459c4283819a1e0a0e5cc7714c1070e1c0831b0632021478780d70c66033458a86d91e7a1f7440488050e7a07b4789802f158a1f8c5688ae315da01843198e05096212d455b87a507b2061c55382d3059a157c93d81c308c102160fa81ed01ae033423e8060810701dc23340818df220843ee80690ece0cf45408cdb0f9e01fe561806915890196316874d0bd5018e3408b171649013e02f818480830a346e5401d807a00748938036807f00f400e8b44807b01fc51a803d143a021404e8701103628841a4898100d228c41618283126d00f60428063007e019401e80410102289c03f8a35009e28143e38a390e8e20145109093142a2d04041408580fe28d40428a11103a02040e58a1d143201a45188063007e019401e8041144e013c50282a51442061c21742a580fe0f0451a408580fe28d404081cb143a0a94042442fa8c62852152ca1900fe28d41528a09011602040e58a1d00d228c4031803f00ca00f40208a27009e28140c38fb1142a34d451c42a580fe28d404081cb143a0b64152808587822882040c04f140a01fc51a842f0d3609a45108081010a0d242ff8935182a154420c8b0c885f013c502807f05ea28d214dc29b01850d9619e89fa86971c6c8e142bd815a4fc2029c79f00a509e6483854b081a3f3c4294205963242920ebc4d30a9503fe0688060810728842e182c280ff03fc041808103ae282403f8a110f5e261c423927507360c941ac8a0d051a0b4c13c8205146109e603f8a1103ae282407f87af130e211c93a8325141a43c413c420580c600fc032803d0082013c502819b144e060c07f87af13062c0413c8283167e081203fc06500c6010401e803f00fe0a3450682bd144223043e69348857b03fc3d789851cd60af4225898080ff03fc3d783651472261463381d7141203fc03f834b146101fe03f8081018602846148a1887ab0bc451b436586ca28840278a0512a60eb61378e6c86cb03fc3d7804f140a0bc415e8c4114710af64c28983050628c44108e6b18ce075c50480ff00fe020404280c30bfe02842e08a191cda49a415e4279944209e44c28e6b1fa20d262e185cb130109e607f87ac83af0a140278a0505da03fc03f80810f5e261463380c301360aec1a480ff83ae03fc5188279101628e41a5c283218d0ce60ba889c85073a8c65c828284f30ce41a68278867303fc5188083010a1f74371883485070a0c8b640ff81fe09e61708a0881ff013c50282d5067209e4a08834d1042330c1e1837101fd0ce617082e71412284419c834b16e228c21a5c04f0696281219cc04f140a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43452f815d0e8e20145618ac11cc2252445c810f05ba0a7419187dd0fbe0bcc408410f80fe2014034874701222aac08783230fba3b1c31b410f81222af40348ac300ca01fc0868a5f148e2b0473089491172057482e410d8e8e10d4087810d0741037e3e28ac080ff01fc55d802b013a26547d8407f805601945238091157a1e9c06f8aab013a3ec494f807f00d2022c5448a5f02ba090455f872322420a3437181371536254410d857907c6101c3209207127e1f8c5f88e0505460d6479b42419f62027403280910481093639485ea84830a34045862d0ad6352438381a103ea451210dc5ef1f5904de13085ef124a2c7c156410d80d2207417c834d06923bc4081863681bf024455e85250056019452380df15361f14560810d1476297a086c0910f4e01fc4f98abf0c5a01943af40df8bde3eb401580df0f4e12e455f87a700fe01945238091157a2714544824d0e46477c3ad877a81bf00ac2f78fad0a4a024455e8065148e1e9c34c80df05aa0bcc1778a8914be44fc35b815d001601fc146810d06b20b4c0c1921f23022252086c065148e278c3e288cb158218b408640df8d3200ac0328a4701222af43d3807f17c22a24171869701160a3452f82cf059a05740c18359243e316c4f1406581be04dc032809c826f00ac06f80411f6104365f88bd90fe23c6c2a840df8f4e01fc0868aab01222afc13480df0bde1d1c8f285590056090454d40df957e2aec10d8a9b1a6a04dc5448abb021a2aac0d38091157a271401580df128e25246038c6711721f2436b800b0116297a06fc7a700fe00ac55d810d155604dc54480df01222af40d389c5055609361268a5e85571c8c2ca85970c861c0c4cc8795094e13b42f88e670b3d086e3d3807f157e086c40289f3005509a63d3807f01222af455f81371512043455580df138a1ac454d8269157613d42cb85950436201401587231d7a1bc441e87951daa23bc7108ba51a523224098841c84d309a440d82aa84d31ed410d42418e461c0210dc1370f4e104a09bc0df0b1220747bd809c821b037c2c48269026e424c54d810d157e086c6578ac309ea0bd40158fb904821c6472187fb0b820dcc54482fb82461dd2120cd631585086e0868abf026e424c54d826901be162452f92d115860bd4015821b1c863ee46b1421b884613d40488abd06b20dcc246837d151212f400582d91fbe233c76a88b311de388438181f1065a112428e803e821b04dc048810d043504de1fc8a5f05f6316401d813713f21a6c76883a919ee0904a4a413787f2297c17d841501be16240488abd157e108c21c813728de03840a6854b07c6190449f8ba9110110e61fc8a5f050a02747b7806f03262ec21fcc091052e0fe410d8abe87f301a456183f905eb09a44f9843884d32aec40d855481bf037c55582f504d22aec2aac555055509a6306869b157e037c55582f521262a6c2ae8ac304d22a244f9802b1f9a1a9a134c0df15560bd48498a9b0c1a1a6c55f855d158609a452f89f300562b0cad8893d108e24d47108bc90e320274595890d06b24b4a306c2f5258d157696882f580d22b0c40d8805157600ac06f8aab05ea10544f987c9157e01040054439a5f62a6a20ac7a7153625448f9426984d2022c40282fd85fa002a134c0df15561f4404e40df81be297c17d84151576206c134893b0f81105606f8a5f26462afc06f8a5f0116002c3d3807f01222af449c8a9b2396201417ec7c90055037e0508091157a1e9c06f8a9b20ce244c48b8bf716ee22e449982fd15120b6403f916b2b622b0455d8ced08710bf60488abd0142037c54d906712262ddc9548ac322d62b0417e8525180a23042ae40df8d62037c17e92ca81bf0a5ca31880510363eb45a4409181be024440e8a888123037c04883f9900a00aa1d5c71924c909fe4f28dae81230244126c08b1f6102461268abf01221a3431280690712372c6218aff05ea066c14884df007609fa048c24d157e1a34048809c849b1f9c06f881b14be2aec03487a700fe1c8c1fc8a4704c2283c54d83ab04990fe63d3807f0e461f9c06f881b1f5a2aec0348639034e0bd442683f913320a8c7d88359188d0fe616c81231dce21c460a917b12a22aac35b883f1a1a030c2ca90fb07f1037e06f8e4f00d2268c3068abf0c4a1a3449488410829183606f802b0d2e393c06f806913462a6c3d3807f148e26845448789239a2aec2c48978870f320424640df813a1d1c55d89a11512189c4708abf0dfe393c6288a47070e037c65187f90e321cf408a8ac3186e18341308c4d141e1a9454d438784a230f41c348e18c4e1a344708ee081bf1ff406f86d8934330b44d08ff30c923fcc35389a091c3238402c49a3978609324d0c2f3190e31c401544b9897231c2353c74700d20dcc65644b998062b12209cac5013a104c25c8abd0376297c54486a70d5a26b42c48aab075e291c0ae82d71f691a9e5628413151201fc55d809d097206ec52f80691f62002c01581c5157e1a9c5558123070e17041e69093153613d43ba43cd95120c945238a1307990e1e62887fb070e1ffa3baced91a2d1a9e03f8ac5013a104c0058a89157606ec52f89c50ee9104e04e8747018a104a25ccf770d4d0ede03c80750bc90ed61b98a1705e20ed213ec80b0fbe1f7413e837310160edc67282670c0e39b21dbc80b142e) (ReplayFast.packedGroup 6 0x260c580888318d617cc180929507320e5c7fb8a4704b21f3434f8203157a189c84186ff1a9a1a443548abf153603240ed8302819303a4064887f10f613e43c28be4840703a419289c502ae13441018303019221f443f8879106e13a441e83eb0c7913464e288a511462214268883d0c7a0fac41b460d80ca330456245f395860c0429945f186020e243238ac7070a1a7a29bc7770ee6083424e84b085e7170453a832500ca2b1416d8abb1f5a33044c388471fbe0d641ad85f910061c646b58a7506b6019456282db157633044be8c6d0a662b0c4c28e6b04be0e3c1798ac300ca2b144e291110962180425191c28a6714dc2e08533048114de53a87c9158e12e653a880700ca2b144e2867f157614dc6158abf0be2297c16d8325198225f44c28987097231b473588470852350c14f912302463f7c6b390d506b6544a2f8c8070cfe2aec03285f1158914de0328ac5100e19fc55d853714be17c694985578b12382229bc48d06b20194562880714ea0b6c1928cc1130e211c1cb8253086e1be43e68ac08a6748fc5a5848c89730c944c3884712f6201c25c91a90ff912e638c874316362afa012c37d004a0df42f7923f07f70df41468ca3022a12e2157c97b17b2260c75188610592379c8e141b1852606c2148c62507f60abc14887a48a1317049dd8fac87f71a3c312840b07f60a14147901a87f718943d282af8f4617cc299868f1632102c2848cdd0be20fec63082af0aae1862157c40b055d14ce3d1868f0c4a326c58c840b0a1233742f883fb17fe14cc30685f30a6e318407080391d0e11ac08286b9169a48ec17f461985fe0dbc169460d88161df4a7b45f3859e102c284868f19ba066c0d083fb01c2385a2f8c40b01c205bc66e45e78dbe1b6ca7784db16410c5e31583168ba303842a18547080e02a4030459981c225522c8c8d504f214fc269865e8af3019c462456b90c2157639085ea8ab34914137455586fe33ea28ec8090b66443a28dc66d0a3a263a28bc28516fd13fe6918cce89cf0dfc540802f0f9e2b1221bc43716950dfe8dc91b0860f0e041bf800f0e921be45a584d90dba0c1c3ee44b99c8e4c4a257cdfb0e8630ac27f84dd0919114e1a182870c6e114ca3880fd027612ba124c2e7049110e6523802f14a9098e02584e7208a1bbc279858d106a1804118812304c610d603388ac8857152c04d88a8883b481c8658a01210510568d1918d1b41104e0b990aa812b45d404a43f98ba2299a1e8cd39149d0f3670690e2876b1c741cb42fd85fa1d1c40d851700ff01fc1d8c7c700550bf63a382fc87532e2421543a787ea164429441af832606ba1d0c59f29690e5692b838789ee01344854361827206921a4c37d1ec90be603a8381045d0bd631483d10cb10bbe144859885af1c2caea42b38be60e72155c8e3159d0aa605187be84370e1c3ff41e79d1a1da468f41c38f52261473589830d8a3a9c24f884907ed06663d1879f1792108c38c866d0db6060c4ef4129a53e3f343c3819902521f4c37f8b150e0a02b44c684110a365082094c199069a1f8c7028129042a2272094c199069a1f8c7028f010f0e30a409487a10db61b7ca7784db001e4f8c0f3824305522e0c1dc4129833230a43c38f01069a1f8c08185bd1c0a070ca08806f0c661b6c36f94ef09b604a400781e704860acc1dc41c3869a1f8c0818f011f9a30a41d38ccd00de18cc36d86df27c639ca039c34d1e021e1c7e6929f18520a1c17c8073272638140f68f371a960e9c1258ccc80e70a1c7e686ff162a1c147d180ad00e60e9c951887525890666780929f05ea0cf417c8f9303321e1c8d68c29253e1e1c7808fcd03320bd419e82f90f52261473582d71c0a086c0f687d313063a8c1558b010f8e2a6c55f89c505de13d439182e10eee20c41298abd126e070c0b986ba85af30a43c382f5067a1ea44c18ea305f23c0494f93930dc60b5c63442f98b521e0c06a828d10a90aae53487c714be2eac37182aa85eb066494f8c29038e497a179ca7505c20cb2177c33d27262eac2c48abb153613d490742d78f8e0662155ca6114b6426c6c4419980760aac94f8f011f9a1e1c6148619038600143718bab03320d3c1d983b11b5a50ca156c23706c10aae780929f0f0e2bc45698aa9158e0a0e57287a9116e25ea134c40d26cd09067e08b9484372d7456141c39e021e1c94f86270dfe420c32c840d080a304c4398bcd21960854702413795ba2bac8f38aee821f0abc04d879f0a6e197c3f1814d0646368a086c5bb1c0a16a4903918b1289040e2dd8e050b5207ac2f3409185be0e52044c79f0a8d01a63c2901080cb02740348ac300ca040c03f87471576201404880890fa226b452f83cd0015022603f8747100a04343ef8637020e043c0448a5e821f01fc402810d0fbe1d1c31b80fd0fba1b8c0348ac300ca291c0818a8904c2024455e815d05ae043c1928b8b001504360348ac300ca291c0818a8904c201fc4028091157a0c8c08686e30e0a3f3c52f815d05ae043e6cd88cf12de3552086c06500fe1d1c402809119b22e74414810d14be4f7c7078282821b01fc402874719b21f6c2c48103052e36dc12885c10385040e03f880500ca04347bd810322b2304c5ce88290c91040e03f810d100a3dec78080690e8e1f7431b870702060ed2086c065148e024455e807f00d2)) (q (ReplayFast.packedGroup 6 0x5340438a9b21e22b0c16d87b112fa31ac4c18ea3186a1f8c3718205148e2c04146894f035e03845bf8c91157d086e3f186e300ca2b1407f8a8905b636d2102c261207e05747378ef882db1f2453a8aab21e22b0c2d9808715360194562863901fe2a2418183430f361ec437189831d4630d40b58a4704c237747cf89d7029a1e0c38282bc82d70d0c0328ac505da35ec1cf814d0e0a01c2065c83d0c79022614e840d16c5021e0438abf15560224065816b02da49cc3cc416d8aa62afc0b5816d1dde49cc0c08ac70fc61f2453a879b240e0d1c203880e82db03fc544805f00b616cc3c19529068a08ca0b5c16b0e0e05ac55e8ac31dde1b8c0328ac501fe2a242a98705162a0e145638723030205b47df8a468303038428785d082db0194562816d0a9a25741f18a5f1b3a18f20b6c75d020a02b4594823282d71b8c0328ac51586154c00680ff15122b04763871b0b6605ac0b687170b62101c2a18fbf01c2291c0c98b93024d05b611287988197021c55580cb0e2a2aac04380891586032c3718abf01fe2a242a98eef040a23fc52380e102da235452f416d80ca2b140648cc114ea260c75195451bba2b0438c872306922b1a065c40b00ca2b142a980ff1512032c777820511fe291c3cf80e105ca197c0b7810f14bd032e205855301fe0194065818102da197c3d0862b0c52178409292b882db05b407089fe8303326c3cf89fe81971aa42094089801a08d455540879556003411a8aab0522154c07f8a8900ca2b14561821b0b6605ac0438a4705ca1ec4130897d130631ac7518089019631c40628631002e05ac561879b0dc61dcc38c89d7049e1a2421889b28197291c5618abd14be31c47308ac10c5a2dfc07081b103ea3fa40c0805b1be502260328ac505ca0a4455e87b1130630d40c181a1243e03140ae8a5e810f154c2d9816b01fe2a240cd808714ea03246048a5e810f066c2a985b302d6003407f8087240e16c45c99324810f03fc00685b30112021c3f1408983361a742a980770a020c1430d8e8f0111021e0cd855302d60a4400680ff08ce086413785b10e2e01840438f6f03ea032a137cb93123a485c50f421b801a2b1c404821a824b01bc17f40c581c2143c2cc400d801a031456387c921e229d2062c23f001b0314563826f001a20248fc8ac6822f34b453a40c5824a01945628117157e1704561872317de2a6c07f8a89018a0c3455587a912fa260c4bd8b1b18da2c045f886691cce060c10182d10852109c4e2868508fa04c45238e2907770bb452f430d818a00342d9855302d6150c1fe87c515823ec4127cf651e6e1742092c117157e03143d18ac300ca2b143918b6d0f51045e07f8a891586031400685c1022e1e7c3d1824f024a01945628df10832272c340424f8f461e7c07f8a89018a04940328ac5001a170452382610f62260c61a87c90f8a29d45608f6501c237c420c8689030606cc166814d05fe090e1868c4a824b019456282e505b6291c7688a5e822f1f243e28a7520922b02062c0c50706031403c81170bd9031608b835901fe09bc50f8d6109b2137406290f11585031607f8a89060200342e082030ece01945628ac7138a1eac4be898312f6261c6358ea3186a2fc442387c505462b0455f89db0c5a060c0cd86d9148e1b8c58a86ff1df240640738abd1a1618f471784990669003627081250e3200340628ac704de1d2c3aa8ac1158603fc5448243157a093c0ed8a74849f019456286e51f7e291c0648d0f14bd090e07f8a8919a21b4c119ca5f019229d2062cfb1001a03143f390f10776556a101c0ff09a1003607f8a8900ca2b1417387f3103e2b0c563894f04821384321897d18da0a34a3382030ec60034523862d022a3cf4625917704660b4c19187d514be19e414e865b02ba2af207fc82301fd04961278117001d03fe286824301fe049427083bb0ec203141204243824a03fc40b87f904de090c3aa8ac108a20efc30387de88a30cf49794125824a1144563469984a229d2346d3f71799049609288230d361f6a092c065158a192452f812505c2190a092c68d024a2c544a7468d8dc6208c2868ac301fe1c644c18ea30d1a187c27287708d1b16e4346450d81fe14343be877f10561c3c64b8c130b7204941df861f049e045c270800e8a1b0194562864914be1a6454d850d148e0b7c415869b0fc20c8c6148aab176a445234dc5890b662aac3248a5f00ca2ee456246998d322afc0328ac501fe1c643248a5f163a347234cc0ff0e761d0c3cc42a18d6e0a821b5c0651a3a2b1207fc8c115821f141b588230ffa2b1a042c1f303da021400784791d5a03fa22fc4b313150dae1b98ac706d6208c22f468d962a037a1b5c33d04810da61b4836a88bf1f1422f8ac086eb205c49094d306ea1d5c0074649913a208c5d689270446339a321c0650f622b1230cc167148d1836175885e8be7038461985988be3325456344d180ca2b141f5c2e715110c0e03282e715890bce40387091b52437425a920684071d9c14684e11a660eec3b141db90120e143b587d90ffe1d6413740c9819217c419285f3060203241ad8065158a0b6c306897d18da0a7c4c28e6b04060bcc1c7825f03b5080e3068abb00ca2b1416d8325130e211c6b541db957627148918ca081930194562860d12fa31b46a1814d05b60c9414f8987108e) (q (ReplayFast.packedGroup 6 0x14a40138a9b0b2a44941544303900e30aa119c065158a038470a8b7f0f4a2af433e815d0ffa201c038421b8406086c52f80c9188e29d210dccc9040700340d780b90b820d641be87f90fee29d425c81c51586190c4c38847046506be0328ac505aa06bc523819b101a0faa0d7c06505d22b1205cc065158a02e40cd8a47035e0b9410141af8172066c5238183035e29d40328ac51cda37ec5448ac30192098452f82850c86260c4c3821b186a211c40181b306b20b1c0a68d73203102e605c8dfb158502e61018065158a0b9c0d78a7500ca032452f87670c86086c4018383091a0c0c3168ee1134e1a0c21884d710521b8437f87d5017235ec35e4303835e29d44c388470436200c1ac8233801a2aec0328ac50192297c3b3812313c60e6452383230ce235ec0a680708437261c42389831d46003455d8065158a032452f89c50e321d5c2468ed1148e40448fa8d03202506be146837d05a60194562828d170e234c3ab800f0e862b0c1be8f1315821c640c1819b034219e45238d09059a0b543d989831d4630d410d8a5f18422a246ee81af0dca2af210dc065158a2e1c3a18ac30336291c14688d30eae003c1be8f1303420b3416a87b3130630d4751897d18d6342433c818315821c647308abd035e080e7368a88835f003455d90111bfe4a6427280330d962a6a08dc2db0f6225f46369052817f07b46724087829a05c431f8ce50a9d003608d8a5f017e2af46688ac7001a12447e78065158a021c3e28ac101ff432c2c48ce504063a7205fc11b14be00342488fcf00ca2b1404380ff151206bc37783f50f523a744be8983093631ac7518ef90c8a4bc4523400d80ca2b1407f8a8905ce02fc3718065158a021c07f8a8904361ea44c3884712fa2fdc6358abd0236297c00685ef138a49441818a47046618fc0a6918d061635fc295430380ca2b1404380ff151206bc10d87a9017e1b8c1578987108e00344be8bf724a2260c7518c6b157a17bc4e28ef9057b18fc68f918d070d08ce08d83ba817f019456280ff15120b9c0328ac5010e03fc54481af04361ea44c38847130630d44be8bf7157a003492882330b12014429583ed057a291c130839b017e1b440dc42bd8236297cae58ce48467046c52f89ab0f3631c4563421b80ca2b1407f8a8905ce046c52f8cd1158e00340328ac5010e03fc54481af138a1ebc4be897b130e2fdc5f8884724b21f149288ac10e3a0e5c19190cb0b123394028820387c6036208dc00d00ca2b1404380ff151206bc4e282db01921ebc53a897d12f6261c5fb8bf1108e494410d811b157a080c36985b70e2620243f18ac7064649641da411b843603fc5448065158a0b6c043800d035e1ebc4be8bf7130e211c9288c6b0bde2714381811a8437019456280870922080c55e83f5184d080e07f8a89019229d4903828d198e202456387c51582432c37f86270b72339434681ed2786120c233400d810e019456282030f5e25f45fb85250466297c00685890d6e14aa08dc30b1a4900361198a5f01fe00344048ac70c8e2a241af808700ca2b140d782030f5e25f46368bf718d617bc4e282bd06461f541a29207068e12441828abd04361c0c181830b02350c16248808700ca2b143d7897b0a4a17bc1a486251072398c18286910d1e01f454d83e325c63a7496185eb114e166a1a4c6390922297c0328ac5035e1ebc4c18b0112fa2afc3918765069244ec5e48bf7010e27147e18d0c8693297c0438065158a06bc3d7897d18da1494523830d1536102435486b711510c363918b1c860b189432d864b02f2066c02942bd801a20243f186e30436432c3cc421b8466297c07f800d10122b1c544835f0406086c55e423381fe00344048ac70c8e2a241af808700ca2b140d782030f5e260c751897d17ee0d643b38343189608cc3f186e3057a2afc7688a471bba1c644eb8f650dfe1e0c4fb80f925450af6371808700ca2b1407f8a89035e1ebc4c18ea312fa2fdc2f78723055e470c2cf850524a6240c07384f718621c02119c58919ca14ac04d9270801b080c07f8a89057a0034672834506a608ca168c0c914bd00361ac800d05a21ffc56342d1857a0b440438065158a03fc54487af12fa31b45fb8c6b0bde27141af8647239a0d0c9038abd14be124410d8303046a093c08dc11b0a550c0e96180a30c7620ca10dc065158a021c0d787af12fa2fdc29289c5055e36cc10d85aa857b0af43ef421b82ae1adc10d42bd86b2003467287ff05790b460328ac501fe2a240d787af13063a8c1ac800d06460e2c8368ce5057a20043ee87191e710af61ac80ff158e191c1468f370f3109be636905317ee31ac4348235049e14ac0ff811b1b420cbc3c9424f8a4e125c18542359d3a19040af830a84374a0429641af9586207c33f90f10481021e0d78a5f0406021c563800d01fe2a2440480c90d3106be5558203010e2b1c9398d270a3a02261a1869e810f2aac0438abd0fce09044a785b30c4e190c37f90cb12fa1e6c191920718da022452f416d8c4a398c3488914810f1f2453a808700ca18e43f38aab21e206bc903816d157e1e64102c28d0e0a18b45bf80e1122a281c0fa86bd238a26cca60416d8f9229d40328ac501fe2a240438a9b02da297c16d87b113062c048788c91158506be07f8a8900ca2b143e48a75155616cc0b68a5f0436) (ReplayFast.packedGroup 6 0x8042dd8fcf120e2af42de858900ca2b140068abb01be2a244e2836304821e6414392a324e2344c0f68b15057605340b88113002a2f3416a8a470c5a1ec455f897d130625ec4c28c6b186a2c045ec8e6b0c7e230c7d681dc86c70cec483836301ea29d21b1d35515860cec2dd8fcf1c0a0be4ac78a46867701c4006833b015a0d241a187830f32193c07a4349850a184c34f433b801a2aec038854b07c609e419d879b2a52090434f840709524d5454d88291586051c4c98abe86772af43718b85028d09e62a58279081a195ca94433789622f3a188c7251c3907762fb8551097e0772183c6350cd50c1616d807b02ae3aac85c9123129612843c941d78f3e241c20681d685f3037c5448065158a0b9c3d98987108e261473589831d46037c544800d1576048c0328ac5138a47d480983591a0617fc1d5901080e301c4070416b84c2048c8fa90130646340c3bc931f0c0103d605c828526aa0d0c4888b8b02d621d495191e301ae03d20b5c16b11f50bde24f83f685a3017c70280e1081a0b163f182ad86464d9a154c62912310a8e1be8807247e0fec3fe4293900e1552147c73d100e0c1c3fe425b89de22c20acc5891c0a00f455540df82b2037c55f800d0172178a0acc0df157e0194562815914be095c563825b05be0a3c523405583360152147c0df157e06fc7d8425b80ca2b140ac8a5f01be2afc3d7897d18da31ac12b8ac7071227143e28ac10c5a3ec4180833d06ce0a340df899106323c3c79b8a4702f2021412d86d905a619e48418abd02ba010a12dc065158a037c55f8257158e056452f8fb1037e291c3e28ac10dc61bfc7178abc84af202c9068c8106ed037e006825704b60a3c563833d13f6037a147c821067a0db491f87fd194641443bf8f2484b7095c331800d04b62b043e28ac710160db4654937084b700340328ac515861ea44bd8bf104ae096c1448ac71f5a0a8a144c33d10160db49b887fd16a2328a12dc00d1576019456287a913062c041c4897b17b2095c18083630b4e0ab4334425784ae2af40328ac502b2297c0068abb138a096c5558fb1158e202c14487a912fa260c4bd87ef16022f645df83730ffa1c642f586690312060c02a8a4685133ec456392f3071219da12dd2f315823c0412042578482202c0ca92f315821bfc5e28c13173a12d447a423390161bfc5e28c13173a102447a421b9016214c0ca420383060a341b382d2835f0cdc14382bf05760bdc0bd415985d60564643824082b300341a6815915823c044ab880b0c6e041e083941082b31f142f840b5869a27ea038c0b5158201c43e28ac680e302d456080711512202c0ac87cd14e90656405934682b31e8c086831080e3051c4be8c6b00ca2b1400687a30f3e02d4560852515760564561819514be2354038419582b22b0c0328ac5001a2aec0a3897d18d61e8c3cf80b51582149403880c914ea1e8c0a38159032a488409c8d44832b2b0c4c18b011d4602d456081af0dc6065455f8ee92a8a2a6c18b8a46832b0194562800d15760a4454d8d8926be1c640ca8a46835f0194562800d15762b0c4be8c6b0f461e7c05a8ac10a4a01c655e80710dca1cfc6b7814d035e07ae05c8abe835f260c580897d12b21c6c3348ee903060f2412b814a821b16f40864159900e33ec1bf8532816b02d40ac8f01151218d47318a7501923dd452f40b582b23c0454480b503d606bc52f41eb9416019456281591e022a2405a8359001a2aec7789355158647d49828a470646059c3f18b150faa0cea0d7c0c906fa29d20acc24103ea02d431a800d00ca26b41b3837b105a1d045b240b5816a051e03287a9158902d60a380b5158e056455f863513062c040d78ac30df21b6c3e4871914ea19a41498b66835f2b1c3b38fb11eca3c3c8bb94ef068e34520a3c0b503ea090205acf01151202d410181eb1c0a056455f8065158a00343d48987108e25ec5ec89831602051c0d78807158604bc55d88030e321b245df86690fc60c8c7579013131d02d60328ac505aa0b9405a8a468407080c52f8159157e051c0328ac50f5225ec5ec898316020a2431a89c510061c645df87650cd2060c23e86190295080e0ac8abf035e201c5618f0115120194562812f138a032416d8cc114ea260c4c38f651e1e2c0442387190646199c7578684835f26b43e88a7514be03247808a88828f051c7879177022a03ec68a4147828e05640068a750406086c3f981ae84371384a7785e88407003439e85e2835f3c043e882d11511051e31a80170896051c70341598172356c1ac8065158a0034563863502b21ebc4bd8bf117b2005c9a991130aa21fc420c819d8e3236fa0acc2d5022f0a3c4b340f3822a0be205cc0b901e62a241b9880b00b22b04006880b06e613fc08a899125e503ce10180f3022e03cc10180c9027e297a079c065158a003455d81af017217044e2819b148e048c079830109722b0c321826123ea26144c38e6b108e226c2ff40f3801a2aec0ac8123052e066c5238183040606bc05c85c1138a0c0c561864304c2260c4c28987186a39ac423825b21aa0e746b380f30669056610d82c50336291c0d0818304060194562800d157606bc05c83b70b82271452f8cc1019225f44c1897b14ea2fdc61a8bd904fe08cc5558303158609840d9814f02ba056455e8625033a197c32d83e30d1e)))) (q (q (ReplayFast.packedGroup 6 0x2714033804d105a02e40ab8135028e26b4555414782ae00f42c49392826b019406f8025001a20b43cc809f14be2a240648a750e0e2d7c3ef8065158a037c544809f14be0dac4be8c6d00ce003455d89c502b102e60328ac501be0094006882d1512027c52f836b12fa31b463582db053a392c31f40718dbe1b6c26d8466809b019456280df1512027c52f836b12fa31b403380250f32032453a86f9009a124490387e30b12009406f8a89001a2aec0328ac51f5a3822033c2db242501363b38067001a2aec06f8a8900ca2b1404f8a5f05b60dac4be8c6d130a39ac4c38847004a2b1c03487c518ce2fdc4e28793009a38bc485892d02461b5c2ce81aa80d30cc43a2829f0fda448a033c025158e1f143cc809f14be0dac4c38847130a39ac06f8a8900ca2b140068abb019229d416d89c50bbe2aac03889ad105a1d9c37c806907c60fc41628e050172080403340b9804a1e6406f8a8900ca2b14006809f14be032453a85df15560b6c03889ad105a1be403483e3058a38140f687d71b4238bc0a68a4704ea089a034c0df004a00340328799138a2b1455d8a89013e297c1b5897d18d62b1c3e285df1556032453a89ad105a1d9c4c38847130a39ac16d86410c7a057c03381f104b5019e3c986f30e8a04844b0835f2162019a012c0df1512003455d809f14be032453a806915860a3c012406980d22af404f8a5f06d6260c751897d18d6019456280df1512003455d89c50e0602e437280f5026a051c0a784a70e7e167a0a7c09f14be0dac4be8c6b01be2a240068abb130a39ac27981f11f09051e04f8a5f06d62614735897d18da019456280df15120b6c0068abb0662448c14f413580d22af40328ac501be2a2404f8a5f06d6260c75180b90dca0b242e080f512fa31ac31f815705b6479c3818959019229d42f5889f1142077c24a92390d8503d6390902a817301a455e8065158a1f9c04f8a5f06d6261c42389851cd6260c580897d18da037c54482db001a2aec06489c510ca219c05c8abf01ea20f41988121053e3abc1ce878501e21dbc33386930bf903d605c8abf001a2aec06f8a89013e297c1b587e70192219c4c18ea31d4e0c442f540ef82ba38bc048829d01de20f2053c5f7115e07c425340698fce037c544809f14be032453a80a70d7e0a3c4328867158607ac37f862700ca2b140068abb00d2291c09a80f509ea2a6c3dc86a915563a7c32c41358dfe027c52f836b12fa31b406f8a8900ca2b140068abb019229d416d89c50b121f8c1919207053a0a7c248814d01e2420c25386a9041a097c9ae8a9a81eb027c52f836b130a39ac4c18b01001a2aec06f8a8901ea17dc12c85eb0f0a4a3207ac09f14be0dac4c18ea30f0a1dda034c09f14be0dac4c3884713062c04751897d18da037c5448065158a003455d82db138a288c07a8331094e13cc03440f584c23abc1ce8121222201a2053c09f14be0dac4bd8bd913062c044be8c6d17ee037c5448065158a003455d80c914ea0b6c4e28ac101722afc0538a4714464dbc07a8ac3052639e45818aab0646162482d829d0b4e053c1f440f580ca2b1404f8a5f06d6260c580936f12fa31b406f8a8914461f9c4c388471d46003455d80c905b6271438d826120221f0c2768578814f2b0405c8abf014e027c52f836b12fa31b406f8a8900ca2b140648a7505b604d407a8ac2826b39e417986a306463c2c33040f5834e2b0405c8abf014e027c52f836b13062c04751897d18da2fdc0328ac501be2a2416d800d15762714726871b167e15ec07a8aab026a051c37384f30695051e82d863905b6129c262888b167a058c1e38ea0826b027c52f836b12fa31b406f8a8900ca2b1416d8131054103d605380df15120194562809f14be032453a82db00e203d43f1832304d2481a07ac71b013e297c1b58983160239344c28e6b1d46003455d80df151227142c4821f153613d421082a50c01029e04f8a5f06d6260c5808ea312fa25640328ac501be2a2416d800d157603244e286e318621c240738ac31c9a1c6c188834b167e15ec27984a7110a23dc09a83cb0d85027e0a38a4701be2a2407a8ac304c2019456282e50f5a260c61a809f014e081c17c8a74840f0a14951837d029a410a07ac09f01ea003440381bb2526114c34f4147850a0bb49208065158a037c54482e700ca2b140068abb01be2a2405387a9130e211c14282ed1d720aea04fc065158a003455d80f5155609043cc80df158e0f0c41686f90f36162454480a706860a1c15d82d50f5a25f45fb8529130e211c4c28e6b18323f0414b89c505da291c091809f1c1218043f684992282081c1cc40a780ca003407a8aab01be026c0538ac704821e641e1882d0df21e6c2c4852b17ee25f40a341fb86863f3c382869e814f026c125858901ea0a1405c8ef3014e1e940fd8a4706760a1416787e5257107ee1768c0b03f6064c1ee8092814f026c06f8a8900ca2b14173800d1576048c57c8987108e0a14125858906920bb460582cd03260d641be83990d3e0c8c3c18633014d0d2604d80f51de602e41258589148e051419dc2b10fbe2e2c4038a7505f22b0a0fdc28518161514166837d03f61a7c3a993028497019456280f51556037c54482e7183103d6038833b120e0d8c12580f50691092e1b1833b1c0a09043cc824b03da352a1b1c33b1c0a) (ReplayFast.packedGroup 6 0x11f601285a302c609041f48a590d52048c3d9897b130a2f6473585ef0396188493785fe8187169401980250482058c52c85ef07d211f43d9898518ce39ac09180c301360a0465b858909491696012824102c629642d183e90f6611f435489851cd625ec5ec85ef0396188420c889708c911f6120816314b229a42f783e90f66261c42389851cd625ec5ec8983186a29944d88025147a09840e586211776109c09191f513ce221c2ff90d51a0611f468583348b4709041f1840b0c1e29722d0c02f01e50db62c588ab0a5508ce4cb82890465058e40580b314ae0db43fe87ff09c226440b18115001d16663d782408b0f1ea44be8bf70a561624a9441a98ee612743bb40478b9606a2022c04700890e4e209839289cf16cc273458580be37520a7c307029d09e646a8278895f201c2574583901623220edc37d03b5120e40584828b03016c9e145678ace17b22bfc5670b7d004e2b380128aef159c68a40158ace0052071c56701c515d62b38e0e8913159c244448f8ace123a006c585001915ce2bf800c8ae3160400640dd81ba0032069c0d300191206240800c8adf16bc00645698aea00322b1c56f0019035606a800c81b7036c00645618aee00322afc573001915562b8800c8a9f16a4006447b88f600322a2c5ad001914e62ec800c8a6f175400645338b4a0032293c5a30019147e2d0800c890b12140064487890e003223fc47f0019147628f800c8a33146400641a98e461dea022c0450351143e01085368a1b005c4c444ff99ea032221bc807086d13be1b984fe89cf1f4c40844dd891a405a075c55301d5074635181d084f3241c13c44db8156354226ac3c70f1d1346000856889730d0c327449b8c62305a24cc0211029125e0118fc283b743c40ed40e58c4e03920f7c2ed03dd119e1468466832318940c8449585da17d2241c34d0c4511668ac8a1688af154c2d844558aa62c4a042c1f50109114e404845688a3282c070444d96620b22225d36d043910bea85806488274bd413443fb97d60b221fbc3cf08990fc668c82f287d7160c00643e985c238da1e5c587001904963e282688017002c09243c98016139a102c00b04090f0e005885a8777002c42b427d801609f21dac00b11f90ec6005898c8417002c10543af801610ba002c00b00090eae0058b26873f002c22a43838016434a1bfc00b21850dde0058e0a86d7002ca4e436380164f9a1a4c00b28710cee00594408627002c9ad431180164e4a184c00b246d01ae005806a85ff002c72b42fd8016280a17cc00b05fd0bce0058a5285a3002c56842c980162772150c00b15290a3e005882c8503002c2af426980162ba212fc00b15d9096e0058aa684a3002c2b1424b80162ada120c00b14d5089e00586ba843b002c571420780161aca0f5c00b15b5077e00586bc837b002c35a416181c201bc2cc81610a91025604a868083630edc987402f8e7a0a3c40386f91b4e36a4017834f0362304a017c8071b4e06f437c828f0e7a00bc0848357043a085c21b8fd70c6633ac84441bd8df2201c147873d26d61f747788fcf03631ff42558f288303002c2b0416380ea01e4973415f8c520f4c32f4159837a539a0a7c6db010a1b620a3c7370a7225a209dc7af00c9043648387de8037006c56440f38f96299a00cc01915490096017802481bf048c546402d86261aaa015c5ff0bf6162c22c400b805a002c01580b3805e1f3c012402b805600b434b409d88c62a445478a9321222a1204cc13b0ed901067b5804125f9022e543858b151501fe3d081588083138426a861a805b0104016809d0b52180a016c07f06fa0104146808b0132201459580df1c0a26b427080f3068a0a04016409981160104046c28d0219022e03f837d0e8e01044028b2b01be053c4d68ca31ab64c4a031c6350361010604e804101660234595807e80830234045806300820a34a3581a501660b4a045ce0f21cd018e04581470c5a1d34031401b94c22ab4524801b1539022e045828d01321ab417e862d011a02cc0b18d9902bd058e79f863682bf481c5af8b9d0db1051633d82d2816702340b1800c8133023400688050761022e020815f01161edc0a2408b82be18cc31a879f00820bf4045808d0d5a02cc356828d013203f458a8eb10b7e0c241878b9d05a61b74a3381a482bf0104046800d051a1e9470792b90f6e1ab40af816386fa0ec20afc28d05a632140d28b1503e630320acc6330d9a034418f404185fa0ebc0208147029f20143568892828f023403f41358f8e019206fc80504a103260058a80817329644978a86813f134c13c406580562bc2026ce05030100360128799013e297c1b5897d18da037c5448065158a00340648a7505b6013455e86ff017220b49c98bc50646481c14e84b5029a353205cc0250f32037c5448065158a027c52f80c914ea013455e80b903ea1bfc313836b12fa31b416d81350646481c14e8bd505a205348418d4d096a50ec7b891cc826b00943cc80df1512027c52f80c914ea013455e80b903da1bfc313836b12fa2fdc5e290cb0b12381455586f70a5227941f186a30cb102e601287990dfe189c04f8a5f06d625f46368065158a037c54482db001a1b7c36d84db1e4e353432c814d053a0c8c5e28781105901360068abb01be2a240328ac5013e297c1b5897d18da00943cc80c914ea)) (q (ReplayFast.packedGroup 6 0x87c18b84a50c5202a461887e306461aa42058661029a2c6404f809b0ab2368c2dfc033052913f64df8aee861f189457f8691282a19620a5c62503424e5400b80ab238a398c2ba852707d61f8c1879207029613f48ce45bd8f920192267c527099d122e31283cf0d22122a2dcc0dd0ae116de3e3851881e303c41854533a64a187a28fc51f0a6601822b1c7c901910b5e084868b208e0b5c77a408f802a023a291c5370c35100e293879a801702ac00592b887931f8c063854a82f30f2473c413d879e1894012865b0a4616dc055813d080a100c2b181788b6f202c31280250f4a16dc17c89668b6f05e4070805f0ac7016c2bf8476879f1894348867103362bfc32c8757079e123469e4521881e338c6ae44cf8a3a15ca245c19b0a410bd62b180dd0fc618a46a39206819f1a8c2d680cf01aa037431482f50cb2074425a8572819f1a8c2b883cb0ade151417a848b288e01842678275019d16c68e687dd0a8a481a2d7c6291e8916b63158c7e8b5318a420286588b4b1894348901c8b47162441f85c708e715bc23945a181c2488409cc13902d20be416745998c4a2064147868b122a398a24ec49d0946128480389ae8abb1464867854b0a8e102c128455984d20514257c7c500c911ce2a2806088db2df490b8098886f01d404c808288370d0c9628c4b1de60aec15f82ed10e90f7605082d91b910e4e3ee87db0a8a304a189c573297e0032153d03b12fe54bc2b8427b824a01920eec1910731071611783b70ae10646090865082a3163c328414588fa09a200fc0070dc600cc012890f0c222ebc018801f0b8605144c1897b130a2c045ec8e6b0c4200040c886e50de21bbc0a88adf1bd2109c42541918c42170c4e98ad715aa1d9437486e70852212a0a2c03115f2051200fc0330dc62ebc018890f004a0aac308814507120b9c57c8e0912f626142c58bd918ce39ac00f415192d61b940918ace80632a4c2368a90800f0544003837d0d3d00ae2578807086e00c413d400782a2001c18180f300560516134825f0dca07aa079c80901e500ae019802b0342530ca534035a56e052a015c6e300660544003802b0b0614941428ed10606009407087a503220b543d9897b130a2f646338e6b003e00d43d989850002261c4238e6b13063a8c2e187cb12d6293c548839321aa457c0b588870669007e0008ae7159e2b6454982ab0c421bb43758123110e13a42ff8de910d60cdc220801e80570c0c00880250056162c308402b80221ea44c28e6b12fa2fdc295802b115600d65ab8acc805722ac567401180222ad2003c0330dc6001c405828519a2385c46a80250aea00ac2eb840907c60f4ca948fcf0126162415d82d5006a0a8412583bb05a202e677f8528806b1ebc4be8bf70a5202e47c78aac805700cc37180071016201c1428cd11c2e235401286251da205440e281dd028a200c18985c103060b3416a80350f5e2614735918f054e2a145528a9d024600aa153c0350f5e26140008e6b12f62f644c18c351d460a9c5458a4917322b3a153c2a71526209455a42a79c4e23cc2a8808b083e0a9201ac2a105e6097c12582d104b600d42c58e271c8237fa0eec0330dc6385c31282851b32071646a82850cb20f4c67187e3054e0b32003c6251c2e001c3fe86590cf2530a0a8c0330dc61d343168151009e0df40a78c4a809f18b43a686db10520a1401281c50f4a0f740ee848d0912013ca6141dd8c5a1d3436d8829050a136498d8479238a3c7ca948bd700b6332a0b1c2c7057103ce2ac87fe80670094079803303b905463a688092aa500ce019866302c6296412089b1004a0fa42398a5b0aba298c2cc86950d3a1ec45348a3d12fa260c4bd8985130e09846358ea3186a2f64735884718ee188420c87cb14ce18b43a689a70306487c0a885a1078a43ec31e87cf0dc6295c0a780ab06fa106c18d45a18c4216844578ef9202220f4430861c8b43188427688e88b330094079803302c609041f480250c5a1d342cc868112f61064766455d804a00cc120816314b211cc52d829114ba0fa43d6858b130a39ac63b889888e7009423980f2836f16340db42a58dd21b9c09082a509621572239cc7702c600bc1208a5907d229a43d989851cd636e2210c7b3130a39ac463858909ea22bc012901f130e211c4bd8bd913063a8c3f38621083e09b43de8739047611ca0aac4191b7d00ce2d18a61048210843d8897b17b2299401286c1006600943e78a57048210845328fe1187500ce2d18a6118ee00942d18a610b4200bc534803314c609040b18a5908421ec44c28e6b12f62f644be8c6b14ca26c4310842702aa029e39387250f0a167c46e82f70c7a1bc43b480a682ab1ec44bd8bd90c42109c39389851cd637648eb876922221e146a781551b69168e1c285a181e60092019c0250b4200ca224d2af0e6100ce019844888fb1f2c012444994c2009440486d30f9e295a210c1631c6e09020eec38514c1072e32c865f0d522792019c24102c6299401283e900663b5c52d40c389ea1dc43bb80c30842048c3009153036f163c38e40c389ea1ddc12c94ab08921114894812311e618042e2858f007d00ce0b182410bde0fa452c8a6914ca26c401285a50066030c23e8a3d04c2072c3d9898312f626147518c3517b239ac0db81b90c42062433290111bba08340ee858f2221) (q (ReplayFast.packedGroup 6 0x3dbc9aa825f004a0b4409187e30f061b8c3838705015a0afc15d814d05da0eec1798e8510ea05ec25686351eea139412289e3119e234476a8ea30c8a37741f187190a9a1b8417e848909ae0e0a271c3db0fa2019414786f909c513ee1ed828509f616442d983850fc61e0c86580650e0e1c1405682bf05760bb40bd80170b6e3dfa2c8c25f04b61f4414282a105a20a3c04f8f6f0b22162470284512b1e2dfc1798979043916463f1878321c602b41d844fba6aa1be403284e38fc610de3e3854e87b709a41ed87cb0a9d0f6e1ed8437068603241aa8fcf050a16f4404927309bb114c25991b30c16187c27085dd09b9075e7e7834311aa1c4c20681d7097323ac2a544379a4e09ea200c28505da572c6bd81670576184c20b8437002a1002256c5ff12e23be2122c3592985050e5fc891106fa050c1228f3487b702241ed444785da195a1edc1450b7e09a49aa84ae87a70ec42a383d321c50ad623f8312812b20a43a6809483f73dbc16582be83ab077c627817a813f241c46a8cd104f2027c25c80ad186254a43f1840d11d505c6384890711aa54a413c809f0fc6017402f82b51f11031e14b852505aa0a140fd8171018e16ec124865707b64d543d2809f03aa076432889f500de10ec1e28f6f003e0b3424684bd05ce2a2c5498a8d151e118c0e143db87b607ec12481710b76031c02e834311f60f7e3ef8c97051d0f6e0fd82e705c7236453741d98b76094432885f283ab196c30e4197952e0b9452a40c785c60d0c2d981fb05aa092432b8197029a031c0ba854b05ce0f8c4a58a8c832f05c402e805f05aa07ec124865701d600ec1718cef050a4aec0cb87130b2228aa0cbc03b040e07640ea81971cb90b8e67785b302e201740fd828505aa0ae43c1814d082609240ba82e7152630fc546417183f60a1416a8fcf05760ae4056806102e209220fdc2a1050a0b5417182f32b9607ec7e78061015a0aea0fdc2d505420b8c17986572b96381414281fb0cb6152c2a384b7088e49cc12841fb80ba0b5415082e305e6195cae58e05050a07ec30983df01d61f8c02e84ad192e12cc2df87a50fbe0b341ed84e287bf0a8417182f32b9638143c182692646087416a825b07be325c34f87df028a019414786af08010f7e15082e305e6572c70287e283f70a8417182f32b96381414282d503f60f7c29f85f303260b3a0ecc03b040e07621efc2a105c60bccae58e0505aa195c2a182850cc23f7416787db032601bc7b783df04d212ec30a87c500ca123427d83768cc30b5415082e305e6134e14286570f49111e03282a109a61f1c22344d385c60bcc11581752bb2134c0568f991f9d196e15d854b080e3f3a32bc0e10ca3064c4bb444780ca0a8416a854f0a32111c05682e305e6194420083130f8a09a43c1847f1f9d100605685190a9e0d0cac884030fbe184c03084ad080218142b946518a32153c1288377226e0c4c00695910df61e6a223c5190a9e019414282d5057616142a3854b06863f3c89b84b7001a15cc3ed81150c12328c1db930f024906763d1819319e1043e3e5851880c7154c2d9806500c62b743d8897d18d6043c71687e2821f1464191810f0136153420392070c9d043e85d806480c70a5c57588c1085e019437f80631552154c205810e80c72bac22890cb06461bfc14b88c1085e01943d88987108e260c65c8a9701c214643d18063088e02ec1cc839d06b2098452a89cb0b59018e14b842f00ca1ec44c18c35152e2bac20c842315ca4cc452a8261033a11046ff81b903060534031864f8f9e2a0a0cecae500ca0b6c3d889831d4606743bb44cd8e4a2f92245ca5513ca3b04808446f80ca0b6c3b386bf0e3e0cec7c591c320222b7437185f114a905b6577806515521ea44bd8983186a3a8c19d8aeb05b60c040b685790e3e11bc2e7841f09d613320b6c3590c4a2bac577822901ea096411b86e309160a347318a5503660534910815f0aea025c117411782da038417c81168c8f047438e44a98a32190c867800d0ae212a430246438a32151c2a58609095215ca2d2c5f10b4a103470293cc8c77197c0a68da28c6f2a444ea876723461e4a317c23f15d518a65668ac923ce2b3a311c71700c238142a381050fc503e62a785190f06432c07c91370a9516762ce84e989d224aa30ec2510a8d186624285728c270a1494d806e8c1f1e8431a86330c5d181e23f86de8c0703542fe8f7301b9044e08983ea8bfb121c31986d88beb17d45bc85968beb1e8431980dd063d165e0f6949906d215a46f643338b2e165419984e9117d14be2ca91290a5d17c63128e888bdb07cc3aa86da8bd353f4503800f0a3a14e42b945e3890a1604503851e849b1cac12645e18db211fc03045d98f52162c68845d58f522f9c6c4451f8a3e147424285d18a6e15ca2e3c47f0ae5171659e883c894b0d44325447d81aa003218bc5c310950b7e14b82df07e102a62058b190d5227fc10f84a501521ee432e87130afa0c5c134847d032a12ba23ec47d0b7f0a3c3ef4317862e087c25280a908161aa432e814d15ee026c60885be862f087c25286a9081602a457b90cf0b8a0c5c1f445c5843e1294354840b01522bdc867824105b20a8418bc9910d3d02a610f84a516320c5c3d08629013e02a461887db0fc617142e3824105b20a841d28e768b8f0b544c083e88b8b) (ReplayFast.packedGroup 6 0x39ac423800101121f443828f6f0596013c3cf80e1018a004c21f810d177603ac3108419070600b422f40eb959e2924a63811d1d5e167c253883d138d0226044809c818b0bb4269401f813a01bc03b9355004a1f9c7e785bb03ae12441a1832302f6031c12887b30be625f44c1897b130a261c0978c6b1d462c045ec8e6b108e000407581df087e040c1ac801f0d7e1c1431a8095021a2eec06286c1154a404c52140c5959e2a74a638eaf0189007e1428297003e20bc1f18fa10761040e0819019260a2922075c2ed03b101de1428fcf0b760d5440484dd121d01be04e834305c6049c037809d1f9e01dc21d849106860c8c0bd80c70f5e25ec4c280eb17b239ac34f87d10f8e0a3c5418ad30ece0d6c2e181231bd20e842ff4127813a3f3c03b84070b760d0c28c854b062611fc34f407780de02747e785bb06860c8c0bd80c704a217cc09780770f5e0b8c4bd8bd901d61f1c5418aa915a60d6c2e18621224a107c26840eb930e211c3e39335073101de2dd851901620ad42a3406f850a02747e785bb06aa0d4c03784070aa603ac03b85f30a9a1e7c677870505620b3c0d081410bcd01be677809d068605ec06381270f66260c580806f040f1f1c32740c58b3e0e3c08e84a7107a1dcc39c8423138e146a04fcaef06ba29fa037c09d1f9e16ec1a18519013e0314189847b00de529ca1b833b06ba0eaa093c09d1f9e1244191817b018e1ecc4c388470002049c5ae816b03f7083c1cb8647073105ae3d9897b17b21f1c554841f0b9e1542093c343018a1a7a081cacf260a2a4a062cfcf0b760d0c28c847f0626027a058c5190206151a03bcfcf0b760d541a984070aa603ac28385f30a3246cc00b87d50976123c26c8077024e115a04fc5190b76152c32184b725b9027604f87d1013a03142d98e050b7602c448387d3050a563c5bf803902d64d543d281bd03f6085415f8207070614ec23442079a56135c10342bf8a263484103c7530db905ae0bd80c50b661002062c09f02f6031c3f1878321961b8c37c80ad018a349c14282bf0576053417688750f6624444be8983130a261c6358ea31cd6211c4e78da1151a2b2456c8a4b02d629e2086ca8f15c22b2c53d816b14990316103809e818347144a9409f8182349c04f9355004a05ec14b810d050a007c15f814d018a16246d08a8d1f1e2b22086c0c1013e02740628e050b7602c42a0853d1a4e4d54142958f0f4a00e44fa82fa818b1f8c06081430d3d03060868e050a9e162404e80c1018a0f7c0bd410d813a03040628431087a04340bd80c70fbe1f8c59186e30f160a1415d82ed088e11561f187c702e1111e01c854b08ca444c632443d818a16fa218c09d01820314086817b0a321f8c2a586e307c60a1415f814d02e236849d34161801a40ec2b840c58b66154c0b080c50a8e1534930840719de36c217dc1bd220103060bd80c105f610062c4854f1c0a0f7eac787c707a72b4c54b8a550b8628ca17dc0ad01820a9e2df8c970fc509e61ef879a818302742d985530182040c3e390e082c323544ff41038a320c4c1538542818302742d98553018a0a14056879b21e209e4200803901821c5c25b84b308aa11ac0de84310a6903060f489450106119c48e85770a02148a04ec0c1013a38143838103120e16cc1428f6f04a2058212ac7af12f62f643e38aa90d822b92060c09d120e09549aa85b30b1205ec06382970f66261473580c1050a007c15f814d1b422a3454f8ac92b622b62060c17b018e0274483825526aa16cc3d9898316023814058854f052e0a1400f958f0f4a27d421e87cb0181095604e89070a9e16cc2c4817b018e0a143d989851cd609541f18541057e05341e98cb707a6252c06f4255813a16cc058825504a2152212ac09d0b6602c42a78589018e05ec3d989851cd6260c580847504aa170c2fd87cb12d5095647c94e2813b02743c190cb0fc602b417d8d2704a90bee04e8207a1961f8c37c86e30f0602b402e87d102f60a3c14282bf0576053417689f7002e3dfc28c8da10f8e2b7204ec2fb1a4e02743f140c195462a444b28ae6813b05ec0639355013e1ecc4c28e6b12f62f644c18b011d4600ec3718025018203842238207013a10f424a85c30c42463c5aa87bb2a8a40a2223c0e1002e1e7c1428931034230240ef40c1850a1e940608376887b18a45668a9d159e2b2c726843d06950f4e4a58ac885f71f8c13c87df05f61f8c13c86e3050a05ec0638cef0f6625f463583d315ba0cec31f814d1af60afc0ef89f5122a1e921e9c7c702f6031c3d9898316021a7c28c87e304f233bc28a87df0802077c1e990e30a961814037857322fe36f41edce350f8a19ba1e9c5190fc609e467785150fbe005c8df82fd08ce124c10c85730c121bea17ec4810ba109e6413827885f70a3c64b80ad04ab09441e941718d8a2b72086c10d02e20a3a0bdc2a1050a0f6c3e8817b06460d0c7e787d703ae1f5406482fb080e0bf40129355070a3dbc16883bb009e0b2c070812f088e0874091825f05920bcc8098255119e17fc60a84e50aa210641c142cb8596152a17ec34306910bee12d834926aa0e1412f82d109ea0eec02782fb043905ee1ed84fb02f616cc1c285530f0601942db85b482f713ec1ed82850542138c012809f02f63814228958f03f621d448882458f9e03220bdc1eb050a))))) (q (q (q (ReplayFast.packedGroup 6 0x31b4016852500ee38945ee91ad0f9229bc53c806900ce048c01a40778f925432016c013004600b428c80e1025e023403b8a6d00ca278454b842f04162b4c660897b130e2f6442386210f962bac37c87e3060e0c8c38c873b07862b94957868480ef16dc016c0130046020c2178add0276261c42389851cd625ec5ec897d18da082c3b38ad3152e27840328a6d005a10ec03b85c30f962bac8248ae51776019c037c9851cd6048c0378887066e17fa03bc06500462b4c54b89e1002629b4292807702460a3406283592522031c7ad40838046020c3e3807e8107020c092409d85f20b32041c7c7004600b403f801307d2149403b87af12fa26144c38c6d1cd6211c04e808300020a3406283590f8a4ed41eb806912d6031e1978034818b01fc2a78013018a481c1a384070a96433c74381c4818b153c15380b181aa0c6a04ec02300fe004c14a407f8a9e26b414786f900fe1f8a041c023235901fe031920680ef153c00985c10ae203541538345240e101c284402d805a146403b85b70c9d01de011802d222603843cf801300ee29b40328a9704162aa4660897b02f62f640fa86f91a2e2fea03bc5b7005901be2c69488806b17ec86a859c805b00d4016864f0f8e00b200fc01f151500b6037854f006a00b401180130df21f8c6db80f906ae085c08e837680df153c01a802304a202c201ac02d0046004c01a854f1c0a01bc21b8a6d00ca2a5c5698aa9198225ec5ec86c1084a2b92037c0350a9e01bc03ac7cb15d501be21b8035805a008c00980350df21f8c9038063026a018c1f487af12f62f640378ad315521b048248ae480df1f1c031c47f001a016e30180db0e8100d613d805b15d61f2c02d801314da008c1f487af12fa31b401a82a706460a7c04d861c80b71f1c011861d0046004c026c251219e05842a1403581aa05841bb402d8046082c21b802304a20a3c00985470a861f6c0638b15020a2432011c0130b66008c11f8d2703b608944d5845310120e146db80610e2e0414080802d196a03843d1879f1b6e176c29881390cba3e5c1848034805b152c202864d08b5008e01190f102b61a7a011c023005a04d428c40238046016c0164023805a038428c85b30046154c009806f0f8e29b4577817b021e0134031406f85aa19447d9402d8046004c01683490026008c01685531612026c093402d8b66154c58489ff0a86101c02690cf0219008e01180650b6e004c01180650ac6019401687c700ed00b603287c70b6601bc06287e31d8e020a011c07f0a32008c01685190f46004c08b85a10dfe01d203fc07f005a008c04e86270b6601fc7bb8119090e4d4a04fc30d013d027634f807f80464fb42d9801300ee01d437f90cb068a481c1a3840d1456040c2a54077903216cc03790cb0fc601dc03cc0d5186101d63e3833a804701fc011805b8a3200b60e3864e804701fc01180130f5225f463685b3005a016c1918db7013a152c7bf83c500ea1c643e38a6d13c22a5c2178aef15522b74541829d00ce055c1968837167a20f407584c480eb005c9769137273a2c144f481f70faa01e403a85110ace14ca04ec01300fe016c6db81051c1a104404e405b804601fc01680130f52260c751897d18d616cc48687830fc60174073805b0dc6273c096809b0a96151c7bf8617002e042c071807503ee4e7438c87c7152e10bc5778aa902d6470c3b984f10e3904b603f8013024f071c5368a97085e326204ec07f0b66004c0938a6d152e10bc04e8a82824f01fc0e3409d864a4d9a016c5b30026027407c8db706ae2c5410b87db023a152c302802c81f3041407d854b226e003204ec5b3121a046489b80f90139046618985730c12151a03fc02300261ea44c18b0112fa31ac18080c500fe03840608323240e12441028118818307d423380c10f8e2aa456e819915c901fe0098023018a0c042d9904900fe1f8c1919207092204663e38118820726b42d986170c2a182408141198f5225f46358b5b130e211c4c18b01152e10bc5778ae502d63abc2bc812682071f8c90390cf0a7e2bec8828479001e0dec08c407f8046004c06285b30dc62c545af807f219e11542a5407f851a2ca403f87a4818b26b42d9806f018a1e0a011c0130f5225f42d9802302060764386919080471a7c00987a9130e211c4be8c6b0b660a34386812d10da1f8c30a806f03b2008c1f1854b07d2075a0eccc6b0f8e4fea0ebc7e3240e12441a383230026433c29f8e0d1d0e44142478079097a08bc1ac8126825b1b8c4e7812c82f7043c575412d9d8e0a342d9801301060c8c03787d5240e2fcc24884b30a96433c74388631d1e187c2b38079097a08bc1ac83e9024f07ec5ae4083851a020c02f84b70a96433c743897281070a340308219063e119c04190cf1efe005417e411da26e4bb436f410da40e0a3431191c70fc5018e2a683e300c50136867810d020a0d14743804c821b1e0c594805b0099040e2d985190a862c24867816081d713c48e140c79d8e0f32062c51908fa035489b809d8c0a15c2044c519020a03ec0b0854a80ef14642b881610c0901be28c85b3240e12a45ce900d21fe0032016d0cf0ae1007e569835d14ed004e04e834305c60274037807706aa04b49aa8025050a3f3c2dd81d709220d0c191817b018e007c20387b312fa260c4bd8985130e31ac7518b0117b2) (ReplayFast.packedGroup 6 0x20c5704089803a00b4001801300664fb40708cc112f62f6403d402d803a004c01183e900062a743d88983160200b456580890dfe03140708f81060d03161498033018e03141138c38818f189c37f87e30646481c206854b013618ea062c6270dfe009470285bb03da1604abe8b79080a1222044c0230026000c1f4801d005a2b2c54e8293159e1ec44c18b01161e2f22016c0330f62260c61a8089005a4fb204ec5f10f2100b654e8293159e0384910802d029a159452440898c4a2a741498acf0f62261c423897b17b2260c61a8ea313921b8c37f8c31159a039c07a93ed01c20abc0168a491df2377427887190112154420c844116e61a22044c5c10bd612c4401832f2b4500b63488900803b007454b802d10a101363608a8e805b007454b87c700990076001802300260074384809d005a102c74888d70f3e0f242c4821f286644fc0d68e0914ed01de65f8a7a805b02740448003003a004c01183e90f5e25f40168c6d150650cc6a186a3029a420c34f402d8026008c016809d07d21ebc4bd8bd900ee1f248dd409d8112000c00e8709005a004c1f4809d08163a4435088d70f3e1e8431587af12fa31b4215821f05f240c413f409d809a00b400983e904aa0134016801300460fa45698acb153a1ec44bd8bd9196501360448003003a1c24009802307d2153c28c807f0fc60c8c903840d0a96026c6d1814d11ae0132044c01314da51fc0098a6d0f8e008c0098a6d0a3201fca8f402d80260fa4001801d21da053404e802d01120a645da8d42813b000c00e801314da00b43e380898d161c242d490ed14361894148854f0a321f8c23b8221011203ec46f873b0ae24de40c28686805b000c14880230b3100760118003051e3ddc40c869e800700b4012801d048a00740168025018a0074171802d004a1f3c0098023005a0094019801d07d2027434f802f0f6225f46358b5b235e2614735897b17b2260c5808cb91d46149453d8a7f0e0600d406385c3014a2eec0538003208a1e72063c525018d00d606187270069031e2e18621014a1b04063403589ea038c2668034813b00740168025013a03163e78a78813b00b404e801300460fa400e82e3015e00cc01287af12fa260c4bd8c6d186a2f6406287cf0e9a009403d862101c210645bf89a70656060c18a40c5805e009453f89ef0c42294420c819b134d027600e869e80f7005c0558631004a188420c814900f5007600e80e10f4600b4009837d05a60b340c982f880f706844a0406f8b86031201ac19102a2180200ec02d00260074150803505b200ca01ac023003a0eec016829304be0b4415082c9006a0c0401287e7013a087403788cd123624cc4a68bbb051a0df416981830cd21c9c09180f90bf501be0118013005a00cc149803508760074150809d028a07ac10e83bb04be0b44164802518d631b4146837d1e6e3814037807b02ae026c6ca864080df048c292870301be109c3108e7b123e248c60a87271602211c49a866d00de221c86a8e3909624afa06fcb3d1a9e037c49a8e210f0a2da206fc8db05ee221c86a817e813b004c731837d1fba204c17c406f8dc60e8a00ec023002600b41f480eb015e1ebc4c38847130a39ac4bd8bd913062c044be8c6d060200943f3806f2806027400e8a8d15aa2eec146837d05a6060c3348727117a037c07cc1b70af20e6a00ec02d013a004c01183e90f5e25f4636940300de00cc01a80eb015e00944bd8bd90aa22614735898316023a8c635843b0a4a03e4146837d05a609ac87381a5034e00745dd8703084e098c18b40a78f5e25ec5ec8551084e2614735897d18d6029a00ec7af130e211c4c28e6b18ce25ec5ec89831d4625f46358a8f014a1c0c09182631bd21c7426a801d073a0a6c4a540f9805a0274009802307d21ebc4be8c6d280600943e5806f006a03ac057897b17b215444c28e6b18d610ec2928a9115be109c146837d05a6060c0538c3a813b00b40098035051a0df4409809c80df008c00983e90f5e25ec5ec802d004a03ac0198035015e25f4636843b0526276456c8a930f96019c573904915c22eec03740eb804600b401285c3015f46bc012406b866220f201ac02d0526004c0198025004600d416482a104b607ac168825f077602bc035821c815f13d436084231d2e1dd448d8e7b0b1a31ac39387250e060642035c29304be0b440f58663051a41241be8269015e01ac1694035805a00943e5803501d62a145488e7520922a3a075c0350026008c1f4802d05261ec44be8c6d280600948d787cb01d62a7c56c8e75084103ae01a801300460fa401687b112fa31b4a018025235e1f2c3d8897d130a39ac4bd8bd913062c046358293004a149431080eb018a2a8c8248aa1084e0a341be82d30306029c33440eb95ce412481440e38dde2cd2063cbbb084e17140e140c5804a1ec44c28e6b014a25ec5ec862113063a8c73a8082814b04842c78cb68107009480f88f30842107c152826c806b00b401285c30b82004c01183e9005a1ec44c18b01006a48e4a714035805a17045fc8e630cfa2e1a016c02d01062b74009842f14da2a0c54b8023027625f4636806500ce261c42389851cd6082c3b39433034e2b4c3e7832513c214940918fdf065a00d4052835b0b9210d2041c083005a158a041c7c70026008c1f487af130e211c4c28e6b12fa)) (q (ReplayFast.packedGroup 6 0xbfc1664029803200a4062c09501c500a600c80c500521ea44c1897b16022fc43e487f114f21f1c2e080f5223100a600c806f018a03dc2f787a912fa260c4bd898718d62fdc7518bf1108e1f243e388690052149c01089bd24b203ec0739251162a0b6c3cd8a5a81f7141438e86f101f30e1c3bb402190d20fcc5b78d1f254e4b0c2cd86f1004213a207bc00315321ea44c1897b16022fc45e4948f0fe21f1c55885c101eb149c31680eb13fa002a075c7510e9e003c06d83eb08fe1b1c90c40e38f9200a206fc83d018f13dc38e8778818b006403787230e32031456a862d0f8e022416040c5803201bc00180c500061cac39487230e32093406382e70b3e1ea44c3884712fa2fdc635844d24a220f46fc8a71019b362c14540c780060b9c2cf87a9130e211c4be8bf718d611343e39251011220f43168d1f154103163918ab10c5a1c643e3808928d102c658a85e0811327f4146800b0a7214dc00781f306f23b0a005c527011211fc243920700c2002c046c0d5165101bea8b8003003201bc1ac835f051a0b9c79b87ad12f62f6404680958f8e01fa046c28d154a2ad42f78ad907e62ad48cd80510f8e4b0c27c892b0b36124490380b100c101be001801900de2d7403f406f85ce2a9455a86bf0f522b644be898707e631ac5fb884700dd02265cb84ce80ff189c37f85e30a4e01342f4847f240d01be5b792c315b22a944ec92a70f1a07c48c687928033006434f404d8a4e1f8a00ec51d1bc1005e00b81a102a62ccc6ad401984f6007400c8003009a29b44f08a97085e2bac55c8aef15521ebc08d89831d4632e403f806f02da0fbc3d78987108e25ec5ec89831d4625f45fb871d072e0c8c19784b10ad6141498f8bb880df2bac57787af13063a8c65c806f00ff2aa420f84eb088a0f8c237406f8a4e1ebc4c3884706762bbc18093ed004e14743f1801726c214340d0814b064610e40a990190ec208a42bc404d8f8e013471a947a809b006400193ed0a3a009c286814b0a69009e9f6851d051a149c3698c310faa035418d89b30a6e47141f5401d84f6006400187a9009a25f455c8aef06762fdc020879b0006009c36987d327da15d400e402780061ea44c18ea315522ae45758a970686100c03c86e30e2a105c07a812f26c20bbc0cb809b055e01bc013404d8f52260c580804d07b501e603c8402809b000c3d489831d4625ec1a18019009a100c371871518621f141eb80d515462b9c559841725c604bc9b082ef149e026c6ee80270e5601be1f284d0809b25f45fb800327124fb42ba801d0083339492d802382ee15b200ed3ed0c4a0a1c1a1879b186246fc06880cd01ee4b541ec818100810066001827b0f5225f44c18c6b17ee2c040118343003a0d0419d8d9f00320534951809b24b61e6c28a8012803318fc9538018804709ec3d4897d18d60fe41f480230f8a2b5c55185df1565008e0368136803b000c00e85890a4e0dac3e3806c803b000c28a83430fc60a1c20d801305764a8c2c282ed058e0752009c50b1de646fa005c51d0b71000e00e80250016000c0098023028a1bfc313840b03961b6c7bb87b9052235343aa83610fea34b412240238016004c0118003003a05e412f804d00de022410e86270dfe096c01282d10776345c74b891f0b1232e48658e9307c6196432f84b9044e05a4070406f8c4e1bfc046821d04b6097c16883bb1a2e247c65c8e9307c6196432f8159044d01360058145003b002c1a480230016019400e87c70a3201fa00ec27b0017000c009801d00160134205829100de1bfc7bb86271a9a1ee40e586db0eaa1fd41b08d2d05c50136011800b1516004c00e802507d22a143d7897b17b20134009801d000601bc044c6ff011901be005801d004a1f2c548400b8026007401987e700460fa4001800b0112102c148809500de1bfc3138d4d0f72072c0a686db0f621c644be8983130e31b47518c35108e2f746a18a7b14ee29fc51f82611bba40440d984ed031215e44ba4095960639e43848e050442235a044c00b002600741f48089012a1ec44bd8bd9004a01de3e78076812b000c03786ff003a004c046c6270e9a1b6c414809522fe1a444d389e5055202ac33a4089803a009401191ae80df002c34f402d80de0092005c013003a00cc1f48003103200b4205829100161bfc31385ed011235343dc87f506c234b2005c0030026031400587a30b41002e062808d00060074149802d0152009400585891f1d002e00182910816004c3f1854b068e3a1c706800a818b000c00e88190faa050a046c003003a0a4c01680a90522004c0198023159e2b2c5668cc113062c0459f818305f23cea016c0030026007401983e9005a1bfc044874d0d5603143d19221174e035a044c6270dfe0c1c4fe80e11c0a031a016c02d003a0a4c00983e90006022407180df0f3e0384910808d02d21f8c1139207081a196206fc01300060fa400e802d0112038c1498033004a037c4de8aa1154a2a8c66089bb12fa260c4bd898518da3a8c5808bd91cd603ac2bd85890b8602945dd87650bee13cc3ce40df80260fa400e8089005a1ebc14989831d4625ec5ec89851cd6037a075c2930fc6481c146840d08562d1c11340df804a029406f40e3804a038c3e58aa281c730c407382930f5e260c4bd89851d462f6473580df804a170c360862113a2) (q (ReplayFast.packedGroup 6 0xa3479b80610a0e03be23f84ba81d71c0c829830b177101ae06f80c10022005c21d85ef00062704557805314ba0fa43d8897d1306261c6358ea31602211c38187c7003a2ac461d930900d60d7c12c877703520e52035c7b112fa31b4635859f01de263c755806b2561037e0608011002e1c8c02980df01d6008456a40eb8e521c8c21d85ef0f5225f44c38c6b17ee211c3e387e90fd600744e8909b089649443818df110d208d426283ed11cd037e00180211561032e522944f243d030600886bf0bde000c4ec8ab515b2014c53483e90f5e25f43e3826e80a700443e3800b8686149c201800b0f061b2406a8b7c80170d0c143852708061e0c38380d50016485c79e8537001d0046008869e806304943e28ad714ce38bc5274011802e17bc0018053011200445758aef0dca2b72008c053000617bc00b80890ab243dc1f4801100624e9c2ac87af12fa2fdc63683dc813f0e2c958408984f602244f08a9715d62ae456e8a6d085e04dc3d88db507ea07844be8c1918da1f2c829824e81130f5c63e843b274e02249c487a912fa260c5fb8ea30ee61dc412c925307d2032a044c44d173642643d483e912fa31ac5fb8c6d0e061f1c43481331b4218f418581fe80a7014c13d40138686004a029c05308061f1c03a40538686000c763809f00a6005c00183d70876022471a8ec70dc617bc060835906be4b1410c806109221ea44c18ea30ee21dcc1c680cb855e23b2060ce350bde4e2c3d4897d130625ec5fb8ea317e21dc43b9925924a6096447640899d8e1b8c1a18ad901123682029c0530f36100c2c4827b00061f1c5758ab915de2b7461f87a9029a25f40e092a280a7014c13d40bf86b2106a029c0031d8e0d0c029809f95d62bbc56e8c3f01130534009c0132545014e1eb80032646014c1ac92c510ea090a029c6e30bde000c63e9323089a014c3d4897d130625ec4c38c6b17ee3a8c5f888470f8a496456b8a4f05ca3be492892530579014e5cd8fbf1489010648180de80330a1c1a1879b017e01c200bc0190082005c03280950691010600180170496096c0f5839f04be019416485ef0082087439187c7179235b44a686f10dde2fdc29480f10a59010600b806500320084071402985b20a82010c7c7003b18b429380f501d614e429b89fd0162003c1a380d5051a485a00bc029000600845778aa90f52260c65c897d17ee006400b8ae50846010400e835900422bbc00c8029002e189c37f83e31a9a196411381c929790076010800315de2aa43d4897d17ee260c65c80190052005c5728423003a0f8c020d5250df90076010800315722bbc55487a912fa2fdc4c18cb9003200a400b8ae50846459c31386ff130e211c6368a9713c2353432c814d044e05d4abe8a6d085e339408d8d4321962a0c191805300fd005e0018ab915521ea44c18c351d4625f46368a970d7e198c0208359013e47ac541869106b6065c52a826101123a74961801d002e05ac2f587390a1e159200bc00323d61a4452a8a8313c217bc00b830b206629b200ec4f109461de200bc6ff0c4e385c00e80170936530a044c09f1506010431386ff0f5225f46368a9707c602246a68527029a51d46a1847f2a5229b204fc00315721ea402086ff12fa2fdc03f80891d3a16243cd80c081132aa43d486630dfe260c61a8ea3152e1afc1f18d4d0be205340cb8a5502d609840d981b9046e110c39c87768083000c55c87a9130e211c54b804123d62a0c3488a5520323fdc19180ff14d9010600186ff15722aa43d48987108e260c61a8ea312fa2fdc54b89e100fe0fbc0208e9d25861624865879b064610bc029c089072d010631386ff00062ae454b83e31a9a17c40a6819714aa098480c81b90646110c8658041091500a6010800315ba2ae45778aa90f52260c5808cb912fa31ac0148ae51792108c0f34029804200a400c800300da2ae43d4897d17ee1bf404d864f00a502260b5871c80a72b7455485df14da145c28e81a112ba077c029402980422bbc00c8089000601b456e8ab915521ea44c18b0112fa2fdc63586fd2afe2f2404d858915ca027c0758028818b08ec55c89e12586167c0654089800601b456e8ab915521ea44c18cb901122aa456e8003157255fc2c487a912fa2fdc03686fd0136260c38c8b0118d600a404fc09f01833434536409f851a0d0c3cd851725460aec06082ed13ed0226572817108461da474640298c5a27f407a85df016214e429b8a6d068e03549e3800e804300640148a85018a2a340018a8715261ea44be8bf718d60082037c0410f3500a600c808900520d7c1ae806f00061ea44c1897b186a02548f58a7125c616ac447809f14f61a4451f82e504c2063a044c02900de00641af835d06b21ea44be898312f62fdc7518b0117b21fac07b808914f226d40868a70811325ec5ec898316023a8c4be8c6d17ee31ac00185ef0112040c4de8a9f0f8e149c0758aa1177e045c52d83e920a621a407d4117851a106a081c97d18d62fdc4c1808916020a3479b8ce500421f1c88c80eb8ea21d3c08180ea804317bc3e38020821b0fcc08640899eca1f1c14680891e6e18cc005851f01ba14e4585410f8b3e1c7441e8772821b4b8c961859f021720f428240f780062a64a478bc90f8e03dc55880f50ea21d3c081c539001d03de5398ab1051a18b40448f2f0832) (ReplayFast.packedGroup 6 0x2841c88da2802343c4071400ba1e200260048017001600441a483e904920066354822b02ea57640828f4318620b0a008c00b0012005c00886ff0c4e01fc00c872c8023002c16a800900220a84032801d05b2090200ec28d06860ae423687c700f10046005800907d22424124400b80160194071800b00ca002404a827b0017002400b843b0bde000c01b89e1152e2ae457787af12fa260c4bd898718da3a8c5ec884700162a0c008801d15ca00845dd804b14aa098402080451bba40440d480df234613dc1ad88888097189c35481ef210629b40a68d4080831c9c3d7897b17b22eec4c38847130630d4751897d17ee0984022859f120601040258327018e0e7410690ae8083129c03880f11df1008637f8a830f5e260c751897d18da2fdc4f085ef0a4e013401083231f9e29b4829829d029a420c6a686a907c629542949033061603c49298ef8803b014c02040118d3e002e001803715721ebc4bd8bd913063a8c4be8c6d17ee2bbc54b80090c72005c21d85ef001601ac35f86ff002201bc572801d14da2eec38c807f14aa09846ee9011035213dc48288bb14461bd203fc6270dfe1aa4771841c80d72ae403a800b8f5e25ec5ec898316023a8c4be8c6d17ee2bbc4f0843b0bde01fc0058aeb09fa2b9459f8bbf0af601ac1308a55121229b4099807106961b9c38e4071a4a60e1a035c7af130e211c4c18ea312fa2fdc0d4877701be13dc9288903046e167a01bc03701c5014e31386ff0d1e175c841840907fe51d48ba84888083149c37f8021009a189c34785d7210611dc1ff9475020202ac5bf851d0ac236f422783f70c3500de004809501c60f5c3e380170012009c63e8639001638d43d7897d13062fdc6368ea316021f144ea8adf261200dc14a90530a0a1b8c078804d12c60c8c07a4037868601bcaec83d0804f000c9c4400b804e002a010c507081203ba00ec6270dfe27f436d8ce503964ad486540118012189c37f8019002e1a3c2eb90830812481c20e828d13ca01c2005c04d256a175a004c02100ca2a5c1738009004201940018add15de2ae43d4897b17b2260c5808ea312fa31b45fb8a970022002c00e82af0082404452a8037177e2b92020c4bf098237c201bca9726460f74536401d8022008456e800900162a0c032800315de2ae43d48987108e261463389831d4625f45fb8a97002e01944f0843b0bde0074928804506b609842d5884f006e425a00ec0fb0dde1412005ca8300ca000c5778ab90f52261c423897b17b2260c751897d18d62a5c4f08017087617bc430800b15ca1c9c00e8a5504c20104022c329073a03a40768c188083167c060804b0081007654181a70bde002c572872700ca2ae43d4897b17b221844c38847130a319c4c18ea312fa2fdc63589e108761e142d5859f109e014c01b80c507ea425c020400b80ca1ea44bd8bd910c21c6435f86630c5a257c52a873900ca1ea41308987108e260c61a835b228e02ec1cd400980422a5c03282e706020084032800315ba2bbc55c87a9130e211c4bd8bd913062c04751897d17ee31ac54b89e10022005c005800915ca0f0c5df804500d629540c4801c80d7019455c87a913063a8c4be8c6b008a25ec5ec8b01177e0c044c3884717ee278421d85ef010e29b400e8259255e0cc406f401d8af24944060400980ca000c5778ab90f52260c751897d17ee2a5c4f08017087617bc00e806b074e03ec25e85cf055e37c437184bf001240440078a5506f6204a035c01d0c5a000c55c80e70b262c542958019014629b2005c30100ca2ae43d48987108e25ec5ec8983186a3a8c4be8bf713c210ec2f7886100d62b94393809f14da002c1d3859f0af24944020409f8e4e019455c87a912f62f64430897d18da2fdc63589e10e0604cc06040878686021c6bd406b8e320c0403289e10d7e198c316801d12be0e9c52a8739047608e483a9251203248f40ae8334804300840714053a4a220f40664029962a02c402f95288043005c03581eb016e014c04f89991336267c7518847004203ac014824081d70b24710821d05420904984825f1daa1c0c4598003049610ec2f780eb20a60302010c021002103ae1af825924ae1dcc37880de813f0904001824b03d6097c1508011002e0b643e3801d043a027c2e984291cf5027e16487c7003a087421d85ef01d623344a6896d19120a3404f835f04b24abc92b832f01bd027e3e3843b0bde167c07b87f106b23cdc07c89491172414c41e8ddd0ee6027c4c740f98b3e240c293843b0bde1c0c060804901ce13dc58a80610eee141c23f84bb04c20f8c4c781310c8103de2cf87ed01ee0104085804b12262ddc06040f7a0a62ff492840eb98d631b438190530182096406f896f1c421d943ce83f50dde18f206fc1a901f103062f5859f096220f46c540b780d6097c008872300420872035c301002217bc001806b13722a1c5498a8d0f5225f46358bf718da1f1c00583e914b21c0c021813310d2055c18580b680d7004435f80c101be01ac02980eb139a298c1f487af12fa260c5fb8c6d1d462c043e3801d15aa04cc984850501e2258c19780f5841a306a078c4a1253903ae029806b01be030400887a912fa260c4c38ea31602211c6368bf718d61f1c43483e9003a149c001844d002e10ec2f780eb14ca4c2407d80e724a24b0c58a835907c6)))) (q (q (ReplayFast.packedGroup 6 0x211c63580012646045c1a18a4f06b20de41bd82e50c6e003c68f863f154605340b190b68023172c005c00923590006004800304160a3c000800b05420b4412580110dfe015c5e287db048200841a285a28043002c1a440138a8a171a008c00b002208740f580130006092c12f800905a20a841648001051e082c1dd87c71cf6010421384290482477c0238ee71f6e3b543818e210f390046004820b00160004147862d00221f1c3e480c913861d3c06d837f051a356c18d83210a3a481c36a85450019004e004820b051e0004005871904be1c8c10e862d00231f1c3e480c913fa02c42b786ac80170024147820b002600443e3800b10a10046004828f0002004c01087190006015c1f487b112fa2fdc37f87db0b122f1408483230c4e004410591ad0f8e1f24005948f14fe26d452b835720b6080410b822116f211743b184ff0452444492540218dfe1f6c5e281090c4e1b6c36c8217173a0182009c01100020024147820b0006004c4dc8a8715162a4c546906b151e1ea43e3897d130625ec0208c6b18da2c045f883e914b2322401087c90fe2010c11b87ef02ae057495f40218f5225f4635870313062c046448ea318da2fdc2e687c90086416c0ab80c1007a08b4a8340138022000435f8009051e082c001801307d21ec44be898312f6317c6358bf71d462fc45ad91ad006e00c4010804515aa298c82d804b0fe221bc733804d09da17ac888871d0a1e0cbc60d404b8f6225f45fb8c6d20b6261c42389831d4617343f692950096096442c81a912c5012e2f5804b0ce644a4294404d8b2a13cc925404ba63a1c74a55832f05650116001800904160004008801307d246b41478037006200843d8897b17e2012a010c3e90f6225ec5f88021155d00c68d687b112fa31ac5ad8ad915c200c4534403f9c5e0632018cab50f6225ec5f8898316020aac7339309006100de00180090416004400983e9235a430401f8723006e2b5201fc0130012082c008909b000643041f491ad0f6225f46358b5b15b22b84399873500631ec44c28e6b12f62f644be8c6d17ee31ac1558d1723ae3edc85c83370061004e004828f000201043e3820a80230004004828f0416000c31680130022015c2ad83e90d1e1a443d8913f13063a8c00b87190f8e002c53f91dd14dd005e37f86db0db22794a1d8d4c80230004004828f0416000c0088a87151a005c3e3804107d229643d4897b17e225f46368c6b1372118c3f887c90bbe010c1ac8a8502ba204c520401780222a4c004820b0e561ca438c801300062a1c54687a9130a39ac4bd8bd9130630d44be8bf700020a3c231855123b210644ed81830336290400b83e914b2416c0ae81b3036a097401f40178f5226147358ef10082162445585d8802332f4004820b008a1f24009801700220004147804b139a4e4453c87c70fe20a34020835906be0fa453187ad23be25f462f8c6d05a6066c525847110dd012e0008009051e082c3d487c718be01041f4804b0f52260c751904512fa2fdc61189851cd601343f891d706be043a026c7a913063a8c822897d17ee308c4c38847130a39ac6368c7700d21fb438e92c080971734276886e808b004c00b801100020024147820b03760fa431687190f5225ec5ec8037287a1f2420c8a791b7e27f414687c70a3a02c42b7834701aa11f48c287e0806f1ea44be8bf718462614735872b0e521fa402286f1006d01163d4897d17ee308c3f487eb0f52261c42389851cd625f4635872b0e5221a46da918d03222ef2020cef10ade15147e78eb0802f0044009800100120a3c1058003155e005c010c9c10f52172c4be8983130a261c62f87f118d631b47518e6b108e21bc0dd835f208a13b41f48a5d0bd61c0c03484b0802f000c557801100260004004828f04161cac3948719138218b43d485cb12fa26146358e6b002e2a644af8a4503762974a278703004200de3778769006306442ff402185ca36d200bc5cb024631ea008ce110026000c56c80010012004410587c914fe2ad44ec86bf051e0aac3f881bb06b20fa4534828d0f5a477c4be8bf718da0b4c7db806703361e4c7178a5080231c640098003156a276400086bf00120a3c10582ab0f9229fc3d48017130625ec4c286e3093a30d45ec8e6b002215448eb83e908321e4c4ed820d0412060c0cd81b314a1005e38c8ab515b2276431686630f5225f44c1897b130a31ac5fb8c3517b239ac7db855110c2475c20c89db0d02060c0cd8a5103be0b9421d923d096223941d44013801246b41054001800209a400487c50415000634f800904161f1c000401186861f72000c009051e0004005d1cd0b6215bc618400180120a3c008856f0a8a481c3ee8061240e002c004820b00061b8c10c801307d21ebc146897b063200045f8835920d24e443f8400180020f5a009c0610446000c009401180160024147820b000600443cd87e106464e9c1f487af07ae0a544be8bf70002184482d80168023002c004820b00061b8c763801107ae4e9c000c20b07d20a543d7898518ce260c65c8ea312fa31b45fb8c6b0062069c010843b0112000436b4021a3e2084c4788c7d1f6e416c1368d28802300241a1827880170024013820a801300240088064801300440048cef14da10bc0018ab9152e1ebc4be8c6d00162a0c00ec325279d00460088008802f) (q (ReplayFast.packedGroup 6 0x17644c28e6b11550046142800100060df420d4009800220241f0800119de20245a780090d3d002e22980f30eae1232004c90f101200941a182870fbe339410c833f258a2df41c08577011d000600180090002004400582a105a2019412589eb0481002e00880090002000c00583e90f5e25f45fb8ab915a63fe45364011800204d40058a9705ce0004005864f00060024005800115722b4c1e0809b0b160a141a182bb05da0f4a005c7c70003004400080090006002c022801d004244fc00f80c88043011431386f90d4616b48f590830cb214745ea947502e60ffc0e884850ade034c3f180410afa136c2f2401f80060004008800b008a007400483e90f5e2614735897b17b22fc44be8c6d17ee2a0c5378a7714ae54340298a7b1cce29cc82d8a7b136a46ec01085a70d4217ac84184b1029a481200ec6270df2015c07286a11ee211fca1d952901b200fa005c00b00ca000400880450ac5002e0058001002201146748a6e8017000400880450006002c55c8a830f5225f4636801f003a29b200fc00900162b4c0018ab900222b743d489851cd6260c5808001008a2a0c0238ae505ce007c1ac835b0052475c013858900a2008c2fb84c30ccd009e37c9529004e11fc01887190e820f0c08a818300b500c637c8045009500a60228a8306b62b743d489851cd6260c580897d18d62b9435f87670b82009c2c4856f0a8a018410080290cce131c349859f004622ec481804902421bcc68f81aa8053132c0a340278df200a4013871903060f0a00fcab915ba1ea44c38847130a39ac4be8c6b008a2a0c01e8415003e55bc56e89e10df21afc3b39529092211fc3c9863d07c65594036401f95ba1ea44c3884715ca10540228a83007a0a5c4c18b0112fa2fdc4f086f90d7e1d9c2e0801f0786199c0c184c7004e008c0c4818b0061009e37c9529027e00a423f81130e81007e2e087a9130e211c38c80290b12007c1188eb4803f132c031400b8002004402286bf0ece0024001800b06ba007ca59835f136a29cc02683e914ae1ebc029897d130a29ec6358bf718da39ac82d85cb0fd621a40338c3b09621e4c1828026809b0b9c1ae8045009a29ec1ac87eb1876060c09f405ba9860032025c04b2a5101463d489851cd6475c2c495770045012e02f847f0361008e2c4856f0a8a5284031400b8002004402286bf0ece012c005805107d21f243d48987108e25f46358a7914ae26d420a874510d2008a028c0510096002c000801100120b9c02287af0f92016a031c59f0f5e0feca4484a680b7261c42389851cd625ec5f8897d18d60a5c53c89b5082a21a4a868e670fe2475c399833503b901460008011008a002402883e92b6a014e02286f90e76011c2fe80ab16fe1474a868155075d01460008011008a56d4026c6f90e7618b428b86d90ac21554014d52900ba004c3cf80288097000400880450006523a023c6f90e7618b44ad86d9227e11fc28b85552a51011637c805b008a151423f8063140e1472022cafb051a481c594831b063e14741bd81ed001e0184242856f08f901060098571007f15bc03040319f6e00c201ec12106520e62018c4990f263682013c88d007d008e3c9883a80431654448401184f6008403a801080431f1c008c69f060200240108acd00062acc5488aeb13aa000400887090062172c56f802307d2299c3d78df123be25f44bd8429084631b45f88aa31cce009c2f58a4f113e288c0f1885d0ca5008e2ab879a80431a7c3e28021007a2b940048ad3152e2784000801100460fa453687af12fa260c4bd898517ee31b45808bd91cd6416c2d380411a2e2aa40138a5526de17ac51186730962127c02840278d421c242d680270a3a4c4c17a85e51946140c26c8797001a09d423940418f5e25ec5ec85a712fa31b44c18b0113c217040138a5526de17ac51186731771008e000870912121e6c0cb85890ade151460c802300c100f6000801100621a7a01bc4730fc500c6312868b1cc614740d08dbd18aa1a0a013c709019e1a8c2d6851c8043000ca39401184f61ea4001801100122b4c56e8aeb152e0004013802114da00c45728ab912fa31ac4f089851cd6475c6c68a2f12f62f643b38d170b4e0cdc6a94021800600440048ad30e5e1a7c0108a96804f2614633897d18da2fdc0018011157200245698add15d62a5c4f08031006e0a5401385df0dad00de0048ad3152e000c17387cd052e25f46358ab915ba2b946c68987108e260c5808bf713c2048c0fe8037066a12c422485f8806f261c423897d18d61bb45e5403180222b740048ad300062ae454b80010d3e074c0cb8a55004e0084536402781420242010cab915ba25f45fb8fb713c20a5c4c3884712fa2fdc180811706b2494409188b526090046a178af9274e00244bd8bf1002200840019389004e1f1456f8e67130a39ac8eb8bd912fa31b45fb85a71f6e00c45338067269100c60018009002200844be897b17e22614735802727121a7c3e28adf1cce2f645fb8fb723ae0a344c38847006202fc3f8403195be1fac20985a7082a4d22013c7c5159900861eb93a715f2002c0138011130a39ac8eb897b17b225f46368bf700021d9c61187c50d3e15447db84190042299c2ef806715461e4c34a8e2f149e066c2648812804325f45fb80110f8a3edc001869f051a261473591d7130e) (ReplayFast.packedGroup 6 0x400e889d029a504404d8285069a008443a80271b421b8c3e387e30a9e15142c38a72804f00041b38f2c8043000444e814d069a563c3e38da10dc600da00fc00106ce01cc00f401d800600740108ac914c62abc05082e107821f2453c93a70027000419e836713220a347878f371e5a07cc04280128043000c3d4897d18d631b40138029001644fc01040298006009c3d489831d4600040148e350f8e00ae34f800105e20cf41b389911e1203541dc8d8f00c2094c2a28d930ee500a60df869e804f000c00e87a912fa31b40008027227e00a419e836713220a347878f371e5a07cc04287c70027036c06a80dd0a3a003c58a80610c661b6427080128053002ca1494691c52295a013c003003a1ea44be8bf718d600041c491ad16b6009c3e4836314ae29cc69287030665009e3e38018803b009c00e93a6804726448678022803b1f1c00e81c6804f071c00180011322433c78480230052002c65d80268053000c0008991219e008c78487b113063a8c01387b112fa31b463583010041009e0008367067a0bc40df8d8f077238d470282531e720c42011c28d000226441b3833d1e1e3cdc0708e0520921e0c2a5812907fa0342010cc9d00020e243e282952702010a00fc001050e2c4479b8ef3035d00762a780148033006400ac001067a00543c1808d0a390066000833d0ade151458a806103da09cc0b285f4802b000419e87e30f0611f424286cf051a0da479640098a32150c2a391370625000e000899700022304000882300062b74575800914da3474577800112fa31ac3e68e6115060f5452a40098f960022001c00318fa1ea44c18b0100021f243e28adf14fa080c64440098002149c4934003800600240038aef15ba29b40008aeb1a3a25f463587cd1cc22a0c0df8a5480170ba41f840098002208c00482d5146e038a004c001001223049d340098002230400187af12fa31ac6368c9d052a00041c487c50f92038c02181bf2701001e460800080071924000c0150016000c0008007001200741688019004a00cc150824b01920b64168858b05420c9493e40198042087400c86270dfe000412f800304960094146837d1e6e009c1a3801f0c96061c12d401f800200641be828d178200840118007004a000c00f4027851a2e2c06b86ab029d007600081450017002c00ac019000239e45818109005e001c0128003047e15fc1518db68017001c000803307d200640128003003a17bc3d7897d17ee31b40058a87011614a41f187cb15221bfc3138d4d0cb2053414e8323002a1f3c537401f82b215d413f400b800e000401983e9003a1ebc4be8bf7004a3fe40054015851a0df40ac8f0f04fd002e0038003000200cc1f4801d0bde1ebc4be8c6d2806261c42389851cd6260c65c8ea3001600640128ab1156a007c37f8015053a05346a690830046009c29086a90865009e58283ff0e32030c54c40238032420c6a686270dfe0004146837d00463c3caa38a0680470b4c4e58c84802b00643138001000e00cc012800306460c948658a73051a0df45c587a501ae3c3c04b80fd0029007e0018011000100760008025001246ba005c01900021894005801f1cf1002e0008025000e00cc1f487af12fa2fdc00e8ff90015008600c80070002000c37f874d00420f3c41491392875002e000800b015d008600c8625000e000437f874d013a353200ec003000e00041f4800b0f5e2614735897b17b2260c75180190c4a00944e08aad150e2ad42e180a5005a01ec2a88a9908321a3c57f901b148a04f4371801c803f2c0c38482d68017002c00040198002002400c8003000e00cc01282d10496162c15083bb107d006600f80030012000400c802f15660a8c108401980060004003803300120fa400c87af12fa260c7518b01130a39ac5568a87156a2abc0128c6b197227045588703006a2abc55889c1004a170c053866903062fe415b40198032007e0008007001200941f487af130a39ac8d78027078100660018009155e000c00383e9150e000400c8ab5100e00bc3a18e53063900663d7897b17b2260c61a8aad004a004400c8cc5134d00660c1819b0195004601287cb1565002600083850061001e001800904960004012828500520b441dd858b00220064003821d003e00bc37f8057178209ac12f8575030e069412d8bf9007a039200fc009028a0002003c011003e000414b80070012000c125802907760094168858b0022006417982a104be0984010802b04b50086312824b07760064168868f04ca192c02e8281007202e41f19100803308ac00c80230136096c230821c802300240088021019100a600080290063076c34f402b908a376a014c80907c100260008025000600246688285005200bc37f862700ae2f042ba826b005600c46428bf901ca089c01ec03d0caa10247e78d00807b0a1431380d903ee314c36d4031845605d40af809280570a143a6804f10522e1c1a184d91e7a1792014c0090d3e0a140008cd100060d0c1be8911048602641db8fa4804f162c455401f8e12007a011c28505da267200ec003150e0b9420c8001004a170c4e086250cc6020c6ee8a990e321a3c34040098012008c0008025004e0072004c009015e0002013c00900020094011858b235d008e008800314e600860598000803f0004403812b060600ac246401d8f52))) (q (ReplayFast.packedGroup 6 0xcf41b38991051a009c78482d304e20efc0a0827703f1002e34f80098002001c017800906ca081a004c005000f000c0048269000e002c25740098006001c00580650012000444e8177069a432c3e38472800f00240068001032a000c13e8c13096a0dcc003800f0c4a356c03e400d800601940928009001a000c09a400d800600541a440098006001c179800103d600244058e6d001609040ae800d04d213bc3e6811513220322006c001004a0b4400382f31e02092c2c582dd1f6900260018065024a000c1a481350025001e0048007003500260088009002e003400c869e80370024006869e803300040408c29016a00bc55c8a6d20062b4a00bc00500110046004800d00221a7a002c00110420012008c0090002208437c87c70725003600082f1067a0d9c661400980060004006800900c90036001812500061f1c00c85628017000c000834d04f900161c98711192e11cc66b4003800200143248001000600142418957004a002c083857e80170004001800505d600045d784e712ad0016001800b001a0014007c001132e202c1b984ef0ffa56ac2ad8233044d0016001800b0002265c002400d8006000400581950b12265c10d8033004a095c002803f050200e416f87b112fa25ec4c28bf717b239ac1b685c128ee154434784190345002e00180011016003400587d90d3d002e005800d0002000c736880b06e61ff438c803305be009463c8f0105121ebc4c1897b16022f640078281007206f43338419034601dc00d400f9596400c558400d8002000c736880b06e61ff4270920d00b2003c08a8991033e000c019800b05be00041ba87af130a39ac4be8bf718d6202c1b98059004a07341b6801100060004736880b06e61ff4270920d001e002c02c803305be356c088858301c2099c70287170fbe12dc156400b8002000c004c00512860eb2002c0011cda202c1b987fd000a329c000880b05e20dcc73687fd18a21aac7bd811108b20b3473b83bd017a1b7c2558c12800b091c00040038002000c0058aef15a600241a680050c72003455c801714aa1ea44be898317ee3a8c5809411113a026c0b781770bb2147423990cb1c2e1bf457584fd15ca39341e38bed0a5e44ec24b4017800a000419c8008801b00144978008800b0004004834d0006002c5778add2822026c0068ab90f5225f45fb80050dc6496c3f1400d800222740a682eb28220d340568c3f15d6183c58a87831c0a08545bc860c8013002c0018009001a50cc00e8031002d0076006800b000629b416f87b112fa2fdc569801d1ff22ae200ec00d0016000ca19828d004e2794004802d00e9003600580030012008c0008aef15a60084006801d007600a434f401d803a0cea006c00d003e0cea011c00b00062b4c536800900462aa400f90031571007e00f80a88047002c577800100062b4c0048283004319c457f823d0e32137c55485d50dc60c3a004c003001629b468e897d17ee002455c8c6d05c22bbc56e89e100420012004c00300162bbc56e800915d61b940024009801629b4170800315a62b745778001004650cc015854f0a32002400286e30fc60b142038c128013153c12880088047008c000402b94da34744c28e6b12f62f644c18b011d4625f46368c6b05c2278400081a704c6188420c802b15ca42e45df8427062d00ae997832b00aa0dc44e140218142210c915401d80021bfc3138015007a0e4c00e84730ade1f5cabe827302ca50ec671851d0085007600086ff072600f400a86272196304c1a78351074a11fc0588f95299a53bc651819d0c31005637f8001002a11cc2a2802a801b153c000801f2196304c206847f07cd002e00e8001001600341a6889d02ee008423990cb18f90086005801d0002003419c8a5105d2504404d8003159e0f044978ab4801b002c00e80030f8e00d40069517002f00ec010400d801600d43e3801d005231f2005c01d0006000401b800b0672504444e82eb1de605bc0bb87c70a3a11cc70b800d0ae213641db836f29fd002e001801d00161f1c00b93ff007700044c8828d004e035406d8c31062211cc2b4855f03ca07a400780dd085a16ba00bc7c7000600dc00b800b003a1a7c010c001067a2644146802701aa2794618831119fe0ed42af93ae802f1f1c00e800b10ee000c3d480211305002e0018037003a1bfc31387c7002600a4005913f28d21ebc52b8a77014225f44c1898517ee3a8c6338017007644ac865403b80020c8c60984090c75005e51f8a57014226d431386bf0c72005c538871902fa13d46c4852f023e52ac4b140298026189c37f800105e200f401d86a9210605cc239802880771bfc00083930c4e00ec02090cb08e615bc2a2957d02e650ec207815f00871b64a6694ef09c237941e540418002304c1a783b30c0e11fc0c29475039d00fe5308bb9155900f6338823d0e9e0c3a01bc01d125e00d600e80030f8e071c018c54f000215744c8402d8dfe00046a682a9081a102c0558c1302522dfc22890ca8057189c2cb84850b0100a625290ca803f189c37f80010f721694094401d803a31f400e87c914fe1f1c009401d803e00741428001113a00a443a80270d3d00a600e801f00064c8c71a87a913061f1c010cea30055007e000801d113a0a14010801f10ea009c160401f803a0084000889d02ce007c16040218f92) (q (ReplayFast.packedGroup 1 0x1c460800500060004003882304d2002403283750f9a1f64064400980060492002c001000e230400287c7000e1f2c31740078002001c41080090016) (ReplayFast.packedGroup 0 0x2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2173072 : (runProg 6 (evenMask 217) (s2173072,get4 s2173072 0) p2173072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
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
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s2173072 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3261 u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1057,Z3974,Z1057,Z1057⟩,Z1724,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3456,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1214,Z4087,Z1214,Z1214⟩,Z1889,(R Z2641 u123 123)⟩,⟨⟨(R u70 Z673 70),Z3680,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1428,Z2042,Z2785⟩,⟨⟨Z897,Z3861,Z897,Z897⟩,Z1576,(R Z2325 u125 125),Z2890⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u126 Z3305 126),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u70 Z1100 70),Z3999,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1752,Z2486⟩,⟨⟨(R u12 Z437 12),Z3519,(R u12 Z437 12),(R u12 Z437 12)⟩,⟨(R (R Z1293 u25 25) u58 58),Z4107,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u6 Z1924 6),Z2685⟩,⟨⟨Z755,Z3722,Z755,Z755⟩,(R Z1480 u125 125),(R u121 Z2109 121),Z2810⟩,⟨⟨(R u91 Z939 91),Z3896,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1615,Z2357,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3333,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u71 Z1144 71),Z4035,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1806,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨(R u12 Z544 12),Z3603,(R u12 Z544 12),(R u12 Z544 12)⟩,⟨(R Z1321 u122 122),Z4135,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1967 7),Z2703⟩,⟨⟨(R u65 Z830 65),Z3776,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1513,Z2161,Z2836⟩,⟨⟨Z985,Z3917,Z985,Z985⟩,Z1638,Z2382,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3384,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1181,Z4055,Z1181,Z1181⟩,Z1846,(R Z2593 u122 122)⟩,⟨⟨(R Z628 u69 69),Z3641,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u12 Z1391 12),Z4154,(R u12 Z1391 12),(R u12 Z1391 12)⟩,(R u71 Z2004 71),(R Z2752 u125 125)⟩,⟨⟨Z866,Z3816,Z866,Z866⟩,(R (R Z1555 u15 15) u27 27),(R (R Z2273 u76 76) u107 107),Z2856⟩,⟨⟨(R Z1027 u5 5),Z3937,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1687,Z2424,(R u126 (R Z3208 u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 Z3293 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u6 Z1073 6),Z3983,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1731,Z2467⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3489,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u121 Z1251 121),Z4093,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1900 u69 69),(R Z2646 u123 123)⟩,⟨⟨(R u70 Z679 70),Z3692,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1457,Z2049,(R u126 Z2790 126)⟩,⟨⟨Z905,Z3865,Z905,Z905⟩,Z1587,Z2329,Z2898⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3309,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1110,Z4003,Z1110,Z1110⟩,(R u43 Z1763 43),(R u121 Z2522 121)⟩,⟨⟨Z454,Z3545,Z454,Z454⟩,⟨Z1297,Z4112,Z1297,Z1297⟩,(R u70 Z1938 70),Z2689⟩,⟨⟨(R Z787 u76 76),Z3745,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1484,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2814⟩,⟨⟨Z952,Z3901,Z952,Z952⟩,Z1622,(R u126 Z2361 126),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3341,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u71 Z1152 71),Z4040,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1824 u44 44) u52 52),Z2570⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3613,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,⟨(R u91 Z1359 91),Z4140,(R u91 Z1359 91),(R u91 Z1359 91)⟩,(R u7 Z1977 7),Z2730⟩,⟨⟨(R u65 Z837 65),Z3783,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1518,(R Z2167 u122 122),Z2840⟩,⟨⟨Z992,Z3923,Z992,Z992⟩,(R u1 Z1647 1),(R u43 Z2387 43),(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3390,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1191,Z4059,Z1191,Z1191⟩,Z1850,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R u6 Z644 6),Z3651,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u12 Z1395 12),Z4159,(R u12 Z1395 12),(R u12 Z1395 12)⟩,Z2016,Z2757⟩,⟨⟨Z875,Z3825,Z875,Z875⟩,Z1562,(R Z2298 u41 41),Z2862⟩,⟨⟨Z1035,Z3946,Z1035,Z1035⟩,Z1698,Z2432,(R u61 Z3225 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3297,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1079,Z3989,Z1079,Z1079⟩,Z1742,Z2472⟩,⟨⟨(R u65 Z402 65),Z3505,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4097,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z1905,Z2677⟩,⟨⟨(R u71 Z721 71),Z3710,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1465,Z2060,(R u126 Z2794 126)⟩,⟨⟨Z925,Z3870,Z925,Z925⟩,Z1601,Z2334,Z2903⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3318,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1120 7),Z4007,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1778,(R u121 Z2529 121)⟩,⟨⟨(R Z469 u76 76),Z3564,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1307,Z4117,Z1307,Z1307⟩,(R u70 Z1946 70),Z2693⟩,⟨⟨(R u1 Z795 1),Z3758,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1493,Z2145,Z2819⟩,⟨⟨Z963,Z3907,Z963,Z963⟩,Z1626,Z2366,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3359,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1158,Z4044,Z1158,Z1158⟩,Z1828,Z2579⟩,⟨⟨Z612,Z3617,Z612,Z612⟩,⟨(R (R u91 (R Z1373 u75 75) 91) u123 123),Z4144,(R (R u91 (R Z1373 u75 75) 91) u123 123),(R (R u91 (R Z1373 u75 75) 91) u123 123)⟩,(R u71 Z1991 71),Z2738⟩,⟨⟨Z849,Z3789,Z849,Z849⟩,(R u126 Z1523 126),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z2845⟩,⟨⟨Z999,Z3927,Z999,Z999⟩,(R u65 Z1673 65),(R u43 Z2394 43),(R (R u61 Z3129 61) u62 62)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3434,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1198,Z4078,Z1198,Z1198⟩,(R Z1874 u5 5),Z2621⟩,⟨⟨(R u6 Z651 6),Z3656,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u91 Z1406 91),Z4166,(R u91 Z1406 91),(R u91 Z1406 91)⟩,Z2023,Z2766⟩,⟨⟨Z882,Z3829,Z882,Z882⟩,(R u91 Z1566 91),Z2307,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z1043,Z3956,Z1043,Z1043⟩,Z1705,Z2437,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u126 Z3301 126),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u70 Z1093 70),Z3993,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1746,Z2482⟩,⟨⟨(R Z417 u75 75),Z3512,(R Z417 u75 75),(R Z417 u75 75)⟩,⟨Z1283,Z4102,Z1283,Z1283⟩,(R u6 Z1918 6),Z2681⟩,⟨⟨(R Z735 u75 75),Z3716,(R Z735 u75 75),(R Z735 u75 75)⟩,(R Z1476 u125 125),(R u121 Z2096 121),Z2806⟩,⟨⟨Z931,Z3883,Z931,Z931⟩,(R Z1610 u64 64),(R Z2352 u62 62),Z2909⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3324,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u7 Z1129 7),Z4013,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1798 u107 107),Z2541⟩,⟨⟨(R u12 (R u11 Z530 11) 12),Z3570,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,⟨(R Z1317 u122 122),Z4122,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1951 70),Z2697⟩,⟨⟨(R u65 Z821 65),Z3762,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1509,Z2152,Z2832⟩,⟨⟨(R Z977 u52 52),Z3913,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1634,(R u126 Z2371 126),Z3097⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3376,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1172,Z4050,Z1172,Z1172⟩,Z1837,(R Z2588 u122 122)⟩,⟨⟨Z619,Z3629,Z619,Z619⟩,⟨(R u12 Z1387 12),Z4149,(R u12 Z1387 12),(R u12 Z1387 12)⟩,(R u71 Z1999 71),(R Z2747 u125 125)⟩,⟨⟨Z856,Z3803,Z856,Z856⟩,Z1534,Z2266,Z2850⟩,⟨⟨Z1003,Z3931,Z1003,Z1003⟩,(R u65 Z1681 65),Z2412,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3441,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1207,Z4083,Z1207,Z1207⟩,Z1881,Z2627⟩,⟨⟨(R u70 Z664 70),Z3663,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1414,Z2034,(R u126 Z2781 126)⟩,⟨⟨Z892,Z3854,Z892,Z892⟩,(R u91 Z1571 91),Z2315,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z1053 u69 69),Z3966,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1716,(R Z2457 u44 44),Z3257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3263 u123 123) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u6 Z1063 6),Z3978,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1725,Z2462⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3477,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1215,Z4089,Z1215,Z1215⟩,Z1890,(R Z2642 u123 123)⟩,⟨⟨(R u70 Z674 70),Z3689,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1449 u25 25),Z2043,Z2786⟩,⟨⟨Z898,Z3862,Z898,Z898⟩,(R u91 Z1578 91),(R Z2326 u125 125),Z2891⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u126 Z3306 126),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u70 Z1102 70),Z4000,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u43 Z1754 43),Z2487⟩,⟨⟨Z440,Z3521,Z440,Z440⟩,⟨(R (R Z1294 u25 25) u58 58),Z4108,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u6 Z1925 6),Z2686⟩,⟨⟨(R u12 Z758 12),Z3724,(R u12 Z758 12),(R u12 Z758 12)⟩,Z1481,(R Z2112 u107 107),Z2811⟩,⟨⟨(R u91 Z942 91),Z3898,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1616,(R u126 Z2358 126),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3335,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u71 Z1146 71),Z4036,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1812,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R (R u12 Z553 12) u44 44),Z3610,(R (R u12 Z553 12) u44 44),(R (R u12 Z553 12) u44 44)⟩,⟨(R u91 Z1349 91),Z4136,(R u91 Z1349 91),(R u91 Z1349 91)⟩,(R u7 Z1968 7),(R Z2723 u49 49)⟩,⟨⟨(R u65 Z832 65),Z3778,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u126 Z1514 126),(R Z2164 u122 122),Z2837⟩,⟨⟨Z986,Z3918,Z986,Z986⟩,Z1639,(R u43 Z2383 43),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3385,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1184,Z4056,Z1184,Z1184⟩,Z1847,Z2594⟩,⟨⟨(R Z631 u69 69),Z3642,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u12 Z1392 12),Z4155,(R u12 Z1392 12),(R u12 Z1392 12)⟩,Z2005,Z2753⟩,⟨⟨Z868,Z3817,Z868,Z868⟩,(R Z1558 u15 15),(R (R Z2274 u76 76) u107 107),Z2857⟩,⟨⟨(R Z1028 u5 5),Z3938,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1693,(R Z2429 u107 107),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 Z3294 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u6 Z1074 6),Z3984,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1733,Z2468⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3491,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u121 Z1252 121),Z4094,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1901 u69 69),Z2674⟩,⟨⟨Z682,Z3696,Z682,Z682⟩,Z1459,Z2051,Z2791⟩,⟨⟨Z911,Z3866,Z911,Z911⟩,Z1589,Z2330,Z2899⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3310,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u7 Z1113 7),Z4004,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1769 u3 3),(R u121 Z2523 121)⟩,⟨⟨Z457,Z3546,Z457,Z457⟩,⟨Z1301,Z4114,Z1301,Z1301⟩,(R u70 Z1940 70),Z2690⟩,⟨⟨(R Z790 u76 76),Z3746,(R Z790 u76 76),(R Z790 u76 76)⟩,Z1486,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2815⟩,⟨⟨Z953,Z3902,Z953,Z953⟩,Z1623,Z2362,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3351,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u71 Z1153 71),Z4041,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1825 u44 44) u52 52),Z2571⟩,⟨⟨Z607,Z3614,Z607,Z607⟩,⟨(R (R u91 Z1370 91) u123 123),Z4141,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,(R u7 Z1978 7),Z2732⟩,⟨⟨Z840,Z3784,Z840,Z840⟩,Z1519,(R Z2168 u122 122),Z2841⟩,⟨⟨Z994,Z3924,Z994,Z994⟩,(R u1 Z1653 1),(R u43 Z2388 43),(R u61 (R u57 Z3122 57) 61)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3417,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1193,Z4060,Z1193,Z1193⟩,Z1851,(R (R Z2617 u49 49) u52 52)⟩,⟨⟨(R u6 Z647 6),Z3652,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u91 Z1402 91),Z4161,(R u91 Z1402 91),(R u91 Z1402 91)⟩,Z2017,Z2759⟩,⟨⟨Z876,Z3826,Z876,Z876⟩,Z1563,Z2303,Z2863⟩,⟨⟨Z1037,Z3948,Z1037,Z1037⟩,Z1699,(R Z2433 u107 107),(R u61 Z3226 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3298,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u70 Z1086 70),Z3990,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1743,Z2473⟩,⟨⟨(R u65 Z403 65),Z3508,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u121 Z1260 121),Z4098,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1909 6),Z2678⟩,⟨⟨(R u71 Z726 71),Z3712,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1466,Z2061,(R u126 Z2796 126)⟩,⟨⟨(R u91 Z926 91),Z3875,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1604,Z2336,Z2906⟩⟩,⟨⟨⟨Z141,Z3319,Z141,Z141⟩,⟨(R u7 Z1122 7),Z4008,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1784,(R u121 Z2531 121)⟩,⟨⟨(R Z473 u76 76),Z3566,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨Z1309,Z4118,Z1309,Z1309⟩,(R u70 Z1947 70),Z2694⟩,⟨⟨(R u1 Z798 1),Z3759,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1505 u62 62),Z2147,Z2823⟩,⟨⟨(R Z973 u52 52),Z3908,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1628,(R u126 Z2367 126),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3372,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1163,Z4045,Z1163,Z1163⟩,Z1830,Z2580⟩,⟨⟨Z613,Z3618,Z613,Z613⟩,⟨(R (R u91 (R Z1374 u75 75) 91) u123 123),Z4146,(R (R u91 (R Z1374 u75 75) 91) u123 123),(R (R u91 (R Z1374 u75 75) 91) u123 123)⟩,(R u71 Z1993 71),Z2739⟩,⟨⟨Z850,Z3791,Z850,Z850⟩,(R u126 Z1525 126),Z2260,Z2846⟩,⟨⟨Z1000,Z3928,Z1000,Z1000⟩,(R u65 Z1675 65),(R u43 Z2399 43),(R u126 Z3198 126)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3436,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1200,Z4079,Z1200,Z1200⟩,(R Z1876 u5 5),Z2623⟩,⟨⟨(R u6 Z653 6),Z3658,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1408 91),Z2025,(R Z2777 u62 62)⟩,⟨⟨Z884,Z3830,Z884,Z884⟩,(R u91 Z1567 91),Z2309,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z1045,Z3958,Z1045,Z1045⟩,Z1707,Z2444,Z3245⟩⟩⟩,⟨⟨⟨⟨Z35,(R u126 Z3302 126),Z35,Z35⟩,⟨(R u70 Z1095 70),Z3994,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u43 Z1748 43),Z2483⟩,⟨⟨Z421,Z3514,Z421,Z421⟩,⟨Z1286,Z4104,Z1286,Z1286⟩,(R u6 Z1920 6),Z2682⟩,⟨⟨Z739,Z3718,Z739,Z739⟩,(R Z1477 u125 125),(R u121 Z2098 121),Z2807⟩,⟨⟨(R u91 Z933 91),Z3884,(R u91 Z933 91),(R u91 Z933 91)⟩,(R Z1612 u64 64),(R Z2353 u62 62),Z2910⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3327,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1130 7),Z4014,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1799,Z2560⟩,⟨⟨(R u12 (R u11 Z532 11) 12),Z3591,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,⟨(R Z1318 u122 122),Z4132,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1952,Z2698⟩,⟨⟨(R u65 Z824 65),Z3763,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1510,Z2154,Z2833⟩,⟨⟨Z979,Z3914,Z979,Z979⟩,Z1635,(R u126 Z2372 126),Z3098⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3378,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1174,Z4051,Z1174,Z1174⟩,Z1839,(R Z2589 u122 122)⟩,⟨⟨Z622,Z3632,Z622,Z622⟩,⟨Z1388,Z4150,Z1388,Z1388⟩,(R u71 Z2000 71),(R Z2748 u125 125)⟩,⟨⟨Z858,Z3805,Z858,Z858⟩,Z1536,(R Z2270 u107 107),Z2853⟩,⟨⟨Z1004,Z3932,Z1004,Z1004⟩,(R u65 Z1682 65),Z2416,(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3443,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1210,Z4084,Z1210,Z1210⟩,Z1883,Z2630⟩,⟨⟨(R u70 Z667 70),Z3665,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1416,Z2038,Z2782⟩,⟨⟨Z894,Z3858,Z894,Z894⟩,(R u91 Z1572 91),Z2317,Z2886⟩,⟨⟨(R Z1054 u69 69),Z3968,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1718,(R (R Z2458 u44 44) u64 64),(R (R Z3258 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R u126 Z3291 126),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R u6 Z1069 6),Z3981,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1727,Z2464⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3486,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4090,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1892,(R Z2644 u123 123)⟩,⟨⟨(R u70 Z676 70),Z3690,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1455,Z2045,(R u126 Z2787 126)⟩,⟨⟨Z899,Z3863,Z899,Z899⟩,(R u91 Z1579 91),(R Z2327 u125 125),Z2896⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3307,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1103 70),Z4001,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u43 Z1757 43),(R u121 Z2516 121)⟩,⟨⟨(R Z446 u9 9),Z3524,(R Z446 u9 9),(R Z446 u9 9)⟩,⟨(R Z1295 u58 58),Z4109,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1926,Z2687⟩,⟨⟨Z781,Z3733,Z781,Z781⟩,Z1482,Z2117,Z2812⟩,⟨⟨Z947,Z3899,Z947,Z947⟩,Z1617,Z2359,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3337,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u71 Z1148 71),Z4037,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z580,Z3611,Z580,Z580⟩,⟨(R u91 Z1350 91),Z4137,(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R u7 Z1973 7),Z2727⟩,⟨⟨(R u65 Z834 65),Z3780,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u126 Z1516 126),Z2165,Z2838⟩,⟨⟨Z988,Z3921,Z988,Z988⟩,Z1640,Z2384,(R u61 (R u57 Z3116 57) 61)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3386,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1186,Z4057,Z1186,Z1186⟩,Z1848,Z2613⟩,⟨⟨(R Z632 u69 69),Z3644,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1393,Z4157,Z1393,Z1393⟩,Z2011,Z2754⟩,⟨⟨Z872,Z3820,Z872,Z872⟩,(R (R Z1560 u15 15) u27 27),(R Z2275 u76 76),Z2858⟩,⟨⟨Z1032,Z3941,Z1032,Z1032⟩,Z1695,(R Z2430 u107 107),(R u126 (R Z3210 u122 122) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3295,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u6 Z1076 6),Z3987,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1736,Z2469⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3500,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4095,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R Z1902 u69 69),Z2675⟩,⟨⟨(R u71 Z714 71),Z3707,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1460,Z2054,Z2792⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3867,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1592,Z2331,Z2900⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3315,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1116 7),Z4005,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1773,(R u121 Z2525 121)⟩,⟨⟨Z466,Z3550,Z466,Z466⟩,⟨Z1303,Z4115,Z1303,Z1303⟩,(R u70 Z1941 70),Z2691⟩,⟨⟨(R Z791 u76 76),Z3749,(R Z791 u76 76),(R Z791 u76 76)⟩,Z1487,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2817⟩,⟨⟨Z954,Z3905,Z954,Z954⟩,Z1624,(R u126 Z2363 126),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3352,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z1155 71),Z4042,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1826,Z2573⟩,⟨⟨Z609,Z3615,Z609,Z609⟩,⟨(R (R u91 (R Z1371 u75 75) 91) u123 123),Z4142,(R (R u91 (R Z1371 u75 75) 91) u123 123),(R (R u91 (R Z1371 u75 75) 91) u123 123)⟩,Z1979,Z2733⟩,⟨⟨Z845,Z3786,Z845,Z845⟩,(R u126 Z1520 126),(R Z2169 u122 122),Z2843⟩,⟨⟨Z995,Z3925,Z995,Z995⟩,(R (R Z1661 u41 41) u49 49),Z2390,(R u61 (R u57 Z3123 57) 61)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3432,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1194,Z4062,Z1194,Z1194⟩,Z1852,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨(R u6 Z648 6),Z3653,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u91 Z1403 91),Z4162,(R u91 Z1403 91),(R u91 Z1403 91)⟩,Z2019,Z2760⟩,⟨⟨Z878,Z3827,Z878,Z878⟩,Z1564,Z2304,Z2869⟩,⟨⟨Z1039,Z3952,Z1039,Z1039⟩,Z1701,(R Z2434 u107 107),(R u61 Z3227 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3299,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1089 70),Z3991,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1744,Z2478⟩,⟨⟨(R u65 Z411 65),Z3509,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u121 Z1261 121),Z4099,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1912 6),Z2679⟩,⟨⟨(R u71 Z727 71),Z3713,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1468,Z2062,(R u126 Z2797 126)⟩,⟨⟨Z928,Z3880,Z928,Z928⟩,Z1608,Z2340,Z2907⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3320,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u7 Z1124 7),Z4009,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1794 u107 107),(R u121 Z2532 121)⟩,⟨⟨(R u12 (R u11 Z528 11) 12),Z3568,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,⟨Z1312,Z4119,Z1312,Z1312⟩,(R u70 Z1949 70),Z2695⟩,⟨⟨(R u1 Z804 1),Z3760,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1506 u62 62),Z2148,Z2824⟩,⟨⟨(R Z975 u52 52),Z3911,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1631,Z2368,Z3095⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3373,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1168,Z4047,Z1168,Z1168⟩,Z1833,Z2583⟩,⟨⟨Z616,Z3619,Z616,Z616⟩,⟨Z1375,Z4147,Z1375,Z1375⟩,(R u71 Z1994 71),Z2742⟩,⟨⟨Z852,Z3792,Z852,Z852⟩,(R u126 Z1526 126),Z2261,Z2847⟩,⟨⟨Z1001,Z3929,Z1001,Z1001⟩,(R u65 Z1676 65),Z2410,(R u126 Z3199 126)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3437,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1202,Z4081,Z1202,Z1202⟩,(R Z1878 u5 5),Z2624⟩,⟨⟨Z656,Z3660,Z656,Z656⟩,(R u91 Z1410 91),Z2028,(R Z2778 u62 62)⟩,⟨⟨Z886,Z3831,Z886,Z886⟩,Z1569,Z2311,(R Z2882 u52 52)⟩,⟨⟨Z1048,Z3962,Z1048,Z1048⟩,Z1710,Z2450,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u126 Z3303 126),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u70 Z1097 70),Z3997,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1749,Z2484⟩,⟨⟨(R u12 Z433 12),Z3515,(R u12 Z433 12),(R u12 Z433 12)⟩,⟨(R (R Z1291 u25 25) u58 58),Z4105,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u6 Z1921 6),Z2683⟩,⟨⟨(R u12 Z751 12),Z3719,(R u12 Z751 12),(R u12 Z751 12)⟩,(R Z1478 u125 125),(R u121 Z2100 121),Z2808⟩,⟨⟨(R u91 Z935 91),Z3885,(R u91 Z935 91),(R u91 Z935 91)⟩,(R Z1613 u64 64),(R Z2354 u62 62),Z2911⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3328,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u71 Z1139 71),Z4032,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1800,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨(R u12 (R u11 Z535 11) 12),Z3593,(R u12 (R u11 Z535 11) 12),(R u12 (R u11 Z535 11) 12)⟩,⟨(R Z1319 u122 122),Z4133,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1958,Z2699⟩,⟨⟨(R u65 Z826 65),Z3764,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u126 Z1511 126),Z2156,Z2834⟩,⟨⟨Z981,Z3915,Z981,Z981⟩,Z1636,(R u126 Z2374 126),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3380,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1176,Z4052,Z1176,Z1176⟩,Z1841,(R Z2591 u122 122)⟩,⟨⟨Z625,Z3633,Z625,Z625⟩,⟨(R u12 Z1389 12),Z4152,(R u12 Z1389 12),(R u12 Z1389 12)⟩,(R u71 Z2002 71),(R Z2750 u125 125)⟩,⟨⟨Z860,Z3810,Z860,Z860⟩,Z1538,(R (R Z2271 u76 76) u107 107),Z2854⟩,⟨⟨Z1013,Z3933,Z1013,Z1013⟩,(R u65 Z1684 65),Z2418,(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨Z315,Z3445,Z315,Z315⟩,⟨Z1212,Z4085,Z1212,Z1212⟩,Z1884,Z2633⟩,⟨⟨(R u70 Z668 70),Z3670,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1419,Z2039,Z2783⟩,⟨⟨Z895,Z3859,Z895,Z895⟩,(R u91 Z1573 91),Z2320,Z2888⟩,⟨⟨(R Z1055 u69 69),Z3970,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1721,(R Z2459 u64 64),(R (R Z3259 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u126 Z3292 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u6 Z1071 6),Z3982,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1730,Z2465⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3488,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u121 Z1249 121),Z4091,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1895,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z677 70),Z3691,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1456,Z2048,(R u126 Z2788 126)⟩,⟨⟨Z902,Z3864,Z902,Z902⟩,Z1584,(R Z2328 u125 125),Z2897⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3308,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1105,Z4002,Z1105,Z1105⟩,(R u43 Z1760 43),(R u121 Z2519 121)⟩,⟨⟨Z453,Z3528,Z453,Z453⟩,⟨Z1296,Z4110,Z1296,Z1296⟩,(R u70 Z1935 70),Z2688⟩,⟨⟨(R Z786 u76 76),Z3743,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1483,Z2135,Z2813⟩,⟨⟨Z951,Z3900,Z951,Z951⟩,Z1620,Z2360,Z3052⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3339,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u71 Z1150 71),Z4039,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1823 u44 44) u52 52),Z2568⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3612,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,⟨(R u91 Z1353 91),Z4139,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u7 Z1976 7),Z2729⟩,⟨⟨(R u65 Z835 65),Z3782,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u126 Z1517 126),(R Z2166 u122 122),Z2839⟩,⟨⟨Z990,Z3922,Z990,Z990⟩,(R u1 Z1644 1),Z2385,(R u61 (R u57 Z3117 57) 61)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),Z3388,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,⟨Z1190,Z4058,Z1190,Z1190⟩,Z1849,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨Z633,Z3645,Z633,Z633⟩,⟨(R u12 Z1394 12),Z4158,(R u12 Z1394 12),(R u12 Z1394 12)⟩,Z2013,Z2756⟩,⟨⟨Z873,Z3823,Z873,Z873⟩,(R u91 Z1561 91),Z2276,Z2859⟩,⟨⟨Z1034,Z3942,Z1034,Z1034⟩,Z1696,(R Z2431 u107 107),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3296,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u6 Z1077 6),Z3988,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1741,Z2471⟩,⟨⟨(R u65 Z399 65),Z3501,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4096,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R Z1904 u69 69),Z2676⟩,⟨⟨(R u71 Z720 71),Z3708,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1462,Z2059,(R u126 Z2793 126)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3868,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1595,Z2333,Z2902⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3317,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1118 7),Z4006,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1775,(R u121 Z2528 121)⟩,⟨⟨(R Z468 u76 76),Z3563,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨Z1306,Z4116,Z1306,Z1306⟩,(R u70 Z1944 70),Z2692⟩,⟨⟨Z792,Z3756,Z792,Z792⟩,Z1492,(R (R Z2143 u44 44) u58 58),Z2818⟩,⟨⟨Z957,Z3906,Z957,Z957⟩,Z1625,(R u126 Z2365 126),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3353,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u71 Z1156 71),Z4043,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1827,Z2577⟩,⟨⟨Z610,Z3616,Z610,Z610⟩,⟨(R (R u91 (R Z1372 u75 75) 91) u123 123),Z4143,(R (R u91 (R Z1372 u75 75) 91) u123 123),(R (R u91 (R Z1372 u75 75) 91) u123 123)⟩,(R u71 Z1988 71),Z2736⟩,⟨⟨Z847,Z3787,Z847,Z847⟩,(R u126 Z1522 126),(R u43 (R u11 Z2188 11) 43),Z2844⟩,⟨⟨Z998,Z3926,Z998,Z998⟩,(R u65 Z1670 65),(R u43 Z2393 43),(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3433,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1196,Z4077,Z1196,Z1196⟩,Z1866,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u6 Z650 6),Z3654,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u91 Z1405 91),Z4164,(R u91 Z1405 91),(R u91 Z1405 91)⟩,Z2022,Z2765⟩,⟨⟨Z880,Z3828,Z880,Z880⟩,(R u91 Z1565 91),Z2306,Z2875⟩,⟨⟨Z1041,Z3954,Z1041,Z1041⟩,Z1704,Z2435,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3300,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u70 Z1091 70),Z3992,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1745,Z2480⟩,⟨⟨(R u65 Z412 65),Z3510,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1269,Z4101,Z1269,Z1269⟩,(R u6 Z1915 6),Z2680⟩,⟨⟨(R u71 Z732 71),Z3715,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1471,Z2063,Z2802⟩,⟨⟨(R u91 Z929 91),Z3881,(R u91 Z929 91),(R u91 Z929 91)⟩,(R Z1609 u64 64),Z2342,Z2908⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3321,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u7 Z1127 7),Z4010,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1796 u107 107),Z2537⟩,⟨⟨(R u12 (R u11 Z529 11) 12),Z3569,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,⟨Z1316,Z4120,Z1316,Z1316⟩,(R u70 Z1950 70),Z2696⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3761,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1508,Z2150,Z2830⟩,⟨⟨(R Z976 u52 52),Z3912,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1632,(R u126 Z2369 126),Z3096⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3375,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1170,Z4049,Z1170,Z1170⟩,Z1836,Z2586⟩,⟨⟨Z618,Z3620,Z618,Z618⟩,⟨Z1386,Z4148,Z1386,Z1386⟩,(R u71 Z1997 71),Z2745⟩,⟨⟨Z854,Z3801,Z854,Z854⟩,Z1528,Z2263,Z2849⟩,⟨⟨Z1002,Z3930,Z1002,Z1002⟩,(R u65 Z1679 65),Z2411,(R u126 Z3200 126)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3439,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1204,Z4082,Z1204,Z1204⟩,Z1880,Z2626⟩,⟨⟨(R u70 Z661 70),Z3661,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1412,Z2033,Z2780⟩,⟨⟨Z889,Z3832,Z889,Z889⟩,Z1570,Z2313,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z1051 u69 69),Z3964,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1715,(R (R Z2456 u44 44) u64 64),Z3247⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u126 Z3304 126),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u70 Z1099 70),Z3998,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u43 Z1751 43),Z2485⟩,⟨⟨(R u12 Z434 12),Z3517,(R u12 Z434 12),(R u12 Z434 12)⟩,⟨(R (R Z1292 u25 25) u58 58),Z4106,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u6 Z1923 6),Z2684⟩,⟨⟨(R u12 Z752 12),Z3721,(R u12 Z752 12),(R u12 Z752 12)⟩,(R Z1479 u125 125),(R u121 Z2107 121),Z2809⟩,⟨⟨Z937,Z3886,Z937,Z937⟩,Z1614,Z2356,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3331,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u71 Z1142 71),Z4034,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1803,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨(R u12 Z538 12),Z3602,(R u12 Z538 12),(R u12 Z538 12)⟩,⟨(R Z1320 u122 122),Z4134,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1965 7),Z2700⟩,⟨⟨(R u65 Z828 65),Z3775,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1512,Z2158,Z2835⟩,⟨⟨Z984,Z3916,Z984,Z984⟩,Z1637,Z2377,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3382,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1178,Z4054,Z1178,Z1178⟩,Z1842,(R Z2592 u122 122)⟩,⟨⟨(R Z627 u69 69),Z3635,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1390,Z4153,Z1390,Z1390⟩,(R u71 Z2003 71),(R Z2751 u125 125)⟩,⟨⟨Z863,Z3811,Z863,Z863⟩,Z1543,(R (R Z2272 u76 76) u107 107),Z2855⟩,⟨⟨(R Z1025 u5 5),Z3934,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1685 65),Z2422,(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3446,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1213,Z4086,Z1213,Z1213⟩,Z1886,Z2636⟩,⟨⟨(R u70 Z670 70),Z3675,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1427 u76 76),Z2040,(R u126 Z2784 126)⟩,⟨⟨Z896,Z3860,Z896,Z896⟩,Z1575,(R Z2323 u125 125),Z2889⟩,⟨⟨(R Z1056 u69 69),Z3972,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1722,(R (R Z2460 u44 44) u64 64),(R (R Z3260 u123 123) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2173072 ok2173072)
