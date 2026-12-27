import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2460503 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16577650871) (lf 286739) (lf 286739)) (node (lf 3691372583) (lf 1638405) (lf 3691372583) (lf 3691372583)) (lf 69823216672815) (lf 16711885015)) (node (node (lf 1450129) (lf 3195139) (lf 1450129) (lf 1450129)) (node (lf 1433647) (lf 14227767313) (lf 1433647) (lf 1433647)) (lf 14161600707) (lf 139103053766813)) (node (node (lf 14564139169) (lf 3391797) (lf 14564139169) (lf 14564139169)) (node (lf 99517816152213) (lf 128655343566906) (lf 99517816152213) (lf 99517816152213)) (lf 1053962173398212802) (lf 12986944727638820388896)) (node (node (lf 12819112095) (lf 3211615) (lf 12819112095) (lf 12819112095)) (lf 103916399583387) (lf 5839151123) (lf 1941613))) (node (node (node (lf 303109) (lf 208915598639164) (lf 303109) (lf 303109)) (node (lf 828755251310133384) (lf 16912449541) (lf 828755251310133384) (lf 828755251310133384)) (lf 140200551866543) (lf 52232909840411)) (node (node (lf 12013723795) (lf 3293453) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 17046683665) (lf 16040452267) (lf 16040452267)) (lf 125908377215173) (lf 53332690034767)) (node (node (lf 102815008792731) (lf 3277117) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437260579666835947542) (lf 14631370842) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 15906480331) (lf 1859683)) (node (node (lf 123708011454623) (lf 3457387) (lf 123708011454623) (lf 123708011454623)) (lf 68723570860085) (lf 51133264076821) (lf 1135037413930598604))) (node (node (node (lf 630813) (lf 210015244501054) (lf 630813) (lf 630813)) (node (lf 129204361732267) (lf 12886007872) (lf 129204361732267) (lf 129204361732267)) (lf 106115691421873) (lf 999920078253867210)) (node (node (lf 14295474325) (lf 3227927) (lf 14295474325) (lf 14295474325)) (node (lf 864788446778294416) (lf 100067638165556) (lf 864788446778294416) (lf 864788446778294416)) (lf 963883583378350214) (lf 105785658228184424664121374)) (node (node (lf 6241361947) (lf 3227975) (lf 6241361947) (lf 6241361947)) (node (lf 106115288719541) (lf 123159664394326) (lf 106115288719541) (lf 106115288719541)) (lf 6375989319) (lf 129757741858980)) (node (node (lf 11208532131) (lf 3187075) (lf 11208532131) (lf 11208532131)) (lf 103916399665309) (lf 48934106587159) (lf 7449960527))) (node (node (node (lf 9961593105864873607174) (lf 141304359002337) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315267629) (lf 16912449543) (lf 7315267629) (lf 7315267629)) (lf 9445602264933327044768) (lf 68725987057749)) (node (node (lf 7896026205551422750854) (lf 3195173) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12282388643) (lf 116560447045686) (lf 12282388643) (lf 12282388643)) (lf 58829979607107) (lf 140202699579551)) (node (node (lf 14832345237) (lf 3490133) (lf 14832345237) (lf 14832345237)) (node (lf 12953526441) (lf 139653010145376) (lf 12953526441) (lf 12953526441)) (lf 6510223439) (lf 13355938164705535475754)) (node (node (lf 99517413499043) (lf 1105925) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808193998979228) (lf 9076770979996205891734) (lf 811091)))) (node (node (node (node (lf 1204357) (lf 136905775325369) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 14362001413) (lf 100617059377319) (lf 100617059377319)) (lf 106115691405495) (lf 136903762026697)) (node (node (lf 1812111379) (lf 3293443) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 14630469649) (lf 4228243499) (lf 4228243499)) (lf 8338874188302428700867) (lf 139103322218701)) (node (node (lf 972878684649324680) (lf 3359031) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 103915996881045) (lf 13423345728) (lf 103915996881045) (lf 103915996881045)) (lf 6241755211) (lf 141302345490641)) (node (node (lf 14966579355) (lf 3408225) (lf 14966579355) (lf 14966579355)) (lf 102816351084699) (lf 14698586323) (lf 68726792478797))) (node (node (node (lf 1351813) (lf 141304224653533) (lf 1351813) (lf 1351813)) (node (lf 32438747504683) (lf 139271) (lf 32438747504683) (lf 32438747504683)) (lf 7084410014100092207262) (lf 12765570287955624935450)) (node (node (lf 1220629) (lf 3244303) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651750) (lf 12483625018) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8412670172895966150788) (lf 69825498701911)) (node (node (lf 120409073885339) (lf 3375425) (lf 120409073885339) (lf 120409073885339)) (node (lf 101717107859607) (lf 2031816) (lf 101717107859607) (lf 101717107859607)) (lf 14832738501) (lf 7181459523)) (node (node (lf 15101075617) (lf 3285391) (lf 15101075617) (lf 15101075617)) (lf 35738221977629) (lf 12544200348022960848916) (lf 1135037413527748780))) (node (node (node (lf 1679505) (lf 141304358953199) (lf 1679505) (lf 1679505)) (node (lf 102816082649251) (lf 14228185172) (lf 102816082649251) (lf 102816082649251)) (lf 141300197744817) (lf 999919527894007962)) (node (node (lf 1237015) (lf 3244315) (lf 1237015) (lf 1237015)) (node (lf 3557187619) (lf 116560312827956) (lf 3557187619) (lf 3557187619)) (lf 114912455614601) (lf 123710025195679)) (node (node (lf 4093878293) (lf 3244363) (lf 4093878293) (lf 4093878293)) (node (lf 106115288719529) (lf 138552827412566) (lf 106115288719529) (lf 106115288719529)) (lf 14027448523) (lf 909411)) (node (node (lf 11476983971) (lf 3416479) (lf 11476983971) (lf 11476983971)) (lf 106115557138605) (lf 47834326425623) (lf 140203773485263))) (node (node (node (lf 1302663) (lf 141304358772929) (lf 1302663) (lf 1302663)) (node (lf 90673421238059478307651620) (lf 1376273) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5033730115) (lf 68725718556749)) (node (node (lf 14563860629) (lf 3162411) (lf 14563860629) (lf 14563860629)) (node (lf 6863008549520194945170) (lf 15302311990) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 120410416455883) (lf 9371954918371161129118)) (node (node (lf 2214846491) (lf 3424599) (lf 2214846491) (lf 2214846491)) (node (lf 1531963) (lf 17047519358) (lf 1531963) (lf 1531963)) (lf 123709085573321) (lf 131407546245347)) (node (node (lf 125905692598437) (lf 1089553) (lf 125905692598437) (lf 125905692598437)) (lf 35738356244511) (lf 53332287348821) (lf 2023651)))) (node (node (node (node (lf 1335431) (lf 1153058410315055288) (lf 1335431) (lf 1335431)) (node (lf 819750800968704134) (lf 15033171973) (lf 819750800968704134) (lf 819750800968704134)) (lf 106115691372719) (lf 15101272265)) (node (node (lf 3422773267) (lf 3449251) (lf 3422773267) (lf 3422773267)) (node (lf 7449600047) (lf 1867793) (lf 7449600047) (lf 7449600047)) (lf 112713432342723) (lf 9298167940976811344076)) (node (node (lf 32437673631771) (lf 3178809) (lf 32437673631771) (lf 32437673631771)) (node (lf 846776247694688404) (lf 123158187999296) (lf 846776247694688404) (lf 846776247694688404)) (lf 7315529805) (lf 141302345474209)) (node (node (lf 8191210140627843104918) (lf 3539297) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844155546) (lf 14430134467) (lf 13429788191944845393964))) (node (node (node (lf 319495) (lf 140754468831452) (lf 319495) (lf 319495)) (node (lf 32438747488291) (lf 1376391) (lf 32438747488291) (lf 32438747488291)) (lf 1581121) (lf 122610379350171)) (node (node (lf 10182981046450943836164) (lf 3490067) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11215908654132681342992) (lf 14362673238) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 5839118407) (lf 52232909938767)) (node (node (lf 120409073868947) (lf 3547567) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076653869361651925142) (lf 119860995244116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1695823) (lf 15369789603)) (node (node (lf 2885984291) (lf 3359091) (lf 2885984291) (lf 2885984291)) (lf 68723570810925) (lf 121510599237829) (lf 7449960527))) (node (node (node (lf 1417373) (lf 141304358887615) (lf 1417373) (lf 1417373)) (node (lf 837765199746654370) (lf 14630838362) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197728433) (lf 68725987057755)) (node (node (lf 10256777031044682629126) (lf 3440925) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3691405331) (lf 15302295604) (lf 3691405331) (lf 3691405331)) (lf 936859236700815496) (lf 140202833862863)) (node (node (lf 10805813403) (lf 3490127) (lf 10805813403) (lf 10805813403)) (node (lf 136901614297257) (lf 128657491050586) (lf 136901614297257) (lf 136901614297257)) (lf 13893198023) (lf 7449894983)) (node (node (lf 15235113123) (lf 3539325) (lf 15235113123) (lf 15235113123)) (lf 139101174472861) (lf 12617969311018801217558) (lf 131407344681134))) (node (node (node (lf 1695903) (lf 141303956119745) (lf 1695903) (lf 1695903)) (node (lf 15906218155) (lf 12214255633) (lf 15906218155) (lf 15906218155)) (lf 6644359235) (lf 123709890978005)) (node (node (lf 14564139159) (lf 3309867) (lf 14564139159) (lf 14564139159)) (node (lf 29140480991253) (lf 139650191573046) (lf 29140480991253) (lf 29140480991253)) (lf 129207314784459) (lf 53332690051105)) (node (node (lf 2080595991) (lf 3227993) (lf 2080595991) (lf 2080595991)) (node (lf 11584834534455803985946) (lf 16913465468) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1008921229187940496) (lf 130307900137643)) (node (node (lf 8412490009117514285188) (lf 12080021509) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823350956087) (lf 119311441764553) (lf 1859763)))) (node (node (node (node (lf 1597603) (lf 2072701) (lf 1597603) (lf 1597603)) (node (lf 101716168319113) (lf 15704342533) (lf 101716168319113) (lf 101716168319113)) (lf 140200686117023) (lf 52233044189259)) (node (node (lf 10403094675) (lf 3178765) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 2031633) (lf 12819243183) (lf 12819243183)) (lf 125907840311491) (lf 9298154428528259072156)) (node (node (lf 50031738740763) (lf 3391803) (lf 50031738740763) (lf 50031738740763)) (node (lf 30239992635415) (lf 138551351017536) (lf 30239992635415) (lf 30239992635415)) (lf 100344827939109294114947140) (lf 9445746397716005191840)) (node (node (lf 10625612834976808796176) (lf 3457383) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 35738222026805) (lf 8043744303020015894674) (lf 139104127639757))) (node (node (node (lf 1368199) (lf 1153060608667254972) (lf 1368199) (lf 1368199)) (node (lf 10994520702001000833058) (lf 12214919222) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 11806208975238779568160) (lf 122610245066955)) (node (node (lf 99516339626131) (lf 3277077) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751766697) (lf 15704850538) (lf 106114751766697) (lf 106114751766697)) (lf 118211393167559) (lf 69825364451359)) (node (node (lf 1286173) (lf 3195205) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 16644735060) (lf 1515577) (lf 1515577)) (lf 7449747535) (lf 130307497681093)) (node (node (lf 6644097059) (lf 3506547) (lf 6644097059) (lf 6644097059)) (lf 106115557187757) (lf 972894631594852500) (lf 909359))) (node (node (node (lf 253969) (lf 1153061708849987774) (lf 253969) (lf 253969)) (node (lf 3020251173) (lf 1867911) (lf 3020251173) (lf 3020251173)) (lf 7121298999747529801888) (lf 51133398294557)) (node (node (lf 14429708439) (lf 3277089) (lf 14429708439) (lf 14429708439)) (node (lf 12550840499) (lf 139650057355316) (lf 12550840499) (lf 12550840499)) (lf 1663051) (lf 122610245099679)) (node (node (lf 10805813397) (lf 3375445) (lf 10805813397) (lf 10805813397)) (node (lf 136902151184565) (lf 15302656096) (lf 136902151184565) (lf 136902151184565)) (lf 16040714439) (lf 1925227)) (node (node (lf 1315075282931302404) (lf 3441023) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 9298023808194401697964) (lf 122609976631447) (lf 893009))) (node (node (node (lf 401425) (lf 1157564758855778496) (lf 401425) (lf 401425)) (node (lf 12684992677) (lf 12885426193) (lf 12684992677) (lf 12684992677)) (lf 13624713411) (lf 121510733455565)) (node (node (lf 14563844233) (lf 3408175) (lf 14563844233) (lf 14563844233)) (node (lf 11363464596172608782356) (lf 117660227125306) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129207314768067) (lf 12986944728738600517712)) (node (node (lf 6375596055) (lf 3440987) (lf 6375596055) (lf 6375596055)) (lf 105016045559979) (lf 5704933443) (lf 1071986469458690218)) (node (node (lf 1368103) (lf 12482723845) (lf 1368103) (lf 1368103)) (lf 34638576148511) (lf 136904298930391) (lf 16712130775))))) (node (node (node (node (node (lf 548883) (lf 1144050661371592886) (lf 548883) (lf 548883)) (node (lf 10846928735012479320070) (lf 1638533) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 69823216672799) (lf 123709622493385)) (node (node (lf 1712273) (lf 3219847) (lf 1712273) (lf 1712273)) (node (lf 3288719403) (lf 14228267092) (lf 3288719403) (lf 3288719403)) (lf 15235342531) (lf 123709890928845)) (node (node (lf 828750302433935496) (lf 3424565) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 103916265447589) (lf 16644522042) (lf 103916265447589) (lf 103916265447589)) (lf 1679437) (lf 123710025212121)) (node (node (lf 14966595743) (lf 3318163) (lf 14966595743) (lf 14966595743)) (lf 105015911276715) (lf 6107586627) (lf 8389501035))) (node (node (node (lf 565253) (lf 1711436585126035516) (lf 565253) (lf 565253)) (node (lf 828759099802173576) (lf 16912523388) (lf 828759099802173576) (lf 828759099802173576)) (lf 140200551866527) (lf 12765570287955625001034)) (node (node (lf 14161207443) (lf 3326221) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 17046839422) (lf 12819226791) (lf 12819226791)) (lf 125908377247941) (lf 69825498701915)) (node (node (lf 120407194837147) (lf 3162431) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437233557518980268054) (lf 15034024032) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14027432133) (lf 876643)) (node (node (lf 12953329821) (lf 3506539) (lf 12953329821) (lf 12953329821)) (lf 68723570860077) (lf 12544200349672429731908) (lf 1135037413930598572))) (node (node (node (lf 630829) (lf 1720444884026638398) (lf 630829) (lf 630829)) (node (lf 102815948431523) (lf 1638407) (lf 102815948431523) (lf 102815948431523)) (lf 106115691421857) (lf 999920078253867162)) (node (node (lf 14295670933) (lf 3277079) (lf 14295670933) (lf 14295670933)) (node (lf 1466419) (lf 102266661453876) (lf 1466419) (lf 1466419)) (lf 963883583311200390) (lf 123710025195735)) (node (node (lf 2214830101) (lf 3342663) (lf 2214830101) (lf 2214830101)) (node (lf 101717107974313) (lf 15302574166) (lf 101717107974313) (lf 101717107974313)) (lf 7449731143) (lf 125909249589412)) (node (node (lf 11476967587) (lf 3219847) (lf 11476967587) (lf 11476967587)) (lf 139100906021045) (lf 52232775720983) (lf 69826438324303))) (node (node (node (lf 1302673) (lf 141304359002305) (lf 1302673) (lf 1302673)) (node (lf 4094009381) (lf 16912539772) (lf 4094009381) (lf 4094009381)) (lf 9445602263833815416992) (lf 53332555767837)) (node (node (lf 10805764245) (lf 3227941) (lf 10805764245) (lf 10805764245)) (node (lf 12282388627) (lf 117659958689846) (lf 12282388627) (lf 12282388627)) (lf 12175256455500821782594) (lf 9371954918371161194702)) (node (node (lf 14832607389) (lf 3539285) (lf 14832607389) (lf 14832607389)) (node (lf 136902151184553) (lf 15705342058) (lf 136902151184553) (lf 136902151184553)) (lf 6510223437) (lf 13355938164705535279146)) (node (node (lf 125905692565667) (lf 1089543) (lf 125905692565667) (lf 125905692565667)) (lf 1564735) (lf 9076798002144061472918) (lf 811059)))) (node (node (node (node (lf 1335429) (lf 141303956054201) (lf 1335429) (lf 1335429)) (node (lf 100617059360931) (lf 14362386518) (lf 100617059360931) (lf 100617059360931)) (lf 106115691405487) (lf 14564368585)) (node (node (lf 3422724115) (lf 3326211) (lf 3422724115) (lf 3422724115)) (node (lf 7449468971) (lf 14630920282) (lf 7449468971) (lf 7449468971)) (lf 1613893) (lf 139103322218653)) (node (node (lf 972878685320429704) (lf 3408183) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 846777897163571364) (lf 116561118134336) (lf 846777897163571364) (lf 846777897163571364)) (lf 7315497035) (lf 141302345490593)) (node (node (lf 12819095703) (lf 3440993) (lf 12819095703) (lf 12819095703)) (lf 7010609527555859234970) (lf 14295916739) (lf 68726792478765))) (node (node (node (lf 1613957) (lf 141304224653501) (lf 1613957) (lf 1613957)) (node (lf 58827026571307) (lf 1105937) (lf 58827026571307) (lf 58827026571307)) (lf 9371810785588751483038) (lf 12765561280206010400794)) (node (node (lf 46732801122323) (lf 3260687) (lf 46732801122323) (lf 46732801122323)) (node (lf 1450033) (lf 12886278208) (lf 1450033) (lf 1450033)) (lf 8412670172896167501956) (lf 53332690001951)) (node (node (lf 102815008776339) (lf 3408193) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015642742935) (lf 16913072252) (lf 105015642742935) (lf 105015642742935)) (lf 15906480325) (lf 7181459491)) (node (node (lf 8265006124671624773776) (lf 3408241) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723839311925) (lf 12544200349672429617172) (lf 1957999))) (node (node (node (lf 1286277) (lf 141304358953183) (lf 1286277) (lf 1286277)) (node (lf 129204361715875) (lf 14362001415) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744801) (lf 1810525)) (node (node (lf 47832446984211) (lf 3277083) (lf 47832446984211) (lf 47832446984211)) (node (lf 3557187603) (lf 117659824472116) (lf 3557187603) (lf 3557187603)) (lf 119310502125705) (lf 123710025162959)) (node (node (lf 6241361941) (lf 3260747) (lf 6241361941) (lf 6241361941)) (node (lf 12953526455) (lf 139652339056726) (lf 12953526455) (lf 12953526455)) (lf 14027448519) (lf 811079)) (node (node (lf 12013854883) (lf 3441021) (lf 12013854883) (lf 12013854883)) (lf 106115557138589) (lf 52232641372183) (lf 140203773485231))) (node (node (node (lf 1433735) (lf 141304224751841) (lf 1433735) (lf 1433735)) (node (lf 11879686315) (lf 1376401) (lf 11879686315) (lf 11879686315)) (lf 6644342851) (lf 68725718556701)) (node (node (lf 12416458903) (lf 3195179) (lf 12416458903) (lf 12416458903)) (node (lf 1482805) (lf 128655075131446) (lf 1482805) (lf 1482805)) (lf 129206509478091) (lf 9371954918370892693662)) (node (node (lf 2214846487) (lf 3490135) (lf 2214846487) (lf 2214846487)) (node (lf 34638576115739) (lf 16644915306) (lf 34638576115739) (lf 34638576115739)) (lf 123709085556937) (lf 131407546245323)) (node (node (lf 125906229469349) (lf 1187973) (lf 125906229469349) (lf 125906229469349)) (lf 69823350956091) (lf 189121973370964) (lf 2023635)))) (node (node (node (node (lf 1597575) (lf 136905708208312) (lf 1597575) (lf 1597575)) (node (lf 819750800901554310) (lf 15033475168) (lf 819750800901554310) (lf 819750800901554310)) (lf 106115691372703) (lf 16711950553)) (node (node (lf 5570256915) (lf 3514795) (lf 5570256915) (lf 5570256915)) (node (lf 91277957943850287122169894) (lf 1867921) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 117111478853827) (lf 8265136760400524181660)) (node (node (lf 50029859676187) (lf 3211577) (lf 50029859676187) (lf 50029859676187)) (node (lf 846777897163456660) (lf 15302393920) (lf 846777897163456660) (lf 846777897163456660)) (lf 6241755205) (lf 141302345375905)) (node (node (lf 1318945) (lf 3359079) (lf 1318945) (lf 1318945)) (lf 846779546229620890) (lf 14430134419) (lf 139104127639781))) (node (node (node (lf 581639) (lf 140754468831420) (lf 581639) (lf 581639)) (node (lf 58827026554915) (lf 12080021511) (lf 58827026554915) (lf 58827026554915)) (lf 35738356260897) (lf 121510733439179)) (node (node (lf 10537312403) (lf 3178773) (lf 10537312403) (lf 10537312403)) (node (lf 97318524526761) (lf 14631108698) (lf 97318524526761) (lf 97318524526761)) (lf 12027664488512300269574) (lf 69825364451415)) (node (node (lf 837756402579759250) (lf 3391811) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9076626847213796245654) (lf 123159530176596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 5436465227) (lf 15772442819)) (node (node (lf 6644080675) (lf 3391859) (lf 6644080675) (lf 6644080675)) (lf 68723570810909) (lf 121510330671253) (lf 7449960495))) (node (node (node (lf 1679517) (lf 141304358756543) (lf 1679517) (lf 1679517)) (node (lf 1053937981860438178) (lf 15033171975) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197728417) (lf 53332555816989)) (node (node (lf 12282159251) (lf 3522845) (lf 12282159251) (lf 12282159251)) (node (lf 3959840803) (lf 128654940913716) (lf 3959840803) (lf 3959840803)) (lf 972888033719779464) (lf 140202833862815)) (node (node (lf 10537361557) (lf 3178833) (lf 10537361557) (lf 10537361557)) (node (lf 16711622839) (lf 16644784218) (lf 16711622839) (lf 16711622839)) (lf 14966972619) (lf 7449894951)) (node (node (lf 8338730055520019054755) (lf 3359103) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100905971885) (lf 12617996333166656798742) (lf 139654017433774))) (node (node (node (lf 1695919) (lf 1157564759124410592) (lf 1695919) (lf 1695919)) (node (lf 11879686309) (lf 12215001142) (lf 11879686309) (lf 11879686309)) (lf 6644392003) (lf 123709890977997)) (node (node (lf 12416458901) (lf 3391789) (lf 12416458901) (lf 12416458901)) (node (lf 33538930286629) (lf 105565599039546) (lf 33538930286629) (lf 33538930286629)) (lf 120410416439491) (lf 53332690018337)) (node (node (lf 4228112411) (lf 3277145) (lf 4228112411) (lf 4228112411)) (node (lf 11584825526706189451290) (lf 17047683198) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1728595) (lf 131407411962027)) (node (node (lf 8412526037914533249156) (lf 12080685108) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823350956079) (lf 136903762043093) (lf 1728691)))) (node (node (node (node (lf 873787397950718084) (lf 68726792364093) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6789194545579406164104) (lf 15704563818) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 105015911309487) (lf 52233044189211)) (node (node (lf 12013707411) (lf 3195149) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 2031761) (lf 16040468655) (lf 16040468655)) (lf 125908377182403) (lf 9298167940976408625308)) (node (node (lf 50031738707987) (lf 3440955) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638307581975) (lf 139650862661696) (lf 34638307581975) (lf 34638307581975)) (lf 14027432139) (lf 9445746397716005126304)) (node (node (lf 10625756950164884652048) (lf 3359083) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 68723839311931) (lf 1744981) (lf 139104127639725))) (node (node (node (lf 1630343) (lf 2089087) (lf 1630343) (lf 1630343)) (node (lf 10994736874783114616866) (lf 12482723847) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11806208975238779502624) (lf 122610245066907)) (node (node (lf 117108525670547) (lf 3326229) (lf 117108525670547) (lf 117108525670547)) (node (lf 797232803100295312) (lf 2031784) (lf 797232803100295312) (lf 797232803100295312)) (lf 118211393151171) (lf 69825364418639)) (node (node (lf 2214830107) (lf 3227973) (lf 2214830107) (lf 2214830107)) (node (lf 35737953558581) (lf 138552693194836) (lf 35737953558581) (lf 35737953558581)) (lf 5302214727) (lf 125909316706469)) (node (node (lf 3422904355) (lf 3539315) (lf 3422904355) (lf 3422904355)) (lf 106115557187741) (lf 990909030104334484) (lf 8523735119))) (node (node (node (lf 385055) (lf 1153061708313116862) (lf 385055) (lf 385055)) (node (lf 4094009387) (lf 15704342535) (lf 4094009387) (lf 4094009387)) (lf 9445602264933595545776) (lf 68725718605901)) (node (node (lf 14429905047) (lf 3326241) (lf 14429905047) (lf 14429905047)) (node (lf 12148170915) (lf 102266795671606) (lf 12148170915) (lf 12148170915)) (lf 58829040083011) (lf 140202699612367)) (node (node (lf 12684894365) (lf 3391829) (lf 12684894365) (lf 12684894365)) (node (lf 12416622761) (lf 128657893703776) (lf 12416622761) (lf 12416622761)) (lf 16040845519) (lf 59930565173323)) (node (node (lf 95119098552483) (lf 3473791) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808194401697948) (lf 9076798002144061571270) (lf 892977))) (node (node (node (lf 663569) (lf 1157563659344150720) (lf 663569) (lf 663569)) (node (lf 15906218149) (lf 12886089792) (lf 15906218149) (lf 15906218149)) (lf 14161584323) (lf 139103053766869)) (node (node (lf 14564139157) (lf 3211569) (lf 14564139157) (lf 14564139157)) (node (lf 11363446580124630417428) (lf 119859250413626) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 981897982156300482) (lf 12986944728738600517664)) (node (node (lf 6375858207) (lf 3490139) (lf 6375858207) (lf 6375858207)) (lf 105016045559963) (lf 5704933395) (lf 1071986469458493610)) (node (node (lf 30239724199971) (lf 12483338298) (lf 30239724199971) (lf 30239724199971)) (lf 69823216705591) (lf 15101272279) (lf 16712130743))))) (node (node (node (node (node (lf 548899) (lf 141303956299993) (lf 548899) (lf 548899)) (node (lf 96218610196643) (lf 14227767301) (lf 96218610196643) (lf 96218610196643)) (lf 96111964126363120197550110) (lf 136904298930389)) (node (node (lf 1204243) (lf 3227907) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 14362001425) (lf 7449485359) (lf 7449485359)) (lf 14161633475) (lf 139103322218709)) (node (node (lf 972865490509791368) (lf 3506485) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 103916265447573) (lf 138550948364346) (lf 103916265447573) (lf 103916265447573)) (lf 5436448843) (lf 141302345490653)) (node (node (lf 10671579287) (lf 3342687) (lf 10671579287) (lf 10671579287)) (lf 105015911276699) (lf 6107586579) (lf 7315742797))) (node (node (node (lf 1122437) (lf 1711436585126035516) (lf 1122437) (lf 1122437)) (node (lf 828759099802157192) (lf 17046683653) (lf 828759099802157192) (lf 828759099802157192)) (lf 140200551833775) (lf 104575551798932480008470554)) (node (node (lf 12013756563) (lf 3162383) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 12080971828) (lf 16040452263) (lf 16040452263)) (lf 7822338331541218279556) (lf 53332690034719)) (node (node (lf 102814874558611) (lf 3309887) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579116744491030) (lf 1867976) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14832771277) (lf 811075)) (node (node (lf 15100813469) (lf 3539307) (lf 15100813469) (lf 15100813469)) (lf 68723570860061) (lf 12544200349672429731860) (lf 1067481769849749676))) (node (node (node (lf 9887797121271134814212) (lf 1720444884026638398) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204227498147) (lf 1638535) (lf 129204227498147) (lf 129204227498147)) (lf 141300197744829) (lf 999920078253801626)) (node (node (lf 117110136348821) (lf 3162395) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691421747) (lf 105565196386356) (lf 3691421747) (lf 3691421747)) (lf 114912455614661) (lf 123710025195727)) (node (node (lf 4093911069) (lf 3162443) (lf 4093911069) (lf 4093911069)) (node (lf 12416639157) (lf 128657222615126) (lf 12416639157) (lf 12416639157)) (lf 7449862223) (lf 1062975421309026468)) (node (node (lf 12013838499) (lf 3375485) (lf 12013838499) (lf 12013838499)) (lf 139100906021037) (lf 48934106488855) (lf 69826438324271))) (node (node (node (lf 1433745) (lf 141304358969569) (lf 1433745) (lf 1433745)) (node (lf 7315234853) (lf 17046683655) (lf 7315234853) (lf 7315234853)) (lf 1597507) (lf 68725987057741)) (node (node (lf 10134659209) (lf 3309861) (lf 10134659209) (lf 10134659209)) (node (lf 12550824099) (lf 119858981978166) (lf 12550824099) (lf 12550824099)) (lf 12175328513094859710530) (lf 8265145767599913156766)) (node (node (lf 8117414157133615939732) (lf 3359063) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16711688377) (lf 2031844) (lf 16711688377) (lf 16711688377)) (lf 12396644407632502292496) (lf 13355929156955920744490)) (node (node (lf 125906229436579) (lf 1106053) (lf 125906229436579) (lf 125906229436579)) (lf 35738356244535) (lf 9076798001593970114710) (lf 679987)))) (node (node (node (node (lf 1597573) (lf 140754200477912) (lf 1597573) (lf 1597573)) (node (lf 783718705347707014) (lf 14630469637) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115691405471) (lf 16711885013)) (node (node (lf 1812127763) (lf 3350935) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 15033171985) (lf 4228243495) (lf 4228243495)) (lf 46734412128323) (lf 139103053717709)) (node (node (lf 972878685320413320) (lf 3424567) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 846777897163571348) (lf 117660629778496) (lf 846777897163571348) (lf 846777897163571348)) (lf 5436448837) (lf 141302345474265)) (node (node (lf 14966579351) (lf 3490145) (lf 14966579351) (lf 14966579351)) (lf 855787295844221098) (lf 14295916691) (lf 8389501005))) (node (node (node (lf 1105927) (lf 141304224522429) (lf 1105927) (lf 1105927)) (node (lf 32438613270563) (lf 1187975) (lf 32438613270563) (lf 32438613270563)) (lf 9371810785588483047582) (lf 12765570287405265141786)) (node (node (lf 46732801187861) (lf 3293455) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362477615) (lf 1638568) (lf 4362477615) (lf 4362477615)) (lf 1630279) (lf 69825498701903)) (node (node (lf 120407194820755) (lf 3440961) (lf 120407194820755) (lf 120407194820755)) (node (lf 7010591510958326464662) (lf 17047289982) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15906611405) (lf 15772459235)) (node (node (lf 1335331) (lf 3457393) (lf 1335331) (lf 1335331)) (lf 68723839311917) (lf 119311307530437) (lf 909419))) (node (node (node (lf 1417349) (lf 141304358953151) (lf 1417349) (lf 1417349)) (node (lf 129205167055019) (lf 14362402902) (lf 129205167055019) (lf 129205167055019)) (lf 106115557171361) (lf 53332555817045)) (node (node (lf 47832447049751) (lf 3293467) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959873587) (lf 119858847760436) (lf 3959873587) (lf 3959873587)) (lf 972891882211819716) (lf 140202833862871)) (node (node (lf 6241624093) (lf 3342667) (lf 6241624093) (lf 6241624093)) (node (lf 136902151184567) (lf 123159932829786) (lf 136902151184567) (lf 136902151184567)) (lf 14966989007) (lf 811047)) (node (node (lf 15235080355) (lf 3473789) (lf 15235080355) (lf 15235080355)) (lf 139101174472885) (lf 12617996333166656897094) (lf 139654017663182))) (node (node (node (lf 1695879) (lf 141304224751809) (lf 1695879) (lf 1695879)) (node (lf 11611234469) (lf 12080021521) (lf 11611234469) (lf 11611234469)) (lf 5033746499) (lf 105180088500219139439820828)) (node (node (lf 12416376969) (lf 3244331) (lf 12416376969) (lf 12416376969)) (node (lf 31339638579221) (lf 16644489270) (lf 31339638579221) (lf 31339638579221)) (lf 120410282221763) (lf 9371950412022486253726)) (node (node (lf 4228128799) (lf 3539287) (lf 4228128799) (lf 4228128799)) (node (lf 11584834534455804051498) (lf 138554169589866) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 941365585509941392) (lf 131407546245291)) (node (node (lf 125906229502117) (lf 1376261) (lf 125906229502117) (lf 125906229502117)) (lf 35738356211759) (lf 189122443157590) (lf 2023603)))) (node (node (node (node (lf 1335443) (lf 1153058410315055288) (lf 1335443) (lf 1335443)) (node (lf 97318121824393) (lf 1867781) (lf 97318121824393) (lf 97318121824393)) (lf 140200686117047) (lf 16711885001)) (node (node (lf 82814444134824463330082835) (lf 3547567) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702699) (lf 15704342545) (lf 11879702699) (lf 11879702699)) (lf 125907571876035) (lf 9298167940976811344028)) (node (node (lf 50029725442067) (lf 3227961) (lf 50029725442067) (lf 50029725442067)) (node (lf 1499191) (lf 128655746220096) (lf 1499191) (lf 1499191)) (lf 7315497029) (lf 9445746397716005191888)) (node (node (lf 53330676293663) (lf 3408231) (lf 53330676293663) (lf 53330676293663)) (lf 855786745484361882) (lf 14698569923) (lf 130307900350669))) (node (node (node (lf 1122439) (lf 140754468700348) (lf 1122439) (lf 1122439)) (node (lf 58827831894059) (lf 12080701492) (lf 58827831894059) (lf 58827831894059)) (lf 35738356228129) (lf 121510733439131)) (node (node (lf 12147925139) (lf 3195157) (lf 12147925139) (lf 12147925139)) (node (lf 106114751783085) (lf 15033761888) (lf 106114751783085) (lf 106114751783085)) (lf 113812943986883) (lf 52232909938719)) (node (node (lf 981871590655615122) (lf 3457347) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9076653869361651826838) (lf 15302557780) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 5436465223) (lf 15772442787)) (node (node (lf 2886000675) (lf 3424627) (lf 2886000675) (lf 2886000675)) (lf 95507501207548606221221916) (lf 990910679573217476) (lf 1040495))) (node (node (node (lf 1679533) (lf 1153061708850118878) (lf 1679533) (lf 1679533)) (node (lf 1417261) (lf 15033491552) (lf 1417261) (lf 1417261)) (lf 141300197695665) (lf 51133398294605)) (node (node (lf 14429642899) (lf 3178785) (lf 14429642899) (lf 14429642899)) (node (lf 3959840787) (lf 16644472884) (lf 3959840787) (lf 3959840787)) (lf 972891882211819656) (lf 122610245099727)) (node (node (lf 12684861595) (lf 3211601) (lf 12684861595) (lf 12684861595)) (node (lf 106115288703145) (lf 138553095848026) (lf 106115288703145) (lf 106115288703145)) (lf 16040714443) (lf 6644359207)) (node (node (lf 1351717) (lf 3383707) (lf 1351717) (lf 1351717)) (lf 139100905971869) (lf 12617996332616565440534) (lf 909421))) (node (node (node (lf 927837191354318982) (lf 1157564759124410560) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12685025453) (lf 12482723857) (lf 12685025453) (lf 12685025453)) (lf 97322144410151951708749891) (lf 139103322218715)) (node (node (lf 14563942549) (lf 3440941) (lf 14563942549) (lf 14563942549)) (node (lf 33538930286613) (lf 13423296570) (lf 33538930286613) (lf 33538930286613)) (lf 129206509461699) (lf 53332689952801)) (node (node (lf 6375596059) (lf 3359067) (lf 6375596059) (lf 6375596059)) (node (lf 11584834533905444192282) (lf 139654889193596) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 5839167571) (lf 129207851638955)) (node (node (lf 8412526040113556504708) (lf 12214255621) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823350956063) (lf 14564384981) (lf 135255098540210)))) (node (node (node (node (lf 1089541) (lf 208915598770268) (lf 1089541) (lf 1089541)) (node (lf 828759099802173604) (lf 2031621) (lf 828759099802173604) (lf 828759099802173604)) (lf 105015911309471) (lf 51133398278171)) (node (node (lf 14161191059) (lf 3244301) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 16912449553) (lf 11745452199) (lf 11745452199)) (lf 117111747322053) (lf 1826911)) (node (node (lf 10404224882845128286226) (lf 3506491) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 93694038668630720082395158) (lf 14228717652) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 13758980293) (lf 9445746397715736690848)) (node (node (lf 12953329823) (lf 3391851) (lf 12953329823) (lf 12953329823)) (lf 33539064504365) (lf 48933972369429) (lf 139104127590605))) (node (node (node (lf 13490266249) (lf 210015244632158) (lf 13490266249) (lf 13490266249)) (node (lf 10994736881380318609451) (lf 12483354682) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 11806208975238511067168) (lf 122610245001371)) (node (node (lf 117110136283283) (lf 3162391) (lf 117110136283283) (lf 117110136283283)) (node (lf 864788446912544912) (lf 16912810108) (lf 864788446912544912) (lf 864788446912544912)) (lf 927851487757353094) (lf 69825364418591)) (node (node (lf 1946378261) (lf 3342661) (lf 1946378261) (lf 1946378261)) (node (lf 171527639580724) (lf 139652204838996) (lf 171527639580724) (lf 171527639580724)) (lf 6375989323) (lf 130307497435301)) (node (node (lf 6644129827) (lf 3252619) (lf 6644129827) (lf 6644129827)) (lf 139101174472891) (lf 990910679573102740) (lf 8523735087))) (node (node (node (lf 647199) (lf 1148553160883421374) (lf 647199) (lf 647199)) (node (lf 7315234859) (lf 2031623) (lf 7315234859) (lf 7315234859)) (lf 9445602264933595545760) (lf 68725718605853)) (node (node (lf 118209782145171) (lf 3391779) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148170899) (lf 105565330604086) (lf 12148170899) (lf 12148170899)) (lf 58829979623499) (lf 140202699612319)) (node (node (lf 14832378013) (lf 3424597) (lf 14832378013) (lf 14832378013)) (node (lf 136901614280873) (lf 16644833376) (lf 136901614280873) (lf 136901614280873)) (lf 8781650092566125297862) (lf 59930565173291)) (node (node (lf 99517145063587) (lf 3506559) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808194401632412) (lf 8191327264458147414166) (lf 663601))) (node (node (node (lf 1187977) (lf 3162371) (lf 1187977) (lf 1187977)) (node (lf 15906349229) (lf 1638417) (lf 15906349229) (lf 15906349229)) (lf 15235326147) (lf 121510733455517)) (node (node (lf 12416458889) (lf 3244337) (lf 12416458889) (lf 12416458889)) (node (lf 11363464594523139899412) (lf 123157785346106) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1053955576194228418) (lf 12986944728738600452128)) (node (node (lf 10805829787) (lf 3277149) (lf 10805829787) (lf 10805829787)) (lf 103916399648939) (lf 6107619411) (lf 1062978719843958954)) (node (node (lf 3154436131) (lf 12885426181) (lf 3154436131) (lf 3154436131)) (lf 69823216705583) (lf 136903762043081) (lf 17114783959))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141303956299961) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100616656707747) (lf 14228168788) (lf 100616656707747) (lf 100616656707747)) (lf 96114251522628260181950494) (lf 15101272277)) (node (node (lf 1543675923) (lf 3260675) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 14362484822) (lf 3154468903) (lf 3154468903)) (lf 15235375299) (lf 123709890928797)) (node (node (lf 972878685320429716) (lf 3522869) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 101716973625493) (lf 139650460008506) (lf 101716973625493) (lf 101716973625493)) (lf 5167996997) (lf 141302345490649)) (node (node (lf 12819095707) (lf 3375457) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 14430150867) (lf 7315742765))) (node (node (node (lf 1220741) (lf 1711436585126035516) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 17046741118) (lf 1400875) (lf 1400875)) (lf 140200551833759) (lf 12765570287955625000986)) (node (node (lf 7748434236364146507923) (lf 3211535) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 12215189558) (lf 16040583343) (lf 16040583343)) (lf 8412634141899923931268) (lf 53332690001999)) (node (node (lf 120407060603027) (lf 3350935) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107957911) (lf 15705112682) (lf 101717107957911) (lf 101717107957911)) (lf 15906513101) (lf 811043)) (node (node (lf 123708011454621) (lf 3309933) (lf 123708011454621) (lf 123708011454621)) (lf 35738221977645) (lf 12544182333624451366932) (lf 1135037413930401964))) (node (node (node (lf 1286289) (lf 1720444884026638398) (lf 1286289) (lf 1286289)) (node (lf 129205167038635) (lf 14227767303) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744825) (lf 990912328639266970)) (node (node (lf 7822230220957683957892) (lf 3195163) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959857203) (lf 13423247412) (lf 3959857203) (lf 3959857203)) (lf 110514274869385) (lf 140202833862875)) (node (node (lf 6241394717) (lf 3195211) (lf 6241394717) (lf 6241394717)) (node (lf 136901614297269) (lf 16644751446) (lf 136901614297269) (lf 136901614297269)) (lf 100949364644900102929465414) (lf 129757741613220)) (node (node (lf 15235063971) (lf 3391869) (lf 15235063971) (lf 15235063971)) (lf 139100906021021) (lf 52232641470535) (lf 8523735087))) (node (node (node (lf 1695889) (lf 141304358969537) (lf 1695889) (lf 1695889)) (node (lf 7315365933) (lf 17046757502) (lf 7315365933) (lf 7315365933)) (lf 4765294659) (lf 68725987057693)) (node (node (lf 12416376981) (lf 3309863) (lf 12416376981) (lf 12416376981)) (node (lf 12550824083) (lf 123157516910646) (lf 12550824083) (lf 12550824083)) (lf 113813212455107) (lf 9371954918371161194654)) (node (node (lf 1302559) (lf 3408215) (lf 1302559) (lf 1302559)) (node (lf 16711622825) (lf 16913301628) (lf 16711622825) (lf 16711622825)) (lf 123709085573325) (lf 13355938164155175485482)) (node (node (lf 99517413531813) (lf 1187845) (lf 99517413531813) (lf 99517413531813)) (lf 35738356244527) (lf 1777753) (lf 203416228479026)))) (node (node (node (node (lf 1204359) (lf 140754200477880) (lf 1204359) (lf 1204359)) (node (lf 819747502366670982) (lf 14630821978) (lf 819747502366670982) (lf 819747502366670982)) (lf 140200686117051) (lf 136904298930377)) (node (node (lf 3422740499) (lf 3416479) (lf 3422740499) (lf 3422740499)) (node (lf 7449468967) (lf 15033573472) (lf 7449468967) (lf 7449468967)) (lf 1459208065340948484) (lf 139103053717661)) (node (node (lf 1269787) (lf 3522871) (lf 1269787) (lf 1269787)) (node (lf 828761849185206420) (lf 119859653066816) (lf 828761849185206420) (lf 828761849185206420)) (lf 6241787981) (lf 141302345474257)) (node (node (lf 14966841503) (lf 3514795) (lf 14966841503) (lf 14966841503)) (lf 855787295844221082) (lf 14698602707) (lf 8389500973))) (node (node (node (lf 188423) (lf 139104127525053) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 1376263) (lf 58827831877675) (lf 58827831877675)) (lf 9371806279240076607646) (lf 122610379350219)) (node (node (lf 10182836931262867980292) (lf 3326223) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362477613) (lf 14228455508) (lf 4362477613) (lf 4362477613)) (lf 5839052867) (lf 69825498701855)) (node (node (lf 120409073901723) (lf 3522881) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653869361651925158) (lf 117661971955796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8707854109071898132676) (lf 15369789635)) (node (node (lf 2617548835) (lf 3482023) (lf 2617548835) (lf 2617548835)) (lf 68723839311901) (lf 119311307530389) (lf 8523735147))) (node (node (node (lf 1679493) (lf 141304358887647) (lf 1679493) (lf 1679493)) (node (lf 129205167022243) (lf 14630469639) (lf 129205167022243) (lf 129205167022243)) (lf 141300197728441) (lf 53332555817037)) (node (node (lf 10256632915856606773254) (lf 3375389) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3691405347) (lf 123157382692916) (lf 3691405347) (lf 3691405347)) (lf 7969930299079227113608) (lf 123710025162911)) (node (node (lf 85837127663781805736280084) (lf 3440973) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12416639145) (lf 15302606938) (lf 12416639145) (lf 12416639145)) (lf 16040730831) (lf 581671)) (node (node (lf 12013887651) (lf 3506557) (lf 12013887651) (lf 12013887651)) (lf 139101174472877) (lf 12617996333166656897046) (lf 139654017663150))) (node (node (node (lf 1433759) (lf 141304224555201) (lf 1433759) (lf 1433759)) (node (lf 12684992683) (lf 12080783412) (lf 12684992683) (lf 12684992683)) (lf 5570617411) (lf 105181121531399715726917660)) (node (node (lf 14563860617) (lf 3260715) (lf 14563860617) (lf 14563860617)) (node (lf 33538661834773) (lf 138550679928886) (lf 33538661834773) (lf 33538661834773)) (lf 129206375243971) (lf 1843297)) (node (node (lf 6375612447) (lf 3211609) (lf 6375612447) (lf 6375612447)) (node (lf 11584834534455804051482) (lf 139653681234026) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1008921229322190992) (lf 130307900334251)) (node (node (lf 6641602578041397330052) (lf 1376389) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356211743) (lf 123709622509781) (lf 1859795)))) (node (node (node (node (lf 1597587) (lf 140754200232120) (lf 1597587) (lf 1597587)) (node (lf 97318121808009) (lf 1867909) (lf 97318121808009) (lf 97318121808009)) (lf 140200686117039) (lf 1794139)) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 15704662122) (lf 11879702695) (lf 11879702695)) (lf 117111747289283) (lf 9298167940976811278492)) (node (node (lf 50031738724379) (lf 3359035) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638441930775) (lf 16644571200) (lf 34638441930775) (lf 34638441930775)) (lf 7315628109) (lf 8302034753247350751392)) (node (node (lf 53330676293661) (lf 3424615) (lf 53330676293661) (lf 53330676293661)) (lf 1548349) (lf 14698569875) (lf 130307900350637))) (node (node (node (lf 1237127) (lf 139104060407996) (lf 1237127) (lf 1237127)) (node (lf 58827831861283) (lf 12214255623) (lf 58827831861283) (lf 58827831861283)) (lf 11806208975238779568176) (lf 121510733373595)) (node (node (lf 14295408787) (lf 3227925) (lf 14295408787) (lf 14295408787)) (node (lf 106114751783081) (lf 1867944) (lf 106114751783081) (lf 106114751783081)) (lf 118210990497987) (lf 69825364451407)) (node (node (lf 981886983818403986) (lf 3178821) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9076653868811560468630) (lf 128657088397396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6376005711) (lf 1053967672365564066)) (node (node (lf 3422871587) (lf 3473779) (lf 3422871587) (lf 3422871587)) (lf 106115557187765) (lf 990910679573217428) (lf 909391))) (node (node (node (lf 918828892453732484) (lf 1153061708850118846) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3288703019) (lf 1867783) (lf 3288703019) (lf 3288703019)) (lf 141300197630113) (lf 68725718605909)) (node (node (lf 12282224791) (lf 3244321) (lf 12282224791) (lf 12282224791)) (node (lf 12282405043) (lf 138550545711156) (lf 12282405043) (lf 12282405043)) (lf 972891882211803272) (lf 140202699612375)) (node (node (lf 14832345243) (lf 3342673) (lf 14832345243) (lf 14832345243)) (node (lf 12953526453) (lf 139652607492186) (lf 12953526453) (lf 12953526453)) (lf 14966972615) (lf 1612349146315407398)) (node (node (lf 29140078338083) (lf 3408255) (lf 29140078338083) (lf 29140078338083)) (lf 7084401006900703232156) (lf 135804653084887) (lf 7449976881))) (node (node (node (lf 270353) (lf 1157564759124213952) (lf 270353) (lf 270353)) (node (lf 15906250925) (lf 12483436602) (lf 15906250925) (lf 15906250925)) (lf 13356277955) (lf 123709890977949)) (node (node (lf 12416360585) (lf 3522861) (lf 12416360585) (lf 12416360585)) (node (lf 11363464596172608782372) (lf 116560715481146) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129207314800843) (lf 53332287299617)) (node (node (lf 4228112407) (lf 3391835) (lf 4228112407) (lf 4228112407)) (lf 105016045559987) (lf 6107603027) (lf 1071986469458690250)) (node (node (lf 8412526040113757855876) (lf 12214902838) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 34638576148527) (lf 123709622509769) (lf 17114800375)))) (node (node (node (node (lf 172037) (lf 208915598770236) (lf 172037) (lf 172037)) (node (lf 792726454291169416) (lf 2031749) (lf 792726454291169416) (lf 792726454291169416)) (lf 140200551866551) (lf 52232909905995)) (node (node (lf 10403111059) (lf 3260685) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 16912621692) (lf 12819226795) (lf 12819226795)) (lf 125907840344261) (lf 53332690034775)) (node (node (lf 10404368998033204142098) (lf 3522875) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11437260579666835947558) (lf 14362935382) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14832738507) (lf 9445746396616225063072)) (node (node (lf 15100813471) (lf 3441003) (lf 15100813471) (lf 15100813471)) (lf 33539064504349) (lf 51132995624981) (lf 139104127590573))) (node (node (node (lf 7379454313395251101828) (lf 210015244632126) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102816082665643) (lf 12885426183) (lf 102816082665643) (lf 102816082665643)) (lf 11806208974138999439392) (lf 120410684874907)) (node (node (lf 12147990677) (lf 3211543) (lf 12147990677) (lf 12147990677)) (node (lf 864788446912512144) (lf 17047027838) (lf 864788446912512144) (lf 864788446912512144)) (lf 963880284776317062) (lf 105784551419033653416149022)) (node (node (lf 4093878299) (lf 3162439) (lf 4093878299) (lf 4093878299)) (node (lf 171528109367350) (lf 119861129461846) (lf 171528109367350) (lf 171528109367350)) (lf 7449731147) (lf 129757741859012)) (node (node (lf 87650737709102135901454371) (lf 3449251) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399665325) (lf 1761367) (lf 8523735147))) (node (node (node (lf 647215) (lf 141304359002361) (lf 647215) (lf 647215)) (node (lf 3288703013) (lf 2031751) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595480224) (lf 53332555767885)) (node (node (lf 118209782210711) (lf 3178789) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550856883) (lf 13423263798) (lf 12550856883) (lf 12550856883)) (lf 58829979639883) (lf 140202699579599)) (node (node (lf 12684861589) (lf 3473749) (lf 12684861589) (lf 12684861589)) (node (lf 16711622837) (lf 138553498501216) (lf 16711622837) (lf 16711622837)) (lf 1712209) (lf 13355938164705535475786)) (node (node (lf 125905424130211) (lf 3539327) (lf 125905424130211) (lf 125905424130211)) (lf 9298010295745849426076) (lf 9076798002144061571222) (lf 1657385143260282928))) (node (node (node (lf 1319057) (lf 3187075) (lf 1319057) (lf 1319057)) (node (lf 8707709976289488486564) (lf 1638545) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13624729795) (lf 139103053766861)) (node (node (lf 14563942537) (lf 3375413) (lf 14563942537) (lf 14563942537)) (node (lf 11363464596172608667668) (lf 15302344762) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1053962173398221003) (lf 12986944728738332016672)) (node (node (lf 10805829783) (lf 3342685) (lf 10805829783) (lf 10805829783)) (lf 103916399648923) (lf 5839151171) (lf 1071985919098699946)) (node (node (lf 3691307043) (lf 12885991488) (lf 3691307043) (lf 3691307043)) (lf 69823216705567) (lf 14564384969) (lf 17114783927))))))
set_option maxRecDepth 524288 in
private def p2460503 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fe43fb880513ea282451282c5062e0cec4f689fd10e221b45088a21190e274c44b88ff05fa0e5c1d089f9140200f4085844b08ae0e34112822303860a741094c45976220725f7c339198d2ec660889c493cf224c19c8a1d13e231143f587fb0ff21fdc40289e713ea28245128a0517de27f44388a110d5217a45d84bef941215d419c80c913c2008c00f8cb90b8617a44f68ccf140228444e9803d10d6225c0858a2112b21c445f785a8988b224c19c8cc71439224e50e8c45196e27c4010801f18ae28246688c8d0ff627d416282fb120a224c4b08c59102d3236668880e98b3179c3068c8c98af1fe4300880c988b287465b89f10192334c6688c45142221c4435886513fa28845128c5707c60fc41f589f513f21fec62c4c4599a232dc4f88cc313fa219c5128cc10d52204c010801f0ff627d416287b51889330e6608cc313ea1fec66888129987334465b89f10042007c16282fb11fe225c4e98cc319ab1aa46674cd3943a28246688cb38ff232ca668c36713d9333e1f88840999b2ffc2e64ccb937e25a265bc35f196e33266608816976f2edc2e64cbd93aa259265bccbd13fa32dc1af887110ce284451286a9199233044098bb186be279c50287b5189e2ec441e4cc9996e32f44fe887114220d7c2f385e9140a279c4094cbd997a32dc65cc35f197228943fb8cc79026330630a8a0099730d7c0648cb91982204c4f38a05189e2564662c89713a630da660c60d0c2628145088c4f1762321a65ec35f0bce330465e8cc3944a1fdc4094cc18bce32fe1af8816997b179c1af8cbd195227d265eccb70b860fc442089d3112e25642e085e70b7e0d7c06489e10046007c40987eb13ce28142f485a914022844325886b13da288401e8bef8cae2834085870b0e26190426a84d708f2154426149e78fda279c00e80c317de0c3465dc279061d32e61f183f1189a27d265bca09196b1fe41af8cb38c02204a658c72d0fe914e629b85388b57008c00f85aa995f0b641db830a915f2614446c061111a22ba656c339101d32ae1d0836e99531fec4094c8f869a323a653c7f10ef132963fd8c3898ef163c63b495b92b627244c44ca38ff2204a650c4770979327e1e18836993b04c41ca4c9b879a20d264cc3511025325e5c28820992b179c6094c9389421cfa613c7ff082a309a5c2cb85120532465c2895c991f1fec4074c8d989e2812645c40918b1322616f841f071d321e3548840990b1fec4064c83907a3206608898698ff0a8c03a4bb19762274a63ec347102131ee2d48a048a7314e441e4c7986b22042480c9c9120131de36185de985f1fe46174c7586c6204a639c7f917c931c6250874298df1efc3ab4c6d893a16d2484c90913aa24a2462c9c1118931ae3fc880c98d321042a2883e914f018408f88a7118f270c4634c6785be0ef41c74c658c12204a631cc5d11fd31862e685431079317e3dd883c98bb225c4e9884098b70f0c1c74c5985be0cc262bc021003e0eac17f88ff1202315c4814c4f8046007c6274c57912e223c44889d31256272c41f84370fae207a62ac7fb068e203a629c1eb0e8131462518056989f15d42d34c4d8ff60b5c1a3833098970e6c4104c498daa13dc3244c478f3e015a612c7fd184916ae33085aa988b0bec47f889713a620f2621c363101d31064e489c6987f1fe42fc8871101930f62f98812987717cc4084c39868e204a61bc7b5107d30d6433880e98670d644074c318b0e1782617c5fd101930b62078b9498571a8c4204c298d3a177a613c2d706820cc2612c5870bde1b342ef4c23912e274c41f4c2189f21922483c895120d307e1e78056983b224c4b04c1b90da204260cc961182f263c4824c159392256a609c35d102530464ea89d2981f1fc41854c0d8dae1792605c6511041245e44b89169813218c4184c078042007c17d4c058942135a601c79310653006304880c97ff25a45fec9bf13b125064de894097f71c8c3f34bf985ae1fec1a3833297ef0f344194bf5919623be4d488ee97e70b1c1d082f697e31c942bf87e6932727544c94bef8fda1fac2db85b9061a058c5f6c52900ad2fae0b186970a3e14b43be4be98fee2194309881097cf0f2402b4bcf8a3e2f3a5f2c5870be6177a5f1c28304712f86234850709c6123c4a289c1126d2f7e3a187410a5612925ebc55917ad2f76127877e97b727145ecc9d513352f5e153807497ab07e40e94bd384920e525e8c5210c8d2f3e2908830979b1fcc1bf8642979708fc1c84bc98e621fd25e3c0cd01962e2a4ccc9af13312f1605485a4978707543a24bc18ffa108c370885c977f0e3c0c78642977b04c43214bbb881a0e3a5dcc61516452ede5d88964976b179c2ed8b789767223c48082f89763225c4ac4baf8b2e165400d4bad8cfe015a5d5c3c717312ea617282e700352e9e3bc877f04fa148402b4ba58bfe17825d1c2a303a5226e4538883808a220c44d4ba190fa001a5cfc73309f21df25cec007008a21f44e08898973727544844b998f361e6402b4b9789ee1b6c3204b9585b20edc1c74b9387f620fa5c8c3ab103d2e3e25a8b8d89e612225c5c1ff04022e2600380611102270c4534b87914e01825c2c89113952e0e23e84790eed2e061a7810a96ff036c2f04b7d83ba0c3a5bdc1eb0e852de659c8b470bd22d725bbc0270132054c099806300ad) (q (ReplayFast.packedGroup 6 0x219c6f64df38bce0d244094df18ad213526f7c0db191537b642b88590ab6063403a4deb8afa2cc26f4c125071d379e24f873e8f470e541c68155174d1e863d080550f4524fe4e0893e9bcb21c44338b33167a378e3da8d109bc30b341fd836e9bbf2e4c41f8ddd87d62b726edc05300a21e926ecc5890cf620d46798be58c8209f40aa8bcf00ad0cd60c5818f17c90cb619a87ed065905164e5898b0cce20840a286fa9baf100c35e88409bab1a3c34680569ba71a2434580568433086426b4dd1889e11141974dcf80a601541eb4dcd831e10aa6e5c5e91a45372620980d70661371e580839b16292f7e5ef8dc580561d0a6e1c3e5063d37064d987e69b7f077c3a04c7f807231fa6dec42710b136ee1b3880e9b730b1c1628ada9b6f161c2f985b69b6b109c37088589b67297c03a4db18fee1ff45a34d81802e00646c044858c86191424284fc9b5f055432348a5938222926d6c47909f934b63f38d2d0b9936ae013802b0b7536a642e8855081e21ea6d3c061019e22ac4d488c29b4b0b1c17b4da3819217426d0c10b021a025c0704d9f90be1fdc42a4c058c1230126cec81d1b3732442d1495d937e25726ccc2df0fe92ebe5d787f49b2f21b44064909887224241904d958eea19226c9c2c519ee0cec6c74d9181b6177a6c7c9cb121a0c82487c931121d3636396873e9b17005c04f8c2a9b1307ac10d40a5814a04ca6c3c2d70fe936161b084589b07027c1c74d8185d21fd268dc7f7101929de040807f07c629dc68d846094ef020403f8a7697fb2ff44da4d7f85b232c24e9c9d513a635f61f88c369af733144e24c05810601f46024d79935e26b26bbc4790e7d35d63fe85da9ae70b743fa4c178b0e176a4b0c961182e0be26b8c3eb107d35be3fe88548b33005400c85989adb0c845e3831e915322a40304d6b99021bea6b1c86319ad26364c7898c9a9b1e0c40e4cff802e04c46154a9f83aa1d0a53dcbdb0ec125963f984f9173e0e2432446ed8ffa177a032c06514e61bb454d87f719fe29fc44bc60911230d4c40940659ad629ec67f8a9b1a9a2a7c0328a870d3a192c03380631ac61c143728589112e179c53f896514de0eac162833b1042272c448890305f202a42dc84a11525225e44b896580fe01f41af860d1abd225e53d8a9f010601fc03e8a6f07560b1419d8821138a272c44b889112ca240c17c80a914fe182426a8105095a03242e94d638dda2a6c3fb8d6319fd35ae3768a9b10ce1fdc67f83651022182453f4d6987422082447c88f138e33da6b3c41f10ad35963fb8d638c1a20326a7ccbd130d35360328cff00ce018c33d86850dc91bb60328cff00ce018c37586710dd930ee3fc8c3a80cb019467f8a9b1a931fe46a44d4793a2241c17b40659a9a353c34e864b00ce018c38286e90c5e2a8c54f8065152f34dc40e406580ce01943c087831526351c54b4d6185b20e3a6afc0c3021935765d888209ab720746accbb11079355e4108d379a6e27126aac6fb1042354e62089889aa30d4c0854d4f99fe019c031867b0d0a1ba26a6ccff0d9a011c02486d70d2e2a6c3fe885f1a91352e16282f69a9317cc4064d3f8ee60e5267fcd3f19fd351e3968d458fa61dda69fca7f1a7e2a6c6a1c7f91a8317f44094d3f9a4e2a6a69ec3f1199e34ee18f8d3993b224364df890c932f26fc4cb4d37912e274c69ac7b5107934ce05485a89a63036c0854d2590be203a67fccff1a4934be00a80170e6d34b64b389c9136533fe67f8a9a9a4b2a6c03e8d2500fe349c0854d2b872e20825dbcbb71a2934a642f880c9a4b019c0318049008e34a4375869b1536217c6924d2995361c14692cd2500fe01f402389eb1a52034c1a980c7021934a603f807d00c628b40708097021a349e1b38a6a9a4b01fc03e8d2515360d7c0864d2580c628b404b80e1153631f63fd8c7c9a4715d42d14d218d3e1be268fc7af107934762cb81329a370d345394d1986a20cca68bc35d101d34562ba85a49a2719d441a4c2b89fa1922606c3eb185524be3fe8c0c912b22544974d118d5220f2687c5750cc2169464888249a1b0b341904d0b868e0b5c1854a7787c60fec22f83bd14ed34261f283209103270c440489b91360182683c26304be10fa682c2c50641340e3b387610a16138a680c35d044933fe30a8a7e99fb0e6421c4cfb8d3a190a5d0c899008921fe43f8ba099f3273c60e85a499ef0eac4104c498b1e312267ac22f046e189c31181170236138426e8b9c90870fac4214945938225121edc4790a3a12a21ecc3db00a20f62194c1c106520c3a679c5890c8533c641089c5112e274c5c94c1f87a2307a677c5270a461cfa676c349065d339e6738ceb8d121e744184ce7988e339a674c1a70d161c62673c83110661a2c60f4ce5979e13ea671c85510b210645eb4ce18a52129266fc5290951337666c879d0f3e266c02b8cdb87a220d266cc83110660f3c4cd4bad8b1e192432085e5013e1a04099499b8d022eb230fc825138a225c4cd89b10ebe187c3f34cd7882a2162669c3610352042a668c3cd061933263f785b8986317d46184cc781821a1c2de4cc3892a1d0a660c27b00ad32e61028220996f081c1994c8d8f021cfa62cc3fb190d2fbe13c805693cf0d7c4074893943a224c4f383391991279e4498339143a03244f08021003e279c5f787ed0ff6) (ReplayFast.packedGroup 6 0x6a4dcca49003526de520801a936b28e400d49b194c6006a4d7ca55003526a652f801a931f299c00d4983948a006a4bdca35003525de52c801a92eb28c400d4971947a006a4b5ca5100352546516801a929f28ac00d406b80d6006a034c069003500ee01d801a807300e400d4035806a006a016c02d0035249e4f0801a80db01b400d4037806e006a022c9270089001e493800691b7249c46d48bb924e22ea030c98300c122264c18888919b260c466489f9352227a445c9a91115221e4d48886929726a44a54885937a22124a3c9bd12e124564de891491c726f447148c1937a230245bc9bd116d24d64e1894691d7270c47548e19386238245ac9c31169248e4e0892291d3270447448bd938222f246ec9bf11b924ce4e48dc0919f272446748b1939222c20dfc9c9037d24c64e489769233272448c48d393aa234a48fc9d512e909a64988268915724c445548f99262247a2a3c98f0a8d02564c7809491ef263c4bd48f5931e25aa23ac9af08e91f9e4dd87e691e726e43f348dd936a1f9a469c9b10fcd23464db87e68a8f25442a34519929e146223ac93508e9233e4998474852723e4149426991ee09a2458c8f304d122b647a8268837f23740df414f919e053a455c8d3029d228e468814e812b22c404a4061915a018244fc8ab00c101164518044913b2274022488b913e0112003c88b000d22264448006910f221c0034885910a001a5eec73517b92f1e0178bc6971700c45c54d8b8b2e362a67fc59719fd338e01d8ce290fb008443e4e078e5a38e2194c2e1065131be3918c6e9bff0d9c7054dfd86ce37f26e4c34b1b91316e16c8c5a99d321bc67440d1805e03420ccc0770331066e03b819a8163007c05842b180f20ac20ecc02103b1033e01780ce840700c410144b3806612ca247c023091d2f860118be08acb01ec2b240af803e02ba6f6c26d1c0d0cd63fc83349b5b21b47064da186b232ba5fdc08117f5360e1aa8d82994300ec6504ce1805633826b1c7ff1ac5337e0158cde898700ec26144bf807612fa260c03b098112f601d84bc807f00d401f4571810615c22b7c0830add15b6041856c818f009c06342bb81020aea15fc081057d0b0604082c097c7095c5f14bd780762f5a108c0390421038601b80e0894b00ac25242bd81020af20fbc02903ed06ae03f81aa841f00e410742138072084a106c039041912a601584a8894f00ac25344ab805612aa0fac02903e907c601481f083e700a40f941ef805207ba6a0c0271c112ff628e8dac87b700ac1ed487d8e4a1c9c00381d910fa270446f4bfb84d60af25f8c72d0f2a1d025d4c1630d362a0e02a83e0933b2fec5fe8846889700f4085444789ee1902051cb3901460d8c4ce88168147028c20484470ff20d8c524840d100a112c6d0803d163926ce4e489b317f5271e27b8776888f2ce46218447167126b601e84d4934313dc2ae44478146111c409899d8c2a2c72051c0a3163911564d789a0842f00f408640a388aa2ce4051836310ce2cd46a082b7057211443e98dff0f9e153c2ac8615102613543f68217071a1db43a040a381462c7244cc7950e8d028e051845596720d8c70540a381462b846f684511c6a2cf422a82b9056e0aac7098a81140a2ce458e8b3510da21c46a18dff1b062cec5998b2f1592344416289d913ae276c4df89c9135e26d44e3899d135a2fc45418b370f061c8c5fd8d4d1c521f7c3af857d0cca22642b0894509c52a0e5248a83140e38e402b8ba90f0220743258651166204a41c783910fe637a63b8864697531cfc3a0849503be2ea46f4801a9c7f0bdc481c9bf120537b66f68b389c6f27244ce4ded963a2cd46a0c867167a21b459d836310e22ccc7098a83140e350c5978d1113ae27244e38d41072e0eec1dc881f00ae1e043c1849f1b1a2cda6a0c3631a86028c5248d411bf220146f64e139c6e2ce43d58e131c7b1fdc42b4e3b893e1d1a71cc7950eee147439f4e379c2638d64338b389c6706241c74e31848e0e32452c8a500c138be13882529c5b1ff436688589c57199c1d988209c53207c40e83b307621994022428f85220a3c18f4e278806389635788409c47052c17c4e218ab215443bb48a1808a260c4504e1f8d6615f42e64e1d82c21c5a70dc783103d38663288b309c2f31044b34e159a3e2ec46a64e138f6a2cf2440c881000d38463288d4c994f329c1c6493b937a24ea707c24d071924e64e189389c1b0ef44194e0b8c2a205a704c09902a6031a703c1c303e9381601e81029bdb360c5248a07007a04246fe822502b2114c0ef80c7002e37b2701c4ad09a938060e581c9071937fe3f8872d0e62094c1c64ded975237b400d4dfd807a18540854dfb8ca220726fcc615102537de01e84d69a8311646a0817f01c137d63518d1e9be7093c1c645dd8fd617726f6c099071d379624a873e9b0707ac6574d4185ce360a5d7c6d710b925a62c787f48147028c3fd8b388ba700f411140a386922ce44078d41165e0d2416f832f150629246458209167237b459e8df3040e0324503886d10e22ebc6f28b3b1666006c4ec89d70f6a1aa4051809f137e272459a8969133a174c658874b166e1e0c3b0822707292ebe1a48c8b01920b7c5248a0710e2379459989d90d5226fc59a89690e5e173c5d78dea9a830d2459c8d411639205643888149bdb))) (q (ReplayFast.packedGroup 6 0x2f3c295864700ce16ea024c25700922af2551c9df112a275c48c89d912060b1c1f583991d6501261b4804915462a1c59e404980922aba453c28b114d318e1a6845a97cb20d44188be50c852dde738867f0d023a2a031cb991065012616383690b1219ec41a883104fa2a1c02480631b6e318c5bb8cfa950f19ec41a883104fa16246d58dd91b5e1e4c3ce805702aa057c32385bb14ef154c5fe40638cf620d4418827d072e0da40238a8700c60f5c6798a77021e321c76c836e9b5f19ec41a883104fa16246d58dd91b5e057c02b8bcf0c8e019e04c80669b5f09f42c4867b1b5616dc2dd86090a56129c02b84791b5d318e13e83971b561fe42f98db70b6a2044054815f0a560ce41eb805705f229dc6314257954a095c55a4ee38f5e2e4a76cc8f913bd095e12b8abe99cb122c54f425799ca3b6412b4ee18cc6197c4414edf8f6a2e4a76ecb87011a220276dc5790af621fa76ccabb15662abc32685771db22aac73cc7f90c0239e276cc7f90d4628bc4f682c70b7e0fac1cc884113b2275c48688dd123224c41b7836d0c46046c08c81bd08e6220430088bf1022034419c83531daf0c845534ed58b0a22125bfc80116fd3b4e2c385f51b213b463518ab29d9f1ca4766c58312653b2e452893699cb339455d4ec98f3e20ca763c1d50e813b163a1873f04f607ba75dc0db066133966a4825691771e4c45d8dd5106122ee3cf872d106609e413787450ef21df424d855519c9095e55b825711762af2742c5e90aea27644ee895d19963a1446e48bb91762dcc45d8b471d762a92761c98d0df122ee72b88bb16c22d2c59e8b5715b217a43268575058e3adc5b787231a5a24cc46984ad1312256459686f90b46157c245861509993afe48d897919ea0db245dce5711762cbc59f8acb0aee0b1c75b8ea9168922ee72b8eb71d762b4c5648acf159a15d42f4864d1d7e27644eb895d199624c42d285a30b9a173c3118627010e119c26e8117091e02bc45d893c9d7f210463383eb1582323c5624ebb9d6e395c75d8ebe9d832b9c6478b109d7f0b1c5988b511d7b15d47544ebb858e3adc72b8eab8afa3aaa75cc7fb1cf93ade3968793106220cc39f85291d6b058c3494ead910e230a660cb230bd22c72545cbff1079283e32685a484af2adc55d8abd04ae2afa477c60d1d2d095e5528ab51d5a2ac42f38257141e2a2c59084a1101a1fa43f587430e7e28d43ce8cc084af0b1c2cd857d1d2e2aac1f58399190e27644eb89df1206237448c889506da0dbc0de81170236205c19c843705f20a0c12b80b1117223bc391823a9d5b395c5588ead15653ace17c836f087204ec0448169023e02c445b88c89d630fec1904eaf869a205a756c2c70b3615f44f68a2f1d5a2aac1f58399190e27644eb89031996237448c85cd0b9e0db41b78471037a046408b811b10fe221c45988c30162033c19d82f89d5b27bc5358e8d1d572ae4754c7230f7e24cc753c9d710793a963df8b449d471d2c2e64ea18b16126c2444e9f8ea2173274ec72316c53a6e1ff83fd11353a661668e669d2f0d9440b4e958ff618341a988109d27046c5ce4e918c1a39e2747c07b00ee1bfa746ce710d1e1a34745cb99183e20ca744c33910213a1e5ac8b430d3e2d3a742c98d0b9a3a0437c4e83891e001c49e4e8188e216942d180ab0a1a39ba73fc87f116602ba73ec615101939ee16389329cf30d944084e778fee216273ac885119139ce1a9880e9ce320c441a83d1173139be24789370e4e21fa736c8c1115139ae170820c9cd3319c733c93313ad39960cc8e6391162362730cacd0d3e2b2a72fc95d12f139764638b869cb715f42e74e579cae39645a686b31681396635186a9167d395e5b08b4b0d3e2d5a72ac2cd063d394e120877a9ca32d743288b529c9f1b7c37080129c9b15342ab84d49c97382424185e09c93093c3d14e478ac6158444d4e45968a1eb43b04e43818a0f2c1864e4196c219445ab4e3985420a940e94e3580e6154c714c77f13aa0942709c5570aa61222704c03b006e17826f6c557098537165ad865116a1343e6e28d0e9bbb0fac1fd8adc9b8b21046338ddc9b831eb43af4067831204ca031c06700c61baa687caf3199e2b6a673c0291b89319e1fd884097f701bc3e94a678ab61f4c531c06f0dd5297e39a86e785b61fd2371c6e700e21b8a52cc06d00d21baa52ac58b14a31ccc3fa4a4d831a0382524c7ad16b52916186831305b607c201fc07d007d29063c18b62947b00640e784fb0efd28e651a86970b69284e015849b142528d62dc81610b6928c616e858d0fe928b606e833094570aec13b826b0ef1288e23c8497141527ee00a82dd13f5284e174803700720cb2505c77713aa1ea24e4c1c3139127ee05e89eb861e0c3413c81f093cb162427c84f10c5e129c2da49e189f212224eac77704e21dfa4e4c26d03dd270e2f48d0e938321bc673401b9416006a4dcca07137126de4ff89b6936b27dc4da49b1944626c24d7ca13135d26a650f89a8931f289c4c749839406260a4bdc9f312f525de50b897692eb27bc4ba497193f625c24b5ca0f12d526fe2048c6680eb27ac03a495193d625424a7c9e9129d00d60128034805b278c0164927803a249a4dec0291bd926ee14a8bfa807f009401f407593ca01d2009c01300e900460088074801f003c03a401b949a) (q (ReplayFast.packedGroup 6 0xa1c0da82591edd225e3fd889695471834163839907d6275c48c836f021e166c30b85890cf62a8c32386430b6e16d419d84790aa602dc5fe8aa712ea1fec7af4f7b86a632ca7bcc0c91df13dde2ba85cc9aa3036c3008d509eeb0d4c3fd8df89ee71ddc41486409ee318343fd88909edf02c445988e910fe3b3c11d4f6d87d621027b5c6a31a693da630688909ecf182478e4f559eaa19027b2c74513921df27b1c5630df13d862cb82e30fe93d6e3298f5a9cc71bec37c816b0332158c7314f5f85c23d7639a87f49eb7045c3134f59819e17527abc9310c593d560c486469ea7066444f88d89ea3082c1974f4f82a616ea711c2c71c45229e16382f906de0db40558175114d3d363c988369c470e7c7114f4b8a2e220a7a4c8eb04753d1e23f855109793ac63c987449d2b089c3bc4dd98746207c12e836c94df0ffc1fe8b8692230b34758404980922a9229fc60b1e390a2e537800f002600444bd4049957e0a2c0248dd9156a29a45178ab30ca23cf46b483ff07f60ff41f589c5154e247c608853f155e3a5455d453f8d4620f42bb86230a7e24427a2cc411ad13d0e39388809c33198470c4dd985160b1c02483a1156a29a44f68a2f156619443518f3d1ad20ffc1fd83fd139627145538903123e30446d282f9107a2aec6ec8e95155d37662bb80ab11ba188c0d98dd89e83161c2dc4f3f81b620041984f3d8ca21a8c6b48f3997622102514c4e5129a011451480069e5f0d4c6a14dd98a7e11cc5c4428b85162afa61dc171011a047a0bdc17b0d4e2e1a4bec60d0b6d0a2e1458ab48cdb19b4445897c85170a2c163804907423cbc5578a6913da376461d884113b2275c4818c41123235a4715881f06de0db4332825d113a22dc4718f389e7700444ba4f3984ba3cdc05882fd0362076279bc00101123cce0ec82fc98770ce43548ab118762aea6ecc9ed14d20b1c1d08dd91e6621044ec89d71206310448c8da51ad20db412c81b10cca3cd6775889c9e671aa45588d4915753cc600889a89e3f3c7c5764dd9858e0e8471589cb138a240c48b8dd89e5f0fec1f58aa71556323c55d4f278bea3c9a796c0a905f93cae04385810b9d3ca63df8b6a9e4f200406d833118620cb417082e30b6a11dc01c4f258e462372791c75d04753c8625087469e3f1a743548b471da720047694f1d894216d2760c581011a173a744c49b0b690a2e55f80491d822ad430b82c7074219846b489cb138a240c48b8c1106de0db441f8841190e0a2c35786ad15763c742f38a69145e2ac444f87f911963a2478c4f1d8cc235a44e28c1110821ab4357883f07420b1c48b836d05160dbc4e5890312ba185c2d58f1514d228bc44f8b871196047c05682fd0b4a06c47854f1b815a0bf26c8c7fb0b1e18046c84f19858e3b9417c8f178156047a78ac57b01561692760c04907f60fac55d8f151d81318635d8c60999b1aec6668c5e9e2b19846b489cb138a273c4ae8ccb131a3c52488c8a512220cfa78ac3eb15560fec55389ed058e3c542f38c849e2b3c5435485750b9e1be42e688d3005e3a0278acc8f1cf22b8a29cc6ad0a713c464528f11170d01260248aa480cf19ec41888350b12019c5f24f13906a20cc3cf899a9e232e8473688809e1f1aa477c404980922ad2786c8a511aa066a024c04915793c2e2bc857b110130a64528b87115222145d08ee11cd90e760e4825084af242c4eb832110820324614404980920e7412b4f0996d23c1e0ea8f058f263c0e3968740873b0e7455f4f018aea2d2a77fcb1b07ca2bc24b0c9611a293bf61b78efb821e190a77bc397021e0dba1cec39d157539b62bc848d0b450a3e190828f1cda0342779c8011b2114e629c86f89de317a468a4bf5823e2fd411d4eed86ca116a773c68119b53b763008c849ce717f426b4cad8ff639ca2a1c5790e5223721cec39d0d522ac43fc8cad14d627bc1ce869d0d522ac42c78be513361a0433f83690a861eac3fc858f0c02177c2ed80d901aa04cc324855108fe13f47048b9918c71cd412287788a8729ac4f7839d0d3a1aa4558858f17ca266c12a867f0d5e185c2a18aab183e20cc13b8edd107e2e4c1f18c63154d3b764f78a6b073a1abc34e86a91562163c5f2899b04aa3bc22a1c3eb1dda20fa1ceca2f13da29a4163839d1dce2aac1f58399108227644eb8ccb12320dbc1b6828b1de60cec19c8efb154e1fec40885e70c022ac42ba88dd0b9a173c0de854308e23b72779c9df112a275c48c89d912060e641f586171b4a3a8c7798eec9dcf27bc53587af1dcd3bbe1f58eed10810e761ce83ff107a275c48c89d9199627bc5358ef71dde3bee19c82c707320cec1b78aa702e21fec40885e70c022ac477cc5750b9d3bde1ce83ff107a277c44a89ef14d63bbc751c399032a10e21cec83d13ae24644ec89031d460e747798da50672205c77ac61515593bce1ce89ef14d60b1c12c8ab706da33741f58aaa9d4720f44ec8ccb058e3bc419c880f102e1fe42f38ab10aea3a8c46e4ef193de29ac30b8eed1ddf2aac66e8ab69ddb27644818ee513ae246416383eb07320dbc1b68da505f202240d8811f11923bae47181d89dd315d446e4ee796ee2ae2772c2c7073e3ace05682f88093012455d4e8b8026003c01c4dd985f204f41b74daf8ec2142c3b34dab8112047a67dc72d0f2e1d12033c3d1183e) (ReplayFast.packedGroup 6 0x4240bf81aa9fdb0eac3808d53104d3fae3f8802b00521d0c50b4fe991a627127f3c5530c8d3f961b389749fc7061c2144fe1897a17927efc18303553ea62f78fa89fbb1e5c3ca80569fb70d7c7ecc0c306193f5e240854b09853f5625784b117113f4e1e983d500ad2fb6419883107a60f545f64bef906620c43a0816317dd3f361e283c71f993f461908fcf921e1f9a7e6cdd500ae14ac4184fcb950e19ec41a8831078a0f1c29580569f9304a43234fc788ee130a7e2c367157d2ece1908bb312153f0e1c7826f07293f0614381b5047138be6b08393053e38ba6c7c3f1058a363c5c84957903e20741d783ad0a1e255a7dfc41f07192a3e5478011001e26ba7dec347065d306617c8c190b4932be1ab8cae9f77219c73c4e4390d238b2146c321051a0c8a628c5b70b72058c6284be79c862f9a7dcc03d09a538a63f88e289f6f004400980369e4717842ab8ca0902b1acc5a141bd8aee189a033cf8700ce20540de8c3713da29a41d082c713b2275c4818c41123235a440f8f9706da0dbc32b86690cd61e043c1888b11422adc7918ab8917b06c412c823a837b27b453486ef186e0e8416389d913ae240c62089191ad2207c7cb836d06de1e340a0888b114219b445c88e50c3a23740de81d9117a0bf240ac3fb07d62a9c5558abb0c26205278bc2fd1e2e0dca7dac1b303b13ece0a0866c9f5b02ac4424fab90e23a427d2c72511b920563fd834d10293e4e2db864b1ad13d262ba80ab0b423e4a786c9c5123e188a76ec8f913a122f608d81170161019e7c38abb157a019c30988bc93df307447948bd8d3a21ac5178a69058e1bbc1b488bd15563eb41f583991f662acc35b86b90d662ac47d58aaf0aee27bc47f8901122e3044469892b06da3e8441f81bd086e2e1c3d782af1e9127be558839907d628bc53482c705f23b940558edd154e27bc486828f064220fc06889df1186225444f8ce9855a10da4f7c3eb125a276421c8fa11e1922f64f78a6b0d3a33a44e08ab680cf184c0338aab07320fac163884113ae24641b789df112a2764486890310d61bbc7d982f908723e9409e808902d22ac40cd8edd11aa2a9c45e80d106413ece19c833b10221fec5534fa580ce2aac1cc83eb058e21044eb891906de0db44ec8903145e0be46d280a9011209647d28aaf0aea21f446e4fa590d61a142db87eb1019019e163836900ce30fc558406790d627bc5358fa51572019c7548fb18aea2aba7d7c5490ad93eae43586851f5631cc07187189f5b19d438c8831106a056c673c27d07ad22be2c486710b6d1afe45786be99b71a2c41a406590e2183c032880d0fd2339c4e0868b19b53e9e30288109f4b39c43458fa69d5702a42d3406790de27bc53580671d1a3aac5594fa187fa1ef441f4c478f3a311a50dc08316a2286c66e40839f421cb43c9802900561d12032cfa500fe020c032871e9f571a147d4c5870b6d3e9e7388063079e374a7d2c07f01061c727d1c033005e17424abc565008a255a78dc2c7073e3c6a7d0cc0307a227027cfc4f10ad93e7630186710b123c727cdcf971f322e84332878d10393e6633383a510413d461708f509f2f0e8c7cac78f103d3e1e7c38aa49f27033c2e74f918bfe3bca7c7c4790a3a129a7c6cd530df93e2e39881e30e813e2611d836c999318242508cc90e853e1e0248abe9f0b22544c84f81858e3e027c1c72911093e0639188d29eff021c0684f378bea16da796c5890cf616da024c04915693c8e46588f10e5a1d040ea82fd0156167c08f88dd00b630f60de8f229427240c17c4049957601245098aaf0cc235a44e28c11186e0fec5538d350d3a1a8c3548ab31b222ac2509c0491576284c79e8c37156616244f68a6907420b1c4ec89d71206310448c8d691c56207c1b7836d1bb2192c33287810f06043c113889d1116228455c8ab711c6232c478872d0ef233cc3238555187a3cdc08f4c3d82ce016c375823b1b6e06c47964a1395760fac55583fb154e0d343fd804914261aa461e8ab094270fac55583fb154e0d343fd83a1142634dc6b44a1387f62a9c1f183690ca22acc2c48d3513ae310440f878315722adc39687f505c60b845098ec4970b2e146b44f7d970a0be27b7c5870b12395a7afc4a10b713cbe2bf85cc9e3317cc6514eef9ad2354c37c4e478ca235a2453c07b1c8d225e1b284718c1a204a024cabb058e012455e8a69145e21b455583eb0732225c55784710d3a1a8c35686a915662ac43fc858f0c0236442ef8aa701920cec12b8321120224644878ee5114e277c41f447190da2aac1cc83eb145e27b453482c7108227644eb891912620db41138471156615dc32688dd0c4633d439084d915721df4551c793156d11c655583eb10820b1c1cc89d712320db41b789d9145e27b430b847115622a8c300833906762a9c6c880db1e5e1b6401f8109021605640d54aa3858e0e641f5884113ae24641b689df112a27644818da51d46096477744719996240c1cc82c70bd215d42e68ec11df223742388171037a220444288bf1192033c19d8f18912f2aec55e8369112e1a7435186a915662ac42c4867b0be631cc32185b7030a027c0608132912f166c0248abb157a21b455583eb145e27b442089d913ae240c5518ab31ebe2a9c44b8aac9ebf0b1c1cc83eb12320dbc08d811706da0cec69e8da505f2)))) (q (q (ReplayFast.packedGroup 6 0x1ddc2ac8488a1231fec1a8880ea11f0f0c846c2d9071940b68168332a117093c3be5083861e0c2c0af9082a1130b641859087877e0f0402b508585b61cc4187830b0e821d0c0af852b210709f402b4ba38e6a1dac13d8ba30f4542063f48778874b2074410878d074a2e8283fc7ed071e0e540b1826f00ad41f647b89dca0f3161c83c507b8e621d1283cc5f30b6926d62cb8595136941de296816300ad3b562c18ed4a0eb0b647ec507382a204d2838c3c5106541be5cc83d5106941b611a876692470e841d8840512462e82835c41910b129ce5398011001e004c4da4285907e31a400e8285170d3f9e2c48fe719e541a62f480ad20c6256c68a494b89ca252c4655067858a0cec18f50658ac6197c8235063832e198c37d4fd789ae3f5c26950618f5a2b4a797c2af11352fb62338f2e801300245f64fcb80123f2a7e6c0091f992f9e0048be69fa700247e94fb780123eda623c009188d3f760048fdc80c700240314e8d80123a325f7c00917dd31460048c5097cb00245f24f1380123c4a793c0091e4d2dde0048b7699b3002466c4e8b80123a2a738c0091ce122ee00488ba9c930024724406b801201aa52cc00914b101a60048068806f002401b406d801201b201cc009007138260048e088077002401d4e4b8012392a6eac0091ba9374e0048dd28f4700243d14cdd801233724e0c0091381307e0048c1e933700244cd40578012015a5d3c009174d2e660048b98975700245d5505f82c6055c1c8505d8a56129a82dc6b31079416624e90578c1616d282ac51d09f540161379004a0a709d415e505182aa04ca826c26d04a125464a8886d13512546828800920a60f340358951193620cc82682770a5a0aec02b87a502c207ac1895053879a20d400483cd20a225448298063007200d44198c470a5a1e9413d821b12e9414e1e6905320a2118a829c3cd02ba20d2828c3591351413e0ab81349b130d546c4504d8f2625da825c30d06220d740f850498d7a0fd442250478d521be2822c8611061209e1d58826a08717442a085cea0830d24196502d80560cc25c2cb8517e5408e3598d1ea03715f434f85cc9ff31aec62f4ff7841a0a948204fd18afa3f427f5c2ab086d3f9625c84d09fa31acc2e74f418f561de250bc60f102d00260048a169d63181443288109bdf0fd444d4a1f8d6621020b7c57d0d3e173a027c6611a45013632080298ab61dda012c7c90db6217200ec16d02de2102006c2990579002e1a58dee80130034004800b143e00a400e87fb004a203c4368ff712e90096006800900160092015c2a3041900a6026802b009e00a43a387430e5a1e9a651cc41125506de0db81af05ed30963968eb0944f0b442bd893293e7021c5ce402787860c4200ec01d13e63fac0138029143e0d7c1874a078cae2082501c5770cae16924ffc421071927de1d382f713d3097c21b401d803a0034005800913d2009481649e99406287a4f1c6611ad125ae2fa8f409213198467b428f87ca3f4203ac24d0729012e39088dc803b00340058009003a18044d4401d99460074006800b00123fe4012c9a9001a002c0048fe4803b013402582eb1946410c1f0801d144e0024006800b2036006c3fe86cd004a0a3c65189ff13ee3fac026800d001600241f183e512e20e3403a885c804b17ec0138025033e0364082428f93ee0b1465189ff06760024005800d208626c41d5901b003617ec484801d144e1b3414780c901d6364c325871910ca26a2147c7fd075617ec0138025001a002c0048105184a31dc0c98a0712d610e432b888f1255007665189ff0012002c006904313620eac80d801b0bf627dc162833b13d2278c013802507e2007419080c9020a064c21c892d1252240c60882f9107e31a48118087051d00761d589e913c60074485890d1882240449689d9172233dc17b90370872210441f8c6904ca145c0a3828502de226a821c009001a002c821886b1351410e004800d0016406c00d90430ff226a2821c009001a002c80d801b0bf620344d45041853a1de281fc24d0efd40f6153842ca07709342108394a073184c68dc8651a353ce632b86b31e7233da80dc00d0016002480d85bf0c263f948165037875610da81ac253072540ce1f68201063d40c6162833b07de03341904eb387523aca67ec33b07ca33f203ac2a100ea1f24129502f8f5e20fa816c027004a0024084810d205705fc070502990d62032813c821072e4072651ca1f1406287c1b28009004e0094084810d033a328c07050259efa207a3e1c7c31149408e201832102f22102810c08902393e561d88f94a03f16242dd501d8d46210431383e3021e0e3a80dc00d001600244d44a038c2a280a80cc6691039405e30988711d2d40561b18cb2a02711a427150118fd62152807c7f7101d248606685ce876b222c49083b49d470fa47514ce390c6338a806c86110a9143e286850f1a45050e8058439028e050c68a500b829a052468a50098bfe177a803c7ab108940161be82509f5f06a438c871b0c223eba801c7ed081e21a4800c6c710b13ffe104841106593b2e765848e9ffb0fc418f4ffb831e06241c84909804e00940868109032603244844c7990e231e27fcc04b004e0094086810901b206aa7fbc04d004a00a41108225052e0af27fac36710213fce30988129fe3184c4064fef821a) (q (ReplayFast.packedGroup 6 0x2a1e0238a8699b3011c66c4e71808e39c245dc047117539260238e488023011c008400f808e003a009c0470025393e0238e4e9bab011c6ea4dd3808e374a3d1c0470f4533760238cdc9383011c4e04c1f808e307a4cdc04713352f5e0238bd680af011c02b4ba7808e2e9a5ccc04717312eae0238baaa3bf099c1da504f830e413a8eec5790af62e2a706c8631c1934c61a78d30a3b7011c33e867900ad4766061815b02ba3f643f985b697cf030c5f34111913a04444544ebb869e3aea8ebc72f0e6226a2798c04700263cc26d9c0470db61b746d951d3808e474c37086df001d475634e869f1b6221628e9c0470dc21b7c0088e4f1351474642b908b066d473e0238dd50f4d47363f7852b0a5a16ea8e5c04703d6314c3a1852b210547263f487eb2345421e023908697cf011c7ec830f17ce09e48e3c16307b9471613e827b0625470e0238b990ef147062ff85daa37f011c2ca8057133613b43204f3b808e004c79d51bd8aaa46ee2c78649125e19048dcc157229946de210838d05422172719c18f1c6546d602386830d0e015a8d9c6790c8d46c61f88844a35f1df43bb82a104a146ae3bb91ab0ef546b645a88bea3571cd48d4c29f04a1469e023867f0d023f4c031506f808e41bc41851a582c20c325bbc04710da2dda8d1c04709423c7439f8743146a14b413d8056a3431cfc3a384d70e6200f40f7519f8aa211fc27d519d803213d4129519b808e13c402b86770246190a8ccc0dd066d465e0ef8e38a32b1c6438d85f70ad945360c2914ca3271e0c56951918cae20728c7c129072546361238778a31712e42ed5189807a42628c3c39b140d46161d682af086d460e0d4871ca04318ac31181752041460620c8417051545fe0c7871aa2fb062c053517b86ce085a8bcc9d7172545de1fd82cd064945d640e8bb1199d45ce36e828aa2e335c45d890b6a2df17e42ed516d87f645ae49989d7108d45a6042887ea2cf06ec11d5165808e13e427881290262015c5d1806aa2c742dc8b0cbb11ed9457e1a6832ea2bb2b0c1668ac0a2b7147c27e4d218bd234828acc33b1a11455e2ba91559fd220728a9c33b154d4546324864102ae04ca8a7c0510d35453604f8132a23f011c42c911f10a93ede023800f1f6d386670c8b330cae2d328a5c0d5018e0432264c4c7099214ba8a4d1450c9219040ab91478a4a1a6a8a2c5490a3615ba8a1c3db0c9219040ab85290d3545060c98dfca27f0824197513d8356056401e8108a277057c1f0513986a20e540e4820ca26f15d42f48d2d0fce12c4257890f1ad944d6212912ea2671b7c898c7c910a944be3e58856a25b0a9c3e8512b808e0044009800f136144a626184a989a6135429184a8a24f0a64111511f83162f5a84ec48b09a5424e01e8224a1170a945494fd581be177a549c04715253a0670c881c9c971f8474049238756248a033c83b00cd0126175804889cf1ccc2734a2d8fd2392a3e7c2e314591f36023815300ad1a563e680730f9d1a4634880530d29398e7478e6292470ecc4914f5380663f52033c2eb00cd012641d804889cf139c8494d8f8676363a511c0771ea511f623e8a22947b1fc451e4f278b0e3c9a71ac55b1c69392e3f78e4a945b2004516504d8e6a422a758c7f71d613ffe1a48ffe9f7f0b7c7df4fc58fee3f1261ec25d18793a863978ea0873b0a741ce47398e724272802c1cf20093a2e0e1904c98ff134c2a584d6980b011c008800f002626da54dc04718fd2a4e0088e8a94ff2cec5ba8f0f169101f688f85a2808f2a6c03e8a7f1526301430a8046a24b0d4c6fc5123877a20d2890c1d5223f122c3a3511d81ba40b288dc6611b9544661af8d42a22f1fec1a38df8a22b0eac6a5c33b1a95444e17287f4a2231aa468f510f8ffe0b7c20f832ea21b0b5c40080db068a0cca885c017026544263da90bd1a21441e2ff84d694d70d7c185407d953601f4535510581923c3a680c7511a2102061d0902480fb2a4c040807d1a01317e3568c5ea207030c880c35b061d351e1d58d469a0307ac68050ff8742207a87ec3f120cd43ee3fb88671d2143e61b38812a1ef0d9440750f5838607c2879c60b0b6d43c61278778925f163c49750ef840e0cba876c015018d34361f28d0ca1d70d6c30580c3042d43a6207885686470b1419150e791fe0bda872cd5d107d438e330881ca1c31aa42ba86610b9a385c40e50df8a2e144438050dd8c2a304a7dec2d71f79436e2c78d989e1f17a478750d993b2332c77c50d78ca2311486ac6a3199d434e2c987f4a1a3084c10d50cf87560b1417c4d9990023662511c49b144543367ca889aa1970ebc693c66b104101fe1af8812808f349c03f807d008e04340858097018d3cbe1568f2e9cd70cc4735832ca193188c40e84d90f021dda66bc7ff19ad431e5fc842ca18b16543fa50c38f7a4306200883e98c332f46088c60977b165c5de50bf83ca0c4285ec9d913ae257462085a321772074646c48b191942e66488a02a16f0e6c40f50b589f21902859c7d30ef142c624184bc8faf1f5c21d50af8906130a856c261086d42ae0988392a1531fc43f48349066136763c18d9ca14f328c21c50a58cc23532851c1310c8d42866208d4ca13f11f4253509d88fa417284dc57d1cce287a84cc10d0216025c0705097818616da84ac4d51f8e135a849c7950932) (ReplayFast.packedGroup 6 0x1df29a1cb450d522d6a985c18f26154c4e3f8873526252f5e36b92a517ae35ba952c6d725494c1e16c9306a6834adc12387790efa13dc3e9533f80da1f4a99ec77d070e192299dc78315d54ce64cd83c51e254cde31787770ab61f4a99acd1115f14cce5818d6915a94c262ca9308a6631fd452f82dd00d14cbe3ff8d86a613005c27c930899bb21b466e532d8cee015a976d32b25da2072995cd69265335345695327868a0c2a992cb3916062dac5a38ad50aea348c39182c713dd4c8e0b0816306214c3e038930ea6430d0c96d4cdb8792336a98fc2a710a94a8616b92a0a63b074c035531b95ee2cf40338ac8a633218c66e518390d2460a98bc34525b54c561d0839b15894c4e0538068a6232bfc6258b12a61f01cc217530d85c20b8c0365309a6121922985c071030e2ff4324530982ae061c0995307a10e0c42223c597088e003a982c18700d2165c3215303977a4b743205301801e154c851c59721454b065818b6b16e24b0456a52fda5fa2afa977c57525dd4bfe41086611c362cda97ecaa500ce2aa297dc2c724954be630085da8ae315c42ae52f78a3a11e425252f596062dac56a82c70f06492a979cb0315aa0b1c1b752f1960a2dd40338ad6a5df1e0c5a252ed8f062c02975c78316dd4ba6163839906dd4b9e3918e67205d4b969718ac700ce2bd2971cf87160d4b868178b14a5bf01cc21452dd97fa11e403652db85ae0c3a96cc35b06194b5e4eb8840a5ab00dc81652d395da0cec58b4cd185ae3342968c6db0c824b3e2ca859700d94abe04c92aea5072de459c8b71168e15d494152cd813e4abc08652cb8b2a165c03552c99482207a963c05300aa0f72962cb1325870eac56852c18f0643fa95fca4116cd4af617282a3257709240e952b98842108c00852b7854e0a7c3bc52b5831e061c32252b3884e109400852b19f0e2bfa957c15302654ab67c38b04a5570b1c65552a98212042c0ac80c6a54f1c8c59b52158ffe105490a52a58b1e35d2951cc1f106d4a861e4929f86820c2a94ecaf90aea2bda943d28716694a6e36d8644a5330d5c7ec51f986ba47e294bc35d06154a565ba8b490d522d7a944d28916854a4e5b08b3d0bd22d2a948cb4b16c2446c59e528396d62ce49418b5ca51f2d1c3548b5ca51b0ae413f528b906e20c41de8878a5131aa45ac52878cc22d62942c35b06154a0e3308d9ca5032e4440e8b0b0cc22c4293fc3c700ad49f6094815f072549ee5c5831ea4f314b43bb5277a10e463a93ac18b030a0e52939c2a3085949c60c2809f01c149be029805507bd42d62ca90b4a4db0fdc1fc8b8699b707ac1aa8312938321bc66d89c0a4d71fbc2f085df0aae42c291ac0112469009e16c8026a4d316247f38bfd0c8d499e33d85891e2620c43c98c4702aa057c7f3864717fa16ea932cd230b4615dc59f52638922134428d8488a4c3015c1e485e2a4bf148c2b6525d80de01c43e8525b8a520f2292cc7f1061d495e0ef8bde880f24942035255818625aa749c1171d25494e37086df1525494621386d310b9493e0c482df072a38cc1378252a49b00e419b524b874243fc924cedd06dd491e1708068a48b036c2fd85dd1c5a35bc2138bd6915b240c4564c099812490e41a83d1188d490606d834b0659462e2f8918aa47f036c769834f1c9e48ee104832ca01b1b44806421b856e086a918d2310dc248ea91ec0130976484291dd2310dbe003a91cc3ab087148de204838ea46b003c009898ea467156c0c782a7002148c606e85930bc948be471889ca45b13e48d7522b8026003c008801a8fbb1f7421f522998960dbc913c64b1df54896111822104e60af2911c7c910b9488616b8343227d487e02b84a30b69487602981590ada1c5a90dcc411bf5486630391b50b6d485e0f2830ea42b21ec42a521383da420c3a252119c9e16442f2520f89721772906c41f10b9466e364919a9907320c37e520b85ba0b6c4c74eed90da3bb4296827700ae417c14a82ba8f8b0d8c22d845d0572057402b47c38f8a1f0a2f1c0bf061917762ee85e2a413195c31543c987960f2402b4f4b9b6e41e40af852b00ad1d4e3a9864293e7162467987538c8204a42788056850b0fc43a9872513e509861d5892d1396276481b8439172233dc1308285028e3d2a6b6c90d11ba1c946b6439d8fde1dfc4ea839ca40f1fe42f98c169c630f14718520590c238b2901c6091931480641988310d1a3f4a4f9c3ab06760b1441f89d913ae277c481890d1882225418f832119ee2e444fb82f9036e052c28b89f2a3ff067c21380d7032147f61e687ed061620cc64d827b0a5a1e928fdc1df0e853a364368e8ca3f3077418551f78fd611c2125c24b002147d6372885ca3e7246c1b651f18726061c09a51ef87760ee402b51ed906e47ae1e391e9878a015a8f3c83510620f1c623489b89ba226a5fdc07117f547963f78bdd0ef22eac13e85210f51478e1e28dd4a15b077c63849e984ce42b2131c26313d1478642b88590542156c0074ba3870e46a2023c047174541de0239076a0ff011c83f5083808e420a844c04721114216023908499c7011c6714009808e00227e5c0471f953f360238fcc9fa7011c7e94c47808e311a50dc04714353f760238fdc80c7011c0314e8d808e3a32041c04701052fbe0238bee98a3011c6284be5808e2f92789c0471e25))) (q (q (ReplayFast.packedGroup 6 0x2752a45caf518962c22a44c129265a516c0ad871aa90f13c4826548582c2015aa1ac9b90cc226ba8bec2e7286a45f40075483a4ee13c43be527785b249dc02b54818fde18cc9a2547f8b1e04c4173943518920e54a3ec6d9049a003a724c73505ca3922a3dd04d1be613c48f7516785ce50d22a0c3f30a810dc61b8916706dd27ce8ed89f280172004005547985b2421c87a547780ee01e421e4f3b801e3cea93fd0f51c6249faa3acfd3106d43d61c7838d025243d24f0c73313c143d612380569bdf266c3a94d278766349a2e3c26d21e915068658dee88df15042e3846f096551ce25b803aa4270154909547189e24a8aa37d46f03da266c7a6546f84f21e4c39681e51fa613c48d7546d933620daa35c0710d921212a34c45513b5519e33586691741519632481571fb92f0e4808c4121fe2fcc3c08bc2a8c749844db54018b1e5002a1dc589018a50ea7a0c91b13b20db441f82271e8151861d082c706d94ebe2c48671275d517e08792f2a8bb0e84678545b8ea619143f98771072551661dc945784e20e32a2ac9d718822caca29cb0917222b1a91bc2df246d4fb69f68b72a8a3476c679544da89a2caaa27c12907c1385e70b8cf6a89b2c743308b22a85750ac96853e18e5a09e49a093e11e994ce699c8830a8970f144cd5343883a106c0084c5d982231748179342a8930b941ca82a9025e0042855c2e72155511e64f81ed133551162ca9440a8874adc3e9544189f212243bb8559279150fe826824f03a613dc3bc82a50fa550f6622883ea877476c2dd542985b204c4a148bbca86f50dc3af54398b2a190c320812909da015aa1bc64b09b21902a1ac131177a3f0c1c7864923b64cb40b1851f0d352e3e5c7806ca8670d5c9304f31801e3cc2707d2b71c1d4cb6339932ca8633d1c2f24fe180263edc7f0542f9f86476aa16c27923b550ae279806ca29f01548a754298c92147c84394279ac20e4c14f8252a84b2214476542384f20f82a10c58f0c9204c4121823f007612eca0e541f8e5e1cc401b541d8b2a004c0978648a8372c5c1d58ad4a8331fe42f254179bba3bfa9e9cfd327a550565b98b0327722c5aa09c7f30c6a3f0aa08c06b0fa1503e84382d914d550363fc916ea8172b4c67b8b14a7ff09d415453efa60e0b6413693eea7c34d14123863709ee4ffc7e193e10721502601d80370bb94b7632493ff1f860b9c96e540784de1df2a02d1ef0721500e4eb8d3499b321b466c4bcb878a2f2a993c2d7264d50064008d86a7ff0b941218394a7fb183484b53fba5fe386c5ad4fbd8ff63ef29fcc6c50d92004a9fbc2d90fe94fd6573866115c14f469e88b5a852b0e3414a845aa7d320f43df93e8a6c741449b153f3967215d45a353f18cc245829aad355107947a641b849723d14fbe843838c856b0ee411f82b4a7db2bb41f88b16a7d7262c37d53e9962a333c57553e78b2a3d54026938100254f961c4877ca7c7413431e92989be70b946f953e185ce0df49efc06b21654f761c0877ca5330b9494c53db8c82190c28e812900ad4f6657583f116294f5e12181d294f71e0c53d8e1a9f073e0c45453d58756386a94cc24f0729040616c83b7253103d607a8101242d4f4e18880fb06154f463308b36a79f04bc3648644a79b4b2c12952bba57600429e5d04d00da4f263bb93810fa5298e0398a62a78f038c22c53c580ce2b429e1cd3906494f062c4936724d22ff403892aea77f4e040268d44a5b70b5c1a392db0fea071c4f553bd8f9600429ddccc1163d4e269c48b48a0031fdc4329000a2c3458462545c58aea17142d153b998962ec46b853b78f6a35c29dac821262a2b0c67b8af2a7274c549c98ac2a7670b744d44dc7904220743c18dc6a763163c3618640a75f181c84b535590821efc9aa53ad95263edc19653ab9602019c56953a9813e00da77fceff160d4e9e5828afd0cc22bda9b4c18d26d14a3e9478b72a74b2c1c5ba8b1b25d642da9d1cb170f0642da9b4c1850c893c067808b3ca63b1b2498e8644a66b4da46b8933515f94c760be871a809b13dc02642b5856a09fa125c24b2639410601b8039208100a627b80289c470b5c1a1830a8cdb388c33653658b1e01c49b286d90c854e865338640a73f13dc3628640a63b1de4845931d0fa54e7632186470db62ff29cdc36d02e6047a9ccc7f30fd60cdc549939100714e5e1b9836f051208ea9cacaf9271235a29c9c3ab15e54e463f987eb04160cda9c7c2cd1a594e363f98e3925954e2e7478a8ca7132d043308b2ea7074e0c5705387859a2bb29c2c0cb1ea5025e04b8036a7070f9458553818eee0a843be537f95fe2e4c574537d801e00444bb536580de1f4c9b2537b8f9609043bc524785c6491a9bcc209069e0cba9bac85d26ea19029bbc1e706154dd62aa8bfca6e71b243628010a6e32bcc1f88adaa6df0e841b9536d8e6a092c3bc5365824604b49b28056a6d7034c01b536996362c346888b10a6cf19049ac8646a6cb318c0345363a55e0c428aecdb922b94d861a2832ea6bf2d145ad9355190d4d761fd8ae0a6b749a4796935983124aba815c4af0b9927ee08689fb205604229abcaff07d62c4a253cf8f094e14a4320535596020fac58a5353801e04ca9a8c67119bd4d3e34e8648a69b0d64186534b8d8a15729a4c2df268f1fec3fa503588360b7c81a5345848e) (ReplayFast.packedGroup 6 0x1922ac2d58506be0d9c9e254d396ea2d2494a94d2ab0b561cac28b66ab0f1fe440985fd1649561657f8e639cc62da2ac1c8dd04c156064869158aaff284c130557d8aea55ee7b68e7b13ad55e613c8056aaef204c2f38bc4aaeb2afc4888aa6978b0b0c3f28bc5061955ce7a985ccaae32b2c56b8ac50d5245821e5c3cb02c253a2ab7cb3b15ee2cf46788ae0aa6b005c2cb95350c9155b633f899b1fa609ec419531d82aa056c24286450a921c6a773cf132a863f4a68ecd130cea3b9c60f8bcf0a4e4c7468e556b88c64c3c0c08a9aaad32bd458f949b29a527be4f785a2aacf21ac33a8d1310623f4c2908527263a541a8fec86d06b247f44f35565801e25daab1c9c5104955863fc858f0c823d1c97c53c595fe4f145b450d18f6a2dd24dec7b516d109064de824113764342a0ccf472831557e29687a88dcf1cc437351c583da49648e28744985701a4036806b185555763fb8e7710aa4b7c89644cf807601b4267555b8f6a1eb45b7555988b221daaabc5890ce2555630285b4a5ab079496a54fb8c024d7aa22c35f1fe535ce3968745288a07b40f291af09ee53ec9658d7300d553ee3e994faaaa7025c4f5519b80a60154278867323363472aa3d2b7085553de00794f69cc7551c2188a15166a2d64943928916861ed42f48d1113b2275c4ee8ccb188226347878f971f32398a4fdc0c306be18344fd55518ff217cc9af554f8ff64b6aaa6c6131909552e0e08038aa8f4a1c589928922c13ec67d88ab0a6bf163caa385dea5b70d1c52f82d725b61fd48168733012d4cd69af87bf26694d769ae8af6aa931fe42fc858f18ee551e2ed8f4723713a967528b4aaa8b2cdc3df8b3c84e709cc13c845eaa4b1ff46b7952510b1550e3ce867f1061539e92e94e6aa4b46f489653b1a76254948dcc64123721922aa0c1e904fd52a616387e711a223e422a92e91b82043ca54553f962e0f8c1f2885d0ffe2bb25d9c0cb01562ecaa9ec91b06dd54be5fa952f2a623cc40d584f70c920d3c06992af1c0954ee928938711b918ce3f7863324f2282aa7cc41708323cc28abc66122ad4926166839b216e0f9492452518ffe485492894f910b93ba67748b46aa731e7c0f18744aa6f4abc32455358aaa13f2990c1eb26414146430867517ea4974a9b87eb0b2e344c42c90512a6a44b2a9bc67510c22f92a9ac5550c8950462cb8595259e5042a99c15103554b7e03892deaa631ffc212885caa5f1ffc213885c826701c400b84f302661922a96cf4d0c8609e4976c15500ad2fd633a886120222f92141c43708720a0c0b48bf4a44f266c41681e71c4532ae1638c4112324bb49138caaaa5715642aa848900d954a64348cd6aa4f077c0e9506b90d241aaa91cfdd0ed619dca9155258e1a31da4e3c7c9138d466e996919b0c81548e0918644a37b15648de53318e4a123a6c5c09f1b16192428f8642825b1fd499881c500d207bc096914f0c85491e213885910f6491c3f98dc8a48f1cb43fa92472a4342d4a8fd14f28c954761368b9eaa374e54565546589f242d4a32922c99f707a467d551989b237020bdc7250e4e22047a9817b0b9953ee39694faaa2f07940344dc18e4637024eac4f713a948563ff921510b950dea1b881caa2b054468e551389ee282aa88cba704de0f72a87d50d021642642128fb6aa1b06040c5810aaa17190c38b81a5229949e62789278aa130ae422c550780a614b468e550586720ccaa81c42300d2459e2cb9166a6a705f40a89352aa0305541ee54ff89d2015aa7ec51f0c9153ee3bc8e8b0e892ebe3fe8bae9d2b0e6c6208919216e0db43c08e94a9f31094798545f87c6517aa7bc011002625daa7ac7ab241950be318942ea7a34f445b6520d8ffe4832a79cb1d163e2b1c2ba94aa98574d4c0098c2aa9e3109442b54ef8842392403551358ffe44d2a76d315103d4f9e39984f927cd36563f781311b2a42aaa75c7790fe20e52a1dc051287553a63f6830ca9172caca26948aa9cf106436e885a93c316544f054e596924e245868c4b15f1538e36e930492e326c4a1a8971189626daa70c0d5006d537e5888c4b15f92e8e4298ba30c9153767318ef8a9b705ac0cd54d9a6ce407aa6bcb990d0253565d58834a9a715d475354d1a28a15bc2a78776a99f091c85554cd933620a415c845aa9970a740e482129d4f39ec75354c9826201b2879c58921e5531e35491b0a98b13c48f554c3818222ba159c79b13760acc8e1877d0aaa1f4aa60c3eb07320b1c7a04de9825237a493b51a7a34e20daa5fc2d90786327c8d3d2d9017e2e62267c56f099d25fe8d3906e8437079c02b4205840a086a337c04512fe19baa5ec24f03a54ede58c93b7160952ee0ac815b061952e6339856b0e2952de3059096a96b07c40e381c329054f5e17293d6a967000416981b106da0dcc1f4811e919f12bc46754b1849a42aaa57c2e5072552b614f838ea9570b1c46954a989b2191268ec6411a3a1912a53c0a91a29529611f838c951f004c5474d2f9a5e0b9c3fa54a38b1216d2a50c99b0c5e18c4a4fc3c5048e4d143f88392a08320041a490ef0f9e4102a4ecafd058e2b3aa4dcb1f0d522c8a877c2e121dd52665618f6d1589525e8f790f4a4970f8c3c0924aa92b01b427e522d80321ccc91654938ae6190aa48c1db048a09faa47c3610352118aa46c73309f2)) (q (ReplayFast.packedGroup 6 0x29d451d929d15e62c1c5618adb07e25692040c617262a020458589fd14f22c3456e8ac516361ed42ba8ddd1bbe33c44ec89d70cd619a4620891914673e5487f8ba1118a23a4ac54081a62a1cb40408a09150a292c5718acb16961ed41f2833b22e209843c089030cdb1d040ea8d4a81031cb48ae86ef0c2e19b42ba808113e228cc5368ad90f6a35c48b893b9154a27643c0878d0f1e192c33588dd0e8242d45d087250e4e077c8b4897a81034c548ae95850fd602041f587b51dfb35c49dc89d70c96246477e4081a2ba185c377866d0aea1cb498a95850fd6466c3ac8fc5157e2bc477f833b176602043c0873f0e82077c0f4932d00ae46bc32181a525ee35049388e0481030cec98a94ed010249244e589c513a202b446e8917112a1c9c9b2836cab0b561499a8066ab4b0cec130890d11ba0a148335585957e4cd630990f88cdb4c545028a81148e2cf45648ae127061ed4678833b04c245c428b89030f1e19b2655d15d2aba32ac4fc8a7514764a745798b0715862b6c58083f106764cd2655d15d2aba32ac5858b0d15ba2c6c3da8b150aea4df45c94cabaaba4bf40528cab16963a94ac28b4499573e04acf85750c260d9c65588129f032b64830958515a532ae3f5955b1f020fac6558d709f034e945b78f81138932ae65589d6ab3f2cf459b95452b0b1e0c8b8555d814a0dc43fb8865101e2034307900106a22ab2800c8650fee2034307900110aa0a9caae84290e5a548c39f874125ee5612acec367102d4cd67928260814b029499a8b2b278a2af2a80cf75165553ce396959ea66b02943fb92d5ab1a39764b888128507258421b80ab050525c630a8b2a8507047c1568e5c814b029457a828325aa21dc62a80a506e22c744b88b4115ce2ad42ba82cd06ba4cd4407872d1b371fb48e5497186e2029496a828310ee315458e897106be569a4b8c6610fe21cb439787311b3620844b8835f072e02d41864283a5aa029457a8f8710ee4244141533596c24cd45ad937d9366275a98bd2f70e7d4b5605283710fee56a4a79834705ae4b543f7872d26fa46949579317061a07b4a8052d585ae4cbc8e585970b2a4b545ef54f3814a2bd40528b2306e20294ad4959d0fee19849da89cb29e61c8458f8ac70aea0b1c46e54f38cc24ed44e58ccb12ba271498a93bb0c2e5694a7995ad0b2e165400d8bdf03be2ac2ad6c7f52a420b84171801aa9e71d642ba804f1f46122c39f8fdd027216ac48b8661158e53cc1638f150e4a1c9c44380071112232c49e88f1091e010c28693971dde05d408f55a58cc24ed44e58b1f158e15d416395a4ab53029457a82832b3a1fdc052837106be2c8cad387ef0fe21cb49be91a5155a4abc0f59100ab4f4eecad495a72b3e2ac2ad3cb090cc2569c62555ab83d62ab2ad4c661163e371cad3caad139607ac4ae87430916013a141c0a505062bd29fdc7231fd10a0eace80a506e24fec39693bb0c2e2c8c3ac93150cc24ed44e589c513a22574481890d122e2254ad38ae3161a2b2c19d83e51e2a352c77282631caa4ba4a3081ff0505569e33093b513962574027848b0e86075458493b51396240c56393151a962b7a9fdd31522ba2c7c9fd85751396569646e8723164d568e46e8723157156860f28bdeab3f07ac8e58c5317be1fcc3cb9464ab3b029458e559ba5ee56669c095859d161df2052c0a52b0a18541af959790ee205a8d2d1a50c85366e4e28d9b18220b3499a8af0ab0b02949258f87278b21dc6ff524b95fa4e9c57c8b07276a1aa44e28c111eea343a6cdc9cb138a304499a8f011e4a2dba672c35f1bf10296052812d8fee37e41b38aa8814b02943fb9124814b1fdc1b893570c2a204c19c93c52b0a0d7c1b380f701fa2a9409680a50fde15cc6cd8b8519ca0f626cdc66115690f666cd93b4814b2a9409693c5014a565a096cab10bd22ad2052c72d0fea54848ae931507b204b4acc810f014a049c0ab82e9172e00440e287cb0e82492c42e55998c86192432584f7276a130c4e584cd12ba122cacc412daa421cb409687410e861e047ee848b103e048c0b289cb0c962574acccd231561565e8ae8ab915622ad4391878322ad4f168a487ef19de15bc2a793c4ab0b135426b8fc70ab24f1696f885ca6fb01c492e885d030e4c2c3218649229e147c3d384fd0e5e1cfa9b2d18505054d5e5578e9786ce37e21b8cb672b0a3a5c61f95851d2e4d442c78aff142a2a4459a8b1307362da44de9357277245c46b8864b0cd619a43c08a410f061e3c4eb90b5273e466c450891926ca4df432188f10502043c1b853518b1e1fe42fc85df22de219488f4e97ab0a4d4459288710c1e3a5a9a8d585166a2d0c9a8860f16494d462ba8aff16260e6c5488a152b0a185c9a8886516d226f49ab883f22e24ee44ec89d70f1a1e3c33589191116228446588f12b162ba43fd93c4ab1724341668de111ba0db461d8c3d040245da9a8d58b102d1c3e3879350ab2b1fac320864307b649c4307803d1bfa1c4c26b53c590260d441a393c4ab270f6c266847f0aa2130aac8c4ad0abe13329a8c4d709aa11dc9a8558f8fd6466a7d9cdd91f660dba61ac7f7186956361b38abca34b19248a7851f238e469434d5585ab0a562e1b38ab6ab0b56143fb8df91649562617885a4ab0f2374a0cc57516853f863fb858f0bfa3f840c3818b2832) (ReplayFast.packedGroup 6 0x32cc5b48aff1b1f1ed474e915d1bbe276446e94191669347669c800d1a3a363c3fd8c55101e0d444884d1d8cea559c689883104fa34746e7931d07ad363e69c800d1b1e2f943f5880f1bba3b9c1b389109bbb00345f287eb101e20c441a827d0f4a0d941af8dce9b1f003433f86811336363c7898c4704f22fbc3a387e90e5e203430a8ce09b1f003433f8d391b1e0d7c4f3956d102e1fb49e94d8f9b1e457474e92b106ce203c3fc8b3516d21ed457f8ddf2b0e27626c7d2fd1336336413b827b0cfe307c1b194cd2ad6087269cc00d10171fdc1b8c85f101a203c1b38ef4843f0be4a5588fe809f231408f400d809e1fe42c7800d0bf24d4461f88130bbe0ce4064821f068e0d7455f87b51552377c4ec890d2ae9087e0278d91009e163c3fc800d0bf2177c0648371102630fc9a8916f043e1cb4aa487f501420ba40e287430e8213143cb932d2a15087e8ae833906ce2afc97893ab043e1e0c5798ac31b1e2b6a10fc7b51016377c7c0917113b2560499d400d809e5574006835906c6087c488cf871551087e3fc8867043e2032405cddd15ba4b8469c8910898f567c8dc421f8ff235bca928e7722661f2c7f0400d801a0d7caae400daaba013c3fc800d043e202c9af421f98ae013a006d55d0672013c2c787f906e217f440685df0bb6032425c84b710ee46e4acf872d0fea0b0c19380a1281207140e587430e82131c3c087970ed621741f1800d043e2af455494ed1396243476b559f9b162ff427e941f014955de0f58e2308a20892ab7d08503d6089411082b704255576659804e810308dc681404f8102405c02740a58a421cfa027c371014a02041ac804f165637e43f487ed23962af2027c371010202941ac8c35009e4e245a594d32a432b8ca79c7fb1e85534e3da8af91726275c6208d4d103a45a65a287810e5a314c558404f86e2020405293a506b2013c8b487fb224a1ed459194639026179c2ba86611a2242f44ec89d70e42257446e8c411a5655da8b4c04f06e2020405293a506b245a457e91090fd2482e6fc8af4a2d30dc404080a506b24e940278575210a10c43da916913b2275c4ee895d199631044c68f971f3228445298a8d15ce0b344d988dd16b61c843928727164637e43f59521241626bc3358669010a2e72027c081014a0d6461a804f27731fec8928b2ca74b0d64909532b888a4ab60f58e22a5231cb46c3508583ca42127cccf970cc217a435485ab1f325372930c7550649484e58e8df90fd21fb48e58aae809f0dc404080a506b230d42188b0716c22cf49498af10cc20b3487b872d165a37e43f587ed2a42482c4e5895d009e122c909873f0f2a4982905c7ed104220741cb878129d20c2c39f80b503da079424f9462991f07ac8e58743092a482a052c0a50ff6323c8928b2a991f02943fd8c8f1e87449458f4c8f814a1fec8928ac701020dc40528c8f10e2219c3fd912525ca0d3440985e7163a4a4457a8b1d255a1cb47b087b51e86192c85a8bdf03be50d27a1c2c70aea35a485e89cb186e34447fc895d11ba28445298a8d14de3c543928f42a55b1ed459387232ad14a4658382c722f511262248222a2f745ec87b40a58102405c0524a1786c6285a800c60f155902968ae8081014a2c145108a61153a2cec5af8b4915ae2bbc2ba85e920022dd494a90d1255a534c62c8ea906c61c9c4ec8e8516da2cac665864b14fe173406480cd01963d4c30a803d1bfa0a04954819d088d40063fb886718862af2052c37120020294396929115ee2bf457c9109160d4a46800929127122b8c5658b4b0f6a5172948c3712002029439680810c2e45ec9488575221228445468ae7159e28ce3da83fb107e275c48c8c4113b20e84678866b0cd228ca884c5e90aea198488452918c2e28145408b3315922b849ae83a118b21ed4ab789d913ae192c3338c41123243fc7cd8de1118a23a408794932b1545ee7c3872d16c22cf49498ad90cc235a44e5895d2522345424580a90e7e3f740d18b2d1d4b18548bd40a5a2ba3a94052932b16662cf45648b372a8a34441d08bb11c354cae2ba90f70f6a45a44eb8c4113664f4499551699a222e4c57350f796c24bac5b7872322ad40060408efd8fee219c87b4ea595fa2be494e8b0717672c043548ea8814b4e245718acb16963a94a2e408186e202940408bb31b8f2af46cdc61306be366c6094bb381022d24052889116322c1456b8399058e2cec2ba8a6106e22bbc80083e506762ecc5ba93b713b2277c48188dd112a36944fb887c9957184cace4081814a22441b880a5010245a46558af715f24a745838adb1b8e4e945544dc795e60fc43da883f13ae31048658e3713b2265c51d8a7513f2371c58086690f06386c4d987230ec20eb416882cf11422e84478887f1f8212bc6374cab86e20294040916919562c2c5868add16361ed42ba82cd1726275c4d98b15274a2aaa655c371014a02048b48cab274a2afc39693b91dfa165c2ca87b522e21e043a081e512e94ee61668aa69dfb37743da839b1df94e96396835d29e6472c30787ed1825366e3f48d9a9957567c6559365a3361ed46b8917113b21e0499d82cd11ba568c3908c52a3372bc45b793a5059a4fea65fc613197d45a64328c5520010206052808111231fec309889099573c04977955b22e10206aae80a506e24574655808113f2))))) (q (q (q (ReplayFast.packedGroup 6 0x4b32927d35b2125479612791e4a43b01bc9274eed82c24872417c82f1dd945963b89164808f093c02350698cc641a2832c5e920c938be16c8e2ea60b1b24a914b8fa59e2e3a980c05527dd4bf62d993c0a5f3063c98252f38ff24be295dc7ef262546ee17292ba9a43193469051598dae46ea75bc2c522b122ee45d8eb6a5cb181ca6152b18f9653ba835c6d320d549ae163936ea48b4c045de40f585b603d291ed309216947e616d91f8a4631ff491851ff8da647fa908c7fd2421485e3fe923c9e9709f47a552038fd249aa8c5c5872315473e3669244a36714b48e751978e62465a75dc8011d7546762c491b2a33320048cc4a1b90de286a8b7c369282d4466398953897eb1b1c5fa50938cf6528a83bc7ef271933461a08cd0a0e70b6c90b50558ff6480a809c07323393e062839012810721bc0414efb82fa41ca6c3c47920a934e613e9076920b0b1c3308fe91ad104ce1b0909281431be438086ab033101e603b8079087d001e003800d0c2e2d7456a8b1707b602840998904888f02b4331896082672b5419c92d315761ffc01e8d1d0266165c17180d306620ccc21384251536111c3e486812a5d04ce4d487330b2a42d427c8681133619248dc8b99018e04cc9bd93531c0934763ff90ef040e109491246f5832a1bd4ab94bd58d56278e0ca86fa920b0e641638b39168e2d9439687930e821cfc0ea848b092a127c17b8905183a372c3258969aa5a165c4d481df1575131e3db8b86814300345b28617001a0f6c56a84c725a61ffc55d8339058e2ce45b587231dd2267c48d8b1707322d1c2ba8b7901421e046238dc10d021364a54864107c654fc8779410814302840ef81e9133620dc6e783d702aa12149678642898f003459c8b470aea2b541638b6b0e4623444cc94ab11fe3ba44cf892d12361eb45ae8b170732185c1ed8a99143a2de475182f91b4a02ac0ea8b6501421e046238dc10ec21a0426c8227046a08dca5486411ea654fc3f787f30eae2f54a0840a1801a1d1c3a0848b0fd21fbc992864b0c86517c9ba4007801a2c0c006861701421d645bc8a1d14ba2ce45ae8b4715aa2dc4a0d8575058e278c33089cb138a273c1ec895d1dd2245c4c6846b1e2a16943938889110e001c05688f1119624f424780430a1a4e5c3808169023d028659c8b5d01422b521edcb79143a297459c8b5d168e2b5458b8b73251e15d4163839907d63db44ec89d713ba332c46e8919131a3c3c392872725e6418c61d8ec11ce90c9e044939682873fa49da40a1858e2d1c5b88b6b0aea4fec4f1400d801a050c68e84c70ff2028488c94fa814300340a18d1d098e1fe4a7d858f0ff234742fe85df102646e48a280a107b603b473940a18ff21cb43c9874112d2028419381c505d134765bb886b0cea559c689883117ca373c5cc87eb02aa056c40686450e36183c27b856c898f00340a184c7164a303e39687930e7e566c3a044c7828634e400684c712fe0acc1af861522de204c4cd882d10521fa43f694e9061602d413681e1173e1de4035933e898f34e4006814304822442159c72d0f2651bc3a0424186ce185440987e90fd609043c9873f0e82127c0f4899b2a5909061b3861510261fec3f4803d1bfe2ddc8b7867f0d02266c416882905665244a68824109ae0f6c3be41439a72003468e886b02861fe42c786011966177c2ed935f06ce0d7c25b84b9098e4ac20a1cc0f001a050c3fd83531026185477d8b2505ae421498e81eb205a034c01b941f0b2a361a77dc14306a600343fd88130c2a34744358d39158e21b459687b5181e3e045848af51f0e3b649708efa9db30fac6b88ed925d14b863f985970b2a4bf4aa581df006e0cca7c0cac70f6a3a747c04143801a34e468e886d028644943da835f181e4b849a88df90fd21fb48e58aa91bbe275c71b92e4a6a34b84006814306be303cad5931da5fa190497b87430e8e1fc43ce9082a5fb1fbc2ca8bdea5cb0d7c6fc87e90fd61fb432091cb09b22ae46e087811bce51d2909c35f24254b860068d1d10d6050c1af8c0f164a45be30a88130fd619048a29592a24b2da455f8b2d06be323c378c7e91bf1050e0068d1d10d621b469c861722ba050c3788bb29b1f17a42ba8f2516b51bc668e86171a720034436886b02861ed46ef89d71232505c8ae8c0f0de22d145868acb0e464ba4499810f29251bc668e800d10da21ac69c86170286505c3da8ddf13b2277c44a915d0506363c60785750de21fac7928ab9144b3a5c59346f18f6a377c4eb8e371232190c320810f24e213641b78397106e1e046238dc102a22ae46fe8b26850724348ae8b0b15922b84557915919fa2c740649140828745745a58b3d160e28945328aa116de2c6c5b092931e023bfc5788ad90e460cec1cc913729561f9c35386ab12b224a447c814319fa0dbc37882829c7720ac71d8fd29daf121c39b4bb395fa2be494e8bb29b2314843d24c0f801a34744cd882d105236441af8ed703da303c3a04fe18bd22d6276bc35f164a185440987ed0616079c55b4ddd8aa213526c8cd1d001a20a44cd867f10d634e46ee87fb1b22449476b92e49b2337743fd800d1a3a21ac69c8e9d1b220d4c4098615158e2da43da8f81aad22cd26eec00d13363474414867f10d621b469c8ddd12223b5e1b381e90e821d1c3f4872f1bf212926eed2b106ce) (q (ReplayFast.packedGroup 6 0x1c34e827305062be494e8af715fa2bcc2f48371160e482e9ab87fb06a6482a9abc7b514ea27e46dc8adb07e20cec8d889d9121a332c818831f0642173410081ff27090dc658287f710be39f457a4283800e0a0c34e82eb06e23e1c9518b1f0aea4dd459652a38c2a00f472686eb031a060c6fe4371800e09cc3fb837125a9492e00780130022260a7a0c7930e5a2fba141c69d05d63d0459e8d3513b2277c44a8b1d1eea0a0a7a0c27316761fdc42f8e7d163923e658c8b492afa2dd2139c2eb103209cc57a924b025b04b457a427390321a741758f4110ee24547c388f904e656727a0c7f719f23d04890cb1f1bf20d9c5584f41858e20642ba890511a62714a458f339bf20d9c55a4cf98fee2612174c01700320ba25dcc5270add266600882e125664e443fa4985a6ae2c7248ac81927122d2c8b08b0c91f30b1c34e861716162cf45408b2f166628148b08f6d22c60fac32585170cce27644eb88dd188224642b98581255637640878ba10c8e23142a9811f02ce1baa139c575120a2ee20bac57f095e34b2003c00d000e05d447c8b030c2e2d943918a1b16e20e845b587270e4a1c8421882c7168e2ce42ba8a5d153228741398b7315761ed451989850f0243fc4e589c5120630447fc8fa1107e0ffc53788a911022454055833f05f126164c286170aea2a6450e8a3315da2ca485a81a90692184401e8717042e334c2b480d7012e3edc9b682e1232d261699682b903d204cc594427390d206a413987190c222ca2139c8690cee4cb47ee89c729f209cc3a048f982ea001c0068b65138200345b28175000e2c0c1638b47167215d45b883a111a61f9c46e89c511fe23e44cc872d19f22dcc40f8781130933e63968b03058e15d446989c507420bac67c4f17857207a40994cf9835221a440f93330f02192c4e387190e3653e4308856d2b1e21624ccc2eb258126164ec8b0307420b1c52e8a99143a0bac30b881f2666349c7fc8f410cd23a6c53783ff04ca09744638f1693030d8455d496988aa23420bac007001a0bac0ba867513021c8c5b28b6b1e0a3d3485a8dcf12d1260600381750cea003458b8b03058e2d1c59c857516ca26045b58793208a2dcc73d87b513ae35c24c0cb030eb21eb482888dd16e627646b841798c22067c38c4175801a26643918b6b16ca1c9c392872116062dc458b8007168e2ce42ba81750bce2ca44c08179027202b433590cb1fba272c4ae89030b52448478d498196ca09543c782af1f2e4cb44e68d79157600f43a4855f0e2e135c0d288e3893e015a3a4c7490fbd05e65b88399058e297454c8a1d02f22dcc3da91711ae21e344ec89031e9105e65b58b6516e20e641638a5d143a185c0bc866919ee272c4e28903121a245c2a288ed0a6e4e5c75b810f15da47fc36084f7138e191433b8fdc8d8349443e58f308a8b238c79988848a6f23244768c3b272d05e65b58b7107320b1c52e8a99143a185c7a4888b174223fc48188cb11d221fc5cd891713964e5c042881f1896043c61d87810c963adc4e390b515da26a492891ff277905d60068b03000e1bbc5a38b390aea297454c8a1d0c2e05d4056866b19f2432a0bac7270e4a1c8c2ba81750f1e0abc7cb89cb139a27146658d79122e1d2c2e885cd0a6e05e43da91708a6f151429b87de82f305e43608981130a231c4468c3b07ce4ba2662ce830b4505d61cc82c702ea19a47a492a311fe0fac662417587320b1c2ba8cf7139627144ae8ccb122e3c5444288c911da4e5c61d811f02ea173a951c399058e15d47a4888b174223fc48188cb11d221fc48b8cbd13964e5c61d8ec120864a8a7a4cba1113a21fc4718f3381563cca4ccc00d16062dc458b8399058e2d1c59c85751532287430b88d30fce271447f88f9103e312c86589990a2e168417e82651116227446588e3296607624ccc00d16722c0c5b882c7168e15d4499896711a226643f388f911a6271446e8399000e1bbc52e8a99143a0bac30b881f1896432c3c0851727aa3e549608b651106222c5d0889d0e5a22fc46588e9127653047a492a3096215148218757187649ac0da9396a5470e6440f8c4b0a2e0b1c951817527830fa49744f49858e15d449989670fce23e446989591a5a3be42578c3b091e4ba42d383e907ca3d22951c6c113022614441888d07ce3762003c00d16722c0c5a382eb16f24f04390872316ca2dac00384310142206498c87931e0a4d6c7c3873f093e07a44cd92a281432d7452e8a1d16e219841d087270e4a15d441089cb139e25744c6911b27a63c5443f88d5126e0284286848ea783003459c8b032782001a9e9c0ad0cc616929e0cb5d168e15d49c6c90516e24e349d5d31916c94e365b9928f26eb1ed4753536f815a1692003c00d16060bac0038b28a6b72dc46078b64a6a70fecac5417b8fc205ea1d2cf970749447600a911ca49f19ec927521d831e4872417c82f1b59011e1728046a5771e6ca4f52098e664aea8ccc57724113d2e69c8f4aa2671ff48994ceb85c646624e0c86f138233ac60f527b86420334065927aa6a317a4a6e46f580ee1bd24abc07b12ad37a66f48056a2fb04c48be428580620a12725c0331c954cfe1a09576899f00d4267531380a252228e8c7ff23a133362588ccc888f17a4223470f8e1a1c3a88ec2e322390a562058294a6130b64a1352cd830a) (ReplayFast.packedGroup 6 0x1b6c3fb88f5135a2b5c895842524422af24d6c00d0fee1b6c36e88f5135a2b2c915842524422ac24d6c00d0dba1b6c3fb869d135a34ac547842524422ad2696d2912a9d34ae1a385750cc217a450d8c05084a313406485cf12ce2ece60a8c41126634ac5e24a1b8bd219842ba8c4b1396273c4ae8ccb11ba2634627911b1a2a3e8c5f682d505a6418c73f49ad8aea27c45368acf158a0a2c98a86610bd20a0441081431396273c16a82d3199626342e68bd51ea526661a88df891eb23d456b8929957a437459548f591ea2c7c2ba8929059a2b7a494c8d3138a522a47ac8f519ca2a9247ac8f521ba2b2a47ac57521ba2b3c8ae86610285113659589150a6e0b3456e8af127ea45821eccad9159e2b5c330957084e7001c56480a1a4262cd2003c61705d6001c34e812d16722d1c50e8a99160615d416380a10d921b143638f3116e609cc1ec872316ca286c5b883a10f6a28cc033883d15da0adc7ff834913b2275c10480c9043a240c6658c410b9e075499985a105f90f661ec8b4687b727045b243d98d8e2dcc2ba869d26e909ce096800701421b1c5b98b0316722d1c2ba869d04e61c8c392872716ca2dac1ec88190cea1e4c9ad93e7106237b43838709135a019a1eccb73162e0fac1cc82c714ba2a6450e8b7122c645847b685170cd627644eb8903188224646ec8f4884e72dccabd8b16814304b45818b471672001c5bc82730e421c8c5b28b6b07b210c41ed8a6301421e4c01493c9266e51c21edcb6516ba15d45818a1d0d3a0bac98c8b710cc24ccc7778bb313950f6609682730e462dac5b2872116f22c0c1638b39168e15d452e8a99143a001c34e82eb0c2e2c5c1ed83990db61b746d987cb05020f643c9936d26f6266c91688311352212c0428f6115da4b4c1f2844d125223fc4fb887d1a950f665ae8b0307b22dc2139c12d16ba2c0c59c8b470aea4e34139444d973632f481890670b9a07fc7a94273825a2d7459c8b470aea2c0c482844d000e185c17583db16e236cc36e86db16f20b1c34e88f311ea3be406482731a5a1ffc5b5872d0f2626647b0937b245a26a2696c69d16722d1c5818b5d04e62de42ba82c711e623d477c80c91a5a12c446988ff1dd2267c4c581751532287458b8a5d20d20a044828b7105d61d643d68ecb2312214c55d923b869e48ea139cb17058e297454c8a1d04e53b2e5ae8b7914ba2a645a393250df22f542b18ecaa3130e64163864b0cbe20c43c08761045e08dc7a4444d825a2d92139caed25a60f9489b412d800e1a7409686c704e61f8c22687230e4a1c9c80b8aff1602482c5828b0715ee29d44fc8a3b15e61ed441e89d913ae240c6209188a41719d44358793106146261d58b91219633dc7ca85171e91113680b844c9f67183c405444d8d8e1b14175844d0cea21ac689883104fa373c1eb815b10d61c8c7d9917b10d637fc033517b96d21e4c5b748f9914223c461e444d8d3a1b1c39086c50e4611345968b25165634d44eb8c4105d653b43c0873f25ee4f24593444d8d8e1b24307844d00ce37fc3858f7506ce4622226c60f1eea561455f8fc51bfe00f43859098850b0a147fe4273800e04b4363869d04e64a7458382eb0f6a20f44ec88dd11224572139c007025a1b1c362869d04e619d44358831106a23e466e8c1f0a4e2c94307871f089a205a47cc86b0cea20c441a827d05d6373c1eb815b02be23e47d9c56d0c261c7a47cc86b11f23c0475280669017202c40648f9858e24cc4eb8ea5157e55348b7866d8f6a211a29bc5751266275c29b4273800e04b4363869d202e0b1c377861704e619b45428b4b1412292c5868b4922c20fac1cc86690cd63db44ec89d71206237462089190af615e42cf8dd906da0bf444e81b11109202e7e288168cdb15d416382eb11f20e844698933138a23fc4eb94ed0f0214dc9ba92eb16362da47ba872d0cda2bc229bcb091eda2cb2139c2c716162a045028b3d16760e648b083eb22c63db428b89d7188224647d9412d800e09cc3f1869d025a202c2a2853714762be44fc8af715fa2c1c9d38e851a6914de096869d0a6e2d2c5a487b51ab24e5229bc12d10160bac7c385370fc61c849518b2516562c8c175910922f5202e09687e10d3a0bac98d880b15f22bf45798b070bd2482a405c12d14c61c8c390869d14ce202c48a8b43168a2d243c98f051e873a2c3bc480b825a0bac7c3872310164a8c5928c0f164d202e1758f8726361a749518b2307b22caa29bd2a3163904b636d86dd0a6e04b22a2ccdd16ee3a7229bc7f710ce1c8c29b841710ae1f2c73e8b268a6f39f4925412d901604b2131c7930f964adc42b412d99f21a7409687f70e4e1c9439187e30c2e4e445048a4b16822c34a728399139627144e88f431206243448b889515c6352c75b8cfd07ca0cec13181970a8a14da9c8c7f725aa1fdc1ec8db8a6af3dd45914db9956a32b61b38df916450f663f082eb0bd219849da83d91dde272c0118bb392ba332c72585cc84e7001c34e82eb04e63bf45d98b4b0f6a20f44eb8c412a362d2466e8b4297673bf49ab9391160e0d943788b7710da32b46dc8bb28de32bf458387b50bd215d458293a715fe344457a86f121794e469ab85751dfa0bac16388dd13b21a747c393859a6a4a8c59653579dfa0bac98dcb1d25464c6a1b8c417225d0a0e6fc8b1e84e7))) (q (q (ReplayFast.packedGroup 6 0x1bc45b9928f04e61c843918b6516d60acc5b88661125242f44b38e9f107909ce13186f116e62d1c59c857516062de40038ad504e633349478b5d16ca28ac1e682b316d634d44ec89d7165224346658e371e1e032452882d706823344185908503d607b4816899b0fd620dc9b387812a3129462e684af1532287457682cd07f62f1c18f8abb067200f4ab74a2b967215d45b889150cc22bb41a08bb3280524561668e688de309cc1318b79000e2b545a38b65122a1bc2494c661182a310485d911a922b1c8459483571576214e0f58743210a472c24a93b28de32ce45ae8b6526322dc433085750de22bb43ff841505ae309c1a0832f01922ecc4b385cf0d3a335c90a8b29210a0a94106803d267d1bc659c8b5d16062d9498c8b710cc215d416688d313de27142458d4d22ae2dac3c08d8c84e7098c5ae800715aa2c0c5a38b39162e09cc94786f10e46143c5b28b6b05662dc2378cad5168e2c5c9478b3916ba286c5b88b6510f23b9a360c1eb07bb4214226427384c6001c56a8b4704e61c8c5b28b6b05662d943908b1716ba2c0c59c8b710cc2312c4e5895d2236122c5bd8aba84e7098c0038ad504e62dc41ee86c115761ffc77381eb0686489c7118fd310561bc46d9885324411bc63a3849f26391b0655d81eb06b642142268545807a2ca2226c22504420a5c10943dd84c62d921ecd22105ae0cc47a8955325962942139c00704c62ce45818b79162e2d1c5ae8ad51032286c3308c4b0d3a272c4ae8ee922363454166848b01522bb43ff8b65068a42141399291259e491c360427385862f1484291c5258e0f748e38155234a4b3c242426384c6001c226835904e61514390800d0e460f6453186f116ce2db45338b2b210a381c71a83c90dd6063c0c18459254628aa378c00704c609cc22683d90e461c8448a8af915ee2bf43788afe922b0f640068a670a8a298c39187210d3a398c48a8b4b27122d143da8d5b0f021de47458740922b4e940068a6706b21bc45ad8b231c0e33941e487ed061607b4a1946f1801a1bc48848b2c8de3299c5318359210a44245b78c8f145638d470386eb0792063c0c18458889b09cc2a287e10e4200345658ac9159e2b4456b87230bd2198456990bd089a378c56c444d8fee1b6c36e8867230244bc145427384e60d6419483d9089a2be43788af6889b0ca41ec800d0d3a113448a8b5f16ea434441e89d9199629fc0648c4d16ce31549958abc922b0b5c0068a670652298c1ac869d122a24a45a58b4127121ed45a1883d13ae310487188211a9a1e041cb8b4506161cb47a14929922a398c494911716461fec1ac87b528c524a63fd8ce5165924569d28b34889b0ca41ec800d089a2cac47ad2a3157911361ec8329089a2d2c9c48ae329a62d0a226c3d9001a1a7422693a50aea23d459687b5107a3a6456f48f58aea23d43da8ce5107a1fa44ec910911ba0b3457348f58aea2d849498af10cc20b34672915513de1fa4646444d96b22da459a8ae90aea0b347338c5887b30d6461a432999ba2ddc8fe42738862003434e8ac315962b3c1398ad90f6a20f44ec89d713ba31044c683d9199625745648f9915ad09ce0068acb15922b3c2ba87f70db61b7443391810516215c84587cb15a609cc19483d999ba2b42194cac915ae234c33089c51a9909ce161915f22b9098e13987e10e42003434e80070e46098c57c8ac315ee2bf457f8b010bd20ca458387b5107a0acc58293a72179098e13987230fc61f84006869d000e098c5318dcd07b2113447a82b3254e2d145ad8b6f26aa27646658f0f0192313476595a291eb2c949518ab6889b003453387210d3a21dc05088f5089a315448a8b111636442458c491590ee1c8c3f1872122de24545b08b5b16be3db474a89d6922b45bc3f187e10bd2143c5108a9d14c22dd457793b7165633344ec8d6d0672382a1ecc00d15920f647c38ad115a64a8c6074263801a1a7436d86dd04c6245442f897f1dce3a7248ac00d0fee1a7448a828395620d7414149158fee33e448a8ce5161124563fb8db91252143e2f487270e4a1f841cd86611042272c4e7895d1996263488d8c4f1a2a3e8c77c86f9010e143c74142638fee1c8c39089f114da2b2c5648acf158a2b44569828b0502245456b885f04c524562f487270fc20e6c33088211396273c4ae8ccb131a345477c85cd17aa021c7a948f5922a2d22226cb6716d22c4c9f88b5884e7001c1398ac3001a0ca457a92a315510ca63fb8ce515e909ce006800704e623d42268329163e4a8c55843298ff6003447a8a631b9a39fc7c383471f7a3134106832901d2204a73fc8f5001a298c6e687fb0d3a0d4473f8c4d01923bbc5b08b111eda276466588130bce3be2777c0c90aea1a742f485cf199627649c24e7fa5462b1a4d6c9d919963c3a226c00704e623d42268acb15623b2c5a1444d9cfe2ad473f8007001a09cc47a89ad089a1a747778abf1a6a27646658aad1e1e03241af861519ca42143f48fdf016a02fc8c48a589fbf53a408383d51fbd46266238de49ddf2adc73fc007001a09cc47a89ad1cfe3b2e1ae800d14c607ac8428213043a414c15e830b04ee1fc46294e7f800e003413988f51a574a8c59249ad8aea1a7456c915d1cce5262226c8f5001a1a7443b83d9089a0d7c70548f591ea1fdc42f89e71b762a9247ac00d0dba) (ReplayFast.packedGroup 6 0x15d418a82c506763e247a8cb2d1d2e18543f48cef0916372c2d3864b01523d42677c03d1f72135c2a58cef0add3e26665890d0d523ff43a785cc9b1f2d845468a53142224342ba8b2326ae2b9c16282851b8e2d7c66682411b1d3d461b38e97007a4a8c30a87eb0c8649c4084404b8fee012c7a1caa51ddf3a5c563404b84c6266473187f700964b526dcce971655012e4cc87f719f2012c6dc4e9f8f021e0c5ad872d191a271c5fc8a8e80970eac131890312ba15d488d848b1d3e2ab47ba804b154d3a7e3fb857506ce3a5c7778e9f15bd3bbe1d5890300970b146a581d500961d0a765caad1eea2a9a74fc2df083e4b84198934901a6507a74cc12907290a16162833b050a233a734c6dd084621626cdc2c511b933e66cd89d919f22abc5998d11167a1fdc6a94d9b9b3633e63da8cf91679366e4818999161633e458e8d9b1cd139fe037913c9b37098c5998b3d155e366c4ee898d13ae2c744868e991cfe1e043ec92a304823a5c82387e90fd6192c3a0873f03be4c0a74ccb3d159209047ba92a715c20b141f8833b126617041904e7f84c62ccc59e8aaf1b36277c44a89d71c6e2c74354890d12062b245238a0506d209047ba92a7166e2b843b082c507e20cec7fe817512660a1c0da89f70b02509411c4d9b8d5244446cd8b369cd32cf45858b3315922cec1d58d1113ae31045c892ff0f021cb43a081d51a963dd45704d539d2e2c72332c5630cca1be46a988269cc7217c711cf131b9b550c8f54d738bce43e2538cf75163926665688d7314e2098c59a8b6916262d6494489bd156e2d0c4cc89d9222246c44228b6315d20f8c3fd82df06a238c493f90ef119a0cc4197899b09e225dc9b48dcc93332d0c2f48575152228544868ccb164a173425884af1b8e26645744e0789e2521c851801a9a331fec16f8d1884834a8c12049998ff626626e6c2092489371e16283f1067649ea6cdd1b1108a2b841f187fb05be0d44718927f119a0cc4877899b09e2428c01b4d7394e22c9455b885f1bfd2c06418944b106529c65688a7116022d9a538ca7116cd2fe62118d5894e31fdc1318617166a2d0c5898b59250e15d42f483ab16f629045b188271b3a272c53889c296f72fe45bd4a7196c64f544e689cf08aa26345ea8a7096f72dec6ac94f7191b323417381312075356609792991ab12dee21092b90846004cab24a7199962a4450a8e9d14e2237402f86a705922dea6acc06f0dba323ca814c958842108c6024c8f89f25072646c7cb049a4ac43998c2789f21dfa5fcc6db004a13dc3e48bdd259e4b44324914f2abe0e1c3bd4b7b8b9a3cac7a94b0196b22da459a866116264a244de8d5919ed29c65b18a4114a32f846e04a2ba29e557a4fac7fb05be0cc489c833692f73924466897a91f3210441e83e30f563922467c2c507e20cecac148cd8e664312421d3b915e11bc616291548c7301bc09786430c92147c5d4914f0d360e4c0b0917d049613f400c8252849713e4127806880b3405c00686c900b22b0c57a824b07b31fec1a3853684972bd4307835f197e1c2c84c803d15510166378824b00b221ac77340599122233c006869d07b21b1c69a89d7123231043f186c50d9245bc4218059150a28245868b492456312c85b839b21963764140866911f20db202cc6c70e461f843628a2b1b8e45bc34e8d3513ae246462089d9199624343f18dd900b21c9c39289fd147e29e456e8639019621fc44283a50cd219ac44e46398fc217543aa917680b3246462087e31bb21f84390869d0c2e312c85b839b21963a5432586690f020db41b787d327ce4f243a0810f050218e427881ed03ca30f402b806b11e223a405c808505ba029c46680c9023e175402c8755174245dc4fa4a2b962a4d945b648cf87b2003436386c50d3a34d44eb8c41119e1fec1a3853716562c241cd90b71c361e045938d730e5a4bdc9e448cf801a1a741ec86c71a6a275c62086c51086233c5868b490736458c70d916893e31cb462948cf93e21cb42ba8d3513ae310448a893315ba27d45388a3715de0b541698c4b216e432c7cb86690f02227439f93c9110a122c26c88ce93e315d469a89d71882245456e8aef267642da421cd9b155d0f6600686c707b21c8455f835d23961fb4a2243d9801a1b1c59e8f0116961a741ec87fb068e2cb429bc60f10250f668cd8af1157e1cb4166835d191e14da125c6f1001a1b1c34e8b35049619d4435906f1d3a2da43da884307b22d0a421c86b2a990f662ba916f108e276446e82cd15d1092e5a1800d0d8e2cd436286c90d3a185c2ba83d90e421f8c39287271d3a2c4c5b38b691522285452b839b22c2458c1f58f6d0c9619a4335878113b2275c9f38c41123237641b6889d1742089c44288c511d21df404293530c7225dc574954f05b6077412543d9966a15d400686c70d8a1b2434e884313e22d9c69a89d7188227646658b1305ae0d1c3fd94f7073645848b192c90c961e041ec93e705460a9c5fc936d0192554c64a8ef893e300343638b6890872da448a8ae88de3003436386c50d921a744f88a6d15922b141458ad905020fac37887e30e461c9c5688ad324162b5c3da839b22c2458c421878f0cd219ac4eb8ba1123223a47c446f1801a1b1c56c8acb0d3a2b242ba8915158209ce7ba8ac684c7001c1318b39168e2b545ae8b790aea)) (q (ReplayFast.packedGroup 6 0x1f540f8827b268238c23eac1e7133652fa3dbc9b10faa012c0f587b7155d1f5602587d506be02d492c47d58e621cbc01a8039136e0d7411047b793621cc43f7826300961edc3ea824103d626dc4da8ab4936f1cc43978974936b17a40f687f704c60b64098942926121a741cb8309014e032477c8ce512ce3104595944d104126c6131804b0f6e1fdc16c890912f71fd44bd81e513612666029899893631d043a1852b281d266602887a692f7165c2ca89748fab1fdc16c872d191a24243ea821112f6264639682d903ca52f24bdc2d91962165c3968909119a25d23eac72d068e42143ea47d7a10e015c09493088fab1fec1a382d912124d247b0902d0b2a00da3dbc7b704c6012c120887706be382c5958b2d163a2c8c3da8d110cc2275c8508b268f6f012c13182d904821edc3ea87d70fd6257c4b0c35f11d9257e396879509e24e049e493bf266e139c3248131279524261ae91ca91db0b648439089061a07b405f80568faf1cb465888cd0ae6165c4da89b9136e26bc4d8898f286a17a485e8cd48fab1cb416c81e5049e50fc3cb879524ed1ede3fd844790ee279a120c2d91dce0f0c73180d30482111c414944714d5111e1e18c9f188e1e743cf812924ee316c7178249085a063c03884848483034c1e182d9068e42141859447188e04a471740d38e5a1e4ca2387408097012c06987f72241034e0258acb161a2d2c06987b516924e2467b89c5182220fc1f8952081a7012c5a58999165e2b2c5868a4b150a2824131836901a609041f882c50676111c5a28723205e27644eb89df120624342a18e37144e2254759906713ee08040ff888511da227411c8dae888f1cb43c98447267220b42e8c99b048e4d149a085cb8c6e0e42223c7931e9a4f9c70391ea8483012ca90417b9d2e2c7a0bbcf75277501e61648e82809733e44cc82630096034c03c8acf0f6a2d843fb8b1116be0eac5468a5314221eac74f87b90f6e2924940872d13962714481890d02ee2b9c16f841f1ec2233472489ae82ef15d4162833b2062234c17c88a90e4a1c9c7d6407984c6266402580d300f205dc3fb895f0f5a2c520bbc7b5163501e613189990096034c67c824102f61fdc13187ab0f5a05dc03c8ad30e5a323422386db22e5111e646885d10aa108c14589d509ee2e6a03cc7b70f7219842f487ab07560cec2e5895d121a332c223807b00ee01e47c28700888f15d42f48fa32062446c16283ab0cc20cec4b080ab003e111c454893b0ba21a7442e83e320ce07fc788878f230a328c41345d18bd22fb424785150cc905de3d687f704c61eac0bb8ad315821cb416f841f1ec225ea0bbc7b70f721eb433085e90f5615d42e5895d1996313c88d8f151f46122c3ea81770ba2173c396869d241a2baa3eac07b00ee1f547f645d18b96332c7d187b70f721fdc3d581770b9e174434e86ab241a3d4c56f81ad1d2e3b120bbc3ab1b4e06545ea81771312264462088950fae209a2e5c9cb0faa209a0bdca61153a288456b87f70bd21eac2ba87ad0f721edc5b6872d0b962bbc162833b1212243466590311ada23743a8817b01961742484cad7157a272c62e45cb85be107c7b088cd1c9226c2120ccf904c6266402580d30f6a556c8688ad90e5a0eac120895d1206446c2458843153e352a120c9cb0b95034e73187ab0f5a1ed4aad917b0e5a090498b8776809733e44cc82630096272c4ec80d31622242458c86611a222c6c3fb895f1a9a2c524afc72d12be325436d87c913aa13dc42a8b9b97ba1dfc9678ba292bf32340128d59180924265888e631636444458a8b0904831e4c3968e631e0a1cfc24a849f27c247aca3640d3809627644e5899904822b3c13180d316c2398c5af8e9f1721034e131883f07e22b9c1f18ab505be1fec1a883311d2e034c970941f269111d67e18252848309045528263133211d473182410096272c67c89091579172e4848b7488eb090402589d91d96531c55f431ba3421cfc3a384d704f209b488c872f215600d2120c241158e0c6c3fb8e96887b0fb4156843c8637090402589d91a222b62120c04b139626641318c5d19f2012c4ec89cb1ea209044848cc48483266402589d91ea20cec67c82c51b1e258c4838eb3180e15d42f48959197a3e8c5cd90311326257c4c5892d1d1e1a9c3548b2d15423a5c30a82410fd22dbc67787230916172c3ab85d104020c6c5e38b8713ee11d426d88828b971d3c2e583229d1f3a3c2e685cf095a12c425780c91b8e3e645964f519a22210a6d1d50115dd363e18a94c70bd215d47a84d199bfe2cb2662cb75252a46c262ec7f71cc63a5c595944d19ed012e67c89991996012c5558b110bd215d45848e970fee2c6c3548f0f0b9a03242568f988097332c67c85751332012c62e8acf15b217a43548f0f0b9a032456384ad1f322a9262ec04b132e332c67c857504c6317455a8d8f095e1c943ab88dd03f20b1457387fb1a3235cc6d14c5d99f2012c665890d12ba15d42f48c4f18ba2afc53486a90b9a12c42578dc71d95317667c8575199617a47d1895d189e012c4cc826306ce3e2442186a91e1e173406484ad095e3e6456f87fb05be346419892e10412081c1f1841d269232c462e8a9b0e5e2c9c4c3806d1d52419404292450592192c6624f9986ce00f430a8dfd1f72135489e849f00e215ba7c4c5e912ba) (ReplayFast.packedGroup 6 0x1c8c3c18d4d139627344e2899708aa30447228d1f186e0a2435786ad115201844a08925080a0b1446991dd08de31ba00dccdd1692006c0148ab080371cb45a587b50fe60b94173801b09f20c0c3c08fdd1ab604a49a740298ea21cb45a08b4b292e201c1f1840d081630dc91589d709ee4b3c62090e30f0200a499e42838096248c1ac8c350506012c4918b3516b217a41ac826305b20edc18680a90652198468a89af12b10ca60258923065223d2491c04b1dfa248a526c2c522ad263e3e2882e92470a0c491898f257e2d6459a88f50cc226e640e89c5135f30444da498f85062d641418b350096098c436912319b2266c13b828316d20d942f4886d2246192c1de845b08c60f8c0c986a91ad6321a491c2830096098c5bb89230fee2dea491c28300962ddc5ac8b3511ea098c4918b6915d21aa433087b51a22285452b8ad112bf0b14742492396b210c41b483150ff6102416f834d1916525c064850316d219842f486a91e1e259c6658c151882262c4ec8145189e438c410938b0df6344464391df003a0a4449148f596ce0a0e025828306b230d4025828304c6360c557804b19ba098c1418d831b4207b41ac82d9076e0c3447a8abd01522ad42f486611a2a25644ae8c11139620746f192ea91eb0b643a89432908713dc96786468507012c77e804b04c611240258cdd0506098c4218acf1422294c5468b6116b62d7c4af8ae705be23d24afc7830e4615d416292e71d5223748aa840308021aec4e586690cd6433247ac04b19ba2d6c13187fb081205dc1a68c8b065e032447a869d22ce507c9a48595135e081c55a48f5a1b2347a421c8f515b22dd487b82c5108523d62f485750f6a1aa441e89d913ae25746658c41189e3e8c47a866125fe4ca468a82ef1d0923d6354857515ae1ede5b68ea9058a368a141c04b19ba098c14187f710ce103c6468e69004a26e4009800f13d6260a141c26300960a0c224c0a3155d0a0e1418abf0506112455a4751931e257a224c7b700961cb4131844907c61d44a3d8a5925311d46025872d0f6e11241f1828304c6257c8f790f505860b9c3a8878106063c0c036806b139242ca3a8c6a90cc217a48ab90e10ea2356a224c6610bd215d485e8c368507012c13182830e5a11243f982e505ce23d4131844905ca293252cc1291fb91126131804b0506201c4af91ef21ea102c109844904c6012c4038a4d8f6e1cb48848a4c900f1cb4403495f8e5a1e54278895f259e4f22526c26300960a0c1b18cdd0e5a2c8c30a8df9007a4a8c67787eb089a452439e84d51c423f1a4f5c3651bf1263e3ca948691eb263c27c83031fba04a4323864902ba29346fe8b2c900f093c0ef943f17e23f748f7918e88930d8c5968e0b007a11223dbc57500963374131828315ae2d7c5108b75252a2a7453090d115de0b1441e8b2b13b23a1466588dd0c96197c3318a7f0e4a1c9c065888506ca37e444e87eb04aa23d43a9430389f22594533877685071cb43fd840905be0d344668f6119160cbc01b8e0128f60eec7ee404b86061edc3fb828300951ede181880727121edc4f5804a949307ac94b49eb96922d2c5a28b0d10ee35344e28c55182235f457148078606098c025824116851ede1818b430606098c02582d90e5a2424558430386061edc55b466d883e43ba181c04b0f6e0c0c3fb866c8e6f0b44442466da1ba2c92181c3030f6e012c39b866d0f6e098c02583c323f22ada336c3030f6e012c3368737a57e2d6459a873716ce198440e89c51822378c55f4737966a2d6474e8737100e26d66f18b68900f0d742ba85e910ee275c5d98dff16551cde59a8b590cc22d9a336c7b704c6012c16c83c30e6e29ac2e381f1211e09ec1f18c9f0c962cd47f08b5906be19b239bc3030f6e201c39b826300960f0c16c929703ce266c6959438900f098c02583c306060b644da8597026242ac3fa93091c5e09b44198807061526d6131804b07860c0c3db82d9136a2cd45248a6b0b8e07c4847827b07c6327c419864b16b218d42f482d90fea201c336c9eb015219b43548abe8cdb34544ac8c110cda2da2524c2d926120e4c02a85c7281d26d613183c305b24a5c0f3899b0fae4c2464f852b0a4204bc5248641136a2962524c59512ed270e09887ef1b2a2e6c32444478aea2eda181c7b704c6012c18187f7088e2dea4dccc8d00224ae46ac497f86ba4892223c85f12fd0c0e131804b06061fa43f787330e6a111c3eac2d907861f54a678e31007201ac0348037218d1f564cd8c9f0f3237a2181c7b704c6012c16c87d5049e26e443b8303287e074c4e18c5504220a8c15287a293872cd43c0826305b24a5c1ae8397061e02a45ac89c316cd0c0e131804b0f6e1f544dc8877049e07740f08c55296a49dcaaf852117ba299c3a986450fd604bc81e8df30606203a4dcc24f05b20f0c84791f9072604a45cc8a6b268252d23eac26300960b643ea8a4914d6421c1df84f1137225dc2cb8131153e192401493c89493098c16c8a4903e2171c13d827926820e32524c26305b20d740f389b912ee165c0988a9f2906292401486eb279238cc5cdc4f1210d2a7e3d4955f17a12926098859705b21d4c8b3864906f213c4a42830c937313e42ca89b10f52557c29590b51eaa26d670986ea9363165427c93bf28824e0499b91428fab0b641e18a6b05b2)))) (q (q (ReplayFast.packedGroup 6 0x459ca098c951bc6260c3978aad03d21d043c08b2d165620744facd7d15bd12fe4fa8633177a38243f78e211cc612fc21692bd03be2ab225fc01b177a398c2ca84bf0fe61fbc34a93431d1e04a431f934b0ace12945d480569d3f1ed4a2a883e9d1f2c0432292f709d23a3c028824303c60e4c3a0940f18a93a3e3d3873e9cc716544c14e219c12165425f87f3177a27d434a863300362c044c18e21025218fc731838d0486092402b80110ace4d2a731c7ef1cc6508c739cc550e81398e3f987ef1c8b24245564e2f95ba2c546be8e1a9c4319147e1839525ee09240e1801120f613a43d34e0993ea32549818bbd13061cbc703cba92871378e64a82df26921cbca0f924c93eb006c580872d13ea19dc9968fdd29024d141239341192a13dc31b84f929d6459c03587d293eb1cb400d8bbd216a27d46f181290c7e3f749e54de3803627d43f98751216a12945de872d0c66191427b856d1bc637a421692b719163f740ad86130e2d007600e84389bd31cb41ca87710e7d378e6f193431305378e94c8037273127d685a8bbd0e5a4e7c3218753192a32c41c4879727bd18ce00d8b01025e27d431987e90fd61fb432186490c9619cc996907f25ee2ea45748b2b1b1e4afc5b48d7d1039363e9a082471a720e4a5d4c74304f61cfa319c01b160227d40978ba915d22cac3198a411d3a2da43da8d7d259220741cb864b177a4f3c321946b09da15cc3f98069071e0e4c0e183e314d620fc4ec88dd058a2b1a6bec9c5182235f45844d37825e34dc9e74d6d991e04bc5de92b50c864be412587f323ca0e4a319c01b160233bc6478ba9165627d4574807100de1f4c3098d8f0c9618cc9968911048e25dc855917d016a0e5c0548d6c9b1f060403892b51f3e1c5a6b6cb09158e3566162833b005134ee0e1907a99df323c0979167253201a2647c06f00e2323a5d4c0710036184c0cf8ba921f200fc677950d03160d7c0828eed018e2ef43398cfe99df006c30990f9033e04bc5809167032226dc67787f31f864cb49b48d378e2e146ca354cef8c2643e432487f5192a4bdc16c8ec4975301c403787d3025e1cb43a8856d0e2e19dc9968fdd048e4d04a7549f5825e01bc20e80d713e92c0643586751a262c048f585270c261c5200dc01b0b1e1fe412086d7001a2ea42fe92a50bbe12e425b911f10be45246778fb70842459c67c8c952286204c07684d69a57103c42c4cef80e22f042118d5924b9337602980510f51090600d8cdd19de090266eccdd1559341629687a699f300ec01b85e499df1fe44f54cdd8482405400d4cd98426088a662c52d0e7d20be436882f2245248e3fc80db06a6248c79f442b88564eb265bc2090445328e24a8ec4992b1cc48894c8ba95a0e4a640c5df0bb6035425b941f2226382253fc48314fd2e6e5cd877a94ff163c979491185ca3d720fac1f50899148e26a84d30a4615ba120c241175229fc00d87f919ca2442360c35d0d8131ae585828315912a4e54992248483006c300824098bb19248ad86428483090443b8c6b00352f461f1902e978f0b7c20d913e8483090453f8ab6976f0cec552431b906e14bc8f5428386763412120c2830036090418d8601003528ae340899b19c2311c0f487468dff1bfc6408d1e86371fe4397858f0e623824098831b0daa1b6400787f101aa480c0538d431cfa03dc51590a317fa45147394a2b933620b411f90aa8637163c2ed85df1b16154432442418036180400d828314fe09042c787f90fea0b941738a2b0daa2edc3408c470cfe15bc7048ba9092a0c6a5dbc58f0ff21fd417382e51c1209044d88c470252191c5fe8ec4975329fc5564a2b8ff2163c70485db08ee3b124d8c73f106e12648f547d58d02266c623863983d21d022e8c7f921f10a0e00d87f90b1e0a0c16c8a5f19621fd446687d512ee51fc09889c318921b644ba800f207a09348559087077e13c454f877a85070a0c59a82830036174440c8b590cc218e4399873512ee2da44d88d9517522ef24d8c13118921a7436c8d57001e0e5ca58497588361074a7b46398506174440c801b0ff225d42fe8639136225dc2c791128c730b9c31c49758036180414185d110322d6400d87f913622f444ba878114562eda5d1c58f0bb63d1c32049b18506174440c8b5913621e045158ba3216918e62c7947f0262312431c86d9178e003a31cc1311892163c2ef8bbd0c722ea45158e0f1f6d315e14d822298ab09f41f04bd18b1e25dca3f8131189212f42ed85e10db23edc5e3c24d256e42ac13e8a9e976f55845d1c69d16d234dc8714975849e163c826877909ee3d1c3e982a727c6176a492c0db196d1746141801b14fe2d9c2e889af0fe225d4098892518920e4ca3e8d9492eb1cd439989748ba326bc3fc858f0fea17445bdc2e705ca25d253fc807003526bea6b8b00924b20b48f584f12145248e54d833291eb00dc01c8332900f0d9c65945d189f217445cc88291f9117469f394a112c90a0e141887718ae006a2e5c7f91b75101639693bf14b2191a141c7510e5a1e4c8f585d1106d012e2e593448037012c141801b10ce2c7c6ff8ab080370a0c00d8b428653126439f401b8506012c131801b1b062ac200dc28300963374597938904c6006c56543039a7620fa014cf7d1041006e5a08b4b19ba2d245258a85141210c41b4801b168a) (q (ReplayFast.packedGroup 6 0x34dc55e8abf0e1e268461b864b13b2275c642890d188210b45578073053e286440f8397215626dc7038019257a130c38981e30252015c2b5849f0999286699d91930f064bbc50c8a5b152a0a1458a470f8e5a0f8c38782a7053e4adc3bf87811fba13e40948d7b0e251c3e3a8872d07c610b403886c9025e1f4c38787810f2e4cb4a2d8d7b872e35ec40f4d378036011c6f184bf03e5321636481811a6d268661b89d718823534a054713991642ac172806a8e1f1b249a0932d190912fe307803d06ce54342168073070112ae5b492bf0f6a2d9c15fc83f13ae3104962881e84ff0b1473341f383e601bc0398de3097e011c00d82bf166a2ba41c08b6716d236545a185750c7e1a74255827e8c7f2ba45b38d3513b224345898a1514ae2a441428ad0895709348b384ab1be60e344bb87f109f242d44b2877f0c961e043d5943c8957459c126863f0ce64cb469c84ab28262e7c739463fa2ce42d45e6806b1d321cd471c8e488703183c01e8cab06ce42543899098857f07cc0398de3097e006c023860f10d619d441a8831135e37fc1e291eb0d2a3644160856b0a560e04154820f0032130c26641f39bc612fc023801b14b22cd4574870f04222d9c5b48d95168615d40f9827f9d3a30dc4ec88dd058a2b420f9c2bf133253dc362916703e60b946f9824f0e6a3a640e941f38ad21b144bb81f3096a1ccc85a89a10c7e192c99687ab048e09fc41f878118891c3e00d860f007a32ac1b3870f10264894aca93730425296652c8b009ce724440354e458e5e1cc40354cef8e5e1cc40364b8f9b7e2dee5c7849500d926663648cee8e171fec64c44bf8036260c023860f0e16391425f807313322dec00b82e70262322c7e1839507c2014c99684fd07012dee4db8e0705ca09241c683951d3204a4739499980e61cb41268999054a2dec7038c9d85ce32725bdcb7b1be5381e762849500d52666126872d0f460b9c4cc4b7b85ca3a648dd4999849a1cb4724877f1d8a11e403544bf8c1e3dd44c18e45042212fc79d8e7d0d8a1fa43f587ed22ce2dec4cc49838cea260a5bdd20b0ea23cec87a86c509ee4e7c31f8d3922ce4f2a25fcf750422183c4358e451e761b148b3899909ee12fc33b881b265926664db899916f6381c24a849f0e7a3a7c0364e078e863b144e48e0696f71cfc3a0849513922dec1c649999dae1d0c39f899928453b5e24a849f16f601b474c87411d3f4f5c3d34e9993923a64a114e8f8f6a0c0a722c6c9025e33bc0cf91671a6e26dc996941325ba2ea2385cf750036183c01e8cab06ce21ac717806f21321c2c8b380e1255138be912821303be38048298224870309241c093cd0c8d381e172838c9bd30e5c6e6c8411b1f2ec440f4d7d84f6503a467cb431626285452b8a9115a215d44674c85825e2ef49e7946b0c86092c3f7877894b31b1436494f693eb09d41c64703a65a50e20a3c7eb20fe190a096cbbd049208fca1c806a808f006c0238059825a0162023c01b202e2c9400d81470cea4cb402387050cee18bc3818c851d1e206e39682471fba1df20a3c1471649101643589ae828f011c34e801b130629643f487ed0ff610145968e45165634d44fa8d7d13b2277c99d85172326206c481890d112a0b1471783f120ce0cec6a581af087251dc60389e903b2051c917440594b21fec3f687eb0fd2006c4c180470d921a7420292f70c7a37a421692b719161e041cb8b2d1a6a275c620881f165535f669a89d71882514a52cc01b0c26278687c8aac930721ac6e68834808f006c80b80468c672ea439f852100ad12fe85a8bbd0e5a4f2c52c8644808f006c5808633097e1fac3fd898315d22cac02392bf1d3a2da43da8d95186e35f44eb881d1c6e192c32084d90ebe2d8a023c7ed0fd61fa40238673265a091c255903d085a4d046c79165141512ae3f687e921ea41fc69c86370ef9011e5de8641273e1d4c2558011008e383c13c943e930712fc3fd87ed0fd61fa4319801b160227844c180170262459c5de8649085a19cc03984fc9307006c5808633097e1fa43f587ed0ff62784747864113063a7c7038b2c9d3f00643f495a09c0f4bdc26c8b2b13ea381c74f8c370f024cec40d89d90e8a38bc48181d51a962b1a703c7b527b21c8c3c1875f08aa2734a29498380362c0425f87fb0c661fa43f587ed13c23a3c70389829d1f006c3258673265a38244fa8b2c9c1307b4a0749f59656382461b93d913ea3532703c7eb0fd24c0c70349e18036278421692b70f2e398e996875293c31d4400d916721ea51e431f8983253204a47ee94230e8118fe27c90b5265a34e49a244bf8c66006c58084bf1656378c574863f257e2da46be92c9103a0e5c3258bbd1b2a3a7c4f08e6323f22ab24f0c2d90c8229ac3fa81c71dad18fe5748b2b13c21fbc3f985950b2e25dc1278e8f207a10b43bf91e50c7e322a747c5970b2a1fbc94c8e491be618fc3d5839727961e045b4881f138a304441f8d9587e22c4a4f0cb2b122212ac1739167177a1fd41f1864b1b2a0e5c5b48d7b104112ae4bb873309f242d433984ab14162784a9584c09c4320fc4eb8c41158e2e445894de39122006a4bac2df119a24444bb813122ce192427b8974897f378c1f1801b097e19cc3258b0112c2382461b8b2c9c13275c6208b09165633dc5634de3803612fc996864b1602) (ReplayFast.packedGroup 6 0x27fa02cca831afa362c2508ed723b616247be84cf00b23d82267cf7d1afa362c8e48589150612ac7be8d7d1b16128476b867923b632545cd84ce9efb182c6c54f619b1612846778ba89ebb1e0c4e684551b812a0e7ae86791b1635f425085890c1616e405b8f610dba1b6c5418011099d3d86250860b0b7202dc72291a29ebb35f46c585890a7d144e23f8dec8a1b144c28686f89ea3113c22990989daf162482b4e9f882e1f2c42d4e9997f23cc2739c72d1751399e85a8643097a06144974e218cf61e6c1e2883682eb1c940ba4e09868a0cc2703c35b1575378e6238057106e09e43a04dd185be37447df4bc98ffe2f226c8c35b2395362e4328b289b0b109491d4d7d90ca2d92673cddb19cd35ee7e688349adb215420b887a9acb06746c24d5da37213f462e8053229935660cb84389a6f0b6498383bf04da0e4a697cba3213132167e3852297930b845e4486590ca1fdc7b44a838db61b74009486595061fdc2c488650dae17cc6428c81187d321643285f30fee2782535c3ab1ab129661d58827058a0cec7be4865950635944328589190a29ac30484a12346296436d8cef00b304c4324914500b129ae3fb8a6a99ff183487c4c85964a1fdc62bc609187f43e455b4bcd8152192c2db4ba3835605640ae85b695071fdc541860d10260d9c5d18c732aa2039c4b584a1156d2e8e3fb860d10260d9c55b8ba315592f1e39691a2974718245418d6510ca43ec3fb85891ece128452c91a30cf216e403892df0e5a33bc957953510b92e6e3978ba896032a4c8458c56952b4b7c2148a9b224d2a0e6b288650fee1b5c36d8a8294b7162452d4a838c1a29ac87c8a59156d29fe05b85b894d718344f0407f8c1a01fa52dd3670b6d29662c486091ece12848d18679215e15bc2664a198c12304a39ccf8f0ef63e3c39c877e938718347fa49b79f96424a4d0cc01155926661b18c34869b1fdc20a834d1cd512965ef8ec503de01542524983968a4f44223497ba97606aa4bbc5250add25d648682828ea301bc03482e708e91c3e6ae883c8c672c641f88aee88eb11d41ca44ab826212ac5de44bf80a62a0a255d4fd19fd1216645917c89071d7ca34883e880b21b489143d98026004467c438195a20c661628ae8857f4514268404b8cfe47ac4cd86811732091c02540a5814a1fcc93f879909e220dc9ee8644814b1fd46f78bcd0f3620da00dc01b0252311c39f8837093e47aa00dc645090a1474052400d803640e400641f78c9204c41c28cef0fe907ce2aa8c950c9204c4677952a83c30d9c2e941cd86a22f1a02cc5510999003600d8047187e006c02386c3001a1fe42c785f90bbe503402c82d90fea120c0e684b918262adc3fa8cb11b1626da0e6c01b0d86003416c858f281a17e43fc8ba31e8e19cc9968649210e04c453581e10075016600d80470d86003458087f90b1e17e42ef940d00b207cc25c84b703ee1a54697803b05ca1fd40e881cd04960f8c255424b85ca51241c6839504ea513a0fbc58f122203544bb41f38036011c361800d160201642fc87f91746192c0f981f707c62cac4d08b6883ef011c00d86c3001a2c042c7940d00b21fe42fc8ba30c9607cc1258f470c9204c40fb8aac84972ba45958b691b2a26820fbc7f905be436c1a890ef090623d20f9c01b008e1b0c006858f281a3d1c32481310ff217e45d1932d28422c0402c891112ea25dc5748a7f173e1dfc3c087ab16562da46ca8e2080b3163c36185f90ff232042c787f9192a1b0ca0685f90bbe2e8c7a3932d0c9204c4a04941f08ee2ea2023c01b00b2006c80b81f7156e07cc1c083d90496011c00d898306320afc70487a6857f006c02381f303ee0e041ec824b06322afc1f1860f0ce615ac24f8521099a428c25684bf0fd6190434e82be86331c3c3f48ce4857f30dc4ec89d71996265c5538ab11f622ae42ea8c6f063226ca125c01b080a0afc12586331afa1ea2319c67309e24f3c851903d085a2f7414f89770e661dfa125c2bf05b2092c39a873312ee04c44e186c50d9253dc81e829f1736322a15fc72d0ea2092c3cb932d24ee09343b893cf0859092e95b9341057e520c216932d0b2e092c9e743d983ee2adc1c081f703e6011c1ec86950c662afa467c2d9210e515c3d3470f8e821cfc0f281ed093e1f5a319cce50fd61fa400d860f12c20d7c02980550ce615ac24f9085058218cc39f84cd041e19043c08ded0d3a4fe415482270f6a20f44eb8e37157218fe3918760897f0b644db897a87b31d44a3c438183e6006c1ec804683ef006c023860f0e1612fc0fb42bfa56e4d04216932d0d921d4a0fbc1f305b2006c023860f18261fa4484870b03ee0afc5b4860f06ba205c43582d918261fa448487a1257e2ba46ca8c3713ae3104964881d072e192c94b8d6123f2079c09889770fae12442b584ed0a5d0afe00d860f18260d7440b886b0fd651e44cc8673273e0e020fbc2d90c1e304c3f4890906ba205c4358b6683e7011c00d81f307c6378c38784bf057e12ac4358675106a20c452c83c523d60dec29081f70c8e1fbc95e92ca857f006c02381f31bc612fc38783e3080a2ba459a8abd16d22d0c2ba863f14320afc3c088cf256d286634e8b6907c610b403887d31ada4cb41238a19057f1ed415f4a198f021de4467c721119d1c3e6f181f307c6006c023860f1306))) (q (q (ReplayFast.packedGroup 6 0x29415f858f0ffa26a45b28c0f0bb624bc00d8c95263203bc07880d500da13cc0fb8e2f1559303e3fe858f0ab215440fb8bae97f331ac57049a99352213415f801b014a163c3fe83d916ca2fe43fe858f00b2036467c892f1cce547c25e49a9857e006c052884d1352163c3fe83d900b22d946078cf981b24022650c35b0439213615f801b014a163c3fe83d914a2213264ed0b119421cfa528c58f0316061c432892e87b3003c1ec49a98ffa163c6f7879b048e0f148558b9f135237cc67c49af803231724d4c7fd08464ae40098cf8909b1f445d740a580b20294131425189ee1fa43f589d50efe35b400a82508d4f02a470243a59f2e519c1d241f3a6c64a6a052c1f300360afc02c804b1d321f2427b8bdd259e4b44324914f025204c402b89af1351012e42680a51e62323c211804b0d4d26be39992788d571f246d440a5909a1f243558854809704bc94c804b00d21dcc64e404b80960292426c7eb0fda26bc6f7884d1c611aae27b8bdd259e4b446f78829048e1dea0f9c1f300b2185c5b88b6b168e2ce45ae92830d56429402f89cd08aa2942615c5d302662e3e0e0821287ef22745d0888507ee032c1464373823e0dca3eac7430faa4fda528c78314a1266e05a9320914f4cbc3a187d583ca4b3a26dc12929fd07ce9d5801b057e01640f987ff04c6483416f8d5d0aaa2d9455d8b2909a22e3c3f787d489a31fd46ce864883e70164131801b057e35740f9833925a62b5455d82d907864b6405a830b03ce07744cd942a83e701641318b4715da2dac5bc8d8b121624ac4b38abb03e62b5416c83c31b4d07ce5b58b2915762d7402c8b390aea233c15f801b1aba14c458b8a9914ba287416281f312c625744838eb316ca00f426883e320ce49ec4fb8201114e2e1c77088830f0a123426d851889a330ac42e85550ab2153c5c784d113361f54a0992dd1b3b04c467741f38aea233c29882bf27a62d940f983e320ce0a0c10081ff019630a415783a7086d362e02c82631b1636726d3cc5b16c9367656a83c305b22d9462d8aba9b1701645a38b39058a15d44d94d5d8fa21a9c798429b89620a6a62dc1eb250907ce615885d0aaa2e3c325899b1a46504c24581f2971f2ef43228cef171d30ae3f587e90faa2ef43218b8f971e04a462346a7825e108c42e87eb028e19fc32144cb85ae035c70443f7914a21fc065904285371a9c7bb401b80b200340378073057e016400d8b5d168e36c459c858f18b62dc4615841710b221743e5908b05422dac59490a50f06273422a8dc109b20a6c6e88ceb22a10a6e2c7841710ba1f2c5b5878300b22ce485289cd08aa370426c8649021e1eac31f89c5122e35e44e5829b00e601bc8458aed157612ac581915922a246e4166822f010a177c2a184cb07ee36245b244ab8b1e286c03984ab00d60b948cb8b649857316c15f801b1b6235741538c2a9abb21ec42c4c5b80362d1c62d87cb175e2d943968793256d316e62d82bf00362d1c2c78db100e62ca450d8d5d2011339e3a381eb1575316e15f801b1b62108442e829b054232345a3858f00e612ac5b28abb192a26a462d83c50f3e5502648cc4112320e6c9144c5b933650e250dc4b72381006e14080590c2e16fc00d8263191a1aae5b88b6b16722d7454c8a5d0b7e286c94190a50f061a9c35589cd111a11544a68f811b8124860f48056919f1aac490401b80b216fc13182bf00362c5c2108863077a21643f688ce803716fc02c801b04c52f2e16b9360803710c403982bf191a10845b28bcb054232747228b2900362aea5e5ce2308423234039885d0fd21fac3f684ab119e20b41e3882b078a04b49ed91bf0e8a01ac0e0944903be0b02467c4cf13fe266a00dc7d500350afe02c800d057e36ca36bc02f1b4d0afe15f8c8d0dae016413142bf80b2003415f86d70d3a016430b8263119e286e5b58b7116722d1c5ae8b7925061e0c85289cb139a332c22a8f771b8212c45f049b188b611848f783c904fa056c1ef48cf90c6105c1de8bcb1069143e2878a1a90971ffca7846db9922446a15fc059001a0afa31dcafd0bd22be215fc6dd0dae016415f8263084218ec5b286db16522aec3f4884b03d61d043a18e23093e233a36dc2d90fea1b6c8eb43dd83d60d6c01e83dc8db704c464e8c5b10f6478215fc0590dae2de434e8b29143a29745b58b5d15aa2d1c58b8b390aea1c8c15f87830cc24f548ab86651b3a272c16582c91996144e5f68e82857f2aec5b286d700b2098c210863b16e22f2c01e86d700b2098c711884b192a1b6c15f84950e5e26c45dc8c4709a204a42898646857f1b5c02c82631bda26a409890a3273a0afa5e9c83519ce20c25e5c99b0c622f2a31dc7f30c762f4c9654d7d966634545a048fd88be03cc22d48659efa19221fcc7ff084a082c170833680b321946c583f900b223f48ed8e731af935b603884f722a130ae6b6885c95074b4c56a48fd9dae362a02ccd8b00b221947ce8b6487f312845b240599b1601642508d7c80b32a0c6c58d7d1dae19e48ed805917521cc433e85890e5e30ac1fc86491efa451430584cc87f3026430585b887ef2c0c56a8b6b1532297450e92f524d649241f183f707f208dc42e88850f5623f445482b10ac21f7a7bec55108fe31727b0d25d030e2172225c36108952e6e0f2907a93ff1084a5244cf825a) (ReplayFast.packedGroup 6 0x51e4d487ef1d2900965b2812d00361b1c03987c904a2009491e930d09ee01c43969291138e275445385970e7a4cb40f9412d89ee1f2400d86c717ba4b3c7318649291a532206fc01b0d8e03543ff858f014a037c1ec40f58e5a4a442ca85972a2e1d0206ac7cb2a6102963fe801b0d8e31dc49785f70e1a42d425e404b814a012c038801b0dba2dac052804b025a2dc43c180590a622ce454c8a1d00361b1c30b8b470aea03d4a9487ff10922c5c42a8b03000e035485b89af15aa0b0c4e589cd0c964cb44ae84551b822aec1a181e717c234cc18740f595da016459c8b470aea02940258b6b025a2dc43c187ad0e46006c36380f516060b3446e9155133e272c325884d135e404207ac05916722d1c2ba80a500962dac0968b710f061eb400d86c701ea2c5c207900310b2216c3f585550c82134432582271a9a2f6c31f40f59576287454c805916722dac052804b025a2dc45a380d5058a2b5411f878300361b1c0a389cd08aa2d946e081eb165213642b49285210e19cca5c92d101ea1c6a0a3c059014a012c0968b6b16722dc411f8146825b006c36386ab20a1012e09680a500960afa096cabb09762bb402c8b6b014a006c4308b710f0601c4363812d139a11546e08b2909b2136c0038ad506862d9442993210fde54da26dca1d1532016459c8b6b014a006c4348b1710c22dc45a380d50f061eb425d8aed025a273422a863f044e2ca416186c7083e459c5b291d716f6081ca93412d8ffe006c4308b7116d61e0c4348b17014a01c409693d51a9a42dc56a864b16060d0c922866d285512ee55d8a1d1532016459c8b6b014a006c4348b1710c22dc45a380d5058a2b541668b0305862ca45b281eb250a0efc84384db093e1fbc3f587d4828f01c40968d4d1c36192c1cb924513fe50aa06ac7ad0e4615d43c1853100361bbc4d988dd22aa26ac4cf89cb0cd619a431f8e1b216e21344ab83ad259e1f7c5d081ad11d22f8a052c12d00361b1c79880d5014a294471640a5825a3cc406a81471606029457682cd09e6016459c8b470aea2dac39188dd13962dc4a7393a281ab04b4798801b0d8e03543fe8f61097503565b5801b10c22dc43c1805910d22c5c59c812d0d8e2d1c2ba80d5160642dc4e587d10e4654ea06ac12d1e62108c097801b10c22dc402c8869162e2dac59c86c70fa208fc42e87eb01a927fe0ee9284935f153c2aa807100361b1c94d95150e3526a600d86c719211b7636e8e2c89b7006c36384da909b006c363943690931ffc20f88588e071e3480c46dd8bf62f5a26dd32d0c82136c321414780361b1c211812f1cd2051c3f586730c851aae00d86c70956216433a8bf50aaa4a6c1bd8d1289e7006c36384ab10b219d40c392b5179e51aa268c72300361b1c1c691ef076e19cc56a8641058a136446e899f1b8104b600d86c7025a1aac34d805909a213cc59c8b6b168e001c5768b030aea1c8c56a82cd11a627143c18e1b216e2aec1cb8b17056e0d5420b845a8d571ffc21288588d3738b41538d6e89e70164268801b0d8e04b4210885910b638b43f587ed0ffe0a841c6839716722dac5a38aed0aea1e0c70d8723139a27144698455058a370456a84d9210e19cc32044d189a22dc400d86c720a11346096801b0d8e108442c8b7109571fac00d86c70cea2f92096c06f00361b1c4348861025a163c5b58b71162e1e0c25d810f09562c0c85b9249139a2bb422a84252a620a946758dc109b2454225dc7fd0b1e006c363864310ca1c342ed44ab803604b43fe86c708422ebc55d84ab16510bfe16481d905fd0afe3fe858f00361b1c2fd85da825b016409682bf0976133e0038ad48977006c3639531054a10943ff8bca857f04b421287ff05be4de455d412d80b2006c430886916722dac5a38aed16e22c5c2ba87230f0604b458182cd1fd242da096cb6b00361eb44308b710f061c8c4348b1715da016459c86c70842459c0968849047e0afc8db89cb139a3ba422a82c50ebe2aec56a84d9210e0efc33987030c8201ac0ee9076847f1c8c16182d91dd22b544e593d4825b2d94210801b0d8e21743f687eb10c2459c096829d071a08fc1258d3904fa1e9c290864084971fa43a0423f80361b1caa584bb0e0504b6210801b0d8e21743f6886122ce21a4039823f09761c0c996806b025a079412544bb84f227fa15fc01b0d8e353470d864b072e133a11fc42100361b1c42e87ed0fd201bc03991bb00d61c0c4ff823f27fd03564d78474814b1ffc36e8dbc8037016400682bf014a006c06a84bb13521ff42c7805900e200943e484f718922e5c6b68127229e1a6ca8391aa89772d7402c8b3901aa2dc400d80a516d612ec8ac84d91eba429225dc0a5109a012e25c8b28803702943fe801b057e012c25d86ab1d3112ee02580a50ffa163c15f8da909a2156425d44d1857e02943fe8da900361f42025c0a5057e2d94025858f0ffa303c25dd1c11651012e15f801b009635720fbc12f18b903564d480a50b1e0afc5b280d503ee46f46b784bb09ee1cb47b944bb857e02944d48b6501aa07dc2c78bc900e21ff400d84bb175a48c427484f3292912ee15f80a513522d942c780590972154425d864114562ab20fbc7fd0b1e483416f855509a103565b293191352029415f80d5237a4b7c5d740d596ca26a405287fd057e163c60785db0bfe)) (q (ReplayFast.packedGroup 6 0x14f42724baf8d521a7c578801b15c92eb676189dc972f3dac5784b7b90e2181440b4a9b8a56307a54ac7f900fd29fe2948696915f18144574a51801a2b92516c0510d2d28ae5ba86a316a927fe7208b7493e32d045a48651167d271e3548c8717fe3dda4d7cf01003603a24bac781103d03a64ba80e9165d26a677f916f26e1260e57283f1161d25d60748dea92af2c6432b8b0a92a31b3438a492f96ea434441e48fd9f8644ec1c748e38d0a35ea453c81d1042142c09f91de90a3333c1f8897513b1213e645842c909b377c9b8883e8fab2b3c5888ae707e20a0a3d7c5f30b0e1fe47918c728f3718342c68a7e8dff00345ab46eb906a1e6c6e946e583da015a36ecd3516c11b1e59a8b4f0c9a2d62355ce1916aa2d7c3268b3a8d371b2c907466d90d613ce4198831078a374a26dc72b126512f61d5957e89533f6484b8d3924011206256909c88833f6c061882d1fa612742de438b831a0f62102cf1711c5025e02b8c471bcd00e63f887f3091100de1b0803d006e025c01c80b509520e2a01cc0390c2a0d8401e8204806f00dc1b0803d071655bc16b84132152472a1c5c4f300710c061b08c2a840b136c5b24097807a0d8401c8615006e2d940f5956f02663ffc9938441275900e601b803d19a619b42918037089600f41b08109016a334c25e80c3012e00e4336819d040a1a6c01d848108fe1aac77d80131ffe0adc25681930152425422682232ade157c0f3830906022a6c845829d00ae0e2c293877b16ca3a7461a8e5716862d645748b350aea17a44c186ff271e2c1a355c641228e425234dc5dd096e5022336c039006e483c0398037089606741b0803d0cda1c2c6ff8f5108ae47e466c466d806e00f41b08109016a2d94254d56f19de0b5c6c84039807a393401b844b033a00f41b08109016a334c1ec820528e600f41b08037089606741028cd307b2042405a84bd0cda00e2102c1dd040a004201cc03d06c200dc08480b5018600e4886956f095119b61ec8019002616445168fff089a498c10d4545896e12d41ecc6e500361baa04bc545006e00f41b08109016a025c4a8844b033a12d400982b707b22a6c6c481e116c90f6601b844b007a0d8408480b5012e25440ce84b500260adc1e688fd10da0f6401e8361006e042405a809712a2112c0ce84b500260adc0994545807a0d8401b8109016a12f404b89510a8a015c0f382b90265151624884d289a314b434944bd86c202fc223c1a3042d0cae07484d10b4903a62bb8575167d025e0ee82db079a4a1201bc0e906c200f401b807101b2035c0ce956f21d6025c00c9128812f03a41b08037033a085c05f80a921d6036406b803d2ade01c484a81850316025c195844d09a60c040f38309095a42bc23f80570ad614942939369071e566441b8e9d16ca30d472b8ae9166a2d645a185e90aea111c9c793a6806f03a41b0803d006e12f426d8c1316c900de0748361007a030c05a80bf01c600dc04b832b09a612d425b8fb701c20adc65b4037803207748428cb9002200dc25c84a88657025c24883c900ae0ae419540e9807a0d8407484db09e718545b244dba64255ba268ce190c9a2d52195c4cf044611641958212899f01cc03782b704462a6c22c4037806e03840ee8207044112f61b087ed0fd2472c26783610fda53a43f491cb08a612f2267cea516c912f66ff8b64897720c4293871e8957153c2ad871c885318248e4434399fe00fc128c0c506be18348ec810c847f15dc5ab41f390d620cc41886891fa5051e4868260825b213c428819081eb1fb400d877f039e38a48d4807300de47d206fc72d1fba1d140f681e5235e147c02b40a582be311a02cd51d245900960128b6516e2016459c8aed1652029400d8b730d3a2dac68f89d9132e27043d782c50e463ba455d86d90daa3cc415b85ff007a0d842918223095a07e43ab40a595aa0f3455d81eb06aa0c2c3f8885280b32dc44e080590c162ca202cc67b0036424c796924f24d24a2c0a98c46809705b40b58320804b1a7400d8b6516d62dcc5b893e913b2275c4ef8919112a2aec59480250d861b147ce8611007a42543848e231dce133a012c90300362dcc58b93ed15da297450e861710f22d749338e231e263b9c59c8b03072e457456a8de106da4b4c77282f905ee3a8c044811f0362150c73a401b80b2003400d86c700b2012c052807100e61f2427b812d04a2217442a886903e610a4003802515a90296052823f00b203d42558343000e2b543f687e91c0e037c55d40f5814a006c363804b047e016442a88590f963cc4211800715aa12ec55d40a580b2006c4308343014a1fa43f687fd1576001c56a8e0701bf472c5b240a5803621841a1805900961b1c052925101aa037c798800715aa2d9498280f4814b012c0a38f31097a036405244bd803621841a1886915761b1c0a38f3100b2012c0038ad50976217491e8fe30302381c25e864329c61fbc3f981dd061644040af9510897b1c342a2950e89772d9498289f0828f006c430834316062bb41668869162e0f945b8805900961b1c03787cb10ba051c54d829912162aec25d80a50192342419c8a95007a03bc9af44bb800e2b5465083d983d62d921a1c04b191a3a6215fc1ed0e8108fe00d86c70b1e1ff4716869b07b2062c0c38c77125e19242fb8f4683e7006c363858f2761) (ReplayFast.packedGroup 6 0x11ae1b4800d0c961f142e5869110be03a40668e5708d628345448b0f167e2d5c2f483f125ae30546e58ccf13b227744868ccb131a17345f686f90a6a371a235c369001a192c3e285cb0d22217c07480cd1cae11ac4b3898913ae274c2f485cf0df603240c98dfd1612435459649d3961a43545a5446b858a003434885cb10be03a472b87c50c9624c42358a0914962c345a5833b10a224cc0de86231a7a02340b880d108e606e4756446b982a0b141b4800d0c961f142e5869110be03a406688291b96122c23589330e421cfc589446b86d2003432587c50b961a4442f80e9019a395c235494b92023c246a5446b982a17a49e98f151b9624c41628933037a188c23585070a66262c48690311e6114ce5ea86f9023a14cc4a540cd9cae294c5088b4d16222b9c5a08b6110a20b1419d8c9113a60fc484d8ccf019a032c0dc88ff13ae3acc49881bd0c4604742398e748b9737fc2e5909115bd172e7898e790f8a003434881cd0c9637fc5638dff0b962c8c1b38a4314022c845848b1f1ea2403c5964f51858a3a1486a4f3b9216259c815927a9e6324c449981bd08d60474464893b091d3c8e211842100253c4e6ff8b1c9cf339e43fb8dba9cf300342e58e568f8b0034348886d0f8a37fc59047c581460034348886d1b5a14b41de87c507c6103c2048dff1cf2395c78989d910822cb2789c1cd15be3c4c56385771b353c4e4368723164a300c593498fa3de21b44c74f018d46356a77fc67d00193bee1c7945902ae015a778c6051cc616dc74480bb817601a2773c3bd07192ef685a8bbd00d13b5e6a088fc865725749dd8b2306562c72766c7fb05ae0d1c816806f031608347de4ec3842252f2610c59518413a9612794ae9d3319447868dfa9d2b1c947664e698b1a162c03487ef2159399ea0a8b709cc746d490f4e458e821cfc0f684a300ad390606286870b6d38be3518b329c5b2da45ac86a3169d38a60c690989c4710340094c338b2e165403441a195ca1934573406d90da30ca035c86f034245fc22e406980d201b403580129c13048c3234e07818a16ea6fbd1ef081a117a6f7c1a90c22112a6f6cb390cae2d4a6f5c86f183e11726e8cb710e1e2dca6dec3451e7d36ce358926c97ff287c5ff8fd09b53476ca5b4da79636006c5874d9d923e2712698c03d1de6036c69881832279364600d8d910ef21ddc8d48055233d364600d87950f2e467c8d4877e9b171b8436f80129b13476ca6c4d6d8d0a20d26b0c7ed1021357641e829110813516475888102364e5a699c0130da244c2689c42915bd34262798c470d160f1c41a4cf995e2416c5714cef86b221c440b4ceb86be328266cc72d0f2620c439f852917dd334e5348a991bfe29f265cc4270025301641a868b00c52a4e96f88570ab62162547c52b0b6923d6039842c908b0d1c18645258b6a16dc29587cc899719ec00641cd85b20f0c1af907506160c3400680bf016a132c1368057039a20cc2968834839b0b641e1835f061a02fc83a800d016a132c18581c304da21b442f81cd108a01bc1298b990a4a1ccc02b807109de3512422c2d9026a322c2168d608a4b01b40358069001d132e16c83c3151d073642f82d907860d7c18680b5017e41d4006830b0ff630140e1826d11ea015c0e684cb0b8e311c3978328899729245b441cd85b20f0c1af830d017e0c2c83a800d016a301413680570ff6070c47a886b10be32d472b85251526171c0e682530e662e648d384ef0eee1eac2658d6107c62112265d04f099604d2602c2d90786423c1c9841d02692a4e3fd82d907860d7c18680b5017e41d4006830b11da29240f281ed188e23d464f872f0a3e40b406b81351ac240d41f190070eed14961af83c320ea003443582d9061632d4074885f1cae1fec4ec8ccb0a4a339452481e502ee40b406485cf163d14964358b5913b225741af83c320ea003443582d9061a32d4074885f1cae02a4549852516623bc459f4a9390d60f0c1af9075001a1b1a292c9d7126227644ae82d907860d7c18680bf01520c2c4358627021e0e4c64585c7038609b412991a700ae14a42928a93180a18546fb4c058b4a2c72549c5e71bee32d49dd4a8fa3e2423a539ce4d0a45253e16c83c3106620d46018c470f3e055c99181e52611249e3fc886706e244cc00784190dc239da375c50d0b4510ae3c9872d1ec9004600884f285170f0c956403b973220da01ac539005b288c37d4013801e3cc2008cbab0dd5003e79d802d051632e40098011001e00d41ae8a92805b334c91a8cb9180a00ec54780130022003c4a78035124e00b47db8cd910d644ac79d842b14e632dc05483670c26042266ccf3b007632ac547442b99a632e41a8842a99a700ec5478cd30c1e492a669c03b1a362a3a65cc03b202e2a3a545cfd10d662a2a01dc6ef001e0044009924b007600d430a85228857004c008800f0ff623d416f842a996f0fc419d82c5097932862148c6499231acc69e4c8d8d0a16da643c6030d0a3c7263bc797231931ae2dc85291b6d2e3e5c7822498bb2cf43308b7498930b5c8e54c2ba4b616e24bdc35f05ae354479f818112f5303e2ac84d497eb0b5ca1947c189be1f043af4a1790e2285a5f2cd3902c61ccc2948479280e015a5edcd390e661d025ebc58b093616ec69c874497972a2400d8aa08a7b000c0449199037a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd7c306803f04a2357c4a5817f0f362a5407089fb05ba128c7ec9579061d1e6e4a5835f0c1a357c0bf879b24aa03826a3cf8f1a8d35263288f009a8f11f482e877692ff084c4bf4147828e419a522c8350d1e018a1eac3d51489325e30680e50cf63cb4060803a805b1aa44ac8c1512ba30446308989028a375c6ae802c85ef325c17b4cb384c20eac71f49b99a8e33da4dac0c31fdd1f5e1ae858900fe183406190970fda4b64a16830e86330d9c006831901ca32cc00d8d4916862d6495f8b250c12205c43b87d70c9626e23ebc5890b6a16dc24e926909261f3404c8069057200f40edc1db04490c6618c800d0c0a22bcaab8671102e204c3f687fb25fa49a404c89b526ee47e43eb849700d126d600695570ce2039400d8ae910e2181495f858916ce26d4320869d16d236566ca92c51b9926d67c78bfd0a9200f46ee431981ca2d9c00689b5275e00344da860501ca22bc95f839701520c6480b87fb15d2057c568942307c20b141b38275204a089419d803d16110c66609881315a20ce41a88319204926d61cb801b01ca4afc0068b591966207c4e28c11136a35262f987f91a92204c1b18876936b26d45a14cb381ca2d9a654cac507e22b625d7cae7175e2b8a072c0e500192df61ae8b7c81cb039430690928357057c13c830907ad039607292fd0c1a3cb2072c60d205621ac33d84050b1216d49348129025e06ac81a80e5156e37f459240e59e5a19ec2c485b524d20394073902b10d604bc2028129035632a46599098a0771a7442850358946311c8f6502b801a18344db498f90be448c6d6840f0a5a263a424d1e71baa1e7c83840cd900e342406691e6813f0b7c20f884910ae156c92e87d123a20a847df8395078e027c09a501990d63422151c2a3042140564038aaca0231b346b7500f9c3242e467b4f3d87f63cf26cecd9d0c4d40263e487cb0025401e3989256a00730bc42f85349137137c44d4ff58d12307a735c01301ae104c7354e2f9c5e2cc27f6cab30aee2aba7f1cae30afa2b927f0d35d1679029e05380689fbf215c0c78854839f055c82f838f039e094a11fc23f1679205640a8b4e9f9f1fdc43390e89f9b216420c80129df714b469c8efa9e83218c3ff8d631b923d7442b4cd78ffe335c8358f409edb06a4308871e923b0dd448e862a934723dc4d144d1906a13444194f418da2004a602d06f180a34e40f94bad975a3db26dad133226a36d40094e6195963984354801b15b126b64d69110995721ac655442b88563d027e5c7f710be39f27e3d07d0c4d3ee683e86229f6f33943f487ed057e025c1ea82ba9f63063c1ec4fad90d607cc7c083d5188d3ad64188eb510653e8e39881ee9b332e5c6cc4f9f85b60b740344f9d9f3a0f4c1ea8c471f313e764308f809f1302fc7c44f999ba641127c4c3450619037e4a7879320de300c004816301bd3e0641988350f3e374a05cc0b900d10afe3cf82be9e631b447984f7d8b3232527b9c85f1ecb39dc42b925d1ebb156c1ec4f518c1e2c72621c86d18851e663f487ed12111b96372830a8bc71fe45cb93f685770d7c2f1429988ba118c14c82ba88571e644188bcf0a5210aa798c6d30025247647b891c8e271c4c64581cf05cf0b9c0344bc78c122f1a789cd870aaa1de2786c24f0e5a1cfc6978d8720993c26396891119623b14173849b00d13ab6786881c91eb01c447a4e7f959a2b1456c8ac115962b24359865722e939e616c83929ceb0b347e78e549847308c4e24d2f8fde32463bc85550ef92f563bc877f0a4213ea13fc27f199d2e5e2c9859100d1274e29485b880eb106c03a496d8182058c2db494b8c1a0d7c06181088b972cf41b28ca1165914d62e58535167a201c82a8609101621b41b388130fd600f469780710a2632142da453586ce14d23e2c00d1cad14d62cd800d0b36350c4d787c50b96395c29a8b1b10da37fa3e2ce97007a1fec3608b688a6b166c218800d16ae350c5a58ad90b962d8432685351d2e1fec57882c50676148c06485cf12ce25b466589b3121e262c5b783210df610cc4a545238c2a00f49548dfd002e44f403884c30a45172e4358fb28a6b4a4c1b38d4288d70b9c8694159900e033600680e90d22172c42f8e57039a192c0668ac9159e2b345658ad90bd207d44ec89dd199626342e786fb0192450456340cd82b2003407486910b9620b442f87c50c960da423580cd13a63a5c3f6853493a7395c5848b1f148628045908adf1ea22cb24bbc393071a061c216453586ce00f430a851300e201cc21690992a660e3a289c977212911ae1b38e5716162cc45708b2f167a0cec1628b1d1922214401e861503f203240858e7f244905660ac800d01d21a442e5885f0c961fec74b93bb163a395c58f8b23148628045908b2d20463aa44ec89dd05960b244ae8ccb131a372c832851282b3003407486910b96217c3e2864b02b21fec74b8b1d1612395c1b48b1f16422c8c596853503eb1ed482d415986ce003407486910b96217c72b88290f8a0734325846b16162ccc5988ae1167a2cdc86a885113ae032449886230c4e13640878b1d209a4aec74b803d0c2a37f40fa87e90212056404b446b801a1a442e5885f01d2395c3e2864b06d203342358add15ca2b8c5788b970a6b17a483489d913ae27744ae8ccb126226346e58f1517da06f431190650a65) (q (ReplayFast.packedGroup 6 0x1fdc07a823f0d561b0477a82e922ba204c406833910ce2af416e89cb121a2aa47f68aa71556370c3a6814285d33bd4360823f01ea1fdc05c80070f261e04396880d10ce0ba455683430e86122c24a846b0db62c3c58584cd16211b6e3558abd156a1b6c4138dfb15991b6e4e5895d1562372c55744cd96322c3436d8dfa88d71fd42358b9725623b0a1a1c7f7000e1e5c7ee873d03de3df41a187c909722f748a284cc8687005400c92b1001e4ae41a142e981721b043fb8ef5101a219c3c9800701ea08fc3c0872d0fe60b941738ec508ee122c24a82e9094a1b9e9dd86ab163a2cac9328b0912ba272c4138ac6894b393c2ed42e9800e1e5439680730f9628f42528ec505d211e481f441990ce1fdc1b8885510b21f2420c800e847f08fc360cf75155914164338eae89873a64590434382424a6211fc0f50fee02e40038fdd0f2a1cb411f8867155a18242508bc71d8a1d0c2c3858b0182070c2de8d3902ae3a9428284cd233e130c2ac877e85bb4e4c411423f8fee2682077d135084e34ca05cc0b90fee03bc16e80f481ff1a1c77840f5a002346a077c34305b20b5c05c87f70f2e3f74396823f06ba1b040f588131d2e345c40380ff01de03e41898cff0e86055497b80f50f961f24096924a8a9b18342dc423f81721fdc11f45058ade153496f9222868f28c452a806886871cb405c87f7121208fe6728aac81731e544b080b883971acc57183f1161902e67ee81cb017208fc1ac8c65068508fe05c81cb0f2608fc43b8d17134108fe67582dd155902e60e58793000e1e0411f834710ee345c05c880e868f0b7405c834685bb0d747f9423f8dce0b6c16e806908ca0b5c16181cb0f26001c1ac823f14422dd45308b0516762d5457787b50aee203c40988710bce2e4c3558b5f13b2275c4ee8a2b12ba2374498898d0c4e188c37c85a50b461c9c04485051d0508fe3ca86e705ae072c3c980070f021cb41ac880f102621c42f386ab103a272c11f8263100e1f3a404ced1156908fe4ae85e7047e2cf42d280a919b62afa373c1cb0f26001c3cb87950f021cb4a1986e68f9f098c6a18aac8dcf242405c880f10ee0d1e29b8aac81730d641a380b887932afc55e83c90baf2abc32b8ab283971e4c7ee87810fda1fec3cc81cb0c9634e40b0830d06b226a455f8abd07931ed4a1e41cb8fda1fac00387971fba1e543c9878106be420c39e8e070fda1e64a1981ca84c71aac72b80e9048234d485e8fe0848330dc3558c4483971fec05ccabf157a1ed442689d718822abc8c88ab2800f1e5c7ee801b090a001c0e5826304823bfc2c4943b018a02e439e85b70fda20241874263800e072c39683c9280212141318fdc8793072c00384851fba1e042eb801b16e62c0c5ae8aed0f6a2e4c4eb8c4121c60f2459c46bf98ba2d8205cc72d0b12308451880b884c7098c1e4d43b09422ca20e5c01b0f26001c24287971fba0f24006826316722dc45b98b0316ba2aec56a858f0f6a19841d08e670e1e439467883610d3a0f8c57687cf1e7e519492081cb00d10f262c491db018219f4879860d16510ac640087cf21de01a20a8c3fb25f5001e00392e51fb902e63738068800f02e419c815109ce1214396800715aa2aec4298b28817305442738b39168e1e043c98fdd0272006c24284e702a21afc0188797265a1bbc3ca857516e22dcc50e8a991606001c3da8ad522e22c5c0d383c910ea02e441e89d913ae276c6658c411af21c0c7cb888311f625541588565096233342ea85e7019202fc1ab810685630ac43ef40b99532287400d8b730d3a1af435d90b5114a0e944e28c1117262bb416b8341017121d61008abb15da07ac9504127824e01a235fc4e7090a2c0c00d84e716e61e043c9801b090a139c5b888750f2e1e543da91710d7e20fc4eb8c4121fe2c5c5fa8ad48d7f139c00d87810f26185c24286ef16e21ed48b88fdd10ea1e5c996879507fe0ff452e8a99162e37a44e28c11107a1a7485a8e8f0d7e16fc0038ad505ae0d041e480b9a10a02e41864e8f89ce3fe40a88b469bd3207c87f839715aa362616b8f8890eb2c0c5b98aed059a0fec7478b7282a3139c3cb932d00363f743ca87930b1e1b0c9cf86430f9a05448ca88750bf61c5c2b68abb06c2085a610c58909f2126c6c44bbd95ee2b2459e8fe107423732273cfdd25ca0032242cfdd090a003497284e6890b006c5b984851bd21b243628fdd02521e5c996801318421e4c34e8bbd16e1308661092cb0c8d37a6242869d0f02175c2738b5d1672438c4e28c11003634d45b94c21a53248cc5ee4bbd8f0213e43b882e7072a0e4c1f18de889cf12147ee81290f2e139a2ebc79316e1139e2c491db0c8e3f9c27c877105ce0e541c9927d1962063c62885d707b112167ee812900361e5c3c9878128a2003424292991d4a0f8c1cb81630c86163c5de84e716e12ef67ee8129090a3a940b1864509ee006c3c9879728a200343ca91ef10ea056c98987190b2f18442b644e796e64a3c6e644859fba04a461082e70f2e1e4c5de84e700d234e40b085970909139e5de92cf09ee19240ab813100ae139c03442e785ca0b9a6eec60b2391357e0d486110e2d2a562fb869a93f71a7469a497b8a5a117422d815d04ee015a4a5c49500d11e6e06d8353007e44744bd92a88cfb030433e85b682ff0d9c8fb40e18186) (ReplayFast.packedGroup 6 0x1b3c7ea4ac38a52427a00ec3f500392aa685388208beb17d460b485b825e2e523dfc57d0ca2385c2e644db8db21b540094413859e136a208c4110826004a1dacf3110b506161da818500290ed69d481850269096e3fc800d01d21fdc3fd87ed188238dc40f881d15522b0c1cb814d0f7e1c8c31f89b3059a0b14168875f044e096c0dd81490a122b6c5068a8911420ed4478843104720a044bb4adb8a12195c2708a81148e28145ce4ac395c246445724aa9966e46445a84a9b8fd6555253ac5fb16fd298635c83f5108128f61d58a069477075417b4a318c2640a2515ce69234528863a08e4503da079407f4a1b94be01a24fcc1c103dd21363518d6b1ed505264269017029121364268aa88f3718043cd414982922bf22b7c4a1177215bc649874700aa3e8a4f1c42918011ebe3d785b8938f21ac34286050fd616d441a8a9b106118ee30a8d968293271c57b800d02922c1c3fb89eb15e9052657d83650dde1ed4351883d15ea27644eb8d431c16257462089310c7621b40a48b04938f0d9450d484d86ce21344e387f71a4921364268b070fee3a5c57a484d960a213457e8a2115f60d9c41d86a31ed6565c4ec89d70bce18344ae8c411262052457b49c7960e213457e8a2115f60d9c7b589d919962bfc57a8ca11f6e271a426ca2115f6278c4268cab1609213630983671032213457b8657160e2bfc3da870b102626a43cc939321c92136582861315e60d9c4fc8a7514763ac45838aff0f6a1c2c67f884d15b61fe43cc89d915f22b0c486857d05092886510800c87af183433e836701ca325c33d90931e5a296c0d583d704ea3c14112803d1f1d28861b38a1b95fe328457a49e386ce2fa24e3caf70c2a1bbc87c880706ce1fdc57c8523220a2c1a4dccb0310c220ec7d98af492971ffc4a549a182be2e6229ec4ef235d05264fc85770c9a169441081490b46207428a8a7504ce2e844a288c50c4611a46a6805d8aee189c311853d023a0174272499b83d2374a4b2c7bd07e620fa4afc0c902dd255e1a785ff1a61255616580ab05f5252e43080ef226a3cc442c47b1a1fe3b74a3047638ec61d943d987b11f0524be2be89b2924b181c2db858d016d23ee6e086191039236e2fd8ef290eb217c71e4853818e1fd20a3c33b028d027e00d809e904f17a44e3482380364efa407c1891ec112962c884a481ff031c07f47cf8032401a3e0c7230f810a6e2f4829a8ea3164450d42e185c22492373c12b0ea11b7661993028cfb162433e46db85b62df2360c5891b51011e00d80468b2b16545c6466592ca0b9a03ac2df00e918ce16b8dbc8b1b162c74442e396ee0392063c58b05c502f617080c680d302f40344125824a01a2095c12b00d1037606e8068816702cc03440b7816e01a205ac0b500d104c609880688137026c034409d813a01a2171c58d00d1026604c8068818f0b8c0344085810a01a200bc017018d04de00b8136826b005c09a4015802a04d22eec957161d109e16b8dbd01b644342138425242e4214106899b00d1164e7ee8d2e87f31fcc40080db06662e5c1fc925306624acc2c985912a96161c3f78bdf0b9712e42ff85dc8a6719344f144cd80e601bc1ec80d4898721a41e4d13519ad0af601e8b8082ef001c7ee81390f2e1e4c3c08759017203d40bf83c902ee08fc15e8ad716aa2d245ba86b31656183c50b870b16322bbc42880c9034a37f215ec61306ce405c44881a51cfe0af401e8b2d0f6a130c5c889c5182220fc1f88cf91305130e5878b0d12ae1acc6ad434396ae2bc459e8b1b0cae0b1419d89b8857b426403782bd171e489211fc7810f263f7409c8007017203d40bf8759079240e40bbc23f06861fdc6a9823f06861fdc0bb8e97163e11ae591869f164105de11f83430fee1aac0bb881d1b7105de11f83430fee36e411f83430fee1aac2358cad01d2272c4ae81770b4a007c2d189cf131a271448f8ccb0df214347ba8b09163e2b1c59085cd1e562fb472584c30c4e2414299446b86861fdc65689cb06861fdc74b8ccb12ba1aac5848adf27762c7c3738ac71402290c33282c522ae3c545f68e6e86871aac72b8877212211ac40e89c5182234d468c423f8d5610c41b18c351cae08fc3fd846b103a271460884cd0686028c5de44cd9a6a2d2a1a1ce57138a304436e89cf131a272c665895d0d5603a42f48d230b9e0d0c5f6850d02d6123c0cc88db127911ae72b86ab1442298456b8b3b16be2d24497895f15dd08fe72e8df9047d0f2640380f484c728ac497424185ce32c20bfc0f5100e05fc07a81430b36001c3cb8fdd0f2633fc30680c106ce1fdc2db9219102e395c43b8b2b0c961e0454b85ca847f395c5918b211bf627146088d35165905fe0bf80f4828739a45e340f58d8203d40a18aad047e2afc3c080070f26050c1318abd202e09021a1c9c5139e30444c686fb0db9098e556834307c6050c07a80b9000e1e4c3c0872d079211ac7f089eb202e1fe47c392e325e218ec131446b8f2a1cb48f78df3099a11ac3fa44cd8fda3f743ca872d23de37cc1c78ec5024a252a235cca305cd0f260a187eb13d50d0e0a18aad047f10a44f54143955a03d411f814285d318cc5ba423f847e2afa16ecca9158108fe55583f1154d050e3c980f51fba050c00387810791050e250842918021824663887681eb02e400387930f02))) (q (ReplayFast.packedGroup 6 0x30cc0988647298a2efa5f8d3111762343a5f7c83d039620fa5f4c961156d2e3e5d89190953705dc3968a9a8397072c4c14b5196a2195c59b4b6f8ad6127c26b49619012096c3968b6f01ea00343a0873f093e12544b083072b323a2c0398d8696df202412d872d01ea003454dc7410e7e272424f8495060d202655f8fb7001a01945828f75154a20245538fed15362ae2582c72d1e0a1e4c4e4873f1e261df207ecdcb0bd2122c37c95911eed01e64ee898d13b2332c4ae8dcb0bd2313c8328bed1e2a01e4742406590d6019407e4a978e5a3c143c995990e7e361c24f849500e63a2c1834a5185ce1fd2526c0c31fb216e424e90868d830d7c00686c1018632ec7ec4a31893609022c5c58b0b6e16d40608b9923d1278e0618b8e936f1e044124715816e16da0f9c7fb26920b7c52a80c7049e0c1c69781f281bf21ac06f45d7830e00521a3c2d9068e093c5d38ea4860f1de43be855509f507ce25f86fe81fb183c40b8715101a03f427981f3152d03f6307880d0ff61fb43f587e90e2a03f42b4856b102e40e42eb800d13c6555c4578ae9092602a47e28b1316ce0c1c5528a9114ae285465b43079c820c14183806900ae1edc63192fd27ae0a8c70047b79c721f4a2ebc60f101a205c7e287b515662af430788170bae0d7c55245d78c1e20343fc85d713c62ada2ebcaab0756175a3d0c6570f41175e55885d70f431acc38747158c1e205c65f880d1f8a1c5455b471d936e003238ad03901ea096c552901900ce052237fc38d0957107420d801281fb12ac81c80fd0dfe05dc55b46ff84b61e8207ec60f102e1bfc38a871f01fa293237fc4ab1a723e0455b44ab8c1e205c3db84ab0e2a1c7432580fd09ae135423b880d0dfe1fa42a8855914621a145f78cde94631fec5828abc8957183c40b8a5106be03f438f83530c1e205c2558a3109e62a5e7e2884b90960522255c64b0c1e205c55e8a970aa612ac4068b058fd23f143bb8b7c952f2af4325869d102e20343f487ed1f8a34d44eb8c41276a20845be83971c1e38cc0094a518c1e293672686fe8f6f183c40b90390f6e135c1af835301fa1c7c38e864b0d12147c34e8b05157a29347e28e7c949b01546ab8b7d154a0eac8268b1303de2fc23dbc49f156d1bfe307880d0ff2425212dc25b0b361bfc3db825b0b361bfc2fc8f75152e29345284a978b3627ac80b800d0ff238645a68e59152d29362fc825b0b361bfc3788a4d001a2aca526ce970f3200345668b5117a62c3a3dbc00d16a9096e12d8b3b2b1a328212dc7b7149a405c2fc825b19420d9c55c8ca106ce405c7ba8aa70bf21bc45b78aab17a70fc461193d496df33ac552425b8de23dd45708b3716161e0c1f8883f13ae31045c88afb04b63392526cbf516651ede2fc86f10dde2fd40068b3b16622cdc3c18d488dff17e42bb8a4d0d46193437f8a970f6d2a6e1628ea8952f34d45e98a9713ae1fa43fc878312522d12526c5770bf21bc47ba8a4d15362dbc32b8d4d138a30448118bd30ff22b2c67c8723058a234a5e9cf750c2a43e44f58b7c96df2a6c2fc8a4d0aee1bc47ba8da316be2b5c80b82c505d24df441f4a9b8bf23dd4672835f0f32382c55e865716fa21c455a4a4d8de23dd45ad8b6d202e195c58a93d921ca0eac5698ce50f322df237fc5770de21a8c3268a4d19ca32d437f87e91a6a2db45a285e92179293656b91931a911bfe67287991a6a275c62090a5157917e65f48b2d157e293430785f917a626bc8928ad916de1bfc4e5870b0e462a6a5e9ca4d224a2b645ba8b6f0f061bfc4e589030c0a2cb46288b1b07562afc3858af1058a352c19d902503aa02a46648b688bf329342fc87f921f22afa526cb2d149a2fd45b44a4d957e293474b4a9b9b362bc2526cb3d16c22dbc5ba8783224a2b643fd87f915e22d2c3918a4c938f1a1443589c7153635ec5e94c5d8d0a21ac54d8d6d03e614ac7e94c5190e2202a37fc6ff157d2fd64f18429112e21da37fc6ff167a0d9c5968ca116d125ae2508f1901ee25aa37fc6ff16ea2fa65968535157d1bfe5b787830b36207432b86fe95872b9457085e91a46348430a803d0916157c26b4a258b0e17cc6db8ac30b711bc6aad86f10fee2fa442f880d0c2a2fd2378c7ad2ab61fdc378847106ce2ae2378d55b0036314483087ad0fee28943784c51aab61eb43fb835f102618545934c4599ee4f546e24c218aee26ca471c959197a3f42079c60510d6204434288e31ada16f407991ea9803181463c49b5961e194458c425186be183412889b497eb1eb45934be98f5a2db2008c86b00212efe5df8c8b0c86191c2a98012977f04bc5df4bdf8fe616d25ebc10f0c552f1e398872f0fde2ef605b85b8971f2e3c0f68c510b720c3424d8f9e971f0c3c5c78312973b1a7c3548da6864f02c40008326972b1ac435a88a88adf128430484d709a6152c2b7484585ae21125c7c7f117ae3e7a5c6c7fd1ade215c2108d8a8de32ae42eb87830e463fb455d86f11d952e0639780dc96fb2a9c5be83f115552df63da943d0f062ae25bbc15303092c1e2fc87f913c12c160a48aff957e212e0338aa4898f1ee426344bb872e0e841c68148885740347ef884b002503ce07984ba81bf037c2154afd844e0e4a57dc00d159246445664af980ce2b1257bc10f03792bd61fa8e2495e71b2c8c54adb9002) (q (ReplayFast.packedGroup 6 0x5cc55f85d1157e2d840b9800d16ae2cf42fc8b4b25262cb401e853516ea2da4396817712521cfc4b3849f20365344701432786ce030c7ec90970fae09d62dc896d14fd08ee5228a8682e71854596414b89f20b9a08fc6070bf64fca049c6cf002501261b482eb1032310402490ff0f020e8441080930b36145c7ca8e1b136e246448082c7143a4b045b2872d0e82075417e814b1116228445c88f1064d024e62089b70092287413a8b39074a23a44628d2716e60f241d0882121fe246448082c701260bf42cf80ab023e24cc1b9836e8127008462090ff0742208428b8f951c3626dc48c82c7111622844ff88cb11ca23c449981d9076a024c0d8939a823f310469383a1104243fc48c82c70b3e02ac499811f02e608ea1b9c3fd07fe30f41b9423ba8c24aac11d8c3c879331041d0882121fe145c7ca8e1b136e246448082c7140e19745028a471116228444e88b911e226f462083a11042197487f8517136e2464163861d07910ed61d082c706de49ac14488bc84eb0ed426283e304e913166208819009243fc5b282eb06d24b0439687811a2d09d60248275162e0ed41f28aed18820e84410801b16a6197487f8517136e28747ca88a111e2222c45c93d5140e37b4325891912020b1c19c83271e4e0bf45c483c993fe24ca1dacc411032012413a801b21fe2d94175836925821cb43c086bf123251849558227021e1de43be87c90f96361c0098bc323fe4b4a13ac04900362d4c35f8869123231041d08819058e0da41e484c5168e15f45788b6b12661c845b2827507c6105ca7c94611e621f2411388550efe1e043ca88250c963eba13ac33910d20bac0d4846108ba49bc13a83df02c6254479883b50e361c643e4859692a30adc55d44c590d2006c366892f16d61e0c412864b1bda17bc2c38d7512a216d4262854b24bd24be366886918c50f2602486bf10d2006c4808c4107420b1c17c80a907921b3449788250f062dac631ce9f18c524be3258fa91bd90f261638049003624bc35f886900922dac1e4890117e6006c0248b53168e15f4163893303662bb450e8a5d136e24c448c8c4107423a54678882504ca1e346a28e9306de36cc3134cf180920e84620801b058e2d944808bf303aa1afc17c80a91bda180c5944c6390d21ff4899906b00252e2600d804916a615f45a34b5194ba28745c44af1803624be4978b5290ab0f8c20b94611e62089c8408854925f24bc5a3461d8c3a3b540d8926a8d7f006c62083a110423944024c0490282310435f903916b2391c5a749ff84ca48bc7da4049828201245b446bf8282012400d8b688283050467883a10092050435f903910323d1430686aa901705dc3a046bf9882206430989fe8b5b126c2d68c62869b215c1a687c9071505060a080490e162afc81c801b0ff6240462083a110260ce487f882117e6386c3c081d51e0637120a0c90118820e84163814110260ce487f882117e60be43c0864b03aa02a43a087ef0e5a16dc006878316a10506024890118820e8440c82c70fd21fac3fb8af1101643fc41087810c961d040ea82fd222a02a458d85b710e21afa024c90118820e841638d310092181467c82f9015205043f58f92828334c40248fab028133e6024814110e234c43028339102d050669880490c0a05044808c41074243fc4108e1b0f02192c58a8b130b1a1cb467c833900ce204c3a087eb03be1c524dec32705f908ee02d811e8093206441d8d3100922d645fa8b22809301246988c410742206441d88210c960da46058bf516421624163890121fe1e0468c897c809331041d0883b1042199c6058d31136e246450a89bd1c363e547cd8049118a23a411d9055164908ee1d0836915d24dfc6f083fb13b230eca30890d22ee07fc100823a9a6300340a08c411a6234cc5874d31828231041d08d691616206469888209ad331041d08a069a6735a440c8d31a02e1aaa68dc60d0b6905066208cf712320fac95581411722145ca3082c71bb226dc48083a11a36007c04488a1113a2e8447888b7118a02c48c3859f023e016c61e89329a370bf401081b11e6926de68d80a9136e2a0454c8c41074220843258a690c1a33fc3f585b69a3726dc5408a99120231041d082c705f20bf419c81d50c1a2a4487f88130f02092a68cc0a905fa07543a087470e5a4bf268bc90119f33b1c5f949b7988235a42cd86571512003454c46038942180c2dc85bd0fde192c4db874480570b5c886802b1e7d144e01e830100e6144a31cc01b0c722da253bc131072518e600d86390fd229dc55f8cff001918e600d8cf914ee00342fc91db000e18e267cc01b157d33c6306800c99d71cbc39880b494ef006c5b946dd98661b7453b8646977704bc5dd4cdf8ac21a8437c4cdb8fe642fc5cb4cd7a09a07ba664c40b270213c4a4b4cc79882349a65fc72d18a21d0265dcf5507b21902299c6a50a65291665191e31489328ea6a8830992f222c44e88cb110a11a481049ff93fe20845ba4c799866058c0af8e0909f2029a57fc671025e1b246794a6380321cd418341c584f2057c02b409b8e5a1d04acc80590b12183404d87f909e2006c0e291db0b6e298c3e69450838b05240f481ed15fd026e2c4801b0fea071404d8f2d10ee2032631c0bd268d31460ef81e900ae049ca284a638e5a1d04acc84f70036298c74590b29847) (ReplayFast.packedGroup 6 0x50430487eb0b6a16dc0d0936709ee00f464242b38fd619e463641ef818a01320a8cb11173a2c320a0c7f9008e0134214812786322ada062c7ed0d8101363fc80470fda1fa4592804d01ca0314093878104fa09c413d8b2b02820c2c18883591752126c52941418de200443fb81730fda2b1c0a8839302922e4c0a089d682a31fdc563801102e6043c0f78151029107be56387ed071a0f8c3fb81730ff230dc4ec8997121a1bc4a1e864b00220b143f587e90c1a16dc2c6809927ae07e41928b2725ce31bc2e48b1e824f2c943f4873f018a2c943f4874103d209e413681ed0fee05cc3f68127072605240338ac6824f1fe40238b25093603143f4874103d2078c0f687f7026208ea062c04d164a1fe402387eb23b6049c062926909461f344be4127809a1fe402391db0fd6049c934860d0a49049e3fc804723b61fac68d40c58fd21cfa026cb250ff2011c3f687eb0fd2001c78182b323b64f9c0268cbb09e2015c0f780c503ca238c093838b28a107be3fc8047164a1fac00387e90566476c0268cbb09e24f9c781863d00ae1fdc0f7823b13e604a47d8929885672c940038f030fee1fb40f481ed04da078c13c8b9f14ee08ee7c3814883431fe402387f70fd61fa40d0805509e246743a988231976299c2ab852b17ba407c2ca809883431fdc3fc87ed0fd61fa4a4b840b081a004ca8984f7274100463fc87fb0fd6293c57780110342011c072867b047620148498a5b08f2132c15983d313ca129a265c2e307ae2a9a0d0c7fb15be1fec0d08ae70ff22b8c3fb817315ca1acc7f18011149e2bbc2658fad22ba2a5c7548aea89971fec57441a18ff6068457443d38ff6293c57787ed0fd63f6c30483d31fa6375463641a18ff62b943fc8ae30fee05cc3598d3513b22b7c37789dd131a25740d040118ff62b7c3fb81730ff61fe45718a4f15de295c1a18ae503ea27744c689d912ba014c028801115ce2ba40d0c42912c22b840d08ac286870f1c3f687eb09960d0a008c66d002240643d24a578ff6293c5778a570c962b7c57487e9012e01546f14a57805e1fec5278aef039a2b043fc8ae30fee05cc52b8a6515ca1acc0fa8adf14d219b45738ae9085201e45704a69988e2ba2532c7eb0fd203942658b991045295e3fd8a4f15de1fdc0b987f909b2295c02380e509e22976710805694af2b8c5728fe30d663ee40fa463d8fda1fac65f81e903be0e2c31e80570176029a529c06925fa1fdc3fd87ed0fd225dc95e908c949f293c3fd8d1315d1293e3fb81730ff61fe457187ed0fd200345708ae50cae1acc56f8ae912c207d43da890913ae1c3c560892907562b9c50b8adc949719c40234a47a09a147c5314a43a36a3ea251fc1891eb925469c38b0286ab0d544a84a2f9f3e28ba51bc19d01b2041a0f8c1850bc1071e0e380b50e5e07c2517c0b5061926f6598869f166500d60178d5d028a00d24dbc36d06ea04fc61d45359f3e1fcc30580c30a69131643486cd0e31024e3658092852b1ff41db82d91a560a546c542e190020d3c17040338be23d7a017ca5d145e00bc4038a4a805f00bc5328a5d0fee290c74b8a2e801307ac004874680633c840f48dd4805f00cc0188a4f0afa00bc35985d5199627642df87b5098900c652e800d0b1200c43028671136d1c76006860510d61c724dbca571e3a290a018c01b14ca294c35480311996276469a40318036299452986a9001a00bc01985d50fca290c7b88a3700620d946508a5680632994018802f147e333c1f893c292db1cc43978bbc8e6f0b3c39b48e39866049c053484d9cc22b3a3ccc423071e0e346f9812b02422e64419885f048e1e647a68b648f332e6402b87330a52187639f8b648c27093c123812b024213bc02b459780de01c437f89768a6f3c5406588e28903467c505407b929a139203bc077153a25b45428a9914d20d9c2cb8a81001a2a2432b861d15421acc03d8a8d0c261ed4548870f10261e6480b853680f725b45428a990b2e0034544861d15421acc5408077153a29a403d85e91a42262c53e895d1996185401e911b09023dda30ec59715022a640068a8914d20d9c4b68a8500f61fdc81c8a8d0c3a17a4690898b14fa334c66586151826219c4de407780ee165e54c8a6906ce18344098a91085229f203bca99001a2a24540896d150a01dc4db8a8d0c9a17a4426859719a526f67bc8522936f2a644358cd292db2a644038a68838307043a0495183d60c2c3f88cc31f3d22e61de87ed2246215677d88329017049402b47d790c213ca367c1a9069218446f7803d042e3c5c06b8b6f00ae057c0b084cf002615a47268d5e8c3b1a7c3548bca83cf18740f346bf83d617e230ed10303ba031a0f3c0c32206079c90c45f985ae0f3494f4251807e183412880e110da31f22e8c5870c1a3b4c6a881831745165e42f8aa08a6f29e41d58a6c81a73c1406982bf0f261cfcacc8a970a3a4bdc6ea947481a7034ca374535892616e2262ca4f20b6292a1e4c17316e50ed60038a9f048e0e4a1b9c2b900ad0d0e0948bbe82e72afc0b98b2d142e14d45ba83b506e600342fc83c90fd21fec1a181d510162da21e4cb2d157e05cc1b38536876b2afc59681730c1e2b64609879916d103fe39f87410946077c0f480ff00ad05ce0b983738bf22afc5b481431659076e1b3867d007a02dc0ed805682e7)))) (q (q (ReplayFast.packedGroup 6 0x1fe402380a501d200443fb81730fda1fa425e80df140a2c2c1f888a9167607845648be912122cd206fc4bd008e037c109886b1bfe2aca109c7f702e6011c3fd8983161e283425e87f9014a03a400887ed0fd22d540f08acd17d224245a741e186760984486828481bf12f4052804700221fdc0b987f90ff61fb43f480df07c60fc40e589a903c20ba42ee8213158a1ed45898d571ab6258412d839709761e0401e83671c1e532c91241e187e221ac6ff8aaa81bf1fdc0b984bd0ff2011c05280e90022078458686b30d0a21ac45387b5158a211c16289d713662c545898dff01bd1a163fb81730ff2078458686b313fa12f402380a501d200443f48b190bba084c56282c50f6a2c4c6ab8d5b22d625841d983b10f021e3439387250e7e1d040a082e3092a077c0424213897a02943fb87ed0fd21a1458941e18fee05cc25e80a5008e00443fc87fb0fda1fa445481e117d224245b388150cae2fc48ba8d570f024afc1cb91f91c1e00f44bf41e1915207845b381e10fee05cc32b87b502e64b0c87241e1915212f405287f702e600443fd87ed0fd225843da883f13ae31040f082c522ba2b5c57d8a070f02464c1cb87411c1e077c1b3803d042648920f0c7f702e61fec3da883f13ae25843fc804701d21fa44d988e302ee1cfc24f8495060e532c4dd81e093430b8c0a048e396da2d1479c8ad291531fdc25e80a510d622a46ff8960915321ac25e8dff156d229e43587f702e61fe402380a501d200447d681cd180a05243788e9d059a45ac46e86b313b23b8c5a246859212258225ec7f9097a2d0c3fb817300221fe425e8b0d07e22ab43da8047107e27644868a09014a03a43f687e9121232ac5658285165512f60528b1d155a1fdc0b9804700221fb43f48b0916420fc4592890919562b1c79c8b2a83cf086c0a040ff94122d244448aca814b181402380110fee05cc3fc87eb0e6e029407f8815162634d41f889d71882079c5688685058a214419d864b112616dc05484bd16cd079e3f593fd01fe1a0c30287fb0fda1fac0f3835f01c229345f3468595a233dc5b340ff814a18143f58c8d10d631743428831106a26844e340a58c0a1fac07f8c8d10d61a147c080a5106103fe2148737008e1fdc0b987f90ff61fb43f488a7121203fc3c081770de251545f748a788522ab239bc36516f500be017873680ef01dc5a848a580ee27fa450c0771cc9227e0178077192d22760178077172901e60178078898f00bc03b84c68ec701dc0178762913701dc017889a828f00bc03b8146911b01dc0178cb2805b00bc016488b80ee3cea444c02f00ee32da25ec02f00ee12f2443c077114d0fde017807707ed2216017807718510e9603b83a48daf01dc36b4883805e01dc7a44881805e3a0a43fc0771b8d21f603b8a32850b00bc03b8284909700bc03b8f2e8cdf01dc3374541805e01dc2a0482380ee00bc9364805805e01dc749426180ee00bc13047c3805e01dc3e1411180ee00bc08847a980ee00bc89b47a580ee47723a9c02f1da91c7603b8f528d8300bc785466d805e3b6a31ec0771dc11656017807714dd144e03b802f1d35139e0178a22899700bc03b8f10894f00bc44443d7805e221a1e9c02f11010ed603b802f1d7d0d0e017888485c700bc43f42b3805e01dc5c34271805e01dc454421b80ee00bc45241ef805e01dc44641dd805e01dc44f4061805e01dc03041db80ee222a0e9c0771141011603b8044838b01dc44e41a180ee220a0a0c0771741049e0178e84818b00bc43e4069805e01dc67a404d80ee2e2a023c7f9008e1fdc3fd87ed0fd61fa40268a4b115e555c302806924d24bf409780c50a4a09f413d8271071a049c2c69017013249cc0e94127aaae0c6415193d70262124c55640c58ff2011c0269557149601a49348605115e03140a987eb0b1a398c7c58098818b049c034c7f9008e013445780a92aae292c00887f702e61fac3f480c5034201a456882c5038a208c0a08f8f0292285c589833b29820e6450941c5818a01343fc8a4b0fd64e7c02386052aae1c743fb87ed0a561ea413e81c50fa61dac15390f514b50716026871d018a1fe402395570a561ea413b81a1115e18143f48d4708fa076a034c7f9008e1814aab87ed0fd639041ae80690a56086c841406986ba1fe402386050fd63904525939f115e1c743fb87ed0fd24f9c4118cef00d213c40ee91f921121edca8841a1809a1fe402393af018a01343fc8a4b0fd64e7c0239557115e1c743fb81730fda1fa4568806702922bfc009824d24fa0504295805704fa0ed487a9165054e282a0a0c7f914961fac9cf804715fe004c12688af0e3a1fdc3f687e927ce208c95b8e0f19921de427888fd038a1edc04c40c5809a1fe452587eb273e011caab88af0fee05cc3f687e909ce128c07f8f03144227240e287790fa6383c425404d809a03140d087f9008e013430482b302820b8c1a181ef07ad0d0e17181a1009a1fdc9e24325816e029a171c7f9008e01342148ab683df1fe4023834314b906863fc8047009a050421487f705c607bc1928f87029206840a087f9008e013430482b303de0b8c21487f7064a3e1c0a491ef0fda2eec87a840b002613dc1f181730fd2192c8ed89d5268a1eac3c0943d16cd0c963fc8047009a18243fd832523b60ae4289432585c61fe4023804d0852) (q (ReplayFast.packedGroup 6 0x2bc0118c7a848b029402381430d561fe407489d70202004416880cb095224ca080c7f902862d243fb8047006e2c3405289f11cae05cc0088ccf13ae310467b8acb0fda1fac080860d1fb6030c13a93fc82031fe40a18b490fee011c01b8b0d014a27c472b81730022333c4eb8c4119ee2b2c1af8931167e1fec3f687e901d2312c40e88210c4e188c0a48781072e043c26c838f07260c2c47a826d03864f2498440378fee011c0a187f9014a395c3f4803716822cfc4f88b49020231044988b43048a03a47408d4d0c461e045a284d9163e25843bb93c90c2a00f42a78c0e848b1fe401b8b4308522c7a080c7f90fee05cc05280471cae500a01bc143006e25c40528143006e2d7c3fb80470ff2395c595826313b227744ae8ccb16ce263421480858d5603f459d4037810a18343fb8047020215f40b98011006e0b143fc80a51cae3aa412284bd1126032c0fa89d913ae237462089311d2a1c9c40e88210c460d0c1d983b10a16071225ec0370fee1fe402380a51cae00441628173020215f47548245010a12f45ac8429164512f62be8011058a1fdc0b987ed1e7a0524254893311e623744eb88f71396409a254c57d0fee1fe402380a51cae05cc254896713ae34042ea44a98afa1fdc02387f9014a395c00881730fda310449888210c4e0e5c087901d071e27641f1890d19961602122c0850202011c05287eb0fd2192c6e286510b6e16d40608b5902ee16342518307016e091402b4085806e040400887f7008e050c3fc80a50d5602142188e5702e62c746608b23006b14dc2be8ccd058a05d401a802d0b561c9c09383431bae357413840358afa426c49988dd080626244eb8034810b00dc3fb8173008e1fe405281430d5604042be8011058a395c3f687e91d521ed40fa8d5b0e1e27644eb89dd0f021e3c3c6839707420ecc4ae8ccb11ba24c474a898d02921c9c31386230952043c4b0873f071e0e4c64580a30e82125420681c300f202140098a110a6228a2080c0370fee011c0a187f9014a395c0b98b4d02021aac59883cb8f6a01e441e4101808e2c840238429169d00de0238037159a050c02380a50fee1fb43f48b21097a2d3a01bc7f702ba0f2c0a187f706b2148c59580370c2a04045f445238fee02943fc85230bce15fc9dd803717d115fe0a1835902031fb43f590970202030c4e98be68a471fdc023814302e602943fc8e57107a276466589d70afa1fb43f58a8b1c3e224c03d8fdb0186183461593fc80f724c462086ab1a9a207441086270c461e3c3c6813f08da14ec022807a897b24245fa896082bb02943fb814315ae2b3c0b987e915a21ed468889d7158e2fd44948ac8828700440a182cd0292073416287f9159602945678047159a1fdc0b987b51cae20f44ec8ccb158e18544ee898d12ba0574564864d01f905760088143059a05240e682c50afd050e3fb87f9008e029472b801102e61fec0ae8d3513b2050c07488dd097a0a0e0b98e571a6a27644868ccb01d20a0c2e488930192148c58e8b23164219340938ac68a47148c5f445c98b9e1f542f48b0b07e22fe2141c173161a2b2c1f88283163e0324558852386ce148a25ec7f9097a2d0c7db8b1e897b1fdc0b980a5008e1fe472b8d3513ba26344ec8ccb12ba00443f687e90e4e1c9425489091f6e2ab2254cb590d8e2cd450a85e91e1e419469180cb1101050e0a187ed0fd618341af93fd1fb620b425441438ff605743fb87f9008e029472b81731a6a27644868011097a23740a18b0d15961d3487e41438fee05cc008814307e2170658984291611050e3fd87f70ff2011c0528e5702e634d44ec8011097a23742cd89df112a243448189d7028628445678b110faa170419d80cb116627dc0628d4b05f60ea405841438fee02943fc80471cae00440b9857f0286224c42889fc8287237448689030fee02943fc80471cae00440a185c199962434393872505c6032c2c0d2610ba915fe5688429158d050e2bf833b028515fe2cd8321019615fc0a1c9b3162a2c245898143155515fe45989f7097602c406282fa89ff11cc1ebc3d7119512f669a89df112a27744c689d9121a240c4eb82e9097a15f42c0857f169a2834587898321fa0a0c19d887f0f6a07fc2e485c113ee12ec2b082e30282411c2848546897b28245a08b3f161a3a542c283f121fa0a0c19d87b503fe27dc17183d7118612ec0a085630c9e320c0ca80d089770ea46ac415d8ff2011c436815d11de03a2174cacb0afa2b320aec2e902ba1fdc1e5c7b502e50ba643680110fee05cc1f183fb117205220aec7f70ff2011c0528e5702e645ac423815d05d23a747468b3485d321b402380a505d222ec95342e985d2096e3468dd5183e3b220aec86d0ff2096c174864b02ba0d947058b1e85d3490c418415d85d2166c4ec886d0fee1fe402380a51cae05cc3f4815d1d6a014c02a809716460a6603c8ac682bb21b4623879d0f3e05840ae815706ca34e40bb859b199625743fb87f9008e029472b87fb0fda1fac3f4897b08c60a6415b8159085e4c3c40b818b09fe179c2e685a3095a122c244874303be029a174c86d06b22fdc64d83cb188d096e43687f70ff2011c0528e5702e63a74738864b1686096c1ac8bf707962e6212dcad100f22d62052d0170149084e4bc89cb13b2189c3118c67110d037e50b8be8814b) (ReplayFast.packedGroup 6 0x148e55a84db1561026e003809a89fb2d6c5a284db8d521a7c0b9801b0979052e008800d0b121994658404f8b1219ec01d81291f92052c02744d789422f1c64944d38fde16da223c361088d1346250896d23450c2e1a78216852b0d644339039002230b46958295147e3f3a0a9c2d9061a0c2c2e38e790b2e054c00a8135016912663dd82b28627004440642978b0e17cc83c8a350d2d03e600887cf06ba07ac609829701f2440492c83131f3e314c3a1827d093202e43d3444d8e5a00440bf87410e7e077c24d82e710a507ce0088f09018e05fc786403f80223dd4300870b007e17443cd40f58e5a03d40f9429783d60d741108225052e414c685844c8993004474b4065900e01944b044bd9566004474b8b20869b249c0088371207210541a6441780720b9a1ecc07300de0f621edc7b311350aee25e8b6b10c620d4419801b0992103c20b8415160625441ed8b5d05761ff48e98ce309a6376c2fa84d089a71eb4391801b16a6192c3c08a1d188e04e43478b390aee234446e845512f2370431f8069046a08bc352889a8577218c41a88330f0212f426483db081e10544a88b0316d61eb4391801b16a6192c50e8085168e15f446888dd08aa25e415d44c990c626044bd44bd90c6300c5b244a98b32297a248c93112cd0e8e1d181a0890f307c9464485846a08bc44d4441928209c2214c045127910962ac84c0865b128426984d70a9642bc7eb91a2864f004416c824f10a50b460088f64842718341af821280ff004403f41d383a6269c3c842bb80d218fa142c0110c12279c29a844084eb12846508f671fae03dc2de426d8fde324a032c80700ca07420fbc01120723dcc42f81f7225a3f7a018c68f188e00c2135c0c70b75098e02a8a2c848b001c78142138186278c83980c683ef00441ec8013263e39da0e8c96b0add06360088cfe82bb109465c4127822e226a07fc72d2b321d1207dc0c102c9011e3788f28804b01bc09780470032063401282d908ea063c67994510cf2030c69b4025831a011c00c812f01f6206433d80e519e6487401240fb831a03ec0238019024e04bc2c481d101fe1a7490e81f70426275c620815d0dba16d20aec64b02ba2d9a0fbc60d03a103fe037812f031a07440fb80fb15fe049c02380710b1233cc324864b17fa121c9a48b670c1a006c0ae89c5182229040b985890b7202a41098baf02a203fc66a8a59159d084e00d93e902e507de2c484db10ca481a0e8c12716c906360238589191e13e43998f5523b6091c9a2827d1ff503ee0ce840d025e03ec6798679280a5144135818d00e216243248bfd0772064422c81c381e2039c2dc40fb831a103442d8047003204bc2c4818303863d5436e84ed0b7616d410991ef280a09ac07d84588387060c206812f15fe19ec8ed8679077250141358df7030611641b2801b10e506362068047025e162427c8f55233a476c123940482bb290440e4047825e0574679867b024e514400d82e71f86103402382470b2e34e41cb83e30c9606343f487790f562da48728b66831b04bc0ae82e728a23f0c023818b0b122444192415d808e0b9c2c4818f031a50bc1318f54808f0b9c09780710b1207dc0c783950dce07440ae80470fe905762c482e700e207dc0c7942f025e0e5437381d103921fd400d8589025e49a42da85bb0db206340c780fb065a200a093c12f00e21624093824505ce05747e183950fd2476ca288f55031a098c27e86e70a42070c3a04263825e0e3c7e184f1253231e402b4245848a12145cf93e7048e476a122c49b0e5e0064093812f00de11d416c8ba928a2084e00c806f0b12476c1298f550b763fec27691eb02be47bc1f0415d992a090437341438b12126c1209268824f04bc0c794510b12050c093812f031e51440c585892616126c24282e71f16029a0a1c12f031e33cca2885890b66049e0388ba91ce61cbc0fb410181b636148e940af986604c432340a5824e2102042cb5d168e4a3c34f801b16a5013e2c48bbe806f07946574035832e0654027814080231fe43fb81730022011c0528e57028600dc080803516be2c6466a89d913ba2cac4ae8ccb131a18540428143006a2cac2148b66806b040401b80a5008e00443fb8173006a28445a68b110afa0fc4057824503c22b3a057c7f70ff2011c0528e57028600dc0b98011006a2c4466789d7126231044ec890d02022d342be8a110ff61fb43f587e90d561a445919175050a537c41086270c4618543c08acf072e043c26c835f05760e3c645839329d20c2c216826d038602d4a868057092213242444035820202943fb8143006e011c3fc8e57002205cc05789fd161e26d42be815d161617a4016803514062b1410980a906be332ca7483971612208430a89cf131a03f20aec0370b8202be08087f7002205cc66a89d7188202bc12282630ca233dc0ae4263848a18343fb8047002205cc3f58a0d159a33dc5e68888848b18340a180a5008e1fec3f687eb212e3f6c061832702c616e4070849d0d2d02be00887f702e6040466a89d7188227644ae80a50286011c3fc8e570d5645848ba882119ee0e5c1d683af015e2b34598835f0bd2529ca7440af814a1fdc0a18037008e275c62086ab10420e5c0a487f901d224c44ec895d1cae1fec3f686270c46043c285838f191610b40b38245023a232446588b703b6))) (q (q (ReplayFast.packedGroup 6 0x12b47e0875687370a8c81c817300ce05241cd81438c0a004433895570b12050c2c68c9502610e6e81c81730546019c0a483ab0c0a004425e839b0c961a0c34391b51aae1a743598ab1182e467c40d8b7c873705cc553834d93da0cae1f8888903c202a42b985b685470034151414787e2051a151c07b16160a8c152c07b155d0a8e03d903902e60a8c5708f510e150a8e03d8a0507e2078440380e8852b0d0c4a4426d810e0c82118c177046108460cf80d70215005e00b94e080f70844556807b00224cd2108c07b20720844008859b04d9084603d860f002230fa107c20f04220a8c1528e4884cf201c11f82318e5a178c12789910ef20a94108407b846232d403d4231865608c440c85c100f60164133814905d6166c14a80f91562143c58442959626143c58f426786562ab42cd832b103201ec133829501f22c92195c5ad00f503f600889e680f703f403d80110c0205ae87c8aa481fb099c07e8fbb00f503f603d801101fa18044f040fd82d603f4133801b097a15dc2e0866104e7004474b85b3154e0b145558cf72b46272a0b5c5c104ce006c25e80fd00f616fc568816b10ce15dc3308a1515d20e0458985f5067629ac4e589c513a202ac48688dd123e2254392872707a60d0c45f88c904e6189c195804b07de48e2195c0d11d6e1722139c8bf0d421a9415980d1051905ae5928c2f00f7099c00d84bd0b82016403d8b4315a217a42bb866104e6272c4e289cf12ba332c48f898d0b56169488d8f1502de189c37d8bed0c3605ac46e89050b920b241eb42738cc233dc50a816880f701ec56580fd15c60b14133801b097a15dc2e08661002208c45868cf71396237458f87231d2e16cc5a242319dfa099a03dc23100b2099c00d84bd0b82004403d816913fa27ac50041698bd215dc3308169182a31044988cc70b463e5438185d10c4505a62f485770cc2259c4c481690b4a25740ccc9cb028a3e549a841698bd219844c486fb12ce05bc0b58f77095e02b4055935103320ec446a81690e4e0b8a03dc5e90aee19842cd8819201e1efc67b83ab003e01ec4e5816912ce26244ae861a846300447a140fd84ce03f430a823106562c2443385c104e64294593899906990cae00d839b07562b1a139c231072e03f430a8a011ef62c7c2f38059062a099c00d84bd0aee1704330859b1032272c4e289cf12ba332c195891f131a168c8058ef91e56188c31386fb0a0e05ac08780cf191222fc1d1814884633dec07e8615163e179c02c831504ce006c25e85770b8219842cd8819140e35544e589c512ba332c195891f0b463be479586230a0e11a40b580cf117e24e424741698aee19845038d55139627144e7895d123e26342d585a50b46188c3138cdf0a1a02242348169091e220449b88c5128a086c2e484e50f6608c453d40fd81fa3dec1cb82670a0a016400d84bd0aee1704330801104e6256448f8627021e322461c939284e70e5c2e0866104e60eac7ba8b0884e753cc2f48d150152211413940fd84ce3dec02c801b097a15dc2e086610022281c4e589c5139e2574665891f131a189c32788d30122197461c80fc8cbb01642e082c929e617a4627911b17da1434440464f84ce3dec00d84bd140e273c4c685c100b219844e58ccb12ba329407e861b29e503f656580fd158d186e2f48f77189e392c69045f5a58a20822eec41f05be00441a88d430f9e0fe41988b812691171e330807885330a6458f45978022132674b8b2484cf166c2cb85c10cc205cc2e389d71882207435185771262188c285882104ce189c09f84c9004617462348045127a123a264c5c713b225742e085770992198400885a30bce27822e4c089027a04722e3c1731ed617020a9c35f02a51326264859b17d1170659180111e6516ce00d8a9a8b5b00446724597801a12f22bfc57f03e5164642584368aff21ac0088ff08adf066c0ee88d88a6b004463244fd91ea2f52268c0890c4d07ce0f98b2a84db3a5c4b041f380223a5c55e40f7802237e467286152072006c250832d04ea07cc07b82630b7246cc13642758c1209d2235c58709a11136990902c86cb13ec3bd434d869a10621aecb7116d61c8c3d68a7a85b71cbc2c887fd27ed09163978d7682970b6c85f405980b21f141ae8365029501661ae805921f6395a0a5cc3506b901661ae8011003605cc291836318ca526a003c35d00221a7420c8e5702e611342c49289000e0914396814b00b256643fa814909e23e7c6288f86889b1a741ae84190f890d76291817b8a6a12f472b80111d0e05ec34f857d089a21341ae81eb182615bc2f384fd0e4615fc4ae88dd058611ac1878c65015238646be457f8f06267c4e588fa889b14d425e817b0d3e284435886b51d0e05442bf891b1396311451e8f9519ee26f430d865b0cba11340a0814904360f9c955457f82a20eac0bd8535097a15f47438e5712ba240c2bf8baf058a352c46e81d50e4615bc27e457f82a20eac17585351cae12f40bd869f0afa3a1c00883510e1615fc37884fd188a1c8c53d89c511a6089c161949d083e3efc1ca83310b0305540c2457f8bce1cb411f873f091616b470c8d23137905ee008817a8adf1cb411f874087370e5c1cd88450292107c6448b77189915661f1836c8a9702ac05689a08a6f00342c480111a5914d600d8535103221da29ac0111b76) (ReplayFast.packedGroup 6 0xd1c063809d009e12f41f1806503e618bc3bf877d0f56184c3c080710302063c21181730c1a2fbc4eb8c41287a192c2da8493092e15b433c85dc8c5f07cc00880bb14aa0d1c063809d009e0f8c277847909ea003c0b9860d17be28e4325842189b212f40a18acb05d21acc7dc8a1e801f108c210800e81770d1c063809d07c6019400882e70482294405d8775072618bc522882d0e1502ee00880c704820b9c1a3809d07c6019405d83790c5f18bc325870a8c5f02dc0f980c70a1e029c0648ad11b2605fa1e0ca6b02fd0de642f8a4481770f0400880c714a20b9c1a3806511ea18bc95d8dd50ce2004c0c5920901762e6401d83790ef519c614f8c8b17561dea317c3470022031c120809d009e147417380c700ca02dc38580a704c6062c1f0884e8a3b18bc0f943c18022031c528834700ca184c0c580b724110d1e0088896864f031c30689d30e1509ae2f98c6a813b004416c8a5504d60edc9a68ea5013a286a135c04f097a07340f9801107c6019428e87ef0ae6031c2c383271d4a0e5c84383c1068e1eac91986130302108c0b9883f13ae31044988671148e413413584d90a3619e400386230ca22d6233cc6050e2d19c64ba81f28a3b004416c8a5500ca24449fb8d7f1436029c0c5851d0c2619c41238379209519c673c877b239a421a309d009207914763ba8e79210e147c28e85ba809f00442c48911009e1624341884309ee19e48ed864923de091c30983930fe22752027c0110b122444012801b07c60194216903d009e191c27c870a8c5f050c568404f803605cc00885891222013c0f9864b0ce2476ca468713072e34e44108e53138a18bc608884100b2538463943e182c60f8212bcc5504ad1c5652a870a839307242c08e008e17031c30687148c1f1cd42d9406580223da403245dd9bf6207c56783ab162103d60a18ac480cb03d40328299854a07ca04fc1431591019607a88190afe1774032809f164625845ac40658bba019459a809f01ea202458e406580ca177440c857f0de2073407a800d097a193404f81731cae20f4a7980790532258456845dd8bba073407a800d160901960e680f5001a1774582809f0bba073407a80651559177607a8ab681f31ccc3b78125072503d607a88190afe056407c800d0f9d0d463da8a8b163d03e642f8ca3013d03d60f9807b166a07cc03d80a31616003425e801106a20b7c38587e90bce03d43558b331042272c66580f90792107c2ee833112be2cba07cc1f300f6028c3f680f58e1607cc03d8b0b0c1e03d407c8ac88fdb20ec84881f300f6028c43b47e980f60e5c1d58a4915911f3e0b98011103207342bf88071cae34d43e78d53002212f43268e9705311f3e40c857f002232b23e2c4af11011efe163811911ba54f23d1c19507ea10e204fc01110be027a3cfc60915591e6e162909a887b212c19d843f087a0e9c0f3479182922c0a37fc4e109ba2682372c1d518491556707877d0ef225dc2aa86fe84db0ea417c42038e6a43c20dac203036a0014681408b811609b216bc34505ae3f4c6c486e48ea31cc43f48ceb26d60d14226474385b21ffc1a2841f1b1232240c2833089c712e40094295852a138a373ca451052329c1238dd48dbb0b2c1a146c790c61e4c6018c1f179e127c07f4441888211ba12dc86304b61a4235ac75129c1117e0be845e8d630d0416b832e8d532e5c1278d2e8d23218c60441899be64a640c4868f82aa0052332c2471ba5128e33294da852f0a5c46d40ef8ffe03bc42c426ba10e128c3a281e5061209aa343c24d0e5a1e8a2c0c58107291a1671b87668c270a9c0c7855b002510ae12682470c26004c275901310150dce3ff842a834f21bc60f8deb08b6069c1b946838816388a33dc78d03cd19960ed88d88cbb15ac7b643a59f42086c1d243a383d60e8c62483dc8c9f0fbc15945f59e6221ea2f1c72d1455174643087ff1296027a25ec4bd16a517061b080b3020516ce17294bc8b5b01ec0f9404f948a19ec02782e71845101e03084068b572a4c0fb404f8cf6013c41593e68a1f143c0088df915bd143e1b38aa68a1b310449890c889af182c26b43b591ba0ed2282cc21167105b621b816d087d131677581c4897f17ec0d484c4874733ac92c406780ce15fa1cdc7cb1b150a36162828c869b47ac7a6899b1e090bae26e86550c450a8e4ab829785c22e5a0bfcb1302fe01ec5858609161105fe40c807b16160a5c584827509422f1c6498ba902fe341214bc2a31636050c14b807b16161284584429780f62c2c2c3801b103216d45e38cc5052d0a8e40c807b1616050c41d8b1317ea2c220a1c06702862aaa12bc24f1be612fc5314143831a0a8a033c2eb207205cc07a82a30c0a019c4488ae9069a19c40a14067a07205cc03381490c0a0044583858715e6095c16f8adb1245095e2c38ae922a60b141f8834d04ae192c44742eb80223a5c151860501ea00441758c9915d10bae583903902e618140a18671142a0caa0a1c17307e22d0c25e88150afa214444981e081eb0a8c0088cff054640e40b9860505d620641cd80670292050c25e80f50f6a0e8c55c93d5138a304482d8ab10b0e3c7455643a3a07205cc3da80670292050c25e83ab0c0a004432591b519ee43943878255139627341fa83f30d3a1acc35b899708aa0acc4758ab11572305c3c187230c7e)) (q (ReplayFast.packedGroup 6 0x125c02b815f12f902de008804f0072061c52a8911016e070c05d85b90b7605ac30281f082d705ac52240bb892e02ec02b41f18c120044012809d14aa00e42d8869709de109420b41c3802224440278039030e009405b8a5505b21ccc04e80650a1e02a430680f5038607cc00381f1048e015c24b85b50e7e192c11f90fb07822b4211fc7ab0022225c0b981f3258a1c3a0f8c73307221df45f584790b6900960128b9e838729142c5816b905a3754123839081eb004452a80390f56039e008903900ca05cc7d5857f05b2039c47f8c11107e050c16e40e78022183416c80650a1e039c07a90f9176d03d607380110afe183416c80650a1e433c0b540e780223eac2bf82d901e9038e2ad854f0e2d02de3068011009e00e40c383111469027601c804f0022161c48880b7013a038c092818681c7161c2f98a3500a20044399847908ee4e042f085db0cfa030490c84a501b2156c374409d816e00442c389110072013c04e805704d6038c073818785ce34fc52840e78022027402b8a55092e13bc20b84b72029038e04c8a550e6613bc9f2409d816e00442c389110be6013c123809d0b6a36dc11f80bb8fe20b9c23c9344813b004402785870be602dc05d83c5048e015404e8fc30fe20b9c9a28b9f17ca11fc34b85e10bb6070c3828810813b004402785870be602dc05d83b9078a0efc123805512220dfc6588187013902ee123838d07221fc41739345173e11fc0f840b78022161c48885f30072013c032850f0ed209ec3b6876b1e96214c9fb8a51072202bc02b8b991fba09dc0f980b70c9602ec20b85b9096e02a4583826315a218c463983c103864f1a05dc5f30b0e00442498477160e176c3188262816f17cc2c380110b6a36dc2498477160e17842ed80e701c60e6caac8810815f014482f85248073013c72480c70176091c05787f105ce00e42f980b704f6015c51a8493202909ee2968a8e816f1ddc5c184ef146a015a01cc0bb015e0b9c3f8804f1c92091c06380390eee2e0c27780570c1a28d201cc0bb015e0df4173804f060e02bc173803908ee09ec0278e49018e02dc19385b4816f02bc173803908ee02ec13d87f10022013c7248025048e031c8da80b7064f1824260403981761dc405782e700720c46249818d15590c1e373860d0b1509ee183878104f602bc17380bb048e013c72480c700ca143c0088311096a11dc2ab85bb10ba192c6ea91b502e607cc003917516110c4605d8771015e0b9c3f88011009e39240128ea10072124c24b83111032351a188c1f30afe21d43718570860f0c1c0608b98860f02ec3c0827b015e0b9c16c87f10022013c7248025018e019428781f308fa384c42e817302ee20546ca427b817602bc17387f10022013c7248025018e1cdc3068e8d08fa02de2da8a390a5a147c3bb40af8022013c7248a550e1600440278e490176091c057838f02c6015c52a80b7064d02be05d8011009e39240638a55048e049404c8057015e14a42a640af8022013c7248714804b0934123802513e6476c00985531fce02bc1c488cc8177013c72480110176061c3f88c2705cd061e52a8131072902ee0278e49002202ec0c3823f94aa02641ca4187830e013c72480c70fe20b9c3bf84791a35061e05d804f00ca143c008864b20be08fc02b818704fa2e647ee838d072207cc34b87f105b2061481c877f09023eac6188173028632a421041879c92329c3bc908723d647bc3f88733013223f205dc187017608fe296851f0ef502ee027818720be392406380bb1d1a47bc34b838d0c0a0b9c23e85b8830f013c72480c7002216dc2dd860914621ce205dc04f1c92031c00880bb14a2470c23e85bb0b72181434b40bb809e015c9808e49018e1fc43968e3104f6027628e8696809f0194008804f070a0e1c0c38a55013a031c098809910a6049465880bb0c2609ec11f837917321a3447a8364847f013c1c3809d018e00441c28a550132214c6588065030e02ec309827b024a04c411f88f520721a5c27591cd0ef509ee26985bb0c121ce211fc0bb00ca013c1c38011070a295404e80c70262026409281870c2607cc4298cb106f6143c0078173047e1dec3c091cd00ae09ec188851d1c5a365211fc4fb1b0e147c2dd40bb8022013c1c2809d10a61c8452a8131097a031c6588125275202641bd83e300ca143c7468683081e4d3405d817315a21e6c5a140bb8be636dc512826b0d361a5a04ec011009e0e1452a838712221cd42c485d700a60c1c04e8e8d02ee337204ec04f070e00444888589070a295439a85d700a60c1c0c380650c262f5447a8379047d013e00880bb12221cd4127804f04064adc69792b90fa5013e02780bb1d4a060412787350022244425e8781175607cc04e8683081e0eec22291ef0886164c0b98ba70a4e1eac919871b031f35245ac409d81763a945d58781072e00444888587013a0f8c62a818f066a08fe11f8cdc866b07cc0038dcd02e5063e05d804f049e1cd400c8065207223d45ea8bfb0c2506061278d39148d02ee02780650022031c1a380bb14aa1ccc1c181810be60cd4309877f08f211fc27a90790b72481c2f0800f0dd21c140738d608303004405d8a5507060ddc3998347018e01940c780f3148a0de447a8181084620a495b90b2884703ec01d4181830218345d1418f802202ec52a83830e66) (ReplayFast.packedGroup 6 0x94008860121f2021c14c40998022180487c8025155a021e7e58808807301ec58e80258022009400c872f0936084c67f8ec4804b161c0088c9529c200941738587064900962f98587004a02649d480330f5d00962c380111929003e006807b03e6073425e864d0d46201c07a4007800e15fc03d8025155e003c0bb872d000e15fc03d80250146314c04f400f800e15fc03d80251669001e012800f03e601ec2248087004a003c0f9807b0072001c03282671669021e012800f03e601ec01c80070b7e2c2c5998a05001a12f435580650a1e0da40088ac9058a33dc1d5833b14d6272c4e289cf13a20bdc4868997123e263444a9033009e022c1f1809d0d3a1a8442e827105661eac4a088c70b92021c05087e10b06013423787568143237431581b308e60d0a043c90d06760b142c2808711ba1d34191409d813a1614268409d8676028404e80b08143065c3ee86fc813b22cc45a821b12de17ac66f408b96162b2419d8bf90976022c05891ad01a1013e02583ef1551001e00781f300f600945858a05001a12f435580650a1e0da40748007165e013c56482c519ee0eac19d8a6b1396271417b890d11ba247c81881b30c4e188c04484ff0b91013e012800f03e601ec0504039801e07cc03d802516162ccc502800d097a1aac3ac80650a1e0da400881731c5e435c66789d913ae332c6208931104233dc1cb83ad075e2b2416c803901d212a459786270c46043c285838f191605041af842d118a25141868167016a047423280cb09ca14ec2ea4039801e07cc03d8025001a1aac58580650a1e05cc7178ccf13ae310467b8ac910420e5c01c8807004a00340a9403985b201945248230801f013c40380af004a013c0078173013a00e46d681cd001a01942878369155612f45528fed0175003e42f8b8d001e0e6c73b40af80221a7405b80af079102de01c8025001a12f435180b7106e056455a40b780ca143c01c8dad004a003425e86a316220fc40e68acf06760b1450886b90d6e38bc1cb91eb0a061ed441f89d913be240c44a8eb30b21027602785bf007236b40e68025001a12f4032850f0c9602dc41b8ca3072e47ac42f850302e60fc461b80b707e227644ef8903121a225404e8b33159e28443ea8659058a0cec4fb84a3087102764ef889513b2243448183f10ca619345028ac917f20b1419d89f705f21e8c0d088bf1efd013e01c8dad039a00940068065013a192c651885f0a1e03e40278ace81f312f4287864d1592013e162804e816f2c2c3268b10813b02dc01280391b5a073404e81591946217c0b980f5801a03a425e80650a1e0da400880f301763bba079c01101cf3a5c58440bb858a0cec667885104fe34f44ec89d7112606e448189310c4e188c046817108e60d0c46485c904da047204ec025001a00e46d681cd00ca027455240b7804a0034008869d1cae02be6cf885f001e216204ec50f058a013c42f88bb156d00e6012803919460564551400f8f92003a01cc03917562e6404e87f101f102763c98039004a21b442f81cd001a0194008809d172e1fd416181731c5a143c69a89d9166a12f42bb88dd15a22c4c19d874d1a7902761c0804f8506143a01cc025001a019400c8735049e00e45d58b991be63a940ab81211946101442f861309f900e6012800d002224442cc824f0e6a0b9425e8a63148e41341018d2f1062361c28d885f02e600e435190150bfa1edc55a82191a8500e6012800d097a093c523883110be05cc82684d90022244469782030ae61cd447c89d7126218b4087944325310096032804f00721eac04e80250ae6162425e80c71be64a640aa810f016e02bc7468379173205cc7b7904d17de13647ab89d6815f02dc0278025018e4a642c48df3021e0e5c0c484bd0ae6027401c81f3000e02ec057841902e603cc073904c81e71e046c788f881cf05cc00387ab09b2039c31640bb809e00940638df3210e16240c087ef00ca004405d852b01e616f418485b31826083a079c0c70c1216bc36d8aac817718340278025018e4a642c4904d1be6055400a80711b0e060400885bd060a204a05bc04f004a031c94c85891be6055400a817d03020624008860501e61c5c38c8871015e421c293851b209902be94c8df302aa095a012c09d00721eac0278011122202dc01282e7048229440928099026204ac3b99009071a02bc05d80f3236a0ee4980851c8177192c1cb81731cae02ec346870f03e502ee8f58696815f0044488870b004b02dc027801114aa1ccc1c480af0efa11e4012905f1e9d009605b801114aa0e2439980af0efa11e427784d91222009408780bb1a3612f404e80390f56192c34b837902e6395c31480e7a0fa20f205dc0b7002229541c48733015e1df423c86050b7202a407a40af816e004452a837f0712027401c87ab009e01943c080af20be14b45cc805704ee039c0b580bb115e21c422f813482d707cc32580bb207222bc0b98d5b039650f2073c04f016e004452a8389015e417c5cc852d0f02027401c87ab0152039c05dc1f30c96001c34b8d5b0c7102be68d87810022295424d80af173218342db80a90626225c16c80b7021e027401c87ab00ca143c07381f3000e21dc00d84bd0bba271448f8b590ca2189c1e082e8815f02dc1c4804f0c1a02ba05bc0110072013c0c380b70eda0e4413e8d391a36))))) (q (q (q (ReplayFast.packedGroup 6 0x1a3c1ca401581c60f840e780151911013e0038b70807f1de421587768063001c42b85f510b900963ff8d668023001c50e8b0316d6046c08b86fe801f182c196400d859a0a3a003c00d000e0524008800f004a2c7403d81f30afe00c401f8c431f0d00fe006800f004a2c7403d81f3002201b2018cefd00190096006801113d5003e1a3800d801a03cc007400d801e013c00683c9007e0d9c01881f300f62cbc29a8024807f001c0a4803f0a1e0f9403f833b00ca243472a800d0792006c25e857d00b24574043875511b9021e04384db1996003c0088d730b99019600683c9000e021c03f81490732006c25e89cb181607cc018c00f0022217c6dd400d801a165c007400d807e143c0038149001a319c04589d8801b013c41d800f006205ec72b81f300ca0032045c03f0a1e01fc19d8059000e45744868ffd03f2240c0a4839907ca003c63389df011622547f5408b800e05241b3821d03aa369203fc059001e0044777400f801e01fa032c031000e026c072400f80b2013c01f801b097a021c00781f3154a2ac4328857d156e09cc556400f956e006c027803f00620194007404f900e2ab402c804f011600c40e88ab68117013c04f85fd00220a9469481f2809f001c0a4809f003612f441d85bf00b200fc8ae850f010e400c0f9807b2726194460589cb13a2240c4868895031a4e0c5648b0b06760be4027808a813f001c01880590292201c7c3403f807e3dc453894f300f607cc7b8800d097a021c1a9809f0022136c0508d250791028632683ca813f01647b88ac900f607cc04f885f1d722b1a04fc03100b2001c0a480111dde3e1a03fc0590062001c11d405980220d7c6fc808700fe003425e80590c9a2c7202cc07f001a12f402c86f1010e00c40038149002232d44f38b1d277603a403d81f310be05cc72b883d16120fac5d6835113b2275c593856311262c7c4ae89b3104e171416982d50f89027600d84bc80cf04b4804405980220d7c238835f002237e402c806710be03f2033c1f300f62c7202cc01100b2339439680b918a62ab202cc011099205cc1af8031000e004465a80590a6e395c04f8067013a4b6c2548b990fde3fdc76695471f79027e0188007029207cc7b886ab00f645845854059996a001c0a4817300620d7c008809f03e601ec02c8d0f13ae31046fc80e1001a2c2c3558c4a813f001c4d48cb502e600c41af808700ce30dc00689d913ba12f472b895d131a2cd45a185e90c9a2ffc68a86fb155a032405481930c2a041a04ec051017e0f5204cc761090a1d7a043c031002232b40188ab480cf0a14128406590be22ea01fc03f006315fc03d803100ca019c564857f00f63d440504067828615fa032c09d00630634032803100ce2a92032c213156d00c655b903902e6001c0a4821315f1009680a818d1561003e003801110be16aa003c09f000e07cc012800f006205cc02c8d3513ae31041a38086800f003c051809f00ca143c04c82c5004a001c00880e5080a21b44c7882f0de212f432581731cae0f8c42389d913ba2574665898d156215f48b58ab51d22186c953400f8146003c55540a3801e0044073809f015e056405184050b5902be30680af03e60d9c00380e5097a003c01280b1161a15f458a809f02a201942878099058a0044408885f1d5205ca058c01106c6306a057c099001e004463a817e813f0264008857f028601ec438809f01460d8c7d3409f802215fc04c81431f560276152857e8133027c04c857f00f6003c04e8b0b0c0a2b14050c0111825027e0078aab013b02642bf807b002202747d58ac8813b15fc03d90390022300406f8b1c8133003c0088099158a07340f9807b16162c2450c8aaa8133004404c81cd0c762b1a04cc031000e02746d0809f03d6026418c84bc813f0d64008809f1025021e03d8007001a2cdc0438b30813f07cc03d809f0f3e2cd204fc031155a18244b0409d83e601ec5688ac917ea2b1a018c025000e219c20782d0801f00c40088cff001e0f24018809d013e009407b8aac813f004462b8b24813b004442f884913862ada018c00f079240e400d8025000e01942878011006201ec0f981cd1ee60f8c04e8e9d142a2d0c5688e8716b20e0419d87a8813b01ec0f981cd00ca009400d9039000e00447b983e303ee14c442f80e90a1e03345db8ab500f607cc0e68065004a001c287852315622a9455c89ed0bd20b143918933111500c60088984801f10c40328025000e143c41d809d03e615fc07281cd00620a0c018809d03e607342bf843100ca143c1628ac9159e003c5524031804a00440188cff156100c61b480650a1e001c04e81f301ca12f4012857f07e230dc4eb883b1cae15f401880bb0c960b144d98b6304ea2c9a018c1cd004a2b1c5528ad1006209d204ec0650a1e0fc461b89d913ae240c620809d013e028405782c519ee0cec603864b0c1a0caa057c01119fe2a92050c09d013e001c1098a40813f001c03d8783166d0276032850f07e230dc4eb8c4100f6019428783f110760094003881d103e05341d6809d001a55145988a05166e2cbc95384830cb6138484d802f038902764eb8c41103e20741cb8b91013a0b647ed409d8c9600945688275158d00964038025156d026600386f103e629040c78172810f3844599403992621bfc3114025804a00e404c81f2804b) (q (ReplayFast.packedGroup 6 0x107c048cebb004901b69e985a5003e168a017c2c3004e04d41a28426804f1ff404e8c9f05b6009c05f80b5050614a45cd40278786336c01387f50e76049200dc037019a1f943f182c300fe03843c0809f010a0b9402780cf010e06cc1e4809d0c9a006c4ae8ccb0b4a168c2e7806d0152122c28a8bed01922e6c01780b1059e008a017c3450ffe113200dc09d0c9a021c3f280b701be24b44bc898b0c4e188c83185330122138400d879105d60b34169836b13d20f4c489833c8037024406f83690786047400d88c9005e02c20d9c2e5019e021c01b80b71076013c03f81c701c2027c0d9883b009e1f8c3c087910f0e02e418341c78172253a067c085013e00dc06680e1016e037c83480cf02e106ce28885170a2a411c4ad8dca82e31e1c3c28140819f021401b80cd013e038483482cb059202dc06f82e30f0e0b1c3c882cb0592013c042809f01c2037c3c08171013a033a0b8c7e50c9a1bfc311897912ba332c5f685a2819f021404f80e10792039468f864b00f100de03f8347006e0d4409a8791058e021c1a582d3059a0b5404582c301c2037c1e68cd10bf20b5c62d80a903ca28bc23283d3040622fc04f80850136033c0f0825704a6079a067c7e50c9a34544ac8cbd123e3be43138171019d00de0d980b1058a021c03f8caf03da0d5c1db82c3061a360c0e38781006e28bc19488ec83670d1c04580e1016e1e040058085013606cc04e83c906a6013c330800b013e0d2c88883598fca1f8c4ec89d712ba31045d985a510420bbc0434353813a0f24005809f00fe0ef441b864b04a60b5c68f833580f2021a0d9c00b068e022c16180e10c9a0d444df81b3021e0cd21a8c0b70f06013a1a3c07f0f020d0626b80a2866b0f240238334867f1364139433b8a521d1a19ac7e50d463f1c41e42638262098c39787f48667094c02b432b92b23044817432781c21a8c2bb8ea8864b0dd43b3810f09b2056218cc235046e01da128c2510426004a189c8331062094c60f4311873e0502184c0df0d8219b44898141067e3b92183c0cd058e021c3f280e101be20cc7e988310c96094c3518c0d05d2275a182c13522d9079e139935904e906560cb819503cd0bae3c882d300210ba649882e909c2188a174c931126606f4169880485cb1e0c05b42dd972e1aa47918df281df03bc89a8f3085a3195c2bb850c857715a43089182854f0b0c8ae83bd10a90a962bb8fe9140d0a8605b87b51339087e163821e853f024c14b41cd8d3e0732101c019005500fe101803e83031cbc0c0429d8ffa36d214cc05110350a3e30b8696850b185c34c42838c2e1a4a09bc617026d09ee30b84fa84ef185c28042758c8e12f2139c641097909b632184bc826304c425e426b8d0212f2133c6370979048e09184bc825304a425e412f825e12f2131c6350979095e27684bc84a719fc25e42518db212f2127c6c90979092636284bc847f1b0c25e423b8cee12f2118c6750979087633984bc843313dc25e42138daa12f20fbc4e9097907ce27c84bc83e313c425e41e1986612f20e8c58f0979073e2c484bc839b193430d401f803e227a02ec65700b9072e37b86f483930fc40f041c38bfe32020dcc34b1cd506ce20a8f40831f1cb46c8401b80361d0a0c6c57705d5062602a8486830f007c2a5402b868a00aa011c023110106168ea809c80cb1b7c03241819f3e1d42069c72d01a5008601088a482ff34e44bd417d8e6247ea019c587006505ee1ad83a282ef09947da417390c20dca0b5c2e1172e29d20b3c6450979056632484bc82af036c1708b9711b629d404982092476055c14f82a70fe202f423f877e82af200406d834f0665054e397873101b9054606d923a829b53845d24149865e0d041a48f86800f001c2824145800e2a0a042c0070109050e00382ba8203001c0804135800e254203bc00700ed047e003811e8257001c30e4125800e339a083c0071ccd03f60038dd081f3001c5da40f7800e4d6a07ac0071dd103ce00394f881e3001c9f640ed800e506a075c00725a503a600392c081cf001c99940e5800e4a2a071c0071e3d03860038b5c81bf001c50e40cd800e2c5a05cc00710f102de0038b6a8163001c57640af800e21ca051c0071651027e0038b468137001c5bc408b800e2ce2043c00715a901fe0038b6480f715d433088211aaa272c4e2819512ba332c6088c610b4a173c7958ccf1aba1b5a036ce5b0afa023c76088f311ee189a032c4b90bfe35d202cc7fd1782080c1268013172e362c27a855129c2179200ac00716ca0b7c20f87ff002a0cc41a78025800e2aea00ac41f05be006c00a85810719005616f841f002a0e3c1cb8227000e0d7200ac01b05be107c00a8059054248343ff93a90e5e00941ec85d90fe9009600a801b030a055c9d4810f05be107c02c829d221e0a84012920d0d3a013c41d87070d9a21a42c689af068a001c00d84bd16d6506c6f68d9d1c35016623a825300a2061200ac41f05be006c02c82490029016693a8058802b0b7c00d841f0392443c1a280651e6254a4906824305be006c20f81c9221e035c07580f1002a004a032c0db05be107c00d81c9221e013c03281ad0192001c00d84bd143a2dac5a38e51010a2d742be8e5b12ce332c498921b0c4e188c3c5875b1266051404886fe80cb001c2f38b79165203b41964059871a) (ReplayFast.packedGroup 6 0x276448185431dca04560db888282271e44043839901620f9404580df013a15dc39194ab043e39d447f80ad03fe13146a540a780fe02c43c880cd07ca04d41a3808b003602dc3c082e5009e3e741e4902f13b2275c48c8723000e24cc07a82310ae608fc41b8ef704d9022603f801b00fb0b944e0804e80371e0403f8341003500d648f88fe8037028c01a83c90036027405b87230f0e1e1409d87fd01c2022c326857705ca013c03f80df0f02001c46988f311ba26544ac88f7133e06242f381130b5202a4044869d0d4a1a8403e81ad014e05c405680871736052c24f8fd2814f15dc3d68723118a086c053862b09c2061c0ef40a78c4241b42e4408981521ff404e864d0aee037c31181bd021e022409e86ff035a2e5c03e81b3027e538405382e70f21044e05b85bf031215dc39188f311ee19343d6807f01be122c0d78623037a138426f848f126e24f449f80450966044c08a8757043607f401141af8bce1a7403e873102550626391857711ba267c47988f711a6256432687ad01be27bc2d281490d4a1a840c48003000a1384233862b0ece1d5c09e828709950626245807f01be123c49e8045015a049404341498aee188c0de84e1029104ee070808b0c9a15dc06f809f010a03d404d813b02ea25e446981bd12b216940a4c48f027a10a209fc09d0c9a15dc34e8d8b037a188c7ad82810232226a09dc09b13dd044623d8d8081f3125404b80a583461702036c0e101be027c04280a4806b0d1c00d807f0f02079c01a806d06a220ec05c81e480db1e0403f801b068e00940f38035016e1c8c023808b038207441a883bd106e09ac129805703d20ad40c48251044e090c03083e3070e40bc0ac89d709b21a12030c24b0e821fc4131838e806b01fc00d8347004a079c023808b016e1e4403080b1006a0d443918b9313ae289c48c89d911ba150c48683fb01c2037c3c3878500da37841b68235046e19b41a181710222198c09d814880db0fec3c08397106e09ac129805703d206241138375027e05c4462866d136e07fc8bb40358f2202c4391883b01c2037c3c080cd01f2377c4ec89d70a862464513806d006a0e5c05c8832806b0fec6f0836d046a097411b8785068600d408881498d5a158464140618f2201fc00d8347004a079c05b8723008e022c07080df00c203346b883eb13b2275c4ef88dd123222542bd810706da0dbc12e8785006a1f6c21d4107872e0e64956808680db1e0403640f9809e198408340618f2201fc00d8347004a079c05b804706a2022c3c0883b038220040e885bf08620c5439180e101be1e1c3c280610af615e407c8d1f13b2275c4818997123238dc35f8087061208dc3b381af07c60ffc1fe80810a7631bc0fc80a302921fc46f280bc835f0744192821304a210440a8408183de01dc4a6808081f31c8c34e86af0d5a03e481789d7123238dc18c832481f31ab4357872301be0f8c1fe85950a2607bc03b8935128608dc681899f1206265c2598c6f03f206bc3588f1b010d018639188dd12663aa44cf89d9132a1a7435786ad205e3e842ca81ef00c224d431e894311ce06d463784ad096603e423389ee83cf02dc193808a83cb479c419825323d5070604f80851d7905363988dbe819f086c0b840bfa0b2028a01cc503019e36ba01bc397075620dc027402784d60cca00dc0a30036022c03f878109ad006e01b82c300fe1e042cd801b013600e405f80b1026a0b14043802706a102fe051859b01360a8c012403980fe006c2cd809b014600e440081e480730f243c0807f0036179c2cd809b0146011c01b82c3016e00e45cb807d0d3a20f44ec8997017e06cca70814d097207040f2c0b1058a077e04381c782f600920e0c2a3221a0cdc7c384ab0f2106ce3978de4817f026c5cb81f918de12b40a6872f092a0914244407d972e1ad42ef40398f0201fc39881c100fe1e0400d859b0136028c03e80b70e6206b41e487e50586038406f8f8b0e7e1d0424f81df03ca015c0438f8702720b1416587910162036c19b83e3268640bc2e5821313ae1a74326803880fb1e1c05b402f828a0f74012401b806e1e0401780bf009e006c036c64b017220c200dc0bf009e00bc1e4801b006e033403f80e1016e1e040d9806d04aa097403e832b0fca168c24585a501520b0c3c0902f13be22544f4833905da021c5cd8bc5061e0f0c0f5802b026901f61e480cd0fca1f8c16180b707c603c41f983f51d76200406d8633066e021c0fc89f905920b2c02381c712b201f20e3cc1113262f6462f8c6f0ece11b403b41b3806e03343f287e3058602dc281850b0a2a168c4ac8c1117b2011c8178d710ece0f8c3c880cf844e47ac1c6406d809e0f243f1807f0f02033c03680870172253c183879080db013c3f28781058e0b2416587910792038405c80e5205e20cc4ec89d723d62574498806d04a5033e02783c9019a0b0c03f878107c60fac0788ebb0f22200406d8633066e02e40728833078a47ac4fc833a817f00bc1e4801b006e03343f280e1016e037c3c58661017e0b241658cf7139627144e7895d182226349e98af5205e14e41f984ca817f038433083c9058601fc05b8087008e02fc07890e5004a0e5c62d40bf868a18cc1ac8bd0805f0b9401740b5858a1e4400a80b0805f006c2cd82c300fe1e04027802f010e0b1c16287910162))) (q (q (ReplayFast.packedGroup 6 0x272c665895d0ca202c404382c5004a027c2be80a322aa003c0e6808a82d3051404e808701be10c4051818510b236c46ee8169011501b60d4886908c205fc15b80131e6205e438d85270ad901463c0814500a2016c03686d10576028a036c04f01c2028c0588087058a051404e8025007a049c045864d0aee00f46fd89cf131a27346bc89cb19962574039830122aa0aac0e68749013e157c25c85ff09a9016e62383d1028501463c080b1004a051419c83c900a21bbc04382c5014600f4093808b00b61e4c62380b7008e068c036882900e2027c042809b222215d44d6807913b2275c20980c90196197c4ae85431c0a008c7554071807a01cc25c85ff0602085c26a8e4d055635042af85490fbe059c00389aa80db068c1e8807300e211741f1842f23ce192c0b0806d0bfe085a02dc03d1e2e1bbc3c0804f015e198487189c5182206243d3805b0a4e14ac7f241899fba068c0c4884118ce0f8c3c883bb08b90626377869d010a1a8c2ff81d10432085c0b0827282d70f8c0bf827282bb00f42b48611042e393470e4051879202c401281450672021c07082c5035201446238fdd009e02dc0238171011605ac0ae80571a0a159c0becd5f01450576391878100aa0ae40ae943d25ce120c32586570ae60cfa0b8c0cf0145030635980c082d71a7412480c18cae3852028c0e1028a06a40388781004a0ce4029805102d60aac4e087a7018205c484c8611014505c601e80a28183051407089c1009e02c404381a9058a0f2429885bf0bf61b2c3da817107c60fec20084030f2209c48f78df3128e052c5cb80c1011615dc8c88657139645544ae87270e4a01dc2f68f1482e320fca1e89db0c9635e438b855f0fbd05ae0a28073004a0c04051415d87c60fec22c91ef0f21054e02b812904d9052e07581e10432092413940c19cc60304521413d83e209ca085c10b1c521c62093c60b08d60cb200bd0ed002d04564378dd30e3d044e0948274814b00f424a80a50409041e01280cf8042003a02dc0b7009e021470a400f807a003a010c5f108d5006e00d807f05ca013c010808b004a016c64380a280b739a405140218f02006c010807f05ca013c05b8787020e027c2ba805b019e0f243d6872301be2704066811309561e4408a864b04621acc09e41159382033408a883682271e0400d802100fe0b9402780b70f0e041c04f857500b6033c4e080cd07921a543d68723022608c441b81150f2247ac1e280a3093e15ac29784d904ae0494113873f0ece1fbc3988455027e276c4fd412585be0e540978131002605f410582c1055104563d68723013e15d46b889d71cf6021c08a80a282271e0400d802100fe0b9402780b70f0e041c04f857500b6033c4e080cd07921eb439186b320b63aa44eb82c31262028c0898837024a1e4473d8087022b04547e94125a3d6127c2b5852f048a09da089c0df0c961a2409e81bd0f22043c8f5838e819f02dc39180df013a1ffc4e087d7208a05cc4dc8f9d10c20574066864b0fa2021c42c828107320b1c34e88dd076a25e41f481bd024e188a02dc0cf0792011c05b8107014601fc172804f0042006c34a81130ad2027c2ba87810f2213cc02d864b04621c14388870d0d66416c4ec89d7199624c431184d90aba12b42ea80c9057a009202dc7910e4615d43c380df0f0220dc64f91eb010e127c18d84d903ee1acc82d8ea913ae0b2416589311c6e188c31687670cb205c446288e9023a016c11c4113816e1c8c06783c9008e041c00d80a3013e15d4172804f00fe1e0408989c1019a35c44eb8e7b010e51d408ac49f0249044e05b8723019e0f24083809f0aea1e143c382e5009e006c06f864b04621acc1749402819f14c4083809f0aea02dc3c2878700fe0b9402780210036037c3c0809d0ffe27043eb90450da226e47ce886110b20334325808707c60b1c1cc81130e46246c3df92e906da045c11a80ce81bb17dc06e41078036008408381150145041e03f802100361e04083814b193a20042fb84b7017a05ac3f7815315b60cdc0098209004905ae05e8801004a1fd40a68b96820f006c01082e5009e02dc03f8107029700840a5801a81bb20040a68b970bc2054c6f280dc829705ac01241078296104406684ab0f220f8c1e488010f0212b405184b7017a40bc3ed89d913be00944cb8895029a041c63780dd086e07e4a82414b82ba481209fc13104d904f62bb83eb108e275c498818d05d1045606d8a9481d7087411d805680fb39ec04340218036008403e807e814f1a0c22e4089825e093c01bc38f0fe609b2010c0b10112021c16281450042027407880cd016e0f241a3808b0036037c3c080a7009e08c401b8047205e1e1c3c2830313b2240c2a18eb30229029e04382c5019a037c3c5878901da09840a388891206150c0db80ad110502263c0801b011200841a88231193d00860448347011602c400d80b70f0215dc172804f014e033403f87d7079203c481789d912ba00840438c9f0c96374c34481ed260e02a42d4848b19d61d12010d02f0aee275c20989d912061e143c382c501d624cc7678eb3030e008417d40a781120b94027801b0f020ef443788328113022405341138aee150c46e872b0eba1d6c402891c814f04d43c88347011602c405b80df019a0f940538087028a0e643c3878502260f24023902f0606) (ReplayFast.packedGroup 6 0x17fc03f85e30f6a022c41e89d913ae25744cb8c4100923e5469387030282076c0e288c511d224fc4a2897312760174070866101fa0bd417980f30fc215e433681ff037e1d5c11e805f096503ce4ae88dd266216a202ec79112621d6437781690bda15dc32b8e9500ba1692016c09f005a03cc03f811f81461844031804f010e037c02880b1004a051419c85e3011615d432b887d02d21e42079c0a3005a1844012803d067205140d4909900c6013c41d808700a202c403f85e30e5a2fec04587b528ba20f43c889d705a205a2016c025014600b4007807e805b038404f8063009e021c05881450862022c04d85750cc200b42d293d305ea35544108bb1023d018e031807e814f029c648817c814f1fc439981310725018e0a28063183e009402880a3014e038401e8087016210c419c8f17024e050c02b808b079204e40d188370c9609ac0b086a3042e38142f385ff0192027c0b780791996047c9f540738bfe00f48a580f280c7053c0a2806310c60f2402a8053004a014405180a7007a02c404382c5067201fc0938097106e022c396845108a602dc18081c100e601aa0a7c145004a014405180a70a52053c6c6807e80c70624346808b04a615dc2948053028a009402880a3014e053c03181870d8e01fa0c3c791028a009402880a3014e038405883c90d46245403f87210e7d018e0a283bd00c5053e346808b04a615dc325850301c202c404382c500a2051405b801b0f5a1c8c46e88d312f2267c6e080111c1a0c9c1e4401189c2006c3b089590aee037c3c88237045e01a400881870d4a169404c86f3073e053a0c4c0511061029e43780a71fea3db42b58c1e82fb091c9a2868304ce50120bcc24d0f961de20b5c7531f4a0d0a0b4c72d0352052c3418169077254220b4c1a901d6059c0f891ef00da015a0b3d381209a004c0f0824f04e5052e10c8299209a052a0b2d0c31c4e126441e412382461bf46418989130e1ef43dd8c4118223e5440e8e270cf5048e71586671f19047e8618e27107a1eec2734095812a1dda053c86f291e20e415c8dd2812b07c402b40178352184410b8def002e0574035406f8afa19342f48ef90b4a0324353405180a201fa036c1291d4a05940f080b303e609d2035c5ff007a03cc099810d0026005c0af84ce80a301b41e480b1010e0b140288781004a051419c806b009e01bc07080af012a06740d180131fba0adc05b80471a92029c4e28c111c4e347c08f869d010a26c40bf81d10a4209ca053c04f103e03a41cb868308b50256035806d00de02bc027808700a21e040a28339012a275c6208049103e1e441cb80a6812b01ac036806f015e038402783c90162021c16280510f0200940a283391c4e025415b8013023e05fc22e812307f61e441dd91ef1fba148405b80471a3e352434e808503a205aa091c0e1205e210405b869d010a1a8c7ee81d1024609b208fc78107c61a0c8178841107e31a43c880b70d461ef40ee82b3074243fc97d87b11fba232c47589cb117a04e44818dab05f90256070846308c234e413e83e30d0621041ef869d010a1a8c0aa809383a209b2037c06b009e01b41e4808700a21e040128145067206a40378013056e024c4eb809508b20f8c61b4095867205143c0808700d601b402780b1035201440378013004a0adc04989d7079205a4036806b07921e040278397103e273c4e289cb1a720ce40a28087016206a4028806f0026009415b809313ae0a0416283bb23de3f742938521016e40bc68f831708061a7438b85e70c0e17ec08f808b013e318446e854301821cac0b38077021e02ac04a40939882012440f8791072e102c22c406f81620514035804f00da0f243c0806f072e207c4e28c1101261e548f781699dbe1e42049c06d00d60f243c0804f00de0e5c40f89c5182209f469c8145016e1e9c68f85270d3a05f2037c145004a02c4028808700da0f24035804f02d206a43c083392a1201bc7ee8057016e3414293809313ae31040748089232205c404540939dc6347c3c8869d01121c5c81185fb013d01be0a283390162021c0d4802500a201b41e4806b009e05a4037878101f6275c0bc85fb012604cc7768a3682f3027c3da8b9320b61e4411d808881f7021c0a281a91882012440e87910c96048404480fb2322022a0b4c6830f2201244eb8ede80d7014401281450672311c3ce83d102d205e4437868b291e0adc009806b031637bc2b641798f2601b402881690792051462381a307a2028c1f180b1010e0b140128145067200f406784cf0116004c099809f010a15d4150416980da0f243c980b7028a02c40438c4703460f443ce82c500a2009419c81a708b20adc00980a3019e022c0e0813381b203ce2ff844a80db051402d814500a203cc3c08025067201b40708bb902f205a46c582b7014604cc39e818482d305a43c08339028a009402880f300da03840bc8bb9035e0ae415b8457002603640c881890f9a381405141af8f020ce40a2802500a203cc03680e102f21ff40d781b3002606d43d38f17014506d63e5885c836706746b280d904fa4bb40c841af8f020ce40a2802500a203cc03680e102f22ee40c4c52b0146061601e910682d31e0419c8145004a0144079806d01c205e4027816901e6362c37082b708b626c49378b8d2116174c0514179809e02746fd89cf131a)) (q (ReplayFast.packedGroup 6 0x6c05b80470aea1a540698087004a184401e8b6f23d600dc0fa86b313ae276c75489311c6e35e4164818d1b8218fc3e084e1024d00de16f80370332275c6238e3702522bf431f40d385160092065c07f0146017c06683c90116027c2ba81250f220fac0ad87b51ae227644eb89df1206225406580d3010e0e641638da51cf63b644fb811b0189032e3c98791046206640b383971fa6032c043415b879203343c883eb00be022c04f8575016e40bc4eb87231cf6077a092c07f014604940aac105004904961b4805f0116027c2ba83c901be02ec03f80a30dde006c05b80470d2a0494359905b1d52275c4ed8025126238dc6bc828b031a370431f87c1010e13840dd812785960b8c253895311e215945f187de824b02dc02f80cd008e1c8c00d82df013e022c40c803713b2275c4ef895d01ea38dc44a8dc10c7e089c012828b010e04942f3803d16de47ac0cc8127072504962ba80df0dde33345f08d230b4e142405480ad05de1844185866f03260abc21f41058e5a1e4c6f3834c81973c1c6d240378462342469a8c370d3a0f8c01b8199078a47ac2b5849f0a5e095c0fb813f1a76049205dc07f014602ec0e3802c817701fc051805f019a0f24045809f01e202c405d8791026a06bc05b8105143e426c4ec89df1206243444a8d0d0196071c043839913ee03146d2410580fe1cb43c983c9019a028c118819902ce3f4c0438025029a3c146f181e10c2200f40d5815b02aa041413680c92075059e2b5849f035902ee02f808b0aea02c407883c9019a037c03f8369036a1e4c39681670316287c359808713b2277c42880bb04fe1c9c39282c51206225406586590caa27dc4d041b5816203c402f808b079201fc05180b7035f077c817857513b20b14792415782ae00920d6c1f10a5d062e16c83c3193e19942aa4187900207440c581f3030d02565cc8094834f04a475241678e5a1e4c0a582310332059c0f891ea833308c441b41959c6e001c6e084d9031708fc11881d104e500de623882b025200da09fc1e1027d041e08380a283130f246fa89df112a27644868903019a037c07880b120ce12ec16281ff13ee1bfa0c3c0bd1961057616486dc829f037c00d80b70f5a026208cc119278104e61f38ce88267089c2ac41318df61be466f85630329049e0948c46823f10740c8410b8b0e1ff42f786cd021504563f2862a82171bb488f8d7481871fcc3f5820719d902fe1f6864e811f022c2bb87590036037c46888dd22d611544bc83ff0ec2026432c8068811302c4182879080c7018c43786890cba028a031c0e101121a8c031408981c21d643da80890116006c06f883d13ae24c471b863f044e018c00385770c9a0b0c03486270f22043c1de839280c7027407083c90112022c3ac801b0e46037c281806313b2275c6658e371b8202fc2b981d103c224cc04f8085013606b44d68ccd0b9a023c2578294817f094c05f8087079a030c41b40bf84a61d6400d809d0792018c4eb8e371b82136413a810f0f6a18fc4ec89030112022c3918503086202fc3c880e501871e7403f40bf9232037c11782371cf60c2433683111bc1018e04e80e10792094c8888d1f186e027c34e83e303a209cc031852104ae039441b8791079a113c7718f87056202c2044c68d017e015404487ad0d1a1d6400d8723021603ec4eb8e370c7e089c0519059093a182c08a85bd0186021a08ac5730fe639ec4998791058a3b9c20480b082171a34348807e81f703846fa83c8817f073c05f40898d1a181c43781a9022a149c4184063906220d413e827304da2f3c9764059843209ca028c04922f100b60588087058a014401281450672028c01e8063009e00b41e4809d00be022c2bb865700e20384044807f012603ec48291550f22006c39690090ef201643bb40fb8e421c8c05b90090ef21ddc02c94cb0442088c15b8e8a81270674099408980c60ce40a28025014600b41e4805f00e2038404e804f0116195c04380df0862027c042809b00e6280c17a88211aaa31040c9896700dd01ce4ac8c1512ba32f44c4819880e3027401e81a90c2221a410b8071021642640b082850da615ac8c140718c2206a410b8071097d017e0518025019e01fa016c07f005a011c00d80b700c6013c01280a3007a02c404382c5028a0ce478b80cf011601cc70a8d1f0cc2195c4eb80e1188206a43088b6f00be03a484c805723de103407d40739e2e00f404380df00e6027c04280c10aea06a43088b6f01d6085c84c80572a1a057c43e80890f2101ce04382c501be17fc03580e10352085c02e807182c201ca035c723214a198435786ad139650f48aa87a5132e10042208c6e80bf06a4075805d80e201aa016c063009e0094051803d00a2051419c802d0d3a0174325807f0e5a324c04586610cae03840b481a90c2237bc08f92cd0126027a02ec07f005a018c0518051016200940a2872d1926022c3968c931e2e013c41d803d010e037c19c87b528ba1e4402e883f07c6017c07080af010a1a8c2ff80f30346081402b8c7f03e24f22079c45d077601ca02fc72d19263c5c01e81a90c222dbc0b4805703ea0574035809e80bb0b144ec89d7132e31047ca8d270e0620840a081c505ea24fc49d80f308de1f8433681ff0ead00b63ac8063009e20ec05180b1010e0b1406f8051004a051419c802d0b7e) (ReplayFast.packedGroup 6 0xdc71b8931083e0b7c1b480b70036037c04680690d4a06340a440698e56027403e822704660e5444d8bd6809b027405b801b0c9a037c1cb83a9074e32247df810f044e01344c4853300d2027405b801b0aee037c39180d391a2115403ec76107b61d92034c57705960b2417786ff0b4a397c08a404d86d202744988e37011a06f4395869d29ea1d8201ac009013a017c04580cd00fe037404388611a1205cc4a587910f56006c05b8723239e0262000c009013a017c0458577019a037c06e8087016200b4162815f0c9a01a4000879107320f9460c804d121624ac4c48d0d1d4604e421b8cdf04e2086c15788c101a61a7c7bf400180d201fc396879300120374043809d00be022c2bb80b1058a0334016815f0c9a049c06f836902f2000460c80ab009a242c4958967131214cc66f807d00860954157843d086e064c1f183ed017e231c49a811d006a1ff46c5922310b2217400980d9025a028c0908096806b010c04e864d19be1d6437780b10aee037c04f80851a423ddc0e584af03ae13946a580350c4901f60668009013a017c045864d19be14cc06e80870aee0b1409380df025616fc0ad81a12066140c13891eb1182059c06881ff06450136004809d00be022c2bb80cd00fe03740438c151202168c0928d4a800301a40af80dd005a02c403e890b13120334004809d00be022c3268cdf0a66037404383a70aee0b1409380df03020004002812b0b7e058c2b1804d0e0210cc8334181819a002404e805f0116193403f80dd010e0e9c1cb81671e2a258c4838f0712a9059e0668009013a017c045864d19be14cc03f879301ba021c162812b0ffa0b74120903308ca01da095c64d0dde037c0429033026101f603f800900d21e4c396809d00be022c2bb815f0c9a30542d1848b025501a600480dd010e027402f808b0aee02c416280cd005a057c326812701be02dc03e879107320f9460c80ab00d2242c49589891d4604e421b8cdf04e2086c15788c101a61a7c0688eb680d30e643268577182a2464498811906da08bc11b823500d21a84442407d80120374043809d00be022c05880cd005a057c1b4807c82c7000416281a1117e02fc15980d103f60c7208dc6ff0176046c2b1848d1cda257428c411b8342076c15988cb0f6604743af89a30c5502ee05b801b01be0d0c03b81c5055a1ecc2b187de811b15dc60a85a50b463c5449881671cda007a03ec0b70e460b142bb864d016e01f460c80ab0036037c46888dd0fce02ec22a892d1316241c2998cdf1a9627dc12c81d707da046c3b1407d8aee0b14326812701be0e9c05d87290e56058c2df8167121626242998cdf00fa3c544ac8963123e241c4aa84c50ac61374380862b0866023419041678aee30544988f150b4a0d0c37f88c92041058e2bb82c50c9a049c37780df013e02140b185331a9e233a0b1c64d058a15dc0b1890b12ce26241fb85631a41058e60a802f1e2a0f5a05dc577058a193409380df11ba23cc3f389ef12f2262c60e890f0a66337c78a85a5017616fc0ad88c70342137481040bb8c9a15dc2d286ef01be021405d814882bf01fc06e8009013a03844308d091f02373c01580b1019a0024070886100fe34243c883e51f020e5c04e80dd010e0b14016805f011615dc05b872311a2087c3df8455015a053a03ec3d302b500ae3c9872d00fa41147cc87c904de00aa0adc8bf056603441464155876a24ac3798cfc826b02c41628006824f02b41d48c1881330b1c2bb80df01ea234c48d899f12b2046401b8098801b0e6405882c50aee037c04f800d043e170c2d083b4824b122c372410992ba228a037c95d199601ba082c00910c2473a065ca93225902ee32f86ea817324c42bb8623005e13840ae88c8805f15dc60a89310b4a17240de4009805e002405c8cd900fd01f63c988311806058c39687790eee09bc5e78056805f002405c83c900be022c03f807d004a00bc040c2a3014500be00d8009019a0f2402380b9016e01fc065802513ae38dc6e0863f13ba26344ec890300be022c39180e101be02c451380a3010202ec3c88135011208dc117866d11be0764069859d02f600bc17d808681a7418c0a0865f1ec502ee00480e1129e02ec043802d0311020635186ad0d5e02ec3c88135046a150c04040cb81f635c405d879080fb02dc39180e1013e02140e091110aea032c4eb80a30f2204d4069807c8197479c4a7864b066902ee8f381e504d6311a059c1d1047e236a01bc5770cb24dba015c77d04f609e45ed400980be028c03f8037019a0f2405980bb004a1e4c3968009030e04140654009801200aa05dc0d3010e04243c880bb004904261f582c70211046e270807681670f2401b807f00be03c405887b501ba021c01682c5004a04243c9872d107e3c1405989d903aa0e5c71f4109803602dc817819513ad037605181c700fd00ae16b802b0f3a127c5cd40cb9e0a03740599599096e12e46e7827a81770b7c75d841b053d02ce41b899b0e8100de03f80a30176032c19c803702361e4c3968025029a3c1439f81e9092a184401e809726d602cc084411b80be03341e4808b013e02dc02387910aea35c44eb80d3010e1c8c73d40d38302034a004d32103d64ab40af8e3b188e0022069c2bf05ae014c04b403780fe028c0aa8369017601fc05186ef00be037c1e4808b013e)))) (q (q (ReplayFast.packedGroup 6 0xb1439187ad00fe096c348808b0286192c2bb8c1f077a2374469850312f2267c0088dc080870004026807f0792010c02380b70036021c00080b1058a0164051836100c617fc78b80570346111c0b0805c80b305c403f404380860092026c02f0145010e000807f0f261cb4051873f029a1254a7080a480770004431915d081e0a9a01cc0011ac61ffc431841510ae156c01c925d0fa205447ae40398002218c1a484151ac61ffc42b855b053a44d48048e710716060c0bf833121521174802877d0a3e307a01bc7fd22660dc46c58fcc800f010c003403583a23e42013c001077a10244df82df025200d462380e5004e07a41218060800f00043c9872d000e0c4c01b802704d620b467d82b929224bdc67081e1007500de00087930626001c3968f4d0072307c1e783d1088a07c404a91af27922fec7ae80c300b1001e3c98001000e009c12980368087000478b803d029a1cfc07c849526d500ee3bb93c917f6156c885815880731cb401c880100020d243c98e711e9a307c1e78445056243bc29e403980020ef42048df31b3100de396817d04320a6201ac00108123b9a017c0db005e024c7ff84e2805f0b842ff8b9716fd00360e88251001900ae3268e2702ca231c017400d80b209b4097801280130024003c001077a001c01d81a703c1002600083bd04d6094c5cc8057048e0ae4a4880a6800f00041de88370076044c0f982190ee20b9c3418ee68007270403f40018002017c003809b0102000a003c009013a017c0458577019a000c06e80870ba205cc4a5810513721eac00d80b7058e1c8c03e94ab01ea08bc11b823511fe246c4cf81190f82053c1598f1b11c20762001c00100fe002406e8087013a017c066800301361ff405180070f2200343c9872d004a3c140a6873f2b322e5c088849f00ca09ea006c0b107ca0e6404e808b01c21934162857701be02dc09a872302a9001e000805f0146002404d87fd019a0374016807f010e02741b4800701620b14045857701be006c05b81350e461eb448588d311a201f481988ff08aa3acc6e0800d074e09646a5400d89ba226c0a083ef11d23f0418f400380fe0374004809d10c23e040018dcf005602c406680030f220f94004886100be022c06e802d0002021c04e80b70e4600343fe920501964042003c7930e5a05e46c581c305ba0f141e38096800701fc00488611a11000602f808b019a01fc00480dd010e027440c8001006a038432680030f261cb401c8791058e0e64026892b12ce26244d5803704aa010c132825d000e0ce4012808d013e021437d80a3032610d403791f2800f033415780e1013a193466f8791000e0e641638577183204e421b843f1b4a02ac1f188ff00ce1c9c4694043819a206402f800901ba01fc000803500061e4c39680e1007201344958967131226ac01b82af04aa0274045864d19be021c3c8800700d20ce4012808d013e0214021901b0df624dc49c84350436131c114874f0525023639687ff01b60fe417082a3020250c48d7404380120374043805f013a022c000803501c2000c01c8791009a259c4c4881900fe1e4c39689ab006e010c163864d0aee027c042901b02ea123c3a589ee80d30abc3268cdf000e0e641638577183204e421b843f01560f8c033822d03ae22b46d2406781be01dc23280bd00ce024404f40678aee072c6904037813a021c066808b01c21e4401b8399058e1d6432687ff0aee037c03481d30ac6145428590df1a421be42d18193013e1a744ac829d01b6245c48f862b021e019c3bc813310b901a6066808b01c21e44163864d01be00940348131010a0a8c07b40818102009201bc3990c9a065c01b80ad022e0422034c0e1019a0ab43dc80a30fbe0a8c2b1809f02761d2c80d404d8012037404380cd000200d4070800300721e441cc809d00fe1e4c02f808b0c9a1ffc2bb8c15120224c42d1848b01fe309426c914503aa188c6d2869d010a0ce401280db030a0fe4a18403980fe1cb43c9800905be107c7188039078e025c051403985be32243cc9009007d001e2998119122e261a001c00901ba000c3c880b70036017c0458001006a02740668087004a1c8c3d680810131000e004809d016e006c02f808b000200d4070864d062a15dc06680dd010e20ec1b4804d000e24ac4b389890a66337c01c8003055e10dc2038291045601a404e80b7003615dc391807d92d21d82034c7e30ec2267c4d2895d2b1209a201cc41f05be1ffc04e8339004a0cc475d80c902de027a001c00300be002404e80dd010e03340458001006a03841b4800713562624299864d19be013403e808d016e006c2bb80df0e56034c46981b121cd000e02f8009013a037404380cd0116000401a80e106d2001c4d589890a66193466f804d00fa023420f82df016e037c03480031e2a25644b18bd9120e1c8c3d68039110501a605b80bb0e5201a2046c7e305960b24034407d813a02dc00d80e10c9a065c01b80ad20c625644b18bd9115618846e04069816e006c326857701be046a003c08b009a02dc04e864d0aee30542d28069055e001c176807d02da3e14299407d85920da405b809d0c9a037c05c86a100f9001e003809c80fb02742bb8c150b4a3c5471b8369016e006c06f87e305e202e4458869d0456483403b87ab09c21d7a034c09d0c9a15dc60a85a50b46) (q (ReplayFast.packedGroup 6 0x1c3c01c80a28003028c002807f000200b43678024800b038404380df006e10c4002809d0ca2004404f80850016022c04d80730007022c04f857d01c200dc0018049120a259c4c481cc801701fc00280e1006e02743288011013e15f402780a3000200b419c84cd0e5a1ffc20a800f0372002c3e492231c6a154c00c8bc9017a0e74197401180fe00040168005082a0ce41fc80a31e7e17fc7798b7f017a1b842a2400581c20f2403f87b5020e022c002809f010a012c688400581460004016802f00490006008807f000a007c0378000803f004404e807f000a007c04f857d010e00dc3c883a100420b9405b8723043e52ac05489c511fe028c4128bf30cae0754301808a8043004403f800509860044000c0250002028a00fc09d010e00dc036892f0f220b9405b83a10e46007c04585770cae011a00fc86902150016008809d010e037c01b843101c21944010808b0aee00cc1b4804f00a6027c042809b00e6000e04d8085013e022c2bb803701c2194406f911b00064f4c78a800524363ab44b389890a0e186c23491570592008a002c78d0f1e011449e848f000a2fb4248801e809f021c027803680a70094019801100fe028c3fe840f0bfe00f404990091c9221745cb8a73096e0902019c011013a00840458577006e038432880870f22039c0248b85005224144e589c512ce2624055895d122e073404f802501be1c9c39284a711ca0f4c01b8087009226ac070805302ee0314058825f04b21d24a30856110450086008809d006e0384328807f010e008404f857d0066013e17280b700121c8c8aa403380fe00cc00880e10042027401b86510146003c2078087001602c410782c5009e031c6f9860f072e28ea027c60b0e5a128429f8a35009e3f7402a851f19ae1d12010c021014500ce03f8011013a00dc0708651010e1e4407382c7170a272c0ea8033013e15f446e80a30e4231c2019c037002202740708651010e1e4401480a900fe00cc0514017818e2492008c3c9010e037c01b807f0f6a017c0458017013e15d40328791002207d406086b30cae275c05b8061008624c439687810f1a1e3c1d9862300c6050426c80b1128a4f2416285311d2a1392008c0a3010e0f2402f808b002e01fc008803700ce0b9405b805b00d6009202dc723013e15d406f8037058a001c4d980f522aa3aa44eb89cb0cd21af435d805b1f2a0502035c6cf0161019e04383c900be022c00b80650f2201fc00880670049019604f80df006e0b1c02483a113ae01947d08ff9074a272c48180f505f21c9439380ab00ed005e00b802480c700dc32b83c9107a010c4eb839712622bdc91b405983a208fc075806302a5005e02f8011002e028a025c09f006e0f242e380868023004401240398c9619440e7853e80230f243da807f01c2021c01b8011013e021468880a30b8e003c0454029858e0e84014401181460d84070803700b2022c33083c90f6a00e403f8087005e3c5c05880510f220044281878d00ae50f40d183e301e5004601b80df010e0f24070807f00b2022c008802f01621ed402887911e2e001c1b08661007210c402589c5182220f441f807107c60684079878f0762068c03582f700ae081405b81d51131012e00386610f6a3e5403490e302821f6403889d9121a012c4508c830d5a086c1008401063d012e357804b024501c671390c318be0aca037c4c3002900060678361000101b62078e4280d33e543818d270341019e1b081a902d21e5c7ee80eb077601b200bc361002d019635e83ff1081018e0e8813c801710543ff834b002a002c16f910f099a372410690091c91014e20a87ff013a0d8401780db001649040a89041242e362c91f921108ee06740c8880f00fe3d1c6a0813701fe040c02982150365011ea5595628037037c01b80b70036011c3918b91139a271422a8c110c7e1f043af8a611a3e40bc14484e10c3209c40ae861e80c32e3c41e405d80ea004c127819f01ae047a00ec0370092275c49583a1058e033400383eb1ae2007421c8c690f8e15ba013c0270115016e3e190c1043500060008070809f0004147401580020052018c001006101360008ed68087000407e403b800203a201cc001015d00de000804e8057107c3ff9378804f026c00083c901c2013c042807b013d004616382c50f22002c058400980020b1c05a4007876619ac05680288007027c2be80e10116026c5074001804a000c000809f00fe001c1e4809d1382096c348805b0022050c2be80390076307c1de85030a3e14a43c880ff003602dc39187ad00fa08bc09d400780fe000c04f8059011615d400380b7008e0024001800113821c8c058808501123aa46c182c5010d0026000807f0d7e021c0038047016e01640458003013e1c8c00486b3004e21bc6848791058e023a013c6b31076038407d864d00f10026000807f0d7e021c00380470006027c02c808b0aea20ec4e08085004e3a9c3c8400780fe0004041800301c21cb43c980590116027c00380b100123c3c06480a3029a029439f4007907601fc00080830006016404280e10116027c35f808701421cb43c980010106001a008c001079a050a004c0030136022c04280e1013e259c66589d918b21e4401580088007000400183cd00fe0d5405140038002000c043800101c2010c04e8863007200dc058801b016e) (ReplayFast.packedGroup 4 0x4404f80a3007a18445b78211001a27146088d71107e1e441f182df009a04340d2805703d208944dd89f4801b00dc00080cd011603b43d0808701be207c034878105ca003439689d700921e440a5805d160200fa008c087000203341e4803701da00140ab801b0165002e1e487b5006e01fc00080ed019a021c06f80050dde017c045801d0f220b7c005809f004a028c00889cb139a27144e889031af2304444a8965209220fc7fc800d07c6086c02688d512a600642818041033600f41a78611087e043415581a51242089200cc56500321e3c15787de803323840d08eb3015a0bfa008c3c9000a1bbc0438001011600743c887b5006e033407687a100fe037c40f8f950e0601a43c082e50fb61f64006814b0e5a4f244ee89df09b2225481b854109621aec2a3400d92ca41247fc82b280170b7c3da800b138a304441f83e30121002e0458037000203b40668087103e33dc51e82e50c9608fc0e8800b03e609ca005c72d047e0164006813f18ee078c71c400580020f2401b80df010e0334076807f0f6a001405880f10392222487285730152167c325808b1e6e002a002c3c90f6a038403f8037000203b406680050116009c33080430d3a1a8c01a80a2800b0c543da80e1006e000407680e30009002e3da80e1006e00040768085000b))) (q (q (ReplayFast.packedGroup 3 0x33401b87ff010e027403f80250146017c0458a3d001a272c3c8895d083e0b7c001804d002240241a780d7033e3812008c0010d0e00c2006c005013a00dc32b800b013e021c00080cd147a272c4e88895138a245c665857d01da037c18a82c70052046409c82a501561c94393816b0e3a0f4c44e88bf1eb10026002809d0016027c2be8087016e002400a93fb0075002e002800b0d9a0a5c012400b80020202002c001000a00dc06f8087019a03b41e4807f0f6a002c0a280b101e20b140e48889028e2f4c02890e5111a167c0fc80b70f22192c0ea808b0c1e005a005c3c90f6a01fc00080cd000a002c19c802500be) (ReplayFast.packedGroup 2 0x22fc3a680c5063e0c8c68383ef017e034414d94da80070014043809d000200dc066800b0012003419c8025002201fc051803d001e34740458a3d1396257400180ef0c22084400986d10e124252009d0090ffe035442e8013031e37c2008c7ff0002107c16f802b066200c406b9008801b0014004800b0002)) (q (ReplayFast.packedGroup 1 0x5ec0008005013a021c0018145006e037c06680ed01620b1402f808b147a195c15280071396274453582f70e4a1c9c4868ccb112a02ac0b583d311ae) (ReplayFast.packedGroup 0 0x51807f004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460503 : (runProg 6 (evenMask 217) (s2460503,get4 s2460503 0) p2460503).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  intro h51 h52 h56 h58 h59 h61 h64 h76 h115 h120 h122 h125
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u50 := (R u56 (R u52 (R u51 Z2648 51) 52) 56)
  have u60 := (R u56 (R u52 (R u51 Z2652 51) 52) 56)
  have u36 := (R u56 (R u52 (R u51 Z2653 51) 52) 56)
  have u20 := (R u56 (R u52 (R u51 Z2654 51) 52) 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2460503 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z3041 121),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u51 Z916 51),(R Z3915 u36 36),(R u51 Z916 51),(R u51 Z916 51)⟩,Z1552,(R u76 Z2259 76)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3319,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1110,Z3993,Z1110,Z1110⟩,(R u65 Z1681 65),Z2365⟩,⟨⟨(R u76 Z572 76),Z3564,(R u76 Z572 76),(R u76 Z572 76)⟩,⟨Z1303,Z4085,Z1303,Z1303⟩,(R Z1904 u69 69),(R Z2461 u64 64)⟩,⟨⟨(R u71 Z720 71),Z3752,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1462,(R u57 Z2080 57),Z2753⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1001 u116 116),Z3935,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1575,Z2291⟩,⟨⟨(R u65 Z408 65),Z3378,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1152 71),Z4013,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1733,Z2384⟩,⟨⟨Z609,Z3602,Z609,Z609⟩,⟨(R Z1345 u59 59),(R Z4104 u36 36),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1941 70),Z2488⟩,⟨⟨Z775,Z3806,Z775,Z775⟩,Z1488,Z2130,(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1034,Z3954,Z1034,Z1034⟩,Z1615,(R Z2323 u125 125)⟩,⟨⟨(R u76 Z460 76),Z3425,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨(R Z1215 u120 120),Z4048,(R Z1215 u120 120),(R Z1215 u120 120)⟩,(R Z1797 u115 115),Z2406⟩,⟨⟨(R u6 Z642 6),Z3645,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1402,Z4124,Z1402,Z1402⟩,(R u7 Z1976 7),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u65 Z821 65),Z3866,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1513,Z2174,(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3293,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1073 6),Z3975,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1638,Z2341⟩,⟨⟨Z526,Z3489,Z526,Z526⟩,⟨(R u121 Z1257 121),Z4066,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1869,Z2427⟩,⟨⟨(R u70 Z677 70),Z3713,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u76 Z1418 76),Z4146,(R u76 Z1418 76),(R u76 Z1418 76)⟩,(R u56 Z2019 56),(R Z2722 u61 61)⟩,⟨⟨Z876,Z3896,Z876,Z876⟩,Z1533,Z2220,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3088,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z929,Z3919,Z929,Z929⟩,Z1561,Z2263⟩,⟨⟨(R u1 Z373 1),Z3325,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1124 7),Z3997,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1687,Z2369⟩,⟨⟨(R u76 Z577 76),Z3572,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1312,(R Z4090 u36 36),Z1312,Z1312⟩,(R u6 Z1914 6),Z2469⟩,⟨⟨(R u71 Z727 71),Z3759,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1471,(R u121 Z2096 121),Z2761⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3198,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1006,Z3939,Z1006,Z1006⟩,Z1581,(R Z2300 u61 61)⟩,⟨⟨Z421,Z3385,Z421,Z421⟩,⟨Z1158,(R Z4034 u20 20),Z1158,Z1158⟩,Z1744,Z2388⟩,⟨⟨Z616,Z3614,Z616,Z616⟩,⟨Z1356,(R (R Z4110 u36 36) u60 60),Z1356,Z1356⟩,(R u70 Z1949 70),(R u57 Z2505 57)⟩,⟨⟨(R u76 Z784 76),Z3823,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1493,(R Z2142 u58 58),(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3242,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1041,Z3958,Z1041,Z1041⟩,Z1622,(R Z2328 u125 125)⟩,⟨⟨Z474,Z3445,Z474,Z474⟩,⟨(R u57 Z1225 57),Z4052,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1832,Z2412⟩,⟨⟨(R u6 Z650 6),Z3665,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1406,Z4130,Z1406,Z1406⟩,(R u71 Z1988 71),(R u52 (R u51 Z2595 51) 52)⟩,⟨⟨(R u65 Z830 65),Z3875,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1518,Z2185,Z2846⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3300,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1079,(R Z3981 u20 20),Z1079,Z1079⟩,(R u1 Z1647 1),Z2346⟩,⟨⟨(R u76 Z557 76),Z3517,(R u76 Z557 76),(R u76 Z557 76)⟩,⟨Z1263,(R Z4070 u50 50),Z1263,Z1263⟩,Z1880,Z2432⟩,⟨⟨(R u7 Z688 7),Z3719,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1428,(R Z4152 u50 50),Z1428,Z1428⟩,Z2042,Z2727⟩,⟨⟨Z884,Z3901,Z884,Z884⟩,Z1537,Z2224,(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3101 u122 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z949 u115 115),Z3923,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1565,(R u76 Z2267 76)⟩,⟨⟨(R u1 Z385 1),Z3333,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1130 7),(R Z4001 u50 50),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1720,Z2376⟩,⟨⟨Z583,Z3581,Z583,Z583⟩,⟨(R Z1320 u122 122),Z4094,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1921 6),Z2477⟩,⟨⟨Z735,Z3764,Z735,Z735⟩,(R Z1478 u125 125),(R u121 Z2104 121),(R Z2778 u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3205 u122 122) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1015,(R Z3946 u20 20),Z1015,Z1015⟩,Z1587,Z2306⟩,⟨⟨(R Z443 u12 12),Z3408,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R Z1184 u20 20),(R Z4038 u20 20),(R Z1184 u20 20),(R Z1184 u20 20)⟩,(R u51 Z1763 51),Z2393⟩,⟨⟨Z625,Z3620,Z625,Z625⟩,⟨Z1371,Z4114,Z1371,Z1371⟩,Z1958,(R u121 Z2523 121)⟩,⟨⟨(R u1 Z798 1),Z3833,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1499,Z2154,(R u56 Z2809 56)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3246,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1051 u69 69),Z3962,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1628,Z2332⟩,⟨⟨(R Z496 u12 12),Z3454,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨(R u57 Z1232 57),(R Z4056 u50 50),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1848 u116 116),Z2416⟩,⟨⟨(R u70 Z661 70),Z3686,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1410,Z4135,Z1410,Z1410⟩,(R u71 Z1997 71),(R u51 Z2606 51)⟩,⟨⟨(R u65 Z837 65),Z3879,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1523,(R Z2194 u59 59),(R (R Z2855 u115 115) u120 120)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3309,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1093 70),Z3985,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1656 1),Z2356⟩,⟨⟨(R u76 Z563 76),Z3524,(R u76 Z563 76),(R u76 Z563 76)⟩,⟨Z1277,Z4076,Z1277,Z1277⟩,Z1886,Z2439⟩,⟨⟨(R u7 Z697 7),Z3727,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1452 u61 61),(R Z4165 u60 60),(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R Z2063 u120 120),Z2736⟩,⟨⟨Z894,Z3907,Z894,Z894⟩,Z1541,Z2251,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3158,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z991,Z3929,Z991,Z991⟩,Z1570,Z2278⟩,⟨⟨(R u65 Z399 65),Z3372,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1144 71),(R Z4009 u60 60),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1725,Z2380⟩,⟨⟨Z596,Z3591,Z596,Z596⟩,⟨Z1336,Z4100,Z1336,Z1336⟩,Z1926,Z2484⟩,⟨⟨(R Z760 u12 12),Z3789,(R Z760 u12 12),(R Z760 u12 12)⟩,Z1482,Z2112,Z2787⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3210 u122 122),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1025 u5 5),Z3950,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1610 u64 64),Z2313⟩,⟨⟨Z453,Z3417,Z453,Z453⟩,⟨Z1200,(R Z4043 u20 20),Z1200,Z1200⟩,Z1777,Z2398⟩,⟨⟨Z633,Z3633,Z633,Z633⟩,⟨Z1375,(R Z4120 u60 60),Z1375,Z1375⟩,(R u7 Z1968 7),Z2573⟩,⟨⟨(R u1 Z808 1),Z3840,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1509,(R Z2167 u122 122),(R u56 (R u51 Z2813 51) 56)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3260 u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1063 6),(R Z3966 u50 50),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1634,Z2336⟩,⟨⟨(R u76 Z507 76),Z3472,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨(R u121 Z1249 121),Z4062,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1852,Z2421⟩,⟨⟨(R u70 Z670 70),Z3707,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1414,(R Z4140 u50 50),Z1414,Z1414⟩,(R u71 Z2003 71),Z2700⟩,⟨⟨(R (R Z868 u20 20) u50 50),Z3883,(R (R Z868 u20 20) u50 50),(R (R Z868 u20 20) u50 50)⟩,Z1529,Z2209,(R u56 (R u52 Z2871 52) 56)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3315 u120 120),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1100 70),Z3989,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1673 65),Z2360⟩,⟨⟨(R u76 Z568 76),Z3538,(R u76 Z568 76),(R u76 Z568 76)⟩,⟨(R Z1292 u58 58),Z4080,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1895,(R Z2456 u64 64)⟩,⟨⟨(R u7 Z704 7),Z3737,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1456,(R u57 Z2072 57),(R Z2748 u125 125)⟩,⟨⟨Z898,Z3911,Z898,Z898⟩,Z1546,Z2255,(R u121 Z3028 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3050 u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z919 u20 20),(R Z3916 u36 36),(R Z919 u20 20),(R Z919 u20 20)⟩,Z1553,Z2260⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3320,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1113 7),Z3994,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1682 65),Z2366⟩,⟨⟨(R u76 Z574 76),Z3566,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1306,(R Z4087 u60 60),Z1306,Z1306⟩,Z1905,Z2462⟩,⟨⟨(R u71 Z721 71),Z3756,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1465,(R u57 Z2081 57),(R u56 Z2755 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3182 u61 61) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1002 u116 116),Z3936,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1576,(R Z2297 u61 61)⟩,⟨⟨(R u65 Z409 65),Z3380,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1153 71),Z4014,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1736,Z2385⟩,⟨⟨Z610,Z3606,Z610,Z610⟩,⟨(R Z1346 u59 59),(R Z4105 u36 36),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1944 70),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u76 Z777 76),Z3808,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1490,(R Z2138 u58 58),(R Z2801 u120 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3235 u61 61) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1035,(R Z3955 u36 36),Z1035,Z1035⟩,Z1616,(R Z2325 u125 125)⟩,⟨⟨(R u76 Z463 76),Z3427,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨Z1216,Z4049,Z1216,Z1216⟩,(R Z1798 u115 115),Z2409⟩,⟨⟨(R u6 Z644 6),Z3651,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1403,(R Z4125 u50 50),Z1403,Z1403⟩,(R u7 Z1977 7),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u65 Z824 65),Z3868,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1514,Z2177,Z2820⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3294,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1074 6),Z3976,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1639,Z2342⟩,⟨⟨(R u76 Z554 76),Z3491,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨(R u121 Z1258 121),Z4067,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1874 u5 5),Z2429⟩,⟨⟨(R u70 Z679 70),Z3715,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1419,(R Z4148 u50 50),Z1419,Z1419⟩,(R u56 Z2025 56),(R Z2724 u61 61)⟩,⟨⟨Z878,Z3897,Z878,Z878⟩,Z1534,Z2221,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3097,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z3920,Z935,Z935⟩,Z1562,(R u76 Z2264 76)⟩,⟨⟨(R u1 Z376 1),Z3327,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1126 7),Z3998,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1693,Z2371⟩,⟨⟨(R u76 Z578 76),Z3574,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1317 u122 122),Z4091,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1915 6),Z2471⟩,⟨⟨(R u71 Z729 71),Z3760,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1475,(R u121 Z2098 121),Z2762⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3199,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1008,Z3941,Z1008,Z1008⟩,Z1584,(R Z2301 u61 61)⟩,⟨⟨Z431,Z3386,Z431,Z431⟩,⟨Z1163,(R Z4035 u20 20),Z1163,Z1163⟩,Z1745,Z2389⟩,⟨⟨Z618,Z3615,Z618,Z618⟩,⟨Z1365,(R Z4111 u36 36),Z1365,Z1365⟩,(R u70 Z1950 70),(R u57 Z2506 57)⟩,⟨⟨Z789,Z3827,Z789,Z789⟩,Z1494,(R Z2143 u58 58),Z2806⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3243,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1043,Z3959,Z1043,Z1043⟩,Z1623,Z2329⟩,⟨⟨Z490,Z3446,Z490,Z490⟩,⟨(R u57 Z1226 57),Z4053,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1834,Z2413⟩,⟨⟨(R u6 Z651 6),Z3666,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u76 Z1407 76),Z4131,(R u76 Z1407 76),(R u76 Z1407 76)⟩,(R u71 Z1991 71),(R u52 (R u51 Z2597 51) 52)⟩,⟨⟨(R u65 Z832 65),Z3876,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1519,Z2188,Z2847⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3302,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1086 70),(R Z3982 u20 20),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1650 1),Z2348⟩,⟨⟨(R u76 Z559 76),Z3519,(R u76 Z559 76),(R u76 Z559 76)⟩,⟨Z1269,Z4072,Z1269,Z1269⟩,Z1881,Z2433⟩,⟨⟨(R u7 Z691 7),Z3722,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1440,(R Z4159 u60 60),Z1440,Z1440⟩,Z2048,Z2729⟩,⟨⟨Z886,Z3902,Z886,Z886⟩,Z1538,(R (R (R Z2247 u12 12) u36 36) u60 60),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3102 u116 116) u122 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z950 u115 115),Z3924,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1566,(R u76 Z2268 76)⟩,⟨⟨(R u1 Z386 1),Z3337,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1132,(R Z4002 u50 50),Z1132,Z1132⟩,Z1721,Z2377⟩,⟨⟨Z584,Z3582,Z584,Z584⟩,⟨(R Z1321 u122 122),(R Z4095 u50 50),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1923 6),Z2481⟩,⟨⟨Z739,Z3784,Z739,Z739⟩,(R Z1479 u125 125),(R u121 Z2106 121),Z2784⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3206 u122 122) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1017,Z3947,Z1017,Z1017⟩,Z1590,Z2307⟩,⟨⟨(R u76 Z448 76),Z3412,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨Z1190,(R Z4039 u20 20),Z1190,Z1190⟩,(R Z1768 u36 36),Z2394⟩,⟨⟨(R Z627 u69 69),Z3623,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1372,Z4115,Z1372,Z1372⟩,(R u7 Z1962 7),(R u121 Z2531 121)⟩,⟨⟨(R u1 Z802 1),Z3835,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1500,Z2161,(R u56 Z2810 56)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3247,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1053 u69 69),Z3963,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1629,Z2333⟩,⟨⟨(R u76 Z503 76),Z3458,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨(R u57 Z1234 57),Z4058,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1849 u116 116),Z2418⟩,⟨⟨(R u70 Z664 70),Z3689,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u76 Z1411 76),(R Z4137 u60 60),(R u76 Z1411 76),(R u76 Z1411 76)⟩,(R u71 Z1999 71),(R u51 Z2607 51)⟩,⟨⟨Z840,Z3880,Z840,Z840⟩,Z1525,(R Z2195 u59 59),(R (R Z2857 u115 115) u120 120)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3311 u120 120),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1095 70),Z3986,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1659 1),Z2357⟩,⟨⟨(R u76 Z565 76),Z3528,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨Z1280,Z4077,Z1280,Z1280⟩,Z1889,Z2442⟩,⟨⟨(R u7 Z700 7),Z3729,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1453 u61 61),(R Z4166 u60 60),(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2064,Z2739⟩,⟨⟨Z895,Z3908,Z895,Z895⟩,Z1543,Z2252,(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3178,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z998,Z3930,Z998,Z998⟩,Z1571,Z2280⟩,⟨⟨(R u65 Z402 65),Z3373,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1146 71),(R Z4010 u60 60),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1727,Z2381⟩,⟨⟨Z599,Z3593,Z599,Z599⟩,⟨Z1339,Z4101,Z1339,Z1339⟩,(R u70 Z1935 70),Z2485⟩,⟨⟨(R Z761 u12 12),Z3801,(R Z761 u12 12),(R Z761 u12 12)⟩,Z1485,Z2117,Z2788⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3211,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1027 u5 5),Z3951,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1611 u64 64),Z2315⟩,⟨⟨Z454,Z3420,Z454,Z454⟩,⟨(R Z1212 u120 120),(R (R Z4045 u20 20) u60 60),(R Z1212 u120 120),(R Z1212 u120 120)⟩,Z1783,Z2399⟩,⟨⟨(R u6 Z635 6),Z3635,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1376,Z4121,Z1376,Z1376⟩,(R u7 Z1971 7),Z2577⟩,⟨⟨(R u1 Z809 1),Z3841,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1510,(R Z2168 u122 122),(R u56 Z2814 56)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3261 u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1065 6),Z3969,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1635,Z2337⟩,⟨⟨(R u76 Z510 76),Z3475,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨(R u121 Z1251 121),Z4063,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1858,Z2422⟩,⟨⟨(R u70 Z673 70),Z3708,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u76 Z1415 76),Z4142,(R u76 Z1415 76),(R u76 Z1415 76)⟩,(R u71 Z2004 71),Z2706⟩,⟨⟨Z872,Z3884,Z872,Z872⟩,Z1530,Z2217,(R u56 (R u52 Z2872 52) 56)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3316 u120 120),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1102 70),Z3990,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1675 65),Z2361⟩,⟨⟨(R u76 Z569 76),Z3546,(R u76 Z569 76),(R u76 Z569 76)⟩,⟨(R Z1293 u58 58),Z4081,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1900 u69 69),(R Z2458 u64 64)⟩,⟨⟨(R u7 Z706 7),Z3739,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1457,(R u57 Z2074 57),(R Z2750 u125 125)⟩,⟨⟨Z909,Z3912,Z909,Z909⟩,Z1547,(R u76 Z2256 76),(R u121 Z3029 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3084,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z925,Z3917,Z925,Z925⟩,Z1555,Z2261⟩,⟨⟨Z368,Z3321,Z368,Z368⟩,⟨(R u7 Z1120 7),Z3995,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1684 65),Z2367⟩,⟨⟨(R u76 Z575 76),Z3569,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1307,Z4088,Z1307,Z1307⟩,(R u6 Z1909 6),Z2464⟩,⟨⟨(R u71 Z723 71),Z3757,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1466,(R u57 Z2083 57),(R u56 Z2756 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3183 u58 58) u61 61),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1003 u116 116),Z3937,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1578,Z2298⟩,⟨⟨(R u65 Z411 65),Z3382,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1155 71),(R Z4032 u20 20),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1741,Z2386⟩,⟨⟨Z612,Z3611,Z612,Z612⟩,⟨(R Z1348 u59 59),(R (R Z4106 u36 36) u50 50),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1946 70),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u76 Z778 76),Z3809,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1491,(R Z2140 u58 58),(R Z2802 u120 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3236 u59 59) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1037,(R Z3956 u36 36),Z1037,Z1037⟩,Z1617,(R Z2326 u125 125)⟩,⟨⟨Z466,Z3441,Z466,Z466⟩,⟨(R u57 Z1220 57),Z4050,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1826,Z2410⟩,⟨⟨(R u6 Z647 6),Z3661,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u76 Z1404 76),Z4127,(R u76 Z1404 76),(R u76 Z1404 76)⟩,(R u7 Z1978 7),(R Z2592 u122 122)⟩,⟨⟨(R u65 Z826 65),Z3873,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1516,Z2179,Z2821⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3296,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1076 6),Z3977,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1640,Z2343⟩,⟨⟨(R u76 Z555 76),Z3495,(R u76 Z555 76),(R u76 Z555 76)⟩,⟨(R u121 Z1260 121),Z4068,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1875 u5 5),Z2430⟩,⟨⟨Z682,Z3716,Z682,Z682⟩,⟨(R u76 Z1420 76),(R (R Z4150 u50 50) u60 60),(R u76 Z1420 76),(R u76 Z1420 76)⟩,(R Z2033 u36 36),(R Z2725 u61 61)⟩,⟨⟨Z880,Z3898,Z880,Z880⟩,Z1535,Z2222,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3099 u116 116) u122 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z947 u115 115),Z3921,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1563,(R u76 Z2265 76)⟩,⟨⟨(R u1 Z379 1),Z3328,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1127 7),Z3999,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1698,Z2372⟩,⟨⟨(R u76 Z579 76),Z3575,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1318 u122 122),Z4092,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1918 6),Z2473⟩,⟨⟨(R u71 Z730 71),Z3762,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1476 u125 125),(R u121 Z2100 121),(R u56 Z2767 56)⟩⟩,⟨⟨⟨Z88,Z3200,Z88,Z88⟩,⟨Z1009,Z3942,Z1009,Z1009⟩,Z1585,(R Z2302 u61 61)⟩,⟨⟨Z440,Z3388,Z440,Z440⟩,⟨(R u56 Z1172 56),(R (R Z4036 u20 20) u36 36),(R u56 Z1172 56),(R u56 Z1172 56)⟩,Z1746,Z2390⟩,⟨⟨Z619,Z3616,Z619,Z619⟩,⟨Z1369,(R Z4112 u36 36),Z1369,Z1369⟩,(R u70 Z1951 70),(R u121 Z2519 121)⟩,⟨⟨Z792,Z3829,Z792,Z792⟩,Z1496,Z2145,(R u56 (R u51 Z2807 51) 56)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3244,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1045,Z3960,Z1045,Z1045⟩,Z1625,Z2330⟩,⟨⟨Z493,Z3447,Z493,Z493⟩,⟨(R u57 Z1229 57),Z4054,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1846 u116 116),Z2414⟩,⟨⟨(R u6 Z653 6),Z3670,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1408,Z4132,Z1408,Z1408⟩,(R u71 Z1993 71),(R u52 (R u51 Z2598 51) 52)⟩,⟨⟨(R u65 Z834 65),Z3877,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1520,(R Z2191 u59 59),(R (R Z2853 u115 115) u120 120)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3303,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1089 70),Z3983,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1653 1),Z2351⟩,⟨⟨(R u76 Z561 76),Z3521,(R u76 Z561 76),(R u76 Z561 76)⟩,⟨Z1272,(R Z4074 u60 60),Z1272,Z1272⟩,Z1883,Z2434⟩,⟨⟨(R u7 Z694 7),Z3724,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1450 u61 61),Z4160,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R Z2060 u120 120),Z2730⟩,⟨⟨Z889,(R Z3905 u20 20),Z889,Z889⟩,Z1539,(R (R (R Z2248 u12 12) u36 36) u60 60),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3103 u116 116),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z983,(R Z3925 u50 50),Z983,Z983⟩,Z1567,(R u76 Z2269 76)⟩,⟨⟨Z391,Z3339,Z391,Z391⟩,⟨(R u71 Z1139 71),Z4005,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1722,Z2378⟩,⟨⟨Z587,Z3583,Z587,Z587⟩,⟨Z1322,Z4097,Z1322,Z1322⟩,(R u6 Z1924 6),Z2482⟩,⟨⟨Z749,Z3786,Z749,Z749⟩,(R Z1480 u125 125),(R u121 Z2107 121),Z2785⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3207 u122 122) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1019,Z3948,Z1019,Z1019⟩,Z1593,Z2309⟩,⟨⟨(R u76 Z450 76),Z3413,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨Z1191,(R Z4040 u20 20),Z1191,Z1191⟩,Z1773,Z2395⟩,⟨⟨(R Z628 u69 69),Z3627,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1373,(R Z4116 u50 50),Z1373,Z1373⟩,(R u7 Z1965 7),(R u121 Z2532 121)⟩,⟨⟨(R u1 Z804 1),Z3837,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1502,(R Z2164 u122 122),(R u56 (R u51 Z2811 51) 56)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3258 u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1057,Z3964,Z1057,Z1057⟩,Z1631,Z2334⟩,⟨⟨(R u76 Z504 76),Z3469,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨(R u57 Z1235 57),(R Z4060 u60 60),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1850 u116 116),Z2419⟩,⟨⟨(R u70 Z667 70),Z3690,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1412,Z4138,Z1412,Z1412⟩,(R u71 Z2000 71),(R u51 Z2610 51)⟩,⟨⟨Z845,Z3881,Z845,Z845⟩,Z1526,(R Z2196 u59 59),(R u56 (R u52 Z2860 52) 56)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3312 u120 120),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1097 70),Z3987,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1661,Z2358⟩,⟨⟨(R u76 Z566 76),Z3530,(R u76 Z566 76),(R u76 Z566 76)⟩,⟨Z1281,(R Z4078 u36 36),Z1281,Z1281⟩,Z1890,Z2444⟩,⟨⟨(R u7 Z701 7),Z3733,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1454 u61 61),Z4167,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u57 Z2067 57),Z2745⟩,⟨⟨Z896,Z3909,Z896,Z896⟩,Z1544,(R u76 Z2253 76),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z3179 u58 58) u61 61) u64 64),Z35,Z35⟩,⟨(R Z999 u116 116),(R Z3933 u60 60),(R Z999 u116 116),(R Z999 u116 116)⟩,Z1572,Z2283⟩,⟨⟨(R u65 Z403 65),Z3375,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1148 71),Z4011,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1730,Z2382⟩,⟨⟨(R Z601 u5 5),Z3595,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1343,(R Z4102 u36 36),Z1343,Z1343⟩,(R u70 Z1938 70),Z2486⟩,⟨⟨(R u76 Z771 76),Z3803,(R u76 Z771 76),(R u76 Z771 76)⟩,Z1486,Z2121,Z2796⟩⟩,⟨⟨⟨(R u76 Z187 76),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1028 u5 5),Z3952,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1612 u64 64),Z2317⟩,⟨⟨Z457,Z3422,Z457,Z457⟩,⟨(R Z1213 u120 120),(R Z4046 u20 20),(R Z1213 u120 120),(R Z1213 u120 120)⟩,(R Z1795 u115 115),Z2401⟩,⟨⟨(R u6 Z638 6),Z3641,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R (R Z1399 u12 12) u20 20) u60 60),Z4122,(R (R (R Z1399 u12 12) u20 20) u60 60),(R (R (R Z1399 u12 12) u20 20) u60 60)⟩,(R u7 Z1973 7),Z2586⟩,⟨⟨(R u1 Z811 1),Z3854,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1511,(R Z2169 u122 122),(R u56 Z2815 56)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3263 u125 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1067 6),(R Z3973 u60 60),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1636,Z2339⟩,⟨⟨Z516,Z3479,Z516,Z516⟩,⟨(R u121 Z1252 121),Z4064,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1860,Z2424⟩,⟨⟨(R u70 Z674 70),Z3710,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1416,(R Z4144 u60 60),Z1416,Z1416⟩,Z2005,Z2707⟩,⟨⟨Z873,Z3885,Z873,Z873⟩,Z1531,Z2218,(R u56 (R u52 Z2878 52) 56)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3317,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1103 70),(R Z3991 u36 36),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1676 65),Z2362⟩,⟨⟨(R u76 Z570 76),Z3547,(R u76 Z570 76),(R u76 Z570 76)⟩,⟨(R Z1294 u58 58),Z4082,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1901 u69 69),(R Z2459 u64 64)⟩,⟨⟨(R u71 Z714 71),Z3746,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1459,(R u57 Z2076 57),(R Z2751 u125 125)⟩,⟨⟨(R u51 Z911 51),Z3913,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1549,Z2257,(R u121 Z3037 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3085,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z926,Z3918,Z926,Z926⟩,Z1560,(R u76 Z2262 76)⟩,⟨⟨(R u1 Z370 1),Z3323,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1122 7),Z3996,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1685 65),Z2368⟩,⟨⟨(R u76 Z576 76),Z3570,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1309,Z4089,Z1309,Z1309⟩,(R u6 Z1912 6),Z2467⟩,⟨⟨(R u71 Z726 71),Z3758,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1468,(R u121 Z2093 121),(R u56 Z2757 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3184 u58 58) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1004,Z3938,Z1004,Z1004⟩,Z1579,(R Z2299 u61 61)⟩,⟨⟨Z417,Z3384,Z417,Z417⟩,⟨(R u71 Z1156 71),(R Z4033 u20 20),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1742,Z2387⟩,⟨⟨Z613,Z3613,Z613,Z613⟩,⟨Z1351,(R Z4108 u36 36),Z1351,Z1351⟩,(R u70 Z1947 70),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z781,Z3816,Z781,Z781⟩,Z1492,(R Z2141 u58 58),(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3237 u59 59) u61 61),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1039,Z3957,Z1039,Z1039⟩,Z1620,(R Z2327 u125 125)⟩,⟨⟨Z472,Z3443,Z472,Z472⟩,⟨(R u57 Z1223 57),(R Z4051 u36 36),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1829,Z2411⟩,⟨⟨(R u6 Z648 6),Z3663,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1405,(R Z4129 u60 60),Z1405,Z1405⟩,Z1979,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u65 Z828 65),Z3874,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1517,Z2181,(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3297,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1077 6),Z3978,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1644 1),Z2345⟩,⟨⟨(R u76 Z556 76),Z3505,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨(R u121 Z1261 121),Z4069,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1879,Z2431⟩,⟨⟨Z686,Z3718,Z686,Z686⟩,⟨(R u76 Z1421 76),(R Z4151 u50 50),(R u76 Z1421 76),(R u76 Z1421 76)⟩,Z2039,(R Z2726 u61 61)⟩,⟨⟨Z882,Z3900,Z882,Z882⟩,Z1536,Z2223,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3100 u116 116) u122 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z948 u115 115),Z3922,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1564,Z2266⟩,⟨⟨(R u1 Z382 1),Z3331,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1129 7),Z4000,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1716 u36 36) u50 50),Z2374⟩,⟨⟨Z580,Z3579,Z580,Z580⟩,⟨(R Z1319 u122 122),Z4093,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1920 6),Z2475⟩,⟨⟨(R u71 Z732 71),Z3763,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1477 u125 125),(R u121 Z2102 121),(R u56 Z2768 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3204,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1013,(R Z3945 u20 20),Z1013,Z1013⟩,Z1586,Z2304⟩,⟨⟨(R Z442 u12 12),Z3390,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨(R u56 Z1178 56),(R Z4037 u20 20),(R u56 Z1178 56),(R u56 Z1178 56)⟩,(R u51 Z1760 51),Z2392⟩,⟨⟨Z622,Z3619,Z622,Z622⟩,⟨Z1370,Z4113,Z1370,Z1370⟩,Z1952,(R u121 Z2522 121)⟩,⟨⟨(R u1 Z795 1),Z3830,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1497,Z2147,(R u56 Z2808 56)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3245,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1048,Z3961,Z1048,Z1048⟩,Z1626,Z2331⟩,⟨⟨(R Z495 u12 12),Z3451,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨(R u57 Z1231 57),Z4055,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1847,Z2415⟩,⟨⟨Z656,Z3674,Z656,Z656⟩,⟨(R u76 Z1409 76),(R Z4133 u50 50),(R u76 Z1409 76),(R u76 Z1409 76)⟩,(R u71 Z1994 71),(R u52 (R u51 Z2604 51) 52)⟩,⟨⟨(R u65 Z835 65),Z3878,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1522,(R Z2193 u59 59),(R (R Z2854 u115 115) u120 120)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3306,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1091 70),Z3984,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1655 1),Z2353⟩,⟨⟨(R u76 Z562 76),Z3522,(R u76 Z562 76),(R u76 Z562 76)⟩,⟨Z1275,Z4075,Z1275,Z1275⟩,Z1884,Z2435⟩,⟨⟨(R u7 Z695 7),Z3726,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1451 u61 61),Z4161,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R Z2061 u120 120),Z2733⟩,⟨⟨Z892,(R Z3906 u20 20),Z892,Z892⟩,Z1540,Z2250,(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3104 u116 116) u122 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,(R Z3926 u50 50),Z989,Z989⟩,Z1569,Z2276⟩,⟨⟨(R u65 Z396 65),Z3341,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1142 71),Z4006,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1724,Z2379⟩,⟨⟨Z590,Z3589,Z590,Z590⟩,⟨Z1328,(R Z4099 u60 60),Z1328,Z1328⟩,(R u6 Z1925 6),Z2483⟩,⟨⟨Z755,Z3787,Z755,Z755⟩,Z1481,(R u121 Z2109 121),Z2786⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1022,Z3949,Z1022,Z1022⟩,(R Z1609 u64 64),Z2311⟩,⟨⟨(R u76 Z451 76),Z3415,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨Z1194,(R (R Z4041 u20 20) u50 50),Z1194,Z1194⟩,Z1774,Z2396⟩,⟨⟨(R Z631 u69 69),Z3632,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1374,Z4118,Z1374,Z1374⟩,(R u7 Z1967 7),(R Z2537 u115 115)⟩,⟨⟨(R u1 Z806 1),Z3839,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1508,(R Z2166 u122 122),(R u56 (R u51 Z2812 51) 56)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3259 u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1060 6),(R Z3965 u50 50),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1633,Z2335⟩,⟨⟨(R u76 Z506 76),Z3471,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨(R u121 Z1246 121),Z4061,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1851 u116 116),Z2420⟩,⟨⟨(R u70 Z668 70),Z3696,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u76 Z1413 76),Z4139,(R u76 Z1413 76),(R u76 Z1413 76)⟩,(R u71 Z2002 71),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z850,Z3882,Z850,Z850⟩,Z1528,Z2202,(R u56 Z2863 56)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3314 u120 120),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1099 70),Z3988,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1670 65),Z2359⟩,⟨⟨(R u76 Z567 76),Z3534,(R u76 Z567 76),(R u76 Z567 76)⟩,⟨(R Z1291 u58 58),Z4079,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1892,Z2453⟩,⟨⟨(R u7 Z703 7),Z3735,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1455,(R u57 Z2070 57),(R Z2747 u125 125)⟩,⟨⟨Z897,Z3910,Z897,Z897⟩,Z1545,Z2254,(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1000 u116 116),(R Z3934 u60 60),(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1573,Z2287⟩,⟨⟨(R u65 Z405 65),Z3376,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1150 71),Z4012,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1731,Z2383⟩,⟨⟨(R Z602 u5 5),Z3596,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1344 u59 59),(R Z4103 u36 36),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1940 70),Z2487⟩,⟨⟨(R u76 Z772 76),Z3805,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1487,Z2124,Z2797⟩⟩,⟨⟨⟨Z190,(R (R (R Z3233 u59 59) u61 61) u64 64),Z190,Z190⟩,⟨Z1032,Z3953,Z1032,Z1032⟩,(R Z1613 u64 64),Z2320⟩,⟨⟨(R u76 Z459 76),Z3424,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R Z1214 u120 120),(R Z4047 u20 20),(R Z1214 u120 120),(R Z1214 u120 120)⟩,(R Z1796 u115 115),Z2404⟩,⟨⟨(R u6 Z641 6),Z3642,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R (R Z1400 u12 12) u20 20) u60 60),Z4123,(R (R (R Z1400 u12 12) u20 20) u60 60),(R (R (R Z1400 u12 12) u20 20) u60 60)⟩,(R u7 Z1974 7),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z814,Z3861,Z814,Z814⟩,Z1512,Z2170,(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3291,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1069 6),(R Z3974 u60 60),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1637,Z2340⟩,⟨⟨Z519,Z3488,Z519,Z519⟩,⟨(R u121 Z1255 121),(R Z4065 u36 36),(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1866,Z2425⟩,⟨⟨(R u70 Z676 70),Z3712,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u76 Z1417 76),Z4145,(R u76 Z1417 76),(R u76 Z1417 76)⟩,Z2011,(R Z2721 u61 61)⟩,⟨⟨Z875,Z3886,Z875,Z875⟩,Z1532,Z2219,(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3318,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1105,(R Z3992 u36 36),Z1105,Z1105⟩,(R u65 Z1679 65),Z2363⟩,⟨⟨(R u76 Z571 76),Z3563,(R u76 Z571 76),(R u76 Z571 76)⟩,⟨(R Z1295 u58 58),(R Z4083 u50 50),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1902 u69 69),(R Z2460 u64 64)⟩,⟨⟨(R u71 Z717 71),Z3749,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1460,(R u57 Z2078 57),(R Z2752 u125 125)⟩,⟨⟨(R u51 Z913 51),Z3914,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1550,(R u76 Z2258 76),(R u121 Z3038 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460503 ok2460503)
