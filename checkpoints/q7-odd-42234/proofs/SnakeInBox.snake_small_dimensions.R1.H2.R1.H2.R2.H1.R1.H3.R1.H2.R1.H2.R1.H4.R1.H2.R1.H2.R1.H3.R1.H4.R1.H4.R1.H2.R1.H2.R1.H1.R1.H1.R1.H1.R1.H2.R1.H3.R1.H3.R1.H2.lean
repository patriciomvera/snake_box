import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17249050813) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 14630821978) (lf 2886000675) (lf 2886000675)) (lf 1441185969645944864) (lf 14832853197)) (node (node (lf 253959) (lf 3244315) (lf 253959) (lf 253959)) (node (lf 102815948431523) (lf 15301640209) (lf 102815948431523) (lf 102815948431523)) (lf 127008023044291) (lf 59930430971941)) (node (node (lf 47830433718291) (lf 3195205) (lf 47830433718291) (lf 47830433718291)) (node (lf 132503030849709) (lf 117660227125306) (lf 132503030849709) (lf 132503030849709)) (lf 15906480325) (lf 132506789404873)) (node (node (lf 102815008776339) (lf 3285391) (lf 102815008776339) (lf 102815008776339)) (lf 11584834534455804051482) (lf 47834326425623) (lf 1974385))) (node (node (node (lf 873787397950718084) (lf 3162371) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894341157) (lf 10200743943) (lf 55528894341157) (lf 55528894341157)) (lf 111063963566275) (lf 6376087639)) (node (node (lf 1187857) (lf 3375401) (lf 1187857) (lf 1187857)) (node (lf 7315267629) (lf 109961363914776) (lf 7315267629) (lf 7315267629)) (lf 12101532530700077006856) (lf 1062977070777794724)) (node (node (lf 118209782161559) (lf 3457357) (lf 118209782161559) (lf 118209782161559)) (node (lf 33538661834773) (lf 138551887888456) (lf 33538661834773) (lf 33538661834773)) (lf 13893198023) (lf 62129722662989)) (node (node (lf 85837127663781805736280084) (lf 3375481) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570860085) (lf 119311441764553) (lf 141303419347177))) (node (node (node (lf 1237127) (lf 3211529) (lf 1237127) (lf 1237127)) (node (lf 30239724216359) (lf 14630469639) (lf 30239724216359) (lf 30239724216359)) (lf 125907571876035) (lf 14967087313)) (node (node (lf 82814444134824463330082835) (lf 3309873) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1433647) (lf 14630469672) (lf 1433647) (lf 1433647)) (lf 8560262142083443753096) (lf 131407143297191)) (node (node (lf 1261025489527685140) (lf 3359067) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 846777897163456660) (lf 125358956118106) (lf 846777897163456660) (lf 846777897163456660)) (lf 16174948553) (lf 139104396091621)) (node (node (lf 6375612447) (lf 3359103) (lf 6375612447) (lf 6375612447)) (lf 139100905971885) (lf 14564270233) (lf 2039929))) (node (node (node (lf 630813) (lf 3522835) (lf 630813) (lf 630813)) (node (lf 26940786663461) (lf 327697) (lf 26940786663461) (lf 26940786663461)) (lf 47834058006599) (lf 999920078052524192)) (node (node (lf 86321931657363) (lf 3391803) (lf 86321931657363) (lf 86321931657363)) (node (lf 11745452199) (lf 131953475846196) (lf 11745452199) (lf 11745452199)) (lf 7315497035) (lf 66527500754985)) (node (node (lf 7969822190145161576584) (lf 3424613) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 104465954168982) (lf 16644915320) (lf 104465954168982) (lf 104465954168982)) (lf 1531274456545771588) (lf 7584210991)) (node (node (lf 14966579351) (lf 10201636888) (lf 14966579351) (lf 14966579351)) (lf 4228341815) (lf 14832853147) (lf 2072811)))) (node (node (node (node (lf 548883) (lf 7449862207) (lf 548883) (lf 548883)) (node (lf 6644129827) (lf 15436128358) (lf 6644129827) (lf 6644129827)) (lf 175926021586976) (lf 139103053766869)) (node (node (lf 647199) (lf 3178785) (lf 647199) (lf 647199)) (node (lf 837765199746654370) (lf 1916945) (lf 837765199746654370) (lf 837765199746654370)) (lf 8486466154191170060422) (lf 13134568226422340206628)) (node (node (lf 47830836371475) (lf 3211591) (lf 47830836371475) (lf 47830836371475)) (node (lf 3691421747) (lf 15704997946) (lf 3691421747) (lf 3691421747)) (lf 5436465223) (lf 136904835899593)) (node (node (lf 981886983952629915) (lf 3408241) (lf 981886983952629915) (lf 981886983952629915)) (lf 12819341499) (lf 1540278906820018198) (lf 62129856716849))) (node (node (node (lf 303109) (lf 3227907) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 12080021511) (lf 99517413499043) (lf 99517413499043)) (lf 55530236715075) (lf 6376054863)) (node (node (lf 663569) (lf 3506473) (lf 663569) (lf 663569)) (node (lf 90673421238059478307651620) (lf 125354526933016) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 119311039013063) (lf 61029942616103)) (node (node (lf 118209782210711) (lf 3375445) (lf 118209782210711) (lf 118209782210711)) (node (lf 1387137825643986964) (lf 126458065109076) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 16040714439) (lf 68726792429645)) (node (node (lf 14832345243) (lf 3473785) (lf 14832345243) (lf 14832345243)) (lf 4094074909) (lf 16711885015) (lf 141303419314353))) (node (node (node (lf 79790579942186610048679940) (lf 3244301) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628540203047) (lf 15435874311) (lf 56628540203047) (lf 56628540203047)) (lf 117111747322053) (lf 14967054497)) (node (node (lf 84672462880915) (lf 3391797) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449485359) (lf 16107044904) (lf 7449485359) (lf 7449485359)) (lf 1486237360290627659) (lf 127558852591782)) (node (node (lf 88520954929301) (lf 3195229) (lf 88520954929301) (lf 88520954929301)) (node (lf 30239992635415) (lf 136354072559706) (lf 30239992635415) (lf 30239992635415)) (lf 5704933443) (lf 139104396091565)) (node (node (lf 4228112407) (lf 3473791) (lf 4228112407) (lf 4228112407)) (lf 1135011022429913244) (lf 1794139) (lf 25233924200))) (node (node (node (lf 1417361) (lf 3162391) (lf 1417361) (lf 1417361)) (node (lf 57727649128485) (lf 12214255633) (lf 57727649128485) (lf 57727649128485)) (lf 56630687883331) (lf 1153042465383121056)) (node (node (lf 117108525670547) (lf 3350935) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452263) (lf 109963377180726) (lf 16040452263) (lf 16040452263)) (lf 6241755205) (lf 62129454227497)) (node (node (lf 32437539397651) (lf 3359079) (lf 32437539397651) (lf 32437539397651)) (node (lf 101717107974297) (lf 138555109113976) (lf 101717107974297) (lf 101717107974297)) (lf 1531274456545656852) (lf 132507192090855)) (node (node (lf 2214846489) (lf 12080685108) (lf 2214846489) (lf 2214846489)) (lf 4228309023) (lf 1810525) (lf 1925307)))) (node (node (node (node (lf 1335429) (lf 210014103650366) (lf 1335429) (lf 1335429)) (node (lf 93469629776035) (lf 16107217008) (lf 93469629776035) (lf 93469629776035)) (lf 5033730115) (lf 14832803997)) (node (node (lf 1695889) (lf 3178789) (lf 1695889) (lf 1695889)) (node (lf 1053944579064422562) (lf 16643981329) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 40136939708425) (lf 130307766132933)) (node (node (lf 84023517438318590189256710) (lf 3408201) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959873587) (lf 116561655005256) (lf 3959873587) (lf 3959873587)) (lf 7449731147) (lf 1080992019110461640)) (node (node (lf 4093878299) (lf 3539313) (lf 4093878299) (lf 4093878299)) (lf 855787295844155546) (lf 119311441649815) (lf 13577312605488510795824))) (node (node (node (lf 1351813) (lf 3350935) (lf 1351813) (lf 1351813)) (node (lf 810742502000967812) (lf 12482723847) (lf 810742502000967812) (lf 810742502000967812)) (lf 46734412161093) (lf 14967070927)) (node (node (lf 1712273) (lf 3244331) (lf 1712273) (lf 1712273)) (node (lf 15906218155) (lf 136349643374616) (lf 15906218155) (lf 15906218155)) (lf 128107132035269) (lf 61029808136231)) (node (node (lf 7896026205551489900678) (lf 3490133) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 103916265447573) (lf 138552693194836) (lf 103916265447573) (lf 103916265447573)) (lf 62127843434569) (lf 13429788191944442740780)) (node (node (lf 12684861589) (lf 3219847) (lf 12684861589) (lf 12684861589)) (lf 68723570810925) (lf 136903762043033) (lf 8892402629997261095088))) (node (node (node (lf 900799099506311300) (lf 3162383) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 100617059360931) (lf 16107044871) (lf 100617059360931) (lf 100617059360931)) (lf 7822338331541218279556) (lf 14832836817)) (node (node (lf 46731190509587) (lf 3522869) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228243495) (lf 102266661453876) (lf 4228243495) (lf 4228243495)) (lf 129206375243971) (lf 62129454243941)) (node (node (lf 119307817394325) (lf 3244383) (lf 119307817394325) (lf 119307817394325)) (node (lf 1396146124410372118) (lf 131956697071716) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 5839151123) (lf 9298240007368016167084)) (node (node (lf 10805829787) (lf 1105925) (lf 10805829787) (lf 10805829787)) (lf 4228341815) (lf 51133398212635) (lf 141303956054201))) (node (node (node (lf 1679493) (lf 3375385) (lf 1679493) (lf 1679493)) (node (lf 10920940892388331929608) (lf 13422362641) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 98531217821735768159698950) (lf 6913024067)) (node (node (lf 117110136316053) (lf 3473729) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719401) (lf 125356540198966) (lf 3288719401) (lf 3288719401)) (lf 14027432139) (lf 66528037642313)) (node (node (lf 50031738707987) (lf 3506535) (lf 50031738707987) (lf 50031738707987)) (lf 101717040857240) (lf 120960776315076) (lf 132507192058031)) (node (node (lf 10805829785) (lf 12483338298) (lf 10805829785) (lf 10805829785)) (lf 105015844192414) (lf 68725718605901) (lf 68726792364093)))) (node (node (node (node (lf 1597575) (lf 17249050873) (lf 1597575) (lf 1597575)) (node (lf 55528894275619) (lf 16912523388) (lf 55528894275619) (lf 55528894275619)) (lf 97322144410151951708749891) (lf 139103053717661)) (node (node (lf 1433759) (lf 3162407) (lf 1433759) (lf 1433759)) (node (lf 4094009387) (lf 10200875032) (lf 4094009387) (lf 4094009387)) (lf 12101424440460528091144) (lf 129757943210180)) (node (node (lf 100615582834835) (lf 3539273) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959840787) (lf 126457259802696) (lf 3959840787) (lf 3959840787)) (lf 14027448523) (lf 16040960235)) (node (node (lf 6241394717) (lf 3473779) (lf 6241394717) (lf 6241394717)) (lf 4094124061) (lf 118761685827734) (lf 132507192107217))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 14227767303) (lf 1368103) (lf 1368103)) (lf 97926090784102505085681668) (lf 122610245099727)) (node (node (lf 3422724115) (lf 3457327) (lf 3422724115) (lf 3422724115)) (node (lf 12684992677) (lf 12482723880) (lf 12684992677) (lf 12684992677)) (lf 7969930299079227113608) (lf 13208364209916567142438)) (node (node (lf 13745439023113) (lf 3424599) (lf 13745439023113) (lf 13745439023113)) (node (lf 103366442524836) (lf 15705227350) (lf 103366442524836) (lf 103366442524836)) (lf 132505178595529) (lf 132507057873069)) (node (node (lf 1302559) (lf 3441021) (lf 1302559) (lf 1302559)) (lf 103916399665309) (lf 136903762026697) (lf 811091))) (node (node (node (lf 237573) (lf 3293455) (lf 237573) (lf 237573)) (node (lf 819750800901554310) (lf 16912449543) (lf 819750800901554310) (lf 819750800901554310)) (lf 8412670172896167501956) (lf 17248788641)) (node (node (lf 46732801155093) (lf 3473719) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702699) (lf 119858847760436) (lf 11879702699) (lf 11879702699)) (lf 1053962173263995074) (lf 66528037642343)) (node (node (lf 119309428072601) (lf 3514795) (lf 119309428072601) (lf 119309428072601)) (node (lf 105015777091735) (lf 131956831289446) (lf 105015777091735) (lf 105015777091735)) (lf 51132995625029) (lf 1957999)) (node (node (lf 10671579287) (lf 1187845) (lf 10671579287) (lf 10671579287)) (lf 4228309023) (lf 12765561280206010400794) (lf 140754200232120))) (node (node (node (lf 918828892453732484) (lf 3490073) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1342104577880973346) (lf 14362001425) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 127007486189767) (lf 57731139264549)) (node (node (lf 7822230220957683957892) (lf 3391811) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62125695672361) (lf 136351656640566) (lf 62125695672361) (lf 62125695672361)) (lf 14027432133) (lf 132506789404901)) (node (node (lf 102815008792731) (lf 3244397) (lf 102815008792731) (lf 102815008792731)) (lf 1531963) (lf 120960574849172) (lf 1080995317913796782)) (node (node (lf 2617548835) (lf 14228168788) (lf 2617548835) (lf 2617548835)) (lf 4228358193) (lf 12839352759550854397980) (lf 1711436585126035516))))) (node (node (node (node (node (lf 286725) (lf 16980353213) (lf 286725) (lf 286725)) (node (lf 3422871587) (lf 15301640197) (lf 3422871587) (lf 3422871587)) (lf 175926021685296) (lf 16980353243)) (node (node (lf 385031) (lf 3277083) (lf 385031) (lf 385031)) (node (lf 129204227498147) (lf 15302008932) (lf 129204227498147) (lf 129204227498147)) (lf 127008023109831) (lf 57731139018789)) (node (node (lf 30238650343447) (lf 3227973) (lf 30238650343447) (lf 30238650343447)) (node (lf 97318457409680) (lf 119859250413626) (lf 97318457409680) (lf 97318457409680)) (lf 15906611405) (lf 136904835915977)) (node (node (lf 120407194820755) (lf 3309935) (lf 120407194820755) (lf 120407194820755)) (lf 11584834534455803985946) (lf 52232641372183) (lf 62129856946281))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 10201653272) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1613893) (lf 52232909938719)) (node (node (lf 139273) (lf 3408169) (lf 139273) (lf 139273)) (node (lf 4094009381) (lf 116558433779736) (lf 4094009381) (lf 4094009381)) (lf 114912455614661) (lf 1892455)) (node (node (lf 100615985488019) (lf 3178833) (lf 100615985488019) (lf 100615985488019)) (node (lf 29140480991253) (lf 117661971955796) (lf 29140480991253) (lf 29140480991253)) (lf 14966972619) (lf 62129722662957)) (node (node (lf 10805813403) (lf 3408249) (lf 10805813403) (lf 10805813403)) (lf 68723570860077) (lf 136903762043093) (lf 132507057856721))) (node (node (node (lf 1368199) (lf 3227913) (lf 1368199) (lf 1368199)) (node (lf 56628003282983) (lf 14630838362) (lf 56628003282983) (lf 56628003282983)) (lf 117111747289283) (lf 17248805085)) (node (node (lf 10134659219) (lf 3277107) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 15301640232) (lf 3288719403) (lf 3288719403)) (lf 50032947060803) (lf 130857454854342)) (node (node (lf 1261021641035644936) (lf 3391835) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1499191) (lf 126458467762266) (lf 1499191) (lf 1499191)) (lf 8855378520966094717072) (lf 132507057823949)) (node (node (lf 2080595991) (lf 3383707) (lf 2080595991) (lf 2080595991)) (lf 139100905971869) (lf 16711884953) (lf 25233924200))) (node (node (node (lf 630829) (lf 3195157) (lf 630829) (lf 630829)) (node (lf 22542605918217) (lf 1187880) (lf 22542605918217) (lf 22542605918217)) (lf 56630151028807) (lf 1153043565163249824)) (node (node (lf 99516071190675) (lf 3440955) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226795) (lf 136351522422836) (lf 12819226795) (lf 12819226795)) (lf 5436448837) (lf 57731273269289)) (node (node (lf 7969822190145161560200) (lf 3457381) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101167352037526) (lf 16913350780) (lf 101167352037526) (lf 101167352037526)) (lf 1531274456545771540) (lf 7449927759)) (node (node (lf 14966841503) (lf 327685) (lf 14966841503) (lf 14966841503)) (lf 4228341807) (lf 14967070923) (lf 2072795)))) (node (node (node (node (lf 548899) (lf 25636487262) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 1916933) (lf 11208532131) (lf 11208532131)) (lf 175925887369248) (lf 121510733455517)) (node (node (lf 9961593105864873607174) (lf 3211553) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053937981860438178) (lf 1917073) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8486466157489704943750) (lf 13134550210374361710628)) (node (node (lf 47832446984211) (lf 3227975) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959857203) (lf 131953878499386) (lf 3959857203) (lf 3959857203)) (lf 6376005711) (lf 136905372803273)) (node (node (lf 1286173) (lf 3441009) (lf 1286173) (lf 1286173)) (lf 12819325099) (lf 1540282755446259734) (lf 13577312605488510992464))) (node (node (node (lf 565253) (lf 3252619) (lf 565253) (lf 565253)) (node (lf 125905692565667) (lf 12080701492) (lf 125905692565667) (lf 125905692565667)) (lf 46734412128323) (lf 6376054815)) (node (node (lf 1187977) (lf 3522857) (lf 1187977) (lf 1187977)) (node (lf 11879686315) (lf 126454038577176) (lf 11879686315) (lf 11879686315)) (lf 128107132035271) (lf 61029808365639)) (node (node (lf 6715326495144419672198) (lf 3391829) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11363464594523139899412) (lf 15705210964) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16040845519) (lf 68726792429613)) (node (node (lf 10805813397) (lf 3506553) (lf 10805813397) (lf 10805813397)) (lf 8389107765) (lf 14564384921) (lf 132506789224625))) (node (node (node (lf 79791760533807327459983364) (lf 3260685) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88858040197222780681601030) (lf 15436144742) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 125907840344261) (lf 17248805073)) (node (node (lf 1220629) (lf 3424565) (lf 1220629) (lf 1220629)) (node (lf 3154468903) (lf 16643981352) (lf 3154468903) (lf 3154468903)) (lf 1486237360290619458) (lf 1071984270166769830)) (node (node (lf 101715094462613) (lf 3277149) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638307581975) (lf 138553095848026) (lf 34638307581975) (lf 34638307581975)) (lf 5704933395) (lf 139104127590605)) (node (node (lf 6375596055) (lf 3506559) (lf 6375596055) (lf 6375596055)) (lf 1135011022429847708) (lf 52233044189267) (lf 25233924200))) (node (node (node (lf 1679505) (lf 3211543) (lf 1679505) (lf 1679505)) (node (lf 10920688686960707141640) (lf 12215001142) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 56630687948871) (lf 6913040483)) (node (node (lf 117110136283283) (lf 3375425) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040583343) (lf 116560447045686) (lf 16040583343) (lf 16040583343)) (lf 7315497029) (lf 66527500738633)) (node (node (lf 50029725442067) (lf 3408231) (lf 50029725442067) (lf 50029725442067)) (lf 136901614297269) (lf 121510599237829) (lf 132507192090831)) (node (node (lf 2214830105) (lf 12214255621) (lf 2214830105) (lf 2214830105)) (lf 105015911309487) (lf 51133398294605) (lf 1794235)))) (node (node (node (node (lf 1597573) (lf 210014103650366) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 16643981317) (lf 1351717) (lf 1351717)) (lf 5570601027) (lf 16980353229)) (node (node (lf 1302663) (lf 3195173) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 16644186232) (lf 1417261) (lf 1417261)) (lf 44535120453641) (lf 130307766132901)) (node (node (lf 84023517546404981246148614) (lf 3424585) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3691405347) (lf 117661166649416) (lf 3691405347) (lf 3691405347)) (lf 6375989319) (lf 1117020816129425608)) (node (node (lf 6241361947) (lf 3359091) (lf 6241361947) (lf 6241361947)) (lf 1548349) (lf 122609976533143) (lf 13577312605488242360368))) (node (node (node (lf 1613957) (lf 3416479) (lf 1613957) (lf 1613957)) (node (lf 1026915284114751620) (lf 12483354682) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 55530505183301) (lf 14967070879)) (node (node (lf 1204243) (lf 3260715) (lf 1204243) (lf 1204243)) (node (lf 11879686309) (lf 138548666662936) (lf 11879686309) (lf 11879686309)) (lf 128107668906181) (lf 13208364209916567371846)) (node (node (lf 7896026205551422750854) (lf 3539285) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101716973625493) (lf 119861129461846) (lf 101716973625493) (lf 101716973625493)) (lf 62127843418185) (lf 132507057873125)) (node (node (lf 14832345237) (lf 3375485) (lf 14832345237) (lf 14832345237)) (lf 68723570810909) (lf 14564368585) (lf 9445818464107209818288))) (node (node (node (lf 237585) (lf 3211535) (lf 237585) (lf 237585)) (node (lf 127005338427555) (lf 16107233392) (lf 127005338427555) (lf 127005338427555)) (lf 8412634141899923931268) (lf 17248788697)) (node (node (lf 46732801122323) (lf 3359031) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468967) (lf 109963242962996) (lf 7449468967) (lf 7449468967)) (lf 120410416439491) (lf 66527500755045)) (node (node (lf 101715094446217) (lf 3277151) (lf 101715094446217) (lf 101715094446217)) (node (lf 1396149973036613654) (lf 136354743648356) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 6107586627) (lf 9298240007368015970476)) (node (node (lf 10805829783) (lf 1089543) (lf 10805829783) (lf 10805829783)) (lf 4228341791) (lf 52232909905947) (lf 136904835801273))) (node (node (node (lf 1417373) (lf 3408153) (lf 1417373) (lf 1417373)) (node (lf 10920940892388331913224) (lf 13422960712) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 118210990497987) (lf 6913024035)) (node (node (lf 117110136348821) (lf 3522881) (lf 117110136348821) (lf 117110136348821)) (node (lf 62125695688745) (lf 126456051843126) (lf 62125695688745) (lf 62125695688745)) (lf 13758980293) (lf 66528037642281)) (node (node (lf 10404224882845128286226) (lf 3539303) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136351858475188) (lf 990910679573102740) (lf 131407411994831)) (node (node (lf 10805813401) (lf 13422362629) (lf 10805813401) (lf 10805813401)) (lf 105015844126878) (lf 68725718605853) (lf 208915598770268)))) (node (node (node (node (lf 1335443) (lf 17249050865) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 1187847) (lf 29140078370853) (lf 29140078370853)) (lf 13356277955) (lf 9298154428528259072156)) (node (node (lf 1695903) (lf 3211559) (lf 1695903) (lf 1695903)) (node (lf 7315234859) (lf 98966247473176) (lf 7315234859) (lf 7315234859)) (lf 99135754491495030974873608) (lf 129757943210148)) (node (node (lf 118207768879251) (lf 3162443) (lf 118207768879251) (lf 118207768879251)) (node (lf 92484965266054652776169490) (lf 15705112648) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14027448519) (lf 1071986469458493610)) (node (node (lf 4093878293) (lf 3506547) (lf 4093878293) (lf 4093878293)) (lf 8389107771) (lf 999917878962077846) (lf 141303419363561))) (node (node (node (lf 319495) (lf 3547567) (lf 319495) (lf 319495)) (node (lf 25841275035683) (lf 14228185172) (lf 25841275035683) (lf 25841275035683)) (lf 97926681079912863791333380) (lf 122610245099679)) (node (node (lf 1812127763) (lf 3178801) (lf 1812127763) (lf 1812127763)) (node (lf 15906218149) (lf 13422362664) (lf 15906218149) (lf 15906218149)) (lf 8560226109437932765320) (lf 131407277777095)) (node (node (lf 18143619768329) (lf 3473751) (lf 18143619768329) (lf 18143619768329)) (node (lf 103366442524820) (lf 131955757547606) (lf 103366442524820) (lf 103366442524820)) (lf 16174948559) (lf 139104127639781)) (node (node (lf 2214846491) (lf 3473789) (lf 2214846491) (lf 2214846491)) (lf 139100906021045) (lf 119311307448473) (lf 811059))) (node (node (node (lf 368645) (lf 3326223) (lf 368645) (lf 368645)) (node (lf 1035923583015338118) (lf 16912539772) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1630279) (lf 17248755921)) (node (node (lf 46732801187861) (lf 3506487) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702695) (lf 125356405981236) (lf 11879702695) (lf 11879702695)) (lf 1679437) (lf 62129454243913)) (node (node (lf 7969714099905612644488) (lf 3228003) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101717107859607) (lf 136354877866086) (lf 101717107859607) (lf 101717107859607)) (lf 51132995624981) (lf 7584211047)) (node (node (lf 12819095707) (lf 1089553) (lf 12819095707) (lf 12819095707)) (lf 516151) (lf 12765570287405265141786) (lf 136904768684216))) (node (node (node (lf 253969) (lf 3522841) (lf 253969) (lf 253969)) (node (lf 96218878664867) (lf 14362484822) (lf 96218878664867) (lf 96218878664867)) (lf 127008023060679) (lf 59930162520133)) (node (node (lf 7822230220957885309060) (lf 3457347) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7583703085) (lf 138550679928886) (lf 7583703085) (lf 7583703085)) (lf 14832771277) (lf 136904835916005)) (node (node (lf 120407194837147) (lf 3309933) (lf 120407194837147) (lf 120407194837147)) (lf 34638710399003) (lf 990910679573102740) (lf 1080995317913600174)) (node (node (lf 2885984291) (lf 14362001413) (lf 2885984291) (lf 2885984291)) (lf 4228358177) (lf 12839492372788973043740) (lf 1711436585126035516))))) (node (node (node (node (node (lf 286727) (lf 141304224522429) (lf 286727) (lf 286727)) (node (lf 6644097059) (lf 15301910628) (lf 6644097059) (lf 6644097059)) (lf 175926021685280) (lf 14832853149)) (node (node (lf 647175) (lf 3522845) (lf 647175) (lf 647175)) (node (lf 102816082649251) (lf 15435874321) (lf 102816082649251) (lf 102816082649251)) (lf 7896134315035445444742) (lf 59930162274341)) (node (node (lf 47830836387863) (lf 3342661) (lf 47830836387863) (lf 47830836387863)) (node (lf 131953275027600) (lf 125356808634426) (lf 131953275027600) (lf 131953275027600)) (lf 1695823) (lf 136905372803301)) (node (node (lf 837756402579759250) (lf 3342703) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584825526706189451290) (lf 1540282755446358086) (lf 62129856946257))) (node (node (node (lf 73733) (lf 3195139) (lf 73733) (lf 73733)) (node (lf 88255274378863047984037892) (lf 327687) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 42336097181763) (lf 6376087631)) (node (node (lf 270353) (lf 3424553) (lf 270353) (lf 270353)) (node (lf 7315234853) (lf 117657945423896) (lf 7315234853) (lf 7315234853)) (lf 119310502125765) (lf 61029942616163)) (node (node (lf 118208171532435) (lf 3211601) (lf 118208171532435) (lf 118208171532435)) (node (lf 1387141674136125476) (lf 119860995244116) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 16040714443) (lf 68727060930637)) (node (node (lf 10537361557) (lf 3424633) (lf 10537361557) (lf 10537361557)) (lf 68723570860061) (lf 119311441764505) (lf 141303419347153))) (node (node (node (lf 1630343) (lf 3178765) (lf 1630343) (lf 1630343)) (node (lf 56628540153895) (lf 15301640199) (lf 56628540153895) (lf 56628540153895)) (lf 125907840311491) (lf 14967054545)) (node (node (lf 10403094675) (lf 3309875) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 15435874344) (lf 3288719399) (lf 3288719399)) (lf 50033081278531) (lf 130857454854310)) (node (node (lf 1261025489527685128) (lf 3440987) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 34638307680295) (lf 15705260122) (lf 34638307680295) (lf 34638307680295)) (lf 5839167571) (lf 132507057823917)) (node (node (lf 4228112411) (lf 3408255) (lf 4228112411) (lf 4228112411)) (lf 851282596235411612) (lf 136903761928345) (lf 25233924200))) (node (node (node (lf 9887797121271134814212) (lf 3227925) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663433) (lf 12080021521) (lf 26940786663433) (lf 26940786663433)) (lf 56630687899719) (lf 1153043565163184288)) (node (node (lf 117108257235091) (lf 3522875) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452267) (lf 138550545711156) (lf 16040452267) (lf 16040452267)) (lf 6241787981) (lf 66528037642341)) (node (node (lf 1269787) (lf 3506533) (lf 1269787) (lf 1269787)) (node (lf 855785096552431766) (lf 136355548954736) (lf 855785096552431766) (lf 855785096552431766)) (lf 1531270608053633044) (lf 7449927727)) (node (node (lf 8191210140627843104918) (lf 1089576) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228341791) (lf 14698504347) (lf 2072763)))) (node (node (node (node (lf 9518817198302440767492) (lf 25636487230) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 1917061) (lf 11476967587) (lf 11476967587)) (lf 1597507) (lf 14832804045)) (node (node (lf 1302673) (lf 3277089) (lf 1302673) (lf 1302673)) (node (lf 1053944579064430763) (lf 16107044881) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1646665) (lf 13134568224772871192612)) (node (node (lf 47832447049751) (lf 3342663) (lf 47832447049751) (lf 47832447049751)) (node (lf 3557187619) (lf 136351925076026) (lf 3557187619) (lf 3557187619)) (lf 7449747535) (lf 9150666052579048063176)) (node (node (lf 2214830107) (lf 3457393) (lf 2214830107) (lf 2214830107)) (lf 12819325083) (lf 12617996332616565440534) (lf 13577312605488510992432))) (node (node (node (lf 1122437) (lf 3260675) (lf 1122437) (lf 1122437)) (node (lf 125906229436579) (lf 12214255623) (lf 125906229436579) (lf 125906229436579)) (lf 55530505150531) (lf 12913148743045081579550)) (node (node (lf 1319057) (lf 3162411) (lf 1319057) (lf 1319057)) (node (lf 11611234469) (lf 15704719384) (lf 11611234469) (lf 11611234469)) (lf 128106595147913) (lf 61029808365607)) (node (node (lf 7895918115861830975622) (lf 3424597) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1387141674136010772) (lf 131955623329876) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 8781650092566125297862) (lf 13429734148748914294828)) (node (node (lf 12684894365) (lf 3539321) (lf 12684894365) (lf 12684894365)) (lf 8389107757) (lf 136903762043081) (lf 9445818464107210014928))) (node (node (node (lf 79791760605864921497911300) (lf 3293453) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811084653856798556166) (lf 1916935) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 125908377215173) (lf 14966988961)) (node (node (lf 29138736029715) (lf 3473717) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243499) (lf 16912449576) (lf 4228243499) (lf 4228243499)) (lf 120410416455883) (lf 130857387475110)) (node (node (lf 101715631349911) (lf 3342685) (lf 101715631349911) (lf 101715631349911)) (node (lf 1396149973036711974) (lf 126459138850916) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 6107619411) (lf 139104127590573)) (node (node (lf 6375858207) (lf 3539327) (lf 6375858207) (lf 6375858207)) (lf 1135011022027194524) (lf 52233044189211) (lf 141303956185305))) (node (node (node (lf 1286277) (lf 3227927) (lf 1286277) (lf 1286277)) (node (lf 10920940892388331929636) (lf 12482723857) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 98530627489893313900199942) (lf 6778806339)) (node (node (lf 99516339658901) (lf 3408193) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781505959783715651750) (lf 117659958689846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315628109) (lf 66527500738601)) (node (node (lf 50031738724379) (lf 3424615) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297241) (lf 119311307415701) (lf 132507192090799)) (node (node (lf 10625473221738958618640) (lf 12214902838) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105015911309471) (lf 68725718605909) (lf 138554170359994)))) (node (node (node (node (lf 1204359) (lf 210014103650366) (lf 1204359) (lf 1204359)) (node (lf 29139809902627) (lf 16644087928) (lf 29139809902627) (lf 29139809902627)) (lf 6644342851) (lf 16980353181)) (node (node (lf 1433735) (lf 3227941) (lf 1433735) (lf 1433735)) (node (lf 3288703019) (lf 16912449553) (lf 3288703019) (lf 3288703019)) (lf 44535120437257) (lf 128108474179749)) (node (node (lf 84023517546408279781031942) (lf 3457353) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691405331) (lf 119860189937736) (lf 3691405331) (lf 3691405331)) (lf 7449731143) (lf 1117024664621465800)) (node (node (lf 2214830101) (lf 3391859) (lf 2214830101) (lf 2214830101)) (lf 4094124085) (lf 122060287959238) (lf 13577312604388730732592))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 1026919682161262724) (lf 13422362631) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 55531042054213) (lf 14967038159)) (node (node (lf 1543675923) (lf 3309867) (lf 1543675923) (lf 1543675923)) (node (lf 12685025453) (lf 12080021544) (lf 12685025453) (lf 12685025453)) (lf 128106595131529) (lf 13208364209916567371814)) (node (node (lf 1253401) (lf 3359063) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 125358687682646) (lf 103915996881045) (lf 103915996881045)) (lf 12396576851988690042896) (lf 139104396091627)) (node (node (lf 14832607389) (lf 3391869) (lf 14832607389) (lf 14832607389)) (lf 95509714816837451367415836) (lf 16711885013) (lf 9445818464106941382832))) (node (node (node (lf 368657) (lf 3244303) (lf 368657) (lf 368657)) (node (lf 127005875298467) (lf 16643981319) (lf 127005875298467) (lf 127005875298467)) (lf 8412670170696942895236) (lf 14832836769)) (node (node (lf 29139004497941) (lf 3408183) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449600047) (lf 116560312827956) (lf 7449600047) (lf 7449600047)) (lf 981897982156300482) (lf 57731273498697)) (node (node (lf 119309428007061) (lf 3318163) (lf 119309428007061) (lf 119309428007061)) (node (lf 11437260579116744491030) (lf 138553766936676) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6107586579) (lf 9298226494919463764140)) (node (node (lf 12819112095) (lf 1106053) (lf 12819112095) (lf 12819112095)) (lf 516155) (lf 12765570287955625001034) (lf 140754200363224))) (node (node (node (lf 1679517) (lf 3424537) (lf 1679517) (lf 1679517)) (node (lf 1400875) (lf 14227767313) (lf 1400875) (lf 1400875)) (lf 127007083520195) (lf 13060754226330580041762)) (node (node (lf 6641530511650192507012) (lf 3547567) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7583703087) (lf 15704965174) (lf 7583703087) (lf 7583703087)) (lf 14832738507) (lf 62129453998121)) (node (node (lf 10404368998033204142098) (lf 3178861) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136351858475160) (lf 120960776315028) (lf 131407411994799)) (node (node (lf 725166411895472272) (lf 13422862408) (lf 725166411895472272) (lf 725166411895472272)) (lf 105015575691422) (lf 68725718556749) (lf 208915598770236)))) (node (node (node (node (lf 1597587) (lf 17249018097) (lf 1597587) (lf 1597587)) (node (lf 55528357437477) (lf 1105937) (lf 55528357437477) (lf 55528357437477)) (lf 13624713411) (lf 1826911)) (node (node (lf 1695919) (lf 3227943) (lf 1695919) (lf 1695919)) (node (lf 3288703013) (lf 100065759117336) (lf 3288703013) (lf 3288703013)) (lf 12101532526851584983048) (lf 127558718357668)) (node (node (lf 100615985504407) (lf 3195211) (lf 100615985504407) (lf 100615985504407)) (node (lf 1482805) (lf 131954818023496) (lf 1482805) (lf 1482805)) (lf 14966989007) (lf 1941613)) (node (node (lf 6241361941) (lf 3539315) (lf 6241361941) (lf 6241361941)) (lf 33539064504365) (lf 122060220711062) (lf 132507192074449))) (node (node (node (lf 581639) (lf 3383707) (lf 581639) (lf 581639)) (node (lf 30239321546787) (lf 14362001415) (lf 30239321546787) (lf 30239321546787)) (lf 97926681115943859833552900) (lf 1004422578034032798)) (node (node (lf 3422740499) (lf 3211569) (lf 3422740499) (lf 3422740499)) (node (lf 15906349229) (lf 14227767336) (lf 15906349229) (lf 15906349229)) (lf 8560262138234951729288) (lf 131407277777063)) (node (node (lf 18143619751945) (lf 3490135) (lf 18143619751945) (lf 18143619751945)) (node (lf 101167217803412) (lf 136353804124246) (lf 101167217803412) (lf 101167217803412)) (lf 14027432137) (lf 130307900350669)) (node (node (lf 2214846487) (lf 3506557) (lf 2214846487) (lf 2214846487)) (lf 139100906021037) (lf 136903762026649) (lf 679987))) (node (node (node (lf 630789) (lf 3424531) (lf 630789) (lf 630789)) (node (lf 1035927981061849222) (lf 10200743953) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 47833655337027) (lf 14564335777)) (node (node (lf 83417800140907063963435012) (lf 3522871) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819243183) (lf 126455917625396) (lf 12819243183) (lf 12819243183)) (lf 5436448843) (lf 62129454243881)) (node (node (lf 7969822190145161576596) (lf 3375461) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015642742935) (lf 138553901154406) (lf 105015642742935) (lf 105015642742935)) (lf 46734814781461) (lf 62129856897071)) (node (node (lf 14966579355) (lf 1187973) (lf 14966579355) (lf 14966579355)) (lf 516143) (lf 14967087323) (lf 1153058409375531192))) (node (node (node (lf 385041) (lf 3162395) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 14630469649) (lf 102816082665643) (lf 102816082665643)) (lf 118211393151171) (lf 59930162520101)) (node (node (lf 1237015) (lf 3490115) (lf 1237015) (lf 1237015)) (node (lf 7583703081) (lf 109963645616186) (lf 7583703081) (lf 7583703081)) (lf 15906513101) (lf 128108608659657)) (node (node (lf 102814874558611) (lf 3342701) (lf 102814874558611) (lf 102814874558611)) (lf 33539064487963) (lf 1761367) (lf 1080995317645164718)) (node (node (lf 3422855203) (lf 14362386518) (lf 3422855203) (lf 3422855203)) (lf 4228259873) (lf 12839492372788972978204) (lf 1711436585126035516))))) (node (node (node (node (node (lf 286739) (lf 1153060608667254972) (lf 286739) (lf 286739)) (node (lf 3422904355) (lf 15435874309) (lf 3422904355) (lf 3422904355)) (lf 1441185969645944864) (lf 121510733455565)) (node (node (lf 385055) (lf 3522847) (lf 385055) (lf 385055)) (node (lf 129204361715875) (lf 15436226662) (lf 129204361715875) (lf 129204361715875)) (lf 8486430125394151096454) (lf 13134568226422340206660)) (node (node (lf 47832447000599) (lf 3162439) (lf 47832447000599) (lf 47832447000599)) (node (lf 131953275011216) (lf 126456320278586) (lf 131953275011216) (lf 131953275011216)) (lf 5436465227) (lf 132506789388489)) (node (node (lf 981871590655615122) (lf 3375473) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834533905444192282) (lf 1540282755446358038) (lf 62129856946225))) (node (node (node (lf 172037) (lf 3219847) (lf 172037) (lf 172037)) (node (lf 88255274414894044026257412) (lf 1105960) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 46734143692867) (lf 6376087583)) (node (node (lf 401425) (lf 3457321) (lf 401425) (lf 401425)) (node (lf 7315365933) (lf 119856968712216) (lf 7315365933) (lf 7315365933)) (lf 128106595147973) (lf 61029942616135)) (node (node (lf 118209782145171) (lf 3342673) (lf 118209782145171) (lf 118209782145171)) (node (lf 1387141674136125460) (lf 125358553464916) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 14966972615) (lf 68727060930605)) (node (node (lf 12684861595) (lf 3449251) (lf 12684861595) (lf 12684861595)) (lf 4094074925) (lf 14564384969) (lf 141303419314385))) (node (node (node (lf 40134926082057) (lf 3195149) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540137507) (lf 15301927012) (lf 56628540137507) (lf 56628540137507)) (lf 125908377182403) (lf 17248805081)) (node (node (lf 10403111059) (lf 3375413) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 1916968) (lf 4228259887) (lf 4228259887)) (lf 1486230763086635074) (lf 1071984270166769830)) (node (node (lf 1261025489527668744) (lf 3490139) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 34638307680279) (lf 131956025983066) (lf 34638307680279) (lf 34638307680279)) (lf 6107603027) (lf 139104396091597)) (node (node (lf 6375596059) (lf 3441023) (lf 6375596059) (lf 6375596059)) (lf 1135011022429913260) (lf 9150562459341049888920) (lf 3080313))) (node (node (node (lf 1286289) (lf 3277077) (lf 1286289) (lf 1286289)) (node (lf 26940786647049) (lf 12080783412) (lf 26940786647049) (lf 26940786647049)) (lf 56630151012419) (lf 1153043564894748832)) (node (node (lf 99516339626131) (lf 3277117) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226791) (lf 102266795671606) (lf 12819226791) (lf 12819226791)) (lf 7315529805) (lf 62129454227529)) (node (node (lf 50029859676187) (lf 3539301) (lf 50029859676187) (lf 50029859676187)) (node (lf 104465886920854) (lf 138554572243056) (lf 104465886920854) (lf 104465886920854)) (lf 12544200348022960848916) (lf 13503521126143398363182)) (node (node (lf 1318945) (lf 12080021509) (lf 1318945) (lf 1318945)) (lf 4228309039) (lf 999920078253801626) (lf 1925339)))) (node (node (node (node (lf 1204357) (lf 25636356158) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 16107044869) (lf 11476983971) (lf 11476983971)) (lf 4765294659) (lf 16980353237)) (node (node (lf 1433745) (lf 3326241) (lf 1433745) (lf 1433745)) (node (lf 1053944578930204834) (lf 16107315312) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 44535120453701) (lf 13134568226422339960868)) (node (node (lf 84022336846697872777953286) (lf 3375433) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187603) (lf 138550948364346) (lf 3557187603) (lf 3557187603)) (lf 6375989323) (lf 1117024664621465828)) (node (node (lf 1946378261) (lf 3482023) (lf 1946378261) (lf 1946378261)) (lf 12550758555) (lf 122610110881991) (lf 111225344864161882050265136))) (node (node (node (lf 1220741) (lf 3285391) (lf 1220741) (lf 1220741)) (node (lf 125906229502117) (lf 12214919222) (lf 125906229502117) (lf 125906229502117)) (lf 55531042021443) (lf 14967070935)) (node (node (lf 1450129) (lf 3195179) (lf 1450129) (lf 1450129)) (node (lf 12684992683) (lf 131951596797976) (lf 12684992683) (lf 12684992683)) (lf 119311039013061) (lf 56631493189671)) (node (node (lf 7896026202252887867526) (lf 3473749) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916265447589) (lf 136353669906516) (lf 103916265447589) (lf 103916265447589)) (lf 1712209) (lf 13429788193594314162220)) (node (node (lf 14832378013) (lf 3187075) (lf 14832378013) (lf 14832378013)) (lf 8389107741) (lf 119311441666201) (lf 9445818464107210014896))) (node (node (node (lf 684626317392527492) (lf 3326221) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 88859811120685952352403462) (lf 1917063) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 125908377247941) (lf 17248805025)) (node (node (lf 46730922074131) (lf 3506485) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449468971) (lf 100067638165556) (lf 7449468971) (lf 7449468971)) (lf 120410282221763) (lf 1908841)) (node (node (lf 101715631349909) (lf 3162463) (lf 101715631349909) (lf 101715631349909)) (node (lf 1396149973036711958) (lf 15705342052) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 5839151171) (lf 9298240007368016167116)) (node (node (lf 86441664369572614550798358) (lf 57349) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1564735) (lf 51133398278171) (lf 141303956185273))) (node (node (node (lf 1417349) (lf 3277079) (lf 1417349) (lf 1417349)) (node (lf 10920940888539839889416) (lf 12483436602) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 98531217785703672605851654) (lf 6778806307)) (node (node (lf 117108525703317) (lf 3440961) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450033) (lf 119858981978166) (lf 1450033) (lf 1450033)) (lf 100344827939109294114947140) (lf 57731139051561)) (node (node (lf 50031738740763) (lf 3457383) (lf 50031738740763) (lf 50031738740763)) (lf 136901614280857) (lf 121510330671253) (lf 132507192058063)) (node (node (lf 10805829789) (lf 12482723845) (lf 10805829789) (lf 10805829789)) (lf 105015844192430) (lf 51133398294557) (lf 2072701)))) (node (node (node (node (lf 1335431) (lf 141304224751857) (lf 1335431) (lf 1335431)) (node (lf 55528088969251) (lf 16912449541) (lf 55528088969251) (lf 55528088969251)) (lf 5033746499) (lf 139103053717709)) (node (node (lf 1695879) (lf 3309861) (lf 1695879) (lf 1695879)) (node (lf 3020251173) (lf 16912621692) (lf 3020251173) (lf 3020251173)) (lf 12101532530700077023300) (lf 130307497435301)) (node (node (lf 87421443301523) (lf 3490121) (lf 87421443301523) (lf 87421443301523)) (node (lf 3959840803) (lf 125357748158536) (lf 3959840803) (lf 3959840803)) (lf 7449862223) (lf 1117024664621449416)) (node (node (lf 4093911069) (lf 3424627) (lf 4093911069) (lf 4093911069)) (lf 4094124077) (lf 122060287959190) (lf 141303419363565))) (node (node (node (lf 73735) (lf 3482023) (lf 73735) (lf 73735)) (node (lf 1026919682631049348) (lf 13422878792) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 55531042086981) (lf 14967038111)) (node (node (lf 1812111379) (lf 3522861) (lf 1812111379) (lf 1812111379)) (node (lf 15906250925) (lf 12214255656) (lf 15906250925) (lf 15906250925)) (lf 8560262142083443769540) (lf 13208337187768711561254)) (node (node (lf 18143619768341) (lf 3408215) (lf 18143619768341) (lf 18143619768341)) (node (lf 846777897163456660) (lf 126458199326806) (lf 846777897163456660) (lf 846777897163456660)) (lf 12396716465226540220432) (lf 132507057873101)) (node (node (lf 8117414157133615939732) (lf 3416479) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399665325) (lf 14564368537) (lf 9445818463007429755056))) (node (node (node (lf 630801) (lf 3260687) (lf 630801) (lf 630801)) (node (lf 127005875364007) (lf 16644104312) (lf 127005875364007) (lf 127005875364007)) (lf 8412670172895966150788) (lf 17248788689)) (node (node (lf 46731190542357) (lf 3424567) (lf 46731190542357) (lf 46731190542357)) (node (lf 91277957943850287122169894) (lf 117659824472116) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1053955576194228418) (lf 57731273498665)) (node (node (lf 101715631349897) (lf 3342687) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015777091751) (lf 15705358438) (lf 105015777091751) (lf 105015777091751)) (lf 1744981) (lf 9298240007367613317292)) (node (node (lf 14966595743) (lf 139269) (lf 14966595743) (lf 14966595743)) (lf 4228309039) (lf 12765570287955625000986) (lf 140754200363192))) (node (node (node (lf 1679533) (lf 3473689) (lf 1679533) (lf 1679533)) (node (lf 1342097980676988962) (lf 14228267092) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 118211393167559) (lf 1876069)) (node (node (lf 7822122132367603810436) (lf 3359043) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288703017) (lf 131953610063926) (lf 3288703017) (lf 3288703017)) (lf 15906480331) (lf 66527500509225)) (node (node (lf 87421711769747) (lf 3195245) (lf 87421711769747) (lf 87421711769747)) (lf 136351858458776) (lf 118761551593620) (lf 1080995317913796814)) (node (node (lf 1335331) (lf 14227767301) (lf 1335331) (lf 1335331)) (lf 860289795624386718) (lf 68725718556701) (lf 208915598639164)))) (node (node (node (node (lf 1597603) (lf 141304157634800) (lf 1597603) (lf 1597603)) (node (lf 55528894308389) (lf 1187975) (lf 55528894308389) (lf 55528894308389)) (lf 13624729795) (lf 52232909938767)) (node (node (lf 927837191354318982) (lf 3309863) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094042157) (lf 102264782405656) (lf 4094042157) (lf 4094042157)) (lf 12101532530700077023240) (lf 129757741613220)) (node (node (lf 118208171548823) (lf 3342667) (lf 118208171548823) (lf 118208171548823)) (node (lf 33538661834789) (lf 136352864600136) (lf 33538661834789) (lf 33538661834789)) (lf 16040730831) (lf 68727060930661)) (node (node (lf 6241624093) (lf 3252619) (lf 6241624093) (lf 6241624093)) (lf 33539064504349) (lf 14564384981) (lf 141303419363537))) (node (node (node (lf 1122439) (lf 3178761) (lf 1122439) (lf 1122439)) (node (lf 56627600613411) (lf 14362402902) (lf 56627600613411) (lf 56627600613411)) (lf 117111478853827) (lf 14967087321)) (node (node (lf 5570256915) (lf 3244337) (lf 5570256915) (lf 5570256915)) (node (lf 8707709976289488486564) (lf 14362001448) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8560262142083443769480) (lf 128108608413863)) (node (node (lf 10330320810210796666888) (lf 3539287) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 103366241058964) (lf 138552827412566) (lf 103366241058964) (lf 103366241058964)) (lf 16174948557) (lf 130307900350637)) (node (node (lf 4228128799) (lf 3539325) (lf 4228128799) (lf 4228128799)) (lf 139100906021021) (lf 16711885001) (lf 203416228479026))) (node (node (node (lf 368669) (lf 3490067) (lf 368669) (lf 368669)) (node (lf 1035927981531652230) (lf 10201735192) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 56629748359235) (lf 1153043565163249872)) (node (node (lf 83418980732527781374738436) (lf 3359035) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040468655) (lf 15704948788) (lf 16040468655) (lf 16040468655)) (lf 5167996997) (lf 66527500755017)) (node (node (lf 7969822186296669536392) (lf 3391845) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 104465954168998) (lf 16108044400) (lf 104465954168998) (lf 104465954168998)) (lf 51132995510293) (lf 7584211023)) (node (node (lf 12819095703) (lf 10200743941) (lf 12819095703) (lf 12819095703)) (lf 516127) (lf 14832853195) (lf 1153058409375531192))) (node (node (node (lf 647185) (lf 3195163) (lf 647185) (lf 647185)) (node (lf 129204361732267) (lf 14630920282) (lf 129204361732267) (lf 129204361732267)) (lf 127007486173379) (lf 55531981545509)) (node (node (lf 30238247673875) (lf 3178821) (lf 30238247673875) (lf 30238247673875)) (node (lf 91882494582086001678942224) (lf 116560715481146) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14832738501) (lf 136905372803303)) (node (node (lf 120407060603027) (lf 3162479) (lf 120407060603027) (lf 120407060603027)) (lf 11584834534455804051498) (lf 52232641470535) (lf 1076488969238724782)) (node (node (lf 6644080675) (lf 14630469637) (lf 6644080675) (lf 6644080675)) (lf 4094042145) (lf 14832853205) (lf 17249050845))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xca2638c9fb0b5227ec07e8d3713ee33dc63889289a770dac3ed4c71907a27046384d3793f603f45e785990c3a116c69b89f3103a283c0158025101e270441e890f093a1bd44f14d3986d6279a69bc61d005600a423d8a07101e270441e895d103220743218a17141e15c42268a030cd61c7c3464d359a163092699c74300f134c64d6826f115720ec4554d2f8e661ec2696c7631015321e4ec89d104ae321a695c9a71149321e643809e9a5300a401380251142231c13583f90659349e68f87f69a4b312c5ea4c25805600a46124d23889a1a62690c80f0c42282c3f389fe99df1d1c6774d1f96f2232a60ecc1d13dd34765bc892c9a371d6c68cc66b0d65345e33586b69a2b280c38f868e9a2716d4688ccb913ed343e335875b0da21ad2659cbe9047232ca686c02b005200943ea86cf0e161c0c38489e3141e281c50182fd0cd609cc3458d0b99e2228a684c47b0d85341e0148027004a051c1968cfb10e53416173809e974b2e944e04d038dfe1f52680c36b0fb133fe67d88ec99fb14344054cfb936e232266accd5101533e636f87c899ef2fbc4ff8cf58c5e165a679c91119e326dc4af4cef8e9201e2676cb8d114133ae0a38ce99356339e4ac8878980f203c4f98c07139533965b8875b1871338e66987c499c31c2c3ea4cdf9912203c503861d19bb11ec2cd4cdb889215c266cc8d3138623aa66bc8351349335661b8b7090fb26bc43e4cd3934a269c4774cd18dfe281c12289e287eb078c1fa4ccf901e145c4064ccd811605d4429887f936221fa665c6cf005200941228273140e0bf437f8a0e99931c7c3688bd2998f32fc4634cc58f8e30dc4074cc38ebe202a660c9a10c4232fe41e89c1101d32f641988a3192532c63678cb0996b00a401383ab065a231c4648cb5119532de40e8a0f0052009465b8cb913ee16d43ed86cf13c609bc17e8cbb914e100c41b88f0997300ac0138caa996f24a4495892d196b20f44198835138223b44dc880d08061e1c3fa4cb3805600a4013802506d61f643eb85b50d9e27dc2a28565125620cc4518cb184de278a657c9a912de1ad2656c44f00f132ae2a2856499530dac1b04ca787361fda652c8cd04de328e41b88a699431efc46389c31325327e22185708e9b1d3403c4c9d8902167264dc7c919331fdc64bc9a3192b26dc4da4c9384d6278a648c5a30fb5323e2d187d8991b00a4012836b0fb61f643678c8904de322e5e189c097df00ac0138bee99132074406875b141d321e31b8596990b168c3ea4c838df61f6a640c5ad0fa931fe014802706120ca41a68b8d118d31f630e859698f7278c3708c7698f31d644064c778052009463acc0304dd308661088a68c7718ec2ce4c6393ae273c3e389a1107a2704407880d0a2e318a639c59f18e3165c637c61d101d31a663488d298db1d643624c6b8b3e165a634c83d18cf26843e34c6590a6318e3b2808a91a320ec4684c618b522f8a62fcc59125531761948c5b919231664198c5793461f1a62acc370f8d314e61c87c698a31f244d189b711920ca2627c839126131364198911093a116c2cc4c4b8aca31264b1898f125d311e4988c4592b2233a621c911188326dc4954c3f976a233261ec7410d3530ee22d859c9873203461bc9a1186b270c4e04c338e3e280a618cbd7134130be3458c2d97821f22615c9a51853269c4c5482f905e05d2613c4630d653096335868a98472454610c98f1351307e41188ad04ed30763f28a168007275c00189cf0116093c42a889d933e227260dc39506fd30661bf88df907a237a60bc83d13421f2260ac5850a2a202a609c30b182300a4013832897db11ec5f64c039806229a607c44d0981303624e8c0b980a22a2604c6fb0fa9301e24e8c059072245a601c837180326a43e44bff907a27044064bfd8b721f525fdc46b0b0a145c3594bf98b0a2fde40a8bf59272269c4e3490b933e242a5f9c08b104e214a5f8c45b0d91209e41388af04ed2fbe2a3856497db16842cc4beb8f922efe5df88c897c300ac0128be09167151c4fb482f910620bc459827697d30dac1b14be78b522f9637f8be3903a1f525f0c49d0a1212825efc47b0e061b225eec98111652f6e18583a106492f66184824506521adc4638bd7938625a25eac4350d152f4e335868897a31c943938064979f168c2cb4bcd861227044e3883d106a231c47588d7064e101409b834e97971a7434d85010e8a01e25e4c69d0d3614042284bc78a520bac04f4bc592d22f0e4e188a09783257c5dfc9b713452ef6086810b17012eee46c896f931e25ba5dcc2130d3d2ede2178686976b20dc4b14bb3820e0d3a5d8c4350ac12ebe122834c975b2e9449a4bab906623241934ba9906624ac2b14ba781a6158a5d2c83d12512e8e118869e974320f449a8584972700341108b92973f16bc2cc4b9d80ca07b442389b111152e6e4298b9980ca209c4234b979046034c410c82100192e560068b9380ca20844d7884497230d345c7c9a1171b270c4694b8b8dca1a225c4c3e110192e1e38f8b8587561fd25c1c47b0b292e06123824916ff003404588251362214a5bec85301152dee3f98b79906a26e25bbc1210b312dd637287c496e703c42bb4b718db21f0a5b7cadd0db22b825b6cb290db22cb25b5cb6b16a62d6c3688b6496d72dac5a686d916a12dae36986e516b1) (ReplayFast.packedGroup 6 0x260a5cfc121173d20461ea8810923726bc48d43c9883a13cc22b43c7879201cc1e34d6d89fa13e434c4d6b8ee2094c3624d21890634826b4c4ff08a1359e2408d650d8616743b8876f0252027a6b2c01f09021b0c364877104b1358e2d48b349ac316fc2d48b129abf1b8c36e86d716a2150458b4d5d89fe115a6aacd551aba2aec3748b169abb1bd43738ac29ab71dc43da4d559aaa2d426acc6cf006200cc4fa86ef0d3a28126abc047028d355658e86ef1591354e6a88b190dde2b126a8c6d50dae2aea6a7c5c10ccd353623c86c29a9716942cc4d4981de18442bd4d47889a35162dd8b729a8711ec2cc4d418f6e0b7c3d64d3f93461f0a69ec9c71a6b335c3e14915931e245261ccc390f8534a631a84770b3534863b786c29a2b0d9c1e7880e9a271c7434c4d11883615c2686c2390d99341e327816099fb183c67bc44d0af5337e164840899a331044d14ccb8f8a20e44d54cbd87b6203265bc2390d8932d6226857699670dbc3ec4cb186de1f5a649c23906c531fe3f98bff986a26ca4afc5b10fb523263ad8bfe8003284c63f800313be00044f38c9313f620d4014802706da27ac4f183090652232446788331072228c498895f0faa16f46884c938006277c2d887d90006277c2d8800113ce00a4013836d13d6278c1848329119220cc45187d512bf00a401286cf12bd31fe509800113ce03f463f8819103a285c5078d3d196932364db88a298ff00044f3800313be00a4013836d0f9e27ac4f183090652231c41e89c107b631fc4068239048a1d643628a0699131874643c3db101d31ee0148025048a1b8c1374c7797ea1612631c9a71271317635b8bc504dd31365d6858493af270c49a40018002000c4ef88a786de20d62e187d8800300044eb86cf01fa00a40128835103a283c4f182fd04e62284453883d13e627043818c89140d275e00189df12c70dbc2e187da92bf332c13748698052009436e8112906b0f3c1ed8ca913d5044e17e8272800327ec00189df06de16c43ec87db01fa00044e7896313d6044c6548be910d20f3c11c8823111220d2452cbd712b920d6367800300b2275c014802513c609bc45188a5106620d44af88ef183a283c17e8409037a07b260ec6cf0dfe1c1448bc917140d258e1ed86cf0006277c2d880fd13b2274401480250046278c4b18a0f05fa09cc45088a5107a20d44e088ef19be102402881e702c1258e3678029004a334437f870504de281c69a8a02922f3094501483784721ae224cc4650d65000e0018a1309321f1c4d18833125632e44fb89a1107a270408389eb026a03f441b89d913a2008c1b3823913c6013c63b86f30dee1bb43678a0f13e6280c2d98541181d20de1e78d20905700a4013830918b9126624c80031426245c4f589fb01fa00ac01380250002273c3e389a1134626a44d5883d106620dc41c89c11256245443c814703ce06f408a886d105621546268a0718c627dc2b48cf717de17a42d389ff13e618bc60e44998006284c48b89eb13f603f402e89d70056009c0128001139e1f1c4d089a3135226ac41e8833106e20e44e0892b122a21e40a381bd022a21a443688231056248c42a8c4d140e318c4fb8cf70b4e191c4f9859d08b6126463989630a6d31ce2858cfc98c731cc2cf83cf0b2e0d9c31a8c86989b318c1e78367047231ea4a7c9af129d30762ce866508b614bc24c49638056009422d847b183a27ca48bc003020603f450989fb0056009c3e389a1134620f441988d3138224ac48b859f13ee15945f787bd12c53076378849c92c7275c4e783db101a203c1a685170c5a0b4c42dc9571063022c418885a922f284c3e389a3106624ac4d0883d138227ec1ed8cf718e627da1fdc3a10701000e07e83fb020e27ac0828c4d000600a401385b513ee32cc4f38cb9126220e4467832d07560e5460e400393d6000c0f38d0113ce00ac0148027004a1f5468686cf13e6278c4b18273114622a44198839119224ac48b832d09420eac2978a170cd217a4307856913ed258e3678029004e0ffc17e832d141e233437f8705106e281c50189631849229e0158025114222a441e88391382245c40785830939000e0128027028e21dc41b8915114e00ac01487d51a1a1b3c4f989e317c21274137827305e211940014c4d93d600a40128819103a285c5078c4d1926279c6548be906d632341e782390b6a27dc65b8cb907fe32f44954c938052009c01283ab065a32d446483cf07fa20cc45183670472324a646c81d141e206450b802b005200946548be906d61f6c1e782390d9e278c1378c8d1146281c41986fb12be3452626c819142e009c012814710e621dc41988371256229c65889e71a263132658c3ab1a0d31c61e78360989b00a40128be906d608e465887da87f727ec2d483fa980f1ef42b243fb81fa27ec63883fb13ee34344f987d50d9e33dc0158025189a24aa1fdc029004e00945e785990c3a1f6469f883710ee23340a38c0707f60f6c1968d289a7f1f54367859908b600ac0128915093a34344f94c0788b6301a69cc41b090d301e3ea86cf005600946868c069a5334e44f54c7181fa31c469487d11a7b0f3c1ed836113d534a663881c9079e27ec07e89d70002273c1ed83dd13d60454654886d06ce279c415823913c62154694808b107a141463e89c11a5a321c5034d378612)) (q (ReplayFast.packedGroup 6 0x39f618583249cf71584624868a9cf30bf43ca4b7b8d0e25865bd89609c8302c4055845b08ca390273bc733151534be05880af0ed234ba73ac71f086a1fcc68e8560925b269c4964e73934e258243ac9a710e9399673289c89ce30bf42044dfd8cd61b5c6fe4e6f9372244e4d389129cdb16845c14e6b8fd629ba734c9b91bce0d3a733c9a7138e203246ec8f511b939964b786b2904719ac38f88229cbf105c72dc7e7151538c610f83289c4711942c286b31c3b25bc49d4e15816202ac50f8091097e130421f848a982f305c4b44939986e202a43ccd3d101d105e6ef8dd30162105c056866710f229fc2f48e1d1c2a24e45494e159506207470a8a8f14f61b9c3688e309273387436780b1082e29fc54b8879150602ac2f486eb1c721b4c5398a8f150e12fc22d847b14f618842a68e230fe624e44dc4e4982b6297a711c0b1015e1c7472487b09c2b2a5c541881d151e1c7c3108e150fe538766e980b1082e02b43338a9710f22a0c2f48e1d15262074547871f0fe626d44db88ed1c1e29bc1ea839b1c43100c17e8a629c3b2a5c2f487c5134626dc4da8e1c91af20cc6534879882e377c033806b0c362a5c72f8dd30bd2235c5498e21150e396c43c8e2314cd21e62f48dd310f1396e36786df1cb521e67108a87152602c40568667143e02442ca859701fa207c43c84870e0e303a43cc41b08e615dc53980cb01e21b7c52f87c51356256443c8143008e298a731c3931931388654980b1015a199c54b85950b2e11ec2408a731c42299c73186f9103d388662c8e20934b269c4d287c69cc72a5c54980b1015e023c03489dd143e207c53186f70f8a268c4d289b7134e26d44e38ca70fe61fdc537871d07261fa43d8869b0eb208b4406802105160f3c063839091af02c40568667103a235c5e74e11879e0d7a46bca8f11ae38424e0c6fb0d89235e07e83d5194e26e44d989a71386235c4e0880d0eb21d6c54386fb0d8a1f6c11c835b06a629aa72fca7f14f6188470a8e5e9cc31fa45374e5f9bbe2a5c72ec5e91c3924e64d389390b09396e5398c0f816202ac6074e5988b616124c6c98f1319395e3788e558f8633442b04e518dfa348a622c7071a45105e033806b082e29ec2cf8e50926324c462283269ca70f54406441780ce01ac20b8a930b6a39466ef861a9c9f1cec5454e4d8eb611945e8cc7710152ef60838dc107b6375c1a7493586961ae2495c7bb069921561a78bbd0699214e42a808a882f29fc3108416908f11942c44833992e1f0a20bca7f0a9a194c50d80a113b217a43e389a3134a26844db89a7138624ac4da8943138e24d42ea85d71016203c2c2858705aa14540e484170116214c4d88847123a393453b860f152e20cc3f987f7151e06445e84e4d8ac2137c2634e4b8df21a62724c7691515391e20b84c69c8b1d643d94e439bd20d3a720c4b914e538fe2a68dc09a4f349c1924c8d991a26d271ec71d0d3538ee1d087f69c53084c6d84c5998b226d25e1c7bf04de2f0c4c9483d8eb6202a419c0b1015e38a436787c51342268c41e8833138226d440587f30eb21c743d94e29816202bc7144e3996ea1c7c6c04da18cd6368271bc78b1c6b2704719c9c3130d38c65438df514e538be07881629c5b2ffc3fb4e2b8f8e2a4a714c7b70f6a1c743ac8e278fe638965ff880a9c3f36043e24dd39ba62a5c30e85e91c3d388e3e289a3106626d4710c7f71c1e0e845374e1f9c26270441e89b31c3b1fdc54587e9073629ba70dc6f10f8938663ad8cd49c2f34f44054e15936620f44e08e13901e0f54708ca6f1c1f1fa45454e0d815a02ac0908e0b86da05826e9c60f1ba5382618483249c0f032c7004e0586ea0cf26a5c1211a95380e1b980f106e9380621185769bff087c5e94dfd843e1a2a6fdc5b1196537e6130878c9bef1c743434df5816202ac6f9c47b0e0616b425f4df181b20ca26f7c2450d6937b61ed8c871bd70d346f4c9c71bcf269c46b4de5938e378e4d3896c9bc3087c1928c3f17a9374e54587e11ba5377e3f08a8a9bbb03646edcc5f0ac537663f28a6e9ba7374c03580670c5e186a6ebc93d12b2236a6eac937136e26525d6c54508ca10d42c28bad0ac1374e048808d0bba18f26e8c3930fed20e619488cf107224c46db4c4d989a36da6e7c21f06593736023821f0225372e1ed83529b9309146e3c2fd04e137164eb89a09b871bdc3e44dc1820e161a665cccb127936fe4948107107a24d42c34db99b720c9a6dec2fd0f1936ee2a285609b73275c4634db78a8a158a6dacc2d0d1136ce12a86cc91e70954364483b907623ca5bccb7912c136c61b583389b5f1b4c3e14dad88661a1a6d5c42908ba12726d4c54f1041369e0838da587a20d3a6d1c6bd06cd368612286b69b3f15242a58b949b3b1bfc40b87d691a7234c4e188709b37032c19e4d999436276405080cf01ae2e52614cc2910e9365e3ac86c29b2b16242488142904b26c44124b9b9736022a6c9c45b0b11364608385889b1f0c241a74d8d81aa0c9a655c0d91955362e1ca84049b1308e435a4d8786160e541924845908a01926c2c61d0cc9360e34185649b032dec4d24d7f8a8a35f606c85629af71bac411c4350d0d208641188209af311942c24d778f8603644d58c4f0ac535d61d587f69ae703641934d71886a1a1c62485609adf022c3b3885912aa) (ReplayFast.packedGroup 6 0xf44122834d134f3364201499f843a2f4a4cec6d71d11266e3688d1a80432844010499993fa26624cbc9f9132d26564f68994932728644c9498f942a263a4c0ca0d130125de4fa897692b727a44ad495993c225624aaca0912a925265028948928f27944a3494393e2250a4a0ca011281027e4ee809e927b277449e492193b6248201fc02d007d00d64e9803491d3008c4744051805a0142027c02d009d012e051804a8093028c024404d81460132025c0370095012601b8048809b00dc026409f93aa027a00cc019013d005e00b809e802b005404f402194a600824ccca3f0041265e51d8020932b28bc010499394b600824c7ca5700412606527802092ef28dc010495b945600824acca230041255652580209293291c0104947944e00824a1ca33004125065218020927b287c0104921943a008204ac0950041024e0498020808b011401040438086008201fc03f004100d601a802091d327440104097812e0082020c041004101964748064911f23a4447408b92aa022a425c981109520b64c0882c801b26040064675933e19d2414c99f105122564cf889490db267c4364865933e2192421c99f108524764d8897691fb26c44a448fb93622472457c9b1115d224e4d8889290c726c443148ad935e22b244cc9af113122de4d388b68183269c06048f9936e2652430c9b710c123de4db894291c326dc47048879386221a42ec9c310b923d64e18940855323d415441cf91ea073a0d0c8f50341215e47a885691cb23d4472487b91ea21ea42fc95910bd213e4ac884e918b25644a348c392b224f2277c98f09dd10664c7841885af263c16b47bf933a1efa45cc99b0f7d22de4cb87be910f264c3df488593321efa33ac95b0ce913be49084ee883323ec20c486191f2106242fc8fd0831217647b84188637230c18d4859918a0c6a16bc8b905ad0aa645b82a8839f221c0e741a1910a0682060c85d0181215e43080c0909f217c060408b90b2022a425c85701150196427806490932124032482d90960192006c82d001920a6414800c9e271b64771c6e1159137863778de0914b19ac4524d718daa35c26b3c0191acd359600c8d64970300ec5c04ea5808a3a92411c6db104530c63358c309bff1b5c6ff41118072044217fc0a705fd07b605281ec81bf009c06f42278052089a111c029044508960148224822b00e408a410f8072043a126c03b0499092e01d824a849f00ec127446d807a11b2238c03d08e111be01e846e887700ac21d4439805610e221ec02b087914d60548534809700940254049804a012229bc0a90a6d0136012804c81bb009c06e4e0d8b623832697c6f91a5d34e60228d389ad300cc6b44d5d80663572245c045091512160228484891301142444487808a121a22ac03308a9014601f80508a8702c42a140f5805e03d207bc02f01ed03e601780f8860702bc1814305815e0c12183c0af060d07d605681f4809f00fc0274bc7808a2f1a095c041025504b6020812c82630104098412f808204ba12fc04304bd096602182588267010409944518066114207dc02f01f508de018823684bb010c12e425b8086096a22bc03308ad114e019845288b300cc22c4233806208ca11ac031046908c601882309d0700bc7714d9389e63a0a1e4c03307911b2e1a9834f04721ef46c986ca9e23120c3664f0f9c6a2032786c7af0a3e1eda785c48f0f153c261e7880c936b26d43e34f0787ce20325f8c23917e13c1619288cb934e232a781c621164926d64da89a29e03153459147398e6e1ce403c4eff833a1fda428c85101153bf6158828a9d8b11947624efb893e1284207843c9df30ecc3fb4ef785aa0b4c1a64ef5833a0c9a426c06512aa2132779c6210a9a1612778c71d0d3d3bbe3d784fd0f693bb6184810706a2375c2c54eeb88b6165275fcebf0f152096412800c9207267c4814ee9858e0b141a64ee781960c9a772c7bd1b8124064d889009dc703140d280f89dc31d6422d86c29dbf38d43c64edd820e2a8a76dcbff0fe93b663f4828a936b26dc4da87f49daf17143ed4ed5848e19cc35a4ed38a7a1982768c4f70ea53b3e30e8e169d9b18742ca4ec59d8a1aca765c3930fe93b2638f87f49c671c7c76049699c6625a2763c54d16493b163dc85889d871fa45954ec18f1a3afe3fa8c9513113af622586989a671c743ca47518e8a34ca3a7c74f00ee1d42483c9af120d3aee344868f0cda10e24b6c9a712da1ad275cc6e91b793ade18883e107013ad612a836687e3077c0f18bce87df0fc404c83ee9d671b7c23287c31b8a162a758c3e91d5f18ac4074e379c6e2e22756c7bb1cca2032755c6b91ccf399c4b64ea985fa3a9e1ea84029d4b121428d85290f613a8e1c887e905ca0a2a750c6190c2e01e2309c6130c2a01e274fc07500ee0f1274ec1e307e530c636987c518621ada74dc33d067206c407b4e9987362c225e4cbc900661a726b8c66b1ae13a5e1888e9587a20d324cac9950f7d310e621849c99e733cc24e4d0580863412749c43516353a4601780330aed2ec62a38bb099c316b46704e8f856a0f12746c30b06122b9a745c5a30ae93a2610f8e851bfd3a1e3358b569a17342c1374851935e2142742cc3f06493a0e20e84d6914b1acc45286869bab1efc6ea85849d0300bc019857892ff26bc4bf4e7f8116043c42b898110dd))) (q (q (ReplayFast.packedGroup 6 0x4296425888ca147095c36650a181fa050a84fc25106bd42760d280c501e9426e47088eca1333f4c5a550978fc63cea84ac6e1048a1f145c78f2a9deb0c2c77a5047a08e0e12849c6fd1a114246337866d09da2e52666c30b064e0e041bf80d3038e333277ac39f1de9423e2768b98a11b20ec204508b88b6127a844c3950701421e10a8328a10b0e541934d8d86160e7c6c65083935225bc35c5081800a09da83fc3a30fea0a6c1bf507d87ca0f8c5be507b8e56267a83cc3111b4941de1bf8383063205d25c8c6e1048a2e443e25075992a329a839c311201541c653380150032005c4ad506f8fce2b7a796cf2d136541b64d189a111c230d41c085cd101d41ae5ff880e8387070c05d8174a0d31b3c34e5067839206fc0a250658cd61b5c3455063838a40da830c2cd04ed417e18583a11c761fd42768c191296064c0ce838120bb0c9c46588e2929717e4416894aa0b7316c1935059802e251a82bc017131d20ae41589eaa0ab1f1c52a4c1986163062829c1fb052e09da828c7e7158d413e5bc87f4a09b02d42a88586a097032c2ba504981963a2a823c21504ed41162d185bd1549410e01380250006050a820c7e715e940fe3f38b2a9fbf3f7c5be503d919e339c0a1503b889a15c281cc4470ae140de185839d064e20b405b888302e940d63f38b60a067316c1ce502d81a60caa7f3c30b074240c466789c7138a232c64a88e11fce0e7471d83810bea40b443e8844a0630c2c1d0884b10a2220c8188e3b0fea17d42fb884518330e7414d8c19118d40c618589b91366232c46f902d070140be2d88faea05b0c2c7f3832701a605d25d3c54b174d40ae4b78884a05318a42c347dd8b8a1c0c3ee50278cd6378260ac6291829409628a8584a04718a463b8d2ca04309dc1c2442b90a210ac5be501f886e2e6a80ecae10eb62b7280dc0d7028d40663808d08a02f035c067842b908a10ac412501588f61b32809c66f0cda2092808c39507aa0c2c46388cf19f6237c61a8c4f11da0e041bf880d101e101420181c7059e145c0c682f710a22df44188889108a21fc4ab81ed02ea18b406c85511b6e13a42b2500f8a92152c412500d841e0a22805c8d5138a0d3c4078c7d81fa31f2804c0db01a621144248821108608fc025826e9fe717147f950078b623da231cd00504aa167431c8fe29a8716bc6a1500584aa120c7f15003886a1592800c0a3014e09ca7ffc4350dde15843dc8bd49ffb0b24169826c882b105447c442b8a9210ac2b04f47869e3bdc7a381109ff7108c34f4ff99fda29ea7fbc4350d1d3fd62d68f549fe71c243ea4ff18e7628327f7c5c51ea93fb62a285869fd7041c54c4fe98a8a22da7f3c30b073e3f9606d83269fc7006400a80429fc3011c1384fa38d3a1a641058fa29fbf21fc4578277070a02dc0ba4fdd915e2df27edc7331fa93f6639f869e9faf011c2504fd58df21a6a7e9c7e716c53f4610f86ed17d639f27e7c21f0d1d3f365b3875b16b933361678ccc9f8f3f1c1c04b9f88f62e7a7e5c5eb1e713f263b486c29f8f23944e6439d86160e727e2c3290abb1ee42ae868a9f871d6c7294fc1922a21da7dfc5490a9620827dec6ef17a93eee3f08a4c9f73187407e8bce8aab15544144fb78e5e01944be4fb5950a29245cd4fb38dee2c5a703ccf119f61a2c70383289f6316947d7c1210b2d3eb62a988f89f57090c11f8b7e9f5316942b84f2f9e5e1f12134cd8704d2100a7d3c4231f4b1a7434c8fa3857608c27d0c7410f593e7e5658f8916c93e567ca85749f3b04841b0439d873a3e6e10d83249f3309cc13881f9049d3e5e17e87929f2b15c40658691064e0e4c4034ba1974226827c9c42304261a727c8c2591f1f007c1058bc89f1b2fd44054f8b907627327c4c2fd0805220643288809f0f14a42424f858fc22c6a7c1c7e116bd3e063f08b569eff1bec3614f7d8e0a1a6a7bdc44708413de65aa8f778fc22d3a7bac3e507c62e6a7b9cc5b13a93dc63f08b609edf2cfc7b6c7e116713dae2de8f6986da1f627b3cf6315c93d9607e83609ec71f8456f4f6182e22e527afcacd1ebb1f845634f5b89da21127acc7e115e93d5e2dc8f558e061f5253fca7f0032005400b89409ea70bf44d74f5191ba0d327a7c30b11f13cce79981729e9b0db43eb4f4b96623d263f08b2a9e8f21b44294f45847209c27a1c9c51e2d3d0668d8f3f91f2271279ecb4b1e771f845a24f39886e158279bc66b11f120e606c88389e6b0f5466389d49e6721fc5be4f318f8e3cbe4d08f2d986a3c5a4eac39513a93cae188834c9e53147429384be9e4f0f441cd84029e4b011c1394f2385ca0ba41084f2184a61b3278fc7010d853c76293852308413c6e02280410b313c5678a8b089e33149c2454e899d123c5e1ea880e9e2b346c57a4e89990e2b9a527ca4f16bd346e1f0880e94b700c4017833c94af07840964a538dd21bcc5a9405181560142527c71f169d292e5788a27159d291e553810715dd290e2bb81b30ae128fe0938360943b006c50e4a3b87421c7c5138d1f0fe928de03a81849467011402186cc936308344d84a2f8de61f12515ca9b06da2b3a513c21f17b5288e3688ac4943f2bc41b68aa8943b03ac50cc33d06760ae41194a018b72277638187da93ab0c2c10f832493a30f4420149c38b7226de38487da93630ab411849af8622) (ReplayFast.packedGroup 6 0x35cc7e38ab10c5616ac59e4bf387aa40cc7378a9114aa284c1d0830b1f3e189431388e5137226cc46588df186a2f6c1ce837f229608545f948e58c4e18941d0830b1c760e8c2e685f10be60e045cc88e516fa27348a54f9fa06639bc5488a5514260e841858b491f3e26e44d988cb20620c9c59780cb22bd3e7e8198e6f15222954509905f206223ac7cf4fc787420c2c7f390371f8e452a818c3a10616237c61a83812296333c0e39030a0431c7c3c54e6f87420c2c3798a2f134626a44d08c9519f623844c68c351c761fd41d190d1064a452c77a8725042a39bc1bf8381101a41b40e39037219e29f2737cef506160e848688809229a211482388ad0b9a4082212c8531522295450983a10b6616dc58f8ab10dea033485a88290e4a14cc21287f51cde3f5a819c3a116ca283c5468fd10f8e40cc4d18c9519f638ec3fa8ef509da433642690cca2d317c42f98f74a2b726cc47a85d4a25323944df51219816126a7efc09b0259209e4138f5e99fb15944d7cc4f117123262a28abc904f33f4185915b104e296454a8b6707aa0e5489448278616209c46485c30b6a16a43f189af16462a941ca90b319fe35ca464c8270fc623247eeccfb1f2b23b485948c9935e206418588c90c4a189c7ca8fdd22420f541ca89d521620c9c6b98a4515022cd447788eb01a62aa46f38c35200e20347a38af09fbb0c2c1ca8327019644fa7cac6270c4a0e7440c830b18120f541ca90b11cfa23b4475821511c230d41bf914b101a1d6c13b8a49150a3f72464d11f07aa42c460488eb11922d0a4d7c30b0c5618a43108a4114fa0f541ca90b111de23b447588cb11c230d473e8327073a0e048a58215031e3f7a413c30b14a2283c5468395104e170c2da85a9155e2cb459d8d730c424042413c39507aa2a34528830b0fc62d1c31286270c422cec4d788c719f6237c61a88ed06fe0e0440684030ba60b3c17b888716fa082441349af90321f541ca8a8d141e294418589d51cfa0c9c5a8821518123e545ac8b2d0a8e35cc0698aaf200e2bdc4d7824505e23cac5be88d5104a19c447c51679d1615dc3069165894e458e20d8452a2c345745be515f8bfe15d27e0cfc11fad400e06c900290b7216c316515da026221a8add15b225a2d9a8add12d1f053e563078f94a2b3311c2b2515790161d6c5ab4cfd99fa3d7a8aac9230a69449631b86351fc533f667e830b224944a689490b0a2a72ed44425151806e00ec522914f843e09ba8a6c0a9014e1e4a8a5c3e322931d84406474d8e961d328a3d001043e2a028a2c1ab0cd1450e2188496a2631cec01880330d3d374e6e99142a23700bc01989f90c1e15ea6e9c0ad0162374c3344cfd99fa2d9c898911a99fb33f4134c269225a2d92134c3d51e5e203c4e389cd119609a27f8c03100663fc434f5143815a02c433351418b6644fe3078574a27b00f401c8588a27720fc02551238b66448a89cc53500ca249a89bc5db0baa05c40b685eb172944ce2978668972f2e5c422512b886e1c847e751279f062d9a892d125224e44cc52a8a9107aa44aa4a9c84b16fa254c3168547173210c42f58560a26b16ac7d75133945e44c64d6912f907642ca893c30b16ca29445468b1d07aa0e5437b87c51346268467d9126a24b4494896c3d521623e2c407512596ca2c7437b8f2e99fb33f41ea9125145e3dc2895cf9f072a44a647788ed11d6232c893c8e1186a0e7473e90df8702437c1bf5125935a20ec85851238c1e40ea890c9d5164d447e4ea8b4099fb0c2c5b28a51151a0f541ca8cfd223e1f144d189a1135a33ec4708c3510760c9c1c0837f199e20342028195038e0b3c873511f96ca0f5488f4cfd96ca0e547e88b51061644843e289a319f60c9c6b980cb165a16cc67e512196ca447e3e389a3135a33ec134c83b04d144762d985ff20752e0e2d38b829f3f0e547cf511b96d228bc5b351198d661ee42c251178dfe1f6a88ac3a50fed0e8e1d191138e4e1fd26fccd0f0e3e37e45e9511191261bdc0238f2501fe127411384291049443e16482d304e1443615287f4a2170e8c3fa5109a0de2b62883c9850ecd20de22d8836a20b16bc7d75103848a3caa880c673047e1ad287fc57121fb107427984529d7724045cc821d1d7543ee2f48574a1f3119424b50f79086212287ad0cb092d43ce2a38560a1e3117486c50ef889a43b62d08570a1d716942ba50e9858e09c2304c6090ae9439e85281eca1cb082413b505d861617a42e68e8b0702032c82e50e391960c9a816c21f205a404a870c5c5136d411e42688b507420c2c82350df999e203410a81c7059e2fca860d0c10d85437664a88d4a0a3414456050db8d361a7c38484509a3f347c71d50639a3e0c9a823cbdb20c6411a732c76308c6399469650d98a9e1612863c7270e3e431c5cc50d7992a402a86ac7e71671434e17c87270f19434601380290655433e3b08277116a21343f38a88a19b25ec39650cb93ae243a864c7e716ad431e50186fb140d43163f38b5ea1871cac5cc50c188b642fe2a28584a173011c85c50bd8e06342285dc12306c127762e289dc9c1704842d88e0aa1733f5c24f842708e142de2d68b82a16b36341ce8b98a1670f54858c3951f1142be33588b6a15b16e481d50ab8a42135a854c7330d3130f637c8c3c9c63032c7184269872a09a2853c0470939)) (q (ReplayFast.packedGroup 6 0x269447751ed8d8647ae364877104b1391633582451e56235446c8cf1194624544b7868704e2128435a871d05de14bc72251e98cda19bc4105159886a2f5419487b922b137f60098011001e1bfc4aa8dfd128d479e4988568a3cb0bf413651e3848a09b28f0c6cf00260044007881d0042477e38f8b851372465c4a34e859d0a3f3a8eec75b1d81473e8e78020a3b71ee42b251d98cca1f3433051d785fa27428eac5b51d21474e45c91d1918636428e7c34512a936e62a280d91b7237028e6c621190d472e21a821f1cf5472616a8b9aa38f1adc0828faaa38b1c7c01051c381b6470621b842f172946fe38e871f0d3e28128dec59f0ae946ee39f873d00f146e6122867106a2042c41451b786de46d6078833aa36701d40398754a3630e4c19f4e1d8b12387435b51af848a041c23286e3008e364449d893f194621ec46e8271028a0ff41a951ad8e1613028d5c46908d62dfa8d4c3c1078601e28d3c8dd0f7d46962a280d9126215928d1c541097d468620d848aa33f1d643d74bab975623528cec39b1ea5466e3c58c2b0f89466617e86f30f25465e1d5821f231139a61ed83091cd22e128c6c6e90e3e0bf44e289c9192a26348c68794a32b3ae48c9ccf113113aee29a8ebb124946461d781eb0815463e1a7917507b221428c6c71f0fea0eb41d7839b0fe6462c27280890a0e1424286850b1296211475c854d10fa262c4c48c6311ee176c0b980bb0b19462e3fa87f3075e0eb42729138a31339cc4658689230f1eec192518583ae07d28c1c4350a8e454c343517d8cde0c3445b4f0b87560cb48b88b9384322e4a6fcc3b10e561fd2411c66f061a23e21a2c71f0cd61b443ad8df9101a0d14359896b1bc632544c587f507f21e321a2c75b1bf220348be83cf10161b44335871f007a208c2898f0b131626247398de319ae32545e98687184a343c3f987f5081e08e4274819f054645e48c1890908da15fc1a2518389d208e40fc8cd7079e240441284390a960d163e188b715220d1418f8a6914ca45fe1b5835ea2f300f48bc4f0b8eb637e44058513104600f4406917d039a1b44335871f229a1e2c42889231e161a1c5da89bb0fe6139429a4f0b8a26138c29a4df98eb61b44335871f138e27144e48e731bc632544c68bd30d0e30946878df90fe61fd48a682a303f213a40cf884d112e2e1411148238eb61b44335871f1046202c4e389c91ce6263478586869047119422d875b0da218748bf914d14f2262c7398cd7104629d43e18a912303168c2ca517f8eb61b4438f91810f1a45fc612895d176a30d44dd880d07f21fd28c0c03d0eb61b44335871f131626244c38e73192a30d45e98687184a1fcc3fa880d054610cc0cf917d22f32e648bc517f807a1d6c368866b0e3e1e2c3c68533091e1a1c4ae8bb5186a26ec40687f30fea45f48bc819f053e2e628bec75b0da21c7c16882c71a1e25a43c64c47874217b41938c470ac545ee0ec812aa2f3144c8bbc1cd16f945d61a782d106a145ce2a7845d0b1145c6066830f064d45be1d588cb1ce60cb419280d5019a1eec18686890d161ca43958429172932b62ba8577036a32b28b6c6ed0f8943b622490eca2d7005c00c8040a25f18946964ee18df23b8286fc23921a31da436250cf805e00cc2bd50b58fce364c2f350818b3241b62938d38a0bf1b843e2505d865230fc832505b8f4619a2823c44f1c9540f605480a3094229c281bc621166940ce2a385d6904f030c07a4209904e09a456483d504112396829837e8413289453083a10616082481988e5101d40ce4e28c951c7617b48284fdd8c422afa60cc0d920b52efe5df8326841328944f18a6107420c2c1048fdd138a23968a58ccf158e23944dc89b31196237c1bf8381038e022c45a905317b5239651289e314c2239460c420993c629841d0830b101e271c4e288cb192a238471d87f507460dfc1c087250e3e064c426894b112e173c45b8209044a0c925e8c75f08c22f42818c6e5158540b60ff822498331f9c5604a3b8a8a161c212cdc50f8d09a64138269084a30641ea8a3a9fcf40b45be4fdd87420c2c64a88e11c761fd41d188e507021c947e3c193129528ee51d8fe71f8e3f7481888eb216540c671d85f7074617d442688b5074217b418588df186a40c41bf914b21013f1e7ee8a3b1f8d3f761858fdd182128ee51d83a1150240cc54286fb216623bc47688cb192a2f6c3fa82131c7940ce36e875b1e1e45327e3cfc71fcf44bc4df4fc7874238ec82f862111ca28e482e8a3c9f3f03640a14c19884a0f545468a0f14a23e7c1d0830b1f8e0e841858e3b0fea17d42fb8c19109a2e644bd872d144e231c46f8c3506fe0e044068ccf038e0b3c5be4f9f951a29441d0830b1f3e3f1e4dc89b31196237c61a8bdb073a437a7cfcb2d151a283c1d08e3b20be188482e8b3a9cdf009c0128001182240f44ef4425a25a10925f9c71f0f2910961d0830b141e2a341ea880f138e271464a88e11c761fd483f8381032613b4426897b1196289c3964269904e09a48198bf3084a39bc1ea8a9114aa284c1d0830b0c42239459e89b90b56167c4658ab11ae62cba212ce6f07aa2a4452a8a1307420c2c7cf89b91366232c46f8c3520622f6c19383812296333c5978215038e10945be4f9f9cde0f545488a5514260e841858e3b20be17dc2fa9031118e) (ReplayFast.packedGroup 6 0x13b4807856097bf00cc01887050d3917460098011001e49ac4778cd70ba2263c0098011001e251c3e286ed20d228122e8d26b11da32544f6834d04720d3c07e898313d200bc0098011001e00c419e833f06de0e4c4a38959047a09140838a0913322f7c74889f51ab227e467a89410ba2264c89bc5ed0fed17462a380130022003c4c189e9005e00c419e894706de2564023833f072623b447b88e111de34ac49689db13a6008c1dd881924da27c46048021140a0bf41c0837f086a09cc14b88f90ac219b42e685d1226d49b640b8d02a4d727b41a6926b24ce2852935c7c113da0d3c07e898313d200bc0168031067a0cfc1c9840503ce056c1ba52698a8e17b42b15267930627a44f6802f002600440078031067e0e4c4a38403048a0bf45048be5142149963f58942a4c71194122875b1d553e6e1d38f9aa4530e9c192921d853a100a902ce91132d48062d28576a18f22541124fe78a261aca6cac8ed192a35d24c1c00f0022004c9148993075636544f08983133216ac4f6830913b6274c017802d07b63f9c1a780fd02b6079c20288ef11d6232c61a8327101a333c1f480b51e8d3f9e1d589db13a6008c46a8de7192a33ec47789c7170a35d41928fe5080a203c4068ccf054a13b40cc82c903822e6a7a8c7bf048a3d426c5c89d0499260e90280130022003c6ca89e11b16170c4a3920113f215144f6830907b648a44c99255101a333c7588fe713060d327f3c9db13a62df448e83ab004623546f38c9519f623e44778b850fee0c947f38fe50f0e0a942fa872c9307004c008800f1b2a27844a389ed048a282411c89db13a60f6c92a8ccf1d62022c4c18b7d101a1d641d58309005e00b490e815b03ce101447788ed119632547748767170a1b1439290c6a4ab0eac1ed8309138e2734927c8cb1bce20ec192834d04c23f92835c5ed0c4241ac6ba520580260044007894713da0c241eb82f104820d346f388ef24ae100a852c6211bd93f961d584029dd30ea47f24d8b9b2a27846c585c113ea48044fc80130022003c4c7854513da0c244ed89d307b61f1c4d189a1135a31045c689d710760d3c908810d24424814202840303da3ba4852520593da1f1c4d0800f0022004c4d18c9519f630d45c68c4107b626b441d921106120d3c086920524a9488631484610b0948164f683db0612276c4e98023075620345c28d75064a333c77b85f52409362e0098011001e263c6ca89e1005e00b43e389a1135a2e3441d92211b1648740ad4d8b93da004c008800f03ce493c1e88d8aa44327b43e389ad107626845c68d9513c200bc01680130022003c4c983ab243a056c0f383db080948764f6830901fa497a848c9db13a6008c6dd868f21221a2a900cd9513c216dc7484db983a604ca6cac9ed1b72003c0098011061236544c792011326488490e5251885e20a2900c00f002600444f68d95131e36e42f49251240149864ed89d324bb203c667885aa4030c240098011001e30649004db9802600440078d95131e36e44fc80d924ba25042a38ddaa4bb003c008801313da0c246ca898f1b7227e491087e3132548861d58c189b73004c008800f006600bc6dc89410bfe15e26dccdb9002600440078d95131e27b462a8c869b73004c008800f0c4226642cf8e909b2b27b418480130022003c92e89fd020e488440c922501b2495c6dc8931064e365430e85e9119e25dc67385bf0282079c331522193da49744fe81070612004c008800f13260eac91085b50b7e27e44fa8d9581b215148d28327118e233c4eb8ce71b29488600780110026264c1d589ed24ba27f41848033005e49842f49221126303644988d7ea4c30eac4f6925d13fa041c1848033005e15ec4fc80d9064e231c5c6925f87b60d3a92ec5a91d2227e406c89ed0612495c1938cfb24b70f6c805525986e21f6292bc0130022003c1d59255872a493c4c95253864e232c4dc8d74a4a30e54927c7e5128536fe2a38d7f0c4236fa8e7c0130022003c3858703239d49362d485969ddb09142328eeca2b3087c3779158a0c7418c3fa524b84b21b32834c033006241a2924c8ff107e012c06c843887d30fa41a792478396203a922c7291f9e490e27487f2a48302dc0b9523f8026004400787e9130148f61d89112a4770fa4081834ea4731f1c91bcdc50b1148d6019802d0a82169c26052338fca264a341c8b90f7e23e462788d11346159419486830f91239e41688e6a3ef00cc01686cf23ee356288dc00f002600444cb85b7223548c63078e80a45f188446d88c31b8148b64cb922b8b463a42914c7e11419489e0098011001e16a42e185bf13fa25644fa8435234948960098011001e265c2da911aa44717d43f94ccd999a252a910c577132d0b2e1658850a43f23741a851d1a3a2236a623c547188d48764cb921b8bd23a02623c0d9188d486644389a0995f09146578a2ea42f1d7c3148812a42b10240cb8402a427138c2728dbaa423483c2028199032a36da907c19f033636da906c7591025482e17a8ef70f192f463148bd0a4130e844da51bf806600c48df520784420e9c1925205854a2e6a901c3e71dee2032900ce81132d47fe1ed834ca3f732548fd87f28abf157c19451fd8ed240628fdcc4111f219ec2b051f98f8e263a8fbc541098147d623d8a08a3e71bb410f8db4a3e31ccc34f51ef880a)))) (q (q (q (ReplayFast.packedGroup 6 0x477c37489469e1701c450280130022003c78589770b7e473c3ef4f0ba3c227e4008800f0026296c4ad83ab00e228144ed89d3004610d43ec92270b8616a43de895913fa03642b28929125e24cc49689d7122a23444dc9221065a35d45c28b871bf21a042fa85f700ca3c2c493845d0a6e125a8efc071140a004c008800f23bd486e4e4880aa3c3486c9188011001e004c52d895b0aae01c450292250b6a264c8f087da98e303f463852318b6a1f6290dc013001e0044918899300260044007898f0f8e268c64a8011001e004c52d895b243635d293cc3df173549de310880ea4e71f9c4a051f788560d8c36680fd08b6120c4fe91bf8a8a1622898c33d13d141a60df81c1101d3d6e09085ab19e9260e0fa86668e6b0b9c12d40718022003c0098735142a3d6c4ad80330062260c4a38269128601c434f4ff185fa0eac7604f5b885600bc018836b06793bc617e8dab88061fd46afcc9511d901c603780710fd21f943a949ed8fd2250a39ac03300623bc40098011001e41a43e289a3192a1cd44c091310fea264a39ac0130022003c01780310e69260e8df8a0c8e6b0e4c19f895b07561cd2162c2d1058922fe10181f906490b1616284028e6b3fc44c9442b93ca004c00780110e6a25544c189e9005e00c42158a05067e0e4c8fb89ed1b56263c4ed89d3004641a43e589a9134226b44b78b8d1076100c20282f705e209141a687bb06a61adc35a81bd24f249dc28a819909da2e6a39ac42b140a357c50880330062174637c869c8abb375c2c4442ba3ee004c008800f1b56263c2e887c7135a20ec93984050aba25dc94189fd13422e3494084030e6a0a844eb89a31882251c45f82f113f249ec21585c113c110ae2a291f713da276c4e98023020e07a46e083530b12144c11e88511eb610aa941c5a70ba14a068fb89ed0026004400785d1062a0d3c07f810b13c216bc4cc527b802600440078dab131e17443e389ad1076268c62091f72422169c4cc5275862a152c47c47358026003c008855d12ee47dc4f68dab131e17443e389ad107649cc20182ef1abe284493b8239128e0914504870113021da44da86c7132612a439a87b0917f36ac2e8898313d200bc01885bb1c0915768fb80130022003c6d5898f0f8e26b441d92730806268c6788d5f0dd649ec93b82c524ea1574219868f0d0e07e4130866b049a0bfc44e88bea4eb004c008800f1b56263c93991f70f8e26b441d840305ee27922aed1f7002600440078dab131e1f1c4d6883b24e6100c93d9277058a1bac20289a319e2357c4ed80230aba06645cc88bd24ea0bfc4fc82611fed49de4f680130022003c6d5898f0f8e26845c691f7130627a47958943136a49da93dc0130022003c6d5898f0dd647dc4f687c7135a20ec9398405080626845c689a9122a268c678898313b6274c01182a124f606642768849108a22549408353069a06f43dd8315062620a4214868b0446099c17884a1093a1424428528193b649ec276802323ee004c008800f1b56263c3e389ad107649cc20182a1080a06645cc8925117a1bac4d489151abe0b1493a82ff13f2099421a927f894249f624e85090a6d49ee8fb80130022003c6d5898f0f8e26b441d927308060a8437589a9122a49e42ae843309ce128413289e48abb004c008800f0aba49d44cb527993da004c008800f1b56263c3e389a1171a268c64a91f7130627a479589430fee49de9378992a4eb00bc018898313d20cf46d585d10b6e0dd22aec0130022003c6d5898f0dd647dc4f687c7135a20ec939840513422e344d18c4119e2276c4e98023086a15a42b081950f7a152c2a4855d10920d340fc8828a4e7260c8d8c9e9005e00c48d85271816a2e52933c4271729476e21a91db1af5357e0098011001e36ac4c791f70f8e26b441d92710726357a8f8c0fd04720d4a8dfc033006247c26d5c013001e00442e88dab0b5226626d5d1bf13da0f6c009800f0022260c4f4802f00620cf41b78959128e17443e987d113b6274c0198023020e18a431585b50b7e27e44fa8d59008e1a74502843517be0d4c1a7823d04820c5442988291b56432c8b951bf93da004c0078011130627a40178031067a0dbc4ac85d1190e271c63185a90b6a27f44fc8d85820e3fb25efc04711aa236446d8c41122a339c4618dbb1fae05147f685e90a5e079c6c246cb9bce318c36545d1801e0044009898313d227b42e88311128649bc4c9802f00620cfc1c98bdf0042499c8df87f4a4cf27b41ed89bf1076357e20182fd13c92f7e4c189e9005e00c419f839313da0f6c007801100261744188894324de264c18983150f76276c4e9802324e61fdc4dc89b3137e378c66b8c3510761f1c667880d101e10142018a15059218740e081e7103a340c5ef926716fa199c4a38955104a357c2a086b708be27d2939c98313d227b4007801100261744188894324de264c2f490cf13f217b44a08013001e00444f6831124c949c64c189e9005e00c419f526f805e00c4936c3bb067d481608383528ba317448fbc3db13d917464c189e9005e004c008800f0062174446a88d91bce23746788c4112de23bc4d687c7142a0cf419f836f0726251c4ac840508060bc417e82f703d207ac5089267103a47dc681895517be2814335920524d7276c4e980230d6e1ad428a8b7d173210dc8328687042e) (ReplayFast.packedGroup 6 0x27f40388a050026004400789470dae276c4e980230282051406b80cf203e102413682d5042e46aa80fc071140a276c4e9802305ee0bc4133901f2121430e916880313fa15140388a050026004400789470dae19ac6d789a912de26844eb8bfb135a20ec4d58ce71946268c6208cf1048608fc91f8fed218607a40e6814504ca1022861c243047e48fc2a28071140a1b5c4ed89d300462df48d588fd019e36dc2b29227028210dc13181eb0bfa430c5e9523f93b6274c0119248a45b200c4fe854500e228140098011001e251c36b866b1b5e26a44b789a113ae2fec4d18cf11356276c4e980230b1230c4082810104863eac5be842f10be23ec34384e10991489e0388a050a8a159421786d70cd6276c4e980230286051c082810103d63eac1378271043a0bc49354f198026003c0088959100627f44a3809f00e228144ad837701b23a9c48891cf12ee16fc78c51cf8dae11948d8c435214d3c660098011001e251c4ad895901b23a9c4c48911013e0ddc40189fd00e2281436b86a32362008417e848b0a5e260e3ad8792891701b4019802d0026130425c87cf09163c6404d8982a36300cc01690f9235944c62a091ac9d0317fc74050099d4e296e275842f2012296c8e7501199e22f52753c071140a087c6788cfb1bfe41941968329054e0ea4941480390061fac40185c9085615f40388a05002600440078947013e27c475389e906d60da44c789591b5e26844d68c35107626741ea8e53080a1d940f492609d4f27c40388a050dae275467d89a30f96285491589f90b92276c4e980232021200e91f89f1100626761ca91b09007004c008800f128e250491f89f1133a01c4502866b013e10ac91689e906d6200c4c782a11b5e26b441d8ea69007004c008800f128e250491f913113e226740388a050dae1a8c04f842b13b6274c019802d00460dac1b4898f12b236bc4d189a9135626b46788c41122a20ec8328217100627e42a385651caa035c06784ed1732211441091f712ee169c913845b097212f42a0870ea44f01c4502866b13b6274c618885f048609842628b7d07a6100a8fbc04723ed200e037806d006600bc0188802a26327c44ce8071140a19ac04f842b002600440078685245a27a41b59287131e0c5c11f8daf134626a447c8ca30a8e44c4913522d80e228140098011001e27541858fd1118e221c50a854724594a1e4f8842b00e22814335809f00de01b4019802f00260044007803106d60da44c789591b5e26844d69287132e200e2bc833f10060f2a943c071140a276c4e980230a8e10dc2178887063220a442485ef02da06860f580d7034126760388a050dae004c008800f013e10ac4ce89e906d6263c6d789a1186a276c4e98f2f0c4a189c729876513022df49438336933b0e54185899ca4af036492b832ca5130ebc2f987f6a50f01c45028daf1346325467886d70cd6276c01189b5133e1a1c3f983af09d22e62942c3ab24654a0e0388a0513b6008c2759281885e296c422527b8c4e203a913c997244e25da924c105020246aa91ac3b301aa0cb2918c6291a59489e2d08e90a44b17b472a51f58a9a489a8f0c21f22b21eec5ea51318dd630c4248826e9e1714bc6fec2ef0f613736214866d0d15296e4e98023061e0c34410409f805e00c404f89f51e1644c219bc7e11325027e0098011001e37344c78dfd066e00844a38071140a1b943e589a9131a25bc52d845b013e266c8fa899894b700cc01684bb0a5e46643ac875b0d86282204fd1e113f215140098011001e37344c78337004201c450286e50f9626a44b789a113ae10ac22d899b0b12282407e847906c2027c52d4337866e296e4f88011001e004c52d895b072a37344c78071140a3f444f243379bfa00bc0098011001e00c4912833712b648c44cc8f0b246a25da04fc42b07da0fac04f4f0b802600440078dcd131e47844fc8071140a1bac3e589a319e2310467d8f0aa4634894008800f002600c4017833712b637344c78071140a47844fc87c7134633c46208cfb246227d43758f0b9e162792918d1e113f2004c008800f1b9a263c3e389a113ae15146fe842b2492116c2c4923101fa28241b0836304ae11e41f6809ea49300cc0168541097548c60388a05085616246188c9381fa324a87cc071140a14bc2a089f5086a43e2912c7e52449489e3108586a44b00bc018806f00da0cf41e651df98e614da6fec02f006244c40098011001e37344c786cf0f9626a465189a319f6310467891e113f237f450891df13c947de22f849ca3bf1b3c0388a0513b6274c00980110046003c10f8f0b12ee1c044aa8dff20ca10dc21791cf061e0c34410882920120cb41d383a9109140260388a05085e10dc10f89db13a6008c06c924920120a8413951cf80e2281410f89db13a6008c1948f9b01b24022785c071140a087c4ed89d3004610d45ea8fff1f9e1ee43dd866f0cda13b42b28ee91f362e5a6fec0130022003c6e6898f0d9e1f2c4d089d71352328c4d18cfb00e228148f089f908561e044a3870f043e0bf44ea826d1302250c11c835f07da0fac04f877323ed37360388a0523c227e40098011001e296c4ad8f0b132620643ec87d70b8616fc2d486cf12b227d44fe80d9086a15142b2892f176a328c6fe80211b9a2792785c011001e004c52d895b00e22814785881d0042)) (q (ReplayFast.packedGroup 6 0xc4c41450058cfa461a686c3e117120d343ac8d0c9fc703ac079818692b3297c00b8019002a25627aac30906993c6e0ef812c9e3306c407a4ea79d420d341a78245020e2aaa750cb3722062c0274dc4b31ad13a4617d8b9a9d03103c86c400f801e46a26acc00f2249347e007916a8e9b003c3a64cef801e46ea656c00f1959334600790049897003c7f14639801e18e204ac00f0129024e00780928083003c0204097801e025a021c00f00852f2e0078f1a808b003c0224a33801e28ca5d1c00f1d411d4600787508c27003c3094739801e1ce25c9c00f1d3528460078cee941b003c5e54a09801e2e8a03cc00f00f12816280845293eb188440549f189e613524f6c1a7030927a63ac86cc93cb0ab414449d3801e274a4f0c4351ca9276e285917693a71d643ad8a3312a9267e119833e933b15145de498f8c560f7c40947fd87561ff24adc437085e2e4a245c66b066e027c215848a8953150438084ba813f2f4c4cf809e89173eac5be826d05422e62215c2431ffa1ad219bc21d013f085c5ca407184320c34194406d8e162852017c5bf1ea9008e6688564802703645fd40119a3e2f6a007ca0d001e004c0088071140a10ac04f802313c20da44ad8947043e0db44c786ed0f96268c67d8d8713d9008e04f842b004627a403681e9005e49bc4f8899d00260044007836b131e01c450289470dda1f2c4d6883b134230d424589db13a60f54667880d08060b2441882fd220d01be3108f2e80db027c215802313d200bc93789f1133a004c008800f06d6263c0388a05128e1bb43e589ad10760f542024033924a00c6023927d1fad00be0098011001e008c4f4898100de01b40178031067e1fa41e5402d8e560eb43fa4023941a003c00980110046265c09a8337063a122c504809f005a00cc4dc8b848067027c2458a09063a00b40098011001e335c8fc8071140a004c008800f128e465c6ac85b91d2100b60388a0500260044007871d0e3e28444c08769085601bc009837724561bfc7e486c504ae0c0c3d88ea509523a42011c0d900e2281418e81350916282404f8033005a004c008800f004627e4466898d1946251c1bb89f517f625dc2df8703098214bc2a08e810041008e06c8071140a004c008800f13ca087c011893311a2275419692851285008e2458a0901b2279404f831d026a0ddc4fa80230ac92fee3778435189647824fac071140a087c0098011001e1ef42a28329133223345fd8bb522b227d2011c071140a027c18e813506ee004c008800f086a25dc2df80d900e228144f2821f0916282404f831d026a0ddc009800f002210d44bb8703004626244518033005a13042978e810a822842740c071140a087c2458a0905fa1ba43c9826d196f1d6465b4bfb8e0600cc016847b0b5a12f252dc819142b16fc3ea402380e228144ed8023188233ec194832d0f7a0ea42b28437250127e61d382210659200e2a686211af1122e04f8071140a004c008800f13f22504245899723aa263c6d789a3192a200c4ad8377223616dc4c990cf13fb17a46ba4803802600440078033005e00c419f8579072617a430787f71325122e0388a050026004400789470dae027c21588030916259c5da88d113521f2c50a836b06da256c4ac821f24ad200e0388a050dae027c21580130022003c4518ca313521f2c50a836b06da256c4ac80d91d4d122e0388a05100627f42a680130022003c4a386d70cd6027c21589db13a6008c52d89590916087c10e821713d20dac4c78daf134626a44d089ab135a3104470896f13ae339c41d8bfb1d023c6461886b508d240246db92690bde17ac4c98b99108a49bc5be882113e20b54167899d06320dfa804c071140a1b5c4ed89d30046033c8d582f105aa09c409e84089e3301c45028217043a276c4e980230486098c5be8851244e035c80b85eb1731122e009800f0022296c4ac8071140a200c4fe854d128e1b5c33586a3013e10ac4ed89d3004641945ea842f12ee3c6450a836b0b7e256c24580d90a5e15047538021126e25ac4c482fd17f63a0413687931f561ac408085889e3301c450280130022003c4a39065085e10dc36b866b14b6256440189fd0a9a276c4e980231b5e268c4d489a1188225bc4eb8bfb1d02402435a92491e323ff46db8b7d0bde2e62804c80313fa01c45028daf1342275c740854d0026004400789470dae19ac4d4896f17f6276c4e980231f5604048fa4e81820a3a020e7c16f07a6073a78cc0cf01ae09bc1368139203e3a063118fec94b701c450280130022003c4a386d70cd6027c215836d06d2263c4ad8daf23e6087c4d1906517aa33ec80449f980e228140098011001e251c36b866b013e10ac74089f91e320db41b4898f12b636bc8f9821f134626a46788cfb1d4e328c8328bd514b53c6640189fd0a8a01c450285c90026004400789470dae19ac04f842b12b23c641b5898f1b5e268c4d489a119e23104651891512de275c5fd922d21861ad43ac9091020a04043b2923f042e2f4c137826d0e3a04e417782fd203e36dc50885f721f21ecc40d8992a12301c450280130022003c4a386d7013e10ac78c836b131e36bc4d48ca30b9225648619249100627f4335896f0d6a48b42a289a113ae2fec4d6883b1356339c4d18c4119e23fb4315909103d61d94935524985ee087413650919006) (ReplayFast.packedGroup 6 0x1ee403586cf15061f0c4d08c351cbe303c21289a319e229cc62089a9194624544eb80af14ee203c40582d5039233ec047808d012229ac09c90711a22143424b84230ae638c45314d11943602844ec8b7d104a0864345842300e2032c2b9493d80d61b3c54187c3134230d472f8c0f084a268c539893913ae203c40582d5039233ec50d80a1011e02344ec8091244216145be885308ba24f4535813920e2208c5318829043e02d41878328927b286c4ec810b068e457209cc06b0d9e2a0c3e189a1186a397c6078425134629cc49c8c411352328c48a89d7015e29dc40783cf1356339c07e836706c208e41b48a6314be4a14023827101960ff40a340af81fa02b40558545086a48842b08565019606740ad8a5f020e041409c8a6b0942139450d80a113b2203c40583cf05aa0d9c5be823917324924531406b884a29cc41e8a8712721f1c4d08c3513ae26a448a8ca3134631042be809100d62a0c72f86eb181e02bc53b880b0eb21b0c6888484815f03f450d80ad015602844ec8545086a16142b0856508b61174065819d209a056c52f813909421394364823914c60cdc137406b884a20f454387c7134230d44eb806b181e202c3ac80af207215f404884850d8502be8608a7680d701ac54b89390f8e268461a89a3192a310450d80b1015e02844ec85e90fe61fdc38e82a7127a203c40581c90eb20b543d88a8f0ebe39043928b7d14ee483c5cc493d80d62a5c49c87c71342268c64a85e90fe61c7420b89d70b0617fc53b8e150c13108c34c406b9c9e109441e8a87127203f43e389a91946268c67d8c41011e023404886990d36108c109806b20e224f453b860901960ca41858dd8927b02b405585450aca032c06c8e4880d71a6c1098699084603f453980ad015601ac1168a630dee24f453b84510a8a159420d80cb02b6297c023826f04721b2249ec447127a03ac304c5750c12105a49cc93914ee10945398d150f861bdc5314e5d82c6058406181329a2b15144d089d70b0e397c6074d138846344c3f949399c82345441e8a87181e39742c5845b0f8e365c49c4e5d884a29cc41e8a87118626ac3e186eb0de22a0c5478d2f151539062ff84169a2b1b3c047808d01221f0c4d089d723ea12e672d8a7e884b20f45438a1b016202ac4ec848d084a2a0c72f8c0f1c821b3c38087c314c62a3c4d189a119e2275c68a858b0b0e24e422d87b90aa2153c3af84b908de108c484868b042e209268ac83d084a390436787c31342275c61a89a319f6310467880fd150e1c045478a630d9e397c6078a83143602c405680ab0142023c04689d90122446452f815b01963454535810d021639742118e810972116c2c28545101629dc3b0875f01e22df4838807110493976065808f011a024472e856514ee03c494590709a2b02ac056815b0196058453186cf0162023c04680911a2a0da425c907108464a2e10f8e6aa23303f45438e5f181e2a0c05880ab020e04140808a6b1a2a446425c4d158d7e345288cc701151e2a2c36784231016286c05089d90ec21d7c5be90130d0e1c7c3f08a969cbb286c05089d90f72153c405868b0ec21d7c10b8b7e9c83109472f8c0f1506286c05880af015602844ec84bf0982116c21187c7134626846788c3513ae16142c587b90aa2153c405880f0eb20b540e48a630dda1a1c345871d042e1ec44128a8f0ebe2df2607c0b1015a18743304425907a2a1c05880ab0dfa303c25f84c114ee116c21184251c2b151405880ad0b0a187433085e918bf317c2b0483d8afa02c4055928d25164a3c4d489a112de30d44eb8e5d1c8229cc70a8a770a8a161422d84bf0e0e20f45474e4193ae30d450d80a113b211946bc858b22321ee42a8854f0ec6203c35b81c91f56298a70ac6a30afa3854383844d151e39043ad9118a51f15f494687c2a51715f494687c325162682946c6a3016202ac04886cf0dbe4a0c539528b97ae30d4046808f0122188453f80ad0c3a02c433085ff14ee15143018a970bd218a43158a1b014227643e18e551346108c6208c951c82158c3f987f7033613ac1538b9916fa1d9435c928785a2203272eca831cba374a942ce5f0ae94a0607885749cd71a2c3dd83289cbb1b4c3e187c125022a5c73589a3192a3972735c9a1186a15f405880ad011a0244330861d0c7a203c1ea8e6aa50712fc8d084c0a50326a44b780b10156206c547899b08b6119453984bf0d4619dc40d870ea4fb0e6c573526f939a49ae41d8402a4c30d8c39a8360a4af06cc6b4801d01ed426e1e8831113a2426c1bf5227867a0ce40d89226a47f0ce4916c3b7077201e2915c33d06721a6c34e81b10a02489e15e8078a2930b1c8a451f98fe61fdc39283a51089471e5eb89d7223216142c587630f72153c2a891c6a2332f5c4eb9118a3ab0dbc02751bb8cfa1cb28d4c2eb07ee026c3bd4c2b98561e328bbc5a30ae1155628181b500f1154e2a98554a2d7179c3f581d1034606128acc76f0c6a14b2892c2db0f61446e47b85d52066203c28881c5016e063c16a884b10a62df44418829202605cc18b88f89e67176c2ea81c503263cca881c8070af21a5c19f50f99ce6232c86cd1870d15433e2a085b30cbd36b63948daca18729ac00b801500322652848c5ff2379407e4068ccf20d20b245be4e95961e3a5457d5017805600a43475009a4ea))) (q (q (ReplayFast.packedGroup 6 0x3565318e2a81570eb450d80a11346268464a8c35182a1fd4428872b0e4e0f745418a8b151e20346978765150d023e1028a63152633146ef8a97026a02844ec8889108a07b41d687c7136a26b4150883b081501a62fa84310ac1019e5318a931bbe2a5c1028557016202b4055808f011a01a4033809100d629ec72f8e410cc229fc30e85ed0a8e03547068c87101e29ac1e783d502420da4537815b079a3a0c07c839100363b62706ca6318aa2a4a06ac0ad015603540b14a63840a02c4056808d0122397c2e1866114c60f6c1ea8a6b14de38349454cc587be298c5498e911989298e05682050b8602ac6ef8a970aae397c05886610c3a298c1b7816101fa203c4e389c518c63fe464a8e611515298e047808d012241c4949836d14d6298c92a8c86a52702b4055806702c6058406180f8a5230db43ed4e61815a397c05882050b8619846ef8a97011e0234048862f14fe17b46538e609d230814047808d012218ac3138a7b1cbe29fc2d58e4085eb0bd4748528f8e4e0bec3c6528d8df61f5a11dd1fb08750816102823b016202b472f86650afa02440468e5b0c794a2e3f5863ca50b03641d58309175639c2783c7611e0d12e61d68727136908ee6ef8a97011a023c048823b0bda12e2924c0d906594576082862b0b0d409639387f5053e1e32709c517204930564eb8c351829366650d80a107ba0f7c5be4a67845a0cfa3e6c3dd084b1d94406423b811a023c048823b0971105e37a8113808e044a11dc0ad0b92105c05882050afa0244046863d0cc218846ef8a970a8a08ec5418425152616fc40e8a731cea2a3a212ca1b014227648ae423b9bbe081405685c9082e02c42be8091011a18f433086210a8a155c11d8a930b8e207c3e387071346310454585610e66182211dc2050a8a377c54b87cd2392384a102ca5f1bbe2a5c05880ad011e02340488a7b1cbe081454985a90476198440e861d0c5e2a3c53f85ed0a8e109454185470bda446453392490d9e1c2437d8a73150e298c3ad880b138e27244968de3131a49a42b0910121a610c42138d98a4931f6c1b58a6b190e47264e389c5125a32546898560a23317b406c8d751beb347493444259bbe2a5c11d881d151e10945438df51cea29ca102c205150629ec6ef8a9714360284047808d13b2024488c861d0c5e29fc2f6854722bb1f1c6ed89a31342310461a8561101610bc88d51199cbe29ec6ef8a97016202b4047808d012219842d38a730dd610d43e589a31882396c53f90c18bda43ca102ca5f1cbe29ec6ef8a97143602c405680a1011e02344ec8091040a169c330861d0c5e29fc2f685470f8e376c4d189a101ae310464a88f7186a158489b87f320661754405880f09be4302102c20514e539de0328956840b297c046808f012239dc25c8ddf152e151c2f687c71bb6268c4d489a1188232546518561226e1fcc2118431084e0a9c34c869f1b321b3c1098a63008e09bc1028203110d430615381c50a22472273bc71d1cbe29ec6ef8a97016202b4047808d012239dc332862f14fe17b46c0cd810f8d39de8608e77151d24e649c89a2a1831e043e08ddf103d421e1cd87f49dff0eb42014e818a16145c3c54e7187b62eca727c2fd0815392644481ec9c8302c405686610c5e01ac53d4e158dd610d46174dd9867a030c5c94c07983203646034d118542100a607c1e908092dee67d8c9507663bfc196493d8e3e2dea49ccc95107b17b43f946758a8a388a301cd5f0809109640c8345152d08ee2d48dd2821f10d42f68e7a8213153479f927681ab032c6ed40af875626d2035c42514e601ac36787cb1356230c057860321e102be03586cf127203f441e8a87015e298c3e589a113522454651893d0df22a3c2128a73143602b405580a1011e02344ec80910212032c05a815b14be041402386030272043c44e8dd9105241c411d80d501b221447cc8a7705f239042bd8845084614cc7eb410f884a29cc41e8a8700d602bc37c8a8f0d9e24e407e8a630f9626840848603027202ac05680cb02b6297c0238105016a26a46518a1b0142214c11d810e8c0701ac41e8a87015e1be4047808d01221f043108c0f14fe374c301881e821301ac36787cb1342268c6208d1100d61b3c49c883d150e02bc53187cb1352328c4d18cfb127a1be45478677084a29cc50d808f011a276404881091bb241c468a88290cea154405e88869bb3227453580fd143627646ec8a5f0202011c414823b05fa3e62084c42514e620f4543806b015e1be45478139186a1b3c49c80fd14c61f2c4d48ca3134633ec49e8a6b14360284084810f1a2a299c6ec8a5f020a011c429823b85e608ec1384dd9815a02ac1b481609a2b0c3484341099436028408488530ec20f74409410f94362764412886b084a29cc41e8a8700d602bc37c8a8f027230d449e8a630d9e24e450d80a10f9626a44d68ca31076043c082804710a61d84179881305a209c2087c10f039206f4738493d907a2a1c03580af0df22a3c53186cf127210945398a1b01422764086810b0f96268461a8b8d13ae160468a90f1027224f45bf4d1580d61b3c3e589a3188224e407e80ab015a041c52f815b0196344660785e91c8236dc53b493d87ce1d844094581862608f48ff4139986a330a057c06b0d9e397c60787c3134230d46438939127a16042a785510f7a) (ReplayFast.packedGroup 6 0x27543358ca09f0f1b147c386c8a2d30e6c1ea8ca7210e101420185f10be634445cc901e94c7268c4d08c95186a452c53191690ebe1894405516987ca0e8c8b4885123f1298e4d08c352296268c64a83a3101e333c313885116fa298c8fc53318be62e6a997c7bb06fd08061e88200850f0a1c00b532d84aa1c52995c7a70cc50efe44681ec877b0efc1de80789c070ce4701833ea65311943108b14a64f11946ea4d6f901a333c6b74d11854e344290ec2a324394c969918ac30dc22d32991c6d30dda2b122aacb550dda2b32033c0670aa9475603391d4a44f019c913523f80ce48fa915c0672455003e033800e9ab3019c6ac474d80ce1d32677c06719dd32b60338cac99a3019c668463980ce18e200bc067002d005603380148033019c00c4ba380ce2e8a3a8c0670ea1184e03386128e73019c39c4d6780ce359a508c067142128360338a0c978f019c5e3407980ce01e2990c54524321f1a98fc7010ede11e4363531da4ee2d2a98dc66b0da61a1a98cca4d14a22914399871a8c0f019c305860700f14c5e0d691b4a62b0aec19f505780ce006482b53138a4e14ac6d95311904a2e641868f9aa61f019c5d18752a61b2f5c5c688570f760d4227dc6630cce13ec2a1420184021f12985c81d19c14c2662a9276a45b019c9164341857a0aec1a053079abe421a431c86311154166033801920b14aae03383630d924aac36253058b2e4c0e061812a9a17342c8325301848a1b5c335821f0d1625744b38b8d115623441a6826d07f20c9297fc2e904b143d687a8588a5fb15d42bc85b308a54bee033860d0c2201e297cc01b17d20dac0618a18a5ef204c6f28a76a5eb0f6c40952f380ce005c00a801912850a261718288a5e3019c226903b0d321a745218503057601e242bc2450dc61ada0b4c521083e1352068cb99104a03440b48856a5df007409652b583b24ad23d2c6630f4a19828acc4830a764562976c1ab03e94bae37c86c4a5d31bf436252e783561982972c6d315b94b8e16e87b088ef11dc2ca52e19132224296fc3ad05f6100a96ec5330866125a60fc895044d08064d6883b13422e344d188e1192a0e6c1888ca7210e0e8c795838106fe13b40c98845058a080460f52418bb217540e39240a5b70c043d94125824a024a96cc71d0a5e1eb254bca97009f019c027435587c20c441aa4117822e024a96bc7f317fe321a96ac34515c14b4e15583029887011c62152d19ca62ffc84352cf8b52165295fc435257d4b3612b86c4a597149c68252c9840e09da963c62b101e07242c652c59e5a421a961cc3511ea203c40585d505aa14446b752c188ca4afe36a88a4a57b1c2c2df84b6a5772b441888acea5732c1410f8ab89497292c55b52b796161c7c58252b5818e061268fc067002a347a959c66b0d661b5c3688ac8a563047c2cb52af93aa33fc8584bab97562eca956c067002e006400a8992897b12f425f84f908ad4aae0ef8bc6a5530ba462551118252165a625c0671895000e00191109a1b0c44686477980ce069403c47778eee02743bc51118072444275dc0a91d7540263dd9008a3c31bbc8f0433780520cda4adc02912b532be3708caea35700f48d54fab80763eaa623c30b188d3ed65038fb4a08f1d0c823512b8dd244aa953c6f71e4941ee36b907a93b702a44ed50e58b3e44fa14dc29b21c94036170900c811b148404649e5841a27928bdc0c722f525560338017002a00644aa52a59cea2ba26a6cd4d2547019c00a8019002e28ca682c0671a09312e00b8c4aa54321ec499529f98b235d294ec36d21c14a6e1f98366a533006c1168b92a52f0eac7045295988236ea949c325065a0c3c06f528b819a0ca290fc20b0d914686090836906c5465e00d80f4994b011c6528df0a22f2e4c6ec801b24c1418e1d090629ff30e6c8eb4f3187421fd2787c3db1ea90a7e151829f04d93b6690f89729d2332545c24e638a8a39d2473c20d04650ed647383b49cc303c419f4e5f8756465c72dc9b90fe9390600d80f89c57101420582c705fd388600d820b1725383e18483509c1b19bc0fc86889bbf1d9440682d114ed374e73187c29b330c245d94d2f803a03d266fce2d1019331644d824e977316f488b4a97a35a468425f4a9399f60cb2547c4371ca92a2e15082a708152a1e14f82fe94f721040254a778cd61ad2537c20b04652766391884481630f6c33586d7048a399c35a40ad9e1e3ae2050c24512d9023620f848680d71c745dc4067811a2a4c6ef8a971c1e29bc1cd806714ee02844ec83d5015a01ac53d40ad80ce29dc7078a6f011a2a4c72f80b1015a167c330861d1e61297e0cc8404811b383c537808d07aa02b472f80b100ce29dc2da86610c3a20745478ddf152e0e6c40789cd10763882035c06b0b6e47bc4da87c714be07ac4d189a1135a325461a883b194e49dc20184ed0542252a541cc55101529ce1d58309064d29ae0ce894a94c717cc2f88b9881231c74765408d9cb6019c53b8dd30b3e02c40568e5f0cca0234048863c840b011c6e340d5901e07242c3408f8a8a3952033cddf152e081403385ab0b8229ec539854501aa268c64a8a1b188201a40474a1b875e02ae2fb87f6811f03544d6883b040a019c2d58a7b0a8a377c54b89a1182a30d46628135143602844ec808f015620b45cc8851111a36640f68cdf1019)) (q (ReplayFast.packedGroup 6 0x423c60989ee8e1b1fac3f1870ca5734ae45684cbf8b3e32fa9e3d41f0bcd229623288a4a16b006400a8bca997f165c2ca8d1f08fb049c23e80448e1b32fc85a9157079e108c36783f307de027417582e7278e1874a0e862f28421c342da86cd277a4fec2ba8be9250203ac096470d813a508421186cf16c61b349de870d27d612cc21f857501d60252a10c4a72831507e9dd8574a83b42d41f993c70c3a0b7417583ef079e108c367941b283a1bfc40e8d0127ad507685a83f327ba4f1aa0dc6450c8e1eca85ac09b21694f1e04e8d93278e179aa0cc41b0909505e74585bd0fa60d8ca04c0c702594f1e65f8099277615d425982e705d6455c1e784230d9e16d42cf9409282e106c9e35417813a12149e3c6cd16c24f1c3e1540981324eec2ba85b50966502420d86cd0e25502604c93bb012a4bf40bf807728065022a09ce99282950461e382be997f1fac65f941103b60fcaa08ccbf07923a742f353f788ca4d024c0c01513014f7630e83cf0d9e4ed29ddc0c527ed32fe9ee941107de4ff417382eb0d9a4ef43f1940707920f3c21186cf277612cca09861d101e271464a8b6327d6505465f83931c51505652787f4a827179c32f86610f9e45ac0638362a7771b3c21187e327fa0b9c17586cd277a02641e483cf146e4eec2f35411a7ba0bac16e9407281f20743d953dda7fa0b9c17586cd27ba5036367842327a72d843e289a319e24f4aa05cb0f15ca27545664a3788aa116400e8a36a80f12c427c8458a7bb1f8c04c83c922ae0f3ca03807500ee500ca0493dd0bcd50260c280c5133d501e1e4845708b2007425984b127ba50168b58660a7bb1b3c9ee540380ea01dc1e553fd894e106c22a51578fd6455a9fdcb6327d7293c40789c7138a39cc64a86870fea4f261d58adaa2af4fac85a801705c634148ab869504213bb65ac8ac9163a2bdc5578eed1675163e2c78484a16b078c0ed90b4a2af1f9c8ab809905ce0b8c9fe84b30422006c9f58d9327f6500c21193c8a7f74fec2f353fda8064fac6c98099003e006c211845300ea06142f393c927f9500e1759403094e3c82a01d3eb1b260bac04c801f0036114c03a81850bce3c843178484a2af1fac8ab5401850a08429edca4f16c54f161a28b5ea2af4fac8ab869527fa1f9c6c95157a7d65004253801f0846115c1e493ff00ea4ff400d81850bce1f9c8ab4cbfa77a0f3c65f51578c3a005c17582130d9e3c849de93c50e162d7c5a7868b22ae25729e2c0171e424ef410986cf27894f2610983cf0d9e18749ed4cbfa79232fc4ae5401803e1154228869509e64ff69fe93ff83c6076c2f353fd802e34141718210a7f74fdc2ba53f9960a2c1c1a28b0aa7ef06940c25313813a026c00d87e704aa0844989828d00e606142f385210a4a36ca9fac30b07f54fce5628b0721622b729f8c339067e0da497653ef80461f0a9f6cb2d0a8a2cea9f5c7eb27d3027404d83f2a7cf151459c53e59602151457f53e3803e006c2f3818500ea11449f0c4b3094e16529efd3bd277718745b18a4f27754f7630e93b4a7b74f649de8e7327914f664e3880ea7af203c4e393d59ce64f4e5a793d1a77a4f3e3458adf279b087c56353c799ae2d8c9e38029151229349e5d08f15bd4f263458b4ea78f4ef49e2cb4f185e2d829e1cb5516ba2b3457d8ae526030c2498053c188ca2c6a9dfcb5908ca2c729dece87169d4eee40793b9938e4ede73993a8a2af30d48ab53b5901e4ece4e393b199ae4eb29d7c68f169d4eb63e18b60a7570c245c853a98d0e2d3a257c4af274f13e422853a589ca252a9d1c5ff0b6615048af93a1a5da19829cfcb5d0bda2d0a45cc4650a8a125c60288b8a73b01440b14c178da6305c53b539b89f213fc33453999b7615842a38b32a72f13e42a14d4f8a82353a9cac5b3270d4e4e18c8886a7231694940538f81e248027b0c16d1ec14e361738258a71704641bb538980ca25f439853878dfa4bc29c2c35d0d994e0e8948380a703168497844778b4211da9bfc8c11c5503d62bb8a4301e94df632386430ae14dee97d857526a203d29bcc6eb0f954dde2408044a6eb0eac202537380a2056a9b8d2a90d914dbe24086cca6db19a431a8542a14342841b3536b85ba1eca7bdcf7b0d2a37629b4d21d05ee09ca80dc1eb20354d9e68f8362a6cb1dd43b98d1e8f6b1dbc3b88d1e856f1ed43d682b706054d8e44a8848a4d749ac4df536183d22e6a9afc2fd1d814d762408483002a01124ccc019002a005c4cc535b84ae33442ce53598de62b129abd35703664bec07b5357a6a203dc9aac079089e15c29a8c07503564d429a9c3cb00ea06b40da93518a8619829a7cb9301ee01cc1194ce9808e1f2c674814298eb011c63a534d8d8a095c6a6534b8a361212752c3031d494d262db92fb0ae94d1e116833ca68b325c6535343845e489c34f53418a8a37528a1d213228548de2a292370f854cfe2f685d88f431ea43d082bea67b08e412291a115e14b861d582c508060c949148261049a4b84112527187b61ab43389270a11f0eac47789b9138e3f942028b851aea0a8480f8199211d4cee6588cb30b8a1c4299cc40319fe0c9299bc36d009d461633491850cbd49c61d58309101a271c4e289cd1196379c64a883b069a0d3c6ba8b8524520c9c45f819d09da49c299ac2af05194cce12b835e9943) (ReplayFast.packedGroup 6 0x1b3c2f392b516c20d9c3cd54999aba1c5c253870f0d9e1b34a4e861d0c6618c4a4c92a2a93b1c5c9e9c81f27a5526e30e86330c624ffca4cc25728f5525e5198f21280a18cc3188016a92b179c30e947a851f1f9c147549387b62b9aa48c63327a5523e1d08384a91b16640618bcaa9170f845c8538b86ce0d7c9c58040a913379472952bba7760cfa746ce8d2575521e1b0835f0082094468f428f8fc60a3aa42c3e115d54ece9d9880aa907095c1b3428f851e4ed636793b4a9032684a3fcc3528fb51ac40753b58c3a51ac9da4f15934230d478a547ba81a4ed26dccb0f07c22bea50ec163143a36e40af5479a0f22bd2a06caf507c22c229e9c4b30962197a3d4d46f15e91e6e3e189a1186a2e3457a8d0d16110a3e1fb946708461b3ca0694790966129c25887010cc2197c3cd87a927a6097622b83c900ee179c8b5852d03a2006c00a825d051e0bb2a3cd4670d9e43f422984550bce13e4a01816528ea15b42db947786ea0ceca3b89a3275951de5848b6311c233ec525839b1d6d51d62f3866103a24f1aa39c59f19e95036367842328e612cc25887010cc250349e9d3a327a551961ea8b04a74715d4075928122d651949d1540da8e61c0422b83c900ea179c95a81d106c207d41b4940ca8e743f422985e700ea13e495a83670e263ad435f86bd04ae010c2968183002951c69de868715ea510c3f8946f9d6e2c22a36c3d5161d51ae1ea8b08a8d3087c57254678bfe3572a26cb0f15f60f44a26536ba6d62d82a32c09b1b250fde3f583f6a8bb18c429654578e0a1c2c229544785c60b7415f544196562ce40478b60a87f1f0ca08c9a9122a2b1c58d8fd715594dae8b68ac6a3cf2cfc5728afb1b322aca894c1df1a3d0fde3f383f69d3715ac74d458f873644a471d43f78b1e17741fb51a98c0a01e261ccb310a8a2cfa1fbd43f0d2a163c2f484232822007420d8441088e1f8c9b583f70df630e4967943128aa50bc6dd892d1372517261cc5e928be0fbc1b59463222e0cf41c9902f0196511c4dc892d16564f9c2b343f78fc61a5421186cf28821c542f484230d9e479c2ce81df187246a41fb94459a0a1b3261cc4230bd2479c61c9430a3cf304ca2b942f0412023c56a4c39879e108c7ad859d06ba27a461c8b0d15c60e848f354418bd2517c1f7946328823d6c2ce835917255106a208dd1137224b466b9444a8c70cfc19c836901ed4daea08858f0fc650fc223841b08461b3c38285e928c61944329946126d616740ef83f2a3cf2cbc5868ab115c6036418591e6a8c71654a30cb61106720cca2b8ca71662023c59f545f836606d419f54118b1e17fca0843f781360fdaa2ecadf1c762c22a2dc34f28b32c040838a9ea82350fc34a858f09fe35a474d90db09621c1c3f19410a8af2bfc9f28e54a8230fbc27f9411036601e440f866703aa4bb41f982e705c60b7415f83c701c6084404a541189fe1814a088078a8ab2bfc1048ad4a823207c33381d503ea0fcca2982e305ba5042a29c369067950fe3f3943ea8a3077ca27c1db0192024a894d12906fd51365878afb16ba2da484a8acca897329c58254498b2a12cc27f84590ad616529b5c2eb26d550fe2c785ff287d511e3fb8b6287ef02741fb49818032005c4c0543da7b650f2a1fc7e3287d51163e18b2f1b762cf2a1fc4230b1e13fc22c85e90d9e51143858703287d51162f48b630d9e2d843e289a3192a510e74c87f6a87f2d8c9ed93bd287d51065988b3f011e2da2a1fc7f3276e26e2a1ecc950fe62d8a2c7c7e70b1d50ee916833ea8732bdc564925515c150de42887251089163e3f5858ea5c322fc970543596ae50ce3ad8b5ea85b1f0ca13c9a9122a506e58d8ac716ae2ce4a138aac87f72d843e289a311c22b7c7468b0907f62d8a9ffc77b25454f76279841d08a111f62cb847d0b29455e583875b16153a863e18c13961a0824571470d95da3a8455f458f8fc6304c9ff83f3013a455c16e82e305ce0bac386869527ba111c226844f012a4fcc2ba858f0d9a506c2da8714a7e703ac07483c7057e01e29eecc130c3a4ffc1f982e707de1c341e793dd0e0a1bec384862f285a4fcaa18cb0f04122b929f9cb2b101e50bc4e389cd0a8a2d7c631883b0b0a2b7c9f9846504122bf2a17cb0104122b5aa16cbe901fa50a6a148b2aa8572cec9df858ca853203c4e38c631fda2ce29eed3dd1825509e23290a6a82f37641b14c13a7fe0fcc04e8d9322ae0b7417182e707de1c3434a83cf08461b3c2e485e70fc64eec60985750aae111c226844f282e0254063817f06c601e414982bf078e0da45b08b6307261f2c4da89a3135226ac4d68c95122a339c41d8dd1207a13b4a128a5f1295509682189dea8474f945808ae715fa2c1c55c91af153d4ffe04d8d9327fd304e1f7870d0d2a455c1e783f3013a0b9c6c985e702ca4eec609801d018e05fc1b1942321b61f4c3e784f90cbd508e34a86cf283a0cfc1b4940303ea1144a0fc4b309621982a0ecb610f8a268c66b88e115be42244f78a3114da423c587508986164222609c3f3013a364c2f393bb0d2a108c04a916b030a110422281a7067e304c382854323b1304e1f9809d16c24fec6098b62a7f7207c2a1866498270fcc17182eb0cee0f3c367878118254fae382931995be08245844c138f86268c4d48cd719f6245481e8adf2632))))) (q (q (q (q (ReplayFast.packedGroup 6 0x198286dc07706d645fc5379403067102363f190db0bfe02329d0c75b0d71427e72989c71bce51e2244c62f28e9023604690db02a21bec38287e70b6a1224702cb63161208241cd8ae110672b7455a8f53159d12260a8870521b6023434a844f0fce0f1c1fb857510661224a3981291c09122638286fb0eee1c2424493a0906703bc072836d271601e4021909f041e20ca9d0c575089e1c24382909d0bc650442f3945d0c664bb433487cf06c2030ca4345e39b26178c7efc09b0a324e82046d0db02a21c2437d869507ee02347ef87e727d61c14384844f281250462a1809b0a3a4f1aa04c57501e64a0437d87050d2a46143e78b0906720e4c5af93f195ea2d5c7a98ac69fbf054434a90db0fce364c04d85230a323f7c9f5c56d0fa60cf27efc575250203cc0fa8660811b32a41b5833d0ada03c407587e7011a5314702812c811b1f9c2f1808d1b2616547ef50db82a21a5486d87e727e24faaa02c7cf06da46129f8c4f90e1235a434a93f0a7e74f9c59553f180ea500c147833f0672038c3e787d323094f8e5a68ac513aa2b72776ceed15c120ce18282be851f0cfc19c836f01ed05463f1828f1066054437e93e29067054414788330e0e4f8e2ff8d689e5b3cb465353d38fce2c22419c83320692ffe6538bff1ca520ce0a8828f10661c5274dcb0f16ba3f0c5b348339d3617a421186cf094e1134a3d8832a767091474b53ad8fee0e6c6ba8ad0a66b0e6c1d58ad082a31f8c0a852099f16394a0accf99008e07b20a8c28f0fce054437c815916c2060e5ab8b09158e522c57a4159851e054437c870703061f9c1fb81591c0a18bc228807527ba4f8c2f392b50b3a0d9c243809d04b5056614781510fce05645b086cf08461c1c37c85c9266a155c3e189a9122a40f44d18cfb192a282c5848b6316722d5c5638b1b15be0e7423292091c76125c27394bca7170d7c0a58366a66b2d84a1686398b6e4a021b2c1990815056614781510e0e114437c87e70d2a108c367815927ba1b3c5b087c5134230d41b2861d28f90d9636785e702ca50720acd40316c20ce43e18369284d05460c187e7051e0d940a8863902b13a86293848698471f0c6118fd69c0b18bc2cf93c71b2614842ca46398d2a1b3c5b0931927220dd43e589a1186a3a2430e833d0ada4c120acc1510c72114427c807527ba207c31785e70cbe16ac9e941518c721a543678151089e2d840ac84231d42381498c4ea18a5e150c28c93c70b6e50fa702c81f0cbe15b42db8e0482a3114427c8b61103e05640a8931882b318743e18c371d11054632f86650b8e05440ac833c8c732d8437e94350d9e531a1b2c1830fce0a3c1b28ea10c721c52989d2ed0cc518e634a83f70c72049c02093131b264ffc7918a330b2616449e393e28c73520c31c83669d431b3c37e8ea127c14cb6a1a8e169d431874a1a93b28f4f30d42f2d46b101914b6585820915c10fee30e85e6818f031c0204365851e0fdc34a87e703060d941fd844f0e2a14b42f286312626025ca5180c70bce527429086cd06b60cf498c45e5903e0fec38a86cf1b2650849ff854304ae4cb4366856d0b6e1d64a04812d0bce006c30e938b067e0e4c40589c7139a335c41d87cb161a2b2c7548b648a5b0a3c1fb86950fce060c1b283fb089e1c5421186cf1d6a520c18293ff052218c404b836727e61afc35e8575019216dc2f2852d0a5e50449d643fb88a2207ca01845109f201d49ee871507f64ad42f3863128424ffc12b86cd05ca0844a51833f27150feea4193ff0c62197c332836102b2171a1b2c1830fce0a3c34a83f70d9e12cc25886fd103e197c334861d0c6250d440589c719ae3a849f881ad230a514c0a4836901c60d9402182511895060e14794910df21f9c04d8d93298a1c1c243863b0d9e1a54a3187a72986026412f81650306024c10893351c0651ac1fd47a781321be404d8d93298a0fdc1b3825b0036108c37c87070d9e18cc8b594050f4e525433154058c661b3ca0294958b6e50b45b054638136364c04c845100ee0a34a31825f0422024c0c19494a8c701d4a0186330bce05940c19463283b51aca0e54c987aa2c1aa63caf50f86268461a8b89161153160f094c6a9230a3c3f39491089a026c6c9844f0a865312a63c1d90bcd524604d8d932922114427c94c5903e530631994c10bcd530e31985e6a923207ca4854c183a21992a5fc0ef2691522e188948aa65b15d433492ed029e03940a48365265a010aa5ecef5129552ee17e909aa9734d241ba54b786fe07140ba4dc1966e370455550619c9e2b121c2c38520c20e02a5acabf1c9e2ceaa59c96f10ad52c62328856a95f2c0457683d10e1952b65748d7915e552ae06c93ee851f1f8c14754a9a6c6088aa53d3ef033a395290cd2190f855296347878d25470bf45614f2186222be2519d2a31e4228ca5dfcbbf0f892ef61888bbca947030c020428f8fce0a3aa50cb0517122bc2a4fcb3f16622b946558ab2a937060c049547b8c5e16529e9c81f0cca07440fa427b84f608423cdcaf1068a2bda147c28f07ee1e6c38b84b1094e12cc38786cf28ce457c9e986cd293a51d430e862f28f60d9c1af80c30296295a9e9c70f0e2e1b3ca4d93d2a93b14946c9549984520844157833e8f371c3ca4c86bd0eb2115c6ae879b0c3a1b3c9d9479b80ea0f2438b84a70e1e) (ReplayFast.packedGroup 6 0x238461a8b091c763cc42768ac707420c2c1ea839d101a203c6678c111dea2a245268ccca797203c40594910eb6522a9e0d43510194ee61848ad329622ad29dbcb2108ca2cfa9d8c3ed07d6005a8d4c5e918ff31fc40651438c0e15e282bc01520ad3dee30091a8946f17fc2b849ed845e50ea3d4c7cb19ae177a2f2c80f199e20343b28a89149a282c5b18b1b1672286c232862b2286214442283ad1a2226d22efcadf07ef2a245268a0b211e2d8a148cb5d159a2da457d93ab15c9061615c83cc82a3061427f808d02a217fc4f641518fc6023414881850bd21f9c3f585df02a2106c2f294490bfe0fda2f2c5e908461b3c2239461083616542ce86f9263216ac20d85e90d9e3dec1ba835b0d9a1d645b087c31346268464a8c35288651b4406408d8fc628dc0c284ff011a4ec43d487eb0fce17a4a1a943d138a17929d8c6cf0846023451b81850bd213fc148845927c21fac3f394609ba30eac571408d8fc602340c284ff146e1ea43f587e70bd22d8ca2194350f4e26ca046c7e30fce28dc3f5808d0d2a0a440c286cf084617a4a30801d083616549d88dd116c54ec69d889b89ba317a49d68dd128be0cfca1f80f6a76b2ffc586532b992a45aa925cabd048a2baa8b5cd7515bd42465b0808f165536269e086b8972719ac24c4a378bfe06124f6c6fb0e0611623d4c7050e1611622eecac916ce2d445858ae1043e0042259cafd15762c649d98ae888870b9417086cc87ef108c3679440852317740c2c3f7290e007420e81850fce1f8c22184b30f521fac2f3916b23b212c427c8543280e026c14847a98966107400f87eb003a106c223843f0e221ea404d8099298a1dec9258ca90eed1ea62f393bb13da4f1c3e99090896710743f585e70e0a1c2c2598a37280e193640e94c08967107400e916b0b6a1eaa221c7eb0966521c3f3818507ee110c00f801d08461ea45c98703277a1874367864d16ae50d4a5289c70f42378c6c4917e97272e4c22c52bba77a4eda5c9c0770e2208cc03a9403051e4faa3d4c4431726007434a8441088a02742a180510c5e187437d8099294a273441d8b6326321ea465480fd16120f54a1447a9a8ae2c241ea839b0f521f3c32794088f5319a40f3840488872e4c04e843f0886150c22385b50aea16d430e871127d603cc3d489c5192a504c5b150db8a561dea848c33b26312e4e31886330031295e1a28b4e8f5352949dc945c8f434f6c4e38e73169e19263248ade8c9b2d5c9ef8b4f09120d14a4846499f9e2b1a31dcb4f16362b1c59c8adf16562ab42e3c545002512ce3f194870fce0fdc0c287eb0dfe2074319870b0e0a187400f801d08461b3c259864d0c92171c22c80750fb207d4a02836f281a4f5a2e3c5750fb206ac0a781f489671bfc317881d0e161c1430e84230d9e171ca0384590cd201dc3e985c30466295c5c983611d1a12ca2e3c81d084617242ab85b528fa271c4e28c9511c21b3c37f8705169e39cc9de8c1d0d0e1a2c15293d51a022d8ca3894430e52064c544894a89674ef425990db279d12ce58b8b27166a4fdc5a64185a90e4ed40c2801d083a45aca0f8717083a1f8c3f387eb0bce00748b584450522026c9fd42918d2a4c644f692ba830b521c00e841d276a45ac3d584b3276a521c00e841d22d61eac3f187a90bce059400f87e70fd6106c1fb84230d9e061404c81b902f65314148863b0e261a8c3d084590b8e01dca018233287e2d843e189a919ae245481e8a4d141651ac9e58b628f431eac3c084230d9e110c2b685b700f21e841c98b610f8626a44d089ad122a30d441d903d149a51ac6b7880d0592100a3d0c6cf0f4251dc109836704722d8458d8ac718ea2ab23d5d32b0cc106162f381650fc61fac36789ed2776061451b909100e64d249fe823328ee0cfc1bb83608f530fdca43801d003e10749da87e70fd61a5422286f90fc6179c0b2916b0d9e507404c817b298a0a4412d807906ce2d843d083930f86268c47087a88f430afc3d087aaa83b059436789ed27760cfca0e47ab8f561992a69c4ed0fe94ed63f587e72769534674c87f4a99f2b5410f8abca99b0eac6f054cb87b62be2a63cc8715e1530e2a28d78a97b147429587b2a94b50d4405549d8a4e14ac366549785020842a34d469159952561848af4a9230f6c57b548b87b62bca727cb5f1c9e2b1aa43c7eb02a151ce1ed8af4a8c730d4a2ecc8715e9515e3e985c3172550fe19f8155067150b6109868ea84f005c1289400a81339745c95401a802005a0a8c7e302a14c065828ab9160e4c0457353ff808e126a9fed4c50259436e4b28c05283512265ae8b5516ce2b3457d84558eb602c212ec345160905460a8825d011a0fdc21186cf28ce16d422a87030dfe43f422984f928ea1224318942121b64fae37f8776a773501499950db8b6a457c3f394750c6218cc9ff861d27b6436c0759497012a1d6479182131d12271c4e48e73131a1a3ca528b5088ab054412e85b522be0234a33845528ae207403a84f90cd21f640a7918488ab023438884550eed178ea51926088ab054412e85b522be0234a3392810962108c36787e727b64ef4a1a85e328ea18749dc880a84bb09740a8808d08aa1c2c3bbc7e7263109760a8808d08aa1c0c38584b327fa501c1fb86cf0846115c86d8077060e1f9c3bb825d281a4f7a12ecd5d04ba)) (q (ReplayFast.packedGroup 6 0x2876078836f0b7a2872a92cde906a5381e703896aa9c7364408394e3127d4b1e55f8ad706163782908c5c31ed1404621a846507aa19aca9291cf0f462444487891913d633c46208c3517ae275c41d8b791b5a48449639010aa4b543c54e541b92ba2f529eac4350f45349621a833b0672032c1098d248087082c02153d188ca408c1ea839b0cd625ac4b88cf1192a23e44618dad14363ab46bc8765038d23264648abea02319ac77f9279202211942318a791735404677f88570d6629a43b18b9a8bbf177c40e831a9c8b40bc88b47a3808e0f8472245df8636177c2ff85b50cbe15c43d181508bbf2d5c18d87050e161b3ca9290110b52340459585df27a22d3a2efce7328d6177a808d01116c54aee62095271b75404658d8b4f16564ef421a8a0b149a2a245638b391d322de42a2846520464aec39493d506d634042e191172836084c8088910a7ab4f54a308adea5774aec72d552586361c143859525259e116c58d93bd16122b1ca878af4aa4b549459c53d1963610d49e8552b803a04aaa94d48515fd549ea938564aa4b4ef45958b1b161215142328ac72a4a2bd2a88cb0f16422b34a888afaaa4f06742fe5525862240ac42b538386220e6c84383d127053fa67f48b3caa4708bc34f5521961636f455c551f96b22bdc9d98ac8aa3b2d5c57a93b3158d546e59c8bb3155920be15c81a700f10b0e2018405058606ec417524389d2490aa8ccadb0cd62b729f8cb5f1d324fc2146c2b1051908065018a8116a22c141008af0aa2f07540ef8160aa2b1fcc3fb839b256d471600a8017238a2522a84d3ed2a122bdaa89d0871615542ea858b5aaa231194a87d3b31776215aa86caff24963cac575550ba7662be2a84c31111f1541e5429505a9aa29c2a81c10d2355540600b8019129153fe35b8349110d53965888b1315a61514a7254fd85de5372a7dd3f7008e0bfa8a1c073228553e65c68352a9ef329c58054f58236010242ac3d910a936366c68b98a9e719ac6da54e781de457a1a0c3410c0d35163f38a4e811b539c0788d45011a181aa78c3230d151c3e3f394348bfb01944a685fc87f71fac587431b86360fec3874fc396ce3f0c58754ef835606b419d54ed953e329c55954eb965a0d1459854e996760d1459f45739aea17a42b954e78b764a02046c34101194e4e7df9393104138263458c3f1c1153961858886a9c723741a94f5186223d427e2ccf119f63f1447c54e1803603daa3bc84128ed537e19193eea9bb0e5420154db833238aaa6cc2a30fe9535e78b8ad0a9ab02a40518a7908ca127aa60cdad0f7201a29bfc08b03324dfaa43c3230ac944562fb91149b3f15a42b080db1b3d442e395910aa8ef01242505471994e2c1a18dc31b206951864dc908f28af0f7484854499196423aa1fc76308d61aca964c3ed07d6415a5bcd07b16f200b20e3ccf111c241ec4268b99116a2df40e3838325920e029d1c0a5014e102282cc01520b14dae05e8140858f3ff440682c705a209b293cc2430eca29da921c4ed0d0d297e4d6883b134632541d78a5f0fed483e64a8cf10e52490c98d4eff807a00ec35b431b8fce0c6a51bc2f71dfd1c4e27587f281570ecc055431b87f61c4c36793bd169e0c6c907936b134633c46fb85b3146d37de36784231bee0232907cac716ae2d3c9de87e3241d239e15688e6a41f1f0c4d08c3516562d8c407880b0eca34b45058a4d1512268c6788c9520f64ad4848ca1b24f10c6e5ab83fb169e50fc9de87130fc61b3c3e189a3134230d45b18ac70d9e0c6c30e85b30bfe4e8c3d5490d8fd651aa18dc31d091a0c6a2c1c5f7241e1fda18dccf116564ad44d4896f1bbe26b441d89ab19ce26845c6907b192a282c5268a890b92286c84880651732333c4868b7d0b0618ac59c831b001608fc23686b6a56b10dc394868686372bd46678c951436282c5268a89105a2e644228b7d1f7e41a40e588f9080a0e6c7ad831b155a02e40a04583848a1adc1a985830396216a848cb2b1416293454488090d664ad48bc84370bea42429d1d3a30ae150fe3f1943ea883206c40341d183a2068c0fa543f96c60fec3678b4f15be2b1c3e289a319f6289c3f58b08a68717fc86752b58f8a268461a89a912de385c359880d0a26073442d4ccd958637bc57847a981fa05121fdc7e707f62d823d3c12708e601122f2c07726850fee1fd86cf0fd61f9c3e194350f4e26821fdc7a90fd61f9c77a86cf0e0e060c1fd869f0e8a1d448a185e487f708bc11687eb0fce179430391430af201e419987c324c2268495a94a3186a133c1fd947c8bcb33343f187eb0fce1f0c584946b134626a44d089ad1882325448a8c3510762caca3e8b57199e1d942f28a89149a282c5b18e99163615f48438a1b1a2210148348952999b333469e8e52999b1fac9e947a98fc61fac3f386cf0f523334a36543d81d615e2a14ce5315fd507e7298ad0a83b2bdc7c48ab6a81b36f456354098bee17d4422535f87364d7a08cc11900811a4e349873d244d501e3ad8af29d8b19c4359406b99f63254798806b17b524d623289351d89450e0799142a7d720c449393eaa7ef072c9fb540587420c2c1bf51b98ce646e2874c24321d14fee09a8110a7ef07040a253eb893a127c2718536a7bf07ac5cd53d78bfe18e277ac6910119333656f87c30b92268c4d08c9519f6) (ReplayFast.packedGroup 6 0x207450a4a97a7662afa452c22d17911c3e1b790e0849326e49d641c399b2369a0abc1c302ae4b3c22d85a916aa2d7458780d117c6071e5b38ef52912266a0abc1c316622cfc2a28b5d16aa19ac58780d10b92055c5b38fc30da227144528f4f0b7e2b94a9d87da82af2cfc5aa8b5d103a055c59081c706220c2c57d92d915c9071e2a2866b2055055e40e85bf0fbe055c54b41c3838e4fe40e18b4d0c0e351496841c3838e1c3c0e192cf0b52165c07e845b038e03448a1834504922bda165c36f0fb50a5e1888da4849341e446c8ac912de1b5c6d041c3838e44c414b8b4d16a22cd42a281c30b7e2c5c36d82ca838715145a68b050736071c5a88a81140603442e4860728ca20349688bff138e271439287270bee2384416884d110622d40e1914315e1070e6f383111d6e22dc1bf81c3053609241aa4297838e4fe489881c7239e4afc5ac8b3716321c7c1cd85450dce10d473190870bee17d44dc89b31ce630d446f8ff70d0e1eec5e894c922964b141bf862b052e3ed295fd1cf038e1f9c95f52d986d61f5a963caf31ff22b128e7c1c7239e1c3e5ac871f07361fd44d98c350e1e394a8e8c39b061654da6d3c3111b4d473e2df81c701a2473c8a1c7db06d6450a8e7c66b038e5422898c1c7202353ac5944e87966e2b745628aab0b8e2c620e3c81d01a2071c737c5a90fa9353e333865f035e22160e981f4838f551481f881d01a222141b5836d038e2c149f28ad115722a7c0098a1515f9071eaa28885266e0db41b5903f0736071c5a68b3715ba2b1455585450616004c8d28b19084616fc89841c7aa8a22141b5839b068640fc0e38a03148a2a0450f8adb06165194a9b41c7903a03443ea866b2a8a22141b5839b207e071c9638d60838f551444285bf1aa60dac1cd836d207e20743e080d10a8a39bc4f38a2914ca2a6c5698ab508ca0f5481191cf27a24b64488890f24f217dc2fa81c7238d2216aa2903f01a222145838b0527ca2b9c3358d4f0b860dbc0ab8ad11d1a2ae4a668afc9a9f2c0458380d1153e353c57e85bf152d353e8d78ab8910b551481f8885169a2bcc59b83d1062215146a78bb315560dbca244d4f91aa23e43f38e86910b551481f80d1110a280c5228a8115e20f441888d4f06de2b6c56193b31aa3379c8474d4f966a15146a78aa9020e2ecc46d88c30b12119454b8b169a9f16fc2e18b17155211948e88bb2910b551481f80d10cd64044442839b1a9e0dbc0ab92c71625353e576881d01a22a9454b8b13086a1b543d18abe910b19ac81f881d01a215146a8836f1d1a23e446a896b02ae22142594157903a15046a7865f02ae46b425f841b28cd35462a2881d01a22a5c6a894e4952f20742a086670cbe06bc0fa809b152d404681f881d01a216fc2e194e52022358436a9546a02320742df85c329ca15146a8c3d52a920c445748ab71aa24042aa4c5450cd623e446a896b1766221457455479ac22bb49ea8abea9cb2a7418894e4aa830f54a9b54e58cd62a845528545205740ac4424e6f86160e6c737866b0616550406c8327119a231c465896f29ca221453c8a3d07aa423aaa0c30b144229745508aa507aa5502aa2c0d12a7d550e2a29534aa83423c6f18884aa7f20743eb4fc7a0fe3f1c1c0553d8622469c9d9553b86d61222a75d4eb164d54e645b908e9b4b423c6f38da4aa6f0364871d0e3211d54d618888f911aa39c296cc5450cd6329c5ff8f2d13721d8c3b2862b125a22dc4298561062e0c649284b938a8a3c5c7a789c4905f54c419d833d280620ba45cc2b900f122162a2866b110a2ed421a86d5172622e4343875925b154ce3db82df0efd54c606281a501ed549e6f3951c935f19ac21a89aea8eb1b8c561543d922a1282a08c0d915594ff656d8eb9156903463f180d0935f26bc2b053f19032549a9abd41128e9269e17e933881a3034486445df934e3d52068c0d10bbd4d4e3f3874ea57f4f6ca1a8b4f29d20d14a758b1d277e4afa2efc5df0eed0b2e2328e4d17a218ac16551438a5a50c48a1825c914b285c54a8b6716aa2c8459f8ef51149450e1a2907d84122b6a77ac75b16cd181e3ad8b50899f0b7c3be40d181a2177c3f3907d16c50346068831b06d64d4c77a91430bca181c03c9177287a15c42de83cb067208b49308041099e4ff29a9c31b01a2177c95dc7e70e9e46760a88e44a05f096c8bf4e458bfe16d42b8447da33a2bfa068c7e716c61f9c2ef907d0636034495d87090bbe0dac8178e45253208bc9308127205e0dac2d4847d26a64d5c19d40d18fce2d8c3f3831b25761c2477a85df0d9e034483ed3f11611034658d8b5f286a0dac06892d116110346a1a871d0e4e1c9434f8b09141629345448ac716562ce411693e708ca2f4493080fd0b1224ec49f8c6312de271c8808499101a1eec33880d120f954be1b785c301da07cc9ce4e4586d63912a96d4a314314f1615982b5067d4aee9e28fd2914b151421a8b93114a25ac391872125754f163f393c5169d549e2df8d00a78b1f9c2ef93c485971d6c5828a81148a280ca32839b25a2394c5ff8ead0e4e1c944e389c50bee378c47088450d720b2c1bf496992d237baa84c3452a11540600a9500aa132b2457b950911aa4eca8cecb2d157a46745754d9b8426366a12ec25d1615177e3f385dea8932b745428a49140e2c1ca64944927c5))) (q (q (ReplayFast.packedGroup 6 0x3b12a0dcb1b0dc62b1a9a0c705215146561eb91aa90c30c244308fc693370c2445b47fd992a1ff2215c75b232a1c8c39082fd0da219ac7398d2b1bc61a2c215899b287e4404207843911fe2414428882100ca0f7c18783a9267146568ca8dfea1ab0bf45635091807a00e401d8e1ca0df11a421c503fa05211ba7e3c30907b654e2702c36d1dad2a5ea748b348f371e6c57d447d821a042c5bf446ba7a641bc23587e32192055c30e847d152e3c5c4e38c631c0a0dac4db903f06d626dc3dc8b23165a39345884e05a1222a5e40e87050fce38145b1447d82ae18747e38f17138e318c6f1847d06d626dc54b903fa966530c86a4a9796462cb49a08b1088fb3f1c0ab861d1e2e271c6f3847d207e2a5c576503f8fce15147a08af488fb11f45984fc782ae18c440e870525b240fc3f38e051f8d40fe40e85bf0a821f7c8ea9282936f16fc4db446ba19241bc3f190d5299a40fc2a281570c3a506c78b89c71392318c45b898d29860c6418b94e5142e29645aa8b671dea071c368846b08d22094566892505fa3ae4a73c7930e4214d2a72cf17138a32541cd947f8fce5052a0dd03f02ae18c4319861d103a539c1b592d924221b3c38587e7222e084ca72947f28362c6aa73c3d50a8a203c7a089c721862bec63192c529861c746a08ae89e830c447a054cd8fce4ef281ac20b04b53b5e3858ed69f8f544459f4b93847245fa4b4c6d112d23ae2195d03506564f4c3f187bb0c6218cc30e85c91f8e2e4c5038a8512aa2d7416094c91e5a4b1440785f50bee271464a88e120fe501442688b505352e4e2e4861d1f8e2e4c3f3946b1672533458d54e5a8ca2cd458b94cd901e36965fa94c29727172430e8fc70c6218cc10485bf063a207438587df1726369438e8733258a2d8a6d2c81d0e1615046a087b70d36005c1598230972719ac3dd8b55150229145018da11b4a287c6f38861a4e247fa195d0350c3a0cac5948b3717262c1a195d0350c6218cc30e832b16024f949798aff0b921f8c43053418eb65332430c2c114da27bc5188b0f29ca2bf423294c32682408c49b8c63061a0c3c62089c700d2203c1ef883116fa247c41284c9084e2182a72cb0f07560c74a728b0b04ba1d6c384880b138e22dc746913122862a7aa72c5bf161e0b0453689ef14620c7440e8d410e161c743ef8b85137226cc45b8c35061a3a34187880f28fa0db41ef8733153e2ae48d58b050dae471a195c7e30655533636d8498865740d430e832aa9671f9c58d432b861617247e38b9314f227ec51e8b3f1e5a0f541ca85f50bee3c5c4e389c5119622dc64a88e10a9615242ad907f06fe0cac42481fb1051350640e870b0a823502a47cd7315513f1e1858a7513ee2cc41ca8f2d07aa4b1478b84ed138a32544708fc6a91334743f95485802a0064a424977802a006400b8976a90b005c4cb5467872a0c2c6b989d5153151264e28e52a8670f4c844503582ae40d2a11c0db0ac54fe6391822117a5446e2a3911aa7a30eaca9b409f8dae027a8fcc3a323f124d636f8934852f0c2414b4c758dee31d299fc547267d4ee63c0943289171b5c245511b804e446a04fd017013d3aee80b8ebaa31702a48c55271807649c29cec6ed1cbd407e053901ea6a31eec9dc458f8616163a685c6d71a1504e63148138a04711ac8114ce98dee33a299bc1b326a14386870939ca61b0914986530f8da6377a8fbc6e323ed471600c91c4a4f31b5c93c52dd8dce4b72831c30b20c54afe2db94e6a57b0c2ca4752918a064c3a92bc5412579334612b8cd093e315bc92b441d883a27c2033c2bd00cd474605280a708151d7639d869a858b1d7416286b4a39f0f743b2881282af1f8c0ab4dc19b822bca84fcb231546369c57547a78b5a165c3d385949dbb2d3c58d8de1158d1dde76e8b2282af03440ab92cf0b52116c3ea87db0b2e207407e877706d61f9ca1a909f160e2c2c5738ab907b6091436e8eaa8eef055c06885a90faa20743bb4ed19da21b8c36d8ac89da32c7436e8aba9b532bfc5948b2315462baca948b11157a492c083846506aa538c46c87b9296535162a88da8975708b4915429781b22eaa0abcfd302ae034414b8d45239e0dac96c91310fb620bc2df86530bce4f743f385e51da21a628e7d1cf27a537be36e892b848a24ac6f751cf852e3514848c7e72121467e61a8c78a12350d4729902baa4e271a6a2c0d1103a351496c87e71962508c702d2d92a4e36961ea839b11de26e44e38403210e2034177871d233d0a5e0ab80d1052e3694898902b1c0a2a7c4f78a6d160e2bfc5188ad116160eac8a189b9138e423c6ba923d24620f742fa9090a287036449688cb19563e4c1964e05852e1f9c70251318b864a42702c20915bd36963f38e05052f055c068881d1a8a0a5c7a687e7205636945838a0714922a145948add1b422aaa815cb23160227ec53c8a3d15ae36845524da596120e6c6d2839b155a2b7c1858d73119651ac1fb4da593ee29d451c8b1115aa2a8c55e83d5211e119437180471196244c24e8f931cf90a5e0688297160227ec53c8a3d15da2b5c1e8908f1bce1c326d0c3d523a10a5e40e87d50b861f9c746829715fe2b445739285153d0a5e1cd82971b4227ac5348a2d159e550454e4da1955a369c46a8cfb1ae62b7a14bc9f714ea28e456a8aeb290a2a8c08382969a8b) (ReplayFast.packedGroup 6 0x78469c9180acb74c0c0958575003a185c22956598aee03d4061801d2caf2f3c7508598ab9716f4ae549d98e422762b2ad18717a9594e2da95baaca30acc181564f84163e1ab26c21f0dd21c7c8c4446388be118c5bf564b881e11b2b24cbd30f1a383414e8261295112b62568050ac8f33ec47c8823065a0c3c41083a9108959168f4872ca1c70eac8714805a36e03c4402800f089215eab21c43519e231047fb96419b361592b1fcdbd1c6a394ab1ecaed27062c02b1dc4a508a212142b691bcac73148426b53df8806101417893de897711d422084baac6f151c2a28b32a5170c3c94556358dfa1a62b19c2df0f6158c6079836b1a760cf419d8695036a15ea98bc0f306de16f498b8162ac5f165c08f94089b2b0eac17e8d950805493e1d583db1aea423c92789beac5b0c749d64931875617b4498562b87b6354473850cf9036433a0dec1bf037a0d3ab13d2150f261424b135611ac222cba911d35f158d4026117869a869317a483a41bb89720d220c6c1bb031a439a1a4c6d90f8e26844eb8b8d135225bc4d18c950692215639292228693325450d85451092215480487bb08d20d228c5d18b1cf158a60f68408ac4f0bf412090e7081121562a293210ce219ccb0a808910a9589600c95be8abb2c8c57f8aeb0eee157484f562381b2494a440c88101b958863a287b0aabb1be43615409802a55728fcc3a3281247e2b0fc20f04b158761228270ac370c445845615909221144149615021645d2156c2ad051558668a68cb90f1a1e2c90982f4ac2f0c2499055e7823a579a8dfc03d007246fc51e561590a220840859028a46f00f401c92371479584e37886f3157557e621a93eea063294c5b295f916a1294e52990311595584658f843516a5583e18891faac1b2d5cb05c6d3169d0d2691c83490d6d58261cb8b98ac0f1bec2924e7f807239fab02d5e11632580e3758b4cac030c446ea489391262c643788b58abff4c943e255fd94ca451c53055fbaa922c12afcc6ed159157de38f8ae4a62b2d548328acc80cf019c98a55f596aa34645ae55f38dfa559aaf8c6e5169d57be02784ba85b30b644f255ed845e3f62af5cd4511f157a636f86e11575357e1d18d5f25bd579e1b4836091271b6436f8b1c8f53224c5be449388b6124c3d455e5abae2b92af1c22b0d35578636986df162d2f066d78bc1263552c65ab8b39163652c4563550996aa2b948f98acc89ef14846c986992a1213daaefcb670dca2d52aeecb671b7a2b32aedc69102a1502e67d8c952886502c5aa55d995d2475c55d55d7a1122c3aaeac6eb0dda2aeaae9c3ab177d574623a84b6a55f2b345aa8b0f255e2b9285dd0bb012555861d595609c0f19ac1848857043e381aae7c66b2b8d0b0e0fd80b705855736374893cab9703942bb43418b7a4a04078836f068216f41b78b7302a21f6aae4c34f19b24dd2ae3ced90f7a46baae2d3e3160d2ff63848bfcab873b6423287b91b2157062238fa49db3119412281071db2215aadfc4850a4956f65e48fa5046201dc22855bb90321f52adccb3f1b4e2acaaccd599167156de57e8b0b0dea2ae2adac521083e14929a7d34f1431191e3eb86470fb556ce5858f2b15ed56c61b789dcab5f4a8c20155ad84ae1b1aad5cde71b1d56a66b580169c5b38b440555a78e3a3f52ad2c3db15f5568e293852b0d8556863fb871f27910b7e16f82db0d891916322864b0fa90b9617082e50d8918fe31f86430fa9567e5a88aaf1592004c58e559d89064b3aacdc6510fa956667318b1aab2f128c3305595a4aa2032a08d41115bd2f1e2928d05178e1b12ac9c2eb0ef5557600c80172ab9564617e85deab1f3fdc58d558d95b60c24578558b8f7224f2ac4c6c90d860ba43bd4a33a6e228caac3c3db1bd5149636492a90d85148629285210d850cae36285290d91055e195862f0fd6055aac2c34501622b22ac1c6dd1b7905260a48660ab030bf455b557f96ba2bec5728acd1dea0c24abec2451bd555ee36e8ff09e7f0c2479f5539aa1254e2abcc24508d71d6c6f5432b8f821fac195846aa8eb354c58b9475169955de1c995759db6203a2e3cb3f16622d545908ae5159a171c5595573856a1edaab8c01f1f4955be5828b0716160d14587556d8b861c443ea4e879d0e2d3227bd5670d3213dc03c4a97952e2cdaab5c711226155a68348404aacf1a7415d8698aacb50d465e55638f362bcaab0c30924a54d9e62593668f4710d458487a3158d5216a4292f312ee430c82c895912aa4f54a8052d595ba2b9496a8adaaabf282c5268a8917351d4e5018a4515022e6a281c5030ea5557602280410b39556e11b8f22aab304841b695371f39555e5878acd27662beaaa7cb5d16aa19acaa755558f6e1eb416f8302aaa745bc84755518252347aaa7c6d517a94cae99589c4aa9b03640a3554b86124f42a8fd51f1615552657893b31585257e1b7895eaa8f0e546b9554597d234146544ed19da22d6456286f516311ea63d4859c902751cc40955419c5a4f2aa9dc3eb07da312c1b15539857a0f32a9bcd0506c537ae6f5880caa4f19ac36a8d24aa2324b46bf5251925a22dc2b0831506264942409d435102531362a28c4c9d7b1d0c75e550980ea01cc3a954eb80e608bc50654e586de5336916923f067608bc0768078a9871a7c0a8869aa9671fa45af4ec588d2)) (q (ReplayFast.packedGroup 6 0xc86422918f07ae0c241898353048252a211dc60f21ca3c644034009992a31042a391370fe61584153819b09d62114416806510ce24144be8ee500120374190964511f1002600480b904753b9662085470ac213ac21a872c8a1f002405b933f2066143c2634e4d8c4215347264e7babb6391272dd1891cb5358e2da915e9ab759ac7444bf7992a41ca5efc9b3186a3a224cfc3992c11180e30187f6927f2cac3f48afe8eef1fa459c4755a52a24da32ec25525560d7a061ca1901864d3a32ac7eb168915767728e70851f205c403874914221d1c0798579133e007c229420f8fd22ab2097c7e915e9043e05d8f4681ef05e437f881d1962318496c87d50b7e16d407b801f23da116c08787e50fc61f846b289530aba2d1459c91ed08b618841078c63138e20543ac86c504720964097852f1ab5083e31090be825f24ec49f891511ba1e645788ab715d22a74377843527fd043e37f8c61103a4b6407b801f23da116c3ea85b50b7e32c40bc810f0ed21b1411c825905be1ebc38e87e70fd2254c32e812f15da2bbc5738621258904be4a98d650cba59ecb3e89b9210d043e37f881d0faa16d496c8c6115ea4fcc37f881d0faa16d496c80f7003e47b422d87550fd632c463081790b7e19741f7810f08fe107c00e812f0eee1d643b880190caa05940bd820f07260a3a3bbcd6523da116c362823904b259ecb3e82df13720e6c3d7871d0fe91d560bc881d0dfe32c463092d90faa16fc2da80f7003e47b422d810f003a2bd43bb87590d8a096416f8eef0f5e1d548d982bd051d1dde4a9865d0eee2fdc6b18e7b07b62f7a5fbcb1b17ee24dc59c8e7b9b2242fc3108aa697ef10d46209399148f17b45a2465d96422acc5668afb16622cfc5aa8d6b008e364437790cb0939043e07b86ff103a4b6400f91ed08fe116c6588c61003a04bc3eb87d50b6a16fc0bc8213065e0ccc11993c505761ebc3db87590ee21da429786450ca2197400c8807243e1fac4a994e3021e2c845598acd15f62cc459f8b551ad6041c87a410f92a6043c3bb8a471ac62aa45a0862107b62fdc6c8477787b61dda523ce7b16662c545608a4728dd43d637790f49cf717b458d8435273239ec49486ef13ae2a646c88abe821f2bac5788ab715d22bbc377810ea9c72bd43dd9473101a271c9a5cde72a35487e1f781e502ca487c3dc8b630aba4d2c93e839b29c5487e90f934b2a6249f693e8afaaa63538c1cd8ab32a862cfaa71cb0515fa2c0455c93e528b251be377843521e94d2e1078af4a43f2cc45758aff0736083a07bc6ff103a1f542df8c6117f203dc90f86ff103a4b6463087d50b7e47b45fcc485269602745fc40f78dfe207496c80f723d91dde5758b230eee2c948fa8bdf97ea20324a9c9532c6e2c8a30ac7592cc9083e10789c52cc9083e470946e81ef1bfc7e4881d25b2318465886c30d921d643b792a90472083c30a80f70fd62f7c6b2c3d529252f7e57a87991bce271cb3246558c66179c32a81e48f333caca2c835281ef05e437f881d0faa16d465887d700361e6463092d90b7e1fb45ef80cb2a6203dcb3883cf101a271c4968de71aca58dc2b285631ad62bd42f6835323d7291c5994ec7a4d215946b5cb21086a2d526b2caeb0eee0d4a5efc33f28760edc5ef47998f320cfc1e0800f17bf14fcaaa4799866203dc0d988068c2b1d6437f881d0faa16d42df92d918c232c40bc879917be1f94508861503de199430e8b0907aa20544e38de71d2e2bd25efc71d003646cc1478393057a0f2c3f58d6516422acc5668afb16620f6c59f8b550dde041c21a8bdf06a535963fa89b9136624b461a880d101612943108797166a2c8c589843527311e5e2f68b2a894b0f6c57741798dfe05e400f822d1faa1294aae87970faa16fc2da8bc8894b207437f8179045a1a746b5801f0faa12945e48c85269612145fcc76f056d05e640e817892a758dc763464d88ea47aa0bcc6ff0faa16d4b3c86ff25b247ac3eb841b0d3a1a643a887410e3a0cbc199934108fe107c23a845b1aca53ac4a986c50ee21e64b1281ef0c9a1d645fc81788c9b181432641798fda2bbc5a5817907b646a40db4bf98eb217243f681791d460f3c59c86210a9a2fe24a9d6790dfe4b648f5847519621f546b287d708361a7434c875103161d0438e832f06664d0422d823904b20b046ad86510cba06dc0b2967f0fd6538c59f8b2314f228f44fd8abf15da2c4c59996370bda0f6c8e4883d25ae333c4dc89bf0c4e24b441d8a3712a5538eb408aef164a2a9cb1b83db29c55a06310854d0b0a24dc63188f7138e175c6438aeb0bda2beab3fd63d15ea59ec47189c72cca3a24404967d1e563adc46d88c32cfe1624083839b156559fe2a29383166158f6b1e8b3eacfb2a7c58093e529c559ee6f38c631d2e2a7c58093e51b2159e637f8be7103a4b643ea91eb0b7e4d2c2428d5b04b20caa6adc2df1ab547ae8f5955cacef55743b79606aceb0e6c3fc5673acca271c6f38dcaace30ee41c8524d8c6e4932b37d6611a72026c981553786da3ec47ce81211a96149c1f89536acdb321c1ed95ab138d59ae40787e928e559a64758c3511de379c7448fb924bd596e2cc859503c2596ab33c1e12605599672994931019597e2d1965eacc717a48bb56618b465982b2fd6592cbe59868408bceacbf168cb2d965d8136) (ReplayFast.packedGroup 6 0x121c69c801d01e93e368a291849f1753bc0fa4f3381e64612784c20b04b1391e0788d998b6e44fa68fd27719c32fd48fa4c778c4231dc93b4ccb86222e341aa86ad048e154c4434ca1807200ec7078a2c9897202c16a880e97e31bfc1044bcb843e183c89f85710196108c82e428f86620a3a5ddc9f515d929fe37a8ca3122a371c5f8849c94ef49f46b2926f2cc928ce3108d5a93a71c244e1844d17fa47542608657215926663c3840a932b16a4add4977863a0e54192897728ce533a4c0d11f158125dea478b26929320643ce959a815b379c45b866b2bf5006621a8aa0802f0dac19d4015802e006400a8d1f189602b44a4495590aa2e624a4c019002a005c01090570f8e268461a880f129226644aa898092b3011c9f54955a4ee49ca4a4c61d2811144e69687630a261ae24a1c7bb061a0c3c4148fab10a61d9435a49418b66468a49ac9a1171a09144d4896f0dc21ad43dd8351069a072433886b92202275c6518935020e042c8d58821227643a223ec6df1996211a14cc5d909c21fca056c3cf07b6538a022c54d0c423ccc7238584807f1d6438d4035870e3adc14c8276804733e406c80228043005c00a80192a86347c01a90712a8a430c1ed8017002a006401f8021008a4164056847d21ea25543ad86dd124309144068deb0143271c3dd80a088fb02b468f803520e25514861905907b611f44cc8017002a006401f80210d9e1bec384895524c625da056d0591a3e00d4838954521860f6c00b8015003200fc0108949238a274c0564035806a20649568017002a006401f80211a3e312c82c82fd12420f6c92a89d3101924864ca836713a60f3c4068f8b1fc900d600b8015003200fc0108d1f1896416401a899513a6248478483669243265401082fd139a20ec859894306ce0f3c7f29232806b416400b8015003200fc01082fd08fa2664490803507b60c244e9894112b2170c3ea86cf146629fc2a6862124ee429424589c7139227340868c63131a20ecb1385849467005400b8019007e1fac104894292830f6c23e89990032005c00a81071b32236c6f388c3138e47d45c492651281213e185854d02e204040669171109e233a4a3c30b194123a61a88353062a0c4c8ca448ba3ea18847c6447d8b52005c85a42b7936e1c24aed87d4807f0adc4bb801700320054022803f2c110ade00c8017002a251c15b8a7712b216f400a8017003233844cc804509165404b3b895508ca1c1451990c307b6091423e950f10ae250c4b988dd1eaa41c45b9844f29c911f612286e308ca006400b8015124223a401a87b90f7619cc33891ff1302236446d8733194625bc461869b0d72162491082131ffa11f253bc01700320054022848b2a0259dc4aa82b719c2266451990c320b2265eae387b9235d122e51990c3002a005c00c82b719c22664245895920b2573cb35895493270c24b15448b903a0adc2de8d0312aa19ac00a801700320adc2de8bcb1332340c4aa84651466430c1ed8cb320b241c4122885717763d5215bc017003200544cb82b70dfe055c53f8547253625244aa866b1466430c82c848b13261f94a9e89428917151c33584350032005c00a892111d200d42f680b11ae215844d787630e5224a4497892d062a30d45eb8bb5194626e464388571436189c22f848a856f207400c8017002a28cc02282b7128247b40ab42b7802e006400a89970a8e4a6c4a490590dde123451982b713261f944a18a7720e203dc658948494ef28cc86183110032005c00a929b1292265c009839512b2409c2e18d0312a90ade00b8019002a265c2a3929b1292416437784350bda15844978933176a234415b9071043e0eac86c42b7925e24544948bd70032005c00a929b129241643778997086a28cc86180f7196225544ac824514ee3f5c3ac852f056d4a6e246929b2682260294dc0190e0a114427c850100ee2074aaa4dd7848a0c2408395c31bae383a519cd1f18962fa48388017003200540228921007e23a401a964512b228cc40e96090b6a25dc3ea90590d9e1c144a4821f25361f941b392ad079e554a94dcd1f18964a6a670c5a3179528ce40e8017003200544cb8d1f18962fa4838964512b2036451989992ce2055c6708017003200544cb8a7f0a8e416468f8c4b17d241c44bb8bfb2a021c14ade5671802e006400a966b808a312c37f86c89467005c00c80152c8a256468f8c4b17d241c4022966b0dfe28cab35c017003200544cb895502ae29fc310966b01b2005c00c8015008a00fc62684652c1225dab35c15714fe005c00c8015132e17b4aa156098b7e5822b22c36d26cd58961ed830921c556461ed83ab2b21582638591a2abb71f3c32584beab1703bc0f9815aaa87264c3f08980aa6327a440554e386ce2652a37c7e916c54ffe27f8e8a99bb169c66e53f3836a186a769c60d1da54d3e50880f321c93a5674a8b0f06222bea983c11f023656a40204d1d9a3a35d297fc59303c214926f6d5a30a4a07842cc4b9785fa087c1ed8c87061237b44e39339047a39cc46588b7074e0ea489583290cda2e5a94ac42f2237446c40552838fd22c0a90fd58b1ce946ce3f48b44a17b11ec6f990bd0a3e56228c7d3071e4d43d67bf90cba5fe1b22794c04f09811ed66a19019023e1ed278cc7bd064d3bbe941809b1e5206be32f8667035e07d2772c529097d)))) (q (q (q (ReplayFast.packedGroup 6 0x23644b78ca311aa33c4335824510ae087c8a7849120c95b1646388872d871f849de53278cd64c9ab60cb3516022b5c55f8947166d5afe58b8ad315fa2aec4a38b18ad7b2c9c57f8abd1652251c56a56bb959e3cd455b55cf902e1f542da88170faa170c40b87d50b52573a9ead47516822c545608aa716062c9457793d516855ad656c854715a9573eae796b50fc212bc31d50d9a1b22b5ab5ccad115fe5ade5828ab900262bf2ae7c7e312a65ad440b87d70fc21f94257836b01ee3d649de8aad2a6a2c045828ab915fa573c5835535862254d447c88d5295d5ad640b806cad2b2bd45848bbd1559555604d80990efd40de55c830b156925261ea8b02919f49dc56b412395721bbc57e40c98192024a020c1230081205659b86211685194681b8b40815b3a3446580ad2b8912be38288170faa194438287410d360acc34c88170b6a5a541189555003e12ba328c7410e0a205c3f087b70f5e1d644a4809905d60ba43f186990d36108c10987e52d2a1f5463085b50b8619444a984af100e00741c9812d06ce359474696b5064a231c4678c3511be313c59585610aca205406c8aa7153e173484456b595362b645688ad7159e3c363108bbc92931d0440b87051e1a1ebc3f087d50efe16d44a456b385d20b6c3d750b78b5a1c0c23d90b70a56550ab4eca6d1462022a3d4c5990e2e35543888b170f522d5440c87d916a2116c92685970c3a5a74872860f25da15c4b58d39b22c95a7658b969d1a021f9456d8b0521660c2c47788cb12ed5a76554804705fa2bc41b894c707b60c743f289c7160a379c4898311093e48ec298969c8f532aa45a882fd19ea2d045a787a9164e17b43f496af960a5194a258d8d873649aa3d4c04705fa2a0450186a3179e49342cc861d0a4e1afc00a82c10f521c9c39287e9160a51941cd840311de23ac69588cb186a346ca638f9917d2226c6c68ada8f53011c17e87a917d22b6c7f88b850ebe26e44dd89bf1a56263441d82730f2a46447f2821b0a660f7c3a947a985fa2a045228af1298e0f6c4e389c9139a49546958de7131a20ec13993690b021e3420482270ebe07a43d44ebd8e0e3af2b56cc9511ee1fdc2eb839302ca0e42b55c6211c315aa63f48ac6ad4f082455c56a59372318c8fa56a38ce623e410186b6803300645514f1ba2fe3c6c5f456a18c423c5ab4fce9d07e6198404d8542a883183ca2050cba1961b0a89cc50722715a760238a81148a271c4e68d2b1bce20ec08982710b024da411382410f515a5e22d9696ad3745ec27b8f7b0bcd5a662d487da914b007c45256978eb23dfab4ac7410e0a5a4ea7586139036184caaa88070a7e003a9d3c0e70125128e25193a69b3b3c2435e49498dfe1d0434d8699238a205c0178c6101ee36741b886bd04aa56f4118841b05720accaae880712921eda7f7cfa50fae0dc47f790f52b7a11fca0c569186de170c6414cbb8dea0bf41cd83d51976044a7bec7331ef955c64f2871aa5e3149c0f080148edb16e497842d98f5a1ebc29d841d05b21c6a35ec32b0d923e1ca0c95708087007c00d80430d7a1a6a3b5c76b0eda0052b47c9f9065201c4196830f07524702b23c21f0dae19ac6788cfb1bfe1a2c4fc832909d610bc3de9646ad1b2064908502983aa074c1b34bb3a2b61fca4aac8ef13724b7c50d89548d1b1c7c4e389c51ce6379c6318c95176640a48ae8a1b10aa00b43dd8313062a2e648e08b7d06421a32b45caaf15ee2cecb44c1071a3d5a1e56c8acf15ae2b5431085ed25ad10b6412842d17313cae18891a71e553c463b98f109e7f3cfc643524987564922b42c2fd0dd209b2b41c5bd06de03c40af431f8906568c8c042c584061b4433585eb0bde592442491c1113a1a2ca54831f0589592636893f90e465922162c20329520c24162824aad032c745908b17068a2c62191ce73125a22dc5ea83230acd59fe3ad89f4acfb06a403c567b8b6a4d542ba903901d303a40495679861237c2b3bc345277e345ab38c81d2cd71fa4a525645a8a60cec50c8229079558ae1b58bab205e498469d85a90259589e6fa883ca05f0dac930809903be40ba933c54724d2158403480d7019e499a1f1c76507c620327d6c7e702d21c6a338c6711f5957ee23a843f096d4ed69da8b68abb7005412982870eea0bb2ae1c2531e461b12acdc4811bdb37b42ca555380ee0a049168390aa87166497f8594a6ab4bec9aa5501802a53be31b859729cb074c33052918aea019c94854e38d361a64117844f00f1523e07986110ae91dee79190db0ef614a42ca5485954e122c5524097812e2d02a33c7591c59502680b8a02a55b1dcc3ba8014a53717b45995273aa2e341263bc6c506561dea04bc6e5168d02562a68c768127024c04b8095002948ce4d189a1192a30d43f98737a63a2cfa278c76900ee1cdc3d884f12465499674b90dd210d48ce3f492330e35498e2f6929ea467403486851ed81b2087c1848df1187e47828e2c5c317c9468e3b8876f002946566ac859ca28b18845a5513f88f23c7a89dcc950dda2df44188b99130a1ca490787670fe6447e2728e78a1b32a9455f8b131646004c59a50c396821ba456050b596aa1ba45665071964e1b94596505d96020c44576505986d23e7282bc5710aea1124813c0f300f1046e69085950b2e046c08f95a926ed31f663e907881eb) (ReplayFast.packedGroup 6 0x345af425f85ce097a76cc7811d0e08241228ab89d0f1d6cac349218d462ad480e83db1241381e18483430d460f6cabf8deb0756492c1228cdf0bda2b026fac3db136626fc61a883b190e333c4068409242a189c3b090e69baf0c249274cc586120f6c99c4c3f970e0eacb2689b8979703646fa4bc395fe5adc54f457f95662cc42bf8b2097534abc5b349778bda36524a3d01b0bde2ea4439484f8e4e0eb48ee48179536082454f457f95ca2b340098b54895f121c28d809b035d0a3e9b686628477158c62788a8815b1bfc40e85a901ee0dc43ef400d815a205c1478c3f0fca205c056828f200e00342bf95cf0e161bfc25796bd0b4608ea147c7e5051e1e8e3f08b08851f00347a4857f0fc6573c37f84af0f460a3c5a08ac11686251c56c428f851e1e8c40b80ad1ed60d0c2bf95cf0dfe1b3c25796c112ee281c5a68a49158a2aac9f18add008e087c46688d1072a0c2c65187bf109e453c792866f20260bc46624977895e15fc3d187e1169e2b7c4a38ac68f47205c70380ac851f573c3858f84815b15fcae7870b00a21bfc25780ad051e1f943d18a1d2d7e0a3cae784af0e16014405687a3143a3d7437f87e30d9e3db43108bca851f25dc00695cf0dfe2ca414787a3ada602b2147c00d2b9e1bfc59480ad0fc61c2c02884af143a20547ae40ad815a573c37f8f80815b1f8457a95cf0fc21c2c58d87e52b9e1bfc25787e10afe1f8c14793bd0f4609149de8aad178611940568b0097874ef442b896b12e25b244618d9120b91e8e5608abf157211943109600851f205c3d1828f12ef1f94006857f095e2c9c5758aff249619aca948f2a8f471f94006857f2b9e1c2c37f84af0f462b745798b292cbe52c23d1ce8d0f4600342bf95cf0e161b3c3358bc316222af455194cf249625da5e1c7a30cd63a342bf87e32b9e1c2c37f84af2cbe2f0c5748aef15da11943108dd49787573c37f870b095e597c3d1866b1d1a15fc5e18abb157e2a6423291d29787573c37f870b095e597c3d1866b1d1a15fc1228bc316262a8408391a706a12f0eae7870b0dfe12bcb2f87a30cd63a345e18a9b1db22b5a5e1d5cf0dfe1c2c257965f0afe52c24bbc04717851e8e00695cf0e161bfc2578adb15862c5c5a68b2715e22aa4b2f8dd716690f468018a98815b0f44795400dab9e1c2c7c2800d102e25dc61f80ad27f61f942bf95cf0dfe1b3c25788171aca5b0c7ac87e10f462aac54c8f51153d1e8e3d18b5692ef02b400693fb2b9e1bfc25789772d86573c3f286ff0afe3d643f08aad2a6a2ae458391af160125de2ab857f2b9e1bfc36784af06d6445c3f093bd1a4a0f0453792f91e3502b60068817114d00362ab857f2b9e1c2c37f84af102e003405690071d0e2b6c55487e52d720c2cb6289769d0f205c00680ad200e15fcae786ff1d0e2b74562801315553a1e2bf8817001a02b480384350cd63a1c55a8a9901b2159449488870fca40da743c57f102e003405690071ec6004c4a387e5153d02b6006857f0fc612bc40b80ad16822b0456c801324222a9a056c7e52b9e1bfc006857f0e161b3c25788172d8218849088e870aae35e449b8cfb015a2b6c5828977861625da056cd79127625bc48a893719e2119421a866b264e345c24e8bd504c640da006c57f0fc6573c37f86cf095e3d745e5800d0fca1884b60400d895e573c36786ff0fc62f2c7ae857f102e3b745038add169a29245798ac529160c2421a87e5043e189c98080ad2b8a0e5447188c71c120e045c6866d02e2003276ec4af1eee573c37f857f095e10d476e8ab7159e1f944a393009dbb19ac2bf8edd156a0f6c1228f2b2d953b76ae7866b086a1bfc38584af06121f9498083950fc23b725e5cb4115822bbc5a18ad906120914b6e457f8fc6573c38586ff0d9e12bc40b87bd0afe254c82d96d12daa5b5c5e596d90a8e2bbc12296db1bf65ad4b6ed6c723fd5b6eb6c85471796573c38587e30afe1bfc25788170fca4f525e5c7e30afe254c40b8bcb2d6a30fe2d48d0097971f8c2bf881712a6401c5e595cf0e165b5425796d120b61ef43dc86cf043e5b645ea8c3f1be15b662bf8f48adaf2d0c2a38b28adab2c542a38b10ada32d042a38b26a0b72b042a38abc97972a8c2a38aa68aff205c2bf8f6b2b9e1c2c37f8bcb0b46340411dd6592cc2049c094860f21ca08ec976905a9797205c2bf8bcb1c0f16d46804bcb8b6a1ef43f195cf0dfe12bc703854d16822b0456c8bcb1685381e3de8b35157e2cdc5e58ad68aff1f8cae7870b00a21bfc36784af2da216f4b698f6d143a15347ae8b41162a2b0456c8aef168615fc70356d38b7a573c25788171bf61f647ae861d179e16540a585750aee185c8b256d1902e573c38586ff095e1f8cb678f6d2cbe0a3e2d187d92b9e1c2c257860f051e4392b2dc5950b32596c0f093030aed5b3e3de87b90a9a2c545608aa715de3b645a156cd95da153457754b1ab9e1bfc184870b095e1f84a5856c9a77a23e2b5dcabb157e35e456254b1a77a23e44b594b0a7f712bc7bb4f5d895e3ddcae786ff1eba2b7456287e51e6a2c1a006c3db0afa16046c785a90fb200341b8886f27f53d76b6496cd1eba1f94b5d8ae69ebb0c241ed8baf1eb95b3655a8acf27665b2e3f28ad0ad933d8c46a8cfb2b9e1c2c7c296c9156e27543f28ae6ad93573c3678f5d2d8f)) (q (ReplayFast.packedGroup 6 0x46e65078a51151a2d9c0468ae1155e2bdc1ed954b16593526399873b01ce33bc38e87e71a921fa48dc852c9a9311344e185b91a920dc28dccde9266a3594a2a87f523724e7c4d98f518eb63d429fdcaf3158a475c583415f819603f40af4dc195b2418c581476d8e121db26bccdc1295a161c6bc810715414f8e308967aa31f0bf48c753b1abb22bf29adc22d04213f7631083db15d91cf633087d10cc911ae5668abd107a2b02073c7e901ce33bc2da948e81cf1cec3f38cef0e7a1ccc38e846b0d26489c2359699136e039c6d4cb67167e2d745a58e4d1641039e23589b71da21f6c2e1969912a6084c5d58da92c56498407380fd06760e4c3fa89b918c64c049ad8fdd2d754d6e8fa8b3716760bf48ee5301968e2b045538b0319762c526d4ced11aca36a48dc85ed26024e7a235c36b1aca37a48dc92c708d617b45a38ac10dba4c02235d24b08d54c065a38ac116061d6cb1f52c7a73e2ca28dcc7f318fe26e44df8de71076547c3ad92c7160d3a6e3ad8814977b2c3c57d8b3f177a2aca6f4cb5d2aae37a474d4edfad162d1a179d14b05e63b7a0bfc17f01253e0e5d593a7067511ae57f8b2d2a522bac594831108d53bde99a89b4974315145d087c69c27151460a4c5f8a8a317a665c4412ba1324e00a87731a9928762d38d288ab31ee43f985590d0d24d64d489a1126a25bc5c689d7261a215c08687b90f7646e47098ef710a502362e18f8302c628740ab8b47165a2d9c2f68b5f011a3cb43f48b0a811b058c0468b1d143a2cb40ab8b4716ce17b49ad8c9315ee2d7c5ac8da516762a345288a0f0c3a1894313859701fa1fa45858bff19961d944294ccb994e2ffc66589b29927058c5ac808d163a28745968157168e4d6c6d28b3b26022b845b38c9302c62d640468b1d143a2cb40ab8b471b4a2cec82c85ed1e5a2c2c1f695590c6a3eba6d2c6211b4a49da9add30115c22874596816302ae2d1c2a3808d163a2d641e783d5292232a45858d0101fa048459d84650c4216345fa9670a603058c50e8157168e2cb45b385ed0a8e02345ac8a8d14a2283c6ba89b91bce318c4308af706da4c041e783611f3a03f459d862128554c065078a8d16ce294450e8b2d02c6055c5a3854716b217b46ba89b91bce218457b89b3186a41ac4078b3b192718747d74a1da16e0234649813291734c5c03c413381e20dbc028931702664c0450e844f236a22e419e5301a3a637ea099d68306de16f471781d32b964e3c0994c938b7a324c9808b7315c1324e2de836d0fb6324c34a90b7258303c4a294c939ed620645a88163011a3e3c59d8423163a2d6464993db286a4b02649c08d02c616f41b687db16ce2d447c78b3b0fd2324a7c7c1212cc1324e649861d0c423e3a649cb1d16b2119436a8b0b07aa4d6c2a69277138e318c6f1858d192659da9bbd37d1f5d4db62de87daa6b71f9c5a352f9848a1b5c8a74d519aa23d528d3c66b24ee04244e38313062a379c6f183532a06345a82ec30925f1416e8e1832c811b52cc046438987120ce2256c36d0b8a048482c92611a524ec2046d12716160e6c0b1813520b62c2c1048ae106de17140b18d3b095a2d1c0468156895b449c3f7929d0b8a2c2c1048ae11a7612b459d836f0c423cb42f485ed165a03c4b22857b096a4c5a256d12716160824570836f073617140b1813512be416c09091a106c234a493082511d3a55142cd84ad2a2d416e58583d515922d645468a5115ee547c18882451bd623546f387630eca23844778381031a10127c7c0d1168d20d640c85c51965058e0b1892d125230d441a91a716761a8c09a8a8d14a220645b38f8f165a4fb460a905b2d222b2482e87eb168e18842f6927707be4b0a82ec92d13722d440168a1b126620ec4948c35151a29445078b0b2a2a0f541cd8f170bea18ac4228b9910a2222c17881ed080d416e59689b915c20eac89b905a9f1f20d440c8b670b864d6c5708f8f20ba2d429adc1631252275c8d38b3b2b620dbc1a080f100a22d1c993815e82c720d49808ae12b620dbc2e18051235e4c0457095b106de170c028969116a220d440c8b67163a469c59d8b2d27da10d46dd85650bda032c5a3816302be1fac0f981f12c8a04cc00d8a18a64f03f48fa5301863a42da044c08701121d9a82ec6fb063a469c59d85bd19060db4a48852d2b762d9ca1c87eb24ee2d1a7c7cac9043e0c7429691a716760eac3f58b470c423e3c57b9439190d3e3e33b91310d9e396c3f48a4e906b48448d38f8f16a220d41b78a0f14a22a3457b83db15c20c24564821f1e0a41745b352f9843e3c12624cc491f9d3fbe37d8f4d1f1f302437d8ff30b7a32c47f78f8f0d79469e80185b1216e32cc02891d31032469a8e9c36f0b6246be94086591c5d469e85b895f0df62d9c2d88a3f15ee2cb41ed91a70bda2d1c3f58b0b06220e6c8058c9528fd469e5b394b317ef2c2c5fb9514a16f52cc296505d8fca14b2782d08f07563c1282dcb470fd614b2827c01f090243d251fc36d0b623ebc5bb905b147e413a82dc5b116ee120c7d781e32ab10cae5e3832b2b460d749ad504fa6ee164c75a503783c62f1a4eec36d13b9400e3818d089eef413c3474f6da3461b1a7aed47318fd342685b8d089ea330d4b324f498b7e2f92242c4852b113cae20d8d689e371204361433583620ae419a83c49dbb) (ReplayFast.packedGroup 6 0x29b45188d011ed61f5456892b9153e2ae4367870b1cbe2de457e872922de2c244dc89c7211e35d49188eaf07ba2df45cc85f3106b1f9c5814675858a00345878b0704ba2c144f78a6d1462168c9e98b030cea20749858d011ed62bf4a3a8ad125722a7c55c916f1cbe2de44dc89c7211e1ca46ba912f07be0f749984675960a2c1c55c86d715ce09745838b05048a19d430e9181179e116c07e8d1712e623746b283528ceb2c1c573824504ba168c582867501fa166422d8d1712de27247444675960e2b9c1228d652a4a3a22162cc65160d09761628ae7106a055c5838b0315fe2c143358bcb15fa1b5433a8b010b52396412e8b0f0e2256ea72cc4350a8e003440e8b0f1a0217b49d68ad1064626e25e5ca9f0b7e3194006881d161e34042f693ad17962b42632c25d2d150b165838157160620d45828aff0686151c33589ef14da28c4162800d161e17b472c87f3143600b43948849173249444e3912f1d1259943138c64858b0d0c54f8aff0a8e2c1433589ef14da28c458586d10eb6599422a89c7138a27244e68e73125a378c45b9275131a20ec6878ed5058a158c2b080d72a96470241ac15715fe2c0c2a38b05106a16c47b48b070cd627bc5368a3115721154585800d103a2c3c6598fc715a13da641a85b1160e2b9cb468b0f04ba20747b44835960e055c57f8b03160a2c0433a8afd106a2b9c1b68ed704ba5a345874835960e2c1457f8157160619d457e85c50c42151c3358f3f15a20dbcaec8835161d576612e870b103a1f7a33ac6210cd61b545d686750bda1d6caec8b0ea6271f8c581451d8a86026c28e9312aafb0c241ed957c9db33a3476c56b9843258044114a8fa4862a3a65ec75b19795ade2418594ad57145c1648850ad1759dc58456838dce1c8c10e8ff6acef1f845875257809e3fd46f9847b0c964b3a72ccaff0bda151c4dc892d18c61584211843515fa59dc98592571cb22c02b3bd30b0c422c02b39c637023e3372b38c5f701ae376a389c7c7134632542fa871318bd4d0e581861d26854dfe9bf9669a41e4c3c5cd565fac923abc5cd4b8b8e460e9c110918717153abe1ef8eaeac931d841ee880cac8b2dd464b8b86ac7f4adc3f955318c3a164ca98400998820024934562b861e034c19456018f721ef47e255d9801a2c2a216d0130d121a1c10c842caba333bca7153c78b3e33d431785ff298a4f1aae5c0ef0e9a1a6422784472b9601e21aac9b91366379c61a8b89196e0d52ae7c1dd0191572eaf180e4ab9307849b25587808205dc064557b8b6e15d481c80e4aaf3150c28d86350b29555e22d8eccaa97018cb245537868659a24a3c0d7128d54d61a19672a7f30c24ae441139da2044a6bcc57d1af1193600f864c92d319ac4b450cf8dde5b1a0c0c6d127f103ae30790ce812703ac049417d82fa024a0bbc1770125049e0c0809281f3049c04940e181c2024a072c0e50125038e0718092818b031404940b38166024a00ec01d01f1061e00e81868037006c0c3412b803604aa096c01b0259044e5628aab1632044c5ac51e5a3ca2aeaa81cb67159a044c59054b19582514e2f68abca6f7079c3304ee396e23b8c3e24edb9dea56944064e198a8e17ac2188e54851f18448de81ab051d1cee76d873b19de1ccc70c859f291e39a270cc73b01ce2da45ae87330e763bd43f38cef16622d9c36c8b4b152a296450b818b0e3a1f0c70c89a91342189c312898d186a1e2c3c6914916fa455c5cc82f91599455e2a385eb09c6395276dc73b0fce2d2c0738b690e663b6a67bc0ef0c2233da76dcb3f16ce5aac5ae4ebf8c422bba6a4cc352cfd039e6e0876d0e661cec38e8ed10fd2039c5ae8ef51f8638d4aee40e78e6633bc3f38d491b821fa4073873f0e3a3b6c9f191571d7d3b6ea178edb0c424c9e56c820916053afe00d85b50c2246f475f953723024dec0d5851b0e79455e39987e901ce1c7430e8edba66a3b6c760c80b1e2e455a75fc5a314861a443ed4dc18e76039c3998dc11cd31fa4a184dc18fce039c399871d1b822b8456c8add203a2ad456a883d13762634ac14dc19a921f9c399871d1b824a747348ec11d7e2abc9938b469d832d0c9938aaa9d7f1c2494e87e719de062c39d87330e3a0824a298ebf0dba2b042358a990bda26e406c83ab125a232c1968f930acd3afe3ad929d170a0eac7f889b913663b0475f8a6113c628945608a99125a30d42f680d90ace44bc40684e307be0bd2a29c54725054c9e06c96269cd3039c39987e928a93706399871d1da237045968b291cd22af26e0c7331da201446a487e719de1c746e09453107a26e46319327041251fc73494ad8fd22ae2a3fc08d155d4c9e555836d0b8607cc7058161264e2cdaa29cb47158239a45a14dc18e3a1f9c07380d92c4e1fa46e0542b819649a2917cac12af22d0a703c95316962bec8f38ab3245e2cfa6dfc5ed1b7d352639d871d0e661f9c0738d491da225dc70387e91ac9381eabf8e07141e29445468b5915c22b2457b82451aa1381e7038acf156e2bcc734c75b1fe1381e703892115b9381e5c28e69075626cc07e9575186a18744068bcf1d3525de76891b9285655fc7038aef159e2adc4bb8aea9c0f381c80e875b061229245428a07158a4b1c9274e0798fe4b1c7038920a8575694a1c942b291550e61ed8acea8571d6c1ed957b156d))) (q (q (ReplayFast.packedGroup 6 0x2bfc41a8b0f047616d45f28ad1161627bc5368a31187e2c1467096491d5e39642f485f30be227d43ac875f13822df412a8b99052659ea670c23b0df6319457f8ce1153e16d45f28b0b0bd227248568fc19f1e2bf2670cc6515fe20d411d85b517ca2c2c898968d15721bec5878c3f160920d66328aff0bd227bc5368a3115ce3f0440c8b0f1aca20d456896250196358c8de8b03160249dc92a8ab8906b3f0440c823b18ca2bfc2da8be5106a523c67086fb2ba213dc9e387ec99c308ec6328aff0b6a2f9441a85e92502495cadb8a9f22ee108c5738fc1157220645878a6d14622c1495b90fd278e2c0c2f985f119c2271c7398de70d0e1a3c3dd866d066e03fc92f4ce1a2ee46f42da8be51d121874982959d272e53ba41ac23b18ca2bfc2da8ab91f8220645878be5161627bc5368b0119c212344e98b05231a2c24519883499c32c045738fc10476319457f85b515722f9458582fd1aca206458789ef14da2bf409995b7153e51640238ce11606457c72280cb0846050c43b8875122a23bc7eb9215146e14cc4a54ce199c228ca7e0cae70476319457f85b517ca17a401787d515fa1b3c55c937702662a7cabe94590ae2108c023948f0aea4614065852f1f82050aabec5b522ee523c8c2947b89f255e29bbcad12d1608ec6328aff0b6a2ae46048b0517ca30fc58553678dea39e2989c7e12631485e573823b13de29b45188eaf2c92599490b8b7d0eb21b2c4aa52a18e4e515a8e9c95516f93e3e0238ca314fe3e4c20b4f5193762724016965e9e474c4c5874ed98aca4a840a14e3385fa38cc7bb87f50ec208744dc8b9918c645745be4cc3847603e409482550d8a4d945844c65ad1617b472c4c0d8c52330a5d2cad1125a232c65592490846084c34e92b884bb11eca3d423b981a2bfc0ab8b0318ca3b6412e823b0e122c1c2df875b174a34ec5738d652cca271c6f38de31bde2ae25d2c25d04761c245838ed90eb63c8c54f8c0d02ae2c0c57f89ef14da2b4406c8ba51602265458793351aea2ae47168cdf24a626e44df86dd05fa3fc41ee87bb1bc620ec8c8884f0e4a45e43594ba59afe2e94b3f4f2384760974791870f15a13c8e55c823b04ba4a745738ed91ed22c1a76ccb0b0476382e40e806c847730340ab8b0315fe08ec632c5ed2d1508ee76c8b0b18ca2bf4606815716062bfc5838e0b06d63c8c11d8393226e2c3c40c87d91c9a16a4580423b98ca382c1b58ed916162bf46068aff02ae2c0c2a3825d160e36c419d8213045a032c55c926104762a7c0908e4d160108ee11d84169e4726cc61a89b91a5631941b58ed916162bf4606815716062c1c3ad967f101a2c041e78ca920b2376454f8ab90426105a705ced9161631946068aff02ae2c0c2a38b0715a21e8c58793351aea26e44d989bf125a30d441d8d7d153e2ae402882fd081659fc0f38e0b16013b666328c0d02ae2c0c57f825d001a1c1458785ed103a318489892d916022a7c5688d1d1afd319657e8c0d02ae2c0c57f8b0718ca2c046b28da498cb2b9c63285c304ba2c1c9988b0b1e463b645684f2398ca2ae412e85c326622c2c17e8ae7160e091457e86e3026a30340ab8b0315fe27bc5368a311bf620646b28b0f0eb63a1c6fa884f1d560c541898a1b10aa211422f882098cb2c1c5738afd181a2bfc0ab8b030a8e09744f78a6d14622a7c63285a926622c2c36d8ab9008e09146e388a31882325458487e1161e17b489b83ad24ce19cc18988f898cb2b9c54f8afd160e2c044cb8ab8981b097458480e7181a1c246914c0d84ba31942da933116162c1c55c86dd1612039c57e8f23160211947a88c0d298639345814c0d8846084c34a9131153e011c60684169ea33c8c5808afd1572474c568957d10322c3c99a825d1612039c58385b526622c2c3ad86dd1c8a1a7c58182132cfe271c4658de3230e1262791d57d0b6a31947918f8f26ed3c8e57e8ab923a62b44abe8819161e4cd41e3825d1612039c63285b526622c2c54f9659089e111cb3095791ea204a4791869b2bc6084c97d8417237a228c0658a929e471f9c2da93310f9e1a5418292fb26aa46f40d586610c6a4d9c20e82871e461c6a182c283057e084416d8304a3a70974abe8c650b6a4cc45858b0706d6274c69d963115fa014473d8b031c9a2c048e9935500ee08bc2f295791b620cf42239661055e15bc049812904223e2c12886610c6a4bcaabec25d18ca16d43ea8e7b16062ff457e8f6b0fb23404583933116162c247268b012cb2113c22386952cc20a3c03c8f5106b64d0e1418210a6631c145f14fc7888e3d4607c966098cb31945858ab915ce3f1c58386dd048a09742da89d315fa04cc54f80471b8e3d444504fc7960e2ae45738c6516162b447b4c75b2af931966328ad1103a09743828b0715722b9c6428bfd16022bf40998997153d31960068b0f160e2ae4573824515ce27bc5368a311aca35425e5d6610aed2e5636b866b19e236b46e68cf119f641ec91a9171172919d6211965884bb0b1440e825d0b6a2f2c5738675001a2c3c5838ab9048a3da43858c650fbe35944e392551bce2b441b787989ed32c1c5828bcb15ce19d4580866b15fa119442b89711186200c72cd3d316053196162881d04ba2f2c33a8b011aca3a2493b9342979709742da867516020b14583825d103a00345878b0513de) (ReplayFast.packedGroup 6 0x2e9618483e892c71d8c61347fb87b6423a346c62707be203a2afc765250e305a1f9c3ab226d092633f855e847736dc2b08ba7238500fe01f8963161e0fcc5d287fb256e1fcc4dc88cb04761a34573824913ba2a7c3818aff0b7e34ec56892b924912f0e40c802e974b2e944b1c81912c609225d2cb0f04921a34573929d153e08ec381803f15fe0fcc2df8d3b15a24cd49d680d91372494c49688cb0f7a159c3d1cf93249109263468ae70ff62c2c1f9823b15fa092451f8a9f0b522ae43d186fb132a34ec5878f8f13764eb23d1cafd0ff62c2c58286e7007e2bfc21a87a307e624f4b454249807e2bfc57e8b010d1a4f9457387fb16160fcc11d89ef14da28c4124881917a22c3c73a8b050df647248988eaf153e2ae4adb8f8f125e26ec719806925421fca124c68d15ce484454f968b007e2bfc57e8b010d1a4f9457387fb16160fcc11d8e75160a1bec96c8ba50491258e017823a8f471eec3468ae7007e0fcc11d87a3160a1bec4b193d316062f0c58089950b52566c5878d3b266a2f2456882131a4d2f0e11d87a3160a1bec4b18afd007e2bfc3468ae722622a7c3dc87fb16160fcc3108b090fc22c3c8e4880b0eb23dfc22d8ab90b0a3e3c49d49638f462c143468ae7253a2a7c11d86fb0f7600fc57f83f30b7e56ec69d8b0f15a24cd4b1147a38d1a2b9c3fd8b0b04762ae43d187030b7e56ec69d8b0f187e2b423d1c03f15fe2bf421a867716121ee43fd83f30ac224b44dc963f2ced1a3634687a3007e2bfc11d870315fa1bec58284350d9e1fec58583f30f72151c49e8f228f4700fc57f823b0d1a1c0c57e86fb160a1fec58583f3161239d4b3b468d84761a3468487a312c62c3c3fd868d178608ec1a18d65153e2c2c01f8aff07e627bc5368a3115fa3f048e48c8716121f9c55c95b71606189c7194fc1807e2bfc3fd8b0b07e608ec2a38b0315723e3c3f389bb28852f0e3fd8b0b007e2bfc1f9823b160a495c57e84350dce487a346c03f15fe258c54f8b0128b20d0c9f287fb0f462c3c58583f313de29b45188d65242e1a348e48b0492c72f0c4b18ad097872f0c587831d0ff64c4a7abc5c32b752f0e1f989ef14da28c46eb8ab88ff71fec5f2823a8ff716fc2e1803f047603dc2d48ad127ca2f0c11d80f715a20fcc54f803f15fe16a45808d7f125a26e449988d1001a2c3c99a92490ff6084cad3403f847600fc091c5b517c900fe11d8123007e138e22690ad2be64bea01fcab9161608ec09186fb2ca6138c54f803f15a22c3c1f98d751f8226ea5dcc61d1cd9048e01f92b909c62ae45688b05153e08ec4f78a6d14622ee411c936111564d0cb428b0f262e26e49b38f5715fa048c8b75367903a2c2a5dccbb926c326fc3d19317807e2b441f9962d161d2ee601f8ad104764d0c98b8b0b0dfe2ee29a1c8ab09c62a7c11d800d1616105c57e87030b7256ea5dcd0d11611138e01f823b0b7a138c1b68bb919062b445828b0b15724c4c98bcc3f161d138e5738ab9007e2b44b4583f313de29b45188dd6807f08ec01f84e30ff356c409944e38f4608ec07b87f923aa00fc58784e30df63d4498b873f16114c5e01f87f923aa08ec07b8b0f09c61bec7a892f30d3a113c2da948f00f14bce2da8333045e1a5c87ed2fb0af53d4634d94e3045e08b49f14e3385fa38a445188a11946325461a88f10fe659246678d11232250da714c0470df6105c6e3821304721a6c4e0871d19c31d6463f44e395722c2c17e8a9f15ce155c1f989ef14da28c458292b70dd254544dc89bb137e39cc6958de7131a20eca908e79232214343ff9493146e138c75d8b99008e2df41208dc689c714bc1f9823b0a66138c57e95cd1be61eeca2d47ff87b207a420447f98476280457e80f716162a7c01f83f313de29b451885b519061f646b28ab92b6e206417e8047161e4adc63f963f0ebe1d844dc89bb137e34ac4c6883b26d24d9c20492150a664d8201fc3f304760dac07b8a010ffe33842b680f31a02320cadb90fd1c5236c41c98801161e4adc3fc89bb16122634a0183cb2a42489c157803e9c5308ec1b587ff19c215b46418d0101ee2ae45b98a9f042608ec5008afd16160fcc40c8b0f082e228c64a963e99c308ec5b987ff0b6a0dac19e833b057228046418233003e2ed49ff845296e70dac5008f6b258246dc02882b9262e01e440c94028fff1ffc2de8b728fff16d43ff4c6586d60d7c5f481df25dd2ed61b5825517691ffe11d8d010ae215dc3ff8c6501260954661ce4525f61fb4114934298cb08ec1b58c831a0215c43ff8b0f07e603dc95b87f3137234ac54f8a0115fa2ae402395b71616319411c8dc698cb34041b5835f17d2077c97784810c8646025dac35f17d220d60ef812c87e70fcc5808c6515fe16d441a8cc31a022064587823b1a761bec5828be516161c7c3818afd0d9e2ae42f489ef14da28c42b8928108462a7c58487e7160615342f985f117a23d447198bb507262816714868e87e7319457f85b5106a330c11d85e922ee2c241f9841b2302166431a863726ca428c97943f38b6a34ec37d870322ee43f48de836b0126114c502825509f20d7c5f494ef07e60b8c9b2871a998708ec6328aff0b6a20d455c8be5161617a456887a3161e338461f8b01160a45dc37d9039272a113c18f8ded2af2330ca778bc71cb333441b34ce198ca)) (q (ReplayFast.packedGroup 6 0x13b40ed83dd07ee115c709922117c21ef4ae98f9b14d5115e6e189a3192a35d427686f71352328c8a39151075626b441d89a1186a2454527878110a24d8447f892300b2286c5bd819923be087c20582671df50fde276854d0be630549b041db99ae1fbc1fb4155822a2ce422b8153149e03dc37f8adf02aa4b34254801482ab293c37f84570d86293c37f811502a6123423f881d17f10456269848103b605540948367158e1afc75a811508b6115c0a9924d02520d9c11c8a4f0e3a2d846e189a31352325465189150fba2ab482c8adf07560f54584812701921fac0728b45226e2caa3eec6f7008e09c4785849e82ab04540ed84d30906116c0a98a4f19a200541b382c101fa4ddc09086cf0dfe2ab45b08ac7008e370c67489a9134226ac48a8c3519ce127c0a2906709ce31cc0aa411583b6134c241845b02a6293c08a8cd1002a0d9c16080fd26ee048436786ff155a2d8456380471b8633a44d489a11356245461a8ce7093e333c407814509ce4fdc0aac19526c10456094924d09a612040ed8129158e3ad4059815316c2370c4d08c35101e18740aa8127022905565b08ac702a6370c4d08c35199e06e44d6883b13463254a218a5f0fe213b40aa41db89a6120c0a98a4f079e250400a83ed03b61bfc5b08ac70fba370c17889a3135a325441d94430fe2100a0edc4d30906250400a81db03c604a41e7848102a632fc12a8ac70166045606480cb0252165c0dc857d068644d4926859f155a2d8459587c719d2268c4d08115188230d44369269199e203c4a8862c997f115c3624941879e115c160825707d61b143eeca4f0fba1bfc5b047dd958e054c6e189a3134226b452f8c95186a20eca218ccf0fe213b4ab4936089a7115c269859d21461b0631a86370029134e5278457158e054c5f38b611b8626ac67389a91946268c64a8db3184e2ab437b804701fa04a407c81450d9a428c11c8d59002a09c465f915907fe2cac269865fa26e2d1222bca4f2346115c59c81290c6e167452786c116c2468c22b8b390252197a360ca4f2346115c59c81292499115e527845701ee2b7c8d181530953048c5958545091a0144254811d0b860db40f8816088af293c8d1875902a62d845a786eb0f86268461a89f5168a1fac5b087c30372115a25ec0471f3112a65958ac7155a004c5a743c99de62d120a9ca4f1636054c155c76f227d054e58d8a4f02a611d415596090952013a155ca4f08ea1c043618b6127a62ce43ac85250b0a1f1c5a287eb0979054e5278b1b0e020aac0a991a32b5a00520a9c153009e0f2456f86c10fba2d844a08ac68fbb582452746c1949e1c049e98b390fd61b0c5a287590b0a58245b045858f8e30dc4fa43c9949e1c0447983c901ee2d843e389a3188212f409387eb168a0324049942b165512f60dc93d31672115e56389a3192a510c27687f1135a20ec4d08c3516123c5c1ea862914be055620182f126c1054e527870111e6054c07183691431054e52783c902aa1c0447987dd06c20d9c1b6825716c200542a085c103e212fc0a98c570fde502c2f495cf0cc105560aa953b06c1055638088f308ae0d9c12b8015024e03240aa815301ca12f222bc35707da3db2155cb1b07922b1c52787010e3a115c2a084a916c216141b48adf0fba3ad41b382570d8200543d8830305560ad44a08127072125061d58b4f1fa22c223eeca4f09522d842e085410e021c743ee91a325c600523eecadf07562b1c0f881e30cc217a464d86ed169d161652784a916c217042a083c9158e1c0438e836106c61b0412a8d050f6240dc0f883ed05de19840ae85e901c65abc99a86ed193512a640e836d0fb9115e58d804f149e1c742a084a90b0a2d846a085bf103a048c00a91ad03ae4e6c22b45858c3a116c1e493d316721f1c4d08c3513ae203c2c283cf0a9a0d9c5a282570c660052254ca4f0a82013c556845b07924f4c59c87010e3a12a45b089410f620bbc3e389ad1076357459585b325e20f3c75a836106ce0ddc12b8093278a0c0a978d30908122d140f385ff0cc135763e389ad1076151491c8ba12ce20414314871326c20f742048403026e1fc46ed49418792197e3ac86c106ce0f3c62944a98a8216fc40e81230cbd0f269e98b39149e1c0438e83c908b611e423a8941009e12a45b08d410b7e150440e812325e2197e8d68d5d0cbd12a607e87c7247226844eb858b0c3a12a24a0c11d2b520462254ca4f0a821c042a2854d16562d142d985ff0cc2074cad494a322bd0f269e98a4f0e024f8c08e804f0d861d6407e8b39149e1c04b04894109522d8459583c90846317c24585e9298a2d129f1ca4f23463c7a9e9ca4f26ff1c0423d88f327a604a49bf53d388f6169c2cc53c7abc2580a9cbc60d1d154dfe8d18f1b01f14dde2408483025256a407c4c9999321f1a983c48109064c1a9b3d1a30f614d865a7872b2abd4d0e5a7872b151259a45ab40d58c56035298bc81d1ed5076698b81d900354c5e06381d9030d4a86575883d15dd4a1e595883d1689487e2cf96b6a42f21144ec82210d1d3f9e27f84529a5b34b43b18fe6a387268461a89a912de4c3c4d6883b26fe268a7e0c5f10fe53e4e03184ed09ca10b47e794769e4710d437587b9185e35ec10f822104323efc41f884509da139c2b484a101b20122719c7c3192e02aa613c5ab16ed) (ReplayFast.packedGroup 6 0x189c5a281d7155a4f5c5958405086a11663f8856083af02f41ef8b4f0e56297c0eb40bd852e05445b089a1186a1f342468115278e4ef44d4896f12c63bfc4d18c95017a15f4254936100a60ebc50d87f7165617cc5a2885b0c5e167ca2e8faf08b22ab205ec4af091a04540a88b61278e0a5c9de8a0b09522ce43e184652122268c4d489a12432408c48a896f186a275ca6a96a309a62d3c75788471de62df405e88fb104a1324214885c89a71adc16986b2895f04549de829702a22d8424693c70abe1f0c4d4896f134230d44d18c950952258c26987cd095e1fdc15383af26c20f7c40781d70c3a44d455644af82a22d8414b848d022a4f1c9de855f0f8626a44b78963134230d42578b450fe21f342698eff135a20ec2be8f5b155a11648e8885b10db0f7cab4455f891a04540a88b61278e0a5c9de8a0b149e1e0459c87c308ca153c2a889a31352268464a891512de30d4a6a8eff0d6e2d3c4b18eaf0e563eacb3483af23861fda269c15116c2123408a93c715ea1f144d6883b13422e3461a89a912de1ef414b93bd095251cc4b183e92406297c688955e895f12a42f985cb1896203c1ef936088b305445b087f1091a04549e387c5135a20ec8e893bd052e26a44b78eff1356339c4d08c351416293c3c08963169e203c39583df03ae470c180c1eb033a355a176c3692369075e14b848d022a05445b093c7277a1f2c4d4896f12c63bfc4d6883b1356339c4d08c351346282c2548a4f0f022a245a78b992cd2157c45e83df03d2203ca7d840882a312340a88b3903ae0bb418084af155a11641d781eb28e6180a257c1150bd2124674591772cde5984b3392ce88b3075c57a8297158e09141768aad09a62d142548b4f0e5602c4a3987650ec6557c31381032a4a321a180c2ed155a2b1c02381d715ea0a5c2698b45141612a459585470bda251c5a7872b086a26bc5268a89108a15841898315125e208448a91f685db054459c8a4f0b620bb456f881d19650bb614b8115169e1b540a88b390b62075c57a93bd05da108c21a868516564a5c2bb88cd158e032c6518bd909224be2176c3ab052e04545a786d503ae2bd49de93cd1c11075e0a88b39091a045444c81d705da3ebc8368b7685db22644368adf0756054459c848d03ae134c14b8115277a282c2548a4f0fde2ab440e84ff08a61164b308c85095e1f6407e812906b21b3c30e863506b62b1c00a80470fda399416082ed031618449b08e8b00f602041ef81e90196423c43a813e85db01e4697830104fa3a2c17685e928cd13fe03a853f09fe4612257d181083612ba44cc1510b522ce20ebc1511672123444c8faf06da04845bb805102c2149c0eb9558913321b456f84d3168a054459c848d022a2ab4b2c9119165521b652787dd903a3402269c15116720454527871d09a6055a30fc5a306da0dacb2c44d3a33a31820a8c61f168a04540ab871d09a639142da81510fa9187e30f8af5052e119408a93bd149e153440e8ac710ae265c4b58aad11f20c244538ade8c3f1f7456f836b052e11942be848d022a4ef42548a4f103a229c6808aad158e51d42da80471656055c4a99117168a084c4a3886d0c3e188c9b0824318b921b62f68297175a2d3a3eec297091a045456394750fba00ec11f886d155a2d3c02383ab052e119408a93bd1416293c38e821f15122e54451891112d609cc24f849905de14bc3ac940e90db15f45278b4f262e04542469475158e4ef4595815712a6291c8e547dd822a1234a3a831d052e11949de86b712d633c426987dd155a3dac5a78b2b086a4f3a3eec115091a51d4563829708ca4ef435b89731156011c8a78b4e89a720745274457ac160a5a208c115277a0a5c77f8a0b26850fde2f98ef8852f04545ab41db8fd600fa08ac1db16c20a5c01f8a4f022a2bd409180f716561fac56f8b450612151c1fb8aad01b249a44948933110e23446f8867d169d0fde0ed8b61238a293a14bca4f03b62d8408a8af507c20a5c8e28aac852f076c5b08a4f01ee2b7c1d0812316561bfc08a8af5052e318459c41db822a51cc0ed8a5f0f8d076e62a81da87930bfc20441db822a51cc2548ccf03b601ec03e936083b70454a3987c703b626b441d8d1083b712a4527878114162e6449291df111621144a7887d022a2bd4643861d28e6333c40687c7134626a44d089ad11ee24545c6883b03b6021c041920305a60b243de8311062a0c4c5a7835308061024410817301fa1fc40f6813b020e2ce43168cdd0bb22c6c20886eb0941076e08a8af50f8e26b441d89a1171a26a448a8c870c3a51cc66786a3141612a4527878126c23abc83481cb07d22ce42048353062a0c4c0ed8b831635076e01d8845173222644108925049a477c37b8265093e103c25041559cee18b20a9c547086a489208ac1151672054c2548ac702aa2d8437b8dc3135226844d68ca3186a20ec75781db15be0f2403e82f107ba102452f880d146e0b4c1388a0b008e2e721e4cdc3134226a448a83c9186a3abc37b84a907ee4d841d78c9a8793275c2308457079112a63948b4e87ef370c4d08c351d5e26ac67389a9122a268c64a84ed07ee2d1422b9361143606640ce8b2b27ae355c5564457986a1bdc2308e1318e6127c595804727ae2ab20edcdc3134230d475789d71352245465189a319f6325437b8d75228e)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x8148bb91bd08a60ccc04984f92b865402102c5a92b3635543ed8d3b1032523c08785e90bfe190c30692fb179e114c07e81d90aee0cc41998093260a0fc4aa9803f1aca330c3f68239060a1c741e58205153a2acc1aa9086840b0c1c102958087972d9c5fb8af6860f081457d927d1b5508161a9835511b259d46518b21040a2b320a7c8190b52523c087814f26fa15dc7228571179e07641e581510e22487c24086bf002a0c1c04983eb19850f2e72285a9291e2f3c0ec930507e21c44183d2fb1032120435f80932aa6330a0a7c6cf103216a4087842322ca106c03b860d09f214048de919d0126053c30e86350c6e164c24395450d7e0c1c1e587e928024f6c10983ef0d1e518c4ae43ef8f522b0a1e5c3ef2bb61fb20a7c5a9291e2f3c44291d8821f16a40a68cb306de257c0879281271e03c432c86430c1a43848b29180821f05344af86cf0b5232cc40c836f011a043cb48952f00a2055c683803f1aba35946f4829701ce053c1e5822d045e1a54a7a807909a2108422d8b950eb21d6c38d8ac515e60e6c13a94ba972b37a4b3289c7138a27346f18c9510762e5435c924b0736350666f913729623fe457743cb811a05342d48cb31032043cb48952f02ae0144683803f1aba35946f4829701ce0f2c1b7833887970e4c1e5822f1fb20abc9ee871b0eb2337ca5892c71ea635026aec36f024232a48d093e924e5341eb4885a919660dbc0468a1f0242053a50fc7e9052f2bd4a3994352782271c6f38de316ae37bc563410f829a16a46598819021e1fa45b18297147e043c046813510263b0c3f58a1f0bda46ca50fc71f0fd6287c0974a4b9fee366c2b34a1f8fe61fa45638b451512293417e8df490271fa45a7410f821e0a5e0a6871112bd043e0a685a919660dbc0288a3f007e206404685a9021e4a8c5aa8af11e4e0a5c477410f821e0bf45668ab7173a26e414bcde7052d043e6b281350afa043c1cd927d0732296454a82971bce23bc4e38409199e452c83490e6852f41e407e814e821f100c47788ed11d6379c64a88e1186a2e7452c8a9515f60c4483c8eb707d2043c5c4414d829a1f94989410f999e043a0a6c01d095e053400e8711147e1b3c046946f052e16a4409429795e22adc567871f1cbd053600e85a9132a44c40a6946f0b5204d400e89950fb644c40a6864f143e355414b88138b0e193c1848812943f287c56d8b552b1a204e1ed90d71709193e3f493da829b023401f8e8d1aca50c40a690870e3e41f20a6c9b9192a232c8058a4a803b02342d4801d0faa44c44098ded2b36120c535864f029a190c97d8597023e341ca7a414d8b521f6cacd8ded09063a2c0a680ef01ca18dc9aa8d07802a08acae1464f803a16a43ed808d2262204cacd8ded090629ac68387d5132a0144ade8bc9136208ac105830713823574a778bc72bb61fb40a6864f0b26056c7208e8303620e420a6c5a90b2e053439e4d5d979208ac3218d690b2e4ac434c8cbf2bb6140a683c5a90c5e33d40a6814b0e7a457c7bd8d692acd204e76888131ab900762d48051011a007440c87cf029e04844bb4a0985620e424bbc6fb09fa204e3f4881290675694abf481395be2bd45638f6916ad13f601f943104120e6c419414f9a0e165a00ec6fb0d9e16a402887d92422381467a8597249a166430e86351a72121c00f84fd003a07cc0a78187240225dc34f8a0913620ae46ae87e90722204c56f8af5079e271c1848ac716ae379c5d749778e3a1d344bb401da4221bec367815b0cd217a40d9801d0c1e357437d87e916c64cac40944fd8a8613f403b8a089c0b16a43ec814d1c0a187427d86670a364b3a702d2110df61b3c49086cf0df6484407e8d5d025e0c246b6d3cb138e379c92f4d5d807e0824490cadd12422b3a6acc9971559350657785ed15d532fe175912898bb199c0e9859697f354ac2434be1924a14da5eccabf231e2cea5cec71f210d2e565a18941165129ae6b68542949f3a4c3434a2b992a421a4a0c5ed194d24ce57a87e115f5243635e890d013a026412995bf2c0e106c7d2490d9f221af2466c5ed24cd226645290ca908f2b442c3c7e915bd12a656d8ae10e3e421c4df883b06f22b842548ab4895f14b401f943120fa1c7c25790868abf39cc49686870aca033c8f444af807e14b41048ab5137e20ec254d3351d5111de6de8e3513e9115e6788c950d0e1fcc2119662852f04d41b78ab71cbe28aa05eca4f017a2c6c14b8b6108ae2ab423b8e0515e911de5a78a89149a282c1ed847715be41745634477852e2d8422b8aad017a2c6c2e28a4f0e160b2a22bc135017a2c6c527829716c21c2c08a871d08ae16b440e85411a821eb40278ee50efd115e14b8b61149e207414b8b61022a04d405e8b1b149e1c2c2a085bf009e3bba208c54d0c4604142c340098bda002214bc7c1052e04549de8457134626a44d08c9512de30d423b86cf063634b45a2868d2512104223bc0bd1636293c2a08457135a20ec4d08c35135225bc4d18297022a4ef438e932508ee34b420883df20d2203420487591bf911de22b89a3192a0ebc3fb85f3168a243452f8456879341a41e4445788ae1f0a0ebc63508ed054631b9110817b12bc246811502a22d849e38297277a282c3e189a3135226844d68cd7188225bc61a883b1dfe02f403d83df20d2423c4078b4f15be) (ReplayFast.packedGroup 6 0x17625d4cb1b086a123c5958ef317470c1c59c4b958e0650d2523c5b5233a1f6a4e1ca49150a281c579948b20b925de2d492cf0b3218dca95495f8df6413a490c6fb0d3123a60658393002d2216217868a8c7f0ec488691868023168c31f80112072528c2ba463f8b46165c2cc85270c7e1134b3086fb206e493400a9483088518fe2d185970ae218fc26cc5a30df61c24b2c4011802215dc5218d2f2945004622380f900221fbc4bb8b5e8023111c22784d90fde111c2f492fb0c2218fc0089180908f0cf41178cad06751ea6b3f8de51a1d1e863af86251c2d199e17292d30f6118663ac87891e8a1b32281cba307822e8c1178503067d16be223869e8a072e8c11786190e9a15bc34f44c398b60cb222acd430b5e11ec84986fd023e16542959370882331bc2ce43d7956a02b457183d715ba1b845678a9b0f8a26845c693b315a210443f58ad8882326844eb8b8d15c6091453289e708aa2b5c083854d247210444744455934230d46448ae3135225bc4d08b8d08aa03f4370824507b60d343dd8c3b0d6d11561228dca87af02b45718a9b159e2ad453289e7145244241eb845515ca1f1c4d189a1135a310464a88f7186a20ec2818ad7287216048b48c870d1a333c52f8a370c3a199c07e834f06a61ef418a824110962df44418b99104a05cc2f884c30bb1199e53289e71452337456988cd18d62b52281c9a113ae133e08391f488ab0f5c54d8acf08aa2b5c6d396ca88ab02b457184cf15c22ad437983d722122a6c5678a65145250e428185810eb21d843af8455135226844d68ca3186a20ec407868d0c3a022c44b866715a6011c20b93691b8e089c11c86770e2e1b12333c47b19ba47c436644cf87ae44240568ae3156a140c567875928721e043518a65145211544d08c350d1a133c1698d6e899f3a5cb6544559b8645b4569909315b50f5e0568c6915c502b6884837107ae133c56b8455015a2b8222acad708aa1e0433385a319060c1a333c5c915ae11545698ad52d6a16a464187d915b6206457285ed1ce9133e54d8acf020e50e468f910888ab1c0c2df87da87af0dc41eb8455136e2b4a22ac3d715ba2a6c55a8acf132e2b5c2d49331203a133a1ebcab5159e2b741b88a9b07ae2b4c4cb8ad70b52199a1ebcadd06e22b3c55a83d715ae16b422a43d795ba2ad456d86d72a320f5c0ab96b5159e09140278a9b020e387422d960909510f5e55a8acf15ba0dc41eb87a10b72115656d87db0e16115457047a1959e2ad41b883d715ba2a6c569899715ae168c333c7db0fb2186e40e871087af2b741228a9b14ca279c51489c315a61b8c023899715ae168cb2c8c912cc21c1407e8ae105fa371c4508ca3171a4c34478835306a21ffc1eb83150626118a281d43918a5133e56f83712872133c0568ae1101a27244c685a919061f6456d93fd103257da267d439156a2b7456782451bd61fa474644a995ba2ad457086dd12410f2e3c083ab063a2cac5a28ac7151229345239137187e365417e86dd137226ec4d989bf19362d3c695898d186a20ec5b08e4f03ce06fc9dc95830f2659247168621225e51ac392852f0c3a2ce442885a91246199c3308535091a206408785a907960dc44bb87da8797190c9678819021e0f2c97d85031e561a7c1098aad082e2b1a1e5c5a90c86165c967810f103201dc03983cb01f2120420d87eb2cb2186a1e5c22b0fd2525c11c8ac705fa09c40238aac84ff04ac04d84431a71004609280f9088603f4008827f15c9004607e83cb0fd2004401f901d17fd0f2e1e58ade88870dc464143cb87960a5ca4843cba782271cad58af4802333bc3f4803f078e35942c7801104ea084c38d82bf0a524d94267427fab4a2bec184834f1bce271c76d880d16ba1d645b1935d19de09fc38d4307821e16a40a783cb060e190c3068611179e460441391630aed0c1e8bb8307083646f4087814f08a601d48cb94a32cc20f2c6aa8bcf249a206422184af237a032c8bb84230951110e31a8cd106c60d9c3e79036860f043c0a791bd01960f2c40c85a9259e166426886350c6e06c400a9303060e550c96a84430bbb51bca1844438bba2b0c5a78b5105fa1fa4221803e8bbb42dc280c345187e2b12221c30b072a0f541938cff08050c1e84e80cb0e22428c22187752b260e445b193db060e00fa1e5c10f0b520f2c96785990c6e14041029303272d14061e592cf0c6e18d400a85a90b32321436787d9029e043c1ad871107de184430784d10aee108c85187750f4254c2268cd2f232e52321f7c10f0b5245dc8de92ed0cd24e6cabc43cb8b5232140a7810f09a2032c1e581510e224bb424186bf09f600542c98367079e0fac01f83ef2d6245da1f7c5e90c1e2ea41f785dd0e3e0c1a268c5a922cd12a61bc87e927b62b1c5a7864912ce2344423821f292a0ca21e5c5a90fb2053c0878370860f418c254414f821e16a40a78c850fb255f4680860d25f6183c388820522ca120435f857701260ccca4b8cc2840b16a496785990c6e4c0ca9584530aed053e2d4810f029e4b3c2cc86350c6e190c00a91bd26060dac69d871104ae4ccc65f86cc829f20642d4810f029e34ec6aa8205060e17a41e587e90b5234ec40c956327b62d3c9de8b632aca115c4e243cbaac600fc6b28de9062241d48054307a2ee59bc8de42058b52053c3ed959b0906)) (q (ReplayFast.packedGroup 6 0x59944e389c5139a0e6c5ff8de7192a20ec963951f1a825432144c03f02ae09d4806828922fe37a41cd877d2a3e2cb45a3827911a91df61cd877d158a52c43ad8bfe8efb0bf484d940714ed0ade2d682b70b291c3e3be957089fb1c3c27e929d14b617140468e09138208e43f4803f286208241cd8ab5159e0bf44e88cd91d2d382652d85c5011a1d643f4803f286238161cd8c8c808743d43648f7f0e32010a27eca5b0b8a023494e87e909f932063848c809beb004401f902b2cc9296e3848a5a9bcb087c1d58d751cbe349c4dc872b061e0c34465905b21f136ae37f90d09b37199c6b4c30300ee3eb26aecfa30d79350e07888469a0f45dc745814b82965982474d13711d249a267fc53f19fd33ce3718cf320c933fe306918499871fa401f4cad924e14d2646c3d51ca608244e68ab510763e22637c5ed18b718847164c53807e08242544c0b813a026431e4bf78bd242b22e2c5c50aae2fdc629808d00224a7414b95b11815314e5a581570fd656c4a1845c596c6004494e85c51656274c605caf528e62b7caca8ac697ef004494e8b630bda51cc66f83ab0e1e2b7a5fac10502022dfa5d4c5610846248221dc90108751d563aa90be94572c4c59f8b231cea2cd23c1c36d26d918666058dc68597275c8fa4279992a44da008cb5f0c322d8c0088279165616f456382cb187e1e0c5a7427982d609e43ed861916c6004413c82cb063a4c643f58b450bda2b1c1b694731b290b2e0b582cb15bd1e0e008816b0c322d8c5448a0b149a50d43ac9691138244c456f823915ea51cc6a842798b860046563816b286a09e40088b2b155a18645b18a89141629343af87610d460bf43c183431a7616fc2d48b1b16721bd402385451746022c515889f079e20247cc8ca9114203f44eb8fec97473abc5fa915c94570bf40458b7d113e25546958f988f072ab40088b2b0c322d8c5448a0b149a1d7c3b08af528e60aa46f3878311da23ac64a8c3514362154a2e8a2b1332557a515c62702062d1483c81da8f0750d457a87610ebe29345058a890c322d8c5568011165651cc1548de70b0224b417e87ff1ff2464496f803f2abe1fac39285f5168a4b5c46686211636195692b8b3885530bf447789550ffe2df213cc011165618645b182790bda2ea45a2427980222cac5568adf01b218645b18a8914162934a1a816b0eb22b1c8b583ab2c4a30fc4dc925315ea2d3c49687bd1382159c12a8fa680232b1c3af8761149a2a2430c8b63155a05aca1a85b50fb60aa456f827922d626fc41d8b951096220c1d589b9119645c44d988f50eb20bf461f8d9521660dc48c88b4f28d620240b989c10fd609545a280110bae153459c42a982d650d42da87db158e0bf41b58af528e609e4556861916c61d64362823905524f6c5a787f30dd226e42ecc9bf1a56379c41d8dc706a604ec20442a982d650d42da87db06d62b1ca398279155a18645b189d31ea22c6c38e86f51c5232343f9427982d616d43ed8557155a18645b1875f0ec209e41b58af528e62b1c17e82a911da23ac64a8c350caa1e0c2ec8999875a444a3c1c18b075e1fd4a0a871d29c517665448a0b0bb2252a32ac7250be21fd45a287eb1d310aa696f840323221ffcaaf8e990be2195213ccaad0c322d8c5448a0b149a1d7c3b08adf07561e0c4dc89bf119620ec8b8899914562d142f88b950be6557c17a808b16fa4b7c45a83d5158e4c4410d800b04f20aa25cac3df03d24dd2515cd630196418c0ed49998f0e1c943938999232207a4aaf47838c322d8c1d5943502d61d645c294150e3a1e143c18f7f1ca2248422d869b1636108c1098ac7082e011c890461982d6594c0b58f570c311f5e22d8ef28c3320643f18b451656151c0b587d70c322ce43108b390abe1f941b596948c3339bc0b5d435158e28ac30c816b0fc62d1437d8b4f0e0620642da83070fb22ce431087e5007e3cd478b8adf138e0dbc6808de7155a369c57a4a2b82d61f8c5a294350df61c0c2a3854d17462caa30ccb2b0c3228ac56f8b9517ee2ab261dccf1188259043454bf7a86a1bec5a78703163610d45638b5f0f7605ac3678013008e2b7c3f2803f06222bd41b58d25072651ac17e840311de23b448996430f0a128230ccb2b286a1bec5a7870302d61f8c5158adf172a2d7c5268a0b15122d145638b1b155a10d430c8cf1188223e4b4185650cda19bc06788290ac2035c2f588488c3350d4563870316362e5455680470df62d3c21a8b5f0d9e228c48884a1093a116c30c4b9582d620644534a2b82d60c742afc7e526310e8e08281ce82d750d437d816b169e4f6c3a78b950d9e2d7c5b18b1b158e1d843af919d16561fac21a803f07462ab40878b392b3217d42fb8e99258a3ddc315821d2abd0e8e3f5803f163610d45638a891416293402383a3167218bc967845b093a28ac48843a3886a398c2a285f50bee0e8c4dc8e730abe5a0c42243a38a8a47e41d188510abe3dd431593d897531fac98c416ba86a1bec5ca86cf169e4f6c5af8b63158e2d1461f82fd0ebe1d8456f816b0fe61fd401692870be617c41c983072abe2ce41ef91b71d5e2ab44e681e9211905ae5af8b1b137226ec4d98e7318c6263461a88f51cf214cc5d486870d1e08740b585f30bb31a34aaf416b8cda1ee45448a0b149a1a34aaf883116fa247c80984c702d6) (ReplayFast.packedGroup 6 0xc2c18e8379130257142e78f3689e31bfc3b490d11f923eb403b84f105b60c0a408c29b0f0232546ba88e107aa4fd40c98b8509da0c2c83f806b19f63044866429b992a35d447083d527ea064c5c284ed280a0c2c83f806b19f60e841938027016e21344228897116a21f414d8a27170e39f40fd88110449289e5968d7328fd20466ba819307aa0c741bc852d2162414c47580870ec230d40ba85cd10210a6e64a8b851aea13b447083d527ea064c185907f00d60e8467d9405064e009c4268897108a032c2f48e8b17b607ec13482250ab61c7c52895eb167501ae67d8c9507420c2c05280a7053629d40358a9107aa35d420385e911d630d47738e8b14f249dc6b18a7c80d733ec02b805300fa01fc02a807b00d61d4c5138a6080d73254798871d053629d467d8bdb00d6084c211844d0d361b3c3e289a9122a40f214dcc95053638ea2adc67d20590a6e64a85ed1e6201f403d805311c233ec1d0830b07aa0c9ca0293f501a6156c0ba88f911062f7414d44158dee1272209c41308292a162f98c9a8e6b468439a8f9c8ad715bc2b5884694b70a8ca548845066e241c080903f24711d36403910301e61d324b0c66f0f4f0c5c44347a38e3e4e72365c12106ce095c00a85ab02a1065e0cb819b028d17667298c8b082d14f615c81b100f112b65ef951485531f9c008416782ce1c0cad8841d24ae0aa4235d0c503dd0aa625680110fce12b43af876100221d640b381312b62495c381841d091a0aa455995a515f62cfcb448b4a855314f4362823905521b2c4e389c51392318c64a898d09be1c7c41e846b13fe430c8c542a9966a27ec53c8a3d157e2a945998aed0e3e0bf437483db107a176415446cb9d5e1e8c52084a515de47ac36589ff14fa474a3d1c6210fd23a2229ecb3114ea27dc55e8b23164a2c9c575918d239912b60b381312b62495c381841d091a071c25682890a7a29d44fb8abd16464634593428990160a24406453d938e27144e48c63192a263426f871f1d7211aa26fc65115522bc46c28b34895b071c3f5803f1aca59944e289cd192a20ec5ce839b2b5d071e55995a515f62cfc4068107138e122c6f38b4b1b4e076a0b3c131091a055c80881c7095a137c40589c7138a27246f18c9511ee263429e8a1714b22a545668b5516962d7485a95f505fa36f432787930e421c8c2848535124624944288b990bde059c819453d9436215429e8a8116822d345618a0325465b442f686dd109e1e4c89c85d489bf40447e6875b2dae4e7c5628b43140e2a145248b4d0e3e137c29e44ada022055c5a38b670bda2d9c79683cba96600fa0e3c1312022055c30e81c714a2283c5468ac916a251fc5a38b6716b21b5c5bc866b0c42189c31285ed29d213743278851108a0f2ca4888090959193e93c876507ba399a26ec72912c24ad21e5c1eb075e180a0e3c61d026240440ab848d0e1e071c327939f158a2d0c5038a8514922d3437486270c4a1c7c29e89b9137626cc496898d11ea36f473c876110a22df44918535086e137499f96d70795193e098901102ae1d6c1a28b41158617b436e84ad2ac60f6c122880d1d0e271c3dd8de3199912b65ff803f06d61e9c2568e2122fe0f3c3278c7e838f16fc0988b5d038e51bc01f41c796aa3bac0e3470f952e194440a86210cbf0d145a5453d868a1c7c9cf87f289fb1fcc26fcbb3136623d42eb871f0fe626cc61a89b9125a202c4078c4b0ebe07145be88fb0796137c21784c6879757342b380b720250ade4fa8b388263296c38484fd009e010c09885ad0a7a0f2c68480e71cd21a6c3f489b1056e00fc29693351f5a1d6464643cb94b604c402184fd009e1c3c0ab8adf16c62d7c1e58b56826313f40218a5b0e122ef40088cd90fd62d8c56f813116560eac32f89b9136630d48a189f5154d197e1d5865e8263254c5918b33154a0eac89b89b911961e8c0984cd9802200fca188e050a592ef63f3804314b61fa401f943128aa50bc1048ad914ef17b450ac6211e5904c649680d922864a6c2b3404389fa013c52d8709083a010c008813102ae1fac387803f1aca394c4e389cd1bce20ec3be8a152b722bea50ac39b21aa100a3becaaf15ee369c59d413180861c2420e84fd009e04c4387829716bd1c3e38490bc8263010c0988b450a3f188459c42899fba12920f7d4911dbd04c602184fd0e121074a2e89c718c62bd45958aad1b0a2ce2021c70914b6107414487e9026208b434d95c319de324ca2f81ef00861c24116869b0fce1c7434e801f007e26dc251873d0e3218744e08f170472271c4e28de7192a3a5474b92a082631c2452d841d0fd2359401f84fd009e16fc29e8289136e28543f390f508ea11ec23c870f0a3e0cfc098822f02ca01e40bb80150eea0b944e08fad04721c74b1e877d16962bec18890a48efb499475f92c48a3f0ccc9d38cef0d3504c6027853d067e08bc03c80c90262074c04c81b704b217a432b92e909821d642119665138e27144968c95194e147a387c95307260cbc9f9869d0d36128c38e8cef035a1cf430e9575177914f629e844b0981147e9cc8b308a333c0c591441d8b7e34ea144c7e909fa296c07387090d361a64117822d083a112c02782890a3e1c6c7d685190e1d147e294851f0e1f16fc25f441d82ae10743f4803f0e1e0a2438d875905d20bac8bf8de91aca))) (q (q (ReplayFast.packedGroup 6 0x3ed409f8a8d0dba0b3434b891310ea29c418e80a514ba1c6453a903d0cea541a38cc0d91aad1a5e48988750086028c05295070b62168c52e954d14e90b3609f8a8d0d2e2a04384807b00fa015403f805300ae010c7da86dd059a084c38c899110760eac8e84719951a029c0548e3d0f290b3609f8a8d00f601f402a807f00a6015c0218fb50dba029c0549001114634ac166898b14da1e4c363c7e900211a5e03d807d00aa01fc029805700863ed436e80a70152087c38f8cc923261e5212dc07b00fa015403f805300ae010c7da80a70146587209fc6c714ca010c09f91d127460e4c1cd83cf14da061c1ed8a68830f36c400b917f1952082c12d902f29460b841c887eb034a061a09fc6c700f601f402a807f00a6015c0218fb511de1a5c4898d2b10ea299403d807d00aa01fc029805700863ed405380a3014a4004138821304720914534836b17d20cf407e80cb027e297476b91a12a091b1e03d807d00aa01fc029805700863ed418e83ab23a223bc69586c70ea61b5cafe46c795120eac8e888ef1a5601ec03e805500fe014c02b80431f6a3df410990010d2f1b8c7058a70808701fc03e807b00ae014c02a80432abd13ce21f8570880312044bb434b80aa01fc02b807d00a601ecaaf426b814602940a3406b87264742021c34b0fc22a540218a9100d62a041358a8d0e6642a47ea84230426334c37b8a7123fa311453c8a751852317a135c0a701521bcc6108a2f042626a434d898d1a6501ae0218a910fc22a5405380a922da1bb44d4898d00d62fcc546406b814e010c54880a30dda0d2c8b689a91946437c138404380d603dc546826b0dd21bd45408a71008616fc4e9426b80d603dc54687e1152a32dc11ad1d107361002035c06b09e62992035c23500d63f6c54042378fd24032035ca650fc22a5411b823904d6228c035840084d7087c05380a304d508de1a590d0846b29941a5807f00fa01ec02b805300aa084c4d886970ea608d411b820b00ee0aec38c8a8d0ed23eb436347198fc22a541a580a701521c7c3748c2115221b143ac878f13120a6c20041698e6605a48544697936229941a586970e3242a4546471994ca26c434b82130696308454889211f461c6436246978d2e0d2c0b484f38fd2082453641698ed21f9c38d84f302d23f22610c6f3184228ba669c7c5184330848004cb78696029c05188ef11e234ac4c68271196e4532614c5ed1c5110063f48a6c8697334c54886ff151a015402b807b00fa01fc0298d850ea61b3c1a595fd1a56262c2008e088697334c54886ff151a015402b807b00fa01fc0298d850ea61b3c05380a301520d2c11c82711a56262c3f08bf315290d2e6698a910e0629c437f8a8d0d9e028c054834b115234ac602898b093e116c702434b99a62a4438186ff151a015402b807b00fa01fc0298d850ea61b3c05380a304e240041a5821318520cfa200c0a701522fca1a5c3930d9e1c0c53882131a8229a437f8a8d014e028c0528c29067a0dbc3e98a5d1c3a246443d883b028a0d2c2004e1d94e240f421184350aee29d2614ca710426350405380a3014a02a40658e1d207a127c21a868508b629d436681330eb229743c78c29028d387606580a3014a244448c8c4110f6051c52e80f114ea10d47334d41814e028c05280a91b6245fc1b58be907260f3c0ef8d4108b6127c48c883b0801334e02a805700f601f403f80531b0a1d4c36780a7014639f44d48ca3122a57f413890010472084c73b8a8d19a6387419f4e8382524d9273ec05500ae01ec03e807f00a636148b6875299a70e4c6694e778d9e028c05487690e021b348458a7099a72dd466991d09cd3120436685952b921662733c5650a8e38a63f38a7c9c3b387406586cf0146029405487c9134626a44d58cf118822634673814714ba03c453a91db14e21c0473c8a8c9c3b1b3c34287c91352245481e8701151a1c7c704c7e1152938164f4914c9b0b1bec37e8a710df21b3c5468a91014e028c05487c91352263465189152002128410984231a661a7a6a0c6cd26ca0d8a69fca4113ea28f266dcb4b1de62cfa66cc0bf1a7d11b6880823f1a2e1454236497b92f617cc2f8884c92f71fdc3f983af0e5221322e7c07925f6336a12ec5a704b909a63a88745297d05d63088a0c817f325479883a10fee13b466c82a5005209a403588e106160f54a0293f503f6064c426897b02ea23e42e780be999b33443624175854a46ea05fccd9192a3cc415283a10fee13b40358029109a22d4416888311c20c2c1c280bf02ea021c0e28ccc916303e406442cd99f6361a134ccfb074239f445888e1192a0e843c0923d0fee3cc4276806b0be600a442688b5059a173c44b830b11f209a42ad48b1992a1e04798871f247a0e843fb88e119b209a46a08193257a0b340fd90c7116135060148c951e621c7c1d087f709da48f403588e1061620b44268bdb1106225c45a88f9044a0b3405f81fb296d33661d08cfb1cf933368299404859b0e841858381257a0b348294c8d965a1c7c5934c8b964e17b45a04bdf8cd62cd25eec5ab25612dfe52a8a1316fd2f6e15293630ab52ef6ad19036944f16d49984981a1922d0a408c2131ef90a6e64a8b85102219dc05e87e7053513c67738574853732546ba8b850e3a23841ea940504ea0a6c4088677017a13c49fa867719f6) (ReplayFast.packedGroup 6 0x14524812314a105e61548a3d006e00f451c8179148a10d41bd893b122a12743778a2482f305e451082a9000a29247f78719000a29240bc8a21068e28a437d803b1eae44c452c8a2d2b2228921a3c005149205e4b488a2082f30aa451e8a390a8a00145248347148a1bec2d68a2902f229445128f8f127644f22d6c545006e00e406c814310e2275c89e4347855228f451c8545006e00e421a8ed901b228a45128a39086a0014524803b006e00f4377849d123222ac6e380f714a10aa60028a49007600dc01e82a9148a0d1c7fa8a35144a1bbc2d68a39086a127448c88ab1b8e2f9c52845ad800a29241a38ff50552168c6818306893703648f04347855229140028a49007600dc01e881d103216a45288a59144a1ba461f834714521c0c0a78a35147210d430c849c868f0aa4522803b006e00e461f8a291a7628b46e383db29f22282154c00514921bec1a382a909361f440a88ded06563344362836726ca293224dc00514920d2e2d48c088553001452486fb0552265452c42a985522904516834b1452328446a8c9519f635d41f98a730bd2412451c434b868e28940028a4902f229441b7803b006e00e41ed835311b2328c6e386f524ae28d2154ca2d000a292401d803906960aa43f5953486971f8c52c8a291942235414d81da855305e41544347800a29242d48c8285b31bd4512400586960b641a38a3d093600141a58c81146a1b8c512434b868e28f424d803b007a0d2c3358a450f1e1ae43ad86ae869700ec01b8eff12e622ac3c78a450696126c5148eff0f1e29144b58cf112e600141a38a3d0d462374516836b1a0221d464785ad042628e45ea8a3491bb23744bbc03b122700e46e5478f92e623744558347147a126c00286a3007600dc01c878f14522894137821310ea238e6e58a2c90eb37ec1b58c8f222d1e3e4b988dd12e2339c3c78a391942126c0028347147a00dc01c90071f3e28823c7c8ab093600141a38a3d007600dc642870514a2371c512449b893629523aec6352269126e51286e1000a00ec01b803d0f9226a4651891512de09c443a8d170d720bbc5288a4d148a1d6439987af0f661c1c51a852f093d00160028fbb14b1020e2d08cb4800b126c52a803d007630c43ae89a912de328c48988e30f1e02140418037000a020451286e104e209bc77f82f70f76089c5268891112e1fa4456969d20a60f541cd837e9227335c3ae4875807600f436c93a08f1f21d4528881b0f1e293243ac49b14aa00ec01e86d90eb6420c5b8478f94b21d744d180bf0fd228c23aec49b20a91c6640e8a508d5f294434bc70518c119d65e286b88937289401d8037007a2074528875b0dba1ae44b988ab1b8d0d1e24d834714aa1b845124347807a19d4520854d007218842c68c63138e15f469f8675149a126c1a386a30eb21d6c52880e705b3291436b8a2481cf207407393411efa1fa416c449b8cea29042a683470d4600ec01b8039007a1a5c52a86210b1a24ec48a896f1a2e1ae45228759149a039c34c84230eb6294440e87ad0a5e150424d8a348d2f19d4520854d059919d63f38a4c868f1a8c01d803d0d9e0d1c52a8697148a19ac68b896b12e233c4461837b147219d45208df71c8919d601e803b0d9e1a5c5228d1712e2230c01c86748d2f0d1c52a870514a21b3c01d8039007a1d6c35c897111860dec51c8e7b148219d62a686210b190dee2be91be8697453c51243478d461f0418d8a410a9a1b3c166c7c91b8a44f2135c5d706f6203a12dc04313ae3fb40858c351c26203c625834722c108d65a3800d169104fe8a28b3e80fb01f457d40a98146271464a829b03b6029e0528b8719150296ad087f281470a243f5966480ff1a7420d8bc880fb4a94578407b8bea3ce2035c043004a43dc02640578086009401b8b9a8087010c53040558a0615e4227800f067d014e05f8c56808701ec03e805500fe014c02b80431f6a02a454886e1014601ac54a87c5135a20ec11a8a88814701ec03e805500fe014c02b80431f6a02a454886e1151a1d6c8a6898b19ae3b8a035c07b00fa015403f805300ae010c7da80a915221b8460180a9152204fc532807b00fa015403f805300ae010c7da86e10146338c03540a380f601f402a807f00a6015c0218fb5014e028c0548a910dc209c41228a692002084c0528339067e0da40658a5d19d61f2a09fc07b00fa015403f805300ae010c7da80a915221b8405380a3063a04fc4d189a9134226ac651891513ae339c13890012bfa096c1098a69103601ec03e805500fe014c02b80431f6a1f8c3f28a7d14da0d2c53c82cd14ba09ac06580d921ca29d2166c74100f601f402a807f00a6015c0218fb501522a4437085ab02420b347fd903c8697153477986af1e9d0b363a085410e0e34a47d0875d2a6504fe0548a9100f601f402a807f00a6015c021905f1f6902a60548a950fc20d2a054c2cd14ca04fc546807b00fa015403f805300ae010c7da86dd014e028c0548d2b0eb645344c38c35101a0f3c1ed8a69172609c2054c13f151a01ec03e805500fe014c02b80431f6a1b7405380a90ce90b3609f8a8d00f601f402a807f00a6015c0218fb50dba029c05482cd0ceb262c4c142cd859a29c409f8a8d00f601f402a807f00a6015c0218fb50dba244c33a810f29a919d603d807d00aa01fc02980570086)) (q (ReplayFast.packedGroup 6 0x10c89d48cd800a010c4664a73800a010c88d4943808600144a14045808600140224321800a010c1904a71800a010c8e04a6d800a010cb124a69800a010c8714a65800a010c9ef4959800a010c4ac4993808600144c94a63808600145cb418d800a010c0c64a61808652a252ec0050086585252cc0052c31295602191f88377010c00281ba94a3010c73f4a4d800a3512524c0431f6d291602193889483001402193d08857010c002842a947b00149284861800a010c43042f5800a010c17a4a39800a010c6d04a35800a4e4a2fec0430bf928c6002804328c1216e021800510b528b6002804328ad28a6021800527d5289602180051b3d2886021927093d3010c0028d6e93b700140218f60939f010c002908e938700148f449bd808600145314991800a010c96143b580860ed24c3c043000a4c422a9c0050aa5260e0218005238d25de002901e866f0014021833692b70014021895a92e700144ed409f8086001404f494b800a010c8b74935808646aa48cc04322f1244e021918c91c7001480748dd800a3efa46dc0052025231602180051ee922ae021894a90f700140218f46904b00144124829800a20a2410c005104121d6002804316f9214e002804310a52146021800510a120c600280431061212e00280431095022e0028043011520b6021882c909b010c426406580860192424c043109121c60218b98908b010c422483580863eaa3aac04317011a9e382875129c5131e0218005204618842f689f5101e312c3468831123e131c62690bf0eaa4a5449b44c78086001433586210bda1a9c23484dd098e2ecc2ea872b118a26f4a2b47d188ca313224cc6e309311e3e55a871985365122357c043000a27ec56b8abf167e375c5764619808600145698b2113e62aec6eb8ae88ba3010c0028adb15e256345018ac3249e2d522d6cadd158a270c5ae458b901e0f6c55b44fdabaa3ecc5614115822a360227ac71b09ea3eb2271c5c12bdd105697d902725f90d1e1a3857088234bec2d9905687fb010c0028465126a1f221bdd2fb23790d1e27f845285b32fa48bf921110690b36a3f8b470553153478641799e422c320aac1dd072100d6021800511c20c445c48d1b07c241e490183e90a2e3d1c04580bb116a00d20a2cb470bda2cb2040cabf0de62cea01ecabd0de62cb201dc043000a17b42a3871f09f900e6117856b0d3d00de31a921e800b05e452a8c69000a25dc5164005810205e452a8037007200f4512803b147a167c0a28a21000a28d437b8ce90f96032c4d489151c021052002c0810b3e05440028a4902f2295423d8e6d03ae4e1c30e8015148a095c37689e91c2d0516040859f02a228940028a491a961d740a2812119a200548d0836714520cac1f586f9041228c201dc17914aa28940408037007200f401d8a45028a45b43768a21135226ac166891519ce15340a18a41019617fc8af85790b66108c20a8a34807702040aa8a21007628d42d982a880770014524817914aa00ec01b803d0dee370c63a89a90426328c48a8dc7082a294421185d082ab02040028a4902f2295401d8037007a16dc0aa8a350dee370c16c89a90426328c48a8dc7082a294421186f9148628320aac0810b6e055216cc17914aa00ec01b86f71a62370a154c08102ab00149c38a48828b02040bc8a55007600dc522916d0dda26a4651915104de28a410992c0810328940bc8a5518ce05e452a80810de6294437b8a351472001452489d7237e47f45264085a3464d32040ca3902f2295491b817914aa1f1451c8005149200ec01b89a3135226ac64a8ca319ce09bc10982a9145a02045149151010a28846e38a51187a29641f98f5b1481021601b80391f3d02060408a31006e00ec4d48ca304de084c4d08c35122a00145248a3902f2295401e8dc707aa29444068759203228d420a8435148a557437c807e8103010c1548a2d006e00ec4d48ca304de084c138829d1356339c4d08c35134632542be8a3902f2295404280810072273c16c90591442050c0a280d7019649b452c83fd07fe203c3fa8c9b226e13b40aa42d9800a292401d8037079e0fac1f680151b8e120c52891a3270a1042154c03b13422e34489417985b22e340028a4902f228d4381803b007216fcadd8a590552048c5288347148a289461f8a291a76238a1a3c005149205e451a84e305530aa416c89d7237e28e216cc2d9145a22840028a4902f228d438182a9007600dc2df95bb14b20d1c51480f714a228940b38dc713a61ba4522434780860f6c51e88eb136600ec01c89cf1e1e59b46ba8b8527f2236c31081991a2213b446191bf12950b664d98005149205e451a870305b216fcadd8d3b14b228a47058131170a294438f8a4485b300145248179146a1c0c2dc8d3b145205e451a8005149228944d98e0b1786294452c8c3f1aea2fdc5224179868e001452482d91442289437a803b006e00e40bc86fb2d2244c45148a2d1b8e33b4707417986f629641a382d9144205e40028a49144a1e0424682a9147a00e45228c3f14520d040998a4116e61b1c245437b85b228841548a3d00725a343f287e31aca347c52042d982f20aa451e8037007200f41bd8621148239146b1842301960b6424e891910f6050a16cc2d9068d0dee1548a3d007200f42c5893b19460d1c01d8037144a1bd46e3434782f2) (ReplayFast.packedGroup 6 0x2b643e78e3d1fe12ff640e876d026126de01780a115822a9c40e8b4705ae25b45a1875b0dba0bf45a589ff138e27244e68d2b1bc6263441d91012b06434c8c88725168a213444b89b7063a1fa499349b7805e20745a3867715b2089c1b58417136e2c524b6cb430eb62b0436e8aef094a0914917896d10190b5e560802f103a2d1c17e8aa701422d2c4ff86fb05ae2c940988b15008e3e3c43b88f11376272480d885517fa2bbc25287ff146e333cb248c6897fb00bc050881d168e0b5c5928b4b0df62b045538131162a3e3c4dd8855008e21dc80d89c9127627fc5fe871d170a1fd456c83ad1a7621142d48b3312a63abc910964910a12ff601780a1103a2d1c16b8b2516961bec5608aa702622c547c789bb10aa272437a89ff12421a6c2118213082e22a46958c051316429c7eb845b0a623dfc3ac880d21a628b216bc6fb005e20740508b4b05ae1a6c728821323664c0216bc5b519061bec38e82d706e22d144cbd48f2ba10b5e2da8c83158200bc40e8b4701422d2c1b58ad9170a26fc41d90b305ad0d2e8d9894881432064017c02f168602845538bfd06962d1c5608cb11666265c7058b1499630d2c5a387051cdd0d2e0178b4317fa0f6c3ad880d138e379c6f18def158100be0508aa717fa0d0c37d8c0906962ccc01785b5162a2c944a98f3b1696320407b8899168e2b0422d8f8f12763642050c0a11c522d0a050cff3162a2b045fe83db068627fc37182451c3a2d2c54a8ad9196237ec099870501422d1a70ec6a30f8208d470e87e5007d2ff679e8aef1cb22ff4733836b1a024a345a288a70b6a445c10987e92601399e5778e5923664c9a72cc9ff0e0a3d3496c8aa715b2289c5928a3905ad38a660485b11fdd2ff65fe81309c3b0c441f0922e85af46cc01f42078406081c16b4e0f90a622741254e09ac9e1a6a702c6f902d138065be88448edf40647368bed0e021dbc97f4df7a69e51026f2c747100d069e0d38f9883ab4bb40ea81d306c135b66f38e709a9f03f46b6861d1a9d375e65d8ad29b97540c5594285802a0fac84e8da101d206c414283909b4313444138e59090d367e1b5822f247d1f762da87dc9b1303e49304d85acba59826b7c39b2135358e23b8ad6917316f41b78d42896b0dbc9b68449096a22e2402c5b9001a201499d4d51812615d2511c09d013256fa374cd510dd2288a6a8cac90dae2d626a2cabf0dd22cea6a0cd1117e534fe2cb9337104d34ce58986f5167534c658986e3166d34a655a8ad30dea2b82681c35b019133b6039962105662832423c0f106d216944234ceb831a1012674c0f32a4601e265bc3350d3d1e6669091a3259a005215dc0ef036d08ce15d801f04651c362dd857a8adb167c59f431ba23a0ac415d831b088e0af419f80930fce084403b93d70ada31ac3198631002a3b44128862f04721874a1a8cb7294a271c6f38de30e1a1e646c48af28637391418d9566996f4f5c15d82b1057a01dc88e87e7088e0cfc049856d26b631ac3198631002a09446b24c6b8bfe31ac7ef84d698d717fc9ab46bf8fce1aee0088b608bc3067c4554591a64a387a1c6c0bd0fe50e2e3768ac6851b0d8c1b08239196d069e44e885280ab120c2408055012603cc674822d0d761a7434f80990d7e33bc9ad838b05190156241848118d633ac5e386fb00aa03e4a7a859106ea211a02ac48118d633ac064838d00aa15e40d485e10311015663584830902113c0d3805499d70494a274c6b89061aec0ef81e318d533a6049856d0d76077c0f185968d77005468282e326b5015603c822f067e50ec02a82af057a538ca6186bb1f5a1fb2671d4f50b2d069e06481a702ee0cfc34a8bc699a700b450d8844999320a44294bdf97be2cda65bc3cf25ed0a765eb8b8d125509c61228047125a34ac6f1826f04e23b5414e88cc994320844224c8b886a2f5434382a514c132061ed8107250a347c56c4c6990a22112614c08d1da231a41ed80a18eb630a455f82451d0e02844064c2998521d6c1228eab26524bd44e38de71bc637ba634c051166e2d0c40a948b158a0bf468f93cb02c303f44e681611076079c2044c2995822aec6d28abc984b322c2e845ad8b5a2d32544cad715b2200c56949718cd60914b67846510ae25ac4b88cf1118630946c88aa707b6193c544499b801a30a44cd813f0c4227fc5368ad8985327ec59f8a6d15ad266e1ed899b101e59b44e38ad915ba318c2a6858d08ca382c569499b8f8200041ed800d101e271c6f1899b14da2b6456e95190212382c9a8499b96ba2d545a58ae50cd615344cd4c218cd604224b6c9c70f7625b2601d48b158a2d0c92a927697ef2afc5608ac51592393455d4bf5958a0d14561497b966e2d0c555870f820e122a12dca970c421c3c5a34005800a096a021c04312f52dfe0218b7e97b7010c5ed4bf38086433252dc0050086296a5e2c00500863c8a3fdc00500861fea5d9c00500863e4a5cdc04327490026002804300112e66002804317e92e5e021921697270014021925c9703010c0028de48477010c002823a885b010c002842c96fb010c00296aa96e7010c0029668952b00140218d509523010c0028f04951b00140218dd69513010c8d34a818086552a4cfc043133d276602189d892ab010c4aa4a7d800a010cb234463800a010c2314a7980860014b474a75800a)))) (q (q (q (ReplayFast.packedGroup 6 0x146ca3695a50fd61af411a82551f4656f4211841b093a527a28dc4f1238a2acc07b8ae516621bec0598b3f0e12146c3f5803f072a0c2c8d284231ab9146e27891c501ee1c2405986fb1c0e1af412a8fa32b7a108c20d949f1efe467c49444f18e1202cc5b184f1144e1f9c6d444f1a8de51b438480b316ba2cfc5908b3102ae369411a449d9efe24a43ac8c3513e90fbeb4b89f484ff02d452840b38d2e09fc5988b670e122c8450b810f0b522acc1f786fb2b362f241098acd0dea011c17e8f8f082e21dc46c88f1139222a460284f11a76229457d95a5219602cc2c087ff199e116cb248875093a109c41244f195661c2459085a90df6566c5e48acd008e320c5988ae52b7a0dc406c815104160cac85043ef84fe2cc40ab82350a8e1c245908b6716ba1b6c7e6810f156619dc566804707de0c744a3851b1db62034278836b079e116c88b917f042608e433a95028a372b345b382fd16421b6c50b89c7139234ac6f1898d1b964404aee8793054a139c60f884889e316a47e68ecd10150fbe13f8b310e12043c5598ae501b22b3459080470a3603f40a188770b52055c11a854707de13c228dc70904fe2cc42d4810f15662c840ab82350a8e2b340238ae501b20fbc7e685970c3a486c278c70916422d9c5ae86db021e09fc6518b631b821a7c1098dca89b3310c2b243ef88463b6407e90810b2d0c16a378b0e84ff09fc37d830528de37a2182c27f0df61c24087830506b63f1c26c435b8b46523c1b593551b12111c2f2430584fe2b345b382fd0df62d742d18305291e08b49aa8db100ee367c1c9946d24de3f0a182c35b0b46054413f8acd0e12043c5b38ae509b2113c34a9579060a3a2c0ea86610c3a18d48969427161d0c1613f8709021e136434a86911cf64beca3783c7060a1fb21adc5a302a209fc37d87090f9e0dac30f83ef0d2a598497d943106b6525a13fc709021e168c5b38c91190a2ff400f827f02a20dac5668ae50a36190c31a8e8b050a00fca36830b072a42c447788cb09e1146e648836b0b4605440878bcf23020d6c3bd861f01ea113c28d82b125f601e4973837a856308acaf182b104211dee90f86c51a7e4d943bd822b06f509fe5fe8709021e32442d18253179e4604095809b03a629ac39e92fb2ace578c13f856f00cd094e6428c910c8618d431b8491002a0b94129935b06e12ff6384810f190a32442d18bfd0c8618d431b8e8b2072024ca4680e9090e2ef46d0837097fb32445e78bfd06d6570407c4bfda302116c5e780fd0b462becad28bfd2b360494a51935d237a0dec172860d0c2238444e38de71b1e2b940338f509c2320345b1875919de3eb25fecb670e122c845ae8fcd0db63ab4721880c84bb09740ab47098e1216fc5fe87d49bf71d446224def85c2587a6c8c7e9161d22be45788749943034c06d8ca08347056c0d180c88a73213446044bf88f214e425f4c518dda087c628457387560cb48c380cb0d16108c2b9495192a232c611a8b490f8e26b441d83df134230d4834840512af0e6c5374951846a2d243e389a3192a286c4d6883b134230d44d48915166627fc644862d10b6255c4a882f10f9a0f74447890b168628dc406840900ca1d640f685f520321fcc58a84e70dee42e2644c23516921f1c4d08c351e2e29be8d98b0291cf2df42044335875a2a2c4da42d78bd2317a11ad1b3007e2b040178b410f8227fc47382351696252416b8ad9043e0c2c54842d791ce2d1c7058b15103a46cc01f8ac1005e2d0445380f7168619ac19a8b250fba2bbc16b950f0922116c3068204866b239c5a380f7168620744538e0b162a0cd48d9802f1682155c9ea8d0106d616a44a9952691cf46cc01f8ac1005e2d044a48b450fc22d2c3abc39b0d710bce3b082f2866b3cec560833515de46cc01f831112920e4c0178b4116960f1c35c8b47103a03dc70588a716862c5416b866b175e543c6f3845b138e32249674335872646cc0178f3b078e0cd4658917f057229ba19ad1b327d20e4c01f802f078e500c1b58cb111ce0cd415c8a1914de007c5f484d5197e1d5c40e8d010b520b623abc02f16822d2c5608b470eae430c38f871b00224d7a658cb4b23662524560802f168225c435c8b4692e30dac40e80f70fba229c88b496d8dfe1da43d746b98e3e3bc216bcb3315de2b040178b4101ee382c16b8b4312e22c5216bcac1005e2d0437786d7162a3d245a142438ebe21d2060c39b198502863f48948805f00bc050881d168d028656080a11b222d0c36e80c08143028416b8b4b13fe1d643ad8b430df65a44362913115b208e457784a5152903063c082d71962378c6c88b4312da4a741b68b15021e2ccc23286b9047238440508b4b15820bf43c08d91168632c46f182d712da4a7458a810f1666126442784650d72090c11c87bb0f723b14880813513fe20344e489cd131a20ec3c98dbd1fca100c204921509ce14c456c8393031a21145f48017104203f406580c09b230b5c56080a116961becb48913115b22bbc25295949963271c5a289b79ca6330a16bcac101422d2c01789ff154e20745a382fd05ae2d0c36e875b136e5924406880b1962328c69588f113164644ac1879321a61c94438897299632a9c560802f05ae2ff458a8047103a2d1c5a1875b014226dc40683cf12da1b745a584171b8e084c11c917f06be) (ReplayFast.packedGroup 6 0x2074453420595ca05840e7836d01662d540289469040a09b42d881211f3a2ddc7d783632a2e4b2a136cb3f1642071c5988161039e0db47e98235016635ac2e1881d02be1f7c37f954e840b02cc5aa8b21159a1bbc0288161039e0db40e38b311fa608d42a38d6b142e2d9c2e18205147e2cfc0af912b0d163734b41866f19422fea0afc54712ba057c4b24205839e02ccab58160839f071c5988fd3046a151c059857f1642071c5988ab31fa608d42a38161016635ac5aa8a1706d6073c07b8b671aaa2b3402382050426372c4a388a319e2310461d8ff71b9a159433789d9019e2082102c161039e2b3405980f71aaa071c5908fd3046a0dac5988ab30a8e35ac6d8833d282e376406581b129c2095c654856509b20f3c494845b186a465439b41cf9fa608d459081c716622d740b080b316aa1b541b58d6b0a8e19ac61d893710062cfc4519117042616a4680881d1b95057e4eb8c4f23ea057c2b2416182c2170c0e74161959a081457d80b3038e2cc46b58b2116aa285c37781610612087c1a083ef0fd608d4ad28b6304da2d9c17e8a630482331409f86270c4a0e9c1d4900b10ea33c4895887084db207437f90d1047202cc5aa821f061247fc46a88d919e2328c7e78b6304da1c74177896c87df05841028afb007e02cc5aa821f16421bbc0e38b311ad60e544ea90f9118e2d8c4778b8d21663a5c5b382391b550d060598b55043e071c59887b90a8e1a2c5a589670fd623444ea803e82c3058484c4305885607b20b0c5c9039e2b9410280f716ce0dbc028810f2b4a2cfc17e931d02c2347a102c1c7166202cc0e78d6b278602cc1b78cb30c361f6a0e7cafb0166071c5988d6b16422d5455995a5039e2d740ab866b0daa08d42a38205062a2b3402382451a160c144a383370bd615846b8892f09ce50f2182d1f708be243c5eb8856840b02cc0e38b311ad62c841828157046a151c5aa8b5d0daa19ac50b820511f226bc44380d711aa17ac4ae91ff175e091c6454305838e2cc406c83090409073e57d8ab32b4a2c840e38b31016635ac5aa8a170d460c1457280f716ce2d8c56690b51fa608d46c881038a8e011c4a383110682090424583ef0c4e1a340f48103039e2732245c6250ebe14c47a085d90cfa38da120c761048237aa1f7c54710ea214442989d91216460c33688db08e2033c26c43418c422672182cafb15662c840e38b3101662d548f68acc840b071c59880b316aa2d740ab866b046a151c67e41c7838e0d042dc870b17c5071e1f78afb159a071c1888304838f0fbc57d848b16ba09140e38b21093e12440598b550cd647fc30688d9040a25bc22d8856893f0fbc57d80b316aa122c5ae866b038e2acc59f95c715990fbe0598b5509162d7433583410f02071c5598a17103a1f740368ae528d22c846a98acd008e0fbc59f93b719e6108c21484331c8a08d409f854d13063754711890f061a0c3c3b1849f104a2f821f7c341103a2b340598b55091601b43ee946915ca16d40e38b5d2cb2108c832896711a20fba278c9c30d15122e091834087f7400c183434187f60d040e380b3009e0c1c244ce6d1be61c0c322442b909622321fdcb67016642d45668b3f0682071c5598b55142e1f0424483fb176a0dac50c8a010196024c5908c65008e08e46e388a1115234ac61a813919ce262c75796490286051c42880fd03d627641b095dd079e10ac35d448996c62cfc3f495a515f6071c559803f1b4e379c4e3842b8fce4c721a0cfd301660d0424683071b510d0656680b316aa2d747e9864f16ce08d4368866b1f9a071c5598a1708564acc8808341167e50fc7628b99091510ae5ae864f16ce0bf43688fcd12de378c4e4898b225e1a3475c879310a21c848aa434181665a042dc8acd16ce0bf45aa8b5d0da23f3450b845b0b2a187440589c9139a263441d8eb90f261c8c9ed87210a121fa4a3692150a6a019449341c7838e3dac1a084890fd610aa244c81d286110ae0598b55068251a45728489038e3dac1b687830b7a155c2158faf16ee04847ce84b58a4e0d8c0f18d04885708d45ae8acd01662cfc30d80b316aa285c246870b16ce59fc21589c6868312245ae81c706da16f4059834101e24b0411a8a190452082c8d08be922fe2cfc09f80fd079e153498e89c718c616349db84b521f912260e38f6b06da1e0c2de87030dfe01448d783fb816651bc25741c787f6071c05984f102661c2c24444f1959a2bec5ae824501662d5457288331e1e1c2c8678b2087f71fe40e386ff0bb90fbe4ea8304838f4db41b785bd0faa071c40e8b66838f02ccad2946f255d02ce38480b3167e13c437d81c7144e2d9c1f7969122622b9435e8afb2b4a2b34184823905fa42942ef8b4b072a0fea1f7c4f1038e16d45138b670df602cc59f870916422acc5668f8f11e227241f78d3b15ca42cc58787eb0fd208d400889f487df13c40e38a2716ce02cc59f870916422acc37d8acd1f1e2724ad28fd32639071e7e983ef01662cfc59884f10df604fc98e89c71bce318c85f845b0d923dfc11c87590a362bec0e38f552d222b9228dc709164202cc59f851b07de4c744e48b6709e21bec8988ab31f1e2b321f7c51b16ce1c2459080b3167e2cc427886fb28da56943f59131159a08d409f8ab31f1e24ec4e483ef217d146e38480b3167e13c437d80f7238a)) (q (ReplayFast.packedGroup 6 0x16c411a8501021e073c38285ed0a8e0fcc4dc892d02d635f4557416b87e626fc41d89bb131a26e449683ab0e0a1b3c2f685010bba1fa40b5928f0bbe365417e8ff107ba0f7c3c9840b0e4a2c6c556853103d6557a2efd119153117762f68547007e35f48598a98839f140424e8705021e1bec36785b1046a279c5698ab515362b8456e901d039e26dc56f449d8b6208d42f6849d18c2177455a8ae105fa2b7c3f4803f275a4cd41ea926a8bbb31848988209007e1fa488c8aac893b44c41a185b1046a17b42a385010baa2b4c55a8ad71536011c3108ba3128e3cb424e80cf0bb224a44d98d131b7517663108c3511ea30541f785d710fe05ca24ec6210a8e1f44626856315ba116c24e45d5846a14042f6854707e626e44d9892d18c630d43468d7d0bda151c5528aa120d648848fa8ba707ba29422dcd277154916c6280855702ae1fac3f386fb007e16c42dc86bd04aa3e8cade841b1efe1d6438c8ade8b73155c0ab86fb0b6244c428087eb007e1f9c2d4862f0b2a318403f852d0022082440b82131bae1e3a2d8c5010aae055c3f5803f0df61634630810f041202b22c6c6fb121914062ab85bf0a02162e99881308aff1fa48b5455f925224b461a8955199e592434688748a37172428d8ad715363204567451b8a362a9454e83db20d5146e2f680d907e655844dc951115d9140670587ef0aae059c280803f266a146c56d8ae107aa1ae455a451b867a14063f785570a36382c0b387eb046a17b4246857f25aa1404046855e8aff1fbc2ab851b1c16059c3f582350bda15fc052855f8abe2b82052c7eb046a17b405286210fd211ba052c0a515ad15fe3f785570a36382c0b387eb046a02344ee803a814b2cd461f8abe807717b42a380a5137224b424f89b3186a1fbc35785d10c4200ec2c5455f9aea0eac4dc892d1196157c6bf9249166a087c55f455fa8fe2a64b268aa88a374c2c28d451d8612496a28dc7ef0aae13643f582350bda12343f490030fde4b5405e8b4f0a021ba472f8ac88a0335d44d98c35137626345fa82fd0a0236545a6860707be0f7436e9583225e21443c9872522a913669858166893f00ac0138566891f0c2455b448b8c121582135cad301b22a820e2c71d1751063e05b818f02e5064615385d703221754270880f1016312c13581c50a2200fc3f4955e88df0044712838c86fb271464a87f7138e0de41be9471215e512a215c0d900110f463f4838c876b1f9c11a43418fd60cf6104803e84e30a6c7a1425d88c62562103c5471882325403487f30fee0a9c5f941cf938e27244968de3131a440486988cc82172ab458d810b16ad057e5ab8af5155a2c6c085c271158d0006059800d1032042c0af81c704ba073c000860f0b6a15c42ba81039f1a13e428e40019f0a3d8c01f83d502be206400687e100221f8c11a80011a020dac2d4810325324a34930911701fa084c68f94850bb22afa081c8190fc21f8c68085a912a608d4006801107aa0adc4e38b2b103234042d487e10fc608d459c92771c6a318c496881925b21b3c68085a906d61f843f18235001a00440af8ef30e222ed450c80cb0aca10d424792a30f2500063f08af50fc21f8c11a800d002200fc1ea815f0f820c445c489c71bce41e400082071aaa2ab46b68b39132a1c443518b4f16562b1c21a8102840f1f840af8aad007e00343f080111712271c6f383111ada081c37d951c84bb071c12e80b2851b49dc59c425d807e00341044207932a2ce2102c3d11575073e05987e11db9071e3f280b283030d3c469814282c34b6444c415f801a057c40c956d1eae229c3f2803f17e23d8a0afc8190b865a3400688a70fca3024629410b816600343f0810b27e2157a085cbc3001a1f943f08df48167057c705810b02be400c0e3815f02ce2b940598b5528d22d9c85a8acd1662042c12e82350a8e123450b8b5d1f9a05846788823262a0604895842f194229f20b0c66b12d626244e28d2d24f2202c31388511d720bf449194e68217071c08587eb02be059ca18413f926e318c62089c71b76158c2178a72821704fc59f810b046a3c5c4fa86c7161d042e5b380b3138e2724631898d19b6042c3af8509159a42d47cb410b81662d540e38b31167e08d44e3892d039e30e409f816118c6336c22d89c9131a39cc5b3815f142e042c4388723040a2d743818d971d722b32085c0b316aa071c5988b3f046a271c49681cf187204fc0b08c6319b627244c68e7316ce057c246890902161c8c102846f085e19b485a8686840b2d9c50b8ef515021ea20e7c4370bd636ea0b0c9c511ee271c49685ef0ac6063c2eb410b92122cfc11a89c718c647d407e8cdb139a20ec4e4813f038e30e45b38b3101662d5450b8845039e2acc0b08afb2b4a042c08689c305ea3d0479f83b50805073e422892d1746040417a887513861d841ee88b7040e29c42b281370811058673981c716ce057c2468b3101662d541b6816116ba11bcad8842f0cda51a485a868a82c32d9c77a86d10519057e0e38b3101662d5450b8b211ad605841a18fd3046a151c0e7813506da081456680510dde0cf45b385c3021e2cfc09f8bd102be5a0c1a085eb0bde21c442283ef138e27144968c631876159482689c287df1a3462588748683151c6dd8929186a275c47a868d189647d42eb80bb14a10cf610281cf04db) (ReplayFast.packedGroup 6 0x55c11a81ef12a617b48e493cb1d36028a02bc03b0aae207407b8157046a151c2f6805726621c142d492d92392028c3ac80e7013f147ca2e4057815200ec40e88a701ee155c02b85a9013e25c41b5903517d20b64061409f807603dc2d4855702ae08d42f685470a02029c3f4803f194e3cb44dc86211bce52ba02bc0a90a0200ec40e80f728ea1f54680812d0a7600540dc809f1ce6307406080570fd24ef45278b4e80af155c01d80f702ae08d440e8d01025a02a429d801503721f542978057013e39cc60e80c1107a32544d98de7125a229c280803f1aca12cc839854715e22a7455b8af312c241ec46640c1807603dc2ab8157046a17b42a387ef017a1fa401f80c1138a325489b944b2c1e49f2060cd65199e599401f803b01ee03043b282c9059e35bc57940c1817a027c01d881d114e03dc3c08853106226143b3810b13660302085cde7125a155c0ab82350a8e140401f84b32a922584395866b119a22dc1888a9c818300ec07b855702ae08d42f685470fde44dc3f4944b24fa19ac51e409f807603dc2ab8157046a17b44dc913701820e3202bc03b01ee155c0ab8235103a229c280809f0216015c4e38c4b01461d9440a412d815200ec07b881d1a021f542ab8157046a17b42a388a70a0204b4053809f021626e43f49137073600fa096c12d0c6e3172096c0150c6a06ba054c03b103a03dc2ab8157046a17b4453809901521d643b5838d136630d440589f50c3a2ce42d48c610f3a06ba054c099013a00ec07b881d114e140405485a91a0204b430e92cf17f2165a096cd5b0aae055c11a85ed0a8e271464a88f7071a175c3f4837d007d02a604c809d007620744538557015205ac1b59545025a030a0b5c50100762074453855701ee055c60582c1013208d404f8057032214bc0d74057807603dc280881d28ea155c0ab82350bda229c08589b9138e44dc05182a704d61ca40b58435273224bc48a84970942286c346851500ad064601d80f70a022074a3a855702ae08d445387d3021626e44e3913707260644135c651298d06462a3816b1a4a19ac5ef948b24ed05ae2a389f31632131c589410b846a17b42a385010aae39cc4968c63183a158c2b084df003219ec21a872b019e035c45b8ae9062629c2054c557007603dc0ab82350bda151c40e88a70a024b64053809f0e3a1ebc17787e9007e35946c68ca6813f17b42a38557107a589c4dc8e73125a318c2b084df003210bc21b8435019e035c55d809f1631029e05e8b1b169e35c45ab40a58c6a567201dc5010fde042c01d80a9046a151c2f680a7014a2aa406c8d1d1d8d029605380a9046a17b42a3803b0216140405289b91ce624b44658205043e05ac9248aa082d7087c7ff40a5846a17b4052838c814f02a411a85ed0a8e029c3c0803b021614044f38adb15a62a6c55a84350dde011c2b0892f125a24544dc8fd7071a20f489b84e70e5649fc4928871074a330a054c0a70076042c28085570151029e08585011aaa029c3f5803f0a5a1f9c056c0bd0022488a053c10b0a0200ec11a80a7163a09ac58b871f2c4d029e11a85ed0a8e00ec0858501014e17b42a38adb1cea2b82053c5572b3e029c73a89b9155224b46be40a59c76330a01dc5010076484440e810f011a042c3f780a5095d02a60ab8be50b521f9c31d403b815200ec40e816b007602b408585010fde155c8e2815728ea16b461282350cd6151c2f683ab0fee18644dc8435064500ee056810b0a021fbc2ab91b90322043c1a087eb007608d21a0c33d015906463f7855723720d0428087ef0aae08d405385470bda146c64a85a90a3a01f2056c0ad02162b6c3f78557032246e438f8acf2872140456989e7026a043c56b96870a8a398c5e887eb0bee17d401f9335210e4b449629383137e1d84315818d10760bd42034191959e042c0548557032247140ab8add2a322ad4b5a953d1985064640e80a902d749642d4851b076902a656f816b021614043f785570322043c8dc8011015106460b5810b017a14043f78557238a055c9de8b1b28ea309411a8e5f091e460a0b5c55702d6146c11a81570fd600fc1eb837104122fc4a9f416b821616a40af816b0bda08d43f5803f04120f5a0b5c011017a3d720afc81d24b1042e28081910b524cc4087816b088614040c885a92662043c0b585b1046a17b462987e90022057c3138625021626e44e391370fe62b7c9e082a707662bd41f38b5f10aa557a085c501032216a42d8823502d64cc40878c530fd2004457a85ed0a8e24b424f8ed10215073e3928b5e82bf3b442f68547294a271c496849f02bd06460b585b1046a17b42a385010aae16340e793310b860db43108d79126e318c64a88f7138e44dc0c887f286db073c99885c30aae14040b5858d15ae2bb45898abf166e2a9418482451a6232944088b38839f05ac2d8836d02d616c428085570b1a073a1b6c2350bda1fbc35741cf846a140431081cf011a3bb20e7c501046a17b43f781cf06da393430c436d98062bca0e7c36d15a505ae2d882350a02127437d870502d6073c5698ad715c20db67268adc839f127437d816b0e0a16c411a85ed0a0208240e7947f0baa170c1b683ab07e626e44d989bf125a30d441d868d0a8e158c5d380cb01b643842ec81e7296917565528aa11c9a2aaa0e7c343026a17520b5c49d0e0a))) (q (q (ReplayFast.packedGroup 6 0x39c01f810b8fd22d5a073c29b1f2902a602b8a27041200fc3f58057144e082401f83ab0b6a0c743f7802f015217a46ba9541192a1884357851d143e2bda054c209007e04bc1d5830907b6029c0148a0f134e278a053d04b14d9015e00b89f702ae2ca402b80a701520306575924b015b0f6c54a40a9815a1c140548144815b005c55e8b2522622a8c0548b2d18c2382c59189530a322c445d190231006119437180471276230c4e58915239e28a2054c017063a1e047619454814f005c3f79011164e055c59280570be217cc59483ab13ee0c7455e94cf1c16354c3278b79162220b442288670146271c465894b2525028e346912f10a101f633589b9136639cc4658de3186a37341928d2d0d1a250a02bc0171652055c59283ab13ee0c743f78d75137226cc7398de3186a1a3489780570cee40447058b110daa2af4a678d271b9a250a02bc017164e015c58885bf0b15015e00b8b271aea26e46318b2902ae2c9402b9331165a1d6c5ff8cc31655015e2d48803164500ee1ed8aea80330bec427401780ae00ec28087ef0aae029c00c85a9021e01f411a81570fd633d4317803f0b2a56746aa87e70902004405180a91372271ca0a8b89072649f407c8017266e5382054c0bd01fa00ec28085571ce6379cac782131bb20daca3c40a3817a35549118b5080fb140402b8019021e029c3f785470bda01f44dc89bb137e24b4695898d1076028c58b8aa90ac23b1c21380cf16a22c5c2f68547093e355456192a3008e105c6e381f9119a2094427928f25be226c3b083db1f31028e28080570a8e17b46aa849f01462a8458e8abb0e3e0bf475c8e7923221d843af90c1086e14d4491892510a221c41ef92de814717b45d8407d8bda015c053838d0fd2545200cc0a700ae00ec280855700320dac0518b3b166a2c4c03e871f0dce10d411a8953107a17b44dc8e73125a292a051c0a700ae14042ab8545014602345a88aaf163a2e8c21a80c1046a05149cc862112522eb44c840a3807600641b580a3079e0d8407e80a900fa08d2054d1f501ce24da051c01900fa08d493b80e7138901f605380570a021fac01f87e71aaa02b200cc0a7007614043f780a9003204d42e1836f0fb61b3c03e87eb007e3594061854501462bc44f58ae924fa2adc38f84351cc62f4417985f70bea04b2051c7eb007e3594061805700760c7428087c102162b0c7fc88eb186a1afc051412daaea3ddc315821d18d1042e38f83110a8a0e6c5ce92c525a24e0c4dc89b3137e18a43158761031a39cc46f8961107621441bf8ff9080e4ec4448829504463fda061cb350eae2afa03ec5c300760dbc3ed86cf0a02155c11a89530bda01f459a8aed162627ec1ed871f086a20f463f92d7127a26e43b0875f0c4e1eec337866d0abe379c42988290ace02d41a7407d846a17b402b862108de1fa425640198152029c28087ef0aae030411a89530bda28ac03e862107b6203c68f89c7020e24b455480192731030605380570fd600fc3f380bd00224b42054c057011a11aa053c0570076029c061969101525244235805700765a442808af70df6155c45290f500fe08bc3f785a9021608d40a285472392203c406861d0022165c3f480fd007e0d5465340a98076140405380c30df6155c3f78057114a43d403f822f04265a4405485a92d32257c0528333065e042c11a85470bda04b43f4803f1aca0304188900b188232540e2883c825b1fbc3f681130b2e032430e9037071e5ab44e2945c822745ec092935d178e0b941c8410b8b521bec3f38cf50c5e5a6a054c0a70a0200ec06196910df6155c02b88a521ea01fc10980a9046a1fac3f3803f1aca004472980c1138e0c449a540a9814e140401d80c30df6155c45280a921e9030e01d85010aae015c0ab82350186170c1b7808d021e30a45748af31c9a2bb2053c03b0aae015c053969102ae08d42f6810b0c423cb401f80e7138a59aa085c5010076029cb488057011a043c2ab8157046a17b459b875b17fe1ddc01f40a780760dac05387ef0aae015c08586fb190648ac32396990ca6084c096823512a6039c4518113167635845528417157d04b637d836b0fd61f9c41784f70bcd044e01d836b0df617b40738621239224dc4078c7123e9042e01d836b0aae4a64280805702ae3b4488b9261046a084c07e810b15922abc58e8a0f16b2011c0738873114624444e281431e4a09bc897868d019e0bc411f825c8217155c0ab823501ce00ec2ab836b0a02015c88b821311462714089875b101a394c1e7803f22fe08e4107803b0aae0dac88b82130a02015c76891e50aae00ec1b591170426105cb5440e78076310464a88e8814f00ec280855700ae229c05386fb02ae08d4061836b1a02445c94c85a9042640bc9308bf725de03f4a518017072644dc4dc8d2b18c647d459d8aa5082e2c4a061c50100ae155c0ab82350bda151c33b80c315922abc58e8a0f008e251c10388d52966547a061c55702ae08d42f68057052e1fa401f894107362ffc4df875b10764fea053c03b114e14042ab80570faa4b642d480a702c201fc10980a9046a1fac3f3803f1aca004405189c71bce1df406083112a3503065748a9d19762ada054c5570076140445280570a8e17b48e480a30eb200444e08259013a1fa4a0c803f1aca248493b871d17b22bb2053c0570aae) (ReplayFast.packedGroup 6 0x2bcc3c08e4d046a16d473d87eb291e3d4418d9354834f04040a78af3156e069c3828af70eb62bd43f4966524fa359417e926e834f05340988c9106e2053408081310eda058c24889f1034e019c80441a7a5f605320b1cc910b4659642bb83330d39053e3f78000820305340a786fb034e076c1838100829f076c0d3810102c6026c179835506ca2bac2d18637029e4934a478f5114d6074cae8935525221cf42b7956686cb005c0004355ad3204021a0cf8f11e10bce098810106e25a620d3c13124ae0406000801715d6048c080416383b604c4000801715d616d40b1810108020c1c05286fb190600541b8948f1ea2574497992912b86024a080c16315d2000400b8aeb0fde2bdc08086fb15e21c7c95d8131153a2bb455b86f5008e0bf43518aef2d9a28cc23b8bd11746271c3b08d2b034d04060988a9d15da000455b82fd05e62bbc5198621138e27144e489cd1a56318c64a8f8f1076105c8fa90f115e2464408083370e3e3f02179c1310002005c5758ab7153a011c3f782fd1c8a108c3f58a7f24fa3594478840282c7000400b8aeb0b6a2bdc098804f156e27ac246848914022bb41b889d315e2244c519816283b7003457d801702462baa0b1d041046904c60988163159d04c6098814d11721fe4099870b100a558a0b1c16302621f3c0a685bd03b6320c0c541db956e058c5788f5915f630fc40e8af6826305342de81310fb5058e0a685bd19662b3c55b87d50002062c37f81630df630fc578414d95d6005c4994131956e0dbc56785bd0faa3d6457d8131103a2bdc07381da82633d6457d85bd156e0dbc56782f315ee30fc578814d0262171467b8cee829b2adc1b78acf1eb22bec1798af7187e2bc42de83ab15de062c073803f068240e40a686bd15da288c12c8a331c12271438e8e9086831f042f492fb0fee559c4d9844d186a05343f486bb17750c8eae585748263348c09842f3801a2bec00b8aeb0b7a2f8a16cc741187a1be41178612853313ac5f94297928a26e414c42719166154a137c26f0be217b44fb887084df27fc592826b8bea21c20dec9ad107626845c683d9037a101212ec2351692009456041bf880606fc20541ff8bee17d467d8c410aca0ca4193824903fe0ec4863884882d305a43b48666840f26b441d89a1186a268c64a8a2d108a21c44068b7d111658a20f7c6e1048a1f145c78352804b1bcc51782fd135226844d6898d194630d441d8025041e088c103840325be10243f888711b7a39e444589250a1a14d483481ee840f0bf451789ad1076088c37989a9131a083c6518025040e434c8cc8dbd10e21fc4445840b037e07b412e892512e6142c1688fe10a69097617e8a2f135a20ec3798223040e385a111c3af06c9081e3798a2f1352263410782fd194600941ef8206841f1c9488f4025804a00a4139420785aa28bc4d18c950ebe21444cc884483df28bc4d48ca31346325417e86f303da07141698fe0838b1e1428687f510a20eb4422419183da102a0b0caa71606369c1f0831124762e4a0afc15f03162d6a0afd32517d64c940af8b4d063a57140c884ed22da268c67d8cf1043e281c1d5872b064a461c196830d061e1a2c0ce8a7110922ca4414842902c22c620afc1c5169a087c0af91891372081c67d89a30fea1f2c0f74207843e461c8f98e5f03df2d6c0068b5c82bf0eac1ca815f16b907165a6831d16b21ba40c58b5b0f8a1e8c4d18b5d19f61f94ae241918fca2d720c6cf8116b9062e017800082d70c248ba41618b6605845a6821f0f8a268c6788c9519f615ca0b0d12316ba1f1c4d180bf02162c1a0afc7e5160d0516383844d0b661504794412f96861fac583412d8b664bec81d40a98f8e26b441d89a1186a268c64a8c411d5e384c6dd8851145a1fc4625880d16fa100a03ecc410f722cac2b08563082610c4650867316ad015e3698d11243a53ca017c057140e00bc18e807d2992571446589ce80fb1fa40544057815200bc3f38057198608d41ea829b0616271478b92770ca22afc4fd821f1521015e096881d00ae01f490885b50faa382c054802f063a596427f91650fd2165401f861d04e101f6017812d1c1651d402b85b5103a1f643ea80a9063a057c0978235028a01f42f48d0680fb0eac18e87ef1aea18642e889b9192a39cc28e8c1d156e087c03e414580ae02a4096831d0b6a057c0978235005e382ca3a87ef02c20c241ed81450bd2174461086ae82c30eac5788ab713d62ba457696cd0cd62de472f864f043e1884732872900fa35d42f9884510a2028c1ef89c7152239cc8be830f1b9a20820a2c5b5063a029c013899a825f16d440e87d5233a4afc39c412d8152082466140a996ae00bc05e8b85137239cc5a78dff158d00be02b8a2707560c74054812d041200fc3f5802f0fd20044097814514162b1c17e86dd003247743928161138a27244e68c9511ee263441d916b0f26393c7f285f307be0f7441688492abe220c44686250a0e07b44e388cb1bc644042a985db22e205ca0b0c68d225e27d4b24880b2abe2ce430e818b1d163ec44138bce828b015c5138209079504be5138011041200fc3f5802f075617a497d8d7519be38b414989b9137626cc4df83dd0c3a1884695898d186a20ec0518b5f158e0eac43482fd2b06102c59c87251f6221140f58aac825b015c5138b59158a)) (q (ReplayFast.packedGroup 6 0x2c0c4d189a9135a335c3f28c95194620ec5a58d75170a273c38e84ed07ba0f7c0e288ab0bf2086c54582f703fb2534953888f03d907161d5823516921bdc3e289ad107626a44b789a319f627fc111819d2ba60cb468a87bb061e084c1308fd51686058623186b680c729bc0128b15046a2d2437589ff0f8a26b441d816100c60e6c79e406387aa1bac3e289a1186a333c78b8e53135a20ec4d188e119e2101420181c112ee0b244288b9311f623f444488bb03da07140318845243a344414a932f0d11018e16486eb0f8a26a448a89a3192a018c21982ff173a1e243c392dd0bf613bc22e84ca838b1bac3e289a1186a333c4d4891519460bf41a789e882c3025c57782c315b22c941ea8025073210140f381eb154e16dc1b480511c5d025e11a8b49164a025c5a587e516060b0c56c8e4702c2319a04bd1b3012d04eea5c833a8143268c4d6813b192a20ec68887f4812f08d45a483db164a27fc58180a106220e6c04b87c5134604ec64a88e120fd04ee4d18a5f192a534c45540a1846a2d245928b030736326c04bc41715810096012809701422d14096cb4116862d1c3f0865e8143009404b8b47164a0284096873f168904b60968b24814304b42268b430d3e16cc11a8b49042608bc56c9123196a2dc45a580cb13460eac5494097964a025c5a08707089a108204bc48f164a03ac5a58235169200945a189ff0da61f144d18c95168a025c3fa8c9b0e561ca445580a114bd025e2478b2501d6255c5a54025812e123c59280eb16961c042a08025272a2d045608b450ed23f24966813b0e3a366c3d8413b846a2d248b689a3192a421c9414097804a2c949ca8b410b66123c11a8b49168e025c3078ac122da0bf44d089ad186a20ec0e2813b0fca2c0c4a48e5308121d640f386cd095619820e2c23516924e545a0916d1352328c11c82552d0a125c10f8ad8827708d45a4916d134230d46368e5314dd025e11a8b49168e4e5404b8b41091e39b4599848d13fe2d2c38f81fd0f8a26344d189a1192a30d4606918b15810096592939516821a8c577813b0e022d1c0128f3c827708d45a48aef164a4e545a0848f1cda2ccc35189ff1582105c79d8b4b038a45b45a389a3135226844d68541192a328c61a8b8d10761294758880d005a297c6678759095a1c7439487b1105a27a4177888d1ffa443c20481ed02760c82256c23516922b045778b4b22da335c4ff87fb15b2268c64a802d094a33c4592841724661fd42f0839309d250b470144a181ca024c1bb449d846a2d2459989ff2c6e286c0ff449789e63542247c61d191111de418910688d71ebc32587b088b30eac54a830925c1110e696885a81ff41e491d80ff0ea910a62a087070f5910868548b44869f011c23289590eca43a440640a9846a2d244ff80a9042e0d3c52d866d176d105e11a8b490dee1b843768b1516864e545a044138e5221c2203cf111b664e148ca43d99cda2fb48de8637260505865818b8d186a058418892028797066445543b5993e35421c7d14b10a229521a2c66b1a5a2dca0fec23516921b9460041c5868a009611a8b490dca1c7c3e289a9131a07140fe90211c72139401241fd846a2d243e289a1171a268c6788e0d062647fa0e2c75f071d00964ff823516921b943e289a3192a1c7c5c287f5075a38e40cf89a9131a26845c681fd241633c4438889b004a2f4c1da824d069a0fe41ec878d038a1e521dac23516921b943e289a9131a1c7c75c8e790a1a0e3a0fec23516921b943e289a3192a33c438f87bb1c721fd4344819f03f90e3e11a8b490dca1f144d08b8d186a26a44c689a319e227fc1a1871f071e0ebc1d69649094a0ed41e587bb03fa1a221e5c34d07d229d46c58852876b3834189834c804b009453041fd846a2d245ba89a319e20a8c38f86e513fe1eec0fe83151c721a1c53892430bc10e3e4d18c951d910b0e1bc8949072a0df44d6883b080a0c2c4d18cfb064e06549148d8711c20dfc161908886fb08d43e38b4886db22ec17f4365846a2d243768ac084c727fc152882d10ce21c44928845123608d45a486850d022d1433e8b470f8e26a448a89a31882298446e834f0aca23e405c80a904c620845998031162a47f45a1836508ce25421b2c9a912de268442e8d190a221322054c235169226d415289ff108a02a411a8b4913fe26d4152868517e50d76339882886ab08d45a48c590bea329c53743518bea317c3e384eb0ffa268a1a7c68508b1098e2b294a701b907fe3e389a1182a1c4c634414386121f1c4d08b8d186a480c4d18cfb192a23e431f80ab06a20d3c0a18aa50e2648e448c8a3a82871f1c4d58ce7134633ec18480d92cf2376c0a1826303fd0cce598929f165d0c6e1c8828b85ca0a2a179c35d25550a5e37e847b025203e422095b508410a3e03a859f051d076e1048ab4834f1da43d8414f83c253920a6c66b1a2e134c70741318be20a5a080c93315ea1f9c0808af3029e1fbc3cd881d00da04c454e814d034e17a42488aed156e2bc43278b7913d62bbcb6685f10be6408c5d18c68834f0404579814f0fde1e6c40e806d15d22bd45788ab70dae19ac0988a9d13d62de43f48ae71aca3cb45ff927d194e180c3b189b9137e0704739883b1b5a29920a7c1a7159e04040a7802f15f5069e0a681a7144e2bda0d3c101029a1db457481a715da) (ReplayFast.packedGroup 6 0xfd43f490db0b6a0cac0ee8fe30ae90cae1e485b5014a0e446f785710d8a1b34a4e942082ab1fa43f283c902460294089945d138a32542e487f90166495c38187f507260cac6058bbd2b4631dc00a8def02a90cae1e481230fd22d7c3f280b30fd20f2409180a50202044ca2e85b513a60f6c23785e9139a20ec4e4898d002243540d2c791081214bc0f381a4822717241e480a50ff21fa430e8621022627244c6865505630f2409187e90022015455f8b3b1a6636f202ac3c9024616d405287f9179e4604183948f22f61bec9aa80551ea20edc5044113814a0f2409187e9002216d43fc804f051220342448401179e487c8c083cf291e0c1c8bd93550df60edcaa98112836b1fac01241a99bde4e341c841a58b6a1982052c7eb0149061e0da83cc814b02940e34185834a06a474540a5804a061c20e881307921fbc09185b5272a1bec64187831a761fa400880a50d7a095c12a83571f46111c0c285750bd20ac20c2d09d065603a40c2869a86573bf4a9c8390830b26c40c2839085632b7c59c83ab18b502961e485b50df634ec9ca878302a20294acd8ded06560a14668837b06ce0ac407c441d805e10742c383c90b6a0dac21292fb2cf64d1c0799354884b01dc6cf441d9026061e3f483c9004a107401781870fba2b7a0c3c3c90fd2107401786770b6a1fbc37492d5084a34ec54b871102a210440eb83b700420fac0c3441d8cee02f42da8123002210741fd8b39084b004433b80bd0c4227d423789c7138a17a47398c950ae21fd42118393140a19221fdc12307f5107633b86cf1aaa10746848d4513ea10844e28e9115c110864fa89c5139232544c68b8527f9105e00b881d17ca34040178ad487ff02cc00b8b2a87931f941bec0b306cb005c7614355804e00a4196434f807e2c321a5c21f23e63144192819b13b10c861b18e2124c10a561ea897707fe21fc438829520ed00d612a8a19193a038a003cccf062200d4003887a85c31bcc139426f887621d2131c7b90cfe4fba12ec2a5134633ec4d08ee9108a2914335821911ba221a11ac30f1051081e1f384248383293444841598f8a26b441d89a319f6017c1d48ee901b6130c3de830d061e4fbc6ed8435084e0664410840b11220bf411240a9886a2f14a5593ef1cae034c5d985fc80d7214c18c882880c7529c06d868514f1009679e8957046a2d243e389a3192a1fdc12e8b45004a26e466b837c804b2b0411a8b49168e01ac5a0808716861b843e287e9135a20ec4d08c351e7a009450d8557160625241cd8062810f1ccc3b492eb1c0a0b843f489e51fa901ae79e8235169200944ff87c7134626a44d08c41192a328c4b78c35143601ac2be854500f600b46698e131d5e28b4054849d101e20345a182d316fa081c1b28ac11fc2021a05ac0bd210d02a67578b72810f08d45a48ac10dda3cf401287c713463104035854500f615f464a8a1b1342275c61a89a9194633c405a89ff0d4632c40168e13093a312c16380a9040d01ae11a8b49168e021c5778f3d004a1f1c4d4891513fe2ccc1aa8159154e01ac5a1937f162a10d437581c10f724fbc06788db00662b020e0c2351692021c5778b47166601ac5a1937f162a3cf401283550f8e268c64a8a1b19e202d40e0406b9e7a00941aa823516921f1c4d18c95143633c405a866b00d62c540e0ce151af6098c10b8ac080d719ac11a8b490da62ccc0ac8aa71e7a00941aa8b470f8e268c64a8a1b1356339c4d08c35135225bc4ff848d005a334c69687cd145a21444a8880f00d64fda0acc08715de123c89a40b59e7a0eac11a8b49004a27fc3e3929f136a268c2fb85f50e5633c467d884506ca4014b5c88dd24320c3c53880a1a9e24fba04bcdb713f21594274842f108a20a41878ee8810f3cf41ed8235169200943e389ad107626845c68c35134632542ab89ff143620346438ccf00c60eb4043857d1d621c4c24e820705a64812043c235169200942ab8b470f8e268c64a89a1186a26b441d83db1436018c1d68ccf190e27fc4a88355108a21c44a788bd0c5a021c1e44063880a1fd420187f71a2209bc4bb4025804a028405a89a91946025c03186a301422b0417e8025162a08d45a486f1134226b461a883b2c920d2c90a880f199e10240e0885110a6222444e815880c702840128b430eb602d44d489a1186a202c4b78063101902d658a82351c362d22031c0a116861d6c56082351692009458a86f122020f7c1ee87810e2a2c940318b41012e2bbc4ff898d122a46646de85310a6625cc38e885b120212642328ec50f961ee43dd8825087a268c34d847d016a429c67d8213154e0ca40fe8ad88603167c9aa40a181422b020e2c6df1df502865a380631682025c57782351692009458a8b250dee071456c81fd154e1f2c4d189ab192a339c79d8b4b01420ebc161c3010fed07f62db83691a85028611a8b49004a2c5437b87c5134230d44d489151346325404b8aef168e071456c8063164a27fc05087f70fe60e4c1d682ed154e011c0fe884900ca240c49391df1df507f637b84e709d6308a050c2351692009458a86f70f8a268c64a809715de2c944ff80a10fea0e4c1d685e105da2e6c2748c23154d028637b87c5135a20ec4d48ca30fe213b405088ab0bf20f7c54582f7054a07f20e2c2351692009458a86f700c62d044ff82c30f8a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1db40898a01001a00fc0958ac916a22d645bc864f0cd6283ca3f839b07aa16d43ed86cf0216271c4e289cd1bc63254470883b282a421ca8a84050fce04b427685e903d2010c24b8a65116a07dc3b182770d660e0c23389da82570e6c1ea8bf50d720bf45a684030c0e4822089c00d007e0004089839b025505563f380248227003401f810b06d604041888d6523aa0dbc3b685b5000251fc5078ac916a20e6c09984892a6e402c5ac8405146e325408981e9210e54543b1814b89da2992099c00d007e00041cd8a0f0202359459d877d11aa379c64a88e111de271c843951513a21014757927709da066414a412b801a042c1b58d6502020dbc3b6803f000204cc061c12b018504ce006803f02160dac080831123aa1db400084892a6e3fe45fa412b82562a645618da721ba2e72095c6b91ff2070c554410b8eda0004006803f266a14b419e80b3956a2b6c052c3d50d71015602a85a9001a00fc183810f014a523c9aa80772af200e4ae895ed02021becb3083110922353c3e7856a807316a4a479355045e05441b58d3b19061a4c7c5835b00720a0c108866104a21b02052c00d007e00041049335156a2b4c40b8ae11a52011c17e83d5080623bc4758d2b186a371c72982390eb2270480e4055801a00fc00085a9024631849858a27103a00bc3678c8f003604043f3861f200e340401284ff22ca2a6c56e951915b64cd455a89e715a616545bc83d50c3a203c7968e65139a17c441d8c0f14c9006e40e8c8f2616048c006803f000216a41a1831107c2402c00d8c950bd20034653803e8037168c2ba917702961242008c20d055900361e48011001a02cc085801b00aa1fa405281010b6a00bc40e8e0b16362ce456f8ac71966356200ec7e9025500463f4801d0cee0044095c7e527b5044eac2800080231fa40088b5f02161fa400e80a5020225a4563410b80aa042a00ec1c7014a04041ed812b138e27144e688cb1bce325441d8365003a161c1848d75075649547aa8c11252e48a422c85e9179a091c4308225014e0704822401d803a0d943f480bd0eda029408083db0256271c00e83650fd202f402a811300223b440994113803a0d943f48a270179007600b87e916561fa45a780a502020f6c09589c50fd232545c28113003a271c56f81338fd6378c6f380a502020f6c00d80550fd222e44bd892b158d044e00b87e90f82044c35d412b802e01543f493c102272cac5138b4e818b2d3c45c8aac803b005c3f48b2b138a32543fa87f3072617a45c285870b6a015440990ad20723b446a88a6701e61a9a00dc7e900362d3c3f4805516ae1fa400e8055158e031400d800d016602f405293bd0202091436b947308ae23544e283531f725172062c7e9003a00341ff401d8fca006c3f480b300aa52cc52b8b5680371f941be85a30036007c22390390aee032c00e88b91f4a1c143f288b90bd20554059401d8b46006c81c85e9088e15dc52187e9014a34bc3f286a701661fac008801d1fc64c1430e8f1d00424bec13e83b7045e0e44a23871d1c4d007600d844700aa168c52185771a5e1db40b19039249a026c3b68a430d4e074c0f092fb09f61f3c2f2401b80aa0294062876d003604cc00e812b013607842439180803b168cb2b401b818a1db42d18055014a006cb2c96611b0a04aa00dc0c5022608aca4b82810eda006c02a80a504be0e4415e869b0e0a0072089c1130b464d520aac055014a0404ab084a88227031402a80a50eda168c0398a432cc2361409580c781de0dea062c5a3018a528c2ba8611018a528c9cb807913da0314a7a8055014a1f94059802f07ad03162d18055179e1664293876d090d006e2d180550036031406380831795006e0c287eb03b2006c0ee8bce80ab02941e4805502261c740aa8187272a1bec490869b089e111c4d881a50b460a241c882532bc61de4b3e857484a7055402a81130e3a061c1e486fb0d3626c405293951242111c0d28289072232143f5817d04a50a2618f83f1178d094e2d181d9018a2f3c3218574834b382435e8a2304b1061e08987e9030d055608987e902aa061e05e81c682ab044c38e805507924e5437d89210d36113c223853d057208c41de8e09030e3a2a089c7eb004a029408087e90792048c00885b500aa044c9ca86fb19060dc400e808d0d7a0a2411c89c71bce3c3c55a8d291ac5044e3f587e90792048c00880010b6a0154052810107f6055436781a50fd2015400083c902461fac01280110225069601281a515361c3c56b41a5804a0adc18489c7138a39cc4658c63192a1fcc2f481a50c92108c5638e310af506960128651166a38fc55441558fd6009405287e90792048c00880010b6a01543ed837102272ce4210808c80ab0f243f487e50166044c02a81b482271c7405e86fb1ea101562e480a502020f243fc87e502461fa400885b50166044ca2e89c7139227346f3898d1076055471385e904a60154158832b0df640e47c3823907b60d4c083947f15320bf40d2432b82aa1fa43f283c902460294080811328ba27244c685c90166004471385e904a60ac44e38c631bce0cac2ae947e865702943f483c902460044089945d139226340aa8d552819094e3f487e5014a51744e28c9501660cac1e481230b6a02943fc87e920721bec6a895a304a61212195cecb014a0f2409183071816) (ReplayFast.packedGroup 6 0xede80b842c876b00ac53c41598bda143a068c0d1069d016602c81588747188c1d1438380ea33fa08dc5a502350df6380864c86ef106cb1d4375aa1204b2100c20101cd0dce51080ac811f023c0ab43718b66173a1b7c6f71fc10dae36994f286cb009c650435b8dee308a1abc3690e690d0627184b6867b00ac53843338e0212fa195c02917b50c862dd8cf6863f1bf466543078b663b4a178c6fd09750bae2db958a85bb20ac0ab42cd8c2e43b2040c08102450af6152855a856f1cfc80442b18c6e2f72156d07102250a6eaef812c85231554096428996da044a140cb6f021d09f620d84a284ef179c012426d836a2b4212fc52925521dfc175836684b71b6435a408da9ea0232129c2dd06cd000600084a08277000409d422780020cca112c001206105e60008178842b00045bf420f80024ed2106c0012c2107e60008a5283ef000496441db8002542a0ecc0011fd107560008290838f0004a6541c3800237420e0c001289906960008e0283170004609418780023dc20c2c00106e90606000837682cf000440f416380022b2a0abc0011425052e0008372826f000457c413380022d92096c00116d104ae0008b1e8247000459e411380022cba087c00115c5042e0008ab08203000438a40f780022d6a073c00116a50386000871681af00045b540d1960e30c458240cd8fd20d3a047c02b1406281c4fb89fb0da6023a062c0931aa23f9c2bb40c380022da45878b551ee62b32059c6eb13c10296336866f14b9023607080c880db15842b180d714e101560008b6080872b44587929f069d00fe000881f020500be87f871a8043140c3a6401b95be2754563401787360292006c8ef138e48542048ccf0d1a0c12000c00d007e000400b801b157a008456a818b053623b48598b2d005e4714551402f8002005c00d800d007e2af40108ad5053623b48598b2d1c162c441ea839b08060bc420289c5126e0c2c0c589f7172a2f9c5918ccf152229a44298215019a04dc8b988288043006c0008017157a003401f839b07aa27dc3f7831d00421364588802f1546011c0218b2d0d720bf46af86f51976100c47788ed11e234ac64a898d1b8e329c10781f91656089c3f38897004a17cc42640438036000400b8abd00421fbc26c802f154616a4006803f07360f544fb80f72662105c0ab8b29164e0404012950d016209145bc8de70ec6499447789c70e521a34532402f84da043a010c001002e006c55e800d007e0e6c1ea87ef004204040178aa3008603dc59681670d720bf45888b2708061bec1a040438036000400b8abd00420404017836b1646003401f83d502ae0c8401280fd1a3d00be00080171646003401f839b07aa484440e8b2d0d720bf4593840316565a443f388eb1652352401240218036000400b800d007e0e6c1ea8021114e207459686b91ea62c9cb488b2880430c441a18b2307360f544fb909f154623546f38c9511c223bc4e39087194e41fc6678eaf0295006e006803f000216d40108123144e20743ea87d900da1b3c01787dd06de04046b2801b008623546f38cf1192a23bc4e38f17199e187406880250ca220543108627221619ac55f89fb16262a946d6839b14c9010e006803f02020c4475390791fd652ba017c5b50042207403687d50002048c017800d007e4cd456e83d50086421caba89b915be1874631805501a22a22021c00d007e00040108123005e0f5456e881d00da2b4c51385b50faa1c7405e919d00aa009456b803988ca0252010c00d007e008410480390a5a076c56f87e705fa003401f800107360f5405940398042003401f83d5011a010c2da80c3007251fc58e8047018a040469d86fb1cf64efc04a8024818b51fc2da800d007e0c44166810722be032c0c040c38afa16d40618997158d030e37d8e7b17ed00e6006803f00020e6c1ea85b505fa00e469d8e7b0167009493792768073003401f800107360f5433b810123ae23bc4758de7186a369c93b81550189008604680430b6a008401c80251cf6030c69d8abf02162cea010c08d008616d4006803f000214b40598abf156a008414d851d020100862da80010fde003455f8ab50186062c0a886fb1bda0c7c66880210d8a1dd43f640b3801a00fc000804301ce2b5c02a8ade80731724006803f00020e6c1ea808d008616d405980391a762afc59d86fb05fa2cdc201875b241102ce2e4800d008600043f7811301662cea089c04302162afc02a8ac6821716d4006803f0202523c188808d00020e6c3e091d71ea623aca9b8b37186a1bec72995d10d75030e2da8e45089e17fc81c915f001a043c31787e718d502ce02a87ec8073043c2da80010fde0034a47935500ee55e401c87ec811b02340218307001a00fc00083d5073602cc01280c3157e1ae459a40c387360f543109277258a273438f883b2b5d02ce006803f000202341cd83d500860c1c2da87ef22be032c3f380bd0e9e418c8ce8a47016634ec1b780c30201023602183070b6a00043f7800d011a2cec099852d06d634ec3888bb51432024c0ea8c6504ae042c0129353148d042e006803f07aa16d400086211a3e3cb407e85e919520ed4b4f404382161db42da800d007e00043f7811314021f6c1ea8043101a4f0440787590c3a034412d92cf179e4f84239952d22ee4bec30682290506489c7d640438002)) (q (ReplayFast.packedGroup 6 0x842cf815125da003c307857101961f9407a81d7087e0054191861d03c60b3441380f900e60bd406b828c8647565c2ca42f588f6556c6d942cd97da165c06b861d051b1f1461b8ec081eb003c01080eb21ca167c0a892ed0fca183c2b880cb28f6198430e80f503c7043c1a7830b072a0f54663832681eb35543f0851c81d7003c3f2828d03150086307800f004216dc07a81e310361f9407585410cd207cc0f88a11288213dc1e28e8f055e0ae421f8d99297a1ecc07292a90421078e3f080210c1e0aa487580f50196078a154c7e100aa0a363f081878fca425c0a4cc550a1d03d63f0805501ea008400787e10b6e183c56f85750fca003c746881b019603bc508944107263a3c5df83270d9e231c3d78c350c2903d60c387e1004216dc30787e51aca003c07a8fa921d6032c1468323089e1b3c69e85b71d124f0430e80370a8605242cb428d9d1a355456f8503161103d63f080f4846750e446740f5804216dc307823306461b3c07a42339aaa03d63e289a1186a027c84b40218c1e00842d980f5103606ae2a091850cd206ac2ba40f5830e008407a90e501961f840f1c00f15be1f947468d651612078c4e388cb2109078ea2e8bb9278103d63f081e3212d008611987e10fca03d41468021212d03d640d860f001e43942cf838305521d0440381b10a7a46142688c3d0a7603d2154c59f0c1e15c440d83470836596a146cd650f8e268461a828d212d08ce0c387e1212e078c00790e50fca359424287c5134230d42cf93c128ba00dc30e8d3e83c7142c3e34021826e042c1a782a90245003e723802107860f041b882cd0042003c30b83bb0726061c11987e11036425c3a3853f0706167c3e389a1135a20ec0f18c3507aa141c58041e38806101417781e70f6e1ecc332852b087655540f181e11b4508ce119845305e913e655296a1153d114e01083bb0fc251aa119c021001e185c1198d55059a0f0c1dd81870b3e1f842b8815109f207d428f42f58042003c30b82331aaa136c1c981870f9626844d589ad186a339c41d9425212e0f642dc87a1080610140f482f487b349dc59d42cd8fc200841dd8d65001e0e4c0c383d9059a206c3a3853f0f8e26844d68c351076100c1778c790f650f661e183c106e10b36010800f0c2e0b34872859f0ae2200408142cd8042003c30b82330776061c84b8d550a3100863f0802084f730b4347402188a6008407891408043114c8a080f308a6008416680790b42183c24b82290fca0f640a881d7002a094413d43d99bee061c22991230c1e0f646b280d71a7a4f02010c453030e1f9484b91230042089428c44538c1e1f8428d87e508a60bb40c3802121ca167c24280f302a215c40fa947b0a3f198430e851d9e5e2c2228dd0970fca061c01084850a331f2c4d08c350a1f2ce4283d46b24ed114e22987e51aca425c28381868a17268461a809e88a7061c9c890e50b3e37dc2b8850b1aaa1f94b2d841b08a613e4a7793050c3a3c543e2450b8b3e43940799355045e069220ac0f10a1508ce00783bb0e96113c65b85788043206ca2080210e9228443a380f3082a08cc19f450d87aa347a285c4490e190bd60f582f48a0f4c2459c4503872a2efa280d593288913fe0aa805489f717b40aa44f78b7615c2271c5ab09c513ce05f84ee899b16ac36084cd19c513be1a784e78fd20152121c761048513968d186c289c71b04b1744df8a8e055226cc7e915a113563928870818f031c9aa44cd8b56566a265c6d90eb630ac5b844c7825a2d7466a8b66898711a441044bf9eca47d225dd3332aa20d82253d135028a167c8de81512072165497684870a761982142c4170c6a1b0431b81450b3e46f42b890391a721244a468251086650041168284893b18d41bbc81b100e167c872857103620ddc69c83710a82129cab94377a1ca06c42cf881b0b32309c24e8826804b009409384328137026c09486370b3a0ddc33144018df212dc04c809b06061ebc3d885410cb6054420044b7a3464b3400a853b2ca21ec225ac6f9234655749668d4d283211fc75244b3802a468c85144af8b3e1dbc2b88151002a468c251879904ae428c9b7834722ca0b9c74f44ad86d25332254c7a71469129632b87ae89471be43cc44019c965064aae43ff87fe100403c44a1816e159a0bdc17b04ed107e20f90aa893b0e0c00740018002178a19dc185067512466a58ea11f610d5e1b48bab06ad123e223869889130fac12b818106bd00d61b4905905ce46840908e9d0069033e067833c890b584c56486f7163911f659f812d17422cc2190c523085905160a283211bf511be49c87c288db04845bb84b51f5d11763e189a31882142c909915710b511663c684e70f25115e37595f885cf46841739058889b07cc2008660887b1b0489a40a58f72029209fc621027d002e36b800a82d31be40b442498f7609221d1c5471d8d0166378805886b307a41d142f386b20bca21dc5c90c7910ce2e487ec885b172426a41898b920622012d49b004905fe0bf8024884b182c012417b82f60092210c633004910763188024882f18bc01244018c0a00921ffc60100490fee2ff802487eb133401243f1803e120486543e78f02035a052c7bb014904fe2a6813e8017002c23643cd97ae53fa0b4c73302d109061f38240820727c408143c9803e38221dec547128d) (ReplayFast.packedGroup 6 0x339ca1289a3192a26845728adb15aa2b5c0168e130e2628b49848154876b2b7c3e389a3192a0ed4243c00f16c510a60078b55076b02f45c242c7801e2acca34949f01b20ed2102c00f0b8e13f471987c31356339ca1289a113ae30d44d48ca3134632546208429040a37e403d90d9043e211406a8c15058e2142241c9a319e23104200446d887e119eb38830d061e0cf2229cae7153e133c580443f81b21a0a214c8c9043e5802213c5b30981106e9de91f3158d101e1739035234110065a78b1b2822476a1b7cc1915390b46168836e87870f0c2b243c595362ad48d88ad287872e5c06989c286bb0eec6aa433796761884596840726122e8451d82d50a2a072423b432995aa151456b416b8a8e3c02002cad515ae1884002411190d621d4088816a81431f1c4d18c41006a33c412b882324320c3c19e80a085bb19c41ae88f884af1eec3e389a319f6310412b9207104619b4131c365065219e413142d990de044211ac76925d5002e00582171c2906be1f48b92835b33ec6208df101b2360a0c1c54b0a9226a44b789a319e2211419b890711ba2f5400541498056009c0148e6b13cd026e16e89e680fb32e44fd400f8fc2003c02a4057910a250a007c7e1001d006e185839511ca361a007c2351036006c3a090970306015c3f2800f0786026c0a4807d0f8e1b3c4d089ad186a20eca3e861d035a0f54729875915be53f43d741ad960e1b7c57e85410852169c89a9555035d01f62a387c3134626844d68c4119f6238461a883b17de51f458483d51ca62b7c21f830b1e9e422491485cd00f9026e1e182350306006c02b87e50e82206c84b809b0d9e1f0c4d189a9134226b46208ca3186a20ec5f7947d0d1a143c30e8625226a2c241ea8e53087e2b1c70c8b570f9a2ab443a8047133e4da45324187a6d221c204dc7412d25015e37c881b0e82392c84b800f0fca0b6461e821300ae151c21184b70f8e268c4d08c41186a15842f4880708360ae41e28401035a1d6472989f501362c0202bcaff15aa0f5418583951b0e4ce446382ef186a1ebc3ac942880371f9484b801b0306003c5958187264a015a036d05906d211b202bc547277a1f0c90c89a3134226b46788c41186a20ec48b947d0d1a18743129135169e51ac5848b57155a2a3c02b831706321f3403685ef2abd061e28789c719ae57fa01ac5470bde508a00dc183046a1f940c3803526fe13f43e589a3169e33ec00d8b08806b060c11a818726fe425c3f28781006a1a8ca3584fd0f92268461a868d1352328c4068ccf158e2ab423b8b1b008e443a1a6cb2715fe2c8c55e86ed00dd09c63ae86ca83071f8402a87e10305091e61a8b8d05525994667868d0f9a497c1a68853048e1ac435686a904e20f32154cc35171a1a341544183884e1f940c1443f8eb210a458d44278fca3594213823488630fa41544427a12e003c57a87810f8e1a8c4d189a1186a2e3434684270f760aa2213cb2b0a8e586c47c441b9d3e3792171d2e515b50aa690189e8846b1f8402a87e105521f9411a82e30752109c20d94c9158a4f0461b8a2e884f2c2c5ac94351ca630dc771441ba8d633921d4c5a70dfa0ea2204d49115ee2b249d58b5884bb1b6412e44078b0a2cea1e1c00f16550f0620b859486470c8c1e087750d810f061918e8319b90c8e23d90a306450eee2d386cf01ae0ea623d8dec8707095c397437783da2a2a1afc409150e1012127c21f134626a44118ca3049e5a121a3c4eb09da36ea12ec7c7135225bc76289a1186a263c4c689a319f631042a28e132c9221d442981d724323ba43398a59104a58ac5d384ed04b9080e101824a81df2dd44d18cfb19e221441a58e0f1c1a03bc45f42e38fc208d43f282e305ea0152191c6c117050bd61128b0928d61f0c4d08c351e2e4f0430e8b8285c701543f28b5f2be21f0c4d08c350a1e425a04bc6e50f86268c6788cfb1716268461a8c410a8a1d843af96b91d5e090c4298851012e036c06983b6846b1f8411a41f787d607dc3b98483080d0b366788c4111f2521c5ea4139886a151409c94a710a2276452c428d8bde06546ed42578a8e3f2a086c62b021a28ea11ac00f0fca015458d8b5f16122caca3586f11c3621e44d089ad186a20ecb248ccf158e0bf47c48409242a0e5c834955f109610c422e888d06b607b2108c42703ad018e03185fc83c70f541ca830b064a4ce446382ef186a48343d841d7861a08d20b7c16f286506ae23384c510bd03d610c8c2e81df0ea44ec4021826a0602007c0210c1e003c40d82a921ca167c0a880ef03c606ac97687410946127433140efa1ca183c9bf80f503ae0ddc0778a1083570aa4010800f0fc2078c0d5805483c7167c307857121ca1f9440d8b770eba03bc20d8487142212bca2041ab8c1e0aa42cf8571001e00840a890e50fca206c3f0834725da106c33486630a76187425994812bfd03d640d860f0b6606aa075cad70c42535a007c0210c1e03ac872859f02a215c407a8b770eba106c00a80e504a24e2c171800f018e08ac108400f804203ac07a81210c1e167c2b88b77083605443ae801521ca0394128938b07d6003c0f182cd0315078e69c80e1178d03d607590e50c1e167c2b8802102a2003c97680f5224651ec33087e10c3a1b0431a81e300aa121499641e384ae06041b1835f0b26140207ac0eb21ca))) (q (q (ReplayFast.packedGroup 6 0x1234038800f142e2acc5ae8afb01b21b4c3358daf0612268c4d5843f1f8a33c46208cfb2d7249d467385491e32237410f8221105220fc02681971092256c9218568825f050c03886d3155603643e389a3188202fc934812e8287003c3c08ab3001e2d746d789a1186a26a44b7866b0da60d0c2be848d1a5a121c26f800f1b5e26a44b786d313465ae467d8c4119e219ac06c8a17087e2a3c2b2830f085e075c412897911362424b258d1709a6080c8f98dcf054e1cba018c03100e21b4c5558b370f8e15144d18c41192a06b46558df908cd01c63e189a319e2245c3e189a3192a37e46208e332d72033c3dc87bb0cd601ec8fd80711555033e3e189a3192a37e46788e33256a211446e9219061e0cf4a6f8c2e8063003c50b8ab318722d7459f86d30cd636bc21f89a313522684620896f186a275ca4f943f22ba10bc0eb87cd10a5004e00780050f022b944f38adb05c62b7400980cf0f862b7c4d18031026a1002018cadd15a60b8ca8c87c3135225bc4b18adb1c2a003c5728ad30f86268461a89a912de4c3c21a8bc10e520a943c0800f15362b9456987c31356339c4d08c35135224544d18c41086a279c55a83c5042e0d6c01888cd1246105c42890690925033e56d800505c62b7400980cf15be001417187c513422e345678add156a4ecc26c40cf801e169c56e82e32a322b6c4f38ae5019e048405285ed0f8a16444d189a913421cac64a896f186a34b43468a1b16e5043608687c2819f2b7c26f80ce827f419c43c40cf801e2a6ca8c8ae505c648643e189a912de2b744d08c351a5a26ac6738adb1346483c678857d13ce2ad4b38907b108a2dcc483906900162b7c09f80cf26d60cf209fc4fb1ca9004e0078ae513ce2b5c19487c32046268c4d489a1188232544b78c3513ae160c06a8b730e5653641b540058026044c08780e7000a04fc3da820d028604dc1848163001e1ed4095810f01ce04b402a84df0dde126c10f8bfb076a19bc336849c876b454c7de4143801e04ac2d5812d02ae04840b180a50dde17b45c0413f8026044c08780e7076a04fc0a1449d86ca1ca4624807a8937087c39583b11d09050e0b1800f02561bbc096815709f62e0209fc00f076a004c091811301ce04b40aa81430bda04fa1dac01300a90b1e05f8b088027003c00982c715a90876376821f22da268c6788c9519f65ae46fc80ab248a58ac422833d09e1004e00983b5000a08743da84fd0f92268c24180bf0746004c002821d0f6a0ed427e87c91346120c05f8cfb19e21ed43f48afd25724cd4b2a4483801e33ec6208cf116aa2c846b596b9001e2b34a3491e11f9e2f547ff8dcd230e13b4153836485231f1c4d089d7186a03540ff421d843a004c14883b488db11b4238c7fb15d911b638983479c2628c2148d26302a908760078b3f18720ed4009800f16aa285c3c08291159a51a43e489a3134233c46208cfb13ae050c5908bfb17aa3fdc06d9005068e0a9c52441438ed205543eb8f1e8027003c57289e7076a001409a878108da004a086c0091345029620b859680272b6c8b68ab4800b001405281130216043400791fd0256043c073812d0fd2058c1a7801306160e843dc8de0821b0154052c00f02860b1c0078143014a08740868b551552563460c83a107471fa4582410d800a08748fe81430f020e8c08689df15424de4236c9a3080300240aa43a3801e47f45598b2101b24de44d18c410746055210ec005090e02f43e389a319e2310464a883d082e2e0c2004143801e00143c08ae515b62b543e389a3135233c4620891515be1da48fe8ad30dd6530456984350dd62a6c4f3857d0d462ad41e2835b0062116c2848923124a1b34483823908e231d42a4821d294e21c2052c00f000a02940a182c796621f1c102c9a3017e24fa0a1d37f028613f43e489a30fd2003c1028b05017e2d52102ccf1040a02fc95c8ab9153e2bf4b008012840b003c5598b2109362b320a1d37f090e02f424187c680e301c442240a5801e00149bf857d0d461e045728adb15aa2a6c56986eb086a1f0c4d189a919e2310448a94c115be1da455a83c506b600c422d850912461b348518db3120e4654238840d01f10016102800501ce043c089810b024604dc02a8163001e0c24096821f09f620e2002c205058e00145518b2315d6041c3e389a113ae47d40aa4005801e001410280a51406050c5aa40a5800a0814163846d01361f1c4d189a1192a2e344eb80ab1bf20294086c0d9093902965528a9d0e2604340529616893b1f1c4d18c4124d20552236c00f15f6003c55980d90612003c6288acc800b081416389e715b62b5456b8329159e1f1c08689a1000a0552163cadf1656121c05e89b501361f1c1d883b3134632541c685f5108a0b1c0a1caa9166a2bc42a2810702850b1e55680718f8e268c67d8c4101b201c446e8565049211b2102c00f040a055c096810f0226042c51c84ee840b003c3e389a31356335c6788c9519f6339ca1283b5030212741028b2715462cc455e94cf075600b45c284af0dda48d494583250e522c4418688491b9a20a2102c3b5093a1f1c4d18c95188233ec16380ab030226ac673942519ae1e04257820515862aa459a8b8524920d4410d8bf2895f1da43808f1f21a24b3423a8255192601041b083cf139d0b1e00782c716a9127600787c71356) (ReplayFast.packedGroup 6 0x1ec05740c3801e015c0da80c281ab275c61a80d5182a1d4a0a6c00f213105260a1801308e1050e3fd8ae882732cec097c9d7186a153431089f5182a03546258476822326842a6862113210226007805702222d5404493c91369037e02f821b05ee3e6c196840b061e07b443180de8113003c5a88b5514061a8c38e80bd025e1b3c27e91fd166a15343108541279204e404484ed09c2456c6ba41399586086c0f183a2811318842a68bf30e5a0fdc2f989751366316c4bf8089132104be0078b55017a33641d1411180ae044405780ea8223015c07580bd02221bb43e389a3017e52b2088c7290e561f144d189a1135a335c6788c9519f623dc05f8c3510760fdc0a4884d10e22114460888b10fa0eac4e7868d0ff60f3c1ee88750a0a189470b851102222adc71581ed026a45c40c081730976176c2a68abe8223087c6e78325031e1ef42ed40eb801e015c06180db801e51ba054c00f142e2922052c7010a82109a02bc00f15b6279c57280050aae2ad4376916d134626a464a898d00ae1c7c71c80970fea067c0168b9b1cf1015e02b910881430f84218405795b62ad48b689a1186a015c3518005046650e41eb868d006e138c16089e880af015c0028adb156a2b7c007855715ca279c0aa80979c721c7c5ba89a3192a1fd40cf89a1186a1b943d085f1012e2114b24868d10a1025e5ba89a9194626344d18cf10dca0a8c17c868f0f2a0b8424a8eba80af2b6c02b86ed1569015e00787c51346325457280570fea003c57285872669015e0078ae50f8a268400280bd00ae0552031c5410e02199a02bcc3515c21a8c346805715a6004c56b859f006e054400a82c10fd227a41ea8ad080af4dfc3f480ea8027275c61a854d24ee27d406a922105aa11da002c005044a003c00980e7025a0014099871f0226043c0ab805711da26244e281c3170e396c4dc8219044239cc49680972c9221b4031409791c6025c2fb80db0392159c187842f1049025e1358871076e10dc069856680c721d41218c732041015e007801301ce04b400281330226043c0ab8c9510aa1c7c3f980ab19e2156467d8c41028609241e14013801e00140098ad516620ab40524013800a004c02b8ada80b328b44388d2d18e6144c44d86732332092a02bc0570f8e003c6aa8b5116aa280c4d189a119ae325461a89cf247a215451683bb181a2cd202bc00f16aa1f14026c0571345004e0028013001e035c96a87c5134626a44d08cd719e225bc61a8917009a591464a8df902222d62026c00f01ae4b543e289a319e2245c4d08c35135225bc7e68b6716ba305c406866b0f9a34b41ed83df009a03ba009c005025e004c007812f0d46001450b829b16ce1f144d189a119e233ecb5c8c35171a2e2cb24805915f656941848f0f174a333c77488510116211444f912b04990166007800505362d9c3e28b63134633c467d8b8b135224546208a1700c6025c1918b2100b235ec5e282570151025e00787c5134230d4b2489a9131a268c6208a17167e025c7098eaf0272385c8cd883108ba32b2031c00f000a0a6c3e289a319e22d9c67d8b8b0e42018c191848280c7003c3e289a32d7233ec6208a17167e30e40508063047504be0078ae5000a2b8438f8e3916ea17b44d18c95210e09b203dc1550179004e11287c71346310467d8c951bf2004c678814900f5004e3dd801280f704bc3e340138f7219bc336807b04c50016009800501ee039c089814d0dae058a0a6c0f701ce0534007810f025a06b4007812d0cd6081408781c902ae070c101854b0a92212441496b9043225ac4e283251a5a232c51842058bea1372101c66b11f2221c45b896b138a25744d989cf1a5a4ad451641c9876617dc06d9252835b1cac1d882211cb50536087830b09dd050e6788c41192a5ae447c8df901560c3c19e94f10ac903d636987c3135225bc4d08c351a5a268c64a8df900921ef4067807116e5033e315887903923aca009c01315aa00145938b29001e2cc436980a5840a1f0a030c54f0aa20182038c3b3193606745df406180ca21144828821087203d2024c6d30f8626a44b789a1186a4c3c69689a3192a37e44eb8cfb2432208c06a8309061e24d45b98589029a294410f9234806317b4047810c8027003c009803116aa280c3c08049026a1f1c4d180bf00120182024c00f16aa2aa402487c680c306d45824057992a02fc1d184288093268c05f8b051882036493481b480631e0400280130062581402b80490f8619acb0289a319e2245c0674049940e2c6421a87c30092268c3dc866f0cda33c46208c9508ae53046fc836480af003cb028781142e2c846b58b5d0cd601263e18e15134626a410f8219044233c462082cd122a1ef45e288dd00c220fc4918a2524fe067c60c8048806300149918005002600c402b80a5000a01c2088c66b241e34b451840a5801e2d74007866b0da6285c2be81350f8a268c4d489a119e25ae44b78c35171a34b405288f90a8e152c4718417220a2bec5d28110814b003c3358d2d0b820c240268afb02421a3405240578026001402b932500e104be4d180cfad72033a038c7c5134633c4b5c8917043a2b1433580ce80af003c0028b5d0cd61b4c59f8c39002636bc4d189a9134233c447c896f186a275ca1f80d5009b003c3358a17159a51a402b403180260014018812f264a)) (q (ReplayFast.packedGroup 6 0x271407a81c907aa3c5c3468e53022649dc5348a9126ea100c90e80550246032c109819505de2df4422873306f60afc2f882750b1d05be089812d188e042a00dc2c706ca05bc7b3818d02be1b7cb4587c51346268467d88e1186a0f8c897801b0d1a22ba0b7c16f0bd231649d6436d960e1b7c57e426fa04611a41374365843e0514163836d03a23d9c0c6968b1e960c2c2a3823b072a034e1b284050806034c1b7c6e11ebd034e2a3830b0f8a2efc4d189a101a63d3c3388c350ce620944bb436d82de17a4163836d15ba4cd464d86e115690db602981be864f0dbc57541bf843e0514021416f858e06fc0b78327049b2b74569824d15ad0c9e193836b831a3dbc126815e864f014c16ecb0716022bf4126c8031b8a33e20b7c1bf058e087c33b878102de279c7b38add15a22b4c36f83d503cf1f1446b89a3135a297c2f88c9510763504843416f837e0b1c0f381d1031a5a2c11d815f06161b7c3e289a31342238461a824d02de44bc1f18f170ba605c416e885283cf06fc163878106d64cd4163821f237a032c0078e8d1aca0c9c92988c711a230d446f8e890b9a172c9fa87bf160e27bc1b98ae6801f167c2b8844f207246f42538635001e34e421681e686d7014c194cb0713de2bfc57e8cf90dbe0b8c4d141e78e661dac38d8287291906fe0f3821f028a0b1c0df8f6f04764c220f3c21f028a150416385a703ce3d9c5688ad5266a17b41ea8f2d0652180a0f3c5a7058e087c0a2804300a6079a021d68b15fe17b402141e7861605143838541031a08ec7a583950a8e0d94a6e840505de079c33084870e661dac235436591de23ac66b88b7186a1f143528e52865318749bd430597e60a9492442a18f8e011602289a2839304b405f89c511da0e841858157039228e41ea8e5310da10146678765060906fe3e389ad1076268461a89a3192a310499a89b5037e279c56a8add15a22b5c19485830f9a0f5415041bf817e06fa150cd11052106fe99a93e5160e27bc5808aff0e261f1c0219023136a268c4d089ad19ae17dc51882a5054233ec61a883b066a49240df87cd06090d7e2f4937a837b0f544d081bd186a0f8c5c9434b960e417c55c42c789fe0b1c0a6433d93ce002456a43259c0a26c47ed42c782aa06d43e382c715bd075613581d485c717b42a38d7700110b8662085ed1afe002216acadf28e6273a163c2c71345087e3c08049021e039c09681570386087a110c79f0cc1087e277830b017e0f5447689c5101e3f944068a9110da2df4164821f04420db2166c391213a46f2142c4f30259062e273818a801f003c14242c1801e131a012c00f00490ab600784328537003c23e4043801e010a01fc00f007d089e007822684e7003c2b6426d801e3f32135c00f2b49083e007820e84c7003c6b54257801e49f2127c00f2bad093600795e48497003ca7641d5801e07520e0c00f038109260078db88477003ca364209801e50c20e8c00f142d059e0078166825b003c0964191801e2aca0afc00f164103d600783c680bf1cac209404d837e0642022cc951aea2e1427680bf11ee33ec4d089ad19ae30d44eb883b139e48c475787cd10ea214447d88fd123a2224396805f15160a942fc81ed25160112024c00f00922d5456d804d0f8d038636987c5134230d44d4896f1bbe268c907866b19e2325403089ad1076038483483df14be14e41af40e18da619ac6968ddf068a022c1d788c129b6326a06ac7c7011304bc4d040618e561fd4151868880af1b4c3e289a1186a26a44b789a300ae0e945424057992a442c369866b1a5a483c5b988c524f5012600780570112035407095ff1346012405f87e92add012602b95ff134632549928cf1122e26b441d89a1186a26a44b780bf000a057c02494ad0b3e0742024d20f0cd634b46ef8781192a37e42ab8209043e07442db8b7b068a01245ca8aa4809319ac07a80610091082664a8df9157e3abc6ba8b7310a20db411141d199f63254678821f0ae5057e562815f1ae9038606a80e109b103be3e289a1186a028c42280eb875e2a12070c08900ae54649928add0f8a26a44b789a1186a34b49878ab5134633c483d89ad107626344f38379266a507c1ea886d14be29d206ac08900ae2b7c05e841a8113003c02b8b5d0cd651a45668ae5142e4c94aff8375134626a44d08cf119f625bc61a90651bbe34b4243808916ce3f349598ce51a1e32bc70b840f039a250c0774089801e2d74566946920ca13ac57287811b22003c50b8089073a2922057c30b183502261cf8fd080af015c057401b801e2c3ca36801a80af03ac04480572c8a02243c081d101c23554075821d00ae1f144d18c95247a0fdc4d08b8d186a1e840028a0315862d3c42280d5166a00dc2cf954304122bc4ac6824107d2214206acc350a9a188462580d4843b1c942f88e1e84332e3461a83e118fa203a104c151255a3332101c7c703f318844d189a1192a30d41fb923d0fea303426a83ee83c700dc23d954283a302243c0805704120744b22881316090746007808903f21f144d08c351352328c4d18cfb0f42123402b86a3142e2d5456694692c920bf4346885304e6214443a8843113a012c94588db06961ef4184824e835b35943e3809b033f335c4e7418f87f619840e8827702aa14846c985708187003cad291e681130224057c0570186) (ReplayFast.packedGroup 6 0x7cc3a88a0d00f2578c1598ced094a55ea020c21f0022006c37c804300e601d41f681810cba0d847d28447008101d610f801b0022010c03984890df21fa482382c723460054362955d0a76095423f8ced1f4a0a2c03c84b502fa03a438e80c901fa0bcc1c8839300ea04b409196a50fe901d63e389b513420b2c7b74073843e006c16383250559010e37c93950b6e09a42478fd50792046425b80e503e24dca011c099272a1be40288d9d0b6e1be4506802303c20baa008c21f00360b1c008808d00fe010c0c080a707ae01d404d8137038e01cc0964075843e006c1638011011a01fc02181810c6e1be46b380a707ae2e0c04c87810f8e268c4d089ab19ae30d4673942500ea1d643628f09179101d6406826b015e03d2039c10b02260c245204043843e006c1638011011a01fc37c86371706030402187c7134626846b3818119f630d403a80730e3a3bdc7b38f4b03220c2caa34075a5d61d64b32812906c501ce3e389a1171a060411c8e9700e63a3405f83d680e704a412a836128a203ec03a807308a208c435040c1821e05bc1a740bf84ae0c9a03fc63701321be43da85ab03e2047c266859b00fe0144105815b25d639040d982210cc5023610f86f91a42468c00a85252b52424c78d82df043e1be4046874308a23e92046c21f00431be43d8827d1c95004637c8d21208e167cacd8021013218dc271859703be074c09283250046004411592fb06f601e415681b10599008e37c8fd502ea1e92010c6f90b3e566c69091a3002a2f1cad48325055a008401187510e8a03a41bd40238df20b9416f86c52d663f543d882310572195c16640218df2348400a82df234609a4235811a8037006c27382c7043e19dc3c0802100460dac12680c10f8e4a7c4d185ed011a02fa060c7810182035459b40c18aae19dc3c0808d87561f1c94f89b5134626a44d089ab135a02342f885f319f6245461a8ce71076410c89787cd014623fc4918845008a14dc1528a8b16260cb409e81c4811b0eac4d189a1135a325467d8c3510760fdc6ba8b8506aa1a343e680a30be222241bb884480470084163821f0cee12340a2816b00463d9c56e8ad515ae17b431087132612317c5d083dd07be09ba011c14502d6008c0e8818d1ede3d2c310930920460a6c54183dd07be11a4355885303ae4c82011c145032a498c0a286770f022c8c4fb82a080430b1c06080cb0042279c7b38add15a62b5436f85ed0f8e386464d89a1075a30d40f3402181960b1c0df80cb018202340dc801b058e00840e8815f1e961b7c2a38e190f8e268c4d08c4119f630d401a912f0f9a028c4298845074e008c0c885ab02a20752011c023042235ca010d5e90f8a268c64a83f302e2037c01080a68197006c2c3808d0b3e054410f81c9140e0634a458af3139e0c245368cd71522032c3e282130aea1b3c0ba41c9811a167c0a8821f01820b1c33b87812bd207543e289a319ae325467d83f7075635d45c283550bd217c43fd857517e62adc065821b06590306163821f028a03040df8adc8183023400d80c1056207240ea40c1811a006c06082b107ae07260c080a6833f13ac1d68bf28183087c0a2808d00360b1c1d582b10302029c06085ed0a8e326c6ee81c8814f04a41f68360811b006c2c3808d058e087c0538a07031a2c6456283ab1b861bdc64d8cd70bd217b44e78b29001e522a053c08d00360b1c10f80db2bd21e0405387c5134626a44d089ab192a33ec48a8c3519ce0fdc897819f284a0b8c55e80df1622089c1d587cd0d1a25642f8917110ea117c4c3419fabd21f144d18cfb192a335c3f483ab1aea0d542f489cf001e51ca053c135014e498c06f40a78b56031c149819f0756029c36f87c51936268c4d085f119f630d41aa81e78f9a03ba0cfc5ab018e09a46a58fb10242003c3f4825f0d82050e320864325b502b60cf87c6814f27cc57483db0756050c66b80a7015a1f142f486a919bd05c658880f50dbe34d2046c08d0b0e006a046c21f00360b1c046817083931b8454c40c193ee03020dfc18d032b498c59441718fd2121c3f481710bda151c6ee8aac82e31fa40a28b2a811b169c10f81450e0e006c1638171140e06345948ac50bda151c1f98a8d13662bcc47a8121143a00541f5859906ce3ebc23982e904a20b6c30e846b0bae1d440b2808c82e3006c06d821f058e04d40a2801b01be05c43e286e12d5105c62f689a3192a15fa06fc9f7157a0eac370905f1936268c4d089ad0be233ec61a883b0f9a1a3406f80ee81eb27dc3fd8aea81a727ec0578b22817f281c59482e1166d02be620842b24d1006e1638781003602bc0968157021e03dc1a7830b017e0e8446a88ed138a072472983d51522044c3b2840324ee487405181231176167c17f815103b502be00d81b9058e03d40ca81d11ece063411d830b01a6057c36f87c51346268467d88e10ce230d46c380af049e0f8c89781fb02e23322069c1951ece03d41ca830b047606340e882c7043e05147a5854701a5065607a82c7043e19dc3c09335032a279c56e83d5037e2b4c36f81e6837f0f5410f85410e0e051456a85ed226e2ffc4df875915be20ec3998dfd0805065602980f580360b1c3c0968b15a227bc0df836d06520b743e2859f19ae05446b289ce80370b1c10f801b025a055c08780f7069e0c2c05f83a111da)))) (q (q (q (ReplayFast.packedGroup 6 0x2c143c080e080230c74000c00101a50016b248290800300040088ae1000a1bcc55a40058f8a268461a89ad1076000455a80350fd2001201ac00100222b847b394d7283e4cd44048f88800b2b7c000c00101b602aa000cc570002010c0228c95000a33ec046923d0f8e268466b846d01e9000603a8005006a00041d48048806b014c3788ae913e600d2029c075000a1f1403889a319ae33ec046815505a9010e0248001272a004402181b5090a014a03ac0050022283ca4880ac80a7001400887c500e2335c5079491139d010e0d680058022010c0298075000a0eac03886f30f8e02044f181f880eb0124000939500a6010c1d5807500e21bc458989f3040501d6029804300021a8c00880d51675014e03a80530086000400880710de6121455e8b9f00fe2a6203ac053008600440024053809200049ca80430022014c242807187561f1464d89a3134226b42f98c9519f630d441d923d06aa21b402cd649015d014e0248001272a00442428011141e059c0248001272a0eac3e28c9b19ae17a44e783cf0b3e46f413881030ae101161d58011141e2cb459d87c706a24a7c4da89a3134226b466b85f719f630d4709883b139e21b451883dd00e9010e02180450de606d400896a6808b06d40294043836a0eac3e289a319ae33ec1aa89cf02aa51aa00fc5f10be621144ed80de800b498c59640018002004409980f70eb600144e28e5309dd0016142810e80030014000804301ca01141d5875b0db22dc400c8ce5003e385c64d89a313520f6c1ee85f50bee325467d898d12de27ac424887112322e1444a89730d66466415e9186808b281c5798035934a1fea00fc3ab0db22dc400c8ce51936268c4d489a1135a0f6c64a896f186a20ec4f5801f0e4a2e12002c00101ca00442044001802200040028677008a07447b3818d224e09b47a582c1006a09747b740358022449c6728b71135225bc30e83cf0db215f401a8191024216ac1b388370b3500d67b38011224e2dc44d08c35135225bc4c689a319f6310467283dd039a1b6406c803500e2016417d83a709960a941964071839a117422c919b07f213ac60340359dd200d43dd844280b307340e8806510e225f443a87311d010116000834300b201143e380590106268c4d08cd7192a48f40388a0716522cdc42a834680e3268c64a923d135a20ec4d08c35135225bc4c68cfb19ae1d6c36c8ce510160eac6ba8b850f9a0d54276801f14360224518897300e1020e0088b59141e2cb49f68b3b0756408c3e38713253e26d44d189a1135a335c2fb8cfb186a20ec5188eaf0f9a01d619a82a510a2492472440598022279c1408add15c2407456a87c5003233941ee89a31352268464a898d12de30d442a8a1b00b10116000804500ea268c4d489a1135a335c64a898d186a20ec91e8083140e2ca456289cf075621b442a808905fa1bcc516824318e61e4a041c9a3192a48f44d6883b134230d44d4896f131a33ec1a1875b0db233941d58d75170a0d54276801f145a286c63980719a5a46641959186808b1f1c0088001165a283c00286771346325467d8a1b07e635d45c2809b0bea0c1455740018022020c008800115c22b7456f8ce507aa1362000c557068600041d5804500ea268c4d489a1135a325467d896f186a20ec91e8d75170a0d54276801f166e41840fc83ca803f0eac43696490eb61b64077801f11560bf41114045809219dc0088b59141e2cec0228ee2803f03bc45580710f760c3412d8d2d1c1d0006024801102ce167c00f800111260a3c3e29355134601dc64a957913fa4612021c01104d6010a072c01115ba50e46728ae0810706348938ce501b608ea000d0ef010606cc69791970001007e02480111f62187400f80e904da0b0200fcfb11a96149c2488d39003e0392074c049002243bc2f493810d9e385c64d83ab2039039600881011f49037e456838481a700440c540538022014c58540cb87ca49ea061c7c71356339c4d48ca31346325437980cb008e030c0cb82c28187268461a8c0d008e030c0698871134230d44d48ca3048621d4406914905a1034e3e389ab19ce18ac09f40cb8e4e0be43fa82a3254d030e39285331c3e13a41ad40c1a12602fc3ac8ece817f11ec37e88f3052e1672057c7a1043a31a2055c0110411026e20b9134811b009c0148d3713d501fe2a3807e811348f442a80ab10e101d65178b71158901ce31583e5101d010e0c6802399ca449a00dcb5714162ce457a8b1b28360ff456340118086008c008801b0d460b1c3c0807500e604b4087810b0226048c6df813680e71f1c044808c8087008c008801b058e087c039837900ea02340c0804f013605ac02180af025a043c095816302262e8c02383f30bda24c41de89b3061e1762057c7c7261226841e789d7097d026e37c865d0a82021417883ed217502360b581231ede2b5c5528b2300ff17b46ee40758036008c00882c7026a010e10f8043025a043c0e1811302460fcc63789b90eb2318c3eb955c80871a8c10f87810f8e268c4d08c3513ae010c7b789f51dc23bca021c33d025e034a020c23b24ee3dba011c011043e006c35182c70f024e54020814b00864e5402880228087026c021812d021e042c0918993026d010e04d87c71342335c61a8b8d046605240614023808607c40114043a08e1be48d185b71cba) (ReplayFast.packedGroup 6 0x8ec0118045003208ecb458007009207047a593091ede151c0c681d11ebe1b8482f89a1135a30d441d912f01960f8c729848710a221d43ac873b00ae057c70c899f080a100c17b828d1089015e00087070a8242a415b869b0f621104116830305b603e41294049808a0064b45818d000e070400087811ebe1b84037905f1ede26a44d08847122a30d40c8912f01960f8c78b861d04e605142ca815f08b62562022c14d0033011403a8019140e2c1c5ac89bd0f8d00660228075000e19dc00c83d519ca283c789807c803327bc58586d919ca087400c83dd01dd01163c08075000e016c6b28045160e2bcc1cd831100922ca489b82a913650126188814516321e041548ac51342370a022c05b1aca01d4003804500ae0e6c3c086770092417c55b8abd062244dc12389b280af0174022c05b1aca01d4003808d008a19dc3998c4500c21f1402b89a913d627cc4f18ca318f50236584805b15ce27bc6b28075000e1ccc622834b1572018457e89a1172207bc14e8c350f761ef41898315079a1d94346846280b701d4003805b160e0e6c0468b290bda3262046c14500c201bc46b8b370bd2167c0a8800e80b701d402d808d008b01143e3409b943a3412046c05d00b601d40038b09008a1f140a295e8808b0f544d189a1135a011464a8c351076421c653912f01960f8c68884ed2abd016e3c08075000e19dc02d805d0f8e01261ea839b134626b40228c95107644dc8438ca713ee012202ec07513de2bfc1a58ab90bda151c4d189a119ae1b8464d8e1f188230d41d683af225e1a343e680ef109604c42758883094205ca02dc0070e661e0403a8677188a57a43e289a31352268464a8915186a44bc34687cd106225f4046807d210e016c02e872c811b00043998c450f020b7455c8afd108e2a7c0238a2908b6167c0a88595291e003c3b586c102864d52044c3d3181d020e62a966480eb01d44c0407f90960efc19a407582aa01d4370905080eb001c33b946b00e901f61ea805680f748c451440759612282c02b40739a7a59fa038cb5f071e2caa035c07d13ed0186af48b190dee2b1201ac9eb137a2bda003c007006a06347bc86d30f8a268461a80410299014e18c8820806b00d45a6946519ca1f1ca328a03160a268c4d68045192a20ec029944a80af33943e288d7134626b40228c951076014e84380499a22010e2768bf2806b00d45038b0729920e6c3e391ef136a26844d6804500be30d441d8977080500d6003866b0da61f144d189a9134226b46788c9512de30d441d891700c24c3c01a804316024f9457f8a1b1d5e07fa01ac6d30f8a268461a866b135225bc98789a319e232540308917135a20ec01a804380ae010c0398345008b0f5452f404387360f544368b92806b00042ab86d30f8a268461a866b135225bc696930f134633c464a8061122e26b441d89ab19ce483c0038b01006a3abc429834512060ebc64d85e9033a088c0cc8639153e051c6ab826704ca1a2c83780d0801700042d98496800f002c021857d0092001c5a68b0515e22c9c1cd83110f8e268c13c81bc800f002c0248d65008601d40038a0715e62ca402280d707ce58142d3854100e20e6c2be841700a626cc475947106be1012003c00b009201d46b280430afa1b4c3e289a313522684678896f186a2e3448b930f000e011403540759aca2c1c4f78ae70da600d43e28b7903de268c4d489a114be25bc61a92470689014e1f08311186a2e3468d9203199e014a035caeb2a520c440d7405387d2216a005c00b00933de40c686d30cd6010c7a5968b03a21f144d189a9134233c44b78c3507c634b411d848700924c6c21781550a8e032c4b0806b11f101267bc818d0da61f144d08c35090e33941f189ad1076268c6208f4b1a22055405189750705002e021800b160a0124593400b8086002c5838b2900930e6c64c89b50bda01ea022c39b0f8a235c4d189a1135a297c2fa8c95186a20ec8858f171ca621b4700840280171b4c3e289a319e2483c48b8045002219ac36987c5135225bc4d08c351a5a4c3c4d18cf1192a018448b89ab19ce483c1a180430afa2bfc01a80ef145a286c04d880f172621244268183153e07a40e5890b11f2050400580b910b1011602b807b0da61f144d18cf10cd6325403089a11c3e1fd498d83a50bc210bc42285590951010e9928049031a5a2c7bc8f5f008624cc124909480873d7cb458043008a00040c8859f02a2063433581d1291e1f144d189a9134224544b78c351bbe34b4065885300a61e040fa8f171ca618743ac84870b2a165c39c845b0d6e08fc2a988f9063220d420680f900ea25640af407586e20c1c1418fac80a7268461a89a912de06341368d192aae202a024c053264a1f144d18cf1122e26845c68c3511c232542be8e89009201d40038af328e20e6c2e68eb680934c940244053808a4c943e289a319e2245c4d6883b134230d464a80750736014c46b4075a64a268c6788917134230d44d4896f160e2ae4582920f261e41ec07740458b3e0fec2ba80450ae101c63698af306221f1c15489a0800f032c02b912f15e2528418883e11d2e001c33880fe80a7421c1ea8403080a17cc2f88d1110e225da024c59f07f615c42118155017a4ef49d44045882e05441e093bb04ee05546c983f5083d010e0008407258100d61628b0713de)) (q (ReplayFast.packedGroup 6 0x1a061c15529a10246000809102aa001424287c513463254a2185e9163626ac6738639007e2ab4a128b3916be030c56340918002001c00980050df20384038904700f203cc2128579088e1f1c4d18c9501d208b453380911fa903a60bf80c92c7209dcad192ff03c256fa06cc5450521035e00284850f8a26ac673942516162bf455c8a9f01862c02060cb110dee2af202dc71d00b502fe0888b2281330ab4038c6f901c238148068234802703a4002809902aa001c6aa87c513463254a8a85e90bda028401f8cf113421a8c0098083137a01c455c4013963a004c59d40a193ee043a01fc0010b3e4e448de803f0ae102660aa80070d461e0405080990f8e268c4d08c950205014e2f985f1108a014c00f4099800a055405084fd0f8a26b441d89ab19ce268c64a89a10f02001c35180bf11ae30d406585e90be2023427c9425025e2cd455f83d50736026205fcafd00262c02050c155000a13f43e289a3192a028405f9087135a20ec4d08c350f02001c3518ca7019617b43f8942907aa3c5c2018517059211da05fcafd15fe054c58240a1800e1e040aa80050d4602846b284fd0f8a26844d68c35171a20ec2cf96651d12333c346861d08ee165c16982c901fa0d4c12b840281430014003809d80021da42cf8037291e054439c84b30902031414384f5005d0266667802d14c9020e619940880e327bc04b8b048017001c351800b1615011658880131645002e0058af68047000482c91a104aa3414071945080170c440504005800e002c9ca8099008a1f1c4d08c350046268c64a8c4100d6510c59585f7000a3c5c59c93e7182a18ac0384045800e002c04c80230dfa11ecac490930a5602fc3ac80828047001c005939502aa008c0b587c71346268464a8c3501f21fcc38e963508460272011c001000e002c37e847b21261b243ba92ad00463c2491596730309008e003800b02aa4e5404c8023008a1bcc060403584ae5072002c00700164e5404c80051615002e04c800b0f8e268c64a94128017026406b800b0f8e268c4d08c95186a545407c81548017035c003800b013211ec0aa80350f8d035e000809902aa035c06c80f10b7608943e289a3192a43eca8a40d98016359404c87c7134230d41ec930913f6046a06bc0070016359404c847b0b4239b45f68ded01fa078436792ad04021f1480a89a3134208e464a8b8d06a656cc5ce8ae680170264005812501ae02f417a822501b2387a06bc1250016026400382250f8a268c4d08c95186a545419180f8800b2bfc58093e509720012005c125055a00040038099044a1f144d18c952a2a17a4092800b04aa16cc4d089a9131a059c351832301ae1fd41c982ed027204f436286cd08f250842558f330af504f63ac92ad0f1640a489940d7800e04941918099044a1f144d18c952a2a17a44d58ce713421a8c046942501ae04e2092c099044a055474c807c821f043c57f411d844a387a08dc9a113ae26f4229403593422e3461a89a3192a001c08d8d0d0069046e57f92b7107904662d981e2821f26f459640d7937a4ada04cc10f000e018c1568001000e02643e389a1186a035c0c2804f00c6150438080e91d7a03841788bab1d1201e41ff817f0c3a58e413b4099800e018c380809901d20386a758000813300042e080070f6a018c07085410e0203a475e8e4b1faa0c7c03c8423045a04640b580990bd202763e389a3188232542b087f707362bfa04cc00103e6038c330809906061ec48d1811702ee057419781b68133027404c843a82331134210841d234658cc00a40638a821c043b481a71f92018c16f8d68821f1c7407280e1000e1e0435191fd0f8e268c4d08c9502aa040e61a812f01f253da07dc00125f6105403c40e1800e035c07082ad01f504062a0870101fe1ec43ac91a303e204048d480010b66002c33082290c3a55dc7304101800207c42d992fb082a198403c861d03ba55dc15d40ff800203c49e2934881f700042a087010b660feca47800b0c7215c41b88229030a063c22481a5244e108415a936681c300042a0870101c2069c20882b505660692070c0010b66523c39c40d780021504003870126fe035406b804f0f8e268c4d08c41192a30d4070816929d63af41788085055601e426b8099060603d40b580f90fe61c7472587b108461d642b0942881f317b457f96a1164503d61ff842102f5038600387c71346325407080e9817a039674c89b481c303549bf85410e021da47e492cd02aa03643f9871d034e018c6b440d98bda0d3206bc001000e150438085c106d2021432e809903e2579c08e83cf1d3a057433080e30bd211d418f8fc90d8602f467040d58b66035406b804f06660ab406c40df8b661504380800b04aa56a4814814f0cc22ef475a40d98b66150438083fb031e002c21095a881af00042a087010b6657ec868808504aa002c049958725f61ce49e281a681ab00049ca870101e20da432e8a1881a705b42f783990341034600891370bda1fcc15385471436376c416806510ce247c0ac80dc81730004080835680472c2c0118b2c815b31040358009165902ae4388a7a811b18e4000407d8f8a325ca0a407591ae2c2a037c5470532158202ecd470001016e2a3848a8093283c0868b2c808b2af455c80238bda4d143e34019800203c496082ed05724d22003c019031a) (ReplayFast.packedGroup 6 0x8600086f91a4216ac1f884cd0046550c071877105be068c3a8802080ff000403386f929d603c4823922d0275019e00086f906d212b49158743012212da003c041008a000c00286770f02001c033806300371fa400d40678f8a26845c68c35135225bc03f89f7157a2c445758b2900761a3410382450b022ebc3dd831502c1018e00085ab01e24e3c063844f13d9001e0008041008a000c0028781026a0da40fe8007080e0e247ce404b806a1f0c4d18c4100d626b441d89a1186a325409a80030fd2012c4068b2b158e286c51b8b570eca036459c404b87be0f743e189a3188201ac4d6883b192a26845958a1b00962ce2022c003000a17042a080450082017433b878100c6019a022c001008a1c1c070831f1d7a48b403c80ed14ce05f40d4931f01324ba465f80c8813300049168ea325d1018e09a808f0f8e00442f6854700060de44d18cd71882325447b8062811f2af43708b2880cf01040028003008a01743c081350f8a268c4d08c41186a019c035808d8012021657591cd1645019e0028003008a1f144d08b8d186a010402e86770f0204d42be87b500fe2af45758b290d1a0f6c1038baf225e019c0f7407f80221f144d188f7192a310466b813500060de42a385ed00c7127c41e9137054e286c5f9813109d613842b39241016e2202025ce1300fe0362022c0011d7a12b2002c00301b6011402584fd000a1f144d6883b134230d44d18c95000601041e881350bda17cc2f889f7164e2bac016868d105a21141ed8c87111a20340f688e6808b000402584fd0f8a268c64a8003013218e201ac00107f618e2002c04b0f0201040018045000a1fa408a4005800200641b484fd000a101c01a4045800200641b480030bda030c55e8b270d4645b44d080452342048417380a704aa33448ca404b80820214031848d0f02012c3da808d01423602046c5ed157a2c9c5758b2322da0f6c660404b800204d499295ff018600144d189a9134216442be8cf1194625bc61a8b8d122e012c5618b4d15e24cf43468207225e0f6c8ff835300cf212c18a82d88097326c15381350d1a0ebc02f83451082522c56289e90096443c406406380021704078808f000203c42a085c100061c0407f95fb011a4bec30680672876018c3d887b7045202f48d186590c8604040938117079e0792047c0032bfe268c64a80990ae90216020878100060214059809b000b4c9409a80c3011e04343e18c9b000a2c9c59489a3135226841d683df075e25bc61a8344813700041b491a11f3a0484053809a81874c942f685f113ee2af45938b2916f2193c07740b380024b0417682b9077203ea054c38b169d028638e8063017902160428000813317a41e840858e020214048c3ed2bcd00ae2f685470055022e0388486810727dc55e8097164d01d60418a0e80e31fa40014041836a000a015ce5500560432018cf1300622d6201acdd30671004e009800080633c4c9ac4023823e4c1c27240139f3a0b9c9f48e9d02423274011400d80020b9c21e40078f86268c4d08c4113ae01ac0868b291646200c588400590f200c43108b2280070014b458007006a449c0208013126609240a6815f0de234f40af86f10f8a0044667914b019621d40af89a9134226b466b8ca3122a2e3441d8e9720f2343422d8f5f047a0bf40068f89072e000a009c005006a449c020815f2d16001c35183431ebe004c11d8e1b05fa1bc44d08c352296333c065808b113e26a466b8ca3097a0032020c013000e01c40028035224e3d7c51789a1186a0ea40204071800a00d4893968b000e3de45ba89a1186a2e340098071126609245c48e9724ee1d6411c90151edd01c60098005006a449c7bc8b75134230d400384870646010201ac005000e00d40388486806b1e04002968b000e1a8c7bc823b006a057c37587c5134626a44d089ad19e223846518c351076394c78b80751e96098c0098e190196151c05994a713d2173416982c9059e100c1c38f5f053e1eec0548d7a80eb0014b458f79006a057c37587c5134230d400380130082167c10c8933013a0ab201ac0050476001c00993091ede47f42434013800a0532005c09100010016002800b00261f1c4d18c95006a02842f687f3090a01d43929137054e31042a3849f11ee03cc06840358f8e268c64a80c30016004c3e389ad1076268461a89a311c232540aa9443039e2c243f88b2b222a0f54563840310da10147c48a0f0529004e003801300e20ab4009800700e203940008013000a002c00386f9114a01c438e8e4b27ba1f1c4d08c35006a359472586f9101a1d6486592eb04fa449412c40358df203841ff8fd51c9612dc21080f504ee01e422280248017000404c8013000a002c24287c51c3e268c2f48c950fea0e4c01a809181e2299cabd4035800a002c04c84850f8a268c64a95131c3e17a4048803f1356339ca1280d6801702640488005090a1f144d089ad186a2e3441d80e91aca002c01a8879101a1c9c78386270f0e100c1cd87c5135a20ec4f79215015d03a600080050132004c24287c51356339c4d18c95012207f4a1280e90fe20a9c03a824b01e71f144d6883b134230d44de8ab92c920bf48c8868d015d03a600080050132004c00384850f8a26ac67381fd284a26844d18c9501221a8c3fb85e9007e04e406bc9bd01ad026604880130132))) (q (q (ReplayFast.packedGroup 6 0x12d421181b921e602fa00dc001004a1f1c4d58ce7284a268c64a8c41004e19dc2f9801a804f000c00e8025000a4e5424287c7134206d40388028804b001403880a8803b001400e836f031900760028031004a007433b80050f02023c02085470bda01c43e38ddb1932268c01383af1882325400d4025800a00c400e8005028a018200ec0712c1a0012005c6f901c2128c9bf83ed0252029c31b809906ce359c0128d03008a0c6a002c08b00e2010400e800b008201c400087c51356339c00294251346325462086770f0203ac00dc01b1655002e02080710f8a001400589a10052007600e8b5e80531be407087810d4604bc00a8b38803b00043e289ab19ce50944d08c3501d60072010c6f90ed205a4854827d0d85007625c8058803717b489b883d033e43ca005c00b00e250d403887c5134230d44d4898d1346325400181b516be282c075902500b1002e0058781000606d43e289a3192a310400286770bda151c89b883d093e0a9c50d806e802344dc1c9942b01c5002e0388b2b000a002c0388781000205145568b570f8a268461a87cd158e268461a89a9122a2c6c59c804708ca033c03d400b80e20014000800300162cac0c28011002b167c0598300802301dc0118066801701c459580050002000c0da81450b3e0544059800f0ea20c043068023012227c407240058116002c00287c3134633c464a807500e20e3402085ed164e007459640058022010403880bd0016001435187c51c3e01f44d189a10be633c403a83ad186a016409c401180e202f400580050002059c70f85e90b3e00fc2b880b3230a12c408c400b80e2002c3e189a3192a0e343cb8040801701c43c080050d461f144d080410016004403880bd1c3e1f144d18c950fea0e4c67889a1186a17a4002859f0ae2108c00a808d04264eba00ac59f016600dc000800302a212cc3cc801503ea120466887ab07d60314a988eb48023010403880bd00021f144d18c950fea0e4c4d08c351c3e17a402780050b6602943b783330846037c046801b042609ea005c12f167100160208071277a02f45a787c90b2226d46da89a3135226842f983ad005225bc61a8b570d1a0d12000c08b000a04d40008041002200ec00587c71346325405687f30de6514a005c03b00221b3c0208001000a04d4001871d00161a6434d87c7090a0204211844b0882008c01089a300fe030c03c80ad03e605f437981b705ae2af2005c71d009200ec020800b0d4600040028c8d0bda1f1c19b8e39134230d400d404980221b3c0028003044a037434c844b090900ee0088005044a0174242401d812e2af2008c0110082000400187c5134230d43f4809e80372cd431094c680230104000801902d6000c1a18011026a1fa459c8b2b0c4217b46ed887914761e841ef83dd04fd00460208001000a2cec01d87c5134230d400c91cd15ed002e00d800b00820124020801b002211ba005c01b0022000c02885b7003a387c2f4800b0af6113c03f401d8b6e014400d8011000a006407485e92bfe15ec4d189a90846325465187f507260364109827b16a22d349518af123c62b0a00dc00500610046000801b0f8e268c62088f700d600740b5803b009a1c943938c9b00220014025801b003a013464d80010f8e268c620806b007601b44d48ca3026a2bac5918b2907fa026a025c01b00ca000c06e84db003a00ec39380490bda00040b587c71936268c62088f700d60042024c03b00022c8c0398b288077001409a8048803b0004025401b80ca000400180d700ba006a000c005003a020c07680030b56007400081b50076018c0028e1f0f8a17b44d189a1165a325461a87f5075a02ba041c0050062000c002801d010600ec0318e1f0f8a268461a81b50bda02ac596403b81de16ac00e84550006018c00280010f8e26b441d89a1186a268c47b8c41026a12140da80490e4e1c9401d8c9b017202be4fb80af15d500ee2f687f1157a00ec7c440ef800a00c409a8003000a007404181b500c6012439287c5134230d44d188f71882013464d82a7015602e62a3849f002102ae5758cbd16510166346805881370a9c4fb8b2d15d62af459483af0e4a02ac6e4404d800a04d42f685f10be61fc44fb8b2d157a0a243e2872705fa26b4416883b111a0132041c09b01710076002801d008203bc07485ed01062cb2077c041003a00141ae80ee815f1a341d780ae81df001464685ed0a8e04d4024871f0e4a1c9c50187c51936268c47b8010815f3c1c057401d800a000c02890eb0bd2007407440ed88aa1212074c0050239019600180050039004609a8ddb03360194424891f10ca0564008406d957a2adc56281bb157d0006036800081cb33a400040e38676000206ec4ad0001036e9c88000818b031400040d99cc2000206bc1fd00010346af6800081973e0c000409381260002063d35b0001030e0718000816f416400040b3a91e000204cc8a500010246a1d8000811b06940004085a932000203fd22d0001019e91f800080a303c4000404586620002015c33f0001004600880dc804708bc0004021845a0002003c369000100160458001008a000c00280510f0204d400386cf00c2019c03f88a500421f1c4d189a1188230d4035808d0369001e0008045000600140288781026a010400386f900ce1f144d08c3500fe2294010802b0109) (ReplayFast.packedGroup 5 0x34351878101aa04ac00c812300220554097850d0c4202544d988eb020a3cb4230802d0be2299200cc001001a035404e8054801f000402a87e90002000c00285b7006a039c1a7839b07aa006409b8179001e048c3108109239a3cb4962866d0cde271439588e1003d003e00183d501b60d24805400d800201543f4800100060014005801b01ee0d3c00781130a8e17b410783d50022329c79687590ec61d9439989b9137e189c310887502c624b46958de71076048c0ed800d00ae042c095804701a601a43718186801f00041a7801b01ee00841ea8e53138e27146f38de3192a2384008801d024600040b181db0b3e003c0a8876a804300041a7800b003603dc02a8733188a04ac1ea80210072048a010c00100aa006c39987590016167c00a8077004616bc007808d055e1c6c7d68020801f006c3998015004616bc7ec80770b3e31140058151001e15bc01582af09ea1c6c010c3210b2900760008003000a0e6c33b87810e6631140b1812b09321eec653908720fe0e040c980428037006c0008003000a03dc073866b069e0f540b186d716f2193c00e810b0042048c005862124ee4b1479689c7139a1ca42f98de306b221c4a1f8874804300040018005003a042c07380f702c62de436b834f00220f541cd866b0042044c102800b0bda44dc1078f2d137e1d8c313883b14c900860008003000a042c073864f0dae0d3c1ea839b0cd6167c0aa8021041e3cb465386030ec6187431389b9137e07ac2ca88751ce6378c41d805f08b6100c34482610d6d008600280030c9e2de41ea839b0cd617a42f985f10ae2211442484230146271c4e289cb139a39cc470883b20ca022410b8a650aa606ac029401d8002000c0b1834f01ce04d4010800d024600640898a770006001400081230a8a03dc36b866b040a193c1a7801d041e3cb465387630c5626e44dd89b3106207644b0891f063224d410a84c9085e106200ec0010006001407b86d70cd60814091864f16f217dc438801d0c5618a443a40218006000407b81630c9e0f541cd813703b602c446a8de70ec623844778ceb1d6d00760018001000a048c07b866b1e2e4b1479689c70e561ca42fb8c6303b2211485f8319062e130a00dc7e90023000402a400b800213fa002c00102ad000e096800181160014367802500021f1c4d18c41192a01042f6805b0fe500060008027007a0012000c0030036000400587c71346310464a80110081006e01380c10009000e00286cf004a00740708ebd00f2000c03f800b000206141be80ca801700143678025003a03843c080270d46000c01081b50f8e268c6208c950016006c3f9871d1c96)) (q (ReplayFast.packedGroup 4 0x49dc11c8123002a00fc2cf828f01a215bc73481510312021445840138002000c005800f272a055419181130bda2854091400f8fd200240018001069e039c00b8162801b3e24004400b8002002407b875b00aa058c3f480010006002417e834f07360f549378e528013001c0008132800f000400680070df2038402a8e05046e08d2003c0010006001400381370016003c0898781038e004c09191cd1a3e271408380088027000c000800d001e044c00585ed00aa47f410690f3125a26e465380cc800f000c000800f0226002c2f6800700260834a4490f28027001c005801300060004091800d0e02003c08985ed0fe626e44968c631b76108c2a087d70681004e9bf800c800f000c000800f0226002c2f6800d0d461e0402a8163014204ac1068013000e0062009c0010006001407386ef001e1ca4089800b0bda1e04085804721e60ef4497805f122a00ca003c001000e02dc0fb80128033048c6dd812f1251003e0008055001a021c00084e70002000c002800f0216039c2ab834f07360f5400c813702f2006c0918da711aa379c64a88e1138e421c0168ca71d6e49dc39481931155006e0008003026e0f541cd800d0b3e1dbc8058c9511c2421c05a8ca706fe1c743b485e904ea00ba00cc001000600141a783d50736058c007810b01ce) (q (ReplayFast.packedGroup 2 0x23bc47688eb04ea379c64a88e1186a160483c91ff1d6e333c1f480fd0472059405d838f018e0854089840d01260322003c00300020d3c0b183d5073605540038113128226fc41d800c800f000c0048001000e002c1a7801302ce0f541cd815502c604ac37a800f01ae042c023800d11de23ac6958c351b8e) (ReplayFast.packedGroup 1 0x110fd20024001800500020d3c0078163000e04dc0bc83e107360bf47fc82412136))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h28 h32 h44 h53 h58 h59 h63 h64 h84 h112 h122 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u125 Z3188 125),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z804 1),Z3922,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 (R Z1608 u28 28) 32),(R u112 Z2357 112)⟩,⟨⟨(R u7 Z292 7),Z3445,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1035,Z4001,Z1035,Z1035⟩,Z1786,Z2554⟩,⟨⟨Z478,Z3633,Z478,Z478⟩,⟨Z1193,Z4080,Z1193,Z1193⟩,(R u70 Z1950 70),Z2679⟩,⟨⟨Z618,Z3823,Z618,Z618⟩,(R Z1451 u61 61),Z2185,Z2859⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3317,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z863,Z3943,Z863,Z863⟩,(R (R Z1687 u105 105) u113 113),(R u63 Z2394 63)⟩,⟨⟨Z315,Z3508,Z315,Z315⟩,⟨(R u6 Z1073 6),Z4020,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1825 u44 44),(R Z2593 u122 122)⟩,⟨⟨Z510,Z3675,Z510,Z510⟩,⟨Z1275,Z4111,Z1275,Z1275⟩,(R u71 Z1997 71),Z2765⟩,⟨⟨Z656,Z3858,Z656,Z656⟩,Z1488,Z2251,Z2896⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3352,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z903,Z3961,Z903,Z903⟩,Z1722,(R u112 Z2463 112)⟩,⟨⟨Z391,Z3550,Z391,Z391⟩,⟨Z1110,(R Z4039 u84 84),Z1110,Z1110⟩,Z1851,Z2639⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3733,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R Z1321 u122 122),Z4133,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u112 Z2054 112),Z2790⟩,⟨⟨(R u7 Z695 7),Z3880,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1525,(R u112 Z2267 112),Z3052⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3410,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z952,(R Z3981 u84 84),Z952,Z952⟩,Z1751,(R u112 Z2483 112)⟩,⟨⟨Z448,Z3591,Z448,Z448⟩,⟨(R u71 Z1148 71),Z4059,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1915 6),Z2656⟩,⟨⟨Z578,Z3778,Z578,Z578⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4159 u53 53),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R (R Z2138 u44 44) u58 58),(R u63 Z2815 63)⟩,⟨⟨(R u71 Z730 71),Z3904,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u63 Z1547 63),(R u125 Z2312 125),(R u125 (R u121 Z3136 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u63 Z3231 63),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z811 1),Z3928,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2361⟩,⟨⟨(R u7 Z296 7),Z3469,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1051 u69 69),(R Z4005 u53 53),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1796,(R Z2563 u58 58)⟩,⟨⟨Z487,Z3644,Z487,Z487⟩,⟨(R u57 Z1220 57),(R Z4085 u53 53),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1965 7),Z2687⟩,⟨⟨(R Z630 u69 69),Z3827,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u125 Z1458 125),(R (R Z2194 u44 44) u59 59),Z2869⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3321,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z876,Z3947,Z876,Z876⟩,Z1696,(R u63 Z2399 63)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3514,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1079,Z4025,Z1079,Z1079⟩,Z1830,Z2601⟩,⟨⟨Z519,Z3707,Z519,Z519⟩,⟨(R (R Z1293 u28 28) u58 58),Z4117,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u71 Z2003 71),Z2770⟩,⟨⟨(R u70 Z668 70),Z3862,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1493 32),(R u112 Z2255 112),Z2903⟩⟩,⟨⟨⟨Z162,Z3375,Z162,Z162⟩,⟨Z916,Z3967,Z916,Z916⟩,Z1730,(R u112 Z2468 112)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3564,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1120 7),(R Z4044 u84 84),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1876 u5 5) u53 53),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z554,Z3743,Z554,Z554⟩,⟨Z1336,Z4137,Z1336,Z1336⟩,(R u57 Z2072 57),Z2794⟩,⟨⟨(R u7 Z703 7),Z3884,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1530 u96 96),Z2276,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3422,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z964,Z3985,Z964,Z964⟩,Z1760,(R u112 Z2487 112)⟩,⟨⟨Z454,Z3613,Z454,Z454⟩,⟨(R u71 Z1155 71),Z4065,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1923 6),Z2660⟩,⟨⟨Z586,Z3784,Z586,Z586⟩,⟨Z1404,Z4165,Z1404,Z1404⟩,(R (R Z2143 u44 44) u58 58),Z2833⟩,⟨⟨(R u32 Z745 32),Z3908,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u63 Z1553 63),Z2329,(R u125 (R u121 Z3149 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3932,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u1 Z1647 1),(R u112 Z2368 112)⟩,⟨⟨(R u71 Z303 71),Z3488,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1056 u69 69),Z4009,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1803,Z2579⟩,⟨⟨Z496,Z3653,Z496,Z496⟩,⟨(R u57 Z1229 57),Z4102,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1974 7),(R Z2696 u84 84)⟩,⟨⟨(R u6 Z641 6),Z3832,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1475 u89 89),Z2205,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3328,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z892 u84 84),Z3951,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1704,(R u112 Z2410 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3521,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1093 70),Z4029,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1837,Z2613⟩,⟨⟨Z525,Z3713,Z525,Z525⟩,⟨Z1307,Z4121,Z1307,Z1307⟩,Z2017,(R Z2778 u53 53)⟩,⟨⟨(R u70 Z676 70),Z3868,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1499,Z2259,Z2908⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3382,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z935,Z3971,Z935,Z935⟩,Z1741,(R u112 Z2472 112)⟩,⟨⟨Z428,Z3570,Z428,Z428⟩,⟨(R u7 Z1127 7),Z4049,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1884,Z2648⟩,⟨⟨Z566,Z3753,Z566,Z566⟩,⟨(R (R Z1346 u28 28) u59 59),Z4149,(R (R Z1346 u28 28) u59 59),(R (R Z1346 u28 28) u59 59)⟩,(R u57 Z2080 57),Z2801⟩,⟨⟨(R u71 Z714 71),Z3896,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1535 32),Z2285,Z3097⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3432,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z976 u28 28),Z3991,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1772,(R u57 Z2502 57)⟩,⟨⟨Z463,Z3617,Z463,Z463⟩,⟨(R u32 Z1168 32),Z4070,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1935 70),Z2664⟩,⟨⟨Z599,Z3791,Z599,Z599⟩,(R (R Z1422 u84 84) u96 96),(R (R Z2164 u105 105) u122 122),Z2839⟩,⟨⟨(R u112 Z772 112),Z3912,(R u112 Z772 112),(R u112 Z772 112)⟩,(R (R Z1583 u96 96) u127 127),Z2337,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u112 Z3302 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z854,Z3936,Z854,Z854⟩,Z1661,Z2374⟩,⟨⟨(R u71 Z311 71),Z3498,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1065 6),(R Z4015 u84 84),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1821 u44 44),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z503,Z3660,Z503,Z503⟩,⟨(R u57 Z1235 57),Z4107,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1988 71),(R u125 Z2728 125)⟩,⟨⟨(R u6 Z648 6),Z3839,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1484 32),(R (R Z2220 u105 105) u123 123),Z2888⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3337,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z3957,Z898,Z898⟩,Z1715,Z2419⟩,⟨⟨(R u1 Z376 1),Z3540,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1100 70),(R Z4034 u84 84),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1847,(R Z2619 u59 59)⟩,⟨⟨Z529,Z3719,Z529,Z529⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4127 u53 53),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2043,Z2783⟩,⟨⟨Z686,Z3876,Z686,Z686⟩,Z1513,Z2263,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3388,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z945 u84 84),Z3975,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1745,(R u112 Z2477 112)⟩,⟨⟨Z437,Z3577,Z437,Z437⟩,⟨(R u71 Z1139 71),Z4054,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1903 u69 69),Z2652⟩,⟨⟨Z572,Z3763,Z572,Z572⟩,⟨Z1354,Z4154,Z1354,Z1354⟩,Z2122,Z2806⟩,⟨⟨(R u71 Z723 71),Z3900,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1540 32),(R Z2301 u61 61),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3437,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z1030 u5 5) u53 53),Z3995,(R (R Z1030 u5 5) u53 53),(R (R Z1030 u5 5) u53 53)⟩,Z1778,Z2545⟩,⟨⟨Z472,Z3623,Z472,Z472⟩,⟨Z1176,Z4074,Z1176,Z1176⟩,(R u70 Z1944 70),Z2674⟩,⟨⟨Z609,Z3813,Z609,Z609⟩,Z1428,(R (R Z2168 u105 105) u122 122),(R Z2854 u127 127)⟩,⟨⟨(R u1 Z795 1),Z3918,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1589 32),(R Z2351 u48 48),(R (R Z3182 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u125 Z3194 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z806 1),Z3925,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u112 Z2358 112)⟩,⟨⟨(R u7 Z293 7),Z3446,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1037,Z4002,Z1037,Z1037⟩,Z1789,Z2557⟩,⟨⟨Z480,Z3635,Z480,Z480⟩,⟨(R (R Z1210 u84 84) u96 96),Z4081,(R (R Z1210 u84 84) u96 96),(R (R Z1210 u84 84) u96 96)⟩,(R u70 Z1951 70),Z2681⟩,⟨⟨Z619,Z3824,Z619,Z619⟩,(R Z1452 u61 61),Z2188,Z2860⟩⟩,⟨⟨⟨Z35,Z3318,Z35,Z35⟩,⟨Z866,Z3944,Z866,Z866⟩,Z1693,Z2395⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3509,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1074 6),Z4021,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1826,Z2594⟩,⟨⟨Z512,Z3689,Z512,Z512⟩,⟨Z1277,Z4113,Z1277,Z1277⟩,(R u71 Z1999 71),Z2766⟩,⟨⟨(R u70 Z661 70),Z3859,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1490,Z2252,Z2897⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3353,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z905,Z3962,Z905,Z905⟩,Z1724,(R u112 Z2464 112)⟩,⟨⟨(R u65 Z396 65),Z3559,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1113 7),(R Z4041 u84 84),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1857,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3735,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨Z1322,Z4134,Z1322,Z1322⟩,Z2060,Z2791⟩,⟨⟨(R u7 Z697 7),Z3881,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1526,(R u112 Z2268 112),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3413,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z954,(R Z3982 u84 84),Z954,Z954⟩,Z1752,(R u112 Z2484 112)⟩,⟨⟨Z450,Z3593,Z450,Z450⟩,⟨(R u71 Z1150 71),Z4060,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1918 6),Z2657⟩,⟨⟨Z579,Z3780,Z579,Z579⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4160 u53 53),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R (R Z2140 u44 44) u58 58),(R u63 Z2823 63)⟩,⟨⟨(R u71 Z732 71),(R Z3905 u84 84),(R u71 Z732 71),(R u71 Z732 71)⟩,(R u63 Z1549 63),(R u125 Z2316 125),(R u125 (R u121 Z3137 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z821 65),(R Z3929 u53 53),(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2362⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3470,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1053 u69 69),(R Z4006 u53 53),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1798,(R Z2565 u58 58)⟩,⟨⟨Z490,Z3645,Z490,Z490⟩,⟨(R u57 Z1223 57),Z4086,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1967 7),Z2690⟩,⟨⟨Z633,Z3828,Z633,Z633⟩,(R u125 Z1469 125),(R (R Z2195 u44 44) u59 59),(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3322,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z878,Z3948,Z878,Z878⟩,Z1698,(R u63 Z2401 63)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3515,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1086 70),Z4026,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1831,Z2606⟩,⟨⟨Z521,Z3708,Z521,Z521⟩,⟨(R Z1294 u58 58),(R Z4118 u53 53),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z2004 71),Z2771⟩,⟨⟨(R u70 Z670 70),Z3863,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1494 32),(R u112 Z2256 112),Z2904⟩⟩,⟨⟨⟨Z163,Z3376,Z163,Z163⟩,⟨Z919,Z3968,Z919,Z919⟩,Z1731,(R u112 Z2469 112)⟩,⟨⟨Z421,Z3566,Z421,Z421⟩,⟨(R u7 Z1122 7),(R Z4045 u84 84),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1878 u5 5) u53 53),(R Z2645 u123 123)⟩,⟨⟨Z556,Z3746,Z556,Z556⟩,⟨Z1339,Z4138,Z1339,Z1339⟩,(R u57 Z2074 57),Z2796⟩,⟨⟨(R u7 Z704 7),Z3885,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1531 u96 96),Z2277,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3424,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z972 u28 28),Z3986,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1763,(R u57 Z2490 57)⟩,⟨⟨Z457,Z3614,Z457,Z457⟩,⟨(R u71 Z1156 71),Z4066,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1924 6),Z2661⟩,⟨⟨Z587,Z3786,Z587,Z587⟩,Z1405,Z2154,Z2835⟩,⟨⟨(R u32 Z751 32),Z3909,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1571,Z2334,(R u125 (R u121 Z3150 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z845,Z3933,Z845,Z845⟩,(R u1 Z1649 1),(R u112 Z2369 112)⟩,⟨⟨(R u71 Z308 71),Z3489,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1057,Z4010,Z1057,Z1057⟩,Z1806,Z2580⟩,⟨⟨Z498,Z3654,Z498,Z498⟩,⟨(R u57 Z1231 57),Z4103,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1976 7),(R Z2697 u84 84)⟩,⟨⟨(R u6 Z642 6),Z3833,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1481,Z2214,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3331,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z894 u84 84),Z3952,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1705,(R u112 Z2412 112)⟩,⟨⟨Z368,Z3522,Z368,Z368⟩,⟨(R u70 Z1095 70),Z4030,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1839,(R Z2615 u59 59)⟩,⟨⟨Z526,Z3715,Z526,Z526⟩,⟨Z1309,Z4123,Z1309,Z1309⟩,Z2023,Z2780⟩,⟨⟨(R u70 Z677 70),Z3873,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1500,(R u112 Z2260 112),Z2909⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3384,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z937,Z3972,Z937,Z937⟩,Z1742,(R u112 Z2473 112)⟩,⟨⟨Z431,Z3572,Z431,Z431⟩,⟨(R u7 Z1129 7),Z4051,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1889,Z2649⟩,⟨⟨Z567,Z3754,Z567,Z567⟩,⟨(R (R Z1347 u28 28) u59 59),Z4150,(R (R Z1347 u28 28) u59 59),(R (R Z1347 u28 28) u59 59)⟩,(R u57 Z2081 57),Z2803⟩,⟨⟨(R u71 Z717 71),Z3897,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1537 32),Z2289,Z3098⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3433,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z977 u28 28),Z3992,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1774,(R u57 Z2503 57)⟩,⟨⟨Z466,Z3619,Z466,Z466⟩,⟨Z1170,Z4071,Z1170,Z1170⟩,(R u70 Z1938 70),Z2665⟩,⟨⟨(R Z601 u5 5),Z3792,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1423 u84 84) u96 96),(R Z2165 u105 105),Z2844⟩,⟨⟨(R u112 Z778 112),Z3915,(R u112 Z778 112),(R u112 Z778 112)⟩,(R (R Z1584 u96 96) u127 127),Z2339,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u112 Z3304 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z856,Z3940,Z856,Z856⟩,(R u65 Z1670 65),Z2380⟩,⟨⟨(R u71 Z312 71),Z3500,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1067 6),Z4016,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1822,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z504,Z3661,Z504,Z504⟩,⟨Z1237,(R Z4108 u53 53),Z1237,Z1237⟩,(R u71 Z1991 71),(R Z2749 u113 113)⟩,⟨⟨(R u6 Z650 6),Z3840,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1485 32),(R Z2221 u123 123),Z2890⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3339,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z899,Z3958,Z899,Z899⟩,Z1716,Z2421⟩,⟨⟨(R u1 Z379 1),Z3545,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1102 70),(R Z4036 u84 84),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1848,Z2626⟩,⟨⟨Z532,Z3721,Z532,Z532⟩,⟨(R (R Z1318 u89 89) u122 122),Z4128,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u112 Z2045 112),Z2784⟩,⟨⟨(R u7 Z688 7),Z3877,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1514,Z2264,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3390,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z947 u84 84),Z3976,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1746,(R u112 Z2478 112)⟩,⟨⟨Z440,Z3578,Z440,Z440⟩,⟨(R u71 Z1142 71),Z4056,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1905,Z2653⟩,⟨⟨Z575,Z3769,Z575,Z575⟩,⟨Z1356,Z4155,Z1356,Z1356⟩,Z2124,(R u63 Z2811 63)⟩,⟨⟨(R u71 Z726 71),Z3901,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u63 (R u32 Z1541 32) 63),(R Z2302 u61 61),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3439,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1031,Z3996,Z1031,Z1031⟩,Z1780,Z2547⟩,⟨⟨Z473,Z3627,Z473,Z473⟩,⟨(R u32 Z1178 32),Z4075,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u70 Z1946 70),Z2675⟩,⟨⟨Z610,Z3816,Z610,Z610⟩,Z1431,(R Z2169 u122 122),(R Z2856 u127 127)⟩,⟨⟨(R u1 Z798 1),Z3919,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1590 32),(R Z2352 u48 48),(R (R Z3183 u58 58) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3200,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z808 1),Z3926,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u112 Z2359 112)⟩,⟨⟨(R u7 Z294 7),Z3458,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1041,Z4003,Z1041,Z1041⟩,Z1794,Z2560⟩,⟨⟨Z481,Z3641,Z481,Z481⟩,⟨(R (R Z1214 u84 84) u96 96),Z4083,(R (R Z1214 u84 84) u96 96),(R (R Z1214 u84 84) u96 96)⟩,Z1958,Z2684⟩,⟨⟨(R Z627 u69 69),Z3825,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1453 u61 61),(R (R Z2191 u44 44) u59 59),Z2862⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3319,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z868,(R Z3945 u84 84),Z868,Z868⟩,Z1694,(R u63 Z2396 63)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3510,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1076 6),Z4022,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1827,Z2595⟩,⟨⟨Z513,Z3690,Z513,Z513⟩,⟨(R (R Z1291 u28 28) u58 58),Z4114,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u71 Z2000 71),Z2767⟩,⟨⟨(R u70 Z664 70),Z3860,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1491,Z2253,Z2899⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3372,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z907,Z3965,Z907,Z907⟩,Z1725,(R u112 Z2466 112)⟩,⟨⟨(R u65 Z399 65),Z3560,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1116 7),(R Z4042 u84 84),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1863,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3737,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨Z1333,(R Z4135 u53 53),Z1333,Z1333⟩,(R u57 Z2067 57),Z2792⟩,⟨⟨(R u7 Z700 7),Z3882,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1528 u96 96),Z2269,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3415,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z957,Z3983,Z957,Z957⟩,Z1754,(R u112 Z2485 112)⟩,⟨⟨Z451,Z3596,Z451,Z451⟩,⟨(R u71 Z1152 71),Z4061,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1920 6),Z2658⟩,⟨⟨Z580,Z3782,Z580,Z580⟩,⟨(R Z1373 u123 123),Z4162,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R (R Z2141 u44 44) u58 58),(R u63 Z2824 63)⟩,⟨⟨Z735,(R Z3906 u84 84),Z735,Z735⟩,(R u63 Z1550 63),(R u125 Z2322 125),(R u125 (R u121 Z3138 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z824 65),(R Z3930 u53 53),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1640,(R u112 Z2366 112)⟩,⟨⟨(R u71 Z301 71),Z3472,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1054 u69 69),Z4007,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1799,(R Z2566 u58 58)⟩,⟨⟨Z493,Z3651,Z493,Z493⟩,⟨(R u57 Z1225 57),Z4087,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1968 7),Z2694⟩,⟨⟨(R u6 Z635 6),Z3829,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u125 Z1470 125),(R Z2196 u59 59),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3323,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z880,Z3949,Z880,Z880⟩,Z1699,(R Z2404 u48 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3517,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1089 70),(R Z4027 u53 53),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1835,Z2607⟩,⟨⟨Z522,Z3710,Z522,Z522⟩,⟨(R (R Z1295 u28 28) u58 58),Z4119,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,Z2005,(R Z2776 u53 53)⟩,⟨⟨(R u70 Z673 70),Z3864,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1496 32),Z2257,Z2906⟩⟩,⟨⟨⟨Z164,Z3378,Z164,Z164⟩,⟨Z921,(R Z3969 u53 53),Z921,Z921⟩,Z1733,(R u112 Z2470 112)⟩,⟨⟨Z424,Z3568,Z424,Z424⟩,⟨(R u7 Z1124 7),(R Z4046 u84 84),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1880,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z559,Z3749,Z559,Z559⟩,⟨(R (R Z1344 u28 28) u59 59),Z4147,(R (R Z1344 u28 28) u59 59),(R (R Z1344 u28 28) u59 59)⟩,(R u57 Z2076 57),Z2797⟩,⟨⟨(R u7 Z706 7),Z3886,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1533 u96 96),Z2280,Z3095⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3425,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z973 u28 28),Z3987,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1768,(R u57 Z2496 57)⟩,⟨⟨Z459,Z3615,Z459,Z459⟩,⟨Z1158,Z4067,Z1158,Z1158⟩,(R u6 Z1925 6),Z2662⟩,⟨⟨Z590,Z3787,Z590,Z590⟩,Z1411,Z2158,Z2836⟩,⟨⟨(R Z761 u48 48),Z3910,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1572,Z2335,(R (R u125 Z3155 125) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z847,Z3934,Z847,Z847⟩,(R u1 Z1650 1),(R u112 Z2371 112)⟩,⟨⟨(R u71 Z309 71),Z3491,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1060 6),Z4011,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1812,Z2583⟩,⟨⟨Z500,Z3656,Z500,Z500⟩,⟨(R u57 Z1232 57),Z4104,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1977 7),(R Z2698 u84 84)⟩,⟨⟨(R u6 Z644 6),Z3835,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1482 32),(R (R Z2217 u105 105) u123 123),(R Z2885 u64 64)⟩⟩,⟨⟨⟨Z88,Z3333,Z88,Z88⟩,⟨(R Z895 u84 84),Z3955,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1707,(R u112 Z2413 112)⟩,⟨⟨(R u1 Z370 1),Z3524,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1097 70),(R Z4032 u84 84),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1841,(R Z2616 u59 59)⟩,⟨⟨Z527,Z3716,Z527,Z527⟩,⟨Z1312,Z4125,Z1312,Z1312⟩,(R Z2033 u48 48),Z2781⟩,⟨⟨(R u70 Z679 70),Z3874,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1506,(R u112 Z2261 112),Z2910⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3385,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z939,Z3973,Z939,Z939⟩,Z1743,(R u112 Z2474 112)⟩,⟨⟨Z433,Z3574,Z433,Z433⟩,⟨(R u7 Z1130 7),Z4052,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1900 u69 69),Z2650⟩,⟨⟨Z569,Z3756,Z569,Z569⟩,⟨(R Z1348 u59 59),Z4151,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u57 Z2083 57),Z2804⟩,⟨⟨(R u71 Z720 71),Z3898,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u63 (R u32 Z1538 32) 63),(R Z2297 u61 61),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3434,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1004,Z3993,Z1004,Z1004⟩,Z1775,(R Z2511 u53 53)⟩,⟨⟨Z468,Z3620,Z468,Z468⟩,⟨(R u32 Z1172 32),(R Z4072 u53 53),(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u70 Z1940 70),Z2666⟩,⟨⟨(R Z602 u5 5),Z3810,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1426 u84 84) u96 96),(R (R Z2166 u105 105) u122 122),Z2845⟩,⟨⟨(R Z786 u96 96),Z3916,(R Z786 u96 96),(R Z786 u96 96)⟩,(R (R Z1585 u96 96) u127 127),Z2346,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u112 Z3307 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z858,Z3941,Z858,Z858⟩,(R u65 Z1673 65),Z2382⟩,⟨⟨(R u71 Z313 71),Z3501,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1069 6),Z4017,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1823 u44 44),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z506,Z3663,Z506,Z506⟩,⟨Z1269,Z4109,Z1269,Z1269⟩,(R u71 Z1993 71),Z2753⟩,⟨⟨(R u6 Z651 6),Z3841,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1486,(R (R Z2222 u105 105) u123 123),Z2891⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3341,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z900,Z3959,Z900,Z900⟩,Z1718,(R Z2434 u127 127)⟩,⟨⟨(R u1 Z382 1),Z3546,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1103 70),(R Z4037 u84 84),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1849,Z2627⟩,⟨⟨Z538,Z3722,Z538,Z538⟩,⟨(R (R Z1319 u89 89) u122 122),Z4129,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u112 Z2048 112),Z2785⟩,⟨⟨(R u7 Z691 7),Z3878,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1516,Z2265,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3405,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z948 u84 84),Z3979,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1748,(R u112 Z2479 112)⟩,⟨⟨Z442,Z3579,Z442,Z442⟩,⟨(R u71 Z1144 71),Z4057,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1909 6),Z2654⟩,⟨⟨Z576,Z3775,Z576,Z576⟩,⟨Z1365,Z4156,Z1365,Z1365⟩,Z2126,Z2813⟩,⟨⟨(R u71 Z727 71),Z3902,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u63 (R u32 Z1543 32) 63),(R u125 Z2305 125),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3441,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1032,Z3997,Z1032,Z1032⟩,Z1783,Z2548⟩,⟨⟨Z474,Z3629,Z474,Z474⟩,⟨(R u32 Z1181 32),Z4078,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u70 Z1947 70),Z2676⟩,⟨⟨Z612,Z3817,Z612,Z612⟩,Z1434,Z2170,(R Z2857 u127 127)⟩,⟨⟨(R u1 Z800 1),Z3920,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1595 32),(R Z2353 u48 48),(R (R Z3184 u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3210 u122 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z809 1),Z3927,(R u1 Z809 1),(R u1 Z809 1)⟩,(R (R u32 Z1611 32) u64 64),Z2360⟩,⟨⟨(R u7 Z295 7),Z3467,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1043,Z4004,Z1043,Z1043⟩,Z1795,(R Z2562 u58 58)⟩,⟨⟨Z484,Z3642,Z484,Z484⟩,⟨(R (R Z1215 u84 84) u96 96),Z4084,(R (R Z1215 u84 84) u96 96),(R (R Z1215 u84 84) u96 96)⟩,(R u7 Z1962 7),Z2685⟩,⟨⟨(R Z628 u69 69),Z3826,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1454 u61 61),(R (R Z2193 u44 44) u59 59),Z2863⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3320,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z870,(R Z3946 u84 84),Z870,Z870⟩,Z1695,(R u63 Z2398 63)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3512,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1077 6),Z4023,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1828,Z2600⟩,⟨⟨Z516,Z3696,Z516,Z516⟩,⟨(R (R Z1292 u28 28) u58 58),Z4116,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u71 Z2002 71),Z2768⟩,⟨⟨(R u70 Z667 70),Z3861,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1492 32),(R u112 Z2254 112),Z2902⟩⟩,⟨⟨⟨Z161,Z3373,Z161,Z161⟩,⟨Z913,Z3966,Z913,Z913⟩,Z1727,(R u112 Z2467 112)⟩,⟨⟨(R u65 Z405 65),Z3563,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1118 7),(R (R Z4043 u53 53) u84 84),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1875 u5 5) u53 53),(R Z2643 u113 113)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3739,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨Z1334,Z4136,Z1334,Z1334⟩,(R u57 Z2070 57),Z2793⟩,⟨⟨(R u7 Z701 7),Z3883,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1529 u96 96),Z2273,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3417,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z963,Z3984,Z963,Z963⟩,Z1758,(R u112 Z2486 112)⟩,⟨⟨Z453,Z3602,Z453,Z453⟩,⟨(R u71 Z1153 71),Z4063,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1921 6),Z2659⟩,⟨⟨Z584,Z3783,Z584,Z584⟩,⟨(R (R Z1374 u89 89) u123 123),Z4163,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R Z2142 u58 58),(R Z2829 u53 53)⟩,⟨⟨Z739,Z3907,Z739,Z739⟩,(R u63 Z1552 63),(R Z2324 u105 105),(R u125 (R u121 Z3148 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z830 65),Z3931,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1644 1),(R u112 Z2367 112)⟩,⟨⟨(R u71 Z302 71),Z3475,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1055 u69 69),Z4008,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1800,(R Z2567 u58 58)⟩,⟨⟨Z495,Z3652,Z495,Z495⟩,⟨(R u57 Z1226 57),Z4088,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1973 7),(R Z2695 u84 84)⟩,⟨⟨(R u6 Z638 6),Z3830,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u125 Z1474 125),Z2201,Z2882⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3324,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z889,Z3950,Z889,Z889⟩,Z1701,(R u112 Z2409 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3519,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1091 70),Z4028,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1836,Z2610⟩,⟨⟨Z524,Z3712,Z524,Z524⟩,⟨Z1306,Z4120,Z1306,Z1306⟩,Z2011,(R Z2777 u53 53)⟩,⟨⟨(R u70 Z674 70),Z3866,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1497 32),Z2258,Z2907⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3380,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z924,(R Z3970 u53 53),Z924,Z924⟩,Z1736,(R u112 Z2471 112)⟩,⟨⟨Z425,Z3569,Z425,Z425⟩,⟨(R u7 Z1126 7),Z4048,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1883,Z2647⟩,⟨⟨Z565,Z3750,Z565,Z565⟩,⟨(R (R Z1345 u28 28) u59 59),(R Z4148 u53 53),(R (R Z1345 u28 28) u59 59),(R (R Z1345 u28 28) u59 59)⟩,(R u57 Z2078 57),Z2800⟩,⟨⟨Z709,Z3895,Z709,Z709⟩,Z1534,Z2283,Z3096⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3427,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z975 u28 28),Z3988,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1769,(R u57 Z2497 57)⟩,⟨⟨Z460,Z3616,Z460,Z460⟩,⟨Z1163,Z4068,Z1163,Z1163⟩,Z1926,Z2663⟩,⟨⟨Z596,Z3789,Z596,Z596⟩,Z1417,Z2161,Z2838⟩,⟨⟨(R u112 Z769 112),Z3911,(R u112 Z769 112),(R u112 Z769 112)⟩,(R (R Z1582 u96 96) u127 127),Z2336,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3301,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z849,Z3935,Z849,Z849⟩,(R u1 Z1653 1),Z2372⟩,⟨⟨(R u71 Z310 71),Z3495,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1063 6),Z4012,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1820 u44 44),Z2586⟩,⟨⟨Z501,Z3658,Z501,Z501⟩,⟨(R u57 Z1234 57),Z4106,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1978 7),(R Z2699 u84 84)⟩,⟨⟨(R u6 Z647 6),Z3837,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1483 32),(R (R Z2219 u105 105) u123 123),Z2887⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3335,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z897 u84 84),Z3956,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1710,(R u112 Z2415 112)⟩,⟨⟨(R u1 Z373 1),Z3534,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1099 70),(R Z4033 u84 84),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1846,(R Z2618 u59 59)⟩,⟨⟨Z528,Z3718,Z528,Z528⟩,⟨(R Z1316 u89 89),Z4126,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R Z2035 u48 48),Z2782⟩,⟨⟨Z682,Z3875,Z682,Z682⟩,Z1512,(R u112 Z2262 112),Z2911⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3386,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z942,Z3974,Z942,Z942⟩,Z1744,(R u112 Z2475 112)⟩,⟨⟨Z434,Z3575,Z434,Z434⟩,⟨Z1132,Z4053,Z1132,Z1132⟩,(R Z1901 u69 69),Z2651⟩,⟨⟨Z570,Z3757,Z570,Z570⟩,⟨Z1353,(R Z4153 u53 53),Z1353,Z1353⟩,Z2117,Z2805⟩,⟨⟨(R u71 Z721 71),Z3899,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1539 32),(R Z2299 u61 61),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3436,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3994,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1777,Z2541⟩,⟨⟨Z469,Z3621,Z469,Z469⟩,⟨(R u32 Z1174 32),Z4073,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1941 70),Z2667⟩,⟨⟨Z607,Z3811,Z607,Z607⟩,(R (R Z1427 u84 84) u96 96),(R (R Z2167 u105 105) u122 122),(R Z2853 u127 127)⟩,⟨⟨Z792,Z3917,Z792,Z792⟩,(R Z1586 u127 127),Z2348,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3312 u96 96) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z860,Z3942,Z860,Z860⟩,(R u65 Z1679 65),Z2393⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3505,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1071 6),Z4018,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1824 u44 44),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z507,Z3670,Z507,Z507⟩,⟨Z1274,Z4110,Z1274,Z1274⟩,(R u71 Z1994 71),Z2764⟩,⟨⟨(R u6 Z653 6),Z3854,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1487,(R u112 Z2250 112),Z2893⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3351,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z902,Z3960,Z902,Z902⟩,Z1721,(R u112 Z2462 112)⟩,⟨⟨(R u1 Z386 1),Z3547,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1105,(R Z4038 u84 84),Z1105,Z1105⟩,Z1850,Z2630⟩,⟨⟨(R Z548 u28 28),Z3724,(R Z548 u28 28),(R Z548 u28 28)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4130,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u112 Z2051 112),Z2786⟩,⟨⟨(R u7 Z694 7),Z3879,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1517,(R u112 Z2266 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3408,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z949 u84 84),Z3980,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1749,(R u112 Z2482 112)⟩,⟨⟨Z443,Z3589,Z443,Z443⟩,⟨(R u71 Z1146 71),(R Z4058 u53 53),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1912 6),Z2655⟩,⟨⟨Z577,Z3776,Z577,Z577⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4158 u53 53),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2135,(R u63 Z2814 63)⟩,⟨⟨(R u71 Z729 71),Z3903,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u63 (R u32 Z1544 32) 63),(R u125 Z2310 125),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3443,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1034,Z3998,Z1034,Z1034⟩,Z1784,Z2551⟩,⟨⟨Z477,Z3632,Z477,Z477⟩,⟨Z1186,Z4079,Z1186,Z1186⟩,(R u70 Z1949 70),Z2678⟩,⟨⟨Z613,Z3818,Z613,Z613⟩,(R Z1450 u61 61),Z2181,(R Z2858 u127 127)⟩,⟨⟨(R u1 Z802 1),Z3921,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1601 32),(R u112 Z2356 112),(R u125 Z3187 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
