import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2455857 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140754603065534) (lf 155653) (lf 155653)) (node (lf 24741763391523) (lf 15704948842) (lf 24741763391523) (lf 24741763391523)) (lf 1564735) (lf 8120901705)) (node (node (lf 253959) (lf 3211559) (lf 253959) (lf 253959)) (node (lf 8560118005452542083208) (lf 136355146301546) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115288670369) (lf 436899747296051232)) (node (node (lf 118208171532435) (lf 10201636888) (lf 118208171532435) (lf 118208171532435)) (lf 16040583343) (lf 3837319128084159971336) (lf 15638257833)) (node (node (lf 14832345243) (lf 10201735192) (lf 14832345243) (lf 14832345243)) (lf 106115288719529) (lf 14027448519) (lf 131407411994799))) (node (node (node (lf 73733) (lf 9482770506747171569856) (lf 73733) (lf 73733)) (node (lf 56628003282983) (lf 109963645616186) (lf 56628003282983) (lf 56628003282983)) (lf 96114251527134608856825886) (lf 136903761928345)) (node (node (lf 139273) (lf 3211577) (lf 139273) (lf 139273)) (lf 129204361715875) (lf 13356277955) (lf 811043)) (node (node (lf 3246879172297385738248) (lf 1785989) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 7084346957107568115856) (lf 8560262142083443769480) (lf 486447590205374506)) (node (node (lf 3468267126628559306774) (lf 1786001) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 9150449853405433495704) (lf 14027432137) (lf 17248919729))) (node (node (node (lf 1630343) (lf 3244301) (lf 1630343) (lf 1630343)) (node (lf 127005875364007) (lf 138551351017536) (lf 127005875364007) (lf 127005875364007)) (lf 140200551833759) (lf 68725987057741)) (node (node (lf 10134659219) (lf 3178833) (lf 10134659219) (lf 10134659219)) (lf 7315365933) (lf 112163609419908) (lf 59380205125668)) (node (node (lf 7969822190145161576596) (lf 1187975) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 30239992635415) (lf 1053955576194228418) (lf 8389501005)) (node (node (lf 87045020344130017658339344) (lf 102264782405656) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 104466222637226) (lf 48384015106068) (lf 2039989))) (node (node (node (lf 630813) (lf 3227927) (lf 630813) (lf 630813)) (node (lf 3837174995301750308872) (lf 139652339056726) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 292768064398032928) (lf 69825498701903)) (node (node (lf 47830433718291) (lf 3211631) (lf 47830433718291) (lf 47830433718291)) (lf 4228259887) (lf 118211393167559) (lf 127558852591782)) (node (node (lf 120409073868947) (lf 14362402902) (lf 120409073868947) (lf 120409073868947)) (lf 1515577) (lf 14832771277) (lf 69826438324271)) (node (node (lf 8265006124671490523280) (lf 117659019165736) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115557187765) (lf 118761685827734) (lf 68726725247036)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304359002305) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552483) (lf 102266795671606) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956091) (lf 53332287234073)) (node (node (lf 9961593105864873607174) (lf 3195179) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831877675) (lf 139654620758136) (lf 58827831877675) (lf 58827831877675)) (lf 9445602264933595545760) (lf 141302345474257)) (node (node (lf 7895918115861830975622) (lf 1474693) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737416605737) (lf 119311039013063) (lf 16712016073)) (node (node (lf 14832345237) (lf 1474705) (lf 14832345237) (lf 14832345237)) (lf 136901614297257) (lf 16040714439) (lf 140203773452463))) (node (node (node (lf 1122437) (lf 3219847) (lf 1122437) (lf 1122437)) (node (lf 88858040197222780681601030) (lf 126456320278586) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200686117051) (lf 9150593986187843141784)) (node (node (lf 1187977) (lf 3277119) (lf 1187977) (lf 1187977)) (lf 1053937981860438178) (lf 1613893) (lf 7181459523)) (node (node (lf 84122774184073) (lf 15436128358) (lf 84122774184073) (lf 84122774184073)) (lf 3959840803) (lf 1486246156383649867) (lf 131407411765419)) (node (node (lf 10671579287) (lf 15436226662) (lf 10671579287) (lf 10671579287)) (lf 33539064487979) (lf 712787) (lf 15638077617))) (node (node (node (lf 79791760533807327459983364) (lf 3162383) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 123158724870216) (lf 1384489) (lf 1384489)) (lf 9371810785588751483038) (lf 12839492374438441746460)) (node (node (lf 1220629) (lf 3195229) (lf 1220629) (lf 1220629)) (lf 12684992683) (lf 47834058006599) (lf 61029808136231)) (node (node (lf 1269787) (lf 11275395112) (lf 1269787) (lf 1269787)) (lf 252231819058266134) (lf 7315497035) (lf 15906726093)) (node (node (lf 106113677910173) (lf 14630977560) (lf 106113677910173) (lf 106113677910173)) (lf 104466155389082) (lf 52232641470535) (lf 17249018089))) (node (node (node (lf 1417361) (lf 3277083) (lf 1417361) (lf 1417361)) (node (lf 128104447402149) (lf 16644784248) (lf 128104447402149) (lf 128104447402149)) (lf 106115691421857) (lf 12913153249393488019486)) (node (node (lf 47832446984211) (lf 3252619) (lf 47832446984211) (lf 47832446984211)) (lf 4228243495) (lf 127007486173379) (lf 8121032807)) (node (node (lf 1286173) (lf 15033491552) (lf 1286173) (lf 1286173)) (lf 31339772715033) (lf 15906611405) (lf 13503584176538449985582)) (node (node (lf 3422855203) (lf 128654135607336) (lf 3422855203) (lf 3422855203)) (lf 103916399665325) (lf 5973401673) (lf 16980484317)))) (node (node (node (node (lf 1204359) (lf 141304358772929) (lf 1204359) (lf 1204359)) (node (lf 774711505958748292) (lf 14631223350) (lf 774711505958748292) (lf 774711505958748292)) (lf 69823350956079) (lf 136904298930391)) (node (node (lf 1302663) (lf 3211569) (lf 1302663) (lf 1302663)) (lf 10994736874783114616866) (lf 1597507) (lf 1013430876934635680)) (node (node (lf 13745439023113) (lf 12483338298) (lf 13745439023113) (lf 13745439023113)) (lf 11879702701) (lf 119310502125705) (lf 1117020816129196200)) (node (node (lf 2214846487) (lf 12483436602) (lf 2214846487) (lf 2214846487)) (lf 136902151184565) (lf 53331750395977) (lf 16040927441))) (node (node (node (lf 1105927) (lf 3326211) (lf 1105927) (lf 1105927)) (node (lf 100616656707747) (lf 139650460008506) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117039) (lf 120960977551514)) (node (node (lf 1204243) (lf 3211591) (lf 1204243) (lf 1204243)) (lf 3020251173) (lf 5167980613) (lf 7315677221)) (node (node (lf 101715631349911) (lf 16644087928) (lf 101715631349911) (lf 101715631349911)) (lf 12416622757) (lf 120410282221763) (lf 129758144315562)) (node (node (lf 1318945) (lf 16644186232) (lf 1318945) (lf 1318945)) (lf 279256166205636634) (lf 5839151123) (lf 1153052362329948336))) (node (node (node (lf 7379382255801213173892) (lf 3293455) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663433) (lf 138551887888456) (lf 26940786663433) (lf 26940786663433)) (lf 35738356260897) (lf 139103053766861)) (node (node (lf 10182728842672787832836) (lf 3244383) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 15906250925) (lf 56630687883331) (lf 495453140528185382)) (node (node (lf 102815008792731) (lf 12214919222) (lf 102815008792731) (lf 102815008792731)) (lf 105015777091735) (lf 6241755205) (lf 16980484301)) (node (node (lf 123708011454623) (lf 136349643374616) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311931) (lf 423386749323591750) (lf 16711884985))) (node (node (node (lf 1679493) (lf 3277089) (lf 1679493) (lf 1679493)) (node (lf 128104984289445) (lf 128657893703776) (lf 128104984289445) (lf 128104984289445)) (lf 141300197744825) (lf 53332690051153)) (node (node (lf 84023517546408279781031942) (lf 1105925) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11879702695) (lf 8486430125394151096454) (lf 66527500754985)) (node (node (lf 4093911069) (lf 15704580202) (lf 4093911069) (lf 4093911069)) (lf 66524816023593) (lf 6376005711) (lf 16040943791)) (node (node (lf 3422904355) (lf 12215287862) (lf 3422904355) (lf 3422904355)) (lf 106115557138605) (lf 66526963769431) (lf 2089087)))) (node (node (node (node (lf 1597587) (lf 141304224555201) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 136351656640566) (lf 1368103) (lf 1368103)) (lf 69823216705567) (lf 136903762043033)) (node (node (lf 1695903) (lf 3227955) (lf 1695903) (lf 1695903)) (lf 102815948431523) (lf 6644342851) (lf 9445746396616225063072)) (node (node (lf 48930482233365) (lf 13422862408) (lf 48930482233365) (lf 48930482233365)) (lf 106114751766697) (lf 8560262142083443769540) (lf 61030076801067)) (node (node (lf 6375596059) (lf 13422960712) (lf 6375596059) (lf 6375596059)) (lf 136902151184553) (lf 14027448525) (lf 17248919785))) (node (node (node (lf 581639) (lf 3227913) (lf 581639) (lf 581639)) (node (lf 127005875314855) (lf 123158187999296) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866551) (lf 1810525)) (node (node (lf 5570207763) (lf 3162443) (lf 5570207763) (lf 5570207763)) (lf 4094042157) (lf 112713432342723) (lf 7315431461)) (node (node (lf 119307817394325) (lf 17046741118) (lf 119307817394325) (lf 119307817394325)) (lf 1499191) (lf 129206509461699) (lf 7315742797)) (node (node (lf 35736342732825) (lf 17046839422) (lf 35736342732825) (lf 35736342732825)) (lf 105016045559979) (lf 6241853509) (lf 811059))) (node (node (node (lf 630801) (lf 3227925) (lf 630801) (lf 630801)) (node (lf 57727649128457) (lf 126458199326806) (lf 57727649128457) (lf 57727649128457)) (lf 2398355985748246003744) (lf 1135030266232406172)) (node (node (lf 702645114753925252) (lf 3178861) (lf 702645114753925252) (lf 702645114753925252)) (lf 8707709976289488486564) (lf 98531217821735768159698950) (lf 131407143297191)) (node (node (lf 120409073885339) (lf 12886007872) (lf 120409073885339) (lf 120409073885339)) (lf 104465954168982) (lf 13758980293) (lf 69826438324327)) (node (node (lf 123708011454617) (lf 100066832859176) (lf 123708011454617) (lf 123708011454617)) (lf 68723839311901) (lf 119311441649815) (lf 8389492828))) (node (node (node (lf 918828892453732484) (lf 3195173) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521225897) (lf 128658296356966) (lf 128105521225897) (lf 128105521225897)) (lf 106115557171361) (lf 436900847076180048)) (node (node (lf 100615985504407) (lf 1187845) (lf 100615985504407) (lf 100615985504407)) (lf 12819226795) (lf 44535120437257) (lf 7047028777)) (node (node (lf 6241624093) (lf 16912539772) (lf 6241624093) (lf 6241624093)) (lf 106115288719541) (lf 6375989319) (lf 17114718415)) (node (node (lf 11476967587) (lf 14362771542) (lf 11476967587) (lf 11476967587)) (lf 139101174472861) (lf 66526426882073) (lf 8523595838))))) (node (node (node (node (node (lf 286739) (lf 140754603065534) (lf 286739) (lf 286739)) (node (lf 2751766563) (lf 16644472952) (lf 2751766563) (lf 2751766563)) (lf 35738356244535) (lf 5973286937)) (node (node (lf 647175) (lf 3227943) (lf 647175) (lf 647175)) (node (lf 8560118009301034123400) (lf 138554169589866) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197695665) (lf 123709890961617)) (node (node (lf 118209782145171) (lf 11274616837) (lf 118209782145171) (lf 118209782145171)) (lf 8781505959783715651750) (lf 3837319128084159954952) (lf 136904835915977)) (node (node (lf 10805813397) (lf 11274616849) (lf 10805813397) (lf 10805813397)) (lf 106115288719513) (lf 16040730831) (lf 140203773485263))) (node (node (node (lf 172037) (lf 3162371) (lf 172037) (lf 172037)) (node (lf 56628540153895) (lf 117660227125306) (lf 56628540153895) (lf 56628540153895)) (lf 106115691405495) (lf 1117015867454570696)) (node (node (lf 270353) (lf 3309881) (lf 270353) (lf 270353)) (lf 129205167055019) (lf 13624713411) (lf 7181492323)) (node (node (lf 3246879176145877778440) (lf 15033171973) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 3959873587) (lf 8560262142083443753096) (lf 495454789460115498)) (node (node (lf 10805829787) (lf 15033171985) (lf 10805829787) (lf 10805829787)) (lf 9150449853405299277976) (lf 15101206733) (lf 15906513073))) (node (node (node (lf 1122313) (lf 3260685) (lf 1122313) (lf 1122313)) (node (lf 6715398561535624495238) (lf 139650862661696) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7084410014100092207262) (lf 68725987057693)) (node (node (lf 10403094675) (lf 3211601) (lf 10403094675) (lf 10403094675)) (lf 3984766962290204688420) (lf 1630279) (lf 59380607778852)) (node (node (lf 7969822186296669536392) (lf 10200743943) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638307581975) (lf 1679437) (lf 8389500973)) (node (node (lf 87046200935750735069642768) (lf 105563317338136) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 104466222637210) (lf 50583038361620) (lf 2072757))) (node (node (node (lf 630829) (lf 3277079) (lf 630829) (lf 630829)) (node (lf 97318121824421) (lf 15034171488) (lf 97318121824421) (lf 97318121824421)) (lf 292766964886405152) (lf 69825498701855)) (node (node (lf 30238650343447) (lf 3285391) (lf 30238650343447) (lf 30238650343447)) (lf 7449485359) (lf 127007486189767) (lf 1071984270166769830)) (node (node (lf 837756402579759250) (lf 1785863) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953558569) (lf 15906513101) (lf 69826438291535)) (node (node (lf 1335331) (lf 14631108648) (lf 1335331) (lf 1335331)) (lf 106115557187757) (lf 14430027926) (lf 17249050861)))) (node (node (node (node (lf 1204357) (lf 17249067257) (lf 1204357) (lf 1204357)) (node (lf 99517145063587) (lf 105565330604086) (lf 99517145063587) (lf 99517145063587)) (lf 35738356211759) (lf 66526963769369)) (node (node (lf 1302673) (lf 3260715) (lf 1302673) (lf 1302673)) (node (lf 58827831894059) (lf 139654889193596) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933595480224) (lf 123709890896033)) (node (node (lf 7896026205551422750854) (lf 12214255621) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11215841098488869093392) (lf 128107132035271) (lf 16712016041)) (node (node (lf 14832607389) (lf 12214255633) (lf 14832607389) (lf 14832607389)) (lf 136901614297241) (lf 1071971074416656582) (lf 9372022478413690945710))) (node (node (node (lf 1220741) (lf 3227907) (lf 1220741) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 128655343566906) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691372719) (lf 1117015867454455960)) (node (node (lf 1319057) (lf 3309887) (lf 1319057) (lf 1319057)) (lf 1053944579064422562) (lf 4899512387) (lf 7181459491)) (node (node (lf 101715094462613) (lf 15704342533) (lf 101715094462613) (lf 101715094462613)) (lf 3959840787) (lf 113813212455107) (lf 130857723322570)) (node (node (lf 12819095707) (lf 15704342545) (lf 12819095707) (lf 12819095707)) (lf 34638576115755) (lf 680003) (lf 1153052362330144976))) (node (node (node (lf 79791760605864921497911300) (lf 3211535) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 126457259802696) (lf 26940786663461) (lf 26940786663461)) (lf 9371810785588483047582) (lf 123709890977997)) (node (node (lf 1677893651) (lf 3277149) (lf 1677893651) (lf 1677893651)) (lf 15906218155) (lf 56630151028807) (lf 495453140528414790)) (node (node (lf 1270031589472165906) (lf 1474567) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 279253966913847318) (lf 5436448837) (lf 15906726061)) (node (node (lf 123705863954589) (lf 123155503644696) (lf 123705863954589) (lf 123705863954589)) (lf 1548349) (lf 52232641470487) (lf 17249018073))) (node (node (node (lf 1679505) (lf 3178785) (lf 1679505) (lf 1679505)) (node (lf 101716705222823) (lf 16913219708) (lf 101716705222823) (lf 101716705222823)) (lf 141300197744829) (lf 12913288357932668928030)) (node (node (lf 47832447049751) (lf 3187075) (lf 47832447049751) (lf 47832447049751)) (lf 7449468967) (lf 127008023044291) (lf 7047274569)) (node (node (lf 2214830107) (lf 15435874311) (lf 2214830107) (lf 2214830107)) (lf 66524279136297) (lf 8707854109071898132676) (lf 16040943847)) (node (node (lf 6644080675) (lf 136350717116456) (lf 6644080675) (lf 6644080675)) (lf 103916399665309) (lf 8120901719) (lf 16980484285)))) (node (node (node (node (lf 1335431) (lf 17249050873) (lf 1335431) (lf 1335431)) (node (lf 810740302977712260) (lf 123157516910646) (lf 810740302977712260) (lf 810740302977712260)) (lf 69823350956063) (lf 123709622509721)) (node (node (lf 1433735) (lf 3309873) (lf 1433735) (lf 1433735)) (lf 10994736881380318609451) (lf 4765294659) (lf 1153045214430691488)) (node (node (lf 31337759301653) (lf 12885426181) (lf 31337759301653) (lf 31337759301653)) (lf 106114751783081) (lf 128107132035269) (lf 1925227)) (node (node (lf 4228128799) (lf 12885426193) (lf 4228128799) (lf 4228128799)) (lf 101716973658265) (lf 12396576851988690042896) (lf 16040927409))) (node (node (node (lf 73735) (lf 3350935) (lf 73735) (lf 73735)) (node (lf 127004935774371) (lf 109964048269376) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117023) (lf 14765744282)) (node (node (lf 1543675923) (lf 3227975) (lf 1543675923) (lf 1543675923)) (lf 4094009387) (lf 5167980613) (lf 6644342821)) (node (node (lf 119307817394327) (lf 16912449541) (lf 119307817394327) (lf 119307817394327)) (lf 103915996881045) (lf 129206375243971) (lf 130857655943338)) (node (node (lf 35736342749209) (lf 16912449553) (lf 35736342749209) (lf 35736342749209)) (lf 279256166205571098) (lf 6241804357) (lf 1153052362061512880))) (node (node (node (lf 7379454313395251101828) (lf 3326223) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727649128487) (lf 139651399532616) (lf 57727649128487) (lf 57727649128487)) (lf 35738356162593) (lf 139103053766813)) (node (node (lf 99516071190675) (lf 3277151) (lf 99516071190675) (lf 99516071190675)) (lf 12684992677) (lf 56630687948871) (lf 495452590436827174)) (node (node (lf 120407194837147) (lf 12482723847) (lf 120407194837147) (lf 120407194837147)) (lf 101717107859607) (lf 7315497029) (lf 16980484269)) (node (node (lf 106113677893785) (lf 138548666662936) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860077) (lf 423386749323591702) (lf 1153058409375531192))) (node (node (node (lf 1417373) (lf 3293473) (lf 1417373) (lf 1417373)) (node (lf 128105521160357) (lf 136354475212896) (lf 128105521160357) (lf 128105521160357)) (lf 106115691323553) (lf 53332690051105)) (node (node (lf 87421443301523) (lf 1089543) (lf 87421443301523) (lf 87421443301523)) (lf 12819243183) (lf 8486466157489704943750) (lf 57731273269289)) (node (node (lf 6241394717) (lf 16643981319) (lf 6241394717) (lf 6241394717)) (lf 66524816023577) (lf 7449747535) (lf 17114718439)) (node (node (lf 6644129827) (lf 12483723322) (lf 6644129827) (lf 6644129827)) (lf 106115557138589) (lf 53332287348761) (lf 69826438225983)))) (node (node (node (node (lf 1597603) (lf 17249018081) (lf 1597603) (lf 1597603)) (node (lf 30239321546787) (lf 138550679928886) (lf 30239321546787) (lf 30239321546787)) (lf 69823216672815) (lf 136904298930377)) (node (node (lf 1695919) (lf 3277107) (lf 1695919) (lf 1695919)) (lf 129204227498147) (lf 5033746499) (lf 843875)) (node (node (lf 31337759285257) (lf 14362001413) (lf 31337759285257) (lf 31337759285257)) (lf 11879686313) (lf 7969930299079227113608) (lf 495455339820105802)) (node (node (lf 4228112407) (lf 14362001425) (lf 4228112407) (lf 4228112407)) (lf 136902151184537) (lf 14027448521) (lf 15906709713))) (node (node (node (lf 1122439) (lf 3326217) (lf 1122439) (lf 1122439)) (node (lf 100617059360931) (lf 126456722931776) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866543) (lf 6510321741)) (node (node (lf 1812127763) (lf 3195211) (lf 1812127763) (lf 1812127763)) (lf 7315267629) (lf 918844288368394372) (lf 59380608024644)) (node (node (lf 119309428007061) (lf 139271) (lf 119309428007061) (lf 119309428007061)) (lf 34638441930775) (lf 129207314800843) (lf 7315742765)) (node (node (lf 53328528777241) (lf 92369177608216) (lf 53328528777241) (lf 53328528777241)) (lf 105016045559963) (lf 6241689621) (lf 679987))) (node (node (node (lf 237573) (lf 3277077) (lf 237573) (lf 237573)) (node (lf 3837174995301750325284) (lf 128657222615126) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 292768064666533936) (lf 53332690001999)) (node (node (lf 810733704834072708) (lf 3195245) (lf 810733704834072708) (lf 810733704834072708)) (lf 1433647) (lf 113812943986883) (lf 130857454854342)) (node (node (lf 102815008776339) (lf 13422362631) (lf 102815008776339) (lf 102815008776339)) (lf 101167352037526) (lf 14832738507) (lf 61030076833871)) (node (node (lf 7084274890716363292816) (lf 102265856147496) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 11658630518499585654812) (lf 14497276102) (lf 8389492796))) (node (node (node (lf 253969) (lf 3227941) (lf 253969) (lf 253969)) (node (lf 6789194545579406164104) (lf 136354877866086) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115557105825) (lf 436900847076180000)) (node (node (lf 118208171548823) (lf 1089553) (lf 118208171548823) (lf 118208171548823)) (lf 16040452267) (lf 3837319128084159971396) (lf 66527500509225)) (node (node (lf 10805813403) (lf 17046683655) (lf 10805813403) (lf 10805813403)) (lf 101717107974313) (lf 7449731143) (lf 17114718383)) (node (node (lf 11476983971) (lf 1786036) (lf 11476983971) (lf 11476983971)) (lf 7084401006900703232156) (lf 6510288969) (lf 17181958382))))) (node (node (node (node (node (lf 548883) (lf 17114710206) (lf 548883) (lf 548883)) (node (lf 3020234789) (lf 16912908412) (lf 3020234789) (lf 3020234789)) (lf 35738356244527) (lf 8120901657)) (node (node (lf 385055) (lf 3309863) (lf 385055) (lf 385055)) (node (lf 8560118009301034107016) (lf 139653681234026) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7121298999747529801888) (lf 141302345474265)) (node (node (lf 118209782210711) (lf 11275378728) (lf 118209782210711) (lf 118209782210711)) (lf 1450033) (lf 119310502125765) (lf 136904835915945)) (node (node (lf 12684894365) (lf 11275477032) (lf 12684894365) (lf 12684894365)) (lf 136902151184567) (lf 13893198023) (lf 140203773485231))) (node (node (node (lf 303109) (lf 3187075) (lf 303109) (lf 303109)) (node (lf 56628540137507) (lf 14631256122) (lf 56628540137507) (lf 56628540137507)) (lf 106115691405487) (lf 1117015867454570648)) (node (node (lf 401425) (lf 3178813) (lf 401425) (lf 401425)) (lf 129205167022243) (lf 13624729795) (lf 6913024067)) (node (node (lf 3246879176145877762056) (lf 15033475168) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 3691405347) (lf 1663051) (lf 131407546245323)) (node (node (lf 10805829783) (lf 15033573472) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 15101206729) (lf 17248886993))) (node (node (node (lf 40134926082057) (lf 3293453) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486285992611741450374) (lf 117661166649416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9371810785588751548590) (lf 8389369933)) (node (node (lf 10403111059) (lf 3244369) (lf 10403111059) (lf 10403111059)) (lf 11879686315) (lf 47833655337027) (lf 1892455)) (node (node (lf 7969822190145161576584) (lf 10201653272) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 279253966913945638) (lf 5167996997) (lf 13429788191944845393964)) (node (node (lf 87046201075363972919820304) (lf 109961363914776) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 855787295844155546) (lf 50583441014804) (lf 16913465524))) (node (node (node (lf 9887797121271134814212) (lf 3162395) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335525) (lf 15436824678) (lf 101716168335525) (lf 101716168335525)) (lf 106115691421881) (lf 69825364418639)) (node (node (lf 47830836387863) (lf 3309935) (lf 47830836387863) (lf 47830836387863)) (lf 3154468903) (lf 127008023060679) (lf 130857387475110)) (node (node (lf 981871590655615122) (lf 1785991) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953558553) (lf 14832738501) (lf 69826438291503)) (node (node (lf 2617548835) (lf 123156577386536) (lf 2617548835) (lf 2617548835)) (lf 106115557187741) (lf 1777753) (lf 17249050845)))) (node (node (node (node (lf 1335429) (lf 17249067233) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 109963377180726) (lf 99517413499043) (lf 99517413499043)) (lf 35738356211743) (lf 66526426767385)) (node (node (lf 1433745) (lf 3309867) (lf 1433745) (lf 1433745)) (lf 58827831861283) (lf 9445602264933327044768) (lf 123709622460577)) (node (node (lf 1253401) (lf 12214902838) (lf 1253401) (lf 1253401)) (lf 11215908654132681342992) (lf 114912455614601) (lf 15638012073)) (node (node (lf 1302559) (lf 12215001142) (lf 1302559) (lf 1302559)) (lf 106115288703145) (lf 1712209) (lf 16040960233))) (node (node (node (lf 1351813) (lf 3260675) (lf 1351813) (lf 1351813)) (node (lf 88859811120685952352403462) (lf 136351925076026) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691372703) (lf 121510733373595)) (node (node (lf 1450129) (lf 3350935) (lf 1450129) (lf 1450129)) (lf 1417261) (lf 5167947843) (lf 7315726435)) (node (node (lf 119307280507029) (lf 15704563818) (lf 119307280507029) (lf 119307280507029)) (lf 11289668611578869858322) (lf 120410416455883) (lf 130857723322538)) (node (node (lf 12819095703) (lf 15704662122) (lf 12819095703) (lf 12819095703)) (lf 2287666513556575436826) (lf 679955) (lf 1153052362330144944))) (node (node (node (lf 110512261243017) (lf 3244303) (lf 110512261243017) (lf 110512261243017)) (node (lf 31338833174565) (lf 128656283091016) (lf 31338833174565) (lf 31338833174565)) (lf 9371806279240076607646) (lf 139103322218715)) (node (node (lf 1946329107) (lf 3162463) (lf 1946329107) (lf 1946329107)) (lf 11879686309) (lf 56630687899719) (lf 495453140528414758)) (node (node (lf 1270046982634954770) (lf 1474695) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 279253416822489110) (lf 6241787981) (lf 139104127639757)) (node (node (lf 106113677910169) (lf 126454038577176) (lf 106113677910169) (lf 106113677910169)) (lf 35738222026797) (lf 47834326425623) (lf 17249018041))) (node (node (node (lf 1286277) (lf 3211553) (lf 1286277) (lf 1286277)) (node (lf 128105521160359) (lf 17047437438) (lf 128105521160359) (lf 128105521160359)) (lf 106115691389105) (lf 12913288357382309134366)) (node (node (lf 84022336846697872777953286) (lf 3219847) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 7449600047) (lf 127008023109831) (lf 7047274537)) (node (node (lf 4093878299) (lf 15436144742) (lf 4093878299) (lf 4093878299)) (lf 66524279136281) (lf 1695823) (lf 17114718443)) (node (node (lf 2886000675) (lf 138549740404776) (lf 2886000675) (lf 2886000675)) (lf 139100906021037) (lf 5973401625) (lf 16980353213)))) (node (node (node (node (lf 1597575) (lf 17249050849) (lf 1597575) (lf 1597575)) (node (lf 810742502000967812) (lf 126456051843126) (lf 810742502000967812) (lf 810742502000967812)) (lf 69823216705591) (lf 136903762043081)) (node (node (lf 1695879) (lf 3162419) (lf 1695879) (lf 1695879)) (lf 102816082665643) (lf 5033730115) (lf 1153045214430625952)) (node (node (lf 18143619768329) (lf 12885991488) (lf 18143619768329) (lf 18143619768329)) (lf 11879702697) (lf 128107668906181) (lf 61030211084363)) (node (node (lf 6375612447) (lf 12886089792) (lf 6375612447) (lf 6375612447)) (lf 136901614280857) (lf 12396644407632502292496) (lf 17248936145))) (node (node (node (lf 188423) (lf 3178761) (lf 188423) (lf 188423)) (node (lf 100617059377319) (lf 117660629778496) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309487) (lf 120960977551514)) (node (node (lf 1812111379) (lf 3260743) (lf 1812111379) (lf 1812111379)) (lf 7315234859) (lf 598085) (lf 7315726405)) (node (node (lf 119309428007063) (lf 16912523388) (lf 119309428007063) (lf 119309428007063)) (lf 12148056213) (lf 129207314784459) (lf 1941613)) (node (node (lf 53328528793625) (lf 16912621692) (lf 53328528793625) (lf 53328528793625)) (lf 270248416591036442) (lf 6241804309) (lf 1153051262549885104))) (node (node (node (lf 237585) (lf 3178773) (lf 237585) (lf 237585)) (node (lf 26940786647049) (lf 14631485526) (lf 26940786647049) (lf 26940786647049)) (lf 35738222010401) (lf 139103322218701)) (node (node (lf 99516339626131) (lf 3318163) (lf 99516339626131) (lf 99516339626131)) (lf 15906218149) (lf 98530627489893313900199942) (lf 131407277777063)) (node (node (lf 102814874558611) (lf 12483354682) (lf 102814874558611) (lf 102814874558611)) (lf 105015642742935) (lf 7315628109) (lf 1135037413930401964)) (node (node (lf 123705863938201) (lf 139648178307096) (lf 123705863938201) (lf 123705863938201)) (lf 68723570860061) (lf 396364601467912214) (lf 2072701))) (node (node (node (lf 1679517) (lf 3326241) (lf 1679517) (lf 1679517)) (node (lf 128104447385737) (lf 138553498501216) (lf 128104447385737) (lf 128104447385737)) (lf 141300197744817) (lf 53332689952801)) (node (node (lf 100615582834835) (lf 1106053) (lf 100615582834835) (lf 100615582834835)) (lf 16040468655) (lf 1646665) (lf 8121032777)) (node (node (lf 4093878293) (lf 16644104312) (lf 4093878293) (lf 4093878293)) (lf 66524279021593) (lf 6375989323) (lf 16040911055)) (node (node (lf 3615787041520735256611) (lf 12886376512) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 139101174472885) (lf 66526426882121) (lf 8523726942)))) (node (node (node (node (lf 873787397950718084) (lf 17249018049) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56627600613411) (lf 139650191573046) (lf 56627600613411) (lf 56627600613411)) (lf 69823216672799) (lf 123709622395033)) (node (node (lf 927837191354318982) (lf 3309875) (lf 927837191354318982) (lf 927837191354318982)) (lf 129205167038635) (lf 5570617411) (lf 876643)) (node (node (lf 2066179465188917542920) (lf 14362386518) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 12953460909) (lf 8560226109437932765320) (lf 495455339820105770)) (node (node (lf 6375596055) (lf 14362484822) (lf 6375596055) (lf 6375596055)) (lf 136901614182553) (lf 15101206735) (lf 15906709681))) (node (node (node (lf 1237127) (lf 3178765) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 128655746220096) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866527) (lf 8389402717)) (node (node (lf 3422740499) (lf 3244363) (lf 3422740499) (lf 3422740499)) (lf 4094009381) (lf 109964384813188) (lf 59380608024612)) (node (node (lf 6789122479188201341064) (lf 1187847) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638307680295) (lf 129207314768067) (lf 68726792478797)) (node (node (lf 53330676293661) (lf 12080840728) (lf 53330676293661) (lf 53330676293661)) (lf 103916399583387) (lf 50583441129540) (lf 6577340466))) (node (node (node (lf 630789) (lf 3162391) (lf 630789) (lf 630789)) (node (lf 3837174991453258285064) (lf 136353804124246) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 292768064666533920) (lf 69825498701911)) (node (node (lf 1237015) (lf 3342701) (lf 1237015) (lf 1237015)) (lf 3288719403) (lf 118210990497987) (lf 130857454854310)) (node (node (lf 120407194820755) (lf 13422878792) (lf 120407194820755) (lf 120407194820755)) (lf 855785096552431766) (lf 15906480331) (lf 61030076833839)) (node (node (lf 8264866511433774596240) (lf 105564391079976) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 11658900734477227884572) (lf 14497276054) (lf 8389361724))) (node (node (node (lf 385041) (lf 3309861) (lf 385041) (lf 385041)) (node (lf 8560118009301034123428) (lf 138553901154406) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197728433) (lf 436900847076114464)) (node (node (lf 118209782161559) (lf 1187973) (lf 118209782161559) (lf 118209782161559)) (lf 12819226791) (lf 3246987285079943315464) (lf 16712016103)) (node (node (lf 10537361557) (lf 17046757502) (lf 10537361557) (lf 10537361557)) (lf 101717107974297) (lf 7449862223) (lf 140203773485287)) (node (node (lf 93469629776035) (lf 15033860192) (lf 93469629776035) (lf 93469629776035)) (lf 9298023808194401632412) (lf 8120967257) (lf 140754603065534))))) (node (node (node (node (node (lf 548899) (lf 17249067261) (lf 548899) (lf 548899)) (node (lf 10773096719422698307588) (lf 17047126142) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 35738356244511) (lf 66526963769417)) (node (node (lf 647199) (lf 3162411) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 138555109113976) (lf 1400875) (lf 1400875)) (lf 9445602264933595545776) (lf 123709890961569)) (node (node (lf 6715326495144419672198) (lf 1474565) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737416622121) (lf 128106595147973) (lf 128108608430249)) (node (node (lf 14832378013) (lf 1474577) (lf 14832378013) (lf 14832378013)) (lf 101717107875993) (lf 16040714443) (lf 140203773452495))) (node (node (node (lf 565253) (lf 3195139) (lf 565253) (lf 565253)) (node (lf 56628540203047) (lf 123157785346106) (lf 56628540203047) (lf 56628540203047)) (lf 106115691405471) (lf 1117012018962432152)) (node (node (lf 663569) (lf 3277117) (lf 663569) (lf 663569)) (lf 837765199746654370) (lf 111063963566275) (lf 6913024035)) (node (node (lf 88520954929301) (lf 15435874309) (lf 88520954929301) (lf 88520954929301)) (lf 3691405331) (lf 1486230763086635074) (lf 130307900137643)) (node (node (lf 12819112095) (lf 15435874321) (lf 12819112095) (lf 12819112095)) (lf 34638710399027) (lf 8265082710607389065360) (lf 17248886961))) (node (node (node (lf 79790579942186610048679940) (lf 3326221) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322024707295297670) (lf 14631370824) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371810785588751548574) (lf 8389369885)) (node (node (lf 84672462880915) (lf 3342673) (lf 84672462880915) (lf 84672462880915)) (lf 11611234469) (lf 56629748359235) (lf 61029808365639)) (node (node (lf 7969822190145161560200) (lf 11274616839) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 279253966913945622) (lf 6241755211) (lf 16980484331)) (node (node (lf 88521357631641) (lf 117657945423896) (lf 88521357631641) (lf 88521357631641)) (lf 103366643761306) (lf 1761367) (lf 2039929))) (node (node (node (lf 1286289) (lf 3195163) (lf 1286289) (lf 1286289)) (node (lf 92919941079177) (lf 15705260138) (lf 92919941079177) (lf 92919941079177)) (lf 106115691421873) (lf 69825364418591)) (node (node (lf 47832447000599) (lf 3342703) (lf 47832447000599) (lf 47832447000599)) (lf 7449468971) (lf 118211393151171) (lf 1908841)) (node (node (lf 981886983952629915) (lf 15033171975) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524816023607) (lf 15906480325) (lf 13503516619794991923246)) (node (node (lf 2885984291) (lf 126455112319016) (lf 2885984291) (lf 2885984291)) (lf 139101174472891) (lf 6510288983) (lf 141304224653533)))) (node (node (node (node (lf 1597573) (lf 17249067201) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 117659958689846) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956087) (lf 123709622509769)) (node (node (lf 1695889) (lf 3178801) (lf 1695889) (lf 1695889)) (lf 10994520702001000833058) (lf 9445602263833815416992) (lf 1153045214430691536)) (node (node (lf 18143619768341) (lf 12482723845) (lf 18143619768341) (lf 18143619768341)) (lf 106114751783085) (lf 128107668906183) (lf 136904835670185)) (node (node (lf 2214846491) (lf 12482723857) (lf 2214846491) (lf 2214846491)) (lf 106115288703129) (lf 53331750412361) (lf 17248936169))) (node (node (node (lf 1613957) (lf 3285391) (lf 1613957) (lf 1613957)) (node (lf 96218610196643) (lf 138550948364346) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117047) (lf 14765744330)) (node (node (lf 1712273) (lf 3162439) (lf 1712273) (lf 1712273)) (lf 3288703019) (lf 565315) (lf 7315677253)) (node (node (lf 88520954929289) (lf 16643981317) (lf 88520954929289) (lf 88520954929289)) (lf 12685090997) (lf 129206509478091) (lf 1071986469458493610)) (node (node (lf 855771900802187414) (lf 16643981329) (lf 855771900802187414) (lf 855771900802187414)) (lf 279256166205636650) (lf 5839151171) (lf 1071986469257216176))) (node (node (node (lf 6198790635083801870468) (lf 3260687) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 22542605918217) (lf 136352864600136) (lf 22542605918217) (lf 22542605918217)) (lf 1581121) (lf 123709890977949)) (node (node (lf 1946361877) (lf 3211615) (lf 1946361877) (lf 1946361877)) (lf 12685025453) (lf 56630151012419) (lf 468430992672604198)) (node (node (lf 87421711769747) (lf 12214255623) (lf 87421711769747) (lf 87421711769747)) (lf 105015777091751) (lf 7315529805) (lf 139104127639725)) (node (node (lf 123705863954585) (lf 128653061865496) (lf 123705863954585) (lf 123705863954585)) (lf 35738222026781) (lf 52232641372183) (lf 16712016089))) (node (node (node (lf 1417349) (lf 3244321) (lf 1417349) (lf 1417349)) (node (lf 97318121808009) (lf 126458870415456) (lf 97318121808009) (lf 97318121808009)) (lf 106115691389089) (lf 1843297)) (node (node (lf 84023517438318590189256710) (lf 57349) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11879702699) (lf 7896134315035445444742) (lf 66527500755017)) (node (node (lf 2214830101) (lf 15704342535) (lf 2214830101) (lf 2214830101)) (lf 35737953443865) (lf 5436465223) (lf 16040943823)) (node (node (lf 3422871587) (lf 139649252048936) (lf 3422871587) (lf 3422871587)) (lf 139100906021021) (lf 53332287348809) (lf 1153060608667254972)))) (node (node (node (node (lf 1335443) (lf 17249050817) (lf 1335443) (lf 1335443)) (node (lf 810742502202318980) (lf 128655075131446) (lf 810742502202318980) (lf 810742502202318980)) (lf 69823216705583) (lf 119311441666201)) (node (node (lf 1433759) (lf 3195187) (lf 1433759) (lf 1433759)) (lf 129204361732267) (lf 5570601027) (lf 1153045214162190496)) (node (node (lf 18143619751945) (lf 13422362629) (lf 18143619751945) (lf 18143619751945)) (lf 12953460911) (lf 128107668971721) (lf 61030211084331)) (node (node (lf 2080595991) (lf 13422362641) (lf 2080595991) (lf 2080595991)) (lf 106115288604825) (lf 114912858317001) (lf 16040730801))) (node (node (node (lf 319495) (lf 3211529) (lf 319495) (lf 319495)) (node (lf 127005338443943) (lf 14631305280) (lf 127005338443943) (lf 127005338443943)) (lf 105015911309471) (lf 14698496154)) (node (node (lf 3422724115) (lf 3342663) (lf 3422724115) (lf 3422724115)) (lf 3288703013) (lf 630853) (lf 7315726373)) (node (node (lf 88520954912905) (lf 17046683653) (lf 88520954912905) (lf 88520954912905)) (lf 846777897163456660) (lf 120410416439491) (lf 8389501035)) (node (node (lf 53330676293663) (lf 17046683665) (lf 53330676293663) (lf 53330676293663)) (lf 279255615845777434) (lf 5570600981) (lf 811091))) (node (node (node (lf 368657) (lf 3195157) (lf 368657) (lf 368657)) (node (lf 31338833158153) (lf 123159664394326) (lf 31338833158153) (lf 31338833158153)) (lf 35738221944865) (lf 139103322218653)) (node (node (lf 99516339658901) (lf 3342687) (lf 99516339658901) (lf 99516339658901)) (lf 15906349229) (lf 98531217785703672605851654) (lf 128108608413863)) (node (node (lf 120407060603027) (lf 12885426183) (lf 120407060603027) (lf 120407060603027)) (lf 104465954168998) (lf 14027432139) (lf 1957999)) (node (node (lf 123708011454621) (lf 12080971816) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311917) (lf 423386749323493398) (lf 68726792364093))) (node (node (node (lf 1679533) (lf 3178789) (lf 1679533) (lf 1679533)) (node (lf 101716705222793) (lf 139653010145376) (lf 101716705222793) (lf 101716705222793)) (lf 141300197744801) (lf 53332555735073)) (node (node (lf 118207768879251) (lf 139269) (lf 118207768879251) (lf 118207768879251)) (lf 11745452199) (lf 44535120453641) (lf 8121032745)) (node (node (lf 6241361941) (lf 16912449543) (lf 6241361941) (lf 6241361941)) (lf 11511056563710617518104) (lf 7449731147) (lf 16040911023)) (node (node (lf 11208532131) (lf 13423247432) (lf 11208532131) (lf 11208532131)) (lf 139101174472877) (lf 48934106505241) (lf 8523726910)))) (node (node (node (node (lf 1089541) (lf 17248821441) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 105565599039546) (lf 30239724216359) (lf 30239724216359)) (lf 96111964126363120197550110) (lf 136904298930329)) (node (node (lf 1187857) (lf 3178809) (lf 1187857) (lf 1187857)) (lf 102816082649251) (lf 3615931174303144902723) (lf 811075)) (node (node (lf 3246879176145877778452) (lf 1785861) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 12953460905) (lf 8560262138234951729288) (lf 495455339819909162)) (node (node (lf 6375858207) (lf 1785873) (lf 6375858207) (lf 6375858207)) (lf 9150418326558640242840) (lf 123709085556937) (lf 17248919761))) (node (node (node (lf 1368199) (lf 3195149) (lf 1368199) (lf 1368199)) (node (lf 127005875298467) (lf 136352327729216) (lf 127005875298467) (lf 127005875298467)) (lf 140200551833775) (lf 6510321693)) (node (node (lf 5570224147) (lf 3342667) (lf 5570224147) (lf 5570224147)) (lf 7315234853) (lf 112163408068740) (lf 57181181870116)) (node (node (lf 7969714099905612644488) (lf 1105937) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638307680279) (lf 981897982156300482) (lf 68726792478765)) (node (node (lf 53330676293657) (lf 100065759117336) (lf 53330676293657) (lf 53330676293657)) (lf 105015911211163) (lf 50583441129492) (lf 2072825))) (node (node (node (lf 368669) (lf 3211543) (lf 368669) (lf 368669)) (node (lf 3837174995301750325256) (lf 138552827412566) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 292768064666468384) (lf 53332690001951)) (node (node (lf 30238247673875) (lf 3162479) (lf 30238247673875) (lf 30238247673875)) (lf 3288719399) (lf 127007083520195) (lf 1071984270166769830)) (node (node (lf 120409073901723) (lf 14362001415) (lf 120409073901723) (lf 120409073901723)) (lf 104465886920854) (lf 14027432133) (lf 69826438324303)) (node (node (lf 8265006124671624773776) (lf 109962437656616) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 11658900736126696652828) (lf 118761685827734) (lf 68726725247036))) (node (node (node (lf 647185) (lf 3162407) (lf 647185) (lf 647185)) (node (lf 8560081976655523119240) (lf 139653412798566) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728417) (lf 436900846807679008)) (node (node (lf 100615985488019) (lf 10200743941) (lf 100615985488019) (lf 100615985488019)) (lf 16040452263) (lf 3837319124235667931144) (lf 15638257865)) (node (node (lf 12684861595) (lf 10200743953) (lf 12684861595) (lf 12684861595)) (lf 136901614297269) (lf 14027448523) (lf 131407411994831)) (node (node (lf 1351717) (lf 15436513382) (lf 1351717) (lf 1351717)) (lf 9298023808193998979228) (lf 6510288921) (lf 17181958334))))))
set_option maxRecDepth 524288 in
private def p2455857 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19742e8483d907a01925e8c3cb0fb92f3e141823913192f3639b87d8875326d44d6873707522f1e4d288258c7a1f621d4c9b5135a2f1c3e589b10752267430789990d3a1cdc3efc6f517790ea61d486e70fbe26b44da80af015a01ac03487550f5e1d5c57385250c5e26821d4c7df135a26d447c809f0b521a7439b86bb0d7a1ef43ec87db096e0af40f4864713420194317883d0a4a20945738721110e0ea45e5c2e7051d208e4128822979310041e5848a978f1f7c05780ab0d292f1626685d08fbf26b44da85e5127a23e404f806b00ce18e432c868517822664307861d133a26042d48bc50d3a1cdc2de85bf096e12bc06780cb0f7a1af43ef81e9057a2ac25e2c9b5015e02b45e24bc1815e02b45e08bc58dce1ed45e1c7350fb12f064d6869d177f1cdc5dec4b50d752eee044876710a2235447248b991d622e25dcc4a30ab212fa5dbc381176b08e41414b1387f22c4a5d9c777047a1b725d8c38106ad2ebe2768b80975b15a403c86570ea92eae2758bab0db6178c3bb8775020a02725d5c01b09d61b6c370877704852ea62b284be974f1ddc3d94ba580d201ac05787550f692e8e022812497432e8452586f913cd2e8637586ed13bd2e7e31b862f0bc603143298162973b177428485e2973706940d6848a9587194c5614b998b0e15fc3d94b978862200e3bd8802972b10bc3ff4b93872e07640a24b918c3a1a5a5c7c4e30db52e3637f86dc97170c7c2434b8984162e1e1178280970b08c41ad4b8389c217825c0c7750db52dfe3ab87f496fb08643724b7b8bd62cba5bcc4c30dc92dce10c83449693105459c4b418e6e24aa58dc2e308c12c0620787f691a71db457148a98cba214e20787f889fb022420f884f11c622a202ec4cd0d9500065a08b2f160224bc429890b00ba244c06e890706f20d6c0008375120608e4493805b8dd22c22000c8531216017448980dd120e2c7c217893708022d0402d88f70046008400088ef0ff204940ce88d301e2071442e88eb10d5017602e8b01125e0dcc48d8b4101ba2dca02ecb01125e0dcc5a080230042017449b8125037e2034491405d960224bc1b9885312362d0406e805d11ee009c0118021000223bc0928191037e03c4491885d104a23042ee860f122e178c26184fd0b2a2bd62b88b4890a703745a08b01125e241c4298af506da246c0118021024a06c45938b1b12452dde1c68b329637009c011802116352dd620087fe96330e3458c48cd91d623325b9c0270046008409281b1037e248c58dc5dd0c1e171448b86390bc61a54261858d09f9214e483891b10a62bd44898b41163624dc4088b2712452dbe1898484964f009c0118b269637241c4898b1b103e248a58dc02100462c04497836d168204940d8802511a61fe43fa8401068610543ab890f07c22dc44818b1b04ba2dbc49386e70db52dc61c6831f09092dbe01280211636097449386fb09ca245a469c027004619cc2e248539602038c5a0892f06da009c0118021024a06fc49185c10f76214c406893690a723dc477840f0fee1fe41a2857d0cd20bac46b8833811220cc429482f909e20bc469866896db100459c4b6b82c218da5a0c5ed01ba2d0448d4b698ec61fd25b3c7510f692d163a88b4496cb10bc58f4b638d361ef25b0c69b0d952d7e2668b5d8d361b3a5adc42306b12d6611c86dc96af10e41e14b558f0e1fea5a9c4e50db52d4611c8b10969f0bf404e4b4d89861b2a5a5c6610cfe2d262b987f4968f183c2ee4b458ea601e25a1c36d02492d062f285dc967f13942f046d38eb21b4a59ec32306892196475886496771fe42be87f690cf23b44334b398cba1fe259bc5d1166b15ec3fa4b33863e1232597c02700462cba598c6a30d992cbe2d485c0965b0f443ee4b2b8a7618da594c3e707852c9e31e85c4964b13ac2f14b2384720d6a590c42915552c7e1bc8358963b169434b4b1b8de20094010825c96330c7c2474b178866200a58ac53d0c6d2c4e1fb807896230dec1ad4b0f8986178a586cb09124d2c2e26586ca9613009c012869b0d7d2c1e17587f6960b10041af488391d2220a581c92f16031f044834aff904a21940a54afd89a617442be86ca95f7139437048b391d222ca57cc7730f652bde307869695e7009c0108af295eb1f0c4994af389fe15bc2814af18c1e1782445c86911c6222a577c4b50d7d2bb634d86bc95d70b741474ae58b122b92574c76b0e652b9e34e87370e352b96180809c95c7202c3fd4ae18a7a0a9400e4adf8d3a1c8a56ec2230d992b6e3bc8ad9900e1fea56bc0eb01d22b56112822715432a840044ad382a20f0a568c43d10092b3e0b08632959b12bc35d4acb81ce0d1a564c22306892b1e2b4872a958b209c0044ac38ca201e2560c43b07912afe396873305ae157403c4abd85fa07f255dc065038620fc476886c9573212c55bc065156b20a441f482390460022559c53d0e612ac60048065104623ac41e4aaf909223ac460474f8d9e29ba3a6c74f0e9a01e2556c53b0c5d2aae1f083c2955310543fb4aa789ca176a552c4b514912a8e29b84a68fcb1f943ff4aa18112209c476884a953f212c0444a9d81fa177a54dc4e504721b8254cc7c313f92a5e505837113b12a5654a8a570c0e291254ac5f10bea2922549c9f115230d9c4fa4a8d951a2a3e2fe85eb14ad2a3652e85e714e5) (q (ReplayFast.packedGroup 6 0x1aea2b1c7ad0ac61eca684c4c30bb5209e41380089a0f18e43174d0581ba130c2f04ab580ca2ad44484d038d361b2c3de849d09a9340617082df068933fe15183c099fb0f2c1e04cfb86921eec2ea4cf9818605f406d4cf783f2085267ac04d027933ce0fd83c099e3130c36d4cef8efa2012676c7570db533ae2728ce98c2e176a673c2250d4e1b32672c7590fe92abe557808899c70a941e04ce18c2e177266fc60f0bb533763ab880499b3130c66c4cdb834605ec0ee4cd199a21b2a66cc58d0a35335e1e587da99ab139c2ed4cd38e8e1f12668c7b70ba9333e40f85a50f65333610c8ccb8d361b32664c3c9078205fc55f4cc787c21212457c8eb115d331611c8356998708e45d84cc1864610541d84cbf95521fdc65ec4091415111e11f835e888b111c04b8444997713342eb4cb981ce175a65bc6430fba05c433d4cb5883a32ce33387f8996310dc57246578caa195c03c43fb80ea01dc1fd4caf8bce306a656c6e90d9d32ae21680f906b132a635187bc994f28ac1e88a3c994b158c2d34bbd8d362ef2651c3231943100c1a24b4f807e2d3a64fc77b08761ff264ec3150ef61eca64dc9650139326622087fe992f06b42f14c958d361a7453c484991d62122649c4a30a8132464d48c8d97aa26d461689b1107e18e42d485eb0b7a12d44cc87d919131bfc63448df91d6237a638c08901da213c471886298ab10e41af4c4384321b3a61bc63916592f9e05780a90986133462a4bc18b9e1402570c6390fb120fe41f884b985a26c241fc99d17aa20fc42585e50bba03f43028980909726d4425883f00ce01ac32c8bc10c721f643ee82c10e6a268447e89410d0a207c2ee85db132a040c07e8b2d1302264457084eb09ca00744cc81e3096a1d042de8be70b892b8626189a90dd226a434d89b911fa250461b86cb0eb226b43958ae10e5930de4d4875716c1212e5e089b9136a268405780ad0156023403388fd1282023c03586390fb21f7439a884b07961ec43da89a90f161d5c37387f70802122c4ca8b2d186e2644316816107820a9400e86590d361a5c365860f09861304253483f978226e44da8639131a20fc05780ad01561f643ee873507961ec43ab87f70802103c621484b815e02b439a87b10ed61cdc4d6483f931a2f044dc806700d618e4646883f0cb21a1440f85dd0bb6265406e84e5081e266430083470f76307a41fc98d178226e44da8639135232242078995103e269437487d90fba0b041e5898d082a2644207899508361074200893d013e23e434d874118e21d8c3f980891096212447688eb107e230403281710cfa19ec303859298e302b40558485131a1b343658223098626142f1839718e1323e351875915b93236033806b06ce1964645c81f1329322664480dd00ce01ac2ee86850cb132265e089b50f8e023404586391912265422588210d0a17744c68367165a26443ee83cb131231c41a589a9015a02ac0548219044626141c9827b066a051a644c06700d6207c32c4b7d8eae2df2626c76b0751308620087f697832f044038c21185e31bc3fd89a90eae313436584c3190f0ea42ed4c8581ba178a5e0c9b5190a02bc0558639101a1a5c3fd860f0eda2f044cc4c8580ce01ac32c4c83930203f44c64c81896a13ea63fc01909d6041c2f14c7d8efa1fea63dc69b183330643954c798e6a31de3ab872c98eb12d42e24c73872e1212638c08b1282041c06283c298df201c636c7730ff531ae05780ad0eae1d643d887471359314e62985dc98d302bc05687350e6e1ebc3b589ac98cf08cc36e4c65808a0972631c7570fed30de2008409186d318626185d098bf10243fb4c5d86861b4256bc34715ae0d12426c84d0111316e26685d498b3037409e4c2f815e02b43738c2e98af1d5c3d84bcf86ea2f3c4c2480990122e52603c01902c2301a62ac51b1331314e06e834698a32f442424c4f935a1db43d84c4d8ee61db44d486a31359312e37f869b13512fbe34d8bee98931f7420083cb0909311e05580a901fa0e2c0a24c458d461b2a621c48b13291146228867a9857182c6154c418dfa1eca61fc7350d7530f605780a909ca1c0c30a852098771a6c56e4c3981fa0e0c0a24c378786264261ac5a9178930ce05780a9011e250403588fd09e612fc28e4c31815602a41b08373028a2602617c7b30ee61ba44d44c2d8f822622615c1bf0cf530a63e089b0984f17ac612c5a90ba5308e07385d2984302bc056876d0e8e1ec260fc4b50b79307631c8694983716a42de4c198eae1b2a60bc0ad01520e245da4c1589861472609c4010ff130463ab87fa981f1bd45774c0d8b5216fa5e7c0ad01520d841b68bce981708fc3724c09847e1b82603c5410c6d30163ac86ca980719743fa4c018b5218f42df4bff86460d1a5fec0ad01520e241424bfb8eb21b325fcc379091d2fde25986ba97eb12ac26284fe97e716bc4114bf188060d1a5f7c2230d9d2fb62d585ad15612fae34e8739096e1aea5f4c25502492f9e2d58be297cb1cdc3ed4be3927a23e404f80cb019e2ac2562c3230f79209e4768826905320a42578ac497c306f455ccab901112f7e26185d495f302bc056806b00d21dcc57c87550f5d2f7615e82b708c52f6e391871d0a92149a5ecc75916012f5e0db840d08c10ea61d48bd58f86262257cc0af015a201c57c4bd38b52) (ReplayFast.packedGroup 6 0x19e260bc98d1302305c4ce4dd9896a1b0a445c14b11160a426ebc69d14b5375614d872c9ba706dc22e4dd1802a004401f4dcf808a097a6e6c11704bd372e2c88dc9808a140a6e3c69d0e721c726e2c7610fed370e3b586da9b83152c3404dbf8c7e18ec55b45b78f6e16dc35f4dbd8b5616b44114dbb8c76369a6dcc4090ff136de426886101e136d63a2806511b9136624984d89b67269c4b58ab89b6301146d7c1bf024536b607e85dc9b5707043404da9844208745504da78b2219e26d2c3831b4703f41ac4da184c2097c0f2822c9b3f0c1c55c4d9d882a0d1a6cdc58909dd36662c085a6956b106420b8ab885872ad41864289840a0f3418482890585365e42c88409b2b155441e4d93814e028c33f4c9b9342326a6c8c4af09ad0b0e39d82c29b1f21844264d8d838220c44384d8b8c76362625b85bc9b0f1a6c5324d8593ea0dc44eb4d8393ae0dac4f84d8194da298c32e8a549aff100c6bec3d108b535ee1528cc89af32f944784d779aee27641ba89be9aef0db41b589ba9aeb128c31a4d738e6e285a6b8c375008a09826b7c6f713dd35b617d82ff03f935ae11e86e49ad30a9468c872c9acf34643954d658dfe1b6a6adc041007a177a5fdc6a317f532f665e8d5a9ac7102420a8a0a997b1fe46aa8cbc9abf357c6b0c7371509357e6ab8a849abb325439b86ba9ab7287c4298a089ab323c46abc69d0d75355620a87f897df27bc53f8bef143925f63c787990e5525e64be897880a702a40294d53802e0bdc1538069002135464e480e7142125f64be8a570bf2272a652c10306b12ca6162872c92fb17c430589c692f329cc52e85f313a125d64fe89f90be2280a4b8c041007e1b924b6c69b044625a63de86cf0b9b17341a4496583f60d5a4b0c53d094d0b2e39582cb0e6525760df836f08c52566191840306c62b224aac20515d925462f48c34803b247400e494d922a25424a4c90d129924d649a8948928b24944a249419262250249fc939127d23c649688f091db246447648eb921223aa474c90111d1238e49488e291b7241446d48d592222352464c921119123f62118b28813b23f404e48bb91fa22ea45ac8fb116900ee014803a806323cc01848ad803e22b247ac02d1949014e0148052809f00a4027405180520142024c0a10091011e050804680970284025404980660122023c033008d012e019804a813b23d404e4015802a0272009c01301390046008809c803b258400e495192b200724a6c951003925264bc801c928b25a400e494192ea007249fc97d003923c64b8801c91db257400e48eb929a0072474c9450039238e4b6801c91b7252400e48d592aa0072464c965003922ee4a0801c916b24fc00e409381260072048c09100390106020801c807f00fc00e403b80760072018c031003922b6478801c812b025400e403d807a0072032c8ad00c90026456800890eb22b443a483b915a20ea044c8d5011121ce46a88729087238c421483191c620c2416c8e31059227647188b4909f23a4427482b91d220aa43dc8e910f52186474886090b323a442c483991d220e244ac8ed1129226e47688da913323b4464489791da22ea444c8ed111121e6476887890af23b442b485191d62142443c8eb110d21fe475887e90bb23ac42e432d91360cb244ac8970659214644a832c909f22641964847913a0cb2044c8510111210e427808880cb211c032484190820192418c84300c900264188008905b20b4004482b905600226a5c36d1a9532ee2fa8cba977b1bac5de4bab802a2eaa56ac03715a931fe00a8c7e9a9f1a6c6564ba5815a2e92369c6a30da532c60208cb099ef0e0c6554c2f900e30ba5cbc80f172d03be01a80ee861b0294186430b814a0c2a0e0c0a30381071605181c48387028c0e14207804a081a078c03501e103b601a80ec845700dc1154229806e08a2116c0370459135601c84d489b300e426c44d78072135a024c0210091011e01080468b2b029c2ca4593814e164a025c0210095034601180d0994b0b1c67b4c47815e329260bc619188d1c163828c16975300bc5d444f3808213ca277c04109dd13c602084f0897b00bc25e40538076014a2d3c0af0b4d036601580d881b700ac06d4321815a0c820edc0ab03b5013e01d804e83c302ac0f0405180760142575c2af15d5077605581dc95cb01045724107807a041a084c03d0211090e01f8242821700f40854217805a085a0efc0ab03bd091e01f8246848b00fc12244bf805e12fa25dc02f0975130601784c0842b00b410a4211805a0842109c02d0425336e0558cda99f300ac67c4c938ab2324a5dcc02f1771353630885da9a9717e4073834b068e08643dd8bdf97be1b8a6a4c20b041e0aa26a3c5f9184535160c5865900ee0ffa6a1c04d0289350627686e49a7f1a5434781d90c4d34f629d872a9a77074c2474d398f5a160c3da4b738eae2dcc36e4d378a761dfc3954d3599da1fda699c04d0a4134c629d858a9a5f13942f14d2d88361fda695c04d028d34a62c485e29a4f057c1e14d2584c61b72691c17b091134862c086da9a3f0a541814d1d83460f0a68dc5a30d2934663a4874b00f1345e14e83c0909321240444d1585960aa2668c4cd19a131162668c449a271a743b34d1185da0bac1a24d0f883a343633187f8905f20bc044484580ca23544224d0b8f6e))) (q (q (ReplayFast.packedGroup 6 0x1d0c4aa4d9d8646367272ac42b1c81394e3fc841708321f743ec86791bb60f4c2a78ab89ca30ebc1d9832b0295393e4c3894b120e105c54f8ab71c9b0f4c3a187da98a70c8c20a8c529c97368c4ba44ad895a27ea724c3d30fb9391e3d5872b1c8b155c2d34e438fba1f641e983d51b5538061e88dcd837e1172256c9fd13ae12b45018e011b9a1fe2720c9890022005400988ea9b9b27f44eb84ad140618f43ee83d507a61f6470087f713fa19744fc86610cc61cd44c3894b120e3734712ca9f0e822ada6e6c7570eca1d844ff8a010dfa3732700c40913ea10544f88385082e1064200863d130e252c48387dd0fb20f2c1e983d5091206c470085ff0e822adc54f86610cf5380620a89f10c7a26f470089f90cba179c33d44ad93fa18f42fe87dd0fb22cb46ed83cb07a60f544fa84ad16721fdc3fc89f90cc639026e6c72b0f562ebc5a98e2491cb17f431e8a9f109202247098ab7111e239400180070e7a153c2a9830d0ece1a042e286f11b523732720c757130e252c48387411c7e2adc4fb8a9f0eca37c44ff4dab9bb62124713886b0a9e36aa71fcde9096a1d041018e3d97da16f2256c7350bfa18f44c3894b120e0e942008419082e2a7c55b84ad0e7a153c2a98a010cf21a042de87f303621edc2d68e070916078c18e8317054e1cb43b589ff0de236a43664197832e02ec0a54e3b808a048a71cc19b0326048a71bc19f0cb62a7a71ac69b0dda1afa719c01311b538c600989409b4f19046d34e2f8bae174405f80ec9c5b02cc2d885d29c4f2adc7138a9e9c571d6453d4e298b1e19fa713c6611bb62bd43208d8d0cfd0006011802100020482712c5350b4d388e07e81429c4321a40a54e1f832619ea38cc7190521387631087030fa5386e38487d2966f199459b4e198cca2da26edc6611bb5340e4248d03153d08b64fd8a07140a08b43df8a029c2b12dc55c43df819e0492116c9871296241c4fe89d70bfa0f7c37b87f70ff22ce42be866313f208b44fa8d851052080c1028ded060e0bac2308b3d0cea27c46f781bf137937be70b80fd13ee178c25a84c309f537b62fe8849153e36fc70385bf0b7a12dc257883d019a209a414c9871296241c6f38a9f011223946f78ded137a06fc22e83cf079a377c06585b7105137b670b89f684af088c4f8422d93ae0f7c37b8b3913f217f41168203040a37b41ba8d8304ae26f407e85e30bba130c30b89f71c1b12d427f4ded8dee2ce44fc87f90cc61fdc2be8757130e252c4838ded137a384c3b282e305d627fc12f804513ee37c637f8b529bdb2ce44fc87f7131224246f682db0eca0bac4ff8b3d13e20e0c07e8cf71bf20d6a6f6cb3913f21fe433187f70afa17f44c3894b120e2a7c6df8e1713ee12d470385bc845b113c4eb83df0dee2ce44fc85fd13122424116836106ea360c4de80fd1c1a33dc2f185dd06b610ac30b8df513ee27fc34d8aee845b1bdc59c89f90ff2198c3fb857d0eae261c4a589071bce022411688e51bde27dc70b89bd1bda0c8c1a28223043238444ff4ded8dee379c331857d0bfa37b470a8df09c2f185c2ee80dd01fa2ffc4f8422d8b6e212454f8089114a20a4442832b016602d40668347045a0ec21efc5fd140a261c4a589070802106420a8417081227c44fa8e0d137a385c1ba83df040608147094e17931224243308af50fea19e43ab875f0c7228043a3872b0a6a2c4c3f74e138bfa212454f8dbf1c26381c2df4e13819e032c681c83d095a209a1efc40913ea1bdc20a89f1082e106420085fd130e252c48383df1c1a26f47098d030fea1d5c70b85c1096a27dc6f88b690af627fc2e886ff16a627e26f8ca9f011220a4472832b1be1385e3db85a90d7e38542d98dda9a07105c20a84190bfa261c4a589070cc219743f98a9f106627e445b8e150b7e17044148673096a0cac08f89f71a06037469789fe9c2b21344308a9f10ce1edc3dd85ad0d7a03c408f81bb1bbe052c15a83b49c271bdc2fe89871296241c06585b710522a7c3308b4b15ea2da43fa810f022e27fc3ab857b0ba6097428089f9043227dc708c4e50dc920a670787bd0d7e0ca44144e0f8d421a7c4134e0d870638341ac43df8dee10244fa841513e2105c20c84010bfa28144c3894b120e0f2c1d38e0f137a37b41ef8e110b7e1ef431c869d0fde1d1c5004e118f6e1af435f82c10b6619ec33c817115ea377a1efc0cf019616dc3de86a10d3e209c4118881114a08b611683de9bdb1bdc2fe86610cba212454f8089109a22944428861045a0f7c6df817102ea37b42df422d85720b0412d86bd15da1a841164e0f8706121c182825b04320d74706c0dd01fa37ec4fc4e0b8eb229c2704cc0d0aa21702703c5ab0b5a209a702c849153e2134415883d1b7e12b2701c1fb054d380630c8dac9bcb0d143fc87f71a1e086c3308de49bff16a45304dfd9486100c50e4df781fa37da6fdc65d184937e66fa85e29bef185c59f4df5847e13b46e84def8df237bc5774df3896a17026f8c7bd1bdf1a7434d87669bdb16b4078811e9bd705243194de9896a1be42de87b715dd379e17182eb04b5126624c87bc9bcb20b44158869109a052c17383b69bc716fc2e28dbd096e20f26f0c7ef0c6637761e58ddc9bbf212454f883d1b7e12dc2e244ad8b5612b42de4ddd82920ec26c7c3471a22363c0774ddb95ea) (ReplayFast.packedGroup 6 0x3c3678287d89e171edc47d88f3003e191432385b30d761afc3a1820317d93c2635985c09e0f1dac6f84f058f7a1abc2de4f038b2606ec3404c7998f223c277ec029005a3bf2780c1ad02793bfe0d8813c9dfb0c7c1424efb8ef61de404e48779b7a21dc1034ef98dba0bc41904ef78db61b843bb82429deb1a7c35088229de716a4778c5ed18453bbe3a3872a9ddb12dc2578ab09dd7179c2d48c229dd318cc4644ee7805600a40e680f902793b960d584429dc7076c0d387fe9dc31d0c1eb87e09dbf01d403987549dbb1c242914edb89a2134c5504ed982b218d276bc5a50a413b5625084f28be717cc32d8cb89da70f0c16483c885cb0b940f6828e9da30f0c1e382f91a293b3e1ec81b908c53b361a38ebd081a2122765c9a5002600444a24ec98c6618dc0c5855b00f13b1e01c8ab71d813b163c388049d8706a40834ec18af23afe0cf8a9e9d7b0d1c17483489d77004c00a803c9d7307640a349a18ed61b722fbc60d0bee2972490c64d1342248275bc0a70142140c4cb49219242195a75ac5a30d313ace3068dc89d630c743d84eaf861a096a756c1e705620a42755c4d70ba93aa61d787170fed3a9e2f58e7c9d4b03bc1a344bb8a0e128425d4e9b9d362a7a751c4a50b0a13ba750c0c90b813a7e05580af107e1a5274ec4b109f53a6e70787bc987307643098c389d3302ac05786969d2f00e401a85d49d2720d40244e5580ca231a727c6131b59392e2fa8e2e9c9321c40e24bc195ea15e42804aa79782048a116c1ed052107ce3078aa6817308b44fe81f3017220744fa8e438c7a2cb2709cdb913e936ae36587b70ba13696321882987aa1f72161ccb71b4e20f205cc1f30faa281c4c3894b120e27f44eb822d1406208405c82c30cc6198432e89f91b4a27dc30387f71b5627c46c18323068e2cf468880dd04362a7c2f184c310521bec02280df09fe12ac4134dab8c0e19744fc86610cc6113c4c3894b120e36ac3b28849111e3a4c709863d1c85384e37d860706ea01146b8825f0d9213fc28086710d721f626d5c339089e261c4a589ff1b5639544de4dab8df60dd40228dab1bcb0b8c175825e9b572124426888f11063a4c6d04da59406261c4a5890713fa275c3fb8da513e2360c1918b3d1a22379415a821b1c2626f26d2c44f130e252c48389d71c9627fc3b2863d0fba1f641e983d51b4a17f46d54da586ea2392161c7f90173113c50189871296241c4fe89d70832105420b89f10586198432e87f3109221344fc888f1106393c6d289bd06ea182c72489f7008a3a4c6d0825f0d36011436584c3098e178c6d480dd0656048405c87bc9d270c3415d8e9187a61f6a724c9d71c9e261c4a589071c9627fc747863d1c92384a73ac4c316c1392e4c486ff1c95393e4c489d70dce1bec37889f713fe392e2728bab1812178c08188ea8587105c20c844f1406261c4a5890713fa275c1618607196e369c73a8607196e369c3fa84191cb2393a161c9d71d221fd420a89f1082e1064200844f1406261c4a5890713fa0b0c1b08375137a392c65b8e530c8239d67268e26858727dc20a89f1082e1064200844f1406261c4a589fd058626f41c18e750ec621244268835111e21840248e9304be097415b830c9d2726f44f882190d920d7407e89751c5e27e273ac9bd13ee10544f884170832113c4c3894b120e27fc73a8849109a20d4447888300923684186805f00c63a5a73ac6ff0eae2624484856d0dba08fc73a42c3930e252c483860b196e394c32082c30ec6393455a42c3920e261c4a5860b196e394c3208757082e27fc37f8e97169615ec7498b530dba27e410c85d7022a097415b82c29d2f105c20c8833156a239c1e987671d2b1cfc3ed4e938c161d5c5a5857b16a61b744fc82190bae045412f4e9193ae1bdc50141f3940a1efc0f94e5f86de19d60df846083e7281450389871296241c4fe89d7045a280c2fe81f30df6205c4fa8d85081236e459d87f71672198c4fc8e91137a20a433a89f09bdf093c27f48298bfa397a33ac0fd0bc6130c25a88291bde13fc33a825508c13a4620481bf1b9a11841e783cd060e2a7c6df8ab70b221a0272ac0fd1caa13b42f14e5f86460d1c6c785ad016602ec72f85be9cab0e0c6d1842d1ca9369620084151b4a27c20f9ca03140a08b40f988171b0907ce4fb89fd140a281c11681f3137a3794204881713e9385e30b8dac9bcb2ce470b89f883e7280c4fe85fd140e261c4a5890713ae08b474889f5081206fc6e687f916761fdc59c8461079e0f3433183071c262a7c419884d0006001c1948867116e239c430814b1bca13541db80f1051a07cc0f681230ece09643674e91902e2812747c6a7043a1b326e6c4091b993a3626684fa9d1720e44204e83898a3a0a744c1bd02ee19ea743c0b301dd3a16170825e9cdb39b40e14e838b5e1742740c7411cff1d0c55b4e7d8b52174273dc70316a539e670388b109a939de2c285409ceb090467b8dd09ce71a745404e71808a13fa737c1c11cdb210c4384e6b8cfe153433d4e598df6011472c4e6984821b92733c23b06ad39962bd84fa89b3011428084d90a05398e1118b3c9cc31a8434f85551561397e1db83b105660b9c6df8a9e9cbb0a1c3964e5b814e028c34042b587a61f6c15a83ae895b106420b8a9e845b08b42568a069cb32bd42bd85009caf)) (q (ReplayFast.packedGroup 6 0x3400789090f8624d43ec822d122a002c006800f12120f2c3e1893507ae0f644868f791282170c2f28f3f1af223ec479801f0c7a19144928841182a24647c187df0f721a8434f8347016620aa60ac909005600b4005800d001e0cdc4868f790b861794116802f0052183c30e85a5123a23a41d085a901ce1c3460a85d49f131f0c4844f83896a1f7c3db85c09efb1f0c49a4d799af20f2c005800f001a2434116891508062354207893908020f0403788050ef61db41544f67899a164a7b2c7350fb535e6007800d001624243e189351af208b448a890d081e24e42008b758eda20122e1c5c3124a002c006800f12121f0c49a863d1ef9170e005800d001e24247b387c3126a1f044a085c316ea1f722e1c00b001a003c484890d0f8624d419283270f761ee4116891511f623cc00f83d907ae3d943eb87411082216441584af0b7a170c30280d09ecb23ec479802f0052003c006801f00161f643ef86390c8a23b446488410b4a146c317882b09861494257849e96eb002c006800f121224343e189350c8a191c116891516ea24e42078f3f11f623cc00f87db0fee2cec3fc845d08b60b8c0ca82bb15712dd6005800d001e24243e189351f0618e431e89251eca0f2c7c4880d16e93d96005800d001e24244868f67064623543e189351f0618e431e8925119219143238325064e1ee4116891511f623cc00f87c10c6625040af8f651f120f5c3eb884110f620ac25786bb0d821bdc1034f899e7e08b448a845d036220343494f8791d23e16073834a9f07002c007800d1efa24943ec873711e23e064068f7f8eda1fea7bec90d1ece0c9419387bb121208b448a88fb11e6003c006801f00161f743ec83d907ae1f044a085fd0e8221044158f7b895e16f27b3c00b001e0034486822d122a3d9c20188d5081e24e4200890900de1f0c49a88050ef61db46bc82a919f93d9e7b38f3f921208b448a890d06ce3cfa08cc8fb11e6007c36786cd0af62a7c55b84b71c6a1aec10185551c0e16f408c85c29ef31f044844f6792123d9c79f4d97896e365c0684f679212002c006800f0f8624d4486834701ba0d14116891511f623cc015801f005a3de422e846107960f641eb8f67066e177448e80e701d217ac480839311b6086c1258eed1cc13de606e802b0052003c006800b036204fc47480e70bba00727bbc2b708b51b8e11b86e29eeb06f422e4f738e021b727b8c2a307913dbe2bc86ca9ecb08b448a890d00de003c006800b0802100c46a83c11eca20127b6c2f70e593dae180844a95830a8c5604f69901a1fea7b3c305043200a401686e704a609fc48244c98cca13242e84f6585f602743c182a89cc323ec479801f18361b0c73086be9ec7133427d858d0d1d232e41888cb0c913d862ee85e30c1e130c70689189eb723ec4798f139e261fe27acc8271d813cee3018c749c3718442ee422d801a002c007822d126324c43e088ea88db207470d422d845a0e944868f3b1272113c015800f001a002c01689090f860f8449a833706c20e341c788db11d21bdc23688e30d36088c7ac86cd0e821d0c39a869b074a23ec479800f001a007c00587570ec61d643b288f10e5a1cac14382a31eb61f7432388c9156e14ec54f818d01393d6e3a087430c0a23ec479801f0fae3d6c06781710b7e171408f87bb0d72038c0fa8e07153d3d6637b87db0fb2255432286471eb511b6116800b001a003c48487c3126a00b401583e1066e0e3446d838f11d21bdc3028f5908d93d6e47d801f1e6d3d66037800f001a002c7ac88ed0dfe3d6c7afc2a91ebb1ddc17b86dc9eb70a8c3b582430db93d66007800d0016236c25a804509fe130c6ac82a30ed6090c3724d59801e0034005892d0e6e3562236cf3b1272003448487c3005a00ac11683e1066e0e34037807107821004212842708e211b43fb8243013a1d5c37285850b022ba43aa87b09eaf0f2c7aac6390fb93d4e3af88489ea316143724f4f883a0d1c7a6c19d0ff13d2e2a887d89e93107407183469e8f00bc01485a50c1e148a27cc12509f2164a7a2c831114d3d0e40b8b8a845b003c006800b045a239649a87c311d508b648888e5121208b479fc7c1126108b64868f3b127200ac014800f001a002c116836106da24040ec8eb90c3a04f42f286131232042c48e84b5035216a479f85bc845b105419188fb11e6007c15a87f71aaa2cec1a383451a2206740448849111a08b41ea883d1e7b1d0432287d8845b0ebc5f2822c9d7300ac0148eb891cb003c006800b124a23ac79d89391222243420a8323089e23ec479802b001e003400f800b005a1f044a0863d17a20cdc1b0838d071e236c47487d91b4a0ad468787f7167634444724495892a149a232c02b005211a4232813c9e773cec79e4e1f8cbe387a7a0c0eb0ba53cf6006800b001e3cf44754f3f8c723ba279ec02b005a20143fd846b08e20cda79dcefb08663ce640787fe9e6f20c445383da9e67057c79986369e6b057c3194f338e520f22798c3e707813cbe21487fe9e5b0f841e04f2b86c209ea686c4191a193ca62f58c0c9e4f011448c4f2588c205c422d4f238a96153460d4f219e3e11740b9816f18193c7e0bc817518193c7633087f49e3708d4215835c9e33106c68887f69e2f0a8c3964f158016003400788c89e272cec4174f11881e0d12787c51d11d9) (ReplayFast.packedGroup 6 0xac007800d001600b41dc8f9a9d1b16342d28919096a3a321dccf8907713eb60178029001e16947a3851d0f5616243b584f29d73130c6a744fb8b3a1eaa1dcc3cb001e0034005893507721f6c39b892c8773003c005800d079624d427d88ed1f6a08b401780290fb61cd43ee863d124a23242d28f471f16147448e84c309e616a42ea876b01ba1cb41dc835889f73ed4007800d00163de44a0822d11f600a400f802d0dea12d47d987db0e861f7431c863d0c8e249446480651f5a3e2c46389391f6e140c27d84c31b86238c2668eb9003a23a402286330bc624140d48281046a02727dbcaf50b293ed6007800d0016245411688fb11e601bc036802b003e00b43738909066e1f0c1e583fd126a2f944788fb31f6a1f6c3ee87350e8618f43238925119220f47c58fad12723edc48c84b515de1edc350869f0d361704411892901961dac480872d07720a8c1ac80f901393ede37388fb001e003400f800b0e1a1bfc471869b1f6e1cb43ab87f70d961fd42088ec69f6f08b400683b9054609141ab4fad901a3eb27dac00f001a002c016802b12120cdc1e587c3126a2f94478806d00de0ff41d28fb711da1b9c7d9822d067223ec007800d003e002c3ed87dd0e861ac435c8647107a1c347da88db1e1617027dbc6e707963ecc1d2822d067223ec479800f001a007c00584b50fb61cd435887dd0c72191c4648743107a3ed42e08f0b1b7a24140f2870111c618cc36683bd18ed3ed62da87bd016e07a44284fb38e8219143f04fb1906a011a7d7c4c709fd3eb61168fab88721ffa7d4c63d195d3e9e06e811e9f4b104c55c4fa3887223527d0c8070ffd117e006800b001e117c4984f9f8c7a306a7cec53b1dff1dbc395445f88be3bfc4924f9b866e23aa787c5a90f793bfe1b08c798056003c006800b005a24243e18337126a20ee1e584658c7a1f7222fc7c706c208b4037802b0052003c006800b005a119447186e90d36117c4a685c311d20dd44828909063e3bf43e1833704f61c3449a83cb07c2086411a891917ca0a9c3668c790fbd117e34d86e90cde0d84015800f001a002c016837106e6242448289010f860cdc49a83cb08be1c3448c87df096a1d0475c86cb09f613fc2b98595008e20ec4634eb9845a003c006800b0986133400e80fd0c26177a22fc69b045a00bc014800f001a002c016828505020c1418a82190d9e130c22f835901fa03e448e809d099a1674787445f845a00ac014840106aa3bfc22f446586c208b4014802d08ca24541b889050e0208e4140446586c208b475c842b085a02743ba8465120a1c0477e4465845a10ac216809d06c200ac0168375121224047cd833706aa119275cc81f045a1f1c1b0802b0052003c006800b005a0d5c662824111b60dd448489010f860cdc7738c391d7224d41e5809d0c3a16743ee86391a7d3e6e116835b0dca037426184ed123a3e5e2d485d48b8708b40148c391d7218742e14f8b8a76341c3ee4f878f06201279fc00f001a002c4754d95832606543fc4d798872351e402878f0ffd340e1c18c5981fa2d6a60ac4391009243617e82448cef09141af45c3923200ac014891d0c4e188c2d484cd03b231642ea42df85d20b7c22d422d801e00340058d79121a3cfc484822d122a00a40168c1508b61174182867711da3e7c48e85c30e1a3e5c142821907263e1a2e1c22d122a3cfc6bc800f001a002c2e185e5182a117433b88ed1f3e24747ce845b1f160aec47d88f3003e236c1838f9b1a06240430e8925036e351c42688410cb6153c2aa86789a8f003c006800b1ef2250448685c30bca3cfc11689151af2305422e8f8b08b60aec33b88ed1f3a3e7c48e88db060e3e6c68185a90dee23cc00f883910b2012406885c10d7212bc12e821b1055340e2d48d79121a003c006800b1ef225042e185e51e7e08b448a88fb11e6007c07381b31a8e0d2c2ea8579043621246ca8d029f3f170c1168915001e003400586170c1e23a40df89249f3b35e4486800f001a002c2e18f3f064e0d1c06f80e91202185c00e4f9b801e003400585c30bca3cfc6bc822d122a06f479089250c1e00727ccc3270b5a1ef27c5cc151f153e5e014802d0e1a09fa33bcc150cee3e2e007800d001624243ed8f7c8cef003c006800b1ef2250437a822d122a3cfc6bc890d0b86179460a845d08b623ec479801f05763e2c0b98555108220f443d867706960d140c887b9064e0c9441584ab0d7e081c12a83070a0613fc2b788488cef23ec7c58555003e3cfc11689151af2003c006800b1ef225042e185e5182a116c15d845d02e62adc46188910dea0b7c1858251096a140c27f86771f2b15bc2ca4f8b9e7e08b448a8d79001e00340058c1508b60aec4848f8b0e823df27c5c00f001a002c7bc89410dea08b448a8f3f1af224342e185e5182a117447d88f3003e12d42e285bd02de1eec2d685ab0b6e21041a281e510553056486800f001a002c7bc89410b86179479f8d79121208b448a88fb11e6007c3e1893507b20f5c7c587d70e8220f460a86f5096a17142de87bb0b6e36f47c9c1e50689305647d822d122a002c006800f12120f2c3e1893507b2007c1eb8f8b0e822adc461884110b21f5c4868f791282170c2f288ed182a24947c789010c2e24742d48c0d1e0a3e4619380d09f1f06fc6158f8d8d0215c42c94f8b8016)))) (q (q (ReplayFast.packedGroup 6 0x35c412d88ed04322e3249cc00f001a002c016822d12120de448a8f89126a23963a183d70fb51a160d481088a931c045ac406d805a08b4007800d001601b41bd88ea823313c42f1406d80da2474007800d0016236c4728915005e00a408c89250b52373434288e90c4a06fc33b88ed0a92174466c867e8a93003c005800d11b601b448e8dcd12821a14474867711da04643128925005e00a432e89390a92130c28d851f0f4a1e443fd4dcd801e0034005802d045a0dfc475491181c21752342c00f001a002c01685c304590466007800d001600b411681190b870df4475411980da24742d4866f001e003400588db0dda239448a869b005a117c11688e91e7e0dfc4a08afd0a921a1436687570232039407089110b86080c576825d04b61cd408883051b9a30343238e8d0f62205449a49118eae39fa08cc45f11ca2454007800d0016236c376802d045a3cfc1bf89410cde23a43428e6100da247434d86cd0eae15242d48afd184a244470a81b9023239fe3b28f6912713986184820504b53856036891d001e003400588db0dda239448a845f11f623cc00f811f0246033c0658dcd08c2096c17682031db5373647d88f3003e0c2418382551c2a3982488c22d001e003400581b30cce067c49c845d100a3ba47d146858a9201b448e85a9001e003400588db0dda1a6c57e88e5122a117c110821d0b86309434281b3033e1c56091825108c11a16110821d0b8616a437688fb11e6007c54f8edb1132032c60685c10d0a047c25b824f0372192473f8aec8b8723ec479801f0b851526036891d0b52003c006800b11b61bb434d8afd11f623cc00f85d51a9e1b2c07280e1044236a454f84af093e225c35d85490e2a14a2342c5a90b8212bc376869b11f623cc00f8121024a039407081b91b52097412f8205060e046233bc6ed099a01c625a8e7080db003c006800b045a19dc4928e4f11d2236c376806d0bba3d843078f2680db003c006800b005a08b422f88e51e2a244449c8677124a393c79f837f12821a143e1893511d2236c376869b0d8a23ec036801f01ba0d441a9810500e2076c6e68919096a2bbc02287df1b920afc09087411f6e033c72a4dcd8d36003c006800b0c1e3d1c2d285db0d2e130c27087a7180a027418182a311e119de4888939001e003400586770eca1d8c47588e5122a00b411688fb11e6003c006801f00160dfc1be87c3128223a449a81bf0c7a30ac34087d91dc21f74331854f07b22ae233bc22d001e003400588db0dda1a6c016867706a22d342f14677922224e4116800f001a002c46d86ed11ca245434d86c508be23ec479801f0cee026c122835f01ba03f44748f3f037e1f0c49a86cd0d961fdc3fa812304423b041288ee71d9e3a0233bc6c50cee244449c822d001e003400588db0dda239448a869b08be23ec479801f013a0b6c6e688e91e7e06fc3e189350d9a1b2c3fb87f504323b041af8ee701ba1d0c3a08123156e09447674dcd845a003c07e8dad0bc6185c27840718cee01bc006807101361dbc2c482a90bb6178c1e081350fa20cbc1d1407180de01b40078071013a1dc417d8541078218bc3f6832f07fd2446342822d0d8a10e477d4685845a171c007800d0016239448a802d08be2444484837d11d2373434289389b9b3ba42048c5f1b9a11743b281b31eb51a1622f88e5122a2444774800f001a002c016822d11b63c54484837d11d21bb4362806d1ec63db4492860f123201147b08351020a1ffc0b186850c653db60df845d08023bee33b8efb10093d8e116869b0bb61774261835119ba1b2a774cee912113bf60228fae9dd3003c006800b07a23df2773c6ed11ca245434d88fb003e1f6c4aa86bb0fb20f642a88ab68cef08b40068097020a19da472c00f001a002c016822d06f223aa36ac10506bd170e07280e11db50ee62178f38805b170c1dc802d0e1a3bf2016c00f001a002c2e188e50dfe23ac36a83b9045a00ac007800d001600b419b83cb0fb62f9439a88f111923e2c63c8357085610b404e4c799eda0912472c6d50b860ee4015800f001a002c0168909066e0f2c5f287db107623c439a8925103e3eb236ac00f001a002c47245c38b8631e449245c3923212d4007800d00163ecc48e8c1b077208b42e18ee70daa23aa482c1630c651b5631c806d0056003c006800b005a0cdc1f081631dd1170e48c84b5001e00340058f790b861b9c7d9891d183618e41dc822d00de00ac0168627120a24243e1833707c224d41e58d590fb61cd440f8f631252090436a82a70e593ece48c85c30dce08b47dd835906ae041425a83b900da00ac007800d001600b448487c3066e0f8449a83cb02c635647d987db013a1cd47b6c2ff1ed93eee48c84b5001e003400583b9045a01b4211842b085a058c04e8fb31f1224d27d9c00f001a002c6ac8b2b119124c624487a709092416116800b06ae0d6c21681088b87003c006800b12620ee42e18efd1209170e48c86f50f8e0ee447d88f30056003c006801f001600b448487c3066e0f8449a83cb10763ecc3ee86470fb62f9425a89251e161cd43a188f10b8220f47dd88e30d3638d42e187bd040623a405b80451f5e208a7ddc22d00de00343b586dd0e5a09041534fb98eb21fda7dac58d1f370c143d743b987720034005800f11d601bc036802b005a0cdc3e183fc8773) (q (ReplayFast.packedGroup 6 0x78c45d4c3186ce30c41b98c829f9b0aec22d4fcb86be09b41ac4fc982c20f1a7e3c7370d793f1625a89989f8721640684fc1932a3efe59689909cab39542c94faf9186164a7c5c161132138b631e89b4989f02bc05687350e6e313a648c76d13592f9e679824292030f447de454d898613262f58f96822317ac08844c5815a02a411c83870505044e05580a906fa0512088c901135213143738c9117ce3e2c4cc8faf01ba02ac05485a9096a13242de85c1019205dc4c4813f1302044c07380e502222634281854d1c593ef63e189b49c5b24f404f88f90ff21fd420082ed06be2c7c54f82190472265455b8e6113092f3e416832c898b3e2c4cc890113523ebc06e8bcf19221bd45f380dd127a02ac054809f11f216a425a85d10b7a170426184c5019205dc716813f1302039c088898d0a061534370821904722614016825c99e333c42e84bcf815602a45e74fbb8e6a1eba7d9c4c319da1fd27d7c90119222f9c6134f8b920226a437f8f8a9f5b02a40558145011a022c0478fa386fa39027c5c0af015201ac29085231efb128425f4be7815e02ac32e869113492f3e1b08145179e2602480cf8b17ce240431c8bd5134a3df44da4f8b8be224044d24be79202269432e8901134a17c45f34f898b2619fa5f3c08d0116023c2d485d117ce2ee43178c9a9efb197449e809f11f232dc3ec8c031c322ce43a187410eca387c55c4901815e02ac5ea89b50d221ba436285c7127a02bc054809f011e18e43ec87350e6e26b42f585a90b7e16f448084a9096a1d5c4cc8f7d0a353e0e2908ed50a453df627984a50e55331e05680ab198d3de62118f7902fa2aaa7bcc07308460de419b835707820f0c0fd817b0422098c2424f6d87a228227b1c31f0f5917363dd85cc9ec3180460f4f5b86b624341ac4f59803203627a3c2a50e613cfe1f483eb00f12af641988e68e4b1c9416a8abd16253c9e0ae86329e2f15a40c580789e2b1dd42c54f0b8e023bee11b86dc97ef1d045fb4ef99b4e19e433d858f02e22ae2774c4330ffd3b9e3c484310ff93b3e4c68013002200544a44ec9902e0c7c3da4ebf8fba3aee339845c9d1b1fdc59d8d9505c62a7a711ca41145e328450d4df98c023e0a34cc5a5103e1a626fac027004a1b0a6e8c6dd0db6137c11f80409b9b3e64192882a96fb10545548b7d068923a64c08013002a00444744d7b837a18fc33d4d6994b2398c511400b80163b226b3c00b1d75356e0058df49ab3002c6e84d19801637e266cc00b1ad133260058d7a8127002c0494bad8016359a048c00b012100f6005803c812b002c04a403f801600fa5a2c00b1ab50106005804092e3002c4b846578016195a589c00b19912b0e0058d18957f002c5d6493980162d12496c00b162524a60058ac280f3002c03c492580162afa3a6c00b0e992476182827e923305fc0b14915830e0772488c5711d7d24263dc80b70fea1fdc36586cd092607bc1748f5892031f743fa87f71e1a067c3dc80b7074e1b2c366857903de0ba419e8089108d23ee005803f00821b9c37488e30ed61b7a479cafd045b134404ec529093d00ae34d802d0056027411645c38b4a1bfc28e445f8baa15e42e9402b95da2554015422d9b522a7c12d82bb156d02761108de70d9901be07285d3032a047a016c2050057080c55840298702108c662401f87020d72007c0e7023d00360828358801708b4007800d0016007c484802906fe0df44a0860511d100a6484801f0bca08b40158029001e003400587c1128218142f589011c46007200fc22d001e0034005802d003e170c480406d8f023c5a017c77d0ff9007e7c48939001e0034005802d045a24241bf894106f6236c37b8379122a01b449488fb11e600bc014801f126a117c1ec806f123223b466c863d1e16191404e8925107a24b46ac869d095e1af410188230dfe16947a3851d123a130c4884cd980de002c006800f0fb224d204ec00f0016003448c88ed1212117c1e5802d045a0de448a8ee911aa01b449488c90ed61bfc6b286dd09c60d3c1208d2701392466037890908be002c006800f126a00b41168379122a0f6449c837f12820dec46d86f711f623cc00f87df096a3e0c350869f1b92032c3ec854d156101be484845f001600340078935005a08b41bc891507b224e41bd88db11f623cc00f87370fae23c471f806f11d9117e005800d001e24d449c845f005a08b4484837f12820dec46d86f706f2245447d801f17ca23c466c8dcd1d9e25743ed87410d7201bc55b89191d03230c73fc0451b923e5427f406f80da24a4116802d12120dec1bc806f0e6a1dac37f8ef91cfd3736007800d001624d45f288f100da24a4182876b0fb61cd46e68e7f11d93736007800d001624d4016822d12120dfc4a0837b11b61bdc66c82550d72372427f856f0e8224e447d801f0fba18f43238e550b2933660368929001e00340058935005a08b4484845f06fe25041bd88db0dee2f9447887db0e6a1dac66c83051b9a1afc73f84b5123139fe016822d12120de448a806d12521bfc3d7858d0b4a24940df8e158c7a1a026e6c45f00da24a4007800d001600b4116890906fe25041bd88db0dee2f9447887db0ed6336418287350d5e1f7431e89251b9a097402288ed0dfe16943d74dcd8432094437286dd09861bfc27f891899b31bdc007800d0016) (ReplayFast.packedGroup 6 0x26c46cf832f0eae2a6c22787f1127a027c47c841105c60bac1d48701130a0dc47308de708b63c940ff8203079626241be833701921f0c7168de2990f26c461e899d189a26642f2814d134a367c19787570672113c3f881bf06e60ea43808985008a049409180b31f9e38a46438411163538a63308e289f9f05344d28db78cc6104c3fc4c87927a027c6db4c4d865e1d5c6f84c3d936204440a685c7065e1d5c22787f107521bfc31143a99fd60ea254dc6e70dee3f3a197cd9f065e1b9c41f899d185a26c437b86e9022226144d48c4d16b120fe3738069107e2a6c4d88c3d13521bb44c2838917fa3fd410a4c3d953626c43828c3d130a1be44cc4a9b8dce1bdc37486f5130a26a454d8998907f1b9c05680a90f8226c437b86e9130a26a41bd8bb4865f05344d28c031b3e1fdc20489910802267441f808d0116023c64d86330c5e05842928c8706ae0cbc1e0828715be26b47f8c53d1fe10cbe046808b011e0cbc7204c878432332c4d4823f117614f42758c869fef1bf46344dfb8bce37ea7f1c1f7042131ae34d86ed15b9204e4098c6a9b3f2f540a6898d1312367c207844f0fe202bc0568c630f621f044104d9f936a26347f1898506c6103c0a689a5127a027c47c87350fb21f6c6878853167605e4320867307ae367c2304fe39fc6212a7fac0ad01520a140fb82829fd302b405480690f821f34142828303ee08527f1c98d029a2694454814d134a26347f1875706ce1f1c207844f0fe224f404f88f9107e3fa44d4869b0dd21d8c3b28759135a3fac38689991fea26d45fb8d0f10a6212475f83d707b220f27fac08b011a023c64d87470e561cb47f9c53d0c663fc604580671fde005c15281629fdf023403488bb02c20a9a7f6c4a509e13fae0a680af015a1ecc3d7874710413fa622787f1029a02bc05687010f661ebc3f188209fcf079435e4fe3960226327e0c17308b9331e46f883c9853005c0b1414d985218e40a64c418ff2066c2e944c58846331a0a6c4c5132a0534620861f0c3a184c0578f8b903e34fa614cc29137213144ca8bd5136a207c766c0af015a02ac3ec87dd0e6a0f2c3d8848b1d3f1d5c61044c597aa26d40a68c410bca184c30e899d133216a464484b1098932261ec86470fb913160a68c410c2626742f285a9185226e45ea89b5185a26c459b8c89021a19bc49e809f11f23a7c4728831156e212443881a11fc6070c3fb89a905c611841b88367130a13144c64e9f829a310430e89990c2626742f28c29137230b44d88c8917aa26d4086866f013e23e441a886b118220f40e18e9906e20d9c4c28047131a3a7c4d484c58e02131274fc6ef099a3edc2804e9987ae1f6c15d84628963191425885bc988330a44dc8c2d136204446204c89985226e420987f9185226e40a68667191130a64068c28991b0d9c1a54c8b9f460d62644c99d0c26310605780ab107e1a42614cc291d3e053474c861d133216a42f28c1e985302bc0558c1c97c71cd45de4909815e02b43b98c40829b2f544da814d121226e405780ab0d2a18e4614898d1f1616a44c085ed0b7a262464485d5092616fc3ee87d90aa60b045f183251e1930a63ff842f1851322606e80e7131a1ffc5b28c2988723f02484c14d015e02ac34a814d1d323e2c2e38c2d0c4e16a44c085ed17aa26d431c893d015e02b404f88f90b7e16f43ec8c8d0e6a26a43da87b10dce312c3ab89090f791c56047808d01163902335c7c11c810536045808d011e39046148981029a0dcc645414d97aa26d40a686450c8e3e2c2d489810bda19bc49e809f11f232244c680e71846175422f8fe719160f5c032883d1082235c76687b91b9a134438a8085081619ac583834a8e2b027c49e88f9107a3b341928845110a2adc7638a9f069606cc38a822a9fcf039c22f8c2317aa26d433787db1916027c47c8fe70576019455b88d71fd219ac0d9840d08b93fa649e809f081e3a3422e4fe7927a027c22d840b081e10346e8c83311ae19aa644cf8b130217b42d48c89101a3e2c5ea89b5130217b440f89950f8e022c046808f029a326c31c85a90b8e24f404f89b902223f943138fe703423f8c54f87f713520b8c3ab86ff08b637441e88acf13213f9e5ea89b5103e26540a686450c8e027c47c88e5156d3f9607286670ba5322659b880d1371068649e809f0822104c54f414d9f1616a44c085ed0b8e2f544da809f11f2206c40f880d136226544dc81110c4e16fc06580cf0b7a1f743ec8b2d0aa60b044188ab710d205340d08fe3191226a27f1c93d013e386454f8fe188223efe3b287f6834303943338d95082606827c5c0af0156267441f8f8b136218443484f8b9302181474f883f133a2f544da80af01560234045808f0d22183c4cc86f5096a20344dc8fdd0e821d0c40f89951fbe303c64d8bd5136a2674055883f015e1a443078999096a1d043a18fdf0e6e26b449e809f11f218cc31781490a7a3efc79d85c10c8e1f5c3dd85ab0b5a210441581e303ce22ec1da8f8a9f7f2f544da866f013e23e40678065108a231c43e8fb71b92081c0f181e911761ef40b085b51f7d3f7e3db869f0d422f8c2e04fdd896a1bd43ef8df90fb61f64361869f0d42191415e8be2990714f46414fdb80ca235a7ecc3d10fb53f5e1eb845a9fab14f43174fd38f8639027e8c5250c5d3f3e5ac89849907))) (q (q (ReplayFast.packedGroup 6 0xdfe03389b9022626c43b9832f029a269430480b5015e02b43d987b10e021cd44c28375008a097410287df096a372c7ef432f80ce26e437a89b10227202c48440b580ce26e410c80b50dce1dcc36e40b586fe2634089814d134a0cbc4cc860904320e4437286dd09861c0437e89851362086c10f80450a0213fc2c785910956108405a8122884324f404f88f901c6037c55040b5829a2694304804500ce24f404f88f9037e06d40dd8a9f01122adc41388ab040a037c1938d7102420d1c15c82af016a0ed421044c58d423f9a1c8c0670ee626e21bfc06713721dcc1bf89b104321bf436e437f811e0234045837f132a086403389b9085e0d5c1bc8e4086ff0cbc4cc8391008a092403389b906fe1f1c0a689a50c120864086844f037e048c06e835f06b6100421c83a308ba24044c84391811e023404589851c82019c4dc837f029a269410c837b06ae100421c842f132226547008fbc86ff0d841ba8373130a26542178cc4865f019c4dc82190221044e1b6884a82231dcc5c64067811a022c04780671c8102ae3b287f705d2332a033c113136205344d287c3136a18f403580670cb204444ca80ab065e0f841bf898d07222dc44c286f70fb22f3439a89ad07822aac262872b0eae1dac61d89a8898b0234045808f1fe2326a1c8c08d0116023c20087f70eae326c31983bf0fb22f3439a872d13590dfe1bc84c4865f053403580670f8619644da89a50c7a04444ca80ad01560cbc4c6837906fe1d5c62487f686ff04444ca80af015a3b343ec8bcd0e6a26b43d7872d187a25f2197c14d134a2644686863d022226543f880ad015602340458339155235542268661065e0d84628432f882a0c8c0a689a50c7a24f404f88f90fb2369415a8d111c49044e0a689a5022626a43df89b51fee2092089c11302222654046808b011e207419783911c810cbe05680ab18421232089c111132a02bc0568757103a1ec43d987350e122ef44cc4111815e02b419787570222044c3858fe90f65044e4c2837f133a044405780a900d6044c4cc86150e123b747be852082270444197811313521d5c05780ad177a1cd43d887c90f5d044e6cf833902220dfc60b899d107e0cbc08987571cf6266402284b509fe130c27cc6fd0db50dfe6cf832f0222044c3ab814d134a13e44c0837f13321c144c286770c5226a2382c37f1332044419787571b3e02bc056870513521a6c375870b17fa1ebc409c1ff0e071cd435e437f829a269427c8981037e19746cf832f0222044c046808b011e204c381837f1c81204e0a689a50e0a26a440989b50c7a19ea381c4f90b8e367c197811102261d5c381808b0e1230cc00c801b02123d6a381c5a9029a269432e870319e113e66cf832f0222044c3ab84f9135205344d286298dfa1b6c2618bd289f304440a689a50cba171c05780a9011e1b144a889990c421c240d0cedd1daa1482089c14d134a179c19c814d134a17fc60b41119b3e05344d289b1022217942f8860b133a260407e8fac822305344d289b1022626a43f8844f065e1d5c3ac89ad1fd61d943b18d9f067224f404f81a1133a197408884f9131219fc5f4810d0c5213d42c988c1186221225f4c14d134a06844ce865d1362044c4d48d9f06720cbc3b187650fe2113c3ab8759135a3fac27c89890cfe2fa4618c41316712fa649e809f109a20cc43088c71ece38ba4c4c6e9029a269449e809f11f206f40df81b7109a2124430883d1c5e1b2426689990e1a26141b88e6089f305344d285a91b1506860a689a51362044c4d486e90d3606844c081bf18621aec27c85511b8113e60a689a51362044c4d486e9034226041b981bf18622bb45ee832f0eca1d8c49e809f11f213e433187f301122124230845d112620f4185817517d113e60a689a51362044c4d486e9034226041b981bf18622bb45ee832f0eca1d8c49e809f11f213e44c4883c89f3044c4d4869b029a26944d886e918621aec0d0898106e60cbc3b28763127a027c7e78aaf09f130f6046808b011e3fcc64d44f9837e19fc74484f8986305344d289b1022626a40d08981037e0dcc19787650ec61d643ab844f0fe224f405780ad013e1cd41d487b110421f5445d874511b226267e7884891770aec1608462875315542a786808343367c07e8fad1b3e03f40a689a51362044c4d486e9065e1d943b1869b013e23e430b8999181e1f7c4c482bf0fe606846bd8dbb156d044e4d8832f1b3e05344d2808d0116023c61e899d075230c462688bb08220b8c23081bf130203f40898e40989b05342fe89a4917730f44ce89b1075230c40a689a51b3e24f404f88bb0ff22cec3318089112636b42ee85db1302037427281bf02462664230845d008a2a6e15c830a917730f44ce89b108122644209832f0fe605344d28d9f0eae2a6c362893d013e23e46bd88bb189a266425a8dbb190e20cc42488e7107a0afc68987de990f163c73248bb917637c44cc48bb811a022c04784b515de37643db869d0e6a17044d680c919361cb439582a50a7a22ec7f78103018d0ea661e899d1362367c197875715360234045808f0bca31344cc8c87130203f41d489890802322a4c4c4b5029a269449e809f11f226246fc85c50b8218fc3db87f916762bbc33182bf1bbd26266cf80ab01520234045808f01923e8c09e43a9990e26042f2814d134a) (ReplayFast.packedGroup 6 0x1f043df8a051b9a1f0471f8398963b206c58e43998f821efc50287370d3a27dc25a839913fe342e37586ba87331f044fb8de313fa1f0440d8d4d140e1efc5028e5713f2342c1cc8db30eae27d472089fb1b2e057c62f89f29b2f365c31b4e578f82206c37e8d4d0e262ebc3088e410bba176c0d481a509d61a5c2d1854119e138b611982809abb04040ae80c69a9b1f043df8a050e6e353441289fc9a9b1f0471687570eee27fc72b89f71aba130c2668d4d13f1395e3e08e3f90361efc50285a50c361a3c717c639179938b63e0881b140e1c4c68589f90c22176c2618e2d13fe1d646ae89f70b4a1a3c38480670f661eac1888abe9c5b1f043df8a050e6e1a744c68df113ae27dc714c4b50df21aea712c2410db9380e31981ab1c81378e3e087bf1b9628125e9c5e717a537364fe8dcb8c7a2f326e0c7c10c7235b631789fa8e4b019c0b0815902be14ec29a853d1c8201e447582a10e4a1cb41808d6d05a60f026d4c1f10521367e41e8887051d342e3e087bf140a2f343898d0b0c721f043df8a0513f618bc6cbc52515cd342e3e087fb140e28042e3875913fe1bf436d8d0b0c7227ec3178585094a150427785a10c361a3a6acc7c10ff6281c3fc84011ab11c96033853d0a6a05640b080790e4a024a6acc0670f822c4c4f98d551b7227c44fa838506ae0bdc1788487091a06144924d0b8f821efc635cbcd14092e863968a008c3f3394500439b8eb231aa1ccc7c11ab227dc2f487571a1636cc30f858d0f2e36a43e08d5913ee12d43bb8e4103a212341cd8399137a275c37c8dc88c3f019c3e08d5913ee12d42f48d9f0f9e187c3e88051174207446cb8694974327dc6d987571c822d3c3bb82f5050627fc5d08dbb899a2d826d9c7570eea36a66b889fe9b3f12d42f4868f1b2f18e460d4d5980ce1c242d2861b08da1a3c1cd8399009e3b7429084a11751342e3e083011ab239040d5842d084e27c44f983230eae1f042d48d0b14021dac5b189fe9a171f043df8d0b140935663ab87750b0627fc6ac89f71ae313346aec6eb16c1356630d846d08de1a5a689c3010eae1f043df8a0511a61de45008e410356342e573852519e318dc4fd4c91979a2802645c9f3064627c2643c55b0a81320e1918f0c98d306b42214c518c6e18bc0c08162989f01cc32c4c4d818a058a625c0670ffe2e3c3fd4c4993ea27c44de89f3187b0d942018e009877019c0088d66986718f45314c318ac21962617cbb90c6e18bc0c085650cb130b611a83569627019c1518b12982f1a6c7874bff887e2ffa602c7830ff52ffe3c287fc97fb179c61a4be989c2176a5f0c4d115ad2f560338013002a004449a4bc789e62e9628f85210abe12fa5c7c1ad15c92e36026828496fb01341414b4f85fe18a257cc1050bb918a6033862892db1bb44b649b986462df24dac7131ab926c63dc8dcc89b3180c26c402d804a00b24d6c0391db526a601b8da8934b028c737499d924e36ca2fdc5fb1b752556376895493331bec6b849958d4630124c8c6ed1cad26363bb8f0a9223029c488498980723b024c2c77d0dc926061c08f1a927b0bdc70149098b0a3fb2480c0c51d8523ee254851891f3019c0098011002a238a425c0670026004400a894c907f2e3c40e4685818a1a1240ec0670022005400989708e2b019c5a7462980263562304ca8b1bf6297a1c8c379085e0d5a0a6c323195102d620a8b3c815b03242e2409f836e2f82047c7dd0cf60b046ca8ef8811b03f41be835a811719845b44067811e02340458e410f82019a035c1f90421019e5ea806680d33d141ee4067872226c403389b9101e26540348371103a2612034c715136a2074304839100ce26e44078995016a1d0c3a08737135a02b44be806b130226c46268629029a26143c787990e5a24f404f806911f21f7459683cb07b226444188ab7054a216c41b8211066e0df44c68e3f1332012462586ff1f3226a406882230b8a1ae412e414d80d626040a689a5127a027c046808b11f2023c06480d30c7a32242df883d1b7a320c64d481d80d626044d88715189a26d405686290e021c341c989a913321a6c30487dd07962bbc3e4c4b50e1707fc382c5c50cef032419b40af854a1cb2056c0b500ce26e405780ad0e6a1cdc64887ae8c530e444d8806b00ce26e40a689a5013e23e437386e90dea30bc37b89a9133226d44c28c6915f2370c407811109ca137c4ca8233133a23ec2f880b10c7a1f847708c0d195e0f646cb439197aa0e444da4609829a18f44d24391872202d22f9c23106ad163e2018bfe884336fc2de439180ce313c4dc437f89a617ca197c45d08c60b84185411388521ff2035cbd500d626a434d8067137226d4089880b189e0cbc37387091f8a1aea197c067137202bc05687b30eda2e92089c14d134a18f42ff806b021a019c4dc809f11f2023c4d88bcd135a1db405a87350e861d04627872b101e26546448ab711863e3c27a84b51fda18ac60d85db133902d60a68bc680d702d44cc86ff00d502a668585bc80d730b405a899900ce26e40868773029a02bc054806b0db62d4c26f8625097e148a05ac0671372044c4d8837f100e26d405a89850e0231a47ee40b5865e0dfc03389b9022626c4407899506e605344d281bf100e26d430480b5008a3984092814d134a182449e809f11f2033c31e8e3f0fb1)) (q (ReplayFast.packedGroup 6 0x1fea32bc70d0f69184634e87bc88db10cc2188e40874f0e9c236806712721fa40eb86950f46123a236c46d074f019c1f387ed0fd624b44f985a3074e0744234847b08f21ec430889f106ae2d3c2c38d6c8c230c8c20a8de113f50e9e03386108733019c1cc87770eea39040e883a7063a1e5c32b86948e4b16a456243a787321ddc3ba8e4103a20e9c4fb86ff0b4a1ed43f486948c231fb430843a780ce068450186f5096a0e643bb87751c8207443b58a010d3a1aec39a83a70fde184668d892c8733068450183990dfe27dc30887350e8e280430ac69d0fbd18461cc86110c2a1ec43f7847b0d29185603387e91d62195a308c0670f36168c496846d8fde0e9e32689fa8733019c0d08a0304ae1cd449c87e903ae1d1c500869d0d2a16943ef89f684af019c3d687ab063a168c32b892d0fdd06863e081a10dfa0e64500876b0dba370c4698a0704ae0e9c3e5881b13fa19744fc8baf09d6177423687350e5a0bdc0fd8e4102030404048446d8f820e9c40d89fd0f7e209450243a78f82068437e839914021dac36e87bf140a0e9c3d587b30e6a0bc43088e4108da1f62308c0670f820e6450081a10ed61bf41d387ab15861d2c12b86dd1b86234c50389fb02a618dc319800b094a1c9c3278189078e27f44f9865d13f23574048823301710e9e03387c103421bf41cc8a010ed61b746e18581074e1d2c561861115d20bdc49e8e4102a233c2308c0670f820e6450087491586068437e8dc30b02129429f86110c66054c0ab8e41176623aa308c7c10e6a1efc5708a04874f019c3e081a10dfa0e645008dc30b021dac36e872b0e5a1eb4252855705ee07ec162893d0a7e390404880790e4a18cc0058189078609de0d680c684af1f040d086fd073228043b5825713f22ebc6f882770c221f2c72387c10f7e281412b89f904ee18444fe83898c7a2f0a13bc06704ee1f0412b89f9073228040d0876b0dfa370c27588d3140e17740828101035a27c45a28cc915c509de0d087c10dfa095c4fc8baf073228043b586dd11a6281c38a8e41162609044f98d5513e1095e3e081a10dfa0e645008dc30ed6095c2f285ed0bce17a44de89fd13ee206c6ac84e30b4a39040e7869684af1f041cc8a010b52068437e8c611b8506863e0825713f20e6450088d3140e06843df8a0513fe300c3ab8b39080218f42d4869b0f7a1f643ee873507960e9c4fd872b13e61c941e141a180ce095c3e08399140227f440d838913ee1c2430d85a50fa61a3c34b818715861eac3da87710ede39040e781a100ce09dc02743898f8227f44ff83890c2a39040c68bbd0f82095c4fc85e9096a1cd43e887cf13f51f463e0825713f227fc26686eb073231ec50047cf8f821efc50287430e8227fc1cc8a0111a6281c12b89f91c32261c483894b183618e43238633107a1c9442489f30c33105c7df46158f8227fc1cc8a010ede2ef439a8d3d13f511b63e08399140237041cec53b13f50e263e089ff073228044698a0704ae27e470c881b130e252c16d87711ab2199c424838917c61cb21c4c0670f8227ec1cc8a010ee227fc3df8a05130e241c14b8bbd0e6a1d043a1872b107a14d40b4807884af1f044ff87bf140a095c30a85dd0bb6138430c8389183239021c4c0670c2a1f0438485db09c2137430c87cf073228043b8872d0e661d2c3a4853f071227cc392800b078d0e263e083991402185438485db09c2137430c87cf0ee21ccc39687490a7e1efc502838915c218ca1c4c0670f820e6450088d30c2a1dc43968ac30e66176c27084dd0e9214fc1ce874b0bba1efc50280c512022d1411d81fd042e0e242368fd913e90e763e087d10c6633e40bd839d163a02e23e8c64f030e062405c839d873a34aa3e7c5dd0f820e6450088d311ea1f3c6e68e4105460a8417b82ef13e623ac06287d10e4e1eb43e6881b189137362ee87c10f7e281460cc1a90fb218e431989fa8fa31f0467847cf8f820e6450087bf140a1ca46e087d88c3318542ed84e10bba1f041cc8a010e6a186439587711c7d186639a86150bb6137427087c10e120e6450088d30fa21cb430c88f50f9e11b43e9881b13fa306472082a305ee0bbc4f98c4984fa02e260cc7c10f7e28142ee8399140204140808b45054a31223e8c6150bb613842ee87c1073228044698a070eae1dc43948e41020a06a40d689f107922aa44f947cf8c2a176c26e84e10bba1f041cc8a0101f603dc72082a11689186603387c10732280439a872d0f7e28143a187410c2a176c26e84e10bba1c2434d8987120e252c3e687ab0f5a168417782c50a7e01e4720816902a6041408081ad107a002c4f88b450786078c4f98dbd1589095e03387c113fe27dc3758dcd0e6a306472b87cf0f961f4430c805104ae24242f18e650f5639be2bf8e449ccb1f04375839914021a6c4c389070eae1dc43b78e410d96332c0c681050996131c4f88f9915a9095e3e0839914021a6c39587310eae1dc43b788f51c821b2c66584c30432178c140810504ae275a72bc7c1073228042ee85db12121cac3b8876f1c7f39040d48cf098331f044ff89f70dd60e64500869b0c22176c2618909183137363e08dcd13fd378e34d86ba9b9b2ef44fb4db3882a0c8c1a64d9781e602426a6c0b913e5344e162832095c735544f9480b846a2ec21ccc39910162b8c68987fe8733) (ReplayFast.packedGroup 6 0x30ec1ad501f8026404280ec7810efe30ea80dc7b30f560b44190501990f6210280bc773101e200280ac53d1a79404e1bd8cc4a02313ac27680110081403e0c281daa01b00540088013003934661208d18a01702cc07850098a56162c2af84a6a00f0fcc0ee4deb965a0ec431c8dea9f2b13fc7ca8502a00b0f2c19b500386f630b2800c375008a0482632c37518c93ffe36e8241107d3ff63b88f53862a1eba791c7611ea53a767918e9c88a317c432e863d0fba114459c4ffb8c3a023407e8da319ee2e0c38a4ff98f4e1e6416c4ff787e60fc403c4ff58c6618bc0ac8ff38a6a01e27f8c3ed1a2d3fbe7f689c306ce26fa7f6c37306da282a7f5c9cf06e628f27f4c3b707660ca419583d507a62ac26cdc6dd1b361b82150c2a100253f9e23486949fbf1e943494fdd87ca0f8c03c4fcf87de0fb403c4fcd8dee27827e3c42306ad3f164f0837114693ef63fb8b3b17753eb61608fcc9eef0af47bb436386c60c9410d8f109f471dbc3b880109f1f1ba437b89e69e2f1bdc4f6406780ce3c5a005c0670015359e0338d669ab7019c6ad4d1980ce346266cc06719b133260338cc8975b019c5d6401380ce004a008c0670021005603380149963019c6584ac380ce2b0a5d5c06717552afe0338abe9273019c49c492d80ce24b2494c0671251013e033804e80a3019c0284ae580ce2b9203cc06700f1249603389248e9b019c3a64f7d85823cda7b3c5ab0b5a2b527a2c06707820f0c14e815900f13cfe37f87751e4b138c36f4f1b80ce18a400880150026010436f4f158ee6044436d84e30e293c2e34d86e90d75316e2fa8c5a9dff1a747e34edb870e368a76ac80d0ffd38c603380151c613b36509822314dd3b0e0338f3e9d83062c1fe4e8985ae0b5419b4e7b9bf619742d485f10c7a300c3ec85bd0b7e19ec65b87f90fba154c08782ed0582389a732c6791d12395272bc0670e9a1cb2723c5db0bc6185c0834e3380ce00547194b8f80ce0d6c3708b8f0db938fe2c38e118c6e178c3178e0383020e726f0c0c1020d373621d83c105f620126e0c019002e12fc03b82149adb26c44204d598bde2f1269ec7310e560bec1534cf980ce004c008801511a933c6201836715ad320617c82a698f71614252853e98df193c3194c4d803614e41544b9f80ce14d403c8b798c9e2bee0a986328fdb1c1c57d446d8f1220121cec1a918990e6633a87ed07320e7450043998cea1fb42c2839913f2178c06e85870342280c2368a0708023ee44ff86e50db608641aa870113e2360c1a543998cea1fb42c285870f9e15b40d08a0308da281c2008987120e252c2f589fb0a7628047dc87f70ec21fe459c89ff0cce27f437286db153e20541cc82190dce1c044fa8d8517d6275c7908e61156d1fb63e7867508da281c2008b7913f61fb42c4872b0c5e28043268fb913fa27fc59c84ed13f11fb65bc867508da281c20087ed13fe3ee477f8a008fdb1fb44fc85a90342280c2f589fb0cea1dd46b289f7096a341c2de47ed80ce27ec5bc87cf0cea02640d08a0308da281c200862f173e18dc3f68929077e1cc45008fb90fee1a744ff87571aca1b6c2c589f70f52303c0ff82d8974313b42ce8f1496f327ec3e787e90c5d19d60d087c500ce2de439a8c6f16da27e40d08a030cea27dc300846d140e100425a8ba10b8a1fdc064875713f631ec72081ad03562b8c6ae85e30c6e156c49484a50a8237544754c7b98de11b450381a11406100433a89f717421fe433187f70eae1bd425a86010b7a17142db85ab0b5a376c5bc8735130e241c4a582db05f22a7c39688271402080c7dc89d7131a27fa5d0cb790e6a31bc2368a070802261c483894b0c7227ec5718e4105b60c0417c8ba10e5a36fc50087f70ebe1fe43318a9e96f331bc0d08a030cea27dc300846d140e100437a84b50fbe02a434d86390fee1fe44ff89fb0eae19c45718c610e2a2de2637c1a10f8a019c63789fb13fa19d44fb81a11406193457186f51bb21f7c720871503fe1a7434d830105f207f450089ff0c661cb439986e50e9a12940ab88ea98df27ec4fe867513ee11b450384010342280c39a87cf0c9a2b8c720871506020be4179872d14023ee44ff86e5102a130c3d8858d18c3180437a8c8097431cd439d8ba08ceb19d42368e9f140d19d60d087c50cea27e45b689fd08da281c20089fb0c9a31846378a010e5a0be47014c6f9f7227fc37f85a5102a1eaa630c0670cea27e44fd8b6d13fa19343f186330b4a24e40bd869497c305641e34b6d88da2db4503467598c231bc30b89bd18c2183c2368a07080239040d685e3173a139428789ff18c606845018be113fa11b450384011f7228040d087c50e8e1eac3d78817060a19d44fa4c6198de31847204c6f88da281c200830105fa0be470889ff1f722804396846d140e10047dc8a010342334a630c1ad0bb9312607e8b8298331d645004b7d8e1a2df25f0c37306da27d421689f0963b0db44f84ae3835618ca548c7351fb111b60d08a030f9e306446989f108da2a4456c81a114062b8c4ff86e91832234c4f8869b0802261c483894b0eae0c043658e41098606b421e8b1d0bc627cc4fc83230b522bf45f04c1995b61f3a58ec5e50bd6176c4fc4ae398de1f3a469c441087e39023f5c223044a081a3e9c1d90d2d1f4637489fe8f9f06843e247cb8ef2))))) (q (q (q (ReplayFast.packedGroup 6 0x11c625487c308e143a68748a88a32b18f450951938c7a29c28c8c3c105de121a187cfdd061e01e28c7c317091546362f485ed13893f7e7ef8690a317254452e518987a2290a17dc2f705f61b928c3c7f50ff21d648b8518585e20b62187c295061d460e50c840f147d237e3b388df058546063008a48986b293453c8a5b214630d28bfc9b50fae428c2e24a97952e45f61b3836b13b945ee51e8853142d356636787b71ab145de8bb89e6a2f342b43fa51778eb227a2139c23106ae09cc0fe51758c5e18cc2ac815900f1427650b840f147908f684e823d002545ce14c81fca2e328ec2078a14a2df292c5198bd9141945b615283c8a2d71cdc51e5089951629f452f8a83211229428b4c7591805459e009823b213945962e281750fb9144e40f8512a2c702ac55c516194b2278452d839b141d421651f9085081e28628afc15f0c6145762f58a58a13b42740095093943228fc2079092a2b728f450b840f08b945663b69068a2af09041ab515593fe275c56e89f0a16742cc2ee5153a24e297a88fd11f14f945462618994a29f42fc511514da17e28d2865c7dd219627ca8a5c0f9187545260738d9ca1ef01744fb412b86ae04ac1af45f7a1ee17dc2fc8a44a28f28842048a329f3f2a0c52d8f9f14e145163148c3b06b9450e062803ca28302e45134dfd9bfa28c289fca2f0c7a289a89eca29081228ea89dc40f143d44e683a8a88a20306a431850dda202317c86e8a26a26f0a5c187c30f05b14436191836b221944d615081fc803f00f401f801ea267289c32e8a22a19f433c52e85ed13a144c63b688009a4705fc691512f9446283c51a84031ad144b6039815701260a9a895cd93134544a64ac8a18a24f18f452b5125890e122c1cb8cdaa033406410351238b8205dc2de4d6b864628624b8c81d1ad625c2890c0e913590306060803ca23f18f4537511d9452355450a511b841207f288cc785222f0a5c396511582ba0242889c5871925444650f840f1411443e0e88698a21b1054564510b85421cb2884c0171a79441e31990ff82a6057487f8078a20b055c319504d86be0d5c826803ca207088c8315101948628d46018a38a1ff375404850fd94be29f45e28a50a1f70d641ab803d047630ea87cc7c3017143de4e385f5138943d63bb8317212943ce6aa8a188bff29cc2ff89d0a1e328bc20a8a1a8a271454289868ea1df285c6b98d56a1db28bc2048a40a1d728b451f84092125439e5158409147943860088162a19328bc54389ed143629041b58403219142f62b2862ea12f1f745e68ca689471c242604213a1c2128c85e9073212e24a410990c5853a1cc2109d097217a41cc49483ed0aca130438690a121c21284251801b218a1f0c1098637077e439a84bd0730aca130437f90bd21c2128c25090a109521b9c61786370c9e057c1df83bb00f22acc87381ff212d43a653090cf1835439e7fc82d9204e1e4c872c58b0029438e2ed8ae50ff543865d49072a1bf06b461d50dd9806288a86dc36b159142ee00c853d217543663278078a1af16a452f50d593e242b455450c78132431a869ca2301ce2702868c3010ff511c654680b9211616f2237c46f08e21a5a867c6050bd6271a866c1ad0356031c04850cb87a227d2864ca2f143629f473189eca04f0c0481350c781361132862c0990356324c31b50c3863a42a285ed073177242f45d450c194be2a1c85fc5a90bd616f285ec019217718dc0c081ab02c542e65568010a16f0c0439550b59506286c53e8c8f13d942ce1ce86309ad3283c6b489e08003000447f50b1947a3ee451d50af8136110a856cc1913fd42ae541875914f942a640b87b0a14f07fc13d4a9581862a52852c3230b5232a2851c60114994286289855f09810ff603a807707f9141e28384a10979427e10682d8a13b0a7c0fe509b887610f4009509986020be43965097992a1afa84ac81f0f61424e8428a88a1233f64521508f888210fc0094a9582fa058a2f7ca95149e29742f78a72a11b050c0a2818301b53b3676689e4a11716a45115089899a2652843c9b5140142165408fb914f5420e6af8a8a9c5738ac5405081901a1a3a83fc32120fb20843d8507b9516297c32e8a74a0f329bc32e8a58a0ef29847d48a76a0eb297432e8a72a0e72ee431750718c7a28e2837c3ef00f141b68128ecf11f200445ea8ecb1c6222b445a80310dd21f643ee8b3b1a1e02ac3a0906b85822ae2834c07920cf14d45d650658e5a1d245618be19d862f823e9c81f0fa5418e3748ccaa0c308843ae86cca04b004c8124eb5903e3ad282fc42b0919417618f87010505416e3e18a06a0b31dbc3b88c3aa0af306c52a5055897214742ab84a69c5b082c7164b918b4a2e42829c32b0f7941461078336a09f03ec61d504d81ea0e8a825c3550dc941260af88f8a08f224c1974f258e0e3c92822c31304f51b5611886d4a087005427385e29e4b1e1c7925041888240fe07c835c9ee71dcc7b9503d8a7a1caa81dc4eb008140e6302860113891b5622086d4996313b46588435086e207281bc1bf14ed40d637287750eee004a819c105085a0d7a80fc4ed085a10ac80f503189d61b92817c381164540b621183c2a05308e41c08701205140ae49687eea0532e3c661502785e61ec2812c011002a24fa1efc1b907bd408e08185e2a04310b438a83790856) (q (ReplayFast.packedGroup 6 0x461e4c8892b12de26ac3f99187240a191c2f5921d9e3e1f72196d21f01562644495896f135632248c38065156e2cec45b8a9f243a199c52d832d2443001c10e84d50d9d487e25b87410d750cb650b8b3b191224ac4b789ab10622adc41e8a9f1b7a3654331819d0f7a117453883d11c9e0cb44e780b70c0a047a90ec22306c6480e367834b0b9e06749015187925625bc4d587f30d96481476384b70c8a461a2e4c8950e221b9c2e489e7243a487c493896b134e3bfc4da8bcd17ca08142a881791062229c41e87f50ff21d7c7918ab508260f6a90ecc950dce487490fc7c314f9487639b892712d6269c77f89b5179a2f9415e82030c7215440bc884500ca20f444688bf1b8e2b9c39087611e460a3c333866307a229645378a3b0c1e169440f868e9b8f15d424a45c9912a1c4437387590b92371c3fa521b8f8627b26e3c7c31b8d485e3ac9063132a3ee45ec85790822067c044884d110a22cc114849d03de1ef26e3c983120627b4391ceff136a2f345f2899501563ee415e855102f23b1a2e4c7c30eb233942e48fd11365172664a84f516122fec4ca8fb9033e15e410e8223044200dc3ac8989109a1c8c44488b318be12742e487bc8e47067c2bc8223044200dc044884d115622cc20f849d242e1ef22e4c72300c60a3c6e3449d8af2172424e84d4a4330de41ab521786560eac4d4849b15bd1c8e44b88890e45485640f8b9183b22e4244ac8951401484e1f387ee912b22544ff52118c3a483e0d1817b03b548362d2860f0d1d225664a86e7112a113c4eb894b120e261c3ac899520c2323c74787f50af23ee40cf89890112381c45587bd083e02e4195866f135a20ba44ac6e717f63ee417487590fea26542bc8037192a2c244c389d713ea26246478e8f08122fac44488971c0e1ef4391c895000a149c38d87230e760b92905c5c724121d5c9025209903e16943078eb1240f436434752058fea1b2c74787f70af2067c901cded105d480621183c09fa32f347e88ae6a3ff037409151fd903e0de42d187a90b3a3fdc8fdd021090d47e68108358a3ef168c03c51f58c0228824ddc37106e626ea8f9ca290eb228aa8f6c36123da35da8f8cca521f547be07a803ca3db035c19b51eb8d4a1b2a8f4c5e30a1e17728f3c53b18a133460c0863698bb17d42668c5d19a147963e989d4a28b02444a6809306f245128f0c833118e478263bc3af0fee0a1c63b51e3833a478a742c2211d09478e0ca8122a3c313fc280854b0b29477e4ed836b1411477631a8727078d460e8c18a88a3b718f453b51d994a2475e31e8a48a3ab0c5c18150eba1d618ba8e9c3991a8d47462148d46a39f29442668a5ea39b1de43d851cb8b321ec28e4c437086a004a839c16120e62b3a8e3c4dd094d471672789c2a38718cc31781590a6201e27e8c6391fa147060b08acf1da60f0c31b90d9031646fe2ad8658a37b057c8ddced3236d46e686c91b4a2e70f8c6799172a36f002c1e151b58d2a145c34951b383160f1a8d8c0111c6146be2d48c5aa35b004c00a8011201a17d447651ab8eae37528d4d0d91fe9469e1af8948a34b13c42ed4cffa13233fa86cc64b21b1468e30987d2a3433e748cd811902be18dc48485db0bc603ec315519ba1324612637cf9d18de100484c87f702321d5c0d6872b231f24242f14c6fa30a04640af8f3318de3b4c83451858ee22c4a08cc015187604628c0c425231d45e653d8ce51501023e3fc87f505da44ac4b7892b15062934538863d011e2092881c76510910c36424888f061943ae29b8094a14314dc00a4c4f80ee313a842c5fd230141ce31b855b1d863a561e183c705f20aa273cc3d71d29200e1eb8fad0fb51f960b08aaa8f4b18dc0b08299052a01042738515802a057c31b44bb8e821f62238d0730aca084c37f84c08623176c3098c7e84270c443df90730622084c3f28470894742fc52c4471a0e6159418884a30c9a12ec26085150bb618e4260870d08e1128e5dc90730aca12fc188863702be24a486283ed0c9a1244260851509ea428425d8639042612a437384a30f86176c1e082c5052a1ec400a87570ada281c5018a8d192a45e483c86bf20c6016c365803703ca42fc73c85bc89471e3c8cd83c0862341cc2b284a320e6159425f8019098214548508bb9185e18dc32783110f4a058c0d1880d0d2d1e9610990730aca12fc61784bb06222ee431b815f0f4a20344018014862341cc2b284bf185e193c5dc86370032130428a90a1097618e4254831102c6176c0d1869712fa1b9c841881f229a43aa188d1a120e615945dc8c2f0c9e01e486284c1214218e410984a90dce1c341888fdd063a207c84a84870eae468c1bc90c121de421452e89e122062962842c9b5230d0c46839856509821c348d08bb9097e30bc3278079218a18dc0af801b0a2a428425d8639042612a4373908323463b0c1e082c7230a0c443c7869703b642148b0c37d06ad421684290bf22c1468e84390c0a34341cc2b284c10a2a12ec2ed5185a30a09126b1cd631bf945368a690c0a33f28b48a7cb2d147d45368a78b2d229946768c38a5a9a3f38c485f900c862318dc0af831121ca347c00a5187a17e2a02872c59d0b150c463d4831121c91e963bc88010f4a162a8bdd18722f5466e14a90e4878b3f741e25199944e2cb451c518585ee46128cbc7c322f1) (ReplayFast.packedGroup 6 0xb84174825a9e07080c35c85c50b7a05d45f6496192d6269c42489611339128e6c88a3b06e2128a6c8c5a512ba207c92087570f261dbc3b887f711f210040e8848b1eae1a524aec74908e248f2251c66f124e25ac4d3871309ea1b9c2278c8911ca128c2e3850b142a45c43fb8b3b1b22021468886690f7225744674d91905e1d9c7a788e10f72257690f8ab689472394644892712d6269c52c86650cce17ac2d484a3156e489443688b1060e104423087f703860bac12f8517822e04542e08d910991128e25b864509450476196871109ea1b9c08e8903128e260c4f6851713ca198433185fd0c7a3d2c41280ab0e862a7c424924d1f4e2adc4608f028a2f25742d2866f13061a6c3738213247a145c37380ab1e9619bc4c1894712060d9c47289d92466142c59d922513c125762d2866f1306251c481869b0dce084c91e81950a2f277440f924123721d5c15692330fed06560558f4b191223949198845156e2cec4498a9f06160654230450b8b4a183c2ee810520b225743a58799240d047608e869b065a1c4437382130a160dc41b583750a2e41ec50d8e1713a5145e92289911c2a3d2c34d9237161213d47d392330a2e2cec9128a569f4f198433185fd0c7a212471387dd12c323040b888958b261a0228bca131c2e272a285c6e7248a1a6c91b8b0909ea142c28b89b320f6290453a85c70cc2198c2fe8895153e2124426805f00c6255410282bb106a22cc35f826104b6488425780490432088c703802b1436281406583790b7e0d6c3398fa68a2f38544c88f4b0dce491434d9237161213d444a8a3924661fdc59d92030eae48949188a1314ae06344fe8d310bb6145c4b04d3186f2138426e902123e125861bc8d31204640844b090fa92bb176c2ee84e109ba040c8858b44912b491434d9237161219743308663240a2254426450b8dce1a6c91b8b0909ea113c410850b1366257453a450b8a16385605380a3134617f470a450b93223d2c37392450d3648dc58484f5249a48cc9238b3b0a16145c91285db14ad49363308663153e2adc925c64324930f643ee524793223d2c922869b246e2c24644895d156e48cc3fb8b3b0eae2a7c0ca846108ba0c141e887b1144e1cd43a5920b8fb2341631c8ff4823b1c442d2869b065a1b9c109920b247a47ec08e9245248e290492183711a09491e373881f1fee49043ab87930ede1dc456e8bd5143607445fc524584421d946655243880243b4904cec31e89341634d923716123abc921860f2412341450d524394be199452f92390cce17ac7908ab8a47312dc860922d8aaa1aea904cb3b246e19bc2e3860f1c9e176c41789d30986365430286cf2412118208ec5a5247a04728fdc5a5238a0dc41ba8993245a25fa8e2c0a501421b9c12f8223131647144c9881f06f23fdc92087930ede47ea8e2c0a5014648e4230411d9e961b9c05589910d3648dc584866f24661fdc59d8757244a48c46ca9241023a0dc41b58375146a17268e28a0a823b49040ce818d13221b9c34d92371612480c08e85c9146949062d2881f23721d2c75851b980f2075c8dc523f9fee108c7bc83c10e070a7403c45c9831a1a6c30785c91416393c2ed85dd1386130c27084dd02061814367894d23c6442c1278702823b2644373869b246e2c2427a8c8908c2117455b883d07a222c49108dbd0f7a214405b80b1000a1354367824b04a21af408e87350fae16fc2f2923f1446271c92090d900f207547ef5241853a3754559801ca47f176c27084dd2216010291ec7490a6a48ee325856aa473029405184010812118c4c783cb0782338c1e1829d02c243647ea88b49f830f647e087dc9e971d047a58f0aa417261c50286e70d36482c91bc039006e1b3a905c66f132248cc3fb875716761a6c90f80ab161248c49128d95033a27e42e48d85240602ac584869b2416183c4fa92371a121b3a91bc46113e2094472789bd246b181409152338d36487c0558b090fe6067c66586cb006e15e4918d225105d48be4948ff4830b1d1c32688150b4a1fbc8da868f030a1874319862f034614d449681daa45b18743e94fd786123f5a904c25123c522ae2a987d8912b22cc91045c9903e169430792090d1e1d2c86c432d8e221b9c44a85c9065a22aa61fc065156e231c54f85931b2a19fa109c6e7095230fc10948ab93d229e464a87c31155374e55b80691ba62a7a915c2c700d522ae54187f90fea1d945b4892b12de26ac4c8921f230e48a453889ab12de24ac5b487f90fea1d944c8921f230e28f49058a5b083f309c2f58f0f0b52066c05e85d1067e02244d688ab0652107a914c5fd104a18f465b8e53244f3df43ee518799123e92196c5c914f2225464a87110f860cb24aec3710cc6198432e895d0fee1d9442688b3244237b4757cfad12a925761b886630cc21fcc2088e8f240a21344aa820505760b0441c826112ba0122196ca8313d21b9c1964d0584461b3c682834a865b02ac4c8892b12de26ac90f832d06c20dac1ba8a17139e3abc59d92251c2e296a757c92b12de26ac20087f31b461b2c52d857924490cb690f80ab132224ac4b789ab09ea0cb451e91871676489452d920b14e2198c9028089040608744498eaea44b199c2f58a9f156e488e323921ca417207c2d289912416183c39a8ae10d1d48163318deca4072b2411183252405))) (q (q (ReplayFast.packedGroup 6 0x19628d9c159236541b6373811d238a333491e906d1fe948f629e8f9d23361452836c6e7023a4714666906d0f2609c413c91c7244b01d483451c780f23b0c0c48336a0db1a6c373811d0e1a471466691c7071a0f8491282a5054641b429a8b6b11da00ec01f90a7a14e303a836c63900f2482491f81690802109c7ce906ca44b2f841e085350802318c39751c78dce04748e28ccd24060a8c15291c510421b9c08e870d0d3648dc5848ccd244a14d42b086370f621dbc8e3522580f241f4902c1590c6d41f629d87290b4e41f2901cbe123bb14d439851c782c2057c7658bd5116a0cb44a64be197c201e2666cc4f18263f5456789ff053a23ac6ea911b0eae33328e2c11d21e61f128dcc21920c5450616c8fc903fe082460788eca1e7304c8d4503d8b4648f2609c3e906360a741f7c20f05b104761f7811d20fd1e360ac863287df047481e811d23722a1c1f7878d0f3a1e6439a8a7b0e222b0c3a48c13228228b47ec8a3f03ae280c51683f317f243ca609c9eb145a2a1c34d89af12e624bc37391c514e61984331921f1322304a8e2ca2d24823f6451f51b9823a40f408e83ef0e962b0c3a48a870e6a45040ac90d914063b0c8ee5141904a29ca84fcd7b0cf22adc2b788c30cf90fbe08e83ef20ff1f0c50143ef823a0fbc81eca7b15021d647e88a86a057033c08f43ef823a0fbc5014e31999240f44a04b7f8822461a559c76309a61b2a1f7c11d150e29ec34d89eb0e221b9c1f78ab316fe28b47188b6913221a6c539921f135e25cc49790670ff138c608e8a7b13d62a1c388869b07de2acc539899116fe28b4373921f135e25cc49786610cc6304e9228a9f1b4a2ada5bfc3e116fe482455583c10a6a36a40af82a31f3a00525bfcf9d084a109c8d84ab38b4a25747fb881f0dce46e4920831d0eae1dbc3b891b103a22fe456e8a1887df27ac51f83ef156636e45164ab39566304c90480770a6a16845bf882120fd364621b8435236119f654f8593036e19f2559c5a512ba2aca1f7ca8708e2364429a85a10ad6257431c913907de18dc61f8da99e8e05844a04d91950e2644238869b0dce364453991390c7a198433183ef243e30fc9048c21135e25cc49787570eca2a7c55b816900f219646ea8acf128136465598a2d187e191c32283d108121c4c4d78973125e2cec3fb87651322211455b888d153e06641d98da9076130fe5968a2c95673b0c5598acf1faa18bc4a0853b054a466c1e3815f1c612ace86c829d15663f241e389410c5a3d1a2e4c29b213d0fbe29e91c6867b0cf43de432d9e962394055924c830b028c0528460823b0cb4388811d030a0fbc20fc7c313fd0fbe493896b134e13d453e83ef0a861d2429a85a108e215ac4ae863914de17f465b88250fea1fe46ed841e87df29f4493896b134e13d41f78a3b1b2229bc88f85fd196e20943fa87f91bb61d0420fc74305da30fa1f7cdb914521fe42008f451d8627fa0c2c11d065a1c4420f874708e240ac27a86e7030a17244f285fd07dd3fc60088e3287df27944c1894712061a6c3fa8b690ff21d9420091410c7618fc3e18c3f01720ab44ed807907de3d122e4c1850e8e11c4373902b09ea17248fd869b0fea1d9491b8ff08b931a6c3fa8765161248dc8fd85c8a0571d1c29a85a10ca215aa7f8c7f908022da434d87471fe217f48a086390f8627d440b902aa28319ec33c8d95109223042c984b70a9e1aea7f8ca39125a1f0c7a291408b931fe42008b690e8e13d46dc8413153217247f8906f8a6a16842b54ff18f8627cc7a28ff120dd17262fe8849106a0dc431c89290cf630ac1568453009237b41018260883f0474196871109ea1b9c20f8903128e260c4f685c913ca17f465b8f4b104a02ac5b48743187d17262e489dd0b4a257491245c99306251c48187f50ec61d944728fa70ff1107e08e85c923f6107a833cda5156924c64608592883f04743fa8757065a107c03a9066883f1b9c08e85c9238a481434d8b09246e1fd43b287630ff2107c196924314be28142008ff7240643c41bc89311b462c7c0d28cdb122a18ca921c7f908021a6c91b8b091e96264491489fd240648865139207956a20a63238828a40b1a6c5849237148228e47a59228a38b172408e832d0e221b9c8e291fba25647c62fe89a2a38b113c41087f523e21d5c03b87490a6a168483fd07f0f620bbc39745c9823a0cb438891c506e20dac1ba85a512ba17248fd89868b931a6c3739237248a16944ae87f516d21fe43ab92410b9228d461385a903361ef442680bd10c203b2901cff7240e2aaa8f8c44f0ff2480c4c891f0a38b0cb4388811d238a4814910522596fe4902910c6e7248a1a6c91b8b090b4a25743fa8b690ff21d5c9209221083e28d2910c7f9080216944ae850b197a48244fa52078782056438151c58b4a25748e28986a40b113c2d2895d240a26448f88eaea40b1b9c2d2895d2407113c922869b246e2c245b487f91f4e47c69218a049f4f3d2c8c3411d865a1c447d3811ca0931d1c917829d07da3e7467f9049078d2586200896122793e9e0c287c3073202e44f989619fe248ba251c1bf0c160ea4340854b1e150b863e18986823b0cb438884f50dce04744d3896b124e279c53e84a314de447c83c88250cc2198c2fe87dd0e821d0c4b08f0304b60dac1ba8a151c2e273212dcde70fee) (ReplayFast.packedGroup 6 0x19bc64a8a4d181e1f7c0ff82bf246506560f88c95023a1c3412486e7032a24cc4bb89b314fa2a0c528923f17f626547dc8c0f096a2fac300873b211106560ca832d9fe628020cad21f074a065484287231b9618f44128b27135625bc53c8a4d0fba0cb425a923122fd1c8e5378a711246268c39141958cde0e940ca86471b6a3fce39b8df50fbe265c3918a4a9b6b487c86c8acf135624ac5268c0f0fbe0afc420887b040e078c8e188f0832b2f343ee8a4d0796303c0ff8194999b3254156831b199a36d44998977136629f45418a51145e303c30084b517d62fec4ca8fb91e570ba40f285791d8e3fcc2564db5855a495486e8f2b14de29c44d18db4a1bb0ab410792330c7a437292ac7c50cde0ab41079233992a092486e911ba23647166fa87df132e292c3918a4ca237191c90f87370fae26ac4958a79149a28ac41e8841246602ac577888710f63ab41038329075d43765e68bd1212e2934851838d096a1c12666c2ad192a33343379085189e2de4795893312ee26cc53e8a8314a22fec4ca8fb917d62bbc25a908985d2079476389891fe7381c8914f2b8c7a32425bccacf00ee0fa410782d905320a545bc4ccd999a25dc4d98a7d150642242e38bfb132a3ee41748579033e20ba666cccd0f89388641b88c3008e3e526dad2331f7133361d2807704920fa410782d905320a540ca8639159e2de6319862f02be4284136c0950a8106565e687d90fba26ac4b7892b14f229348518741096a17140648175066e3df41b0819483e307c43a48ac30e961e6c3cc8735199a047438682490dce130457d826d0fb2476431e91c514dd2bee86c88eb8d2a05ee0bd86328f272de492e41f19e5611c4666811d0e1a092437381f104db294453e869b181e180491f82bf096a28bc4d9897712661c4c1368a750cc2198c3c98d8b224636d23c9c7bb0b5a21dc0f281e719961fcc3b283b7075e210c0b68e2084db294453e869b181e0afc4d989330e2619bc81e925500f215540b48db483e333347958279023a1c3412486e703e209b43c986391fe618f486e47938fba1f64160911a84db09e4238903d21b201e48828afb11d507c67958ccd023a07c413687931fe718cc31781571fe51e4e373870d0e1609e412490dd0cc2198c31e86e704921c3413c90dd1b4a1f743ec83cb05821d049318f9d09e21e4c57dcafb24bb3e74884d25d002543768428a6f1492248c4d18967128a1a6c7a584b503c61f7c5778743040e21dc43e912310891c2e510913f14522ef492f87dc84db04743868ccd1e5607c484282790dce18e413687dd0fb20f2c160874124be2cb41ea870b0cba198433191090a6a242431680790312031c83e90791336246c4af9162a0fb03dc80ac62b0bb51c2e5378a4914721a6c25a838d0e162bba33bc1ff0ced09e600d901484db333431c87dd0dce04743868f2b03e21f6492f83d50e820b041e592610cc2198c931820b1f3a13c43c980750302062419b8637071a09b413c907d03f91e4e03c853520d225f43ab87930fee18dc200839d224a178c86e526391c600c445a88ad22c549868428a491246268c4b38945096a20f40f18dbd0b79497e3a090851442289c4878953131e28a425a832d0b8a48c60ba8f7c83e311c438682490dce40f486c80791faa48c48828471207a07c403c429183aa189a0f8c16921b23f54389862f155a18cc5cf814902fe05ec923925f08123f641e888e518be1d041d983b10eae0b9c0f882912216223445a88ad1089497e4a6884b24bb1dc48855247903e2c62918c1691442243c4c78a29096a1a6c7a586bf1e160afc422887d040e078c88288d4a3570e3440f8b1924b20cdc92d80d8a2371f743ec874113fa198433189f307aa27fc4c389071296458a795c073199a04743868f2b189e446c83d91378c6618bc1ce918ea23704746278fd500e6446c7d19136a2370c6c14d8dd504121d5c1e587dd227e2aa48ca823122353cae666811d24623cac5028a2f1faa42e45208fa318be46ac49a4f2ba462333408e8f2b0f8944de04889048413082414d82d89e573cac85cc20f063601cc03b838d103e3fdc9239259226e0cdc85c80d89e57083c7ea866f06361b9c7d18f2b0536375488d875704321fdc665913c9f4718cc556815d00223e8c88b4f2b849200ec4a688e3006222d4456803f1e560652918c63924621f1292dc1d10d163e8c84a5259872e076424752578a7a0b2a929cb4501ee1772918c6e7023a09243868ccd055a19bc92a820f06362f4492982d9052e3e749188014a4ab24cc4bb89b314fa2944517869b0c0212d460790bf0b7a1eec43b81e503ce332c3f9857d0eca0edc0cc882ea4a7083c337831b00e60ab45e882d905360a5c90592410c6e14ec0089231831a491c91892519452493e5968a3aa48f207c0e88b18a463490c34d923701562c243ec8741248e12d475b923124662cea921d2431441491e8fa860124872cb4519524182ba3e74870520b91aa024404a803b007e2cb413d838d1095333608e870d199a1cd43a5923f0e6a482a91fca7d14a2471625a8f0aa36714d47a3506d8a6a062403c4ccd823a1c348e28ccd234241e2666c6e7023a4714666906d23663fd28eec63d128946ce91e91b3054a0a8c8ee86590a6a18dc0b088eaa3bb06240ac86370a7623ac13bd1c104ee00428d9d1b323ba)) (q (ReplayFast.packedGroup 6 0xf9c90b8a3285930924494864d055a325420f82c9093b3394210c7c314010b265849237032a068e8429237096a3adc3e18a010eb207c20cad085132e29345248fb9132a2fec32e86610cc62fac1748833109220f445b84d5093a12bc8914117823a1c3408b8a4f14f6065404782c9145a10847ea8a2d0e8e36e46aa87f50ff228fc50c87570802205c18f83810be612341ab8f9d0e5a18cc4a081a31aa51086494865312a229746dc8e128593108491742b19f9e1fba08bc195011e04743a3870d0dce045c1589049145236e43fa8a3b0eae205c18f87ef21521cac2ab892c85631b9c386869b0592045c3fa875705623f543a387130c6618bc29a853b0f8643fc2d390850ff210043fa87650eae2da4895869b246e2c243ea85ef1b7235542568857113627f47d18ef9146517be8428a2119f21f7c6078315057e42a42f742b18d3631ba08bc7470c7224a43269085022e29bc33c87f50ff216343ab90c312c1045e34d8b09246e31bc3269085225624a415686390e261f543fa87f916d21d5c3b282b1228e17bc6dc84ad1472215c44d81168bdf44ac5138a1f0bf635ec7d24195832a41fc04745918802102420a8a3f1c622862158c64d125219443a382b088430c6c3a3923d07da1e4a0cac08f032a047200fc3810be6329400f42b1a1863e742d341958e1a1b9c0ca82b10dce1c343a38195084241e4326881512ba0b243f787b9079624b4824896118ee28a2210c69b05921b9c3868591192236ec3e189f885931d1c386864d102a25743f78f9d18de18cc0bf8079059224943c887710d2a068c87042b18bca17dc2f7864d102a25747ef868f03aa073c3c8859d00f246b414b8e56832b107c34d8195246e2c242e382b1192216443fb86cb1996067c174857911ba12d460787df1d6e079415f8a9f1c0e10822c8c7c319221a6c91b8b090e261f542be876513fa198c25a8c0f0fbe3adc15f884310662a7c6df85909f472c2434d8c0f0fbe0afc6df811691bb268c417459190b6237408bc69b096a1f7c2de85c50e8a16b403085910752140c08b80d09df32834718c92d07023d0a648c7c313ed31be3a3923d245e0fb418d829d22810ac63a3864d102a2ab43f78fd50c6613c40bf85e318de0e720cac5e5210a19345568fd52349023e0ca82b1011e45e25dfc173065d023e1588195023a1c34373808e95f71d0c35e82bd0fb5023e6488c9515f6023c5258bbf14f1023e64a87f50ff22da43ab87590eca10044d5896f12562934851808f0fbe280431787350e863e9c51e831f199a155c84a4afb8c72324457d8bcd14f1324685587f495f718e43fa87f916d21d643b28401135625bc4958a4d21462ef43a18fa71922023c51e8afb21b1384e51f874b0fea1fe46aa8757080228646ea8381194a250429e8bac9b6b384c4f947e5814e02844cd84cd0a010ac60ca811d056229ec5018a870fca1a6c51686e716d2487c72689af12e624bc3fc8db90802419c51f8da914e51f9654386e70e1a293c34d8b69096a2bbc90f86bb057e1cd44d78973125e1fd43fc87570eca10048c38e310fca28fa158c2b10f8915ce2bd857318c112c65fb87b709612f8e0448173208d0ac63898195023a1c341588be312ee26cc53e8a51247e28bc34d8b69181e0afc3fc840121da12b46d4889b14ea17ec3a24be38562065408e870d17c6269c4b58927149628a43008e4d0fea1fe420082ed227a10646d4911f14de3be43ee4da992ba33325f1c2b1032a047438686e70d362f8c5b48da9210a2c240559237225636d2795ce4d20cd36d63fc8f4b0d361f7c3a18fa7245248826d4cbe30562065408e870d0dce25746da807902d22da43fa87f90eca1004666869b0c0212d460780251e961f7c75b92370e862ad46d44db5855a2da43fa87f90eca100457d8da91b72255c4c989131e96481a6d4c90f12a6263c7d38a1e95f70c6c57d4be38d360ac40ca811d0e1a1b9c5108be312ba36e43fc8a330802333618f838d103e3fdc243495d8b4625725f1c99712b6245c8ec8a49165a487c9144afb871a0fc440f84868563047460981950fea1fe43ab8401244a48220cac11d0e1a1b9c0ca8a4f05622a045438723896a26d225dc64109750ac60ca8a03032a2f8c5168a87023a1c345278a7b135e25cc49786e7199a29cc57d81950dce04744978973135e29ec3868a4f150e2f8c5168ccd14e60ac413c8722999b1a6c90f8bbd0e863332391c47121b21c8a158c19517c62a1c08e870d00e60ac489c8c4f226d0ac608e820f063601cc51682b11faa42e451f8fa3128237543ab8c5e97c706545f18a0295f71e643cd874b15f62b0a5f1c195023a1c345278a7b17c60474386819521e6468489c4c138e96304a666c6610cc63694833883d22061fda3c9c29d1f9208244a04723a07a01e43c9910512810cb66d48636856318e45e88b2d235628fa0f8cbfb132a3ee417485791312131c0cf884d1112225c4418bdb03da08a420a82e50e760ac435e419583e2325408e870d0dce065439a91c5247d06560f88c95023a1c343738ccd032a0cb44998977136629f45418a51145e48fc5fd89951f72303c25a8beb0c021cec795470b8c0228ca196cc95065a325490f8db5210a1c2c39186610cc636946e58825164e26ac4b78a790e86458a6dacc95049219bc6da8eff17ca2f3415e911a9b6b) (ReplayFast.packedGroup 6 0x9dc396915900d605a40c4818b066e351c1b0837d0802426464090c918d2078c92891e9151a45348978c0d197e061434d8b09246e487c2578c76997f282c50f8e6313b931de7708b2d1082276c504882b016e2b2246dcc4f22b109de3868c6f189e17bc31c808f0eda466c7ce872d0e564564152853d0c5a05a40c4818b236e305463b8277080210f48f68ecf126a347c4718031115a22d446d8ac9132212dc2578d6c9923364c02d899115fa399263bc617168a03dc8f44c6f9f02023a5d8c2f703f6091a5b5ccbf143e2c0450449618a5a14c4279495d8c3a0e4c06b81d51a5525662ea84d115aa0d224a0c0c9200924fe2f58a60924b1f6c64487bd07ae21040f4887b040d245e2008cfc91d712bc26a48658b761aea117c22f2089190632087d88f9327044e18b2d13a5167e325859f0d1d142e1f38425224a0f0a104c5ad01a1023e047905b04110ed640b87ef091e074c49c4209811e142c5188a8b076a29fc34d8a89041229dc2fe863d0fba1f245034209811e281c04783b51516142c518820910ca2a2453f869b0e1a294c25a86e70fbe420c39a895d21723fdc03c81d7248d219640f8a7f0d362a244bd8937136e1b9c38889ef236a16940ec868f10ca27543078a611bfe1ef490f899106521f848748f29095e033c44dc21310791f8634d87bd06520cac90f8647107a22e43f08823136a23ca104c08f140e18e4047850b14622a2c1da8a7f0d362a241048a770bfa1f743e4c3cb11361c341c687c8913729dc3738a891b4a29fc34d921f126e26dc1e9883d115e1f642fe897b0e2227bc27a8f030d7e12bc109821d06523a3c5ae8f0d0af616a426a42139b7a414c4114209811e142c1da86e7103e192c86c8ff7063a084c386925914a6014425a82092105084e1da90d9063a192c7fb881f0c72023c2858a3114fe1a6c54486e70e22169444d81d903a21a1c02782130a36130c5f786cb06f234c43ab8a61212a3ca40648e8891371a5c5fc860f143a37fc56247a589862d72285c08f0a16281a2c8c7492365142e1da83e1074a023c545844f14fe1a6c49b89b70dce142c3d28d61150a487c35e8bcd17ca0af43238f368a17023c1da83e11516164453b8c4f0a151f2652987c9181d142e04786390dce2f345428a7f0d36487c1da844f11361c345298bbd0e86142c232489b876a023c3738a7f13de264431c8bcd150a1a6c90f844f0a161f722f7c21103f2480a285c3a5126e26dc79b8169158648f40b4850b00f1164631c8a8b0b2217ba432c5e50c0a47923f0c4af0b661ef4195832910451e4e41e8ab71092230c0db8894876b1e4c1da441f902a107a3c9c08f20b517ee3ad86cb0af2427a203c299041a3fe21dac08f080e0ed454583cb17ca2a142fd87930e6a0b5c3f091a923b51e4e54583cb17ca2a147ea8acf127e3cd492e45fb9eae2a2a285c55b1e8e2dac49f44078bf60ed60478a8b148628c47ec87430e8235841e88be5165a29fc34d8a89126e26dc644863d107a210453b886510f6142c3888a530492303c10380030652079c1d783b5080e052a285c8b914861a6c4bd89370dce1c344f78959143a142c5308dff0bd63c3c57e832b065214a441184af09a2127a2fdc08f0f261e9404785fb151635843ed817914860f5c44d8a7e91bb079c6cf489b8bf62a2c1d2869b126e26dc3738645107a221c45c88dd150a1a6c4f79061113523765458d6115121c343ef8a5291372a2c3228a851ac21a6c84184af0b6632a435e81e9051e1c74390875b0a4d1e965678fd5127e0a9467183c703560564561925c8f272a2c52186390bf62cb451887930ad21d2c5618181140e2f8439386368f27164491e87a524ba1e4c49f853b16d5215e14e83c68f4b057c1e183c7035a0a9449f80c70c6e06248df4793a4ba409449f82a31f91164632790d91586164414e876f0ee240940af83c68bf72a2c2f7cd610fb1164614e923d1baa3f2449f449d85de1ec220fc64d0fde1e6c20f893888430be41e1441f8c9a23aa1fbcd310bb5082686c831f0c9e2b0c1048da9248e045c85d925b007d0ef63a983f70fdd09ce3c6807883e3005476541959fba1094245411d802e036208bc38d041e09ea047c11d0e1a023c08b819503e22a0453d8273145a1d6462f8fb9155228fc2008591143201d41c08633073a0d62139c11d0e1a023c08b819503e22a0453d827319ca07c45408a7b227218cc31789091f7210041de9183102e0f9c18f9124877b3b6c80a4273811e2b3c0ca8117023a20543c689390c661fbc1de83bb07ce0fb48e1894104e6424a0f8ca81149e29ec328864d1f72107c2c881f11459107e83a918a83e319447e789290636193420081f12306205c89291ba83e33b6c76983c10c5618b43d285da83471f0c8564195811e107c08b86e7023a1c3464a8249032a068c3ac923719ca07c4164c6010bed068e08b8421011d065608b81950dce04743868a4d0eb228845fd8fb9155208642009147176228320cac08f083e023c08b849d011e1b9c08e870d022e0b2464a870d04921b9c0ca85ef034517de25a8eb68bdf1b9c124870d032a20543e1878d127218cc3f7815f07960f9c7e783bb0b461a5434781b103b604cc2f286131f962a4c8ad87590fca48dc0f84195922e256c52687590bde18bc292871b0e7606522f7c99712b620543c689390fde)))) (q (q (ReplayFast.packedGroup 6 0x1b9c60a811909ea1c343d388dd18d6023c4068a8d0e1a1e3c60a88070dce34c44998977136629f45208a7514be48e450d89ed06ce418411186cf1cc213447878f99064a26c44d688410cbe35ea698c70d011e1e3c60a880d19231b9c4da8bcd004e15448ca917d179a18e45f286e71dfe0af40bc83cb0e6e0e947e8862f0a4a1c8414381e705ce0a3c1e0888d0802211463bc185132531ae5468c9514f22a0c4d5892b147a29c44f48a1714b6359c1b3921f0b5230344c8822319221b3c2e7834b1912102c76348dd982a2b4440291e9087630ec2708e47002e2b3c62790728f4f023c1488807003a1b9c50083a518d6281431c862f0a4a325484389ff17ca1cdc77f8fd1004e15440bc8721057a1d744c388dc8233023c148878f100e1e643d3880d003a325437387111a6236a45bc81191aa61c8e6cf91d922a61c8c63b8a749b9b1b3c1a087bc9aa7359c6a9411995a22014319862f08760efc08c852d17c136a604788070f89359e8c98a829a631c44124808f100e1e3c4068291003a32543738639210a313c6988d671aa5367e5e68a51096a43026b3c805182a10045e6893312ee2904528923f14362bbc25a873b06ce16f43dd8f9310ed354e8428a83135625bc4958a3d149a3b8490f8c89096a1f7441e88411f3e16f42e283cb1b7a216456885ad03c6034460a8dcd20e63a54478810d1202410a698cc6b140119d63fd91e90f96351c3bd90de8bf71d5c3bd88f90026004400a900d1b7623b2148c08f0bf60a443e187cb0cea351a637d0a10a811ff63fd87cb1a8e1dec6378118852317ec00e808f0ffa0a44386817b0c72425c86487cb1a6105ee2d291b5210218740bd8ee28523023c2fd87fd1aa61b9c1488a7d14a2297c6088dba8523007484b86390c66023c00e85fb0ffa354c84b86390f961fec6a387910ef606ac840869500220a440b14d538ffe1fec63790e30f961dec30781188ffb00742fd8c95011e1b9c625867d126625dc4d98a7d148228bc53a8a831aa601ac63b85a90e1a1ef457e90c913da0ca483082890f9637b40c68bd50ef610fc3fe4d538ff6351c3e5877b18de2f52625c5e5151a176c62585dc9a631fec6a38d1f8ef611045ea4c6f835a06ac6378636997f1cdc50045fb803a023c403880d192a1b9c33e893312ee26cc53e8a41145e29d454185fd17d617ec03585a90f7a2bf41948d47080231dc27a870d13da0dc483082891e4237b455b865f036e230c7c44c7794fa17f42d48afd17d626cc4bb893314a248fc87e84cd00ba12d439d865f0d9e0bac8918ab88bf700740478807101a19f454186e717d629d42fe8a2f148229f44d98977126617ec65f8c950c6618bc6a38c6f035603741ce80c5152a24640b48c7709ea1c3486489ed01fa10fc1a8837120c20a244e98bd5066e06fc2b681ff023e1e4c2dd86be98ef1b9c3888a5112122bbc2ed81ff0c560e4c19b467da12e44fc8c987371fb2372c51c45fb803a023c403880d192a1b9c31c9097126625dc4d98a7d148228bc53a8a830bfa2fac2fd8a5f218216a425a84af0f7a2bf4528832906561c34109882713da230483082890cfa197c6f645fb803a023c4038639101a425c54186e717d629d42fe8a4114fa26cc4bb8933197e32546a3840118ee13d438691e9219227b406e80fd06e23abc83089d30bf606fc815879298ef29d42fe8a2f14fa25dc49986e70e2231dc91f8249096a2bbc39d85c50b7a07fc06487bb10ee079414686cf075e130c1e585e30bb60cdc09a862a99fb478c022830a997f474c0474c6fa3d2463a634d09714092d5e0eb8694961310ec664809295af432c502401d811e00744a6c8071efd007600e87c484eb004413a494594a24764921401d811e1db400e87990ff5238e33d9198803b0074047876d0fc3203c3fd406b91c6297a00ec7e100e6023c3b6872d003a09e403a806b128a441c92e4945a25a18ca471d153146a2cb451148db8f7625b23f0c01d00d631bc04788db22b21f0c3b68dd5041e0c6c39591190a7a1f8449a91dd2415236e047876d08e201ac388906f00f2375400e8c6f0f861cac88c853d04ea1f86920863284ef16a474b911f0c7a44fc4d187e084eb24d446a894d23ba2cb200ec06b18de023c3e1876d0dce09d403a816900e60fac0ac920917c22b045ab8401087a1cac1528acf0a7614f449a894511c600c445688b5129a00f4020894923ba17f434d85e306ce007468f85a9096e12bc7708afd108226c456b4275811e1db48ac829d20c901ae637808f0f861db40358c4f101e044c3968801190210cc92e406b98de313c31c808f0eda01ac38882750c5609dc13c87c911b606240c58f9d0e5a13c42ed8b0904160cdc1b08d47080231a485f84b518ef490c5284c6994ae297c5118e0114692c266408d4684ef313c46d80750302062c7a28be115822d5c21e82a51f3a046400a88e911f20044767900d01ce46bc4764275989e0e4c13b827911b606240c58187066e082c13a8147027a188c2f7c0f7007909de1c98c4f11b601d40c081890316061c7a291c7158210f413a8147027a3e7431185d920fa359a035cc6f189e023c3b6870d04ee17bc584818903163e74396806b066e0e846a3908f190117be3868c4f011e17bc58480750302062c8e38b5707412c266279159011d09de3868c6f189e18e4047876d0dce) (q (ReplayFast.packedGroup 6 0x411621e87fe961310f48214ac196120584560504382be45b413bc097200a09da80ac43b087a212a802c53d0a292c263c282a3161214f4399500188be135a7fdc53b240a0a427fcd07b0fe93fce07591209fbf2b0c84a492f83423f7c5448a2d140644e45468a7b125e1f0c543492f94ba16a470c8a7312e626bc49787f91b163caa7efcfdf0342107e407841f0ffd3f7e0d08fdf14593f9e142828105e2091a7efca3f14e6280c3e18e43150d3f2e7ec90710fb1311e3d98c470f5923b60088015002623b27d3c7d50cf934ce30e85a51a653e962d2861d21012d9e2d08b669ccb008c7324c5d8dde31721d3c819074d3e8e30690009f271bec6324f7987d63de2015c6ed0055394e6c98e529ba706146e94e659b26399272cc60d1cb139ee2288e7a9d1b0294746450b8626142a74ec5e91d390e9e3e183a69bab0de46ea4c17921e305a186c0a5061921de0128876862313ac1884f89884a464277ec6e901551bce3798efc9f031bb49224f57a3da360a3c6c6530f193d1e04a91449e8b1a8c8304f1586fa3fea12bc81f04ad371e37f8f1496131e1458441178632045a6b1d0bb1fa9312630b8c489ab709046ad4c4d874a358a1dec817077915162a28dc6892b026c62642d78a8a1252033c2d700cd2e361cb8b8c9e6b028c05284629e07197c0db867a9df3127c2e8865b0a513b8e3ae82271661234e56d88d31f413b2e64a87bc9d6f1ed469c85a697e716c45f94eaf83fe0cda668ccd11009398e261858d0a31391e201832306ca2b2a700c63d13f9347e1918a0b1c0226fa482c011002a314468f80750ab6241206cd11f1c8d030e061817d01b139865968a429c8f28a49278a7c9c7f15a42b087b49c6730ec008908c9c630bf41234e2f896a294a709c1f7007d380e2d489e09bdb2d244f04dd5a04243ea6ddcdbb0bb937460d0801c9b77176c4848d309b5329843ac8a5a9b3f42b45034d79949a1d645294d6d8c9614b43174d5395b646c26a3c5a31fed34c63178e030c6d347e2c3854099e328f41b38a1699bf3c3c51a4cd1813242ba445c43f10090b7622d845d05ba063c4454cc78aa248b2648c811172931be4088ee898d7054c3184c4b8b1238fa60bc98f1e6d304629d82ca96f310cc67c88f9201a3b3c58bc323182d2b1e68f87fe92d30c8c67848dd834e06b40a2489b871a082c19b48098a6a2b1a3fec2070d7d1ea6218843317a91e6e18c84848f2306941ac472389c2337a33aca2f14be1c9450d46718ad218ba2fdd12914f509de21e91c1012109ce0ce8dd082f7156c31b401d811e00741398277100e1ffc21d843d02f509de0478d47003a023c139843b087a46c413b87ca880f14ec1488cd1155909de047801d04e609dc543432d87d2101a13bc43b087a46c43cc8277150238bc56786330c5e43ac0ac83bb0a5a01e42038a0284ef14ec91e832c84e7023c6a3801d04ee023c4038273143219d453d869b14ba16a45628a2c84ef023c6a3808f04ee203c00e841f886610c40bd429195863e7213bc01d150e28b40478a3f04ee20346a383d1080209cc50c83231bd509de00e8a73145a2a1c7218a3e84e7110421f817b8f9646c208cc3d11fb20ebc39a8e5c803b023c08c817b04e6474400e4273901e107c326892d1a8e168c7f3401d811e0464407817b172a19d400e8c9504ee17ec386880f172a19d4373827314fa28bc52f8a1b052227b22fdc80f1b3e18e47c587910b46167458b88010c5e10c4637427794b628ac3928a1682f7046404791d1011e0464407867504ee1f0c3e585fb0e1a27e44048b971a8e360c2198cf911f23b3c008817b1c6517ee40787cb0cea203c3738d470ff610cc2fd42778dce023c08c880f189619d400e8c950ce2237413b8a2f0b521ef41918b95143509de37388dd0e6e3bfc5e68be51bea0af413b4671935625bc4958a5b150629c46b38f9f1456487c2d487d9095e369478687430652226a148c36b04460c8c4b4427398223f420bdc32312d90466391808f052219c46bc81190ffa1f0c33a801d192a1b9c139871102f618e486c82ad0f362f343d3c5eb14bd1e6e5e6893312ee26cc53e8a4114be27b491c8a1b21820d9c56e84af0eae20044b6840113623c8442042738e46023c338866f052204643fe87c30cea0e9400e8c950dce09243868d9f0c721e9c2f290810f361ea42d18b7904e51e9e6cf8c3518d624cc528923f14be48e43d34c6b97ca1cdc77f89b51bea249261ac9a70fca265a492c551057a05e479b85b312491c8e04782910ce235e408c87fd0f8619d400e8c950fe21b9c53c89ab12de24ac51e8a5b1506285c2d485eb243e2bf43918a4d0e1a05ec4f48639132246742578c891ada3c3a391c5eb0b5213346dd84b50fbe1b3c175876922461d0c66346718e4619c438681190ffa0a4400e8c950f86023c6bc86e7189619d41d28c3511ba24cc4bb89b314fa290453a89ed2472286c2d4837120c21e3c56e8afd0eae20042008f211ba530d66bc8c9091bb295c6e58a5e8e4719c438684f50dce023c08c87fd0cea0a4400e8d790f8631aa338c6e7003a023c08c86750ce21ff464a87c30e451ff61488119011e351c21d843d0f9639023d3c4b50b521cec89188ca8ce329e45388a4d14b630d426684b518c219c48ce46758cea1ff23c7c73b12a9046604788070f1e2034148801d192a) (ReplayFast.packedGroup 6 0xc1c22d475b8466441221dc4b5149d00be0d0802f083e00bc51f896914e62a1c31e8f41087630fa017d225178639143ad8785005e25a44458b9700d620143fd877b0802036440985fd1426388c51c4e458bfa289a5e1d22512d21d6c3c2888b172e00bc035880508021fec3bd80d91ba20bcc04b809b1786204c7e5873524ba42dc3d791791c8a2e7406e80c501ee18cc7f7863923322cb468f83471415204e3c288050ff61dec6e88d6305e60bf42008b971116026c50d8a4121920c8c34d86e906ce0d1c06e85e30bba13c4288850904fe204c7fe4bc38f0a2e5c40287fb0ef63744517913f143e2f0c51382f3012e026c92e90b70f5e45e4722858d173a1a0407b91869c470c8c6f5477ba3b21e6484c475ba44a25a40179229172e1dec44588050802481c3ad4deb87a237aa3adc09b245a325406c80970cfa26cc4998a831436290419183670dd21ef4711834701ba178c2ee84c323f613c430b86cb13a61d6c0718f66a45b19f45175207805e48944b492290ef6201417e840111162e5c04d83cd012e481c8c58c870bc6052426184e5245a1b9c896522da45a19f44a28977143629048db84b506460d9c1d68c0f0f7a13fc71181e5049e21da916ca27145e372c5155229972e01aa8bcc09722f2024a8fdc01923f541d65138a13080628e21e6c5e5210a176c2ee84dd231500be2e3802f079a4894497414d965a28f40a68a0a95b3065c1d6467595061a8c33a43cd805e48942e38969151a0b6c3f8877b172e222c901871320ea03641e68abd8dd216a4914863d157a287c6418a0a957b3ea425784b7096a18f460685a91d2e197c32d8b2f165a3b844c78a090f2620cc4268367019a22fc4acc9b115b225621e6c9b3126625dc53a8a2f1436290432d865f0dd22af41e65229944e284c562c69b1589489621d8f40a4432cbc78f883d05820af435e515b8e7a3df27a0c77b100911b632f8f40805f25a42e3846d22b610c421f920308da0bf404b809b23b2044401752038cfa46dc33a4ef98f8627d256cc65f0d3616a42e780e90d9e2b542578ef884e716a474b8b2f14de268c51392030d3617442648afd04e525a63bd8ad8879b41244b443ad879a116c15783aca42f03442df520b879a2ada903c0190dca47ee2528c50a3d739045888ff098e300d4638456f8c7a16a465b8c0d1cfa309c74b86790cf615bc8f54ff38b521ef43538e7d1fe6309a83ac06b0b5241d48f3ca39143e282c52083230c7a3c3283ac2db20ea03648f3803909a6134459791fb240d41d65138953131e28a4517913f23ce134c2668fa91e0619e4419854b20e9481e4b49205943646545965203807229bc50984d309a225a28f6c367167947ae0c8810f134947a653786ef1491380637486f514952b5e5028e0115ad479e73e806aa3cb29cc6e58a868dc71c1c37151db895e00b28ecc097013644b467751d3824625fa48ac915091547462cd87aea37746ec31b51c58dfe00728e1c387009a42e28e0cb6114f946fe04c91e695272a4c5014b1d963a26f28ddc585094a321a6a1c3971a85152e2a8854b0cf146de34e8a82a36b2c248d84b5f94a22d7c52f50ff9faa18bc319853502a62b0c87f51b39ae2295a8d6c37d06b146ae18d820f0509469653e8a5f14a22a0c8d0c6e91889467618d828505aa1eba136c09b09da4284811826ca33713b436d51919202178a3c4c433103900be3be87890a7a13bc4c2871505ee00bc3cc872c8f1345b44be82f9005d110e4028443087e08e478d85850dbd110e3c4844284cb0c64242826505b13bee5f28a2a8f131e2477d5129a2520052639c1cd18e5463e5408737150d463637a86f713bd462e6988541190e01d41ce50a18f0e3342136cc512142301c1365187837e27028c2c7811df545fe5c78cc4a2fb441c2529118a2f314f46284ef19446422c5048ef1138145b63c08732a2c7057c21e9146a2b710ec23651598f0e453627486da9a8b090436f4929925235128a3c09707912ece5d98012858b0b1415451459482103c50d50539a8a0f0a1e4d05307910bd617a82f10db92f861068be0a283463460d513b82be321a89bc29d0e961cb288dceff223505ee0b0817b159d44be36c87ae980f161c2c28c0a82f705ec603512da2321c5457286dca25313a45515121802a004c860511b9bb2293288cc6e1169e1b6a883c5870b0a1b6a882c6dd0b121b82881c15f035a46ea6bccd791495416682c8ac30e5d43f62ce87b3063a11cc86c8694a1f71cdc84e50f3959e0a7c14a91c3012543a62d48a0ea1c3365422e50dda00a057c8e0916d0121401604b80992009430e495896f13562ae2860c041007a178a85dc67d140942e618a90af846a0a0a471c63d0f9206fc471507194fa1a6c838442188420f1a84fc4352309426e3da87ab05ea0c82849ca3910a6284a846c105187542263ee87db210f1cdc6b35081862a0a0a83eca6f14fa372c53c5075918e164a838c6eb15dd41be17b82fd0781419e1a38d9d2275321e31b8c870c6530b621a8c2ca0cb240431b421785a6085a5c2c0fd170935262b384c0958335249154277958209dc8065043895e26c22c8c2a5208641943b7801302be0f1c2c88ec2a0871dc4151906495832b04009909b208520264048078a0c31f2c5ea4c558c5230ec62a8ece957b2af43b450539da60aa2824c4d123d5))) (q (q (ReplayFast.packedGroup 6 0x1b2a13ac009005e0464144817b835a06ac8dd85e282330044890406b801200bc0bd8d4b22410026004827700d624bc3be87fb0f06002413b806b125e33bc200877d145a00bc1d68275143228fc191907f02322a1a3c1c53b15d230444be893d0db901ae004827700d61d763c18f870a7630443998c81002e46fa33acadd13b509d6677877d0f1101ae004806b04ea197e217827284eb00bc004806b0cbe09dc5ba8d63211e110413a406b8cbe09dc0048713005e1fc433a806b16f21fc401780090e2609dc32f867500d609ce407913080d72a3403580d90b5209cc3ae8a0b158a287a3aec75d0fce0d9c90247e78b522cbc9028c3f0cb611b41918403194206147908347044e089454f80e910ce2b64702427394261ba4139475d944e243c4a9898f145e44fc5048cf9031a42fc25b8ee10cb61d742058a9f156e2af46bd46758cbe09dc0048a8d005e33bc3be881d0ff610042198d6300d616a433a86dd23ce08643ae87e1a3da48123bdca7514260c8c08c475d8b52289c4878953131e28bc89f8a0906ce16fc4538fa88ceb1df437f87010f3213bc3968985077307ec12143ad99de1df4220881c84e729bc5138a3920ea09cc1918367044e0d120a5c323068e03a4416845f10d2052c1d64277801200bc13b83b9080f1d6c8da43b9877246c421e8f3315a109de004802f0cbe19d420382770eb71e0c29d862f0c6e313c0ac88088ceb0ce421c8f8721ba3152203c009080e19d421e865f005e2a345ea8ecf0022005400981f123ba10f45ea8429202a3ea41b384011e4216a42df80110026005445a8031115a21f233acb7500110ee63c183b90ff5197e4a68008877314ec317922f0fce0a7439740cd82de2ada004c00907723d0468080cd0cbe3d042d486750cd919f65c681f7048d19d664a87bd0cea285c1918a2a8ceb372c4b4466d8cea29f232fc00908523ce2066c0cd0011117e420883d1056117c0748ebc88871d5c7e840cd8ee61f82004cf410012033453942898ee62012066ca871b962a02004c0090cda3d0433e40099e820a2452f866d145e29040668779100a10042b68a8314fa1a8c2d48a75151a1ef419583290eb618ec31f85a90d461ef4194832b148225dc49989b30dd23e5c0048f0b0d7e1cec80c4009895e110c00488c70cbd1d6e4bb89331366306c7818443895e002441388bf153e0b5c145875d15bd03360178f41019a0a2452f866d17aa11043ff88050f2a1d5c6e88a8d15ae388c31284430952324c6838c1a88872a0c53e86a3234a1ba45a68518851319b47a0806b1e8219b433e8f410cda03345468a410ef600bc3b9880508822f548ac875b0ada10045418a2f14ea25dc49989b30b5246dc787881306560ca431c863b0c7e110c78b89ed051236fc41e8841042621642578d570b821cd40688e5f060a0c1c3d78a9f0b1a3c92221c8050882110c317475b86e60dc44e98a0513da2d443ad91ee902729045178a7512ee24cc4d985a91e1e0ca46c58c1b1e4212d4257894504262f0c41e828913d91dee5208a83145e29d44bb8933136616a437386ff0e0225148db89ed181e1ef46c584b505120cac89185c1108200b442c8bf5008a0342336c0cd067200bc60a84390ef2204a066cf4124061dec5468f41003a00bc3f880cd1236266c4af8a5722a6297c5078a3514b629641b386a31f321f7464487d907960f5c39a873d1082019441e886111ae2564806856d0ef22f5c424866d0816089c61580ef06952f5e0db8bd71f6a1a024acc15f087a0f0a066c77b151a3d0449280cd1436284c6e58a16924b28e45208dcb1479033683e8c95187e371c3748367165e16a457e89250c7a3ea42df8dcb1356362c77084b51cca229c1b38fa9095e18f477085a91b1626ac2df846d081638dc861884d112e03344ac4925924a29c26e3c367187e2cbc83e8c950b520e944d98a751506196c23686e917d63b8c42492211b8e1de440284011e42116c6e982b70e761af26e3c02f17aa352e8b1815f0036321a3bdcf4124063d043bd8d0194ae297c6e58a5a8ef73d043bd802f0ee6201421e86e71e3610046808dc714e2285c6a586f70dea273c4f48a4d009a138c2cd851d09523ea26e3c773005e201421e86e71e36372c3738bcd0dee18e44f28acf0eb643aa680c6e70ee620142008a1b1e2e352c37a89d314a20134271859b185e14723bdca8d1e821dcc402840111162cbc3bd89ab14e2359c5418a3d142e33c47cf8f29114f3c8443ec5a91b163b8425788311082216c4d88347159603a4068477b965e0e943bd8a391482264c31e87dd1e521f640ba915a8ef72cbc3b98805087a0e9401789251b962cbc2d48401136646dc50d8bd506ce11b45f5856d1e42371c2de86bf1aae0afc6df8831153e229c3bd8d0107ba116a3bdc84510fa0c943bd82069b8f12d46e38a50924b0e944d18a751426322439b8bcd17ca3bfc34e8beb1aae24947cc91da9f2f2fac2d486a30f7a0ca4195837105123c8403288c70cbe3d14702465f8cbe3c944a8859291a71f0c4694d53858e0aa2403c807208a354a7a0c7c307323e8232dc4d30cb53c9632f8c27032219fa711c0f9235930fe01c80351f2e257a5e1c2391e49117e424882301d2117a32dc65b1cf925a652b8a270e4a284a445c039006a13244af4813a37a31523c2c73b1eee1af23bdcdd300d2) (ReplayFast.packedGroup 6 0x4cc1cb804d063e1c345be8b8d03ee1b547fb820b0eba00f425c804d0e1a168420f851c8ebb0e5c02680f50e1a168420f820b0a3a159c18f87af05060bfc123475b986629aa36ac66d050612141aa82468cdb026c04b831305061c542424511872e013469585210a3e074c2af84ef9fee414403c441f872e013420f80f709c2137407d803d171230ea20fc397009a0c7c1418b8d03ee0efc67b80f5046a30ec26d8406877f091c04d8097077d101e01e810b080b082c1188280879b159c3da43bf89e6006408543bb835a11321d6c0f3039a33d21b2ccc504722e3a1a8c307080a397a1a0c0b702ea2ac2196d04f0bb90a260048a2484df086436f41939bfe11b45304191832606441a3426d8012281a0c7c28f0e4105ee2f58a3480130684004416b86ca2742017c74b16521eb2004c009005e3dfa0a6cc3b0c5247aa083c645156d002601787cb001103660c7816b1cd9002600480d9236200bc083817b0ffd041e00480d9236200bc8228a2d193228641918a5d0b522a041448ca914f5002601787cb005e036400487ff02f60462004c10704de00bc06c8009029a077c5158c9918de285c191826d1479053606c8009029a0cb4137828901b200bc0a6800906820d446378cf911f242947674351943e28ec8528a0a868300246488c9910950cb68068c6f14690536083826f005e0364144814d193224143fd414d829a288c507832304db100c6f5414d8ffe113c2008ee504da282450a85a9089e18cc31c814c84db17ac2d4844f06ce2dec74b818504da321c31984910c7226c46549250851300bc636426f805e036400490451f5609bc3ff87fb02322b9487185870bc6184c832426f84de00bc06c90450f96077a137c02f0f9600bc13780d9208a3cbc425426f81b2041c0178c6d208a1f2c00488f9201a315400a801100261a8c2d485eb116a22b40188f0f064e32241368859136213442ea80e7068223a406886cf181a1bbc31c8fa511d909b6644826d0fb61f641eb8645108109b639e873f1081077e00a8011002623c20b1c9dd06ea270a0aec1c308c1052e2f58a5a820f0364004802f020e1ffc3fd817b02322b942c390e31896178c31b861308722402083c0d9005e052c083815d0cda3264830415d81b200bc0a5904520c1041e3d38a5f16aa1fec3ff8bd5158e1ea421e81068297052c06c8adb1fa5052e00487ff0c9a2b8a083c5a9145e2a0c4bb89331366290450d90a106ce0c8c2018bd51e1e063435486ab1c8e2fc479080e90296208c42a80d11c11036601790d10ffd01ae2d489f8805f2034004400b894a13ba004c1a1001229cc0178a870c7a002c516841f229d00be004907e8017002c004802f080e0024540800923ca002e004802f100d0026005800900d6312c4028107085e03643ae826d1ba2026461781df0bc6384481180fd06a214b42bf815d0a3a013c0b186330c72313c76086590eaa06243d7826f066e31a20b1c04f152a24640b18edf0f5e09bc19b90ba83bf312c402842f0eba09b404c84e10b0a0574628862f0c6e34c400b8c4f1d822a540ab87c503be02341be8337027a099c486426d813213b4136852d1c21041e004806b0016312c3fd880f0511002e035800b0ef23052005c0d900d61d6c035800b08521de4402400b8012002c2ed85e301b230bc0358099005e1f1455183ad002e041c09a812d065a14b431785610ef2162a196cec3066e2b045f0400b8016325406c806b001200bc26185890b0a139c2c088050c5e18dc214801d189e05641df83ad0cb215a43d783210f8a082c0fe8219195a41f2005c00901b230bc0358099005e3b14276878716aa44a421485e30bb60eb400b903503ee041c36d87c5026a04b419683370776002a1d6c02f012a2b3c62782a920e624a47e442899896334206ccadb00d70024017811900d603642208b7484ef18142fe89ca81b30024035802f02320364219827282bb18ac6dd40d980d61db413b8009005e04640358b75035618cc31b85350cb205a45848d63075a06b42f184f104ea3fbc2ee85e501b213d431c84c305120f34374815c85130024017811900d609dc5ba81ad0bba17945848d63075a178c27882751fde00040d586330c721f2431b85350cb206240b4840101b214446e882891cb61b540f1877d165a43243bd820b14091df64ab8a411f96347c34d87bd0e861d045f6477b8fc206fc10c891d08c11b566b18d5d21810f3600087c9144e254c4c78a1f145e238c2518d4f1dc215f41758792875b01ac0178009023209dc5848cef0efa0eb42008433035a069c0d58df10bc6177431b86330c56130c29a86390cb205a40c48d5d2076078c36a9085128a1bd41e6890f12a6263c50f8a2f096a3b842588e3c8dab08cc7b943cda10a014c09e83610daa282c4ee83cd16791b5659687e113da0f3625a8def1bd10a263bd8a3884ef2534035427581f633820aecb61145101ae004802f02320a2408285e3098617740bd87ff100a09d44078fa10eae01ac64a827709ba321c0ae80410daa3e3c36580d884ef32543158e2304ee27fa144c009005e04640bd88050ffe09d43ca880f00d637447d083cd051238442f185db2226037407d81a90c563fbc319851d0c72010c3e48123124a425c0df8a7485130024017811902f63e843ff880504ea203c03587570986036464a82778dd2)) (q (ReplayFast.packedGroup 6 0x376c4d2867a92d30464806492f8b4a1c342904283802a004c008803b0c520c7c4978283071a3902497c66b125e004c00a8011008218a438086e092c30c7c3868cce92bf17b481247098c361c222f6c00919350e564ac85e500260054008803b12be40342f688e9072a1f04719439592b2257c80685ed11d20e5472047098e123b5a4afc0150bca00440098b4492b3004c00880150bca2d148d885eb201925362d2851a928b37544a4492f803a326a494c073053a395a492c5af0d521ef248ec0150026004459c90c1201924666d38cb70586389c72c88488b07183c59f40f78c2e01341c980fb01ee160c02049058c7a2a2a403cc47100e406a478c0fb01ee2ecc01e48dd819e16fa453c6f71dfd197e0048a11146e197c533487d933e00244db48138cba28740048a10900f169c03b8320900b290c0048a368fcf0f343f0c00907591ea61e7920a8f2b370c3b58c7b0e551e2679f8c3a8e1f10041e1467d948219f450d46d5a32a286a33eca8b20f6214a338c8c71f2919b62d48a568c4337fc00483be8b2f282c7b68a1a8abf0f1c1e081ab1ed5144651089db145e28ac39b8e288a1337f4626911089e73bec517447f9ae6286a203cb3d21a60d2a1e6cd6115150eb653583198e6e299a189cd5114a90bd625a8a5085a7168c84d42c785ea2e9a0e3c0f9038e035c09e4281946e103c508426584721fb2117c4c709962a8210ac6ab0f79059e883854081b70a0c14083190429031602683970f2600fc18f905d171a18a40e680c500e60b5416382d304ca123c46e81ad027a036c6e081670db214248ce41678a3a1e546b240c5809a00fc18f839720ba2e341198214807f0e5c02680c50abe00fc38387931c5a059c03c831f20ba2e341178629039a04f4069851109be384a117c5a10a0a1dd42b387ae82cf00fc38387a8807f1f0c20386170abe18740628397009a08bc06484ef19ea073401f870d063e2df41e680c7075a059c5ad906f06250eb62d08019185e147427989610b1219c43d7433399962bb43ab8fba807f1c341cb822f01920134199820b0cda03141cb822f019233d40e6855f09de013401f84b908fe1c5426d83ac88ff00fc203861d018a0e5c11780c90666098c2af84ef163e0c4c17f85110b421ebc25287350ad218bc5358c330fb10f3611780c90666098c062839719ea157c277846908fe2c7c18982ff0ac50cce062839719ea0cdc23d8b8c845f101c30b861d0c4217941cb822f09860c7c5be8219066629746a78a5886670ccc5438c0114e50cce2d483330b7e1ba488f43338b7e2d7488f422f880e08bc069855f0c2e187431085e5072e013436a831f05062e340fb8510845f157c199822f0136101c30b861d0c4217940628397009a13bc67a86d5063e165c189851d163e11dc1e6455f818a0e5c06b81d319e90cce062804d072e073409e8097080e185c30e86210bca1b5418f8b8d06260ccc2168c7286270e5c026867d050508be20386170c3a18842f28397009a08bc069801109de0c4c2af86d5803a107a2afc283169e16843d785670a3908be0268397045e101c310855f003a14422afc4070c2e18742f2841e8a230e5c02691ab00f20e5c026831f0b422df428e84b9007d101e0628397009a050c5c986d51a86032406981cd0f861e2411787e1080e1c3c28881a1003a157a387c4070f1203146a181cd009a0e5c3838793002a2e92288c5110abf3e0c28f855f235601e2203c0c5009a0e5c0a180d31a8607343c4822f0fc21f0c06486d51726010426f84a50fce101c288c70f0a21101e0628d43009a0e5c0a180d30f120734117804109be00544c084068fcf068400e862f18623e0a3f0c5e109ba2d123c4c0c517061f8402686d50f12068400e87e7063201e42cb852d217a148a3f3c7e1018a01341cb81430342007406986d505062e340fb803f041e136c82a80788fc31b54026870709c614842cb80790f53083c18c8b8c8f1306843e180c5009a0e5c0a180c917261442117c20b045e004a36ac39701ae074c6954117822e01e2062c70d01891446546841f877e1d6c2df43bf8b522952079c3cb0eb9031607980c5009a0efc04c80fb083e006c5e3441f818a0e5c1df81cd1a5603cc07c804d080f0cd47f343bf81e603141cb804d083e14441df8c3b09c2136c203801701ea091c336c31f05050efe062851101e60e5c0268313171a0a0c1058235077e03dc26e90c0883f03cc0628397009a034c06b81270b06030420f851f09b6137461d810b062642ba2c1c01b04162e1c009840709c22e9220fc0c109723fdc03c83190da903ce0628397009a1c1c3c980f31876138c288852101a6160c5ac8b53021503ce3838397009a38b406280f3035a07340488d2b09be035c290851f0abe3fdc3cd8078818b0e5c026841f0e0e38b406280990cda1e247fb40c5809a0e5c20f87070f2604b430b8c3b09c603147fb87a90efa0cda3d4c7070f2630ec2718bb70216006425f859b0a39031620f8707009a03142824793846e0c4c141478981e6024426f90548cdb04b420f8707072e01347168133066e19b461d80f3035a024424284df0efb098c370450589c60eb62cb851c818b04b420f8707072e013471681330c3a12e42828565007a0eb406287c30efa19b45c08c3a8efb2ee41e586350eb91dee21990168ebb29ac61987dc883f) (ReplayFast.packedGroup 6 0x43fc3ca47a3955a29b2153c7a106361dac153870fa0d229b2153c31b0e021dac03a82a70e1e1caa153c315002234dc53641cb8e7a2874380876b15120a9c182831f06360c54521836704d601e40e58011089616743d587350e8e2a2c6bf8a310f461a540ea900f241e0f0a3d1cae11515072e3b5870103961b72135c7490b461eaa0e5c73d054e0c7c18d87010ed609ac13181cb0e8e2484396872b0f561fbc49e85571f9d072e5448305143a290c1b38a8b1afe28c445a874915861e8c50381cb238e1a5245ac76b0e561eac2ab870e854f1c043b58a890f5a158c3d9859d131a0044153874b0ed61ccc387c81d1b850a9e380876b0f6616743d68735158616943a3898d0022294c3a585630e7a287436e81cb15160864119893d054e054452183670fbe1ee43ed834507961c3a153c097054e22b67ee84270915212e2138ad2903b2e7c63d473d84721b4638089a08d931ddc3ba80108d4b1a5434985a50c4d19ae1c18c2106b118a61118d4e8bdb203c63e45cf89c635922e5ca9f10662adc4738f4b0ecd152e0048a688a3b204477343958dc60042184ca230646283a141c37d1b4508063b98df083e335542e58d9c83bf1874026892e81ef137407b414d904e381c24985c0820f1fd417687f881b30e5c599408f980a0042018c4410021004e04d844a8023257c00886290026005461d803111f20364083808e8233191439e87d881b3036408c41078eae207206ccfd317aa041c01888f9029a10043b580111c82004c00a8f47074a00c447c80d91fe2010445a88ad03be3bdc37386ff11da2f945e68eff0d3a2fdc0bc82051e6d053600a80130022235408c8401082a2b0208cc0150022004c01888f900821fdc3ab8970820f00c4550408f95461fda018c0150026004461d86290402252458280308077152c2de40318bda40943fb81070232403401886c71e1d00c636285ed0cd600440098015236240943fc87f7167624740838119201a23240478765116a00c43338a9f03e200ec456814d11da16947c1861d1e1e132447486a70d4a0384413414d8bda409433591b101b23fc40a6884b0de20e543fb8765167600540098011006222d43fc891d02324034333884310e22124456828306e23c8474e81c3107a0c24230410792d2004c00a80110cd646c406c8ff1029a1bc41ca85ed204a1fdc08386c90f761ee4100891d03e21d943ab8b3b0ff23ee43628041116a00ec45680310cce13244648a9f108602f4047889710c626a4076828311da169428e901b0952205485f849f17aa19142944283808a4782083c66b23621ee406c8ff10de205344258371072a17b481286cf002a0044009891d03e21fdc3b28b3b0ff21b1402088b5007622b40188119201a3c842668667119223b454f808f0b4a390428e87c309522f5485f8fd7020d080633591b101b23fc40a6884b06e21bc41ca85ed204a004c00a8011008222d445680311876088c207836306963c443dc87bb064e214c36887f70d9e173c0ce8765201a2a7c42185e1104e218c263849301de23b430781f10b7a397c1848dbe829b004400a8013029a3f4c49a414d8bda409406c8ff10cd646c400a80130022053446a8e41221a25120a6cabd0026005400883950cd646c406c8ff10de217b481288b5115a00c40a687f70ff22cec3b28acb06d6088c86d834b05061ee41938325136237340ce8493135a20cc2de88d715ad05360098015002230ec31489850bda409433591b1072a05343fa87650026005400888b5115a0804613833f1fe5080633591b10bda40941ca80d91fe21bc40a68b690fea1d9400a8013002222d4018841d153e088c1b58ce503be1d5c55e88b310c2113c456900d158e1b3c7cc8ad90f76381c2d5834909aa03bc0228f9304be08041864ad9872a19ac8d880d91fe21bc400980150022088c3678041115a00c461d87bd1362131c24988ed0b7a2bc48ee4ac7915a00c43db87b90d4e1a9489b8349105602cc2df8d051191053655e8013002a00441ca866b236203647f886f10bda409445a88ad00621fcc0cf8e8f158e2b2c1b5822305062b740a686d10f721a9441983491056235c05985bf15af18f43344acb802a004c0088c3b0c522612563c5ed204a100400980150022113c20d8ac192923d1c7204abd957a39024c2c98512912af62f69025089e004c00a8011116a00c455e85ed204a03647f8866b23621bc400a8013002222d401884011e8e3b3c111841b083a1b444264abd8fee1fe459d8765109a199c4b446d196d21d8c2bc86d0930b108c1af42838f761edc3788add0fe6436a0a6c22306d61bc436687b906920d140cd86a50da23a3c62e80e701d226b44118e931d0903664af8283109600540098011187618a455182830fe2036422582490299036633591b10506212c7e98bd50fee2af447c876516761fe44c28395002a004c00888b5115a00c45638ecf06ce2b0446a832307a23d3c22e83b1105e2b2c06c4ac1802a004c0088e411582077c4c281f1182646a44644acb9596039c3dd8327064a26b42ea4ac7987618a41ae837b1c812b065608fb9157a23e2560c283109600540098011187618a45514abd8026005400880410c521c04558cc630dbd2616141884b130a00540098011187618a442987f9160a2522551c401081e469a550c81d11f1261632e896892fb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1914512883d155a212416d90ff19f1045637b8aaf191223945aa85eb1e1e487c41e8ab710822dfc457884910da1fdc17182eb1bce118412f8203038601144278115000a3aaa5f8cc89023220f45bf8f230fed2fb60d08a2d143e0a245f689f297c72f8c55c4bed9462243c4c789530f862fb45174bd79462243c4c7895306c20dc44f989db0f8628bc5eb8a2917db38645f0c8e519122abc55c4bd7a02608e45f64ab99e963bf455c4aaf882632ca32fc65f11c70684516466b8cc6365433d465f978e289c504898f12a618f42fe866b17c22fc451486e90d36487c5e687d90e86238c1b987dd182e32dc06781711e761a0432f85711462164c77e8663155d238e5e38a27141219ac5f08bf10c7a28a42fe87d90e861ba434d921f121e263c5eb85bf0b7a033c25a8ab71186238c227922697e327cc11c837b20262fb63808b8e97c327042fe863d121e263c4a98bcd14561f643a087430e7a28a451280091462376c77e8be1143e2dfc92687f897c327cc2fe863d089e00fc51087dd0dea12d425888250582305c0ba85c48cd72f1c5138a0913b62f841ba8371138219ac50f4be193b6289c5e3863d141227cc5f089c10cd61f644e08a250e821cd4513863d0faa287c7708bcd145617f43e3890f131e254c0048f9d146220846ed845116fe288c3fb808d050603f46d6875705fa358c2f1861709e21b5c403466b8bfa18f4487898f089e1f7441287350e823df478f8a230cd628925f0cbc7144e18f42fe86f71412243c4c78bd70b7e362c2de80cf096a1f643a18ab71186238c2278f370fb9238e0868a270c7a1f5450f88e3037e3e325ebc10d0faa289c31e85fd13e62f34515890f131e254c3db82d10fba487c51287350e863e740048a311bb62f5c50f88e3037e2dfc9268b1b0fed2f5e2279021163e3cdc06e80cf17ad19ae0048a31070633dc07e866b06b61d5c68c8f5b23e607ec3964bd782e2047a047c08f0ffd2f1e5178bc38f8627ca5d3c28914612e0e0e88694829f053c06343418faa2e0a011c0230681196e2f3865a82cb056c8a341558ed62eb2048c1550121053e0a7809082b7056c048410382060242069c0d3012105860b08090816302c404840198032059200bc01702c9042600b81088217005c0854b9f89c2185c2f04b3f871a2cfa5c9c1d70d252e368a28a8a965f2cbc4f84b8994ea29040df89d2811f2ffc220808e97073f2c89f4b81920a29da5bcc1a114052d6665285f30121055e0ab809096af17742f1860f09e12d562d485eb166d2d3e0ec861d0d212c263078b828b671eec2fe85be819b116c22e80cd1d190b463db87d90b661aea0c3c5690912121c0c382d100f115be2f881070add03d607c80f516112d362148488968b407c21686e106aa346259fc3f3090925c65378e0b14ed036e4b880da96671b2436f4b2f93ea103c50348139426204c5074b09a2520242582c4eb0db510f621e801085f30be4734800b22d92bc659e8a248cab19544964ae39956004256dc4b514952b6604c80970f15031e063809095af10cc24540ff83020f0a01ec0ff00792b3e0ec881f091d2b2e04680fd19ee346216ac56905aa2b0c3aa4ac7862e10c4246447d8f5e11f43d54ac18e6e27a255ec31720bd1a9e35387bd03de1b3a551c8190fdd09b64fc89fb0cba09b2550ca07001227ea06ac0d50121261611c870122fd25e61c3903e92e3006c6cd432f9092223c19749698ede1dc4008495f8d361a8411540138132004a4a4c72d0b0e1cc24a2c77f1a8124d621a8f70925f05c44d2491d8132026c22448f988023312476c3c7078206ac22548e995aa332a46acfd511932b3c04848b5854a0f1a40eca131aaa289a3cac81f16ad1e368cf8a868efb13ac2ed45ffa19e1df42f285da84ef09dc2ff478385aa08423bed0cf09ca180e81c89d10c06293a387d03b09da00441f0842702b60f0a368c7d9151509c6138877c8aaf109c1e04315884e0042153c9d506da28720e5c5e30bba139431540958e020c7c13e4093a042404a048c091012a024c0084041839629dc02087350e8e2a2c48287d88083010439e8a1d0e021dac5448f630f561eb4521830506ce155c54586d1054e0c52368ca43143a35fc51843158ed61c0402087ad063601e439e8a1d15123d8c5218367062a0c143d581cb14ee1cac2bf8e6f0022054436883c307d6281a368c401035a069c23081bf140e27541c980d719e9155e3b5870100821eb418d87ab0e5a1cac2ab807913421b6c49e878d18f50106380876b0da21d1c395898d13421b6c8838233002201043c180770e1d1e0e38086d10e8e1dac39589a10db608cc4c691070022010410c873d143a2a2440b8a4306ce01e44948ca314610106252804100ea053c63d86530c651b4654581cb10421b4439a87010ed626344d086db04661e54536881d1ff61e0a40eca6d00221e8c81d8ae11e4d1e8e71790768f2b1c043b586db0986268410c81cb0e7a287454485cf0f291b46380831f0d12072c39e8a1d0ed62a243d786d104321b6c26185810b4e1e560628df113aa25e4530836d01ce33ea344c76b0e921ebc153c5570e55072e380876b03960a9c34487490b461eba344c1cb102a0a9c5458701131a1a2439a8ae10e020a9c4c686890e962b0c3b586db0f2a1e8c0084795903a31ac53646898ed61ebc344859d0022) (q (ReplayFast.packedGroup 6 0x37411f91ef09d221ec6fd8a7490f720fc1b0852b897a14ac872487194a2297c2fa8cf70d923c5c200902110e2167484a846721ae0bd4577836103fe3a8419b4871967229d2126c6c1107e2a0c53e824d050610042178fb9079909360d0918f1e2e27b453e8a5116be0934838483f90e227b441f8a4090e32b0439b8a3d107f0dc433a46c1907e197c3608ac0907f27b44e986c186ea19d60d0918e8cbf1cdc4e744bd903e3fdc244848703ae0c7403c44918dfe11be2cd87aa8227203c3b9811285db3de41bc842316b62aac144c2890352005a144d1430352006212bc4ed0bb5081e0e88ad6813f19e433d854f013d046e5b487631edd045677e8be281532e3c1ab4043978627cc5178257034228b408a8a210c02243c4c789530dea12d425880a90c7218f451280091462010c2e08df90f6e16ac84585ad0e861cdc35f862f005a019451590190a7a18cc46381e322863edc2f180cd89863182021ca2f015228940048a310c7a44fc31c81a1145a045451086010dea12c425a8257121e263c4a985b505121f6c5f287350e8628ac7ea8841107a019455b84bd1072216443d88c7207a3edc7ca8c610086033450f8ff70236032c6e48ef50d7e1ef40f482068237207c06489c101a20e3c0ec80b1091204f40d6925c819b03341b8811b008d03360668b7f0822262459a4289819228940048a31022a288425a81a1145a1bd412b890f131e254c1e587d71bb21aec0ff82bd03d61ee434f83371082305c1b0882b089e02cc065906713820df450440a9834228b408a8a210c021bd451784b1096a095c487898f12a616f405485c50fba1eec2d585ad0e8603242db83cb182e289442081ff005a0024415833713b628c40f2836106f63c445044257834228b408a8a210c0227cc3e18a2f096a191c8b2423b8ec62c2a100c701063e3d8c3d7881f1cdd045608a82010dfe28a2100c1a1022a1b1400e8a24822b0804511811514520684516890f131e254c1448a3113e61f0c5178e1917c227cc0d08a2d0402288c08a8a290f8628bc1448a311e9608ec2d28a1f04ae11bc40f873505da318c3d5423b8402288c08a8a2909ea2e9c0d08a2d144e197c19c865d020e08ec3e18c048403045451484f5051228c41008bc3047706845168a270cbe243c4c78953145e3d2c77e8d0f01162a7c41988c70b2608ec55b86430fba05c47228680847728bc3a1882484030454514828914620684516890f131e254c307823b067208042488a1f0a121a6c37485db0bba130c06e8d4f20ce088c1128c8b064e1f0c51788e51f823d2c77690190d7d15fe0ec881f01b1124611d89f308df045451481a1145a1ba434d844f0f8628bc40f85a51e96095c39a87ab0f6a1d5c18f867484af068451686e915da1f643ed82bd0c8e305a11dca090c1e04545148289146206845168be90bb6177426184dd020a040c67c823b0dd22654515913512d207fc885873515d908060d08a2d06ce095c50f4115822a07cc32f8a2709ca1b8410c8b530eae0684516890f131e254c7838ceb04022ebc36489c1146206341b687f70fea106c5eb884d0396289406e918b069212444d8425786720684516836d23be27cc01f89c0822b1b041448a31022a11bc19c8a2304ae207c0d08b910afd095e0d087c319163c3c34e8a2b19a61dac12b46c1851204545188a23144e06845168cb517862fb2237c46f145e0ce43e18c8b051206845168a1f06ce0ce4518850916e62daa237c1a1145a288c50f83670672243c4c789530faa32245128009146214242bf84510d8232d45b58cbd11560434418883d10e22d940ae41159446045432f846f0b4a207c41f81d10d2d30c60cd87f8907f169440f82c70d9220fa237c65f1446187408a8a23178628bc0d08a2d1382113c487898f0f8a11bc79480cf0fb21f744558f7c88df28245118639144a11bc58f86850c6511be0048a3114120de42008b8f06aa11bc3fb4c2f8472330c1c08b8e821306b408442c391ca19741618aaf109130162f5890f131e28246458ff2980307641c1848c97ff331c6c44bf58bd6288a5f6ca31121e263c4a98e7b145d2f5e3308ba696cb15f41718848960f0c7c407842f16ca2c1c5bb81a5200d2c1e2178381090d21be18f85a50e1a1ed43a3875312722afc3ca48038dea355a2bfca2f145a27041b685c721a6263c4a98c270cce19942bf8a9f08362c1c203457f8b8e434c51689c1121e263c4a9857e8d83103c401457f8b5217ac28888ab156e309c33286670cba1d0c47287d90fb60af42bf80cb0b76383c360457f86da17ac2d485c1001e12bc0e2886b10de21244d88ebc8a23191c46e446f941211bc58f89f288df1d5c0d085c70cbe2824215842d19f215fc2888383069e1b9427185810c4e11ba2bfc3551ea234c2288ca09085610b467c81a10eae171c32f835b205e144440f90e50dae43f2288ccf90eae14ec2bf8585145635947c5869d0c9a1442176c1a1145a2d545eb8115089e263c4a982ed09f92f5e0d08a2d0336199c61342ed88020bb40d08a2d144a0b6c517811514121f1477e8fd1163e0de45148a2b1a620d5c29d853d047e00f467c48ab8c8a22ac85f411597da28a450481a1145a287c1448a3117ae171c32f866f121e263c4a989f30f8628bc84585eb16aa23946448aaf17e228ac3b5873d13b604543dc8f0d0c72) (ReplayFast.packedGroup 6 0x2b0405880c70192186c40386d98342208230dc105031a171c19c87d50cde393c70d865f231e3e8c078886116761fe4468866889f3036c36e44f3836a407c20080db0faa0b6c120843f086a0f3436e84178e021f5407a916b1f82425c59d87d70aaa438423341b58bc6036c3ea81b516e6302c08281031cd200445d08537075906d606d87d5036a13e48c741b581b606d41c5c70104721b7a0dac0e50c0e06d48b587d5158203d42f180dd01fa36c432f41b581b6302c07287d50bc6037408280fd0206197c58285490dca39a437386fd158203d410c835306aa00448c780450ada183412f812102460c140d8816f091a121440f880f07962dcc1e687dd036a1554339834f820e119a06dc34f0d92036c5a981050bc50d3e3ea8773079a1b2406d8b53020a1d5c36c8c3e81b72f0c3ea8773079a171c364818d0eae039427a86c5231e1cdc3a186f512de26ac60187f70fea2dcc20083ad0cca2fe45158417109a220c1a790e70e0208e44bc90130702014406d434f882e10043ea818d06722b0407a84f3089e32fc1868e230cbe01146d040e596160394179c7750b9d03965858ba716a60bcc37f87d501ca137c36d87570ee60f341a78c3b0e120e2c027434f8faa137c37f86db0ee60f343ab9119174e2d4c8c7834f0cbe300c5b985a50c3a186c28c84a9192642fc31c915f0759186e26f86ff174e2d4c2d2861d0a3212a485f8ab10c72443a1a7c7d509be1bfc36d8773079a2e9c5a987770eae446460b82f3021a013c1d68c030fee2dcc20085c3192614546028ab081cb2c2c37f80e5069e1b246a28010869f32fc37f8c090faa186c1bc834f02ca2ac60c68ba716a61f5417980f515821f9c279d0970aaa1f5c8b587d509e636e420486651f82206e22d830708cd0d3e2008441069e2ac41e6461b8faa305c1ac81ab1881039658580e50c36312c30e85a5182e0d641ad8ad7047e1c540e784370d22050431c80d321950e2e40d838b1c39312e60b8ba716a62dcc3ea83ad00120f3459c840106b2186e1be8cbe81cb130c5858ba716a61f540728bc3231e0eb400483cd05b23a9a072c5a505e6013c32f84c3174e2d4c3ea80f50dfe1cd430d918f18961eac3d7881f101a0c148b583cd0bf216a42ea8ea70a22039433288ab08ce1044230845b021e1f5c2df4c4b982e1f543ab87730db20f3461fcc2106bd305e5d386ff182e138c26f8c3f0d0a312a30dc61b0b4a206c76e8ba90d1d312e3ea8c41990e0eb261fc0f9176647ba60bcba705e61bfc60b80f9009e1b6c3ab87730faa2d4c61f87090b86463c5dc84a9217e18e488083ac987f1f541e68c3b85b21fd260bc6c91ac92e9e37f84e5181234bc0828ba6980b2c7c65f447588ea1eba179c73505e60dec65f42f384723cfc37f8cc5164606b400886c905e642e4371850d0f5d2fe60af8ed321b218ca5f6c7370e8225bc4d5892b1e5628aa5f1c80f23991e2e3d68d390f152f8639b8a7897af1f543f04b9f871e3fdc06b8f01091113ee40f86c909f62e7a5eac685163d2f0e3e08cbe974f1b245828102973f1b2400883170f592da627584ed020a2ecc0814215864a085259ac20b01291b061c386c091e315842d348df931a004241fc4eb09da23c2360c0fd164516662fa82d916e61fe40838ddb1b4e387c65b846688ef0c7c3d7446b8bea0b645b9912b196e369c23b8ddb08d511de3ea908688d717d43fa81070ff2119c0cd8cbb0e6e1d0c49588de88cf1cdc3a190c283ef207c2ce858b1d6214b40fb42d98cba2dca126c81f24763ac40fbc07921b21e5207ac73506c21b0441f824d15822cd40d0918f06d611fc0fb8cf70d920b6458f915706ae004411f91ef09d21b6c1d6847101e90b660fb86c1049a2b040d0918f06d611fc41f8b3515961cd441f8b3503ee1b041268ac10342463c1b5847f19ee1b2481082d908ce124421783cd08020d845a98b39075a11ac0ec8b7288cf3fdc23391ca88d72fe4235831d0b3a436469f42d9907e093456081a1231e0dac23f842f079a2cd40fb902108021b0467b86c906c21cd440f847708ea0b6423586ff23a111ae5a985a9151a014c311814701922ce455285c085b309343608b35158206848c7836b08fe20fc56581f7966a093456081a1231e0dac23f883f0d820d8439a8b690506023443d8401085e24341e681f703f62e7c2358475066e0b6406b8c4900f21c442cc8c630f5d2e7e0468283121a07dc43d80fd173e0c74233833701ae312403c87110b3234a43d54b9f9a722e7c3884b698fc22da25b9c73714e12da61268b5316d206848c783cd16f6222c2d48b5516b62dcc78f8b5e96e7222c5a98b7b0fba191c5af4b69834217ac8c746998c3a1a625afc7370e8626ac55c8a7896b7199c6204b538e6e296a59accbf04992c2e39b8a4c849b28144f6824d08fe0dac3e0918e849b20fc3608361049a203c40f83cd14ea2c2c2008b390fee297c56590aa961729d4141835901ba1822126c3610d8220fc3f083cd049a21ec56b91f901f22f548ab8abd215607647fc4ad7885610b4008487ba0420a0a126c7e1049a1b0441f8ad7173e21ea56bc24d0fc21b0441f80fd10f70f340d0887b0eae2e447fc487b8b361cd424887ab10e300741d6424d849a1f84545424d8d8220fc1b081a1049a2b2c52f8cf70d92463c8db873510e2455c58f83570022))) (q (q (ReplayFast.packedGroup 6 0x3f043fb8b3b16a6119c16d82eb002232342768c8481cb1f54066847f018a45ac337836701ca1f9a0dac7d5019a11fc06281b516a60b6432f80fb01320eb42f184eb22750b663ea80cd08fe03142fe818d22d60d9c3a08c3d037e0e1416c83cd21f62d2c7e084610fee0b8c23342d98ee62b420dad16b0faa22a43f340c58faa03143b983cd0eae06d4066847f0faa0eb455487f7070a100416c40db83a2207c3cb85a3115903160da818d01b61f54066847f0d8a1cd40628b73103e3d8c3d587ad158203d42d285a3063a2c2c39b86f500f225bc4d5877b079a0d3c7de8401082a0e147ee8ad2818b1f543f3863d01890b662798cbe818b1f541d6866f036a03143ee80e5079607de2138d26818b06d404c80db0faa033423f873501ea0db418f865f0f5e031473785a70ac218ba0dac7d5075a1cd406d84fb019a00240da838503ee2d4c3ea8009079a0b6436486db09da237a072c7d5019a11fc1c28323082a2dcc36280e485b31f54066847f070a0c8c20a8b730d8a03d4072cf1901c90a563d7824d8b3600420fbc7d5079a2dcc5a4847e836b002439a80db09f61b243ea80cd08fe06d421280110ada2ebc5a9824d1616166c23a8490836b32fc004873501b613ec36487d5019a11fc1f08aab078205640da8b5303ee026c2b6824d16163cfc2cd847717cd09363ea83cd05b22dcc2cc8643066107de0088317052a43cc3d7856100f106d63648b0502c22ebc5d940db8faa033423f86c50e6a1b9c38086ff158203d406d824d0632002423883cd069e0e7c39b89ab09f21b2400891290ada11040fb81b516e60b645f68b53197e13b423544f98e6e26ac3ea80cd08fe1b9c37f8701158203d418c8009079a0d3c12686c5031a06d420a91bd070913ce0af8aaa88d70f841e18be7206a05821cfc7370faa033423f831900120f343738701158203d437f80db0ff210743fa834f0d8a25bc4d5839f002215b45dd439f86321f5400483cd019a11fc6aa8385049a057c5558a00869f3c6420d83230fee0e143b0839e86631d04687834e849b1cdc19841f78b3a07dc2c2824c86631b9c3808ac10faa03d437f80db0662044c1e684270d92004420084410fee033423f86c513560e7c0da44418faa033423f8735196a343c5a983ad16e613b40fb439f96163c6410f825b05c61eec12f81ff0d7232fc02283e10cbe0e3c19b90a31d410cc6200870115821f5407a80db019a11fc36283850e6e25bc4d58331167a087c5eb8fbd07990cc63ea818d0fc2113206dc7d50e0203d4066847f0d8a1d0416d80db0802109421883cd16760e141918f4f08ce01541ea8ea90369039659d87f90e82198c23380550e6e06d206dc2db0dfe2c2c3ea870115821b9c22787c7019a1d0439a8bd7079a036c5a9839f075a0cc45b9866301ca119c6d28cbf00860f8455583c105f60a7c27581608663025c04d90f50b460cc4188918b0a821774341862e873f1f5438086e717ae0f3416d86ff16162b0422787c7019a11fc3a087350ff2355420e804306622dcc3038cb701ca119a198c317103e43d42d181951fba07640eb8f89073e0cc418743858e6e28aa0dac96f1f790396303807f0106198457987f50e86246206dc7d50e0203d418b82db0dfe2c2c56080cd08fe1d0439a846b196a43d42d180db08ce199440f83171aaa1fd472c875f0cbe28ac0ec819481b711ac40f85f502d201e465f83f1097a122c1c781b10cbe039c71d40cd8e6a1f5407280db036a2d4c5eb83cd070a06848c785f508d603340c686670ff2066c2eb83ad098607dc7348010819b32fc07281b50faa2f5c1e68b53019a1d045aa846709e6110432f44f3870a1cd407281b50faa2f5c1e68b5308d617d467b84fb23fa076440f86950c724872066c7d50e6a039406d81b5070a152407a8ac116a62f5c1e682db0342463c066846b075a110432f8cf7002213ec0fb859d0b0a11c412644418bea16a428840cd997e1f545a983ad08d60de43e384f5019a1d843fb8401097a168c3258f8a819b1bec3ea85f5020e0eb4235866f05b601f4227874112561d0c55b886d118607147db80cd0cbe011455340cd8e6a33dc00880cd03ed0e160da8b530faa2f5c1e680e50e8245ac1c28ac101ea2f0c8c786fb08d619bc557844100fa0c1c20884611f821fdc7eb82eb0ec2097c4958045157511065aa8aaf0e821104924846688832abc2aa8b55082f3224233438581b615220dac7d50fce06d420b8441020a0d7c11c8ac10dae0d6404b84ed0986036c07284f5070a04141af821906b20d8439a87d5231e13cc32f8283197d13ce37d860d008a097c7da85008883110420b81b509da130c07287d51ab600441af835705b603745b480fd06c21b9c37e87010cbe463c560860d008a3e8c28081231c72153c57a84f28883105c0da84ed098603943ea84411ab600441af835705b603745b480fd06c21b9c37e87010cbe463c560860d008a3e8c2808b3b0ff2048c2a791e309e705bc2334385870a386c3e68806888306d427584ed0faa110489d83ac8883105c082835f04722b041ac836116760634602916b212e3f043eb85551035105e0da84ed0faa100480f916b09e600442208437079a13e43808ac101ea105c18390970fae116a27cc1b5203e1f5427684f3002211041e681ab020a100427580db01ca13d427c8239047e) (ReplayFast.packedGroup 6 0x11c585832f16e61694066916b069e031464a87350faa017c07a8f8f0632046c1cf84131b2a1fdc23087571f350c660668c8922d5017e1978b73019a45ac02f83730632197a197c34f019a45ac7f08741011636dc925846680bf0d3c3748249069e03348b58fe1018a32543a092370236110420983cd08ce197c02f805507b206e41974441869e03348b58fe116821d040c28fc11f5a2adc233889105b3365416c43cd879a32fc066916b018a32541a7811b1fc2011c585874121f6104c110846724962dca1e6c393197d0cc626e84e1009a179407b8143028a034c0e7820b170e256218cc047161603348b587d506c20d9c23f8cbf0443013420285a50c3a34cc29184a101a647bc0a140478faa06848c7860106322f5c3ea83cd008e06848c780cd22d60d3c19884131b2a3ee43fc866316e6088432f8e4f19e2117425a84178fae16f2110cbd70faa0f340d0918f019a45ac19884130e860d3c7dc83731f820882198c34f019a45ac3ea81a1231e2f5c1e68fe1018a1bd464a823b0e82105a18ccbd70faa0f3402380c50342463c37a80cd22d60d3c64a8b410e822d4c2fa84cd1d2e1ef470c87e50d4e0b0c4ca8aaf18b62a7c05e8897104e14a4255849e808f1f5402387e685871b3c17586ca808f031464a834f0faa06848c786f5019a45ac023923716821d0411d83311fc20b0c3ee82c107b2119c03d841308821fe4110924d0cbe393c5b942c38faa1f5c161866f21110b0e3ea81a1231e0d3c06286f5192a03348b5804704761f5c7f08331246e171c5b98e4f0cbe0dcc18c8f35105e045620990e0808f03143ea81a1231e1bd4066916b069e32545a08b530bea13342d785b1075a00243f2923700ba1b3c1e682eb04762abc3a182c313522ae442691e107b220e43ee804706e60452198c0cd22d61f540d0918f018a1bd423f83670f760d3c64a874121f608ec5ec8f4f1e323f047d690c286331f540d0918f0c1a03348b587d7018a1bd479a8c95069e48dc5a0823b0fea1d643fc87430826088408a81b902ee2e8a110c34f018a1f540d0918f0dea3254066916b06e608ec91b860d16821d044d58ab715723bf4448841303661fe467e8460819b1f5433a87d50fc20c64198857d069e08843ea80cd16e62c2c3038741079a3bf433184670c861f741c2c17518e90cc618c80c5192a0d3c11086e90faa03345b98b0b246e113c3a086cd0d96132c5eb83cd1dfa198c3fb87370e86119c4d58da5131213f443c87eb181d0c665eb834f04421ba43ea8b0b018a32541e6823b069e088437487d5019a2dcc5858607196e0f340628c95246e2d045af83190cbe0d3c11087d5019a2dcc58587f91a1e10040cd847f19760e0c6d18b528633031464a834f04421ba43ea80cd16e62c2c30392370f8e2d0439a873706322f5c1e683850fea32dc3fc875716be0cc42008bed1b2a11fc33f8a670b1a007423e87ab0f5e0f0418e8317090625941544385869e088437487d5019a2dcc585860717ae0f3477e8737063226ac0628c95246e1f1c2278b410e6a198c1d68b5f003a190c0dd8da50fba1a040ba858d070a1d5c3d7831f158203d45d14385a46e1b2c3fb84f7168613f218cc34f018a32543ea823b079a00245334221869e1ba41a780c5192a48dc0668b730faa2f5c1e6834f011613d45a087410e6e1d0c4d58221032a365455c864302e21f72110c0cd0bfa2dca0cacefd011606543318ab91092190c4608894832b32dc72a867e819b1f543f080cc81cb207c18f8384819b207c3e380c50e6a1f54072822116161694066831d032903360728221161616940628f8f0faa32541e6834f0236033432f881f0f8e1cd43028319073e11c423587f488e31f1c39a819f0fee11ae1d68757003a1eaa220c73f19ca3ee47638994873f031464a834f246e2d045af43198faa05a403c85110b522d4c1d6860f0b3d08860628f8f0faa03d464a83cd069e046c91b8ac1019a197c40f866f0f8e1d0439a84f50c1a01143888319060a266412f8221073e1eac3ab87f50fee01740cf846700aa20ba1cfc58d0d72372218cc0c5192a1f541a7881f0e6a1ed43d6878b0b461d5c1808add08fe32fc1bc84bc81cb039418c43858b4a195a18cc3190b46333465f434f818a2f8218cc31f0faa207c3e380c50e6a065643887b481cb10043ea83cd103e1f1c06287350fee1d5c4388f62819b076440f87c7018a1cd43ea8b91063200241e6801d019a01dc18e878b0f5a06543ab8301070a3004554847e819b0c6400487d5079a2c2c30080c51682436434a86930b46184c03c8b53111605a42d48b5516b62d7a062c7d5018a2f0c8c740c58faa1f9c062916b0faa033423f836721f63f0407242d986161182072c0c5019a43ec3a08b3b01ca01ec03e846681cb031406690fb22d61f5423f836705b23eb407242d9818a033487d87f70eae18045858df10bd62d4a072c741018a45ac0728b41156e21b441e88cd0faa033423f885321f62cec3fb836705b2021417582e3191a11840e180e70cd10b663ea80cd08fe03148b5885321f62cec0728b7306ce1b145a0874108ce2abc6ca819d1e9e2d4c2308c8d064e0c9416c81f316150b6601b883d156e21fc41188c304563edc37d82510a02124c28141b59fb619a2072c0c522d61f54066847f06ce1d0407281b517ae0f3487d88a91a1e)) (q (ReplayFast.packedGroup 6 0x26da281c2e10a06261a249c31f0925140e1648983063e1c341c6827d0dd207fc576873501ca38520c2c4430309124e1cb8b7c84d3024403c4263814e262c22180a101461c22078c0dd23a5029e4c382c913061a2c07880a7132600fc36f40a78592260c1bd868b01e21ddc4d18443014a028c053867f08c210041418269133503c634586df09ea098c4d1897f0d16110c1648983014201fc03e807b00b2028c02a8057024a048c06580dd16a2267437480f113360cce6c982698cba21f2078c07b00fa015c03f805500b20b244c180dd16a2267419c893b11ee171c0788b1110be218c10c88791c1e22745ae84d5000e124c3fe42638d1609a419989970c1e098c0828be90fc90cce05080a7096a1bd428142698fce25fc34584430142028c8ff826392fe1a2c164898306f6110c050807f00fa01ec02c80a300aa015c5a8899d0dd2049406485f7066e07fc588821904c609a42d283328bef110c34582c913060dec1e585f70ef51f9e4bf868b08860b244c180a101461f9c8ff8b508fcf265c345807f00fa01ec02c805500ae26743778c348fcb110c16489830022400c2008ad718ed1a2e345860512fd1a2e3458e4f23e10b8617089b28887261c22187c31366268c2fe863d0886396c4d1444386c20b244c1844313160db41b3898712fe264c0ec831f103e15fc2f384011fee168c3cb89b70d2a1f362b48c570fed1e5e2d1881f158e10cc00886950ad22f8a221c44306c21e5c4bf8373130e264c2fbc5f70592260c40f8b950f8626dc4d987e10f99024e3ba80928fc3207c18f87f708022ddc24381d1079625a406687da8f9b207c1648983172a26dc3e189b3063e17dc3fb8401097a121c2d183cb1eca1ec22fbc2c913061d5c18f8961132e01442fb86e70dde2edc4d345f78592260c3ab89610bee265a3cbc44306c2261c3bbc6df0592260c38682c90442260a36fc9970dea17da221c44313260dcc1b3897f1316393c3454443888618044cb44438592260c221898b06da261c01f897e8887110c4cd82c9130618144bf804d1871110e16489830bf217d44bf8997007e261a164c1a1135e1b7c4cd85eb0dbe266c43e80a3014e0b244d1865d0cfd0b2636f81a1135e110c1ba897f06e2264c03d807d00ae01fc02a805905922674378881f172230d236fc1a1135e110c1ba897f06e2264c1b5898b130e21ec3e189b31c2a16c630985b0888701ec03e805700fe015402c82c9133a06844d786f1014a0284051825f0432088c4c5844312fe1ddc4c9846108021b7c1af477780f601f402b807f00aa0164164899d014a02840d089af0de2097c111898b0eee0de44c34777888625fc03d807d00ae01fc02a80590592267405280a1034226bc378825f0446262c10c80a306b61b7e06e9234888701ec03e805700fe015402c82c9133a029405081a1135e1bc412f82231316086436f844313351b7e43e81a1135e01ec03e805700fe015402c82c9133a1bc436f87f90146029423089930b8e19743bb89a28dbf01ec03e805700fe015402c82c9133a029405081a1135e1bc412f82231316086436f4777903e2e442f58c348dbf10048b08986888702344c342c9930e1ddc02b805900f601f403f8055034226bc37b844303fe0b2477f90c28887261c22187c1135d110e02b805900f601f403f80550dee0b243e189b301ea1b7c06487c7218602940508bcd0c72372c6fc899f1346265c8e285a508861b7410c825f06e20dd44c98b4f12fd1dee79a89928dbf1ddc3bd897f06ea1b7c02b807f00b201f402a807b0592430c05080a3024a03d42e786f70d3a21923bdc77b13260dc479a818507960cdc1be898b081e21f23bdc05700fe016403e805500f60b24861838f0f860cdc4d983cb17c91b7e37b82c90dbe1dde3e189b28dbf015c03f805900fa015403d90c301ea355c2dc8bcc8b9f03d43ec42c985c226cc4c387c1135e385416485eb0c02266c0f989968593261c17089b305921b7c3bb82490f8226bc70a80a50142029c3b589a11b86207c1358219098600bc7fb807904be14047f181d706c23d5c4cb85cf15ae12223bbc6f70dfb1bf44d7470981ce048a36fc0a513261bf44d7837101421bdc16486de8dfb1f044c346df84be1a9e10c89a085931bfc0d089af0dce0b244cb4459814a028c20184588d1717ac4cd465f8dca40741ad4657951642ac8e046438fb62bb416883d507a613dc80c421d9d1e08745ae857b09a9186e7c6867a8c0f074434589692129179e1c78ace8baf17f453b45b18b3a1f4a2d7c7590e35167e09e81410c3a014a2ccc03d0021161e63789690ff516163808f628abf00244b144998df613fa24bc497093114fe046890d1b45084610883368a3728741b589ee8437086c1a4401d8c2e146c29184e50039038615e9019107a00b445780e12002175227cd103039a057c21381ae89ef1a84279c3290f79132e8ab914b06b112ae3b8872d052e41a2248ccaf0bce12a433c8e631cf9053e080814e890706fc1b7812288ff0744456447d8e5a1cc42c3853e88ef0f042af88ed05fa1b7223ac3c1086e10d4008447181a6031a235c76b0e59119e06a80c688831974402443d9eba344c3d743cd843225121cfcb2f0fed0d3e18090de865f07440084319887a1ffa07ac7d50cea011e3ea80470fcd017e18287b0808f1f1c06287d510e2) (ReplayFast.packedGroup 6 0x3d5c06484ab0b7e3b3c13a90e882fb00e41b5817d030b1f0c50d417d839a06c401c836b242a284c2fe91950cf6204c01980550bfa19ec34085710b1a242c27a87c7142200248e28a1d0cc620943ee83a90582164c46088c310922adc16d81751d9e171427088fa822300e41b583f5143648541e586d50fb902064088b90807300e42f2803f0bfa04844f24039807e486c0408111007e27644f180390fb2011c78385911c06320c4ed4111807e279c7c7869b13c600244f7811b007200cc02a800913de240c3ee87d905821cd4023925d0b2206344ed83d51571020602a803f01022764481838f02221f0c19b821113da07fc9158783059a05f400489ef030a279c7c7869b0d7a3e6435f8047095e179c08d872d13ca1d5c68788e8830b00fc4ec8081071e04443e189ed066e0844166817d001227bc3c1922b03fe061477f89e90e5a34dc3ab8781155200442ab91de830b00fc3738ef7098613942f389e117a627920bec03f13c5044601f80d701a6278c01f87c3242a0442090c5a50fa504464f689e50c7a1f640238735052212ac7ea8011189e13e413c4081807e0fd44f683cb0fba00e631c863d13ca00de0ec8698806b2e5c0084033830a25cc088896b048e250c019895706e605f44b3825f007207cc4ad4033830a25cc12389430c0a02044a3855f12f604444b58037006600d4445803912b61394132894f06da36cc1a581210246254c4a58401019206c41f0838d066e09c42424247822225ac12f8ceb12b600e60c289730c0200cc01c8246810306144b986f70101097e0c2888b12e506d667b80838d923ffa040c18512e6222c0c28973022225ac040836b06ea0dc44a7894312962b2c4ab408192960154131894f006600dc12e81ff04be0adc0c2811112d6020401a88ef0106255c1bc87c312ee2b2c2ff89430242048c06780c9066e0f2c7fb87dd0a8618f44188e488107157c4bd81b512a6098c4a78033006e097412f82b708121fe4088896b0b8e0924041808d01fa0a0c1be8df7047e178c68c81a700a613ac069813c810701540c2811112d6020c0198081006a23bc2ff89430242033c24186690f86233c4bb8ab70c8a2cb20dac05504c6253c019803704ba07fc12f82b70b8e157c4bd8185022225ac0418081006a23bc17082830bfe250c0908123019e1f0c4bb82c712ae120c22984570ff21f6c3ee855503690b1e1f082c685c304444b58435086e004427686c90593412c2f142c786f231647e38f7908460cdc1ac823f1eb2040a131c0370492157c4bd8035067236cc1a5894b0802103c131895b022225ac4a9895709ca0f841e082fb17ce1bfc3704263830a25cc01980390c0212d424c42478dea38320c2c7c1129505f601980350c1636ba0b2c387170904460d08973006e00e46a740f18dfe0b1a053c5eb141d029602a8c2701d22d543fc8107067e3a6a051c91d08920c0417c40a18bd61804522409184da27f203fc2a5053a056c0a8853300f101f604b809908ea23b203dc7bf20fd01663868f6280af311c2c087b2809719146c4402180aa0084745804a80ab1bf402b89a300aa1ba44d386f5132e110c05080a30666266c27285fd0bb6178c30b80f080af015437489a70dea265c164898300ae26cc0528993063e207c103896101ca26dc3ab86c90e6a07442c1405780aa1bd44cb85a502220b244c186e9134e08cc11b86e7014e2054437899300b21eac3a387511a2a015c03d87fb08ed01ee02a88150592260c37a899710de264c0888219014e262c2218ca3131d015e053898b08860f2c7e7805680b3015437489a70ee6098a02bc459131d015608882c913060864221805700b201ec03e807f00aa0244861887d17f6269c11982370bee264c18f817d014e262c0b28401069603744c383e1030a266c19980e71346179c4bf41858e1e178a0b2c2e102220b244c1821900ae016403d807d00fe015404890c310fa2fec4d38233046e17dc4c9817d030a1d5c3ba86c915ce05942928515133d06165e6863917ca0f2c16489830e0204441198237063e267c0c289a30666266c58288c8830b207c24587b303a2124a0bec1110432029c4c5844302f9024622181110432029c4c5809102fb263c05a887c812306144c9805700b201ec03e807f00aa044410c8091133a418c3ab80a717620b244c182471c6233641f28987078e05f444d424780ae016403d807d00fe01540888219012226748318757014e33245898246830b110c08882190122029c5d8898b19463cd40c28917131d024634581110432029c4c584430122263c05a8b3d136e100480b40918592260c380831f0d12370c3b58111046608dc89b80790be2268c199899b160a40440488427039204040d745f1903e075c3d988ad0925160e3ed8bc90fed140e2ce868e8927167400841118222265c30086df022304444d18503134e0b244c187ed13360cce2f8833284c717dc4db41118592260c28189a70e0e044436486dc8223140c4d38111136e098c40f85f71325098e16489830a06269c08889b70b4a110c05080a30bee264c24981d112fe1c241318123133603742c147098bca1a5a103c70d0b4a32744b080e5063e1de400881d1040e019c34a45038a061a2e4c9887d0bef029c4c5840f03090c664068f69193e1de418c40a5814e262c22180a501461184200840f1daa)))) (q (q (ReplayFast.packedGroup 6 0x156602a8f36861b00cc1864553806621da299c055006620ba28ac03300aa2dfa27cc05500664932256c05500664782255c05500663ef224cc05500663fa223bc0331de911b601980551e45116602a8f7c88a701547b3406980aa01a2221c033136111060198e8c805b00cc02a802c80570154019802a886700cc488443180aa26221fac05513590f960198e06868300cc6de433f80aa36fa199c0331c1d0c0e02a80331bbd0bee019805509590be602a803315690b8601980551c4d0b3601989a4858f00cc72942b7806601546c742b3806620b2148c033104d0a26019882a84f300cc41142758066015454f427180660154426426580aa00cc424426380660154419425f80660154421408980660154044421b80aa20c2106c0551089019602a806483ef0154420419380aa2ada0bbc055107904be02a89a88253015456a41279472110451a412186821f62088c033179d03ce77f80f2821303cc062c0c50fb103ce8db82f50d7d03363d89027064102fe3ce830280730d6c0848356803b35ac5164019a23a29fa002c0050032185c0904019803a1f0c00c80f2803b00640028617022200e401f80cd003a139427080750bba130c2e3810d01f60a240088b97084202fa01ac80f0f9600d2066c01d000a033430b8111007200fc1c784c309ca1374270812903a601e42ee81270bde083419b41298b8e0e3c08680bf0bba03ec0088425062e1212066c6170bb609d42708034803b33a40024019803a3fdc00286170bb6002400285c7022200e401f810d0986139405f81f70031007600e80cc81d3034c2f78140819b01dc00286170f8e47142d080cd07c207dc00c85190aca45d2066c00519d616843e391c50012001430b85c7022200e401f838f021a03340a080e90a32130c05f40e980ea0e742ac85650c6903362d087c7238a002430b85c7021a02fc26185210252177a05fc05500663e3c5f780bf06462aa46aa841501023d3c2be80031b1d02fe514862913b5020602a803306462aa46aa84151b3a3c647a7857d1b1e022405f80bb111a1ef466083b705661c6200ec7c30f8e001430b80cd003a049c2ee401d839a00142708011062e137427284c30f8e471404081d30012185c088803f071e00747fb8079066e3a2410680430bde3e3c0a1850d0f5e1d5c5548bee803b00143e3808103a6185c2d085dd025e00742ac8565216503368e280810c2e03342d08521025e177a066c1d30c2e0e3c7fb865900f2033419b820d0bbe04bc1ce85ef1aea147a066c617024e177a040c1cd19d200661f084dd09c20044212842107820a7c0b040058f8600e40888005001200fc1c7810d01021d6c00b875d0032100421884330022289401980550ada1f1c54683bf09ea0c8c59e834704323cfc7668d6908da03a40668849118205dc03081710c3505de02a80331092215490b40cd843e089c4f3401980121d741e5880f0912121c0e6831700221de44004017901e00241c783e1164210a40668d23090e073418e8019002e034c10840cd87c22d32002c25f242a044401c803f071e043427a87c7151a064c3e18005019a454c6b3821b124a01540198f19196a3c3c5aa85a916f61aac3518833109a22dc0bb882a8437359c8a987c7151a1eec59b8263043629d2131c7bb0cba2ce419f85d2843701540198327064a1eec65a87c7151a04345bd86470436106c19f8849153e175442a80d10299086e02a8033064e1eec3e38a8d021a1fdc3b08f2310aa034413c85c0819b1f1c546821b0f760c8c2df80c904c60cdc021922b078210043fc907b019a1f62131c3cb07c21f7451740058f8e2a3400283cb1fee0f8429a82630fba086c1918a2e84c718e489f8323082a0ec40a48630800b13d43e38a8d04c609c48a98b55196a2dec2d480050b820994191913f03ee09e416d8aad002109e602a803320862132132c05500662d5465a8b7b0b523c64787849710662a7c45b8e0f0d3605de0748eaa800b015401991530f8e2a345aa8cb50b5203240bb83372456099478c8f0f109220cc4268855116e220c068800501d217541a4895f12da135a132c323227e07dc132427184361eec19185bf008603240fb8337245609961e08401084a1fdc008875718223fd2131c7c7151a18e4627821b0f760c8c2df804301921644108421b806601547a78f190436295c53a892316aa22ac3ee87d9244641aa10dc05500663c647a78ddb109a2a7c43082631236278452f8f0d0b5a381c077821a84c700cc7a785a916f619740524193821a13d43e1805514c229dc49b87c7151a113c5c08a8b217e1f74368922303260b042a98ab71b1a230c30d425fa42a0444536810d089e1f0c3e38a8d1b021d6c3fc841d14d6298c123c033020e32dc4be417d8fba29542f5817c832f3674512419586123d3a0c2cf2914bd05b61d783b702da065a0bec05516f622ac0be4111a42a04420becf1f1ef904463e18a1b007e276422786d5142617f40868a110012287441287dd1bb61d040ca8a0f102615ba01cc44f00720dac90a8a130222185c50788131422002450e856f0309044601c836b242a00fc1c7811102fa28443e1836b1426286c36a82471049065602a80330582242c27a8d731e0e28547c081951b2a24ba123c735001228742fe8d73048e0cd491581410e5a03744b48dfb01f6283a123cf9d066e) (q (ReplayFast.packedGroup 6 0x29a42fe8dcb14ce1f543ad89fb06c2247c3ee83cb0d621abc25a8a47007e27241b68a110e7a2c1c5328a6d1dfa046c33582930c6a05c434046b18b7a17140648eaf0b6d15de34d811b0c6914a618f8ace8a270c64536440d881a09d2262c4c5064a0d12267cf150009127e3e189fa875b068453486f70dd2278c39e8a6484f3247c15f821b10b6064c461817711721ae435b87d5075a1ac439b85d3068209242de83a10b821ef431c863d186602dc411887104f229540868e7f009e291c30785a51e0e299424f84c3099e14844a68513146e1a3c4068062893f127c5b085770a51208e0d08a690fb60afc48f821b10b6064c461817711721cd433787d50b52222c39b86b70d6217041d687bd03d202dc2e9827910e223cc532876b1cfe291c37f85a50f56203440f8a6d104628da445c6b90fb521fe3748a6490fb06845348367082f393c5084281834229a43008605148e00144e441eb9e7a068453483d906ce0af448f817703d61eec1a081e5068a3c442008a6d1daa30cc5ba85ce83d7247c1ec82bd07420a042e9832503d50e8635c84168503080c0d08a690dee092448f82bd07b207dc4fd83d1144a0d9c2278339079607fc3ea87d90c7a30cc35985c10d76032443e8319066e0e840d08a690dee0d9c19c810d10fe0a0452346b3895e1acc22187bc90ff0684534891f0b763c2c35d8a6510fa33ac52a41eb83d61ef243ec5eb0f721a7c43b845e90f32d54132487781d60d1c43ac19f184d21c62e0912301a1219659b88ab0c8521361aa8b8e90931dac3d742478cd6091a422c31f090e2c647b181a70d9119e634d8b5d05861f92163ccb70cf21f643ee82c70a9e11620b1c9bb02c5210e113840b0689210648f864503250646206819108b9045e2ce85a3103e33347fb8b19034e075c38a81168a1f2b0c4b487ab1d62143c03c852f0b15177e30785de82bb14540bb81930fee19ec436815c907b088c646483386ea373a418c1d906fa0f84211881f0911177e27286ff18121df408185de905f2724512836d229210541918f490d1520b61b3840f1d76214a415c1a114f5209e2c888d4904718141b98aaf16aa306c13285150fae041c3fb867b08b520861cb8d3a90370de42d1859d15ae12f23d0c31f24b1121624287a10911201e3748fad1eee2bb2402c2891179002e883800a8fff02cc1a342d380ee0b4a38bc72d1a261ec2338c1cf01f205122d8c5b10021172e25a86f91aad0ace06882b310b513663c9801089ab019433843b987aa0be20f0c18303c10c9e0ad83c285272bd4132893084b302cc2d0425385ee0ee202bc31f0e02015c36d4251949246cc537424b841a224a0f7c86104e1070e271859b0a41018e031808794da06845348371010e104c5578d9503861fe4230845d0fae06740f7834b068e094c12587b90d7907be0d08a6906e229b42098aaf010e070c6ca845d08c21fe40ce87d714aa284472789c923c6047c12c82550b761b0a0e1c1a114d20dc42098fd7123e322452a87f9033a365422e83d11e7a086c42d8177110e11843fb80850fb2070c50881ef0f6e1eec1a08e4f1392478c12a825103ea1c5c14941ef923e086c42d8193116208343ab85bf1e1a29540d08a690f7202dc42380d1000e07bc0f491e31f26096452384d50d9e37c453241c386e211841b1834b068e0d0412883270b7e048c0684063834229a41b88c890cde29b452a891f00c619a429988d711a20c1c7f0841110ea22cc5328fd70fee11840328757038619146f887d9148e153c37d84d880c706845348c8914da247c3fa810704ca1ffc03181190b951ffe48f86de84431c3411040f18dfe1dcc078901a85030684534860114d61bdc25884b514220dc4227891f14da2394140836310a61b7c64481f7167623341a088590cd217047c88f4e8ffb28dc0ec838f14d6278c0d08a690dee29b43fe8a11000a291c02984b50c0212c40cb8613028e03242e285c10c8e1edc2d585ad005a303a0cbc1a114d2291c30084b513c60dac0ec838f077e415c2e086390192167c69f80dd0b3a168c0cb8ff7097a460418a47fd834229a451b81d9157a1ff45238053096a180461c9057077e18e42e080c90b3e03e4008859d1a7d1ff65c88a3688ff42542ce85a308fe00423f6c58302ed1fae21389688fcf032c01647e584e2220c114413f839e365c09f47d386d22b223e5c67b02ed120e4968aa286df1d443f74125837e0dbc241900b02491f1e3188d808f83040c7ad47bf917205da21fc77f0e650d4e1a980c6806310fc01847a9975e1b2471280108ef736d4503477981360e0456b8b6e87930f2400847779d8610821e4c43707911d76544906314fd1c6600e87bc8a97152c89c47099b06280a37ec1bd036e2bfc0bb46df91ca32240bb46ab853601e2351c28904e1029611180e706d202941a4841d08360c9419383f50ba91a6625a8aef0d760afc2e9464384ca05da052c0e706d20d2a019c0330149015602a864281c300cc02a80e08d1700cc02a8f12813f00cc02a809e8cf701540198b6489fb00cc02a84fc8c6b01540198ab88c5300cc02a8bf0829b00cc0a645f780aa1ea2117c03300aa08ba2e5c03300aa172a011c03300aa008a2f8c03300aa3bb22e9c0552031117e019805508bd168602a8c708b0700cc5f942138066084a2b2c05500663caa2afc0551195) (ReplayFast.packedGroup 6 0x2d5491188ab01c2096c77f88650956393427e40e1923e208c10183a101c21a7c56640db80aa00dc4e489e3034229a448f84b508aa12c42e091231cfe032c46088c308ee064c3ef82bf0d7d024e0d08a690f0e0684534831f083a024c43f40a5903e02943ab87f71552100451283e1061a087c40f86af014a1d5c3fb8401155228941f0830d13c605bc0e287d903a2036c60e430d863e0e34243421f83421e1c534416f814a1d5c5548a2507c21abc3fb8401103e05f44f181c502de07444e4838f091105f61c6873682df068453486af008e02943ab87f708361fd455483cd103e113c337816f148e16940e281d10d2a1a5c31c860f02f907164b486c9068505be0d08a690c1a01145e0844f0a6605bc15d830c814b0ce440f86af008e0684534844f0cde247c3cb80a5032e179c4e485b5074a087c2c685a5148e0144306811713c6011475985010986071439a847f230206c4346812301ba178418941c58fb21f6c2a881790ab20af40e2421f8d5e011c3cb866f032e179c2da83a51392207c22787b3212a1cd43ec821f0fb50d0e5328c8f14cd087e0bc891f043e0af43228558843f05e40d08a69123e2bb43618a650aa21bfc3808559148e278c0e2c2b91331065e1e58ff70fb6168c39a9094814b1abc0238797079a207c3378305063e278c0528a470fc20d0c52a816f032e27220b7c1a114d217d422780451066039c10f81231f4605bc0e2887910d51f8618f80a500a60c5c18e86af008e207c337859d0b4600447fb807903a22e7c42585b48687171c0528a47063e278c18281a114d21abc0238797079a207c227866f123e468c4e4860d13320114419821f0d160d0c0918fa3036205bc34a81c5040a18e443687d90bf31d040c940a5863e278c18b831d0f2e207c2d280a50c1e37c434b8a6503ae074464780790022299c29784e10b1502960d08a690d5e011c3cb866f067200142da83a51392169418f89e3103e247c52a85f90fc21eac37f8a6511b602923f0c31f13c60c74357844f123e1cd43ec87db0c7205e43f080791586150c5338559040a3bfa3f0c5a50f291e5e0d08a69083a0c7c3c3c6f713c51076373881f034229a43d98563199e3fdc52385e70df6014408b89e2879b1abc20e87f9033a1fdc3ab8cb514aa06340238f4f1b3a0d2c3dc8a2504321e1c1e68011084a0a8c8ea4787834229a43fb875714ce3ee45328df1148e1ac607a87de879b1abc20e87f9196a29542ce91a31392026c0ce80471b3a28941f0834b0fee1d5c40f83cd14ca088c4f1831f248e11fc0eb8ac2879b32d40718a55079a0d2a164d01f05911476408851d18de1fec3c380108d5f1f0c53542f185e2183c5f48ad685e3206c0f98a6506f206845348357163e0bb425e8219020a01dc49e82f114ce1d6483142f180ea25a43a49059212a14bc17880108b6b28940d08a69105e0c8c78c44cf8faa247c531875b058d115602a81a114d2133c22a842f14d911562008045008e11548f187f8899f1bec1bc8357163e086406e8c651f4607fc06485b517a20cda22ac045034229a437d85ad0b561eec2278047123e10042118b3b0fee28946f282b504e20c34144899903ca20ca01bc1a114d2278c01b8a470df611543db83bf011a03f410c8cf70bc6346426186cf14c9115601b8a4700aa307c01b805303421f5431c875b1872206c7c54037899e00dc5e88454899f0efc624887a88ab0684534805506f2278c01b85bf01920cdc67b81ff2456229c3ec8a670e6a25a439640378faa18e401b875a80ab068453485fd099e298a023c04713f60d840d08a6908aa28441b3836d06d628dc4e489e3000a0a040ec8a470afe0c7c9238ff70b461e5c37a805514d9115602389fb0d5e1154267c1a114d217ac300860514aa291c26789c888ab1abc02389fb034229a4358837513c6207c18f881b172a29b402a86e70dd21ecc0498a6480ab278c18f8047103e115451289fb06c2247c39b89610f661ec452387010e6a12c402a8a648e6f1d5c3f046b18d5e1f5402389fb13921ac4648844f103e1ff2358c9c90d5e113c19c8455144a011c4fd81a114d20924727803f06ee29541df8a47114212d485f91231c9a2102357c455144a011c4fd8361034229a448f8a3706e20dcc1e889e3139221f452a83bf0bd6088452384b50dea42fc8918be50c8a299c27b873d1b0e1a6222ac9fb008e11541b081a114d21abc4e4837306da28dc50883e10846207c5c546af93f6011c22a81a114d21ac450883670d5e28da358c10d13f6011c22a82490cde0d840d08a69123e393c52a83bf0bd61ac451b8221148e12d437a90bf2246191447281931c411ac64fd804708aa1abe0ec83e1248d11560d08a6913c60dd41b8836b139228dc4188a10808f27ec1b081a114d2298c22a89e306ea0dc41b589c9146e2844023801718b229b46c0856f14a9011e4fd8455034229a44f1837506d628441b087d50eb6298c2fe86f710761ac425a8a470fb21abc2578741008e1d0c4e4891f144a36940bb821303c613dc1df8f070a7d11564fd8361034229a422a86e70dea1ba45238a650e6e2844809884d16a11cde0d08a6906ce0db451b803f139111560d08a6914c617f43ea875b13f6247c39b8ee10fb21d043ee836107960f6422a86b100ca12d4463861a8e6f1f543ad8a370fb21d043a18a630342))) (q (q (ReplayFast.packedGroup 6 0x3c840bb826505be0b8c8314021836e008422e40f193f6008c35740e989c20042011c10d034229a400a8a630bfa00d451b891f18660f5c1ec87d90e8207dc42c80230b7a08242e2402393f604340d08a69002a298c01a8a370fb203c44f1839307ae247c1ec874100ca231c0fb885902ee1f542fe84a9096a12bc523861b009a1c340d8802303c6000c068841f0c2e03a426e851e80471f643a083411e1a008c2df40f1806a28dc1eb891f07b21d0403288c703ee20e40d08a69008e005453185fd0dee0384101827881c337a430d804908ae098201ac03513f502ee6758a46811f0ba427e407f88363efa01bc2c1114a23041ed806102ea05c410f4035811e03c453280371422096c533801514c600d45368d0f0116038405d8a2500fe1d5c3b7896901262aac0d48e750bc501fe01a8a6d0f8600dc508801514c6343c0478a65011602ec512807f04b6299c2278a2514d60684534801514c6247c3ad8f4b104a1f7439a84590e5605a42978539032d01fe1f0825b14ce024c6718f2d15560a8c03f8c9b02a22eb205dc08f14ca1f0c53581a114d20054531891f0175087e2e284b50c35038653687c314d600dc140844f002a0b62047c25b14ce17b43e18a6b006e0a04227801514da0b6412d8a67006e28443e18a6b14da1b140478a25002a038439a875b0fb10386783876b00da1cb439582a50402090c38786e4806f0bb402a8a6d06721f0c535825b14ce113c00a81a10e7a00dc13b84cf1b023c1c070862b043e176a176c2ed006a29b2176c7c314d6299400a8a6301160684534891f05da28946d28d0d014902ce059829085b3360426742738e7e3a4201ac80f1dd200d212dc7130f8629ac00a875b0b9d087e1bc84ed09d608fc1209011007a47e20aec4ed166503c60d0887f14d103865088379072229b490c8ad708020d6c3fb875701c2299c7dc8a6509da412a070ca11072229b490c840106f23f1c5128ad7206603c453287c301c229aa078c4ed0cbd03860d08a69002a298c48f87f90cc6198405dcda5014b393431a408f86461054023801514c602166aa866300c73c642554055893e01545128063085e405a031c01514d628dc3ad8b2c80ab1dcc60a4021833621d200ac21f008e01540d08085142229a451b866f123e02ec64480150b8e16a4025808f14da239436f8b55155e145403182730c521fe43fb8a6505d6299c33d815d075a1cf44f188330041023e02a80851422087c51b880d0632023c512808781ea3f62031caaf0c6900860d08a6913c61bdc523821f0176015402380150b52012c2e38a37191219bc48f86c501e229b404388e516aa09cc083825b01c2057200ac1a114d20214508821f017619bc48f8a551e7a0b644e4801514ca177c52384b50dea00843db869d0b82299c065873d06663a044f14021834229a40428a1114aa005453285df148e087c05d8055146e3cf46448c0f0fbe029413c873d0406278a00aca55043e02ec02a8a371e7a021450881a114d232244fd86e90d36018c2618021148e029460787df070e1cd413c8ccb03c6080c3ab89e30bc60414081872b0a72005484c900280431a6c0d08a690dd2295416c89c9043e02ec02a8a371e7a011c644891f09ea0e843f888e50dbe046c7f0802080c71a6c0d08a690dd2295416c89c9043e02ec02a8a371e7a011c644891f1a9e0b0c1c38a4707421fc447286df0236008628a826500c61fe401091e2870f06845348c0f0fbe079413c42d9810a105a05dc9fb034202145088a690bca17ac302860114aa2724523808d01fa177c10c85e11d722992042c9fb0d5e015451b89fb0176103c0d08a6906ce19bc48f8c890fee214c59d83cd07ae02142e38cb5115609cc0ae82eb1f09021602a8a37034229a41b389fb070e02ec2078c89079a0f5c59d88530fe219bc48f80631e7a05dc0c988cd112219a404282d8879b11743ed845b0fba3eb44208440817706845348055146e0d9c48f87c314d632242898f3d144a0f4420183230b1e0ad41d8819102ee02ec57f43a18b4a29b44068055146e183c28983a0870f06845348055146e17943008a470b4a1f0c535838714da144c40683a18d1e30dc5124387834229a43008a470bd6295402a8a370c0a27241b3866f081e1fdc42987571be229947f0868b1b2a0674230883d191a0c144f1821907262df21a1c4cd062b09947d884ac862718345d142f1870e2612078c5a5101a03c2139c1a114d2295448f83bf0bd632244324269808e087e24f8a6a832f1c0c23e417d903e346c24140df9b3a3d2406f812880ab01544fd416f8e5601fe151829d00fe0044297849504d1036e38e871f0d52151c2ba87bf0a4d024e212831480ab207c3578047034229a402a8a6d172a284404989e301b62994378822302de200413987571662299a0b7c40108522bc206dc0550a3a29b2049c05514da024c28e8a648127207c02a8a6d040e291c357869b012602960d086b114d1024e40f80550b0e29b202ac81f0d5e0294508881b00aa0c7c0be90950f66065c380830d248e299420081d71f722b0c533405582de299435780a51422015401b89c913c6024c33789911f02087c17880db148d087e0d08a69123e29541df8fe5038b488c432416f8d5e02945088055006e27244f181a114d2011c049844f0cde247c36280db148e0bc452a83bf1fca) (ReplayFast.packedGroup 6 0x18bc00a426d8c620052004cd8508ee0d844fa8373137a0d744fc8091092a124400489f7009a09b43838b2321721e22004c35d13f21254004435d9b0a11dc4fa8373137a0e6476d400993fa11dc1b085c701220d744ff8d8508ee0d844fd8009140e23e43fc435d997603745b6835c892b27f42e380911b0a11dc10c823913fe12544fb86ef099a356224acd8508ee08e44fa837304da26f2248c47706e626f407c836120820d7423b84370ef511fe31b801483df1bbc2668dab1c961d8c3b281ee87bb08c41ae426d88ee361438691c3009a27fc1b0847f092a09b433885a51a66205472085890f5646743478747157d09b623b8d8508fe27fc24a88d3140e013438689fd1c2e0f7413689f922d2280473e8491002a130c31c8fd51749125655086170c3a024430f861713f2187404885e508ee361438691c306c2125400a8c2501ba1d1c7ce8011086e0d6224ac7f10c2e1874048877a88ff27d45028229140e11fc30e8617092a27f223fc47f093e005223fc229140e27d4502847708fe27f470b849588a227e223fc47f1b0a1c3402683610b4a12548ce84ada352005224fc00908ee361438691c3009a0d843bd8dad012219c42d28d331c82148c26d8d6d097d1256114875713ea11fc50387f718be10044f9801521ba25a223fc015140227d45028373137a27fc6c284770012281c6cf847f13f2125424f91a113ed127e6e8804d0b4a187429184a901ea3c2a24ac9f922d227f223fc0fd1c2e27dc3778b0f13290b762f18581173a13c20f6c1ed05b911f61ab8379070202e20d0c1a11c5511de0d08a9288bf0684384445983421d7222bc1a10a9511560d08718803b068400e41cb8342072a223c1a11ce50cc60d08330888306843c6443b83421a92020c1a1008110e60d085fe886706843014277834209da217c1a10875107e0d08d90883b06842fd441b8342460a20bc1a11f15100e0d090ce87ff068482643dd834225d21edc1a10c450e8e0d083a2879b06844f543c9834229ca1dfc1a1147d0eb60d086248753068454043a1834228621c8c1a1150d0e1e0d08a4e86a7068452e434983422a321a3c1a10c4d09fe0d0862a84f306844e8426983421c420b0c27f072e01420adc1a1089e29cc543863d0f1a113c00a81a1140616440ad882712d2313c1a3415b84f209a446a816102b6414a134c0af19b20a9489b8159078e019c7fa415b91aa0584627815b04d109e64138591189e058431b853524123b0c134416182b209e40b042699656108458a826900210d1e86e815f200a09a216cc4d105b24122199c22519ce353c2bd87688633068413b8e1721090c4e02386808617034c67a400b80161b6a176c1a101aa1f1216fca7d158a286a16cc2c30ed10b0634f86a108bd05ae0d08fef143205ac51f42b98b3a1a3c3ca850e856f322c5b142af8bde178a0b7c16f0e590a0613188e684f3495c4044269835a18dc83680c684c30dcc4ea425b8c0a16f42df80cf0be107e60fc8d528487110c0fb42298012005210fced9002907ae2b4855b0e5d078e0b0801482b7062c1ff413b8132025c1e4406183422a22023c1931f5d00d67e181f6802b00544fd4023845207b40038bda804303f46d685e309d632c46d1835f088e04ec1a9815b1ab5005601a8a37002a298c01189c9037e068453483730c16008448f8db7008e10443e18a6b16963a6413281e3196e39ac0bb4047802a298c01a8a37004236dc01189c9008e1fe43fb8b3b03d6018453541eb806a28dc00a8a63037e068453483730c16008448f8ebf07ae118417181e389f205d61d4864080c300d451b801514c606fc0d08a6906e6182c3ea846108ba0b8c33d82b9111e229446083dd00c205d40bc86810b260c4c1854197832e21540d480d102ea3dd20d4c0b70ffd065e42e82651d0e0bac1a541718f7605c20c8c5fd0b7e16cc0b8c5ad056d008e00a87c314d61d6c01187dc808f27ec02386ae81e31024220845710ce064c1578e5080ab2cec191808100060ada023c035146e0084204801514c6011c1e88ebf0ff100864fd87c3034229a400a8a63006a28dc01089c9037e0dcc2fe89fb14da247c535875b19123a6459687dd0fb2173c51280550eda019460a88c71422186c0f584b50dea3cec2db85bc81771edc7844021804203c44fd87db0d5d00864fd81a114d2005401086f50dd21ad45238a6519d6295405d90be804327ec02a81a114d2005453185fd00421edc3dc8f0501771f0c3ad40558e821aba010ca6d01e200545318035146e09a401083bf00aa16ac2d485ad0f7604344fd891f017611747d681b70dfa07dc1d88861144a03bc1a38a1108720a0a05dc10d034229a401a8a37123e10041418a11032205c40fb8861051203bc1a4822503ca299460780ba80ab00545318035146e32240de8a6b08ba10047d0402184d20684534801514c600d451b85fd01e204344fd8a6d123e362c3de802114223e641928055081605c401881bd1af618fc8918681095e0a4421941718e861aba02ac5fd1b1611747d681bd006307dc2f8885910e1008600a8a63034229a42fe8d8b006a28dc48f805506fa29940108a55011a0a0c10c84010062418c22e845b1f5a15b40db81bd05c6190a010c05514ca005453181a114d217f46c58035146e247c57e802102e210041ab821919ba418a0b8c45b1f5a)) (q (ReplayFast.packedGroup 6 0x1fbc1e58fcf08b6168c02f483b86ce2872047c19f011d20ce2308a9b08b920be3a88010904f084c46046a3895e1a8a411c69d0ff21ef4333866506520cac35d8c5f095e1d8435140b38c0216a47418c251be613dc05948198b5200ca409c157002920463528010901b19bc345480ba0262d440d680a2901320241b3819490132abc5074195832a03ae33380eb184d2016891864888bf1d3422f45798fea2bd42bc8c60900321dc6888280864b1ee41928cc70d310a0614087668fff3d3c34547fd842605da3fdd1230abd1f960cf85328fc304740618ed08a831f8451c43c18a6a05bc1364299886e06ba009c0791f9e0a641e080130a820d723f0ca770812289a3eac9690e551f360f4802485c7000422d845d05c640dc4ea42e38ff21fdc59d8d9505c614cc0df81bd01e227023e2ca4313aa28745188e4714c110fe603843e8a7325a45d68e570a720a5c00847bf94ee28e44b88b0114251e9e7858a7e8f3327141b98a328463290c1b889ee807308c401c47878fe214243fc8457024e0d9c409440d847e00e2205c40b08191dfe31183a90edb172c1c3471d83ae11cc7ef46078b6e1b7c7fb831d0e96181c24745278e421c743af852684f709ec13e870d00a11cc629a87308d871e743cc8486864f0f8419340d9839a0c7c3da8eb70d860362094c2010e5503be09482711b662184077473f8a7a1caa366cdc30d12366442446c38ac2059a33dc42f1a1511a640b8469218e11343f788f1204d17c60e6876c878b252414e90c5012617c41e24327864e01b43bf80930cf508be67386cd0d96089c117439987322de2196c613065919a6309873f24a50c9e03680af0e5614ec29e8535012600447ee83268aff1b2436d44778efe1cba22fc7a70e550e6633484770f0e117c2bf83cb063e1b0c38087bf11be0e6463947bf8eea34843d7466993fe117c4f88229140e15fc1e583610f0e11dc18f8acf13fa241c22785fd0cd228147a5863d104a3bf40458d0f0e8609940bb83d5006d1ede39591370f4f14d403c416f82be25a40b7479782b217d400a478d903217043f7457f88be1e1c23b8361063e15fc56789fd0cd21194502466987323d0a2bfc9f10452281c23b857f140a24b41f389f30bda19a4660457f8afe11944fe457f88ee0e642bf46c38f0e117c23b83610e6a0c7c3b18a050d8627f466b8ace8d87117c23b87870ec60e2450246a18d761b0c35082bd00491e262ed883f0bb91d8e18f8939102e1d8a3c3cb1d16f11dee40282d68ee73a8c1ae476d81f6185c6a1464d8c7219323b1c3f910411d760ac80148597002c16586df06b91d6e36f87518a760d7239fc6130ef91cde29a835c8cab0fe449c865502f91cbe29d872a8e3f205c18f8ec90ea224e449688208e33024c1e1471185122312387c5c106b91b4e8ab86d28e13068462f470783c60052381c0110d9239a2167c09b0b3a1dd43d887ab059e1c0419044f389e6084a37ec6f91ce11b7e2db85d300f11b4e00680108d63074436446af8b3a1e52354c52d06b91a960af80148d1b167434a467b8c5e004233acff70b46468a338c4a51ced05fe1ae801502fe0e745a385e3094a242427685408cd3052400a465f9bba00520b3c1ab04d9058623f80150ab6059a04ac31f02c20252329c41b0fed1946022861a8c9f14547dc464b8bea192a326c52506b90b1621183c11f8e3e242438cf3058919063fb87610c81192e2f680788c8336dc0fccb3b04e9025e2f28dad069101f604b81f900f90c3e3af8f1c8263205c3e183e70c5a3cc41e185f50bda23d40af8079061e45cc18e801103c6121c24584e703ba04c42f14637902e0c7c285878a893709d444b869d15be2f6c003849b132a1b4c37687e4886b3c3c1a94357931a10d412083a306ad18ce6db863188da1fda317c15f078518b640b92128c5709fc2ed434fa0262d443808239123a04141a78bb32062040a313c8170b09189635b8ce70aa5188e03d86748c3f18fc46e460d837a06dc32143b387960eca065c0cb004d15fe58e857f08bd02a637f80a88c1708fc054415d8e0208e40ae46038e46004217ec08d05fa0a0a0eac1d50ba61a422ffc667186232ea001c6cf05861f9400185a085831edc160421d8dda0872079c71301e516ce38085b28adf19742b7416f815e05ba0e3c37d038d005631980148bf7445400a415782ae005229bc537002917d632980148be318b400a415382a600520acc1590029057e0af80148a6314c400a45ed8ca200522e9c64f0029170632680148b6f192c00a453b8a760052296c52d002914f629e80148a6b14d400a42c18f720b022dac5610f990876003821c86630e4c19845b3871a21122c8c7d52111159625d856487730f4c1dc4185830a0e420dac6ff036914461c18ae28317181428840ff831603fa2c7c49517dd0c6618c83488b0f1ba457645578df63aca29fc37d0a7d01f62ab807c84430df41104027804e17c2012c0250ba510ae215880a83871bfc0e145758e0e30ba103c80f040d15461bc91f8880b0dec202418780ce061a2a5c81910dd13be1c684ee8a8f1c348e140a7814e0e8216ac93905a9010611480408a5f47a41e4417b82f60efa28fce4511c514763d383908a27477c4714501a3ea238a26dd0a30751133e7f583a8893f3c5c1c844959ade018202dc05b160512465bd8b0286bb) (ReplayFast.packedGroup 6 0x16a46878032878b14f423f415180120f9c1e2815119fe114e3a8881088871f7c51043ffa2663bc21fdc5db0bba2424480847e8733171c5548415073105461e280090fc61d342858151043e14ec00843ed8bb624241ae43c5801217d42f6874d00f20a741e243cf92022d5a1a2c75115ad0c0e44c87b906562ffc14884af100a42fa144c2890011054600483e7084e1fbc1e181510e990a2618a80150906054c3a641498ee626e2004c229001103b630f80ca810b0d141b38148802736e4030400980f63be482d80ed010a00241d584090085002607680850756004c14483cf0f86002402180b91b72343430c81bd16760924132888f106619cc403820984ca21542fe805b0dd21a6c181817717fe128c10443cf81da021400987c313fe0eac021873d21f10eae3a3816f075617b41e043ab926a3f3c1e183c7086e0a7400880790a7617d410f43458bfa284a042c08520b506f60de83cf08b902be34d83410aa623642c386bf096e1d12042c0ed0e26004c3e183ed015e14244fa80090756322c4838db71676021434d87bd13e2114c1a240af81da1f0c59787470fee1d5c05743ed80261f0c00480ed0e261b141f6850916d632f440083fb0b8e28e45058a1f0cc60e621fdcc8b00122dac4fe8db7095634444f843ed81da1d1c3b580af8e7e02bc3db85f50e0d0e1633086630709087610e8203181d0ece3dd8f7b0885021650a8a2906ce0c8c04243ab9426289c537836706461a6c03f8f0f0ffd00ee31d803a8747223c419439f947228d48b48a3a81db03b403d43598b960f321abc73b17ba1af215dc5ad0b5605dc01688af06822bbc10e428d80d2083482342058d3a1cec10240eda0b60a340769196852736dc3de8293017a19fc0df85a0829b29c46728a6e821f041c2fe85a916b637ec73e87bd1b1609d427e832b065202cc2d0814d0526043c33f40ed9df20a3415d839f1b7203b4009835681db0a3436280ed14b61fd40838db716aa0a02076c5fd0ff21fd40838db708021d5c3af825f10c61f0c1ac869d067204344fc8dfb1e1e02f4076435993f237ec73e80dd09860d641c583a2840b081435e439f8ff21f0c59742bb851a1fd4009828d212629c434e87570ebe1d8415d87f908120d5e3e183568577004c547866d14ae0ce43de8aaf0ff2309473e840101ba02f426183590b420e2c08687c307450a3614486610cc60aec64a839f122628f451d87590dd21b2c59890b105d210c419e84fd09360eac14683e50f790cf6229833c873f0a2415d87c30cc2198c1cf8c951b3e280462f83390fee10440448263110a223445f89ff0766418a1cfcd9f073d0ece011849b0f1e0b921c2c0890c1a224c419436f811a03f410c87a50bc50aee77c838500260aec3e18c5f073e0d5e4f9802103960d5c08286c9002237c4276862a85770e1414480130f86002450085fd0fe61d5c33186610cba1d84236864106de0ecc15d86c11a990aee34e800103960aec08286e70f510ece34e85fd004200046f88549231a0aea1b7c88f10aa1a742fe890705761bd437b8833037a06fc339836f141a33ac4df43999b3a015406e810d03950e1600987c301210dbe7cc80d103210aee4608beb0f0a0cfc0bb82bb0c1a164c1c2845c862b17b439b42d392521e5c22f42bb8c1a0cfc34042b18922246a144c013153105262fe8a38802701ec82d87c313ea004c4048747102a010c2048c5f0eae39742e080150fde05241d9417f833a0c52009c01320b503363748a588027033464a8013102a1f0c2e082890e1e00547278525241e1a542d182b102fe1fbc39a89ff057616bc51e42b18b82205403682b085131f0c4fa8289019a0aea167c6e913290aee3e180431b3e317a144c5c10f86033440a806d0fde3f3c2d18c95108a27fc4fc8d9f0fa243da10bc9f913fe367c87b40cd819a004a0edc4f716761fdc34e876108da1ef4138827506560a242fb84af08b6448c6ab82bb02ed03c625a8e7e819b033440a87c30b820dbc078870f1c9e0054338920f0bc61a34082870281e31f0c4fa87c3102a03342e0836f03b636140218409140227e448382170bd61cd439c87f90fde199c1e58f2108ba03c422d4217940227e448389f313ae16a437b882283b7170438082390dc219c41ae40cd8f8620542e088410d92152403687ef07da3f3c16782170b460b4c8b38703019a1b5c28383ff0a6215aa036c5c10eba24e202fc01d1e1d004e03d805f0622004c3e187470e261dac036872d0a120a1c503804319161b141cc83b716d632f459d81991095004e009805f102a1f0c2e0870f002a0dbc33881da86df0fec1b7401380be004c188c8150b821c3c00a920d1212076e2ed85e30c262402009c05f102a17044208015062205640f180130b461a3c34a861303b5017e02f884d0f86322c2848747102a17043f7865f0085213602f88098e8e20542e083c105612006645839916d62cec4048a351002282a404cc8b07322024425c2811e3227c2036c76b0e8e2054036913712421fbc7e785a304d61c0438b405f8b82017c2d28815108b1a3c34a9211002921062e086a480bf1f0c50387c300be27d48bd88411b3e1fda420cc95213a45c420787f322de1ba402e8a0e80bf1f0c50387c30732017c2e0804306ba3a8c4dc89f080bf1f0c59787c3073227d43fb8757102a170400a81591272))))) (q (q (q (ReplayFast.packedGroup 6 0x241fe449f8012127a29cc0090c11142e0048ede8a0f0024499450380122a0a24ec0090db1124e0048a1a872300241c8448b8012290223cc00913a511a60048a7c88bf002453a443d80122a2a1fdc00914a10fe60048a5e87eb002432c43e780121d521dec00913d90ed63a185f8844f34441138458875705641e18093074f14ec23f43978c720e0e84f8452857f002453e811b04e2220c13188bf150642ac0118bfa84971ba40558f4b0d362bec15f8d9508263f041258832857f1ba434d811b015615dc04483d911262efc3ee4291903e25a43d587ad0b3a0afa04ec7bb06562d6c1fa826304ea22fc04e829085df10446e2402f8e6a03d43b5872d0e5600bc37f8e6f093a1c5a017c72d005e1eb4177832085a71dac169872c870314f439943258e6a1b3407a422b832615644408323082a02d478c84c504550c5620a8f4f00c50c46143847485d305dc01288b9000e079c29342d38b4a1bfc21e42bf862e004215bc3c908ae3bac1a94289801229d45458d0f126641ec40c8a5e84d709dc70b8348845f33ac13b421f801228bc0148a1a842f20944f2416f932a2fec7dc82e907e905660ac8ac302dd077630785a5241a1a4400a881f241d062e3ab909482fb3d843de818b0649054640f831f0702093413d8969046a124c84a41358b721aea099c6bf1e160afc3e641318ed61c04633866881b32d6c43240b980121f3a04bc81f0ed61bfc2d2826b005e01e436f879480bb057c3528ed30dbd015e18f8701176d00263e1800880671e0488b400980660a245bc805713ae2a84500869d0dee00cc02e80430012241c1d3820517d6025c39a89391aae1af40b484af04061ff204bc5c100121e3423c817c8123024c008807b83a21222019c7c30065016613b8005210900ce5bc8229140e016403d89fd120e27c44fc8091006501ee114805700f6353400482d30fd6025a03dc05700b208a400488170172010c1f3807b012e024c2768baf05e6176c2f1827f026604d4247831d0f3a192c316409780120f9c09883c302b224e203dc0571f1e32546cf915480b31f0c02c406d812e09da02cc06d00ae08a402c8d4c80db08a402b83ab1a9901ae17986ff09ca44645d58c090bf6058202cc009102e0f9c21188fd0b5e05640af838312720774316848b063a192a02bc0570452416a02bc05700b2017600483e700da1e3202cc7c301b227e40a8805900ae01ac004854b102e03643e185c119160d1c02e898d0a061612035c009102e08ba02ecc951e1d015e02c87c300ba0544004831f102e0364035850b00f6296410b877505e6015a10bc00907ce161c0498d1d002101ee03d87c300ba27fc3808a990cba3ecc753406b9916010c03582171bae1ef210bcc8b0f7a1a7450b8b4914e101760a886c5192a036402c87f10f86017410f86e70e1a085a10fc00907ce0c7c40b863712721fa410f815917321c6202ec7f11916010c3de90e900ba36a4554415180b2154c15b8a15051203642a990791aaa054451442b7856e0a2600487470b821e341de828907f225a422f42b781b21f0c035815100b21f0c15b405d8cda2d24874405980b2002440b831f070209342a580d90b8210ac008859d082d016602c807b0f860c4460c805c862300243e1902913fd017636280d90fe21f0c18889f90d8a380464a8c0300ba2922188c00908560e0418f88170e1a2d9c3c5892d0ec63d0c2478ad719b60b765cc847e80b300241c0831f102e01644b4842d0f22123202cc5930e8e002418f88170f6201647378eee845f076432a87a083470f2422b8bfc81b31f0c7a08a0706220024117876301b20b7418f81a301fa26042f18cf71db62b9400885812151068e00481a30fee100409885ec85bb08bc18880d907f600241cb87631e820c7c40b8151062a24b41da8821091e3d0c32581cd08d214e44b480fd05ba42a2117cf41140e3d0406c8311045e0fec28389390ea6002418f870d102e2d9c496864b0eba16842f6d0d5008516861c0848f19b60052283c009063e1c3440b8b67125a01643c587ef15b20c0448a43fb80120c7c386881716ce24b43a380591d9225a45cd8b9c845f3d04503831104fe03641fd85a1045e141c2ee85db12120d7423f85f5073908be06c8e01192a0c4458689fd13ee27c44ff90ad1f32343c11745a1870e10bc31183a910561bac6ab43fb862209fc06c85dd0bb60fec082890912d23bba188c5a10012152c06c831f102e0c441c0824d0b821c3c00a89090bc610ac2d7839d0d5e00422d7c00907ce0b12188c0d90621168606c83110b2700243a3831f102e0e04215824d12d200442ce90a8849b0744216848c81b3164c3808009063e205c06c8ceb09ca2d9c49685a10d921ecc371824c8b432e6c0e540d980121c042c988170b421d8c38f86271cde036436445a18012154c18f87010ad609fc38085db09d6072c48081608b271c044c68baf0b0b1614008458780120f9c049848a8b0b00240e885c1002a05f40a989388ad70e0436080511769154e00488170ed61d1c2c24147871e074c06b81468a932b5c36940b396aa02cc17d443f887e14c656b84ca887f48ac4a4843f0f0503a607e85310be2260407445318c2e2a72283c00907020f9c21188fd19b63cc43bc879b0be60aa225bc0c909dd03be191869b0c321ef47cc85ab01dd120e31c80148067) (q (ReplayFast.packedGroup 6 0xde40f240af84fa11a421e8bc701a20544245854b18be16840578f0b05ea048e72784dd03ba174c56140af88d21ba462f85a11f7236e434d811b0c3211a43748fad0e6a141c33785c71c9e14cc26e867108f206cc0cc819d07f610cc31c81230be63d8402287bb015e079c1db4151887a393c10d84790c0a11a434d86e90236141c33783fb05ea17cc3ef81ff0e6a05441de8dc90de6080c2a788270b29054605c837908d20c7c0a8827b0b4246e213ec27d01a211f453f89371462290c1718b2d0e6a03d431c8e4f03ba19c223ec27d08fa13e64938a29147644f4270c3d1165a3f043228e4d1b72317c08a87cb08b511f613e80d10dd23d2c586847d041203d43748f4b04121cd434d8afb0b8e13e426e86710c722cb43ee89dd14660f5415d8f6089bb183c57c85db0bba25a427084dd2216040a27cc0b91c9e1a6c124837b0496270c30284f9146619c425a8c0f0c7217140ff89410fb913e6307870d0b4a2be47fe860288fb09f434d86e902363bf457d8b0d1e96034433783390b8e287c38f85151912393c3fc868b03ee083415d89c10366067445987bd0c0a047c10e80b7108d09f606884d504fa11f451444d59f1e1b64700447d9c9a11f44f389270cde393c4e68605043607d452587d9008a12d4258864709a911f623e831f07ed11f612487d90fb6191432386d915b61a821fbc0b91036207c1bc824d05290b8e34d86e9243e082214ac73501ea25a43d8427d8dd22c340688f4b008607d4104421b8172183c57c83f683eb02e407a8379103e07d4303920c84131ba434d8afb0fb63c2c1ea84af02ee0b4427941f58172207c1bc873501ea0796303867081a303442838469178e10f422f86191a1a022c13a81e50916152c0de8807067e08220f2c469087a117c30c808b1a1a09c445982750bfa1a6c28385c70e721d5c2d080ed077a097c10e873515860f944aa81691b16064a076c0b906f211a4374836f0d36171c215831f01da0a542ed873504fe1af478587df0e1a07fc4758c4304f903b612484690d360ce4261801f0d9e19e41fd81e50be503460fa8f8f161a03442b986ad01721a6c09087410e86171c77e811b013e1b3451c854106de0f4413b82e2813f04845138587143e147c27c809e81a307d47c78b0d0b8e11f453f8a771462175c4f7862d13221a6c90f8da504360aec42d84f70f7a16fc2de832b01da034223ec44f03ea3e3c58680371c9a11f453788250bfa18f46d28ddb09761cd407a82f918c6097a23ece4d1e961a6c39c86cd0eae25c412f873515863c2c1688169095e13cc0bb425f81720de439f87c10e561cb429d81fb15ae11f20fac24903ea15cc37481210ae62c3412f86ad946218b4730425f8e86097a2b9ca6f0c7a494212fc24b143e1b3451c41f58172097c700826b007e037c00086e9145229bc72688250c7a36946868ddb0976064c0bb86b50d6e1ab413a85650b7a1fdc3dd834105ce0bac0fa425f88562c3412f8a7f14ee28c4316831f1b4a372c3ec85cf0e6a0ed44708573052b02e41b785db0bc609fc082870d12d20a522b9c69b0986007c36582c314a615cc3b4425f8172113c01b8b0d06f6393412f8a6f104a17f431e84bb1b4a1cd407a8ddb05f21fdc3ab873f16b21cbc56b425f8172393418f842b0e721b343ab897106de097c2ed85e304fe0414008859b092f14ec2c5425f81721a6c1bd84c3003e1b3c0288a490432429a01bca29144e161c28f8efd104a022c3ee80370cd609920b6cf4f0a65037e3748a7e80ff393436689e5221a284a02ac50708d22f1c21e845f09261604374869b064601fc3fb8b3b1f72343405a8d9d0112097c02a80df111a21a424b816d1d5a1afa3a2cf1913391ce683187f70432100423e471f9452243c1258a308e3328ec4898a1f148628e437487179c9a1b321f1c3e31a2d1c3e61081868de3488c06c46e38c022832370c56f141d195e39a86568db3183c00f85da8dab114c14ec29d0dbd106633384190ff114be52b852f14de29245388971188907be54785af07f211a40f783fa8da32a3c5119133144207be2ff81ee803f13742708ad7003d1b366d28d0d0aed003621b800c8d8f074440f85a515ed1b0611b908080bb109c02e46af8c261e2233fc789086519363ec864d0e350a6649a8011039e03e414c467d8c7219c63a8835d121214f42f181052212040a334c46907f60fe42d091a10a05156e37886ef13bd0a4e40f868d15ae12320b0c56f146904ee0af813b0036058207fc98d01fd08be1a4822f210903fe5d780930022057c23f801501fe156c1fa403b81160fe42d786090a7222a473e89510fea00ec36382928cbf14d423f4659978e15bc511439f873e28f2047cfb919ca023c5fd46578fb218e4229465588da34b41324325958608020adc31f0e020c92004c00902b50bb600482ec85bf002416f464b8012473a31bc0090cad0616004818481e70024079410980120422316c009170118ae0048b888c4f002433e461780122e32220c0090881183600486d085eb002417a46098012435a2cbc0090b2d17e600489048bef002436a45f5801246da2f9c00920e117c600487c88a3b002428e45ed8012359a2e0c009189d16be004907a8b430024855459d801242d22c9c00922a5161e004913e8b0b00248414581801243c22a9c009223d152e00490ec87fb) (ReplayFast.packedGroup 6 0x65416982390b4a1bfc675861d051605ec1488c3717e90a4601b817b014e1a440e786c90f5e0c146bf8bf4832b01ec07180370dfe0a5439a819505220a5e05c85a50c3a0e4c02691ab0a46159c1f3419581720a5439a807b0472142407180370d8a1c4c7838041158625743ed8b6b0b2e101c175819509550a5603d80e3006e0a5407a813f05231f6c653909701b701ec01b84390472038c0f980db0f8904fe05c85a50dfe18741c9804d03be38b40e184df0522034c09f429581c6169401b86ff10920c6c3b5872d127a2682148c6c91ea6004211cc07b006e038c11c84390bbe0624145c0f5212e1f6c65380db212228c206dc7db02f20ac41488fd907a628d420c85a910ca041c3b0828b01b50a4650f8a23155e239413ecb550c51062637f89a1047e020c6e184df007a02a42fd82d3002a031c0c48ac2847302e401b80e30b4a1bfc30e837d0106182c0e780f902821a44069863909be370c2e740a9817208e41bd80a880f702e401b80e300f6001404b81f301ea173c3ed8639079607c402781f904131bfc36484fb199e142c18b831d00f200442b3850483f3207c0e8843a83e302e44b086b1248d01ee07180370172207c1bc822d0dfe03d43ed83cb010610b403d40e3845200dc37f80e303f207c4093c1210e6a0824284849d006e3e9c3b5827d0f5a01041828cbd1afa049a13ec209093a00dc148827d14850a4601b8cbd024e09f60178fd8841328c48998cbc83f3038c24e803702421cd47d386ff0ed61cf471287ad16520c820f8c0e3006e3c1c7d340e3817200dc37f844f04de001402c800101c607c40fc820884e709cc50e41f983f209f453b8a1d0bf21884641427da29209ce3708a1281c702e401b826f000a3c1c01b85cf01ea18b42c391951b3a084c071839884df02e411681b5174e0eb437f85cf0c7230bc02781c30aa21a1400a422d81721bfc1bc860b1b860bcc04184df007a1542035cf0700d5084e41289ca83f3298452b8a0f0612393468684bb1b4a105478c819303f108264ea89cb137e2d244e341f1946227048998a0914461fd46118cb90eae130c13785cc806f08a401b41ed8c72173a0f2cafb0ab107165848714831b18144e6418b8b8e19bc5b58cbd16761d5c3b2873f0e5a1cac29985350a76063400882a1052e1b7c409807882df02e40ec838f0c26051208ac099185209b2057c7f715520be41398a1680eb02e440f837900ea075c2e984bd0d1a2b5a02ac55b14961bec4f3403780aa00dc2838469178e10f41fc869b015d00de01b8055022a29fc49b8a611462290c34d86e907a22cb46638fd917ca2bec31084f70bd6191c57e83b502ee238416c8212822b00dc27c803700aa1a6c3748b0d15f63bf40b786cd022a05f620c88290aed05be5118a1f2116322455785eb10c9045651a8a5707a2102408a880c82a30c8c0f887bc806f00dc234869b00aa0fe421e8bc70a0e02be304851d013b1ef427b86e90d362acc1958b5b17fe18640b786a30139018e7fb805b8b6e168c20b4037815e015401b8a7f14c228c458b8a1c806f02bc02a80371452285452c80eb06461054787869d00c500de057844f00aa1a6c3748b0d15f63bf408d80370cde016c0b68419105218d202dca231412054484580eb038900de3748efd0d362bec5868055006e1b3402d416d8102283a00cd079003102be05c8379089e015402180af124e29fc52c88ab0ade17ac2d48a6f166e393441482f901b21fdc16d876114f2207c40d86070d1e1a5420b879503a2143c00840af8086015434d86e9161a2bec0578a610c4213dc3de921f105217ac1958177004e2bf445c84f3136a08b2057c6e9161a010c02a80b90dd21a6c57d8efd0d9a016c7a5820901ea0de41fb881f062e181c414869b0dd22bec2bb818d105d016e52b83490cda1bc202ac0af00aa016c284816d14fe28c45218a1d0d361ba41e883231f823e6457d8be5075e0ec40f68b3c82db02bc02a805b0a1205b40be892709c228ea0bec0af00aa016c0b685090b8e1ba45868e4d0d9a02042708a0a82db1424514890f143e2824374871f132220f47e08f4d0aed015605785c7178e10f402a84930cde020620a832302da355202dc05b0cde02bc0408a7f126e28c450e869b0dd20b8c07a87411f320794113843314a638bc4ea8051181e02d413e89ee8103016c33780af0b8e02045148a15082a0c8c00c816d9e322cec0b6408180b602bc7a5817d0cde1ba45868f4b041203d439a8efd0b8e0794113843300a2020405a8269052206340c584150d15062e374869b141a12d460789d904061bcc4138e7e816b02e440f80f5071a0c7c08b860717060a52040c9bf0102089405a417d8d361ba457d8b0d00b6113c0578a091f3205440be87d90fb6191c2ac417d817203d439a86e90d3619bc0f28a21096a303c11389c100a209f44ed817d063e045c0c5862484fb080c37987111cfd089e05c881f03b20e3c30986070d25079605c80f5103e183c2d286c7241a1a5c14a84810c0d054605c85010c0a00144e0405b8172113c0578059015e016c53f8a77126e28c450e869b0dd2372c6d284bb06462bec0328177044e1ef447383330681016e057805b145229bc50a8e4d0c7a369468784bb1bb60c8c3a2405b815e171c34d86e900b63bf457d811b006e1b34509881d064605b2068c0b90436))) (q (q (ReplayFast.packedGroup 6 0xdec1c5901316a21b0420281ad2021062602291e31bca1a2a0a8c43d1b72141c22f85af1b6e06f41cc849302a2140c2fa864117d61e140c94151817236dc6dc8c5f0d8a1c4c39e84ab077a0c1c6f3835108b611840ff8479079619cc1be8704815f01c421e80570a962f1c01b86c5015e07cc28e860902a2124c191861105b105460f983f909162abc28380a90312127c084c5030bea2ffc0ed40af80e2015c245843d178e00dc62f8db90eae37c42d7405780e22f1c01b80af07f6180437a82f5087a1b1402b866f02120206249808105b21a740a841098172207c1bc81e10c0e18e42db81090b8a3fdc33b405787f6180437a82f5087a117c68680b300ae0e6424940b388be10f428383f90b5e02cc59c405787f601ec07e847900a209fc02b83bd1a1239c2057c071178e00dc21e8507015e19bc04b81f30a0617d41fc851d0c123c3c191832916aa124c20c8575093e0c0c17d8dc504e902be21e845f1a1a02bc2498399051102be22f844f087a141c19c822d0bea02bc1fc85af16722d5408740af8dfe02ba115c5a901b1078614882ca815f02e41bc8baf168a1b4a038c22900e101ee05c837906b62c7c2f1842d1ab501c6038807b015e05a20b6c22b014105a607a87db194e05a41e88615146505a634e8442829f1bd451941498dea357a057c07b053601c40b4918d0582113c0a480f50fb60f4c1ea8df5006e031431c86c503c219bc165814f02da106408c8b55015d0b8e05c881f071e179c0ec8317063a1a342448011035a04f420b80d723ed0b2e05c881b082d0a6e01b807b00e205a4227918d0292171c16080c50c720784337829105350b067178d5e853701c403d8081141a12d487742918172207c1bc881b0d2a074436482c90da612f42968ba083c303d40d7d1d70c2a17b20b4c0b9006e1c041c6807101ea01ec0f087db079630bc2e781690c720a2c40f852903f20c3402881ae83c302e418f80370e020e3403880f500f615ac0b487db0796173c0f0828b8dea475a115c7010bca19fa0b4c0b9006e1c041c68249089e01c407a807b0d8a05243ed83cb07aa0f4c0b481e1903e14a4923830d00a207440d7d0c709b105a607a87db1bea1f642f685f70c5a475c6ab84b3045502be0bb846d015d053e16c8a16829303d46fa85cf0fb605e4515869d198e0792093c0b915861dac380898d175e319c582801101aa053a058c80b017101c6038807b024e078439a87db006e06bc33780b101420ac456181690b2e174c1148043029246220b4c169008602e41e5918d07a20f4c51989dd096a12c46fc8dd900ca03240ff88c7066e39fc1be89c283c302c401b812700f61dac395872d1d460a2c05c80370ed61cfc058807b0e563a8c29a872d08ee01c460587030086054c01e8015018e18e406480d3165a17c479d8a32816300dc038876b04521c4c36280b105221cd43ed859700863f640f04291845200dc38986c508ee1cac39685350086054c00a86390fba2cb42cb81e185b2290a058c03700e2049c03d918d035e393c021843901621cd45618fd902d228cc4e189dd09620bac3ef40b1806e01c4093807b035e393c21c80430ed611dc395872d0e7e14d40a980150c721b7c3ee87d9165a0a6c3a083d5146627740588de91ec216ac01641538e7e054c03c9117053617ec00841538e7e054c8858156835f08a424e802f0241065605c8283011a08fc38a80d32199049e03880370ed608a403d873d0e02111408582cb024d04e63b587010595042e380876b0db62c144c68c67202204042fd85dd035e031c00a81390d0e0782038c0b904521c4c03d803700e2065402982910e6a1d24561874b1fee060c085816900f602848c682b10fb61f6431c82e31462294c4f789d514c228741e984b10fbe011477991e305810b8e03d8347089e0b8c40f8b9285c700dc362827305b20ffa085c0b9071e074c06b813d090a08440d6810a830702e43a48ff70e962b0c39a805306f201d41ed87d9028e18e42068211068a060c242429180e201ec01b81950ed61cac39682391d460a2e12986e4832b02e4038807b006e1dac1c6873d0e020c7c02086891fee04a439a874b0fb20654028905d127a002c5744195817218e403d831f089e08a401b85e704e605242c341298ed604a2038c07b006e06548c682290e261b1414580710e6a2b0c3ec816905c6010c1488a5313de27543ef864505d737e46ec869f0fcd0a4631c829105b228344ec89bf0f2a12d42c6855685c700dc11487130d8a089c021862d05b217da038c037032a46343b582290e261b14395872d0e7e14d491582530dca130c0218295087201c416c8a5313de38bc73889d485b30c8c18a429581723fdc1c7833701a6035c3554071941a276403889be852317dc13f8c52851702e41bc82390e6a1d243ec8ff70c720d143618baf0da508e605c837901b611dc29841958ed61c044c68c671b862c1480881010bf6031c23f82ed0649038e27b832b004d036e05c837908ee2b5c2a8921922ae1b4c342823f00220f1401e407b845201ec0ca873501c61f6c3ec823901b6329a11cc07b032a1cd401b80e304721f6c2cb85090dfe3c1c353840681c7038c2d2807b006e0654675861d052a1cd4148828a852b0754561429182f63f645fa419580f600dc1488439032a038c16981f305150a4601b80e300f6) (ReplayFast.packedGroup 6 0x2c3440f803706c20fdc12687d90fb618e40bc83cb090e0b44322840115ae1fdc15c8c95008645dc57d87bd09ee0dd41958030816b02e440d881f03b21a542db86df1fee0c742f3406381960c7c00c881f006e0d8403182a7016a05142d2870d0149054605c8ff7199a491c8638301065d051605c801900c602d401b80cb063e207c1b08e0100a2045c3ed83cb248e0c340e890c7089a1c54180827b0e3a07fc64a86bc816b1cd407280510169018e05c80cb0036006401b8361000a018c29440cb80320c7c1fb801b028a032c71787a6819702e401b83610032032c18f8075103e1c3407281510b6e061c2778ad701860b720a8c019006e0d8407280cb00aa05362ae835c828b02e401b8361063e0fdc40d81450fb218e420b4145903e258407287570e1e02e4065881f19ae0c3403b8ad6814b1f6c1e580a480ab01d402a40cb81720c7c0ec8529052616dc7fb401b8172006440f803706c2006c0658d770a36001430981d900a604b60a280fb0b620c5c247848d1fee10042da8eb48197006c00c80371c9e032c071c9ef06ea2752065c0b903ea086c13480751036207c01b83610fb21f6c31c83cb0d2a029418b831d08e602bc03c92190a5a045412240a58f663a7c243401b8036006401b83610102029402880b5054e02e400c8051022e0c7c40f803706c21f643ed863907961a5418681d10802431c22687f70e2a0c0413d871d03fe32546078d78814b02e4040881f168e1b1c90680e51bc23a2436f4081817219d4294401b863e006440f803706c20fdc12684d50856180c00d8a7f1c5e378a03fc0b9085602bc727807500ee18e42db84b71e7501de03a86a900ab02e427780c3002900e605c881f0c0e1d4200dc019017210ac057831f07ee207c10d87d90fb618e41e58751061a325420087f70fbe35e200cc01b007201dc05c80370a3635dc00280550032144c586807e80ef02e401c801b049202040028e0100ee294c5868a7f146229dc50e8a61099a3694191869b0d9e1ef457d8bf7044a1fb203bc0b9151e0014700810d00ee29bc509881d14ae292412880ab196a15f41a14081806e02944e0836d141101de05c801901162a3c2278037021a00147008b0d00ee369430c8d0d04ca0b3444f817506ee0b841918415056901de01b913314461b4451087f9067632ea01cc01b007201dc53b8a3114fe27bc6d2869b1322188483b80e30f7901de01c801b089e00dc7c78b0d00ee03a432c815106ea1c5c4f3407780723e3c00d8a8f161a01dc3368a6f144e295c5ad88291c9a15da03bc03706c201c403b85350e9233dc3ea407780ee14f429d80b915ae14442a88e6723dd01de0a6835c8073006c01c8a6f14ee289c4918a570dd239340be40398672006c01b803914fe28c4530869b0dd2369457d807713aa1884316907709ee032c7944077817224dc124844f021a00fc1bb8a5311422fdc0c94039803600dc1b0808100e200e40b2812c807314d403b8749007234f20b2c53d0a7602e421580390b321542096c12d029b0fd40c0847e825b02e41a28bd504d9020605c824906722a3c2278037021a00fc1bb8e011142228c4398b0d0cb234346d281c102ea39340c9405793ca0dac509401b817204b404080371aee001402a8043161a006c537807f14ed006e05c812d010200dc6bb800500aa015c586810d0086113c6d28035023a01c40588757003502c605887f6803704240a6801b09e2178c07d8389221505360a680c0825b02040218037025a029615380a502af284c1b689ca814b3694686815106da285448580a482a334346d289cd11fe029604580a4825b02e412480810086171c08680051c022c340968a6f154a29dc5248a13103a1a6c08d8f4b105203bc0998699082a0674112834c825b01c405c804300ae020408680051c0236940968035961a29fc3168a1d1c5e1a6c57d8f990b8a487c01a412d817202040028e0100ae2c340868043089e04743308151025a1d5c2b287f6825b02e400d8109018213c429a85db0bc63fdc096889a82a3053423f835d0b8206045618d3c829b14f448482ae818311fc060835c823b091c6aa85f6821314ec23f8751018306045d640b18cc21592040c081008600dc1b080b101d202e406080710ede14ec12f875108fe060456140e993ca0dd44e540c195ae02bc90c82f71cce0bfc3e0838100e102c605c8081011a03f443d853f189208640fd80550bc6130c48485890e660302040c0b9006e0204700842b015e0c7c1b080b104fe176c2ee84e716b2040c1aa820b04f502c605c842b015e023407e81650432178c26184e70b12034c063815709de01dc49e80b101833254038874e816307ac39b40af817242342a8408181d2007c386842b0bc60414008856d0b3601b404087570b8e01c45378a77029a3bf43f287f6810302e4036831f0f5e162c285855d0a6e13bc08e80c080e318f42e7406d8ede125a02bc06d00b202e201bc229006e01c45e38057091610f42a580af07f61bd417a860102a219bc3628081006e01c45e38057091610f42a580af07f61bd417a860102a236e462f8507037a0fe43048aaf1be6032408480b900e210f424583f9155e2f1c62f83fb0a9600dc3628713016212ac1de83071bce379422d81ff008a0f2c23c837d066d06f605c866f0eae0fec2e38e4f08f201440c483bd0e02)) (q (ReplayFast.packedGroup 6 0x1dac364850b05aa2e0a04cc03700c6001c1b0807b0e02026402886c104fe095c00881cb0efa040204cc01900c6001c05c80371e0e139404e81cb05e602640d681a516e202ce1e58590813b124c1b6847881331b241ca406380c6001a042ca8514a638bc40140638e02018c07d883f0afd018e01b836100c601ee05c82331669018e03188df164a02e406985fb018d018e3808bae803302e401b801906c2001c03d898500c6058c0768231010a014c0b4876b0212132c05181cf01f2071c1ad859f158608fc39f80d2810b02e41b086ff0c3a0bcc041860b0996073c07c84010282034c26f8d3480c701ec01b801906c2001c4c280ed1f8a08c404f837100c501ee00c8007006e0d8400d81631b46247407e8b250329006e1a780b88033001c01b83610036010c814807b081a013c00c803d2052078404281ec807b02e41168209013210b42a884bd007a12e426f85c280f702d400d4043817215243ba84ed181601ec164852b0205006e0038037003640a4021843d01c606d43d14043800e006c814803700862f1c00c81b501660fea021c007003640a401b804301d209bc0388085830608e2021c007003600dc1b081b50562010c3fc80b9205206d402983db028e14c43ba8cf7010a301c61487c7018207b2042c0b9028e33dc2988085028647bc1ce853708fd021605c80d3152a13a429b900907ea1f1a021c0b9006e0d84298840124322c7c11f91ef09d215b429b84a71a92130411c854300860ee42c8401b800e00dc1b0801b010a09fc04e901f0bb5027605c86d324322c7c66a823f020502165d3800680372b2c05c4019877a0dd423c4007806e006400d85090266001c01b808501ee0d9c5048a151216283c874869b013903de50f8a3b14161a6c1918cde810b029c1b3817a800f00dc04280ef000e0d9c5048a151fb2021c39a818a800f02e401b8085152e05ac077817d0c2609244898a3b0dd2001c0ef870d01ee17720bec16b152e05f438583670dc505f605c81df0e1a0cc2042c5c7006e0214077c48b06ce124a042c037010a03bc1b385970bee1f72077c0371fda287c4898a3b1472282c31e87f90cd6198407741339076290a00dc019006e006c09981630462393c7e2817d01da00dc0c0849102fd06064f38371147505fe01b8e1902fe0dc45578fe113b609d47ec9223076905fe70c8a1f1c9a186420c8f4b2446190a0bec5eb1f8904ce05c801b0672006401b8249026611a421e848b06e611e41108e4f07f60fe43258e011c3217fc264869b000504ce00c8037030204cc090817d0dd20ac4201803703320dcc50f8a351c9a10640bf41998562100c4e089c7138639340e0417fa44615da099c0b90302092400d8019021a0884700813301420ac45148a7f1496296451d913d07a2317c72684b10b522d549118aaf133a13dc01882e706560eba099c0a10cde04cc5308a530c4213348d7869b178a2bf4161817e8267028415880071fc2028434d8f4b0236010c20483d11b72076c0f5880d191212d40cc8133076107ae3378aaf0685076e47282b1014229140e0d223155e15da003c0071465060601b80190036393c09086e9006e006400d8e4f030205f20dec6051385060601b8e4f0242171c124866f03022c340de8799000e0dcc7f089c10d3612d42588db908120f44644823b026614cc0cc83b0800f287c34d8aef09623934414823b0aee1a6417c800703ce1fe40cc8498837b048c30784cf22a2176a0c0ce4f0bca10cc2ed812309862654267417d84c2290a090c9cd06e628ea076c48b06e20ef204fc9dd08a22792031c56f1471006e00c801b087a152c031807f8b5e1fe2031c0b9003600dc00c848b06e611e42348e1705fa023414183fb0432112437787a5192d006e00c83190036018c374857280c700642b986ad02420ac434d87430e8202ac08d809f0d9a295c336809c8037006401b801b0e320dcc4e08e431395006e05c80191c2e0bf414180fd0892178c0d5890908fd006601b8361003210f4031847906ea0db41de849301da006c03f80b9063e207c126881b00ea19a40bac96915861ec203fc3fb00fe11e2076c01908d200dc031847906ea0ef4374836d09260c7c21e8bc70a0e0d8400d881f049a03944b087350eae25a4281860501da0fe430481658d36043e0b28665159a043a0b2c69b0ba2134c268810f8f7a1aec38d832b06521dea076c42b0c05006e00c8469006e018c23c8375077a1a6c374836d092610f45e38507089e117c055808b1a1a098c15f88b701da006a031c019087a2f1c234803706c2018c249858106d60ef408780810c120b7a087c10d087a141c22f808b0ff2197433180ee80c702d405c8339003211a403183fb0dde043421e81ef011a0a0c43d821908022fec3fb85030eae0422052c0b907f60ce423486ef021a10f41b781ee80c702e400280b5017211a434d803f1f1e001419c843d0a0e113c22f836f0116006e1fc85af021e2ce200cc0b900c6006c00c881f006e0d840528d770a3600140ec8053028b032c567848d1fee10042da8d1a819702e418e86df05c6351c20b40a580c6006c00c803706c202d407180cb022a02e440d881f04d20fdc05240cb806e018c1b08019016a038c00d84030196045605c80b500ea207c18b831d0dbe01e421d81f908f60044296826d022a030c10840cb9f1e) (ReplayFast.packedGroup 6 0xbc470b846900af16bc3fc8411007500d6003803500ae03a408e80f71c5e052452940f7800e047407a800501ee053c70081270fb60f641eb82b10b9e19140bb86f5141a29145268cb516aa195207bc007023a03d412480f702da37d42e780bb8c8a1f6c0bc86a105a2446c25a84af0b7602ec15e8a0d04861ef2093c7010d5d03de003811d049203da08ec0b91826056436f810384da114c29a877681d302e401a8393009a1c3430e85a52356148c36f8bb906b9015e05c8007006a092411080e900ae0bc407bc0f50fb6173c0bc8c95243e1af457d87df05a200945268a4b03d232a202bc0b9182605643ad8298806b0924002810d00ae03dc84281031c5e290c53b8a530dea1614232804107b200d2081c0d502060a2c2e7410381ea001c1d287db0136173c1ec83d7232a17b41b3840f098a1a7477f8cc700490356003801700c702e40ac80d4802f001c0ac8017078e10841e1840108961fdc23f81ad0eae018a07bc0570167029405940e981720e4c37383651c0102ce07a81af0b9d02960038159126a005c04c4057800e001408684f500ae029449b862d143a290c2eb8a77026618346448ee10fba173c3a083b503ee0f2c0ac885f11860ecc1e1861b1e1a10040db85a90b5a3a92052c0b900ae1c341c9804d2356001400380a5015a038c3608e2d055202cc47640e38162173a056c0b9000e056406a800702b202b41e384210786112c23f81ad0e52018e29e872700c61eda052c057000a092405280f50b9e20943238645232a17b451c88e506ce103c26280251dfd029605c800702b2029406ac2a5116a3b0c3a48730814b02e40038159000a015c1c9801708420f0c22581a708fe06b429e830a80af385c18c80a90a8e029405880570b9d02c6374855280af001c0ac8057015b02e40038ec3000e056432f40a5800a043458680a514c218b4310860d24461d0c7868c0d009607dc05b8fc2814b2c3400b8099073e173c64a85ed0c8a154c2c98afb1566193a04cc00702b2015e1e18437005b0e9c00840178172001c1e58ec30fba16443a486390781002e25a82230d3638d46a78f99098e00b2002c0b9000e0e3c1f0800b00ae0ef424f800500a60bd404c80ad01720fec00383e108be006428180f317d607fc19b80c91be617142d585ad0c7e00b2002c0b9000e005c21e844f074a001419c8d03036a20c41fc85af08d2386461387f50ff2066c3b284fc80af02e4003800b071e0f8402b8053231a0294056c1d9103e179c8c08489084e16c406540a5889e001c1d28019013703d42e785911bea475c0bc91930d3a2bec5fb8558813302e400383e1210a02840ec881f02de460407d85b080af02e4003800b071e0f84227800508463de40da8f8f007e0f8c6718ac3042231e4095403f961a001c1d280f50b9e32543ed8cc702f20792005c0b9000e0e3c1f0803f0a524214005808500ae141c21e849307f6117c17a86f51a1e00dc281830f1aae2fac079873b0caa07fc0bb83370c7e02b2042c0b9063e0f845908429101e449202bc24900ae0a2c0428e0080af00642c880f50b9e20943238645154a1a8200cc0b90032001a01bc0b900330f841d5400b8172001c01f83e1071e14a4681802904520294816815901ea20942974007845200dc0058019000e015c04c8a9702d603bc02c813902d1026601b8a9702d60164077813102d1016605c870112ba04fc561829680af00dc00c800b02661424003849d0f0e015c01b8a9702d600dc1b08c6301721c045828c6701a601641fe85631a4a0cda02cc70100b21ecc3d5831b024e0f9a02cd19b0b4d015e01b816b19d61e1a005c0b900b2006401b800b1aee001402b81d9103e014c28d83610289015e0058019006e144c02c844f00ae146c04c827306d637b2005c0b900b20064003803706c21c0418f800b103e01fc04d8051022e1ecc3da86c902a215a40e883471d69026e05c81f101ca25847fb8569012b07e4364407f8172207c18f8701007e14a47fb85a31c7e105a005c007006e016400c80b100fe002c0ab863d010b173c3ec87350251002e00c8059000e02c403f831f006e0d841ed80d501ea021400587570d921fdc20080b318e5002e00580950ad2053204ac00b063e001c38087af0ac202c4100835c80f302e40698d970281002e05c800700320164058803706c20f6c06a807b0e023fdc03c850b07ce13bc1fa820f2356025409b8237090a1134005816680f302e47fb831f0f5e169c04d90c705562dc40e983ef00f1035605c831f0e0204a456180d703a62cfc0a09185077501fe21e858100fd02c605c800700b2006401b8361000a0eb406a876b0161035601b801902ae01c404e40b18e0202c406a84df1b85035605c831f0e021a247fb807b1aca268428682670f5e0cdc06a8ac2816302e418f87010d123fdc82e86c12356070c49e801100f2072458c80b109be1cb425f879f0a4502c6290879f08d5018e23380b880b302e400c803706c2018c6bb851b000a014c02c881f03b2184c0964059817200dc00c806300ae02646bb800500a6001c1b0810d0a36144c22786c500b204743318661164e01c405887130ed6042406082810a7a14d416d8011039a03ec09e80d7066a2b0c14a872c81330ef41b5849280c702e4003803706c21c0418f80630132207c0f98051022e031e14287b30f6a)))) (q (q (ReplayFast.packedGroup 6 0x2e2010c3350171001611480048017296453c85a9166e39e43144005800a00d400583bd093e03b421e803105ea0084034861707f618041de8049000a03b41de87f70eae124c1fd8601000e184c02b85db0bba130c27580dd0bde13fc1a58063049e03cc2814057800e167402b8073095901a61fd82f50c02393c024c6091ec2448c034402187f6180421e80050916043422f8db70042185c2498b3916761fdc0cb81711be5008621e80050916117c6db83fb0c02043400383390092008430483f90b5e14e46f98b37020e0962024c0b9067210f408680f68063002c002803501da0ef421e849f0062012430b800501da0ef43fb87570916012424983630b4a1874283810d03aa015c675851d07f23c840348185183606a425782b280d319bc28380070c7203a42818beb040a157a02bc0b909260ef4002848b000e11a42ce883d00c62b0c0ac873f01ba11c2024c4f5000a122c0868007074a0ce406c808d08d2147430483f91fc21a6c59b8b5b04ca09c45ff87bd106a012402b83f90a3a141c0c28c1b016e12bc097884f03d2097202bc4691fc209d444c8889067219bc00383a50c7219241c1817902e6140c2d084631d1e2bac24d40318016001401a80ed087a122c283810d000e0e9422f8db70062185c2498b3916761fdc1448197032233ac31f882d0c76154c4038068806302e4005845f0bfa001401a843d093e122c00380d908d20dbc02b400b806a001400380b3014e463404c803113de290c5298e2f143a357c6448601096203a400585d314fe2b0c3b587b6806300d405380990166001c096918d000a2a5c003863901d203d43ed80a1026219140bc8df5021a04cc16880bb223623940ff82030062032409d81391bf2103c0d440c98c260d742ed80150d4a177425284ed047a450a050c4db0b72355a04cc0b906fa00d4053918d0166001c72780a1013238bc31082c1072e16f204cc0a10562001c04c8639070603d43ed81790c8a02e41e58007074a0b4488d81ff057a0cdc2ac80c91bf229145268b5516b618a207ec09901fa044204cc099000d03f60038639070603d464a87de811b02e41be808d1b4603f400681c4814f02e40598035000a001c0538137092a27bc5218a1d1912009c0ac80e90b6e1b7c7618856804f03d45428d5f05a21a7410282151f32009a09bc00509ea04c467581370277001415881310d8a001c31c80e901ea1f6c09d80eb8dee27744ec89e913c22394075413b82f203d4322813a81d703ac13e413b800a2a5c086813311ca07dc032883911ce012409c840f02521fdc59d89e91bca1d9a09cca17141e2d5455786288267282c0948a3c8263001c0968f8f161a001c1d2863901d203d464a82d1198e1f6c35e86bb15f6191c2ac81f70d6628540628a1681d303a405c40a7814e001c27a80b3006a001472780d91f1e2c3408889ef148618845308a7f1912012c34d899100ca083457e88bf111a04c40ac83a7053104c64c8869b000e0e9407a8a851abe1af47a282d70406063a088c007022202663ee85cf0796056449a809882230ce40038639070603d43ed81790c8a3e3c07a87db192a2c3400383a50d7a0b4435d8afb1d9612bc2ac81f703d222cc08880bd01c22d5455784c90aee135a070ca5b14b2031608d864e814f02cc30e8035000a03140538937092a27bc5218a1d0bd629846448ceb14fe163c111869b1322130c22c921f0bc215ec0c980dd081620f2053c005152e038467586ff014e04cc09881378fb204d639a82d301e904ce2f58fcc826318e4002817b081e169430e87f70eae1a440ea81b108ba11843eb83050f5e2b0c094814a81c3001c7c780e1025b1f742e783cb0207056421086d5078d038605c863901c203a60ac810281c303d464a8134818b001c0598035000a393c0bd80d9018a24fa06cc0e9017103160038f8f018a1f742e783cb02b20e0c14e83c6818b2c348ae80070c720e0c07a8c9502961f6c08d8fb907ae104c31440b3806a03648c68005093a038405980ef152e035401780c50b22464c095c129232902ce06c80b281c3001408680e081b300d4002810d01b21254070c9ef148608c453b84bb126e18b42eb860d1dc21f7464483b502ee20dc46180e10d72080c1a085bc81d31bfc07440d9800a127401a80d9152e03bc01787db015a1f648ca919302521bdc10b41298d3a1f640bc8007074a37d46ab8cc715f601941068559117e22342078853160215142628761031d03be06a80f5104a1efa06cc0b9000e03643738f8f01d3020c21b8e2281b303bc00380a50b9e164406c86ff0276020a06cc007000a2c3407481291912027c1eb91270aa616a47c080d8813f027c4f0412982c228e2074c0b906fa03a2077c0b906fa001c547822f01d3368c29f8c49239100d60028007006a141c21e80e90cde047428185f501de0fec17a86f50c022fac35d873b0252185c7dc8469024e18243fd8f608253001c08e8e4f05e219a2077c43d00b2077c23484c3059d03a621e80050916141c0868007074a117c07483fb1b6e04a4077861709262ce43fb8b3b032e37e40c885551f5a18fc034882c825302e407483fb0dea10f4086833905e203de0f7836f08d103a622f843d000a122c003810d01d203bc30b84930512343c59c87f7167633ac0cb85a10322056424140e988be00142fe843d0916) (q (ReplayFast.packedGroup 6 0x117c3158db702b2009c234802b08020f0c07480990a6a0552015c7f7163612aa013c017087a001423c800f0916117c302862b169636dc1b98507000e1a6c055803b04ca098c13a85c7111e22dc01383bd043a0f9430f8d8b02ee22ec4aa40278916092401686171065003e00c806300ca207c33780170bea140c00284790c0a141c003805d004e00ac249809d077a3e645f58205001e07cc02383fb05ea03cc31c80451f2a080c2de83411181003e00284790c0a141c1fc8609042a096c2af8173019e003a032c0170032140c5f5845f00c610f400284790c0a141c003802709260a24687830f0caa230401483bd040a05dc31f81bb019e3cec30d40298e0203fa013c007011a00a40134063889e005c21e84690032140c2d08065103e018c227801708d20064281843d0b4201940028ccb0b3a086402b831f04f607fc0798aed0e6a0392032c0170d3610f42838007074a117c08d8ccb19ca3ee404786630679018e003808d004e108c0a5404b880203b430b40178452005a017c05d041100ae003808d000a1c040a48057063e142c3f08f89012204cc3ba8562804f0014003902d2402035c061922b014d009600381470cae053a00bc01701ea001401284390fb6173c0bc8df50096001c1d28063005e19bc322802b07ae064c0bb88c3110e22e401382c1000a01940358d5705ae15143af87f4804f01bc00b80f5000a009421c8df50b9e1f6c017864502f2001c1d2804b00c600ac1eb817702c6013c04d89ef14c22a146af8621004e184477f84a903d221442e180bd0a99026e07a87db0b9e19140bc8df5004a13d43ed83d702ee22e40c988b1000a013c00383cb0d8a0b4404d869d1aae04a425484af0272170c29384e30621026e00289cf13d2296c1158b5508220c1c3fb84610a2e3792037c01701ea001401284391bea173c3ed802f0cde19140bc8007074a012c031802b07ae05dc4438193118618e40f9835d0a4a01ae0028007074a446c032869d0e422b9c0f38bca80cb273c4f480f1149900be025800500c6058c00b80f5004a10e43ed85cf02f237d400383a50bda18b40178eff0d3a355c1098129040a080c6638559032605dc42f88b900ca449c557858308da2cdc16b871a80cb465400284390b8e01ac8eb8aa5008a36dc0924063802e00942e78639000e0106380835d0d4a45f43648c670e0d00be0bc80f51bea17b43168eff0d3a0af466382e8805727740158a3c802f010401280070ed644dc0258063095a127401787d90c5a029400b404180960094020873d000e047406a404b800a0064025804f004a03d43ed85cf02f218e46fa844f000e0e9403286a50c8a156415e82092235011e0038005008e005463f89010e0e178c276809300220a7c0a040658032012c002802501ea1f6c2e7844f000e0e9404d85ed0c5a09bc6bb812a8097009407a87db0b9e05e46fa8007011a113c1d2870100ae01ec3228559055a3a540af81e30d921b6c7af86dd09d21c540a0404781ae010a01fc15f0dfe3cfc599823d09be078a015c2050ab10096114802b192a03d40128005008e012c0b1803f0fb21f6c1eb8179161a02dc03289ef14fe27543d38a850c4229843228f450b762bf40c9806f04e9019605b802500ca03f40984065805603d43ec85ed17d6019205bc02b01ea1f6464a8cc7016e019431640b7805603d400287d90c7232540ee87df149a35e43264065961a03d43ed803f07ae1f6464a85ed018a154a025c02b089e00fa023c00504ee10cc2018ae103b900ae003815900ca0064012800502c62c340238403009627bc53f89d514ee290c530862d20ee3ca4644869b0cb63c0c2518f0f095e02dc0154069800a0632023c00702b2011c032c4ad0142215a023c019004a001458685c704ee012c4f78a7f13aa29dc521862d1dc21a6c61581bf0946322415d86811ec215c4023404b814a03ba012c22902c2325407a81570492001402580690fb62c342e78179007e19141eb8065117e059c07086bb095e1af4267852703ce00920b3c62102d103860b080f5000a012c03484030fb60924586803f07ae173c3228c9501c2092c557800a8097058464a80f502ae0924002816b0fb22c343ed816702f20b440258afb02d31af43e687bc80d3058407a8005000e01240068c2d00221f6c1e585cf0c720d7400a85370186078c03480a682c3055c002816108062c34003811d00c605a400b8a770f46188453f89d514c2290c3168a1d037e0dfc30f84f51dc2012c1894169800e04740524167800a06f430289d5049627320b0c00702ae09240028159023a018c13b8b0d005a05ac00b8a7f13aa290c3168a77143a3b8434d921f19121f740df81f7041a0f2c1d988930786210c2008832805b012400689350059055e2278019007d051e21282a3028102e60a380b8829f0c9c05c414d8c0e02e20a5c30d0171045e08b80b8829316cc05c4145a43202e20a1c81b0171050679680b8827f179c05c413b8b9202e209bc2210171034e06980b8826713bc05c412f838e02e2096d1ab0171044692380b8820f2d4405c40f79fee02e2076d013017103a676180b881af0de405c40c987e602e205dc0d7017102ce55580b8814f0cdc05c40a187d202e204cc3eb017102361f080b880e70fc405c4069841602e202bc38d017101261bd80b8806b0df405c4031871e) (ReplayFast.packedGroup 6 0x4a00fc00100060f3400583bf11c6009c20e40179fb20012009c001077e238c2208001000a001c41586ed0d36018490f83531f02264432381930026199c332827480070004471882b0d36005c1d080030e4a0d4a001c0010016000c00b801f005200b41ae801512124642014c001005a077200bc0010016000c1df88e3002e009c000802d00921d441ae80150a7a1a140148011046a0d6a014c04903560f742fd40138002004a013c001000a007c00583bf11c6005c0918fd9165a1cd433e40038002007c030800b077e238c415869b004e0d4c2d48455000216a40868249067204dc1c386eb099a17a470c8db90cce1a6c00185d4804f000400f800b0c26009c014802d8c721102014c61307d9009e2d2870d03be013429184a117722ea41ae401f8002002c1df88e30012005e000870900c1002e000882b00c2002c00b802b075200641d0801f07360f3200fc001005606841d4808d103e20ac18f81110f42052c0eb8093003e0d4c6b883870e1a03945cc87e106ba16dc099401f800200144158723070e10bc37589b4803300ac046881f01ae0b1200bc001001620ac34d806111c6005c1d0801d00320f3421a800110561bb400f8c8f0751007e0008415044e1f4c13c40198002005c415869b004e000400f8623002e002c415869b0032207c4b0920d0b6e054200fc001002e002c415869b003e009e02f8352803f207c02b814d01020d7401c80150a7a0f3a00bc0070002238c005882b0d36018405a80170752188c0d0801f079a1bb40138353080616a408740278002086c3b6401f800e000405a88e3003e0d4c20185a91ae205941c386e701ca009c02a855d00522604342826c8053207c06b831f049a02d403b8010804f03944b0881f01ae0c7c12680b5028601d42db818700ce04cc57281111eb22ea43438518803f000434d821b003319ec1c3401781ae02d40a18075103e053456180d103f205d418f81148017000400283c9001618f401b800f8b9e0012005c00110560184471800b074200041e484151a1a022c3fb876504ca001425d8005000e20a472681768017001400380010792113c030863d001600361a4800c80170004002800b079218f42e780d7001e02bc56b8771028a399c17b83810f81002e000882b00160e1c5de8623002e068c1a94017885602bc007c76f0211002e0008007000a0f2431e844f00c209ac005800d88ae0b1a005c005003e10ac057859b00da173a003c001160500161c880018452003400580070002003c24f86f507f602a4249804b087a122c00284790dce07cc21c83f90c12039c3fb80171919003600380010016003c24f86f507f602a40258249087a001423c848b06e618ac313845f1e0e140c31982ef0745001e003800102260234005800f074a127c10f801903e200a4144400b84520034007918d0002125400580f5005a20942e780270c7207cc15880eb0002003c37380070d4a020a016c00d001e0014000800b01ea46340278007104a00bc013c00f0dee2792005c00d001e12548c680011e0e002c02386f7013d00361148001000e0034012c5cf0c720102011caaf08d9003600680010e7a02b2006c00d00330c7c00786e700ae00140288285025a00043c9807b000e023400c8e95055201f40f181410d924534896400d800e0004179898d012600440af80b280170094000c229001e1ba40228027005a008c01d800f001a011c2e786391c0200140ee80cd0b522d6c000800b1475011e0158006801b0114013800f0162173c3ec800d019a1ad460d4045801e1ba4034400d805a003c0138f8f1c0202c424e87d90e6a02b400786e7000e01240068c2d12d211bc008402d801e38047c78007005a081c042402d801e3e3c18f8007011a38043738019005a207c667814b0eae10043fb803b81be003a016c00f01c6009e00786e908d1008e00780050dd2048200bc75704322f7a007c229002e009c2818beb0a0e011c1de8205001e00b40bb400f80c600ec0118017087a003c24580270a060bbc23682650fea1fdc33285790c2e0fe42ef83fa805b0014023804f002e0ef401d8023004e17d423c800f09160dcc30283df0372033c022811f07f6037437f81f30b4a0fe4304802d1e42448c18282550802185c25486bd0b861cd4897835e80c7005c02383bd007619bc011800508f2003c2458373087a18142098aaf0fee1fe41fc818903e60fea023c023002e10f4007848b000a11e4013850305de2fac2fa83730c0a141c00383a50492012c59d87f90f0a011c132888f02ee06e441940478a0e06cc0ce902b0519008e00b843d001e122c013850305de17d400383a508d218dc2d08bfb023633947dc8bd90862067c4448023040a0b9424d4023802e003c24580270bea10f4234811b0a060bbc6728fb9033e022444286370862225c5ec8bfb0b42008a01dc017087a003c245800508f2009c28182ef17d617d41b986050a0e117c315803b1b6e0c3c1ab8047077a099413a88c102ee0cfc32883de808f001423c848b06e610f4283824900961fdc3fc8761070900ee00b80270a0617d4007848b000a11e41b9862b06ae10f422f830f1b6e001c1d284690b4202ac8b48bd90112098c15f849b111a22dc10e828e805b06e478f8462804f001c013802b895a02840814027800e1c4c00b800508f2003c2458373087a))) (q (q (ReplayFast.packedGroup 5 0x106c007876b0056238c00e828715221cb200ec00500020efc47183d1003a0eba007c001000a0efc1d4800f0c8a191c4728007004d0066000801300320024006801f00161dfc1e6401f800600d4114876b0e7a00ac08480530996028c07c81cf025e167c1ad8ac3047e1cfc0694019800a00040098229001200341df80610006016409a8019003e0ea40078001000a0d4c11486450c8e00040038005077e008c4728176804f05dc011c001077e01840118652803f000400283bf00563f6447140198002000c37f861d006a0364305808311c6073c03c8c5f09be33b2009c001001200340018ceb1c9e049c3098387085e0f342ed85dd0df213b427580fb107e17bc19686d700260ea43118d568027000c36482290056442c1508445017d0026002800100120036000822900c2004c006801906a6007c13c802700a200a41e6802d00561dfa016c00107420da48a488e28053207c001870100ae0c7c08b812d0f661b7c04a40278002007c00c83530b5200340098003012e111c013804f0412017422a4027801a000c04b801f003207c44b080e500e61b2455f81f8803f00640068003006201fc90a8053019604fc02d80f680330004006800303e60e1c00f83cd002610bc00c80218752188c2e540198002007c1e68003003210e40f983870ed6030429d853d0a6a03dc01080150dbe0c743a5803302764254008868302021772010c00104f224042f184c30df9007e00181f30032014440f870100ae0c7c08b80c68033207c01881d90c26468c34985a30dbe03dc18e8ace801b000400283c90c7a0034217801f003245041a9401980020014006801f04fe09e41e4822900260e840308019079a0da46e583a9006e314c471401f800200141e4800d085e007c7d48352803f00140008031001a0f24001801900a6372c1d4876b003e1b948188021004e02e40e985d90279009e001876b15862eb4396853524560a52010c0030ed602ec01080d3175a07f429a8294803f000c3b580310026094c399872d0a6a2b0c3a580f701763f8c0534019800a00041e4800d0006056c412400d8002004c1d0800d04f20adc002800100060f2431e8f070b9d00360008007000a000c1e4863d0452113c0308ceb0019004e000800301ae004c40f801900ea010c0a180b52052103408a83cd009e09340ba803d0efd004e000800500060f240098dcb07520e2406d4013800a00041e480d7000640a46e583a904722b0c21f80bb0192029a005c00300922612001c229000a0004005800310561a6c030802b0025002e0008005001600261df83c9001201c2009c3a90c46068432640038002007c00183cd0016) (ReplayFast.packedGroup 3 0xc3188005800a001c4728c89023205da001c001000a001c200822900c200341df80030016004c00b88e30c460ea447287db023214541e5856d08ea0f0c317922b007e09040084017810e0012009c001001a0efc0098008802b00040018009001a0efc0f98387002a0f340098020802b0004002800d002a002400183bf0032188c00b802511c5006611480030056111408540158002002400181f3070e08a400683bf00260ea431183590002000c08380ed003604140ae841e80270004002802b11c60f447ec800500061dac06085350a761cd439681531eaa0052007c001000a0024114800d077e000c00983530032)) (q (ReplayFast.packedGroup 1 0x3c13c8003074200340b58229077e0184004914911c600ac1d480230009000e000800b079a004c3bf80010452018400683bf002a0d4c55780130752) (ReplayFast.packedGroup 0 0x801506a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2455857 : (runProg 6 (evenMask 217) (s2455857,get4 s2455857 0) p2455857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h42 h45 h50 h58 h59 h61 h64 h106 h111 h120 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u114 := (R u50 Z2541 50)
  have u56 := (R u120 Z2859 120)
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
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2455857 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3261 u111 111) u125 125),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z846,(R Z4058 u26 26),Z846,Z846⟩,Z1534,(R u42 Z2237 42)⟩,⟨⟨(R u7 Z292 7),Z3500,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1001,Z4159,Z1001,Z1001⟩,Z1630,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z513,Z3904,Z513,Z513⟩,(R u71 Z1156 71),(R Z1824 u164 164),(R u120 Z2680 120)⟩,⟨⟨(R u70 Z668 70),Z3980,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1406,(R u71 Z1991 71),Z2845⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3313,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z905,Z4078,Z905,Z905⟩,Z1558,Z2269⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3582,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1043,(R u65 Z1670 65),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R Z551 u140 140),(R Z3922 u45 45),(R Z551 u140 140),(R Z551 u140 140)⟩,Z1210,Z1850,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R Z709 u143 143),(R Z3998 u45 45),(R Z709 u143 143),(R Z709 u143 143)⟩,Z1426,(R u120 Z2049 120),(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3375,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z942,Z4100,Z942,Z942⟩,Z1579,Z2343⟩,⟨⟨(R u65 Z396 65),Z3689,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1077 6),(R (R Z1745 u106 106) u114 114),(R (R (R u50 Z2566 50) u58 58) u178 178)⟩,⟨⟨Z576,Z3942,Z576,Z576⟩,Z1336,(R Z1901 u69 69),(R u50 Z2770 50)⟩,⟨⟨Z760,Z4018,Z760,Z760⟩,(R (R Z1476 u89 89) u125 125),(R (R (R u42 Z2141 42) u58 58) u170 170),(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3425,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z977 u148 148),Z4131,(R Z977 u148 148),(R Z977 u148 148)⟩,(R (R Z1612 u64 64) u160 160),Z2390⟩,⟨⟨Z478,Z3820,Z478,Z478⟩,(R u7 Z1118 7),Z1777,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z625,Z3960,Z625,Z625⟩,Z1375,(R u70 Z1946 70),Z2821⟩,⟨⟨Z791,Z4038,Z791,Z791⟩,Z1508,(R (R Z2221 u111 111) u123 123),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3294,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z872,Z4063,Z872,Z872⟩,Z1538,Z2241⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3519,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1013,Z4166,Z1013,Z1013⟩,Z1636,Z2475⟩,⟨⟨Z522,(R Z3908 u26 26),Z522,Z522⟩,Z1174,Z1830,(R u120 Z2690 120)⟩,⟨⟨(R u70 Z677 70),(R Z3984 u26 26),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1410,(R u71 Z2003 71),Z2850⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3320,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z919,Z4084,Z919,Z919⟩,Z1564,Z2274⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3610,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1053 u69 69),Z1693,(R u57 Z2505 57)⟩,⟨⟨Z555,Z3928,Z555,Z555⟩,(R u57 Z1234 57),(R (R Z1876 u5 5) u45 45),Z2742⟩,⟨⟨(R u71 Z723 71),Z4004,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1433,(R u57 (R u42 Z2067 42) 57),(R u120 Z2904 120)⟩⟩,⟨⟨⟨Z163,Z3382,Z163,Z163⟩,⟨Z951,Z4105,Z951,Z951⟩,Z1584,(R Z2353 u45 45)⟩,⟨⟨Z421,Z3743,Z421,Z421⟩,(R u70 Z1091 70),Z1751,Z2613⟩,⟨⟨Z580,Z3946,Z580,Z580⟩,(R (R Z1346 u59 59) u155 155),(R u6 Z1915 6),(R u120 Z2782 120)⟩,⟨⟨Z768,(R Z4023 u45 45),Z768,Z768⟩,(R (R Z1480 u89 89) u125 125),Z2181,(R u122 Z3089 122)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3446,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z981,(R Z4137 u45 45),Z981,Z981⟩,Z1616,(R Z2404 u45 45)⟩,⟨⟨Z490,Z3854,Z490,Z490⟩,(R u7 Z1127 7),Z1784,(R u50 Z2649 50)⟩,⟨⟨Z633,Z3964,Z633,Z633⟩,Z1383,(R u70 Z1951 70),(R Z2830 u56 56)⟩,⟨⟨(R u1 Z800 1),Z4043,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1512,(R u42 Z2225 42),(R u122 Z3201 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3300,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z894 u114 114),(R Z4068 u45 45),(R Z894 u114 114),(R Z894 u114 114)⟩,Z1543,Z2255⟩,⟨⟨(R u71 Z308 71),Z3546,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1027 u5 5),Z1640,(R Z2483 u111 111)⟩,⟨⟨Z529,Z3912,Z529,Z529⟩,(R u120 Z1193 120),Z1834,(R Z2697 u114 114)⟩,⟨⟨(R u7 Z691 7),Z3988,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1414,Z2022,(R u120 Z2891 120)⟩⟩,⟨⟨⟨Z88,Z3327,Z88,Z88⟩,⟨Z926,Z4089,Z926,Z926⟩,Z1569,(R (R Z2324 u105 105) u111 111)⟩,⟨⟨Z368,Z3644,Z368,Z368⟩,(R u6 Z1063 6),(R u42 Z1704 42),(R u50 Z2548 50)⟩,⟨⟨Z559,Z3934,Z559,Z559⟩,(R u122 Z1310 122),Z1883,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z739,Z4010,Z739,Z739⟩,(R (R Z1451 u61 61) u157 157),(R u57 Z2080 57),(R u120 Z2909 120)⟩⟩,⟨⟨⟨Z189,Z3388,Z189,Z189⟩,⟨Z957,Z4111,Z957,Z957⟩,Z1590,Z2363⟩,⟨⟨(R Z442 u26 26),Z3753,(R Z442 u26 26),(R Z442 u26 26)⟩,(R u70 Z1099 70),Z1760,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z609,Z3950,Z609,Z609⟩,Z1354,(R u6 Z1923 6),(R u120 Z2793 120)⟩,⟨⟨Z775,Z4029,Z775,Z775⟩,Z1485,(R (R Z2191 u59 59) u171 171),(R u122 Z3094 122)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3472,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z990,Z4142,Z990,Z990⟩,Z1620,Z2437⟩,⟨⟨Z500,Z3896,Z500,Z500⟩,(R u71 Z1142 71),Z1795,Z2656⟩,⟨⟨(R u6 Z647 6),Z3970,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1393,(R u7 Z1967 7),(R u120 Z2836 120)⟩,⟨⟨(R u1 Z809 1),(R Z4048 u26 26),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1518,Z2229,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3306,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z4074,Z898,Z898⟩,Z1550,Z2259⟩,⟨⟨(R u71 Z312 71),Z3557,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1035,(R u1 Z1650 1),Z2487⟩,⟨⟨Z540,Z3916,Z540,Z540⟩,Z1200,Z1846,Z2713⟩,⟨⟨(R u7 Z701 7),Z3992,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1419,(R u120 Z2040 120),(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3353,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z933,Z4094,Z933,Z933⟩,Z1573,Z2329⟩,⟨⟨(R u1 Z377 1),Z3661,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1071 6),Z1720,(R u50 Z2560 50)⟩,⟨⟨Z566,Z3938,Z566,Z566⟩,Z1322,Z1890,(R u50 Z2759 50)⟩,⟨⟨Z751,Z4014,Z751,Z751⟩,Z1456,(R u42 Z2128 42),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3415,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z970,Z4126,Z970,Z970⟩,(R Z1608 u160 160),(R Z2381 u106 106)⟩,⟨⟨(R Z469 u106 106),Z3810,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1105,Z1772,Z2639⟩,⟨⟨Z616,Z3954,Z616,Z616⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1938 70),Z2817⟩,⟨⟨Z784,Z4033,Z784,Z784⟩,Z1497,Z2205,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3489,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z995,Z4153,Z995,Z995⟩,Z1625,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z506,Z3900,Z506,Z506⟩,(R u71 Z1150 71),Z1812,(R u50 Z2663 50)⟩,⟨⟨(R u6 Z653 6),Z3976,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1402,(R u7 Z1976 7),(R u120 Z2840 120)⟩,⟨⟨(R u65 Z824 65),(R Z4053 u26 26),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1523,Z2233,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3262 u111 111) u123 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u50 Z849 50),(R Z4060 u26 26),(R u50 Z849 50),(R u50 Z849 50)⟩,Z1535,(R u42 Z2238 42)⟩,⟨⟨(R u7 Z294 7),Z3501,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1002,Z4160,Z1002,Z1002⟩,Z1631,Z2472⟩,⟨⟨Z516,Z3905,Z516,Z516⟩,Z1158,(R Z1825 u164 164),Z2681⟩,⟨⟨(R u70 Z670 70),Z3981,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1407,(R u71 Z1994 71),Z2846⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3317,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z907,Z4080,Z907,Z907⟩,Z1561,(R Z2270 u106 106)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3586,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1045,(R u65 Z1673 65),(R u57 Z2499 57)⟩,⟨⟨(R Z552 u140 140),Z3923,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u57 Z1229 57),Z1851,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u71 Z714 71),Z3999,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1427,(R u120 Z2051 120),(R u120 Z2901 120)⟩⟩,⟨⟨⟨Z141,Z3376,Z141,Z141⟩,⟨Z945,Z4101,Z945,Z945⟩,Z1581,Z2345⟩,⟨⟨(R u65 Z399 65),Z3690,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1079 u150 150),Z1746,(R (R (R u50 Z2567 50) u58 58) u178 178)⟩,⟨⟨Z577,Z3943,Z577,Z577⟩,Z1339,Z1905,(R u50 Z2771 50)⟩,⟨⟨Z761,Z4019,Z761,Z761⟩,(R (R Z1477 u89 89) u125 125),(R (R (R u42 Z2142 42) u58 58) u170 170),(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3427,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z978,(R Z4132 u45 45),Z978,Z978⟩,(R (R Z1613 u64 64) u160 160),Z2392⟩,⟨⟨Z480,Z3823,Z480,Z480⟩,(R u7 Z1120 7),Z1778,(R Z2645 u123 123)⟩,⟨⟨(R Z627 u69 69),(R Z3961 u45 45),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1380,(R u70 Z1947 70),Z2823⟩,⟨⟨Z792,(R Z4039 u45 45),Z792,Z792⟩,Z1509,(R (R (R Z2222 u105 105) u111 111) u123 123),(R u122 Z3195 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z3295 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,Z4064,Z873,Z873⟩,Z1539,Z2242⟩,⟨⟨(R u71 Z301 71),Z3522,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1019,Z4167,Z1019,Z1019⟩,Z1637,Z2476⟩,⟨⟨Z526,Z3909,Z526,Z526⟩,(R Z1186 u56 56),Z1831,(R u120 Z2691 120)⟩,⟨⟨(R u70 Z679 70),Z3985,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1411,(R Z2005 u111 111),Z2858⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3321,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z921,Z4085,Z921,Z921⟩,Z1565,(R Z2275 u106 106)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3611,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1056 u69 69),(R u50 Z1696 50),(R u57 Z2506 57)⟩,⟨⟨Z556,Z3929,Z556,Z556⟩,(R u57 Z1235 57),Z1879,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z726 71),Z4005,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1439,(R u57 (R u42 Z2072 42) 57),(R u120 Z2906 120)⟩⟩,⟨⟨⟨Z164,Z3384,Z164,Z164⟩,⟨Z952,Z4107,Z952,Z952⟩,Z1585,Z2357⟩,⟨⟨(R u42 Z425 42),Z3746,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u70 Z1093 70),Z1752,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R (R Z602 u5 5) u45 45),(R Z3947 u26 26),(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R (R Z1347 u59 59) u155 155),(R u6 Z1918 6),(R u120 Z2783 120)⟩,⟨⟨Z769,Z4024,Z769,Z769⟩,Z1481,Z2183,(R u122 Z3090 122)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3469,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z982,(R Z4138 u45 45),Z982,Z982⟩,Z1617,(R Z2406 u45 45)⟩,⟨⟨Z493,Z3866,Z493,Z493⟩,(R u7 Z1129 7),Z1786,(R u50 Z2650 50)⟩,⟨⟨(R u6 Z635 6),Z3967,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1384,Z1952,(R u120 Z2833 120)⟩,⟨⟨(R u1 Z802 1),Z4045,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1513,(R u42 Z2226 42),(R u122 Z3202 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z3301 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z895 u114 114),Z4069,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1544,Z2256⟩,⟨⟨(R u71 Z309 71),Z3550,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1028 u5 5),(R u1 Z1644 1),(R Z2484 u111 111)⟩,⟨⟨Z530,Z3913,Z530,Z530⟩,Z1194,Z1837,Z2700⟩,⟨⟨(R u7 Z694 7),Z3989,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1415,(R Z2034 u56 56),(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3328,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z928,Z4090,Z928,Z928⟩,Z1570,(R (R (R Z2325 u105 105) u111 111) u125 125)⟩,⟨⟨(R u1 Z370 1),Z3645,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1065 6),(R u50 Z1705 50),(R u50 Z2551 50)⟩,⟨⟨Z560,Z3935,Z560,Z560⟩,Z1312,Z1884,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z745,Z4011,Z745,Z745⟩,(R (R Z1452 u61 61) u157 157),(R u42 Z2122 42),(R u120 Z2910 120)⟩⟩,⟨⟨⟨Z190,Z3390,Z190,Z190⟩,⟨Z958,Z4112,Z958,Z958⟩,Z1595,Z2365⟩,⟨⟨Z450,Z3754,Z450,Z450⟩,(R u70 Z1100 70),Z1763,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z610,Z3951,Z610,Z610⟩,Z1356,(R u6 Z1924 6),(R u120 Z2794 120)⟩,⟨⟨Z777,Z4030,Z777,Z777⟩,Z1490,(R (R Z2193 u59 59) u171 171),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3473,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z992,Z4144,Z992,Z992⟩,Z1621,Z2439⟩,⟨⟨Z501,Z3897,Z501,Z501⟩,(R u71 Z1144 71),Z1798,Z2657⟩,⟨⟨(R u6 Z648 6),Z3973,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1394,(R u7 Z1968 7),(R u120 Z2837 120)⟩,⟨⟨(R u1 Z811 1),(R Z4049 u26 26),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1519,Z2230,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u120 Z3307 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z900,Z4075,Z900,Z900⟩,Z1552,Z2266⟩,⟨⟨(R u71 Z313 71),Z3559,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1037,(R u1 Z1653 1),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z541,Z3919,Z541,Z541⟩,(R u120 Z1202 120),Z1847,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u7 Z703 7),Z3995,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1420,(R u120 Z2043 120),(R u120 Z2897 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3359,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,Z4096,Z935,Z935⟩,Z1575,(R u42 Z2340 42)⟩,⟨⟨(R u1 Z379 1),Z3663,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1073 6),(R Z1742 u114 114),(R (R (R u50 Z2562 50) u58 58) u178 178)⟩,⟨⟨Z569,Z3939,Z569,Z569⟩,Z1328,Z1892,(R u50 Z2760 50)⟩,⟨⟨Z752,Z4015,Z752,Z752⟩,Z1457,(R u42 Z2135 42),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3417,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z973 u148 148),Z4127,(R Z973 u148 148),(R Z973 u148 148)⟩,(R (R Z1609 u64 64) u160 160),Z2387⟩,⟨⟨(R Z472 u106 106),Z3811,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1110,Z1773,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z618,Z3955,Z618,Z618⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1940 70),Z2818⟩,⟨⟨Z786,Z4034,Z786,Z786⟩,(R Z1502 u26 26),(R (R (R Z2217 u105 105) u111 111) u123 123),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3491,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z998,Z4155,Z998,Z998⟩,Z1627,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z507,Z3901,Z507,Z507⟩,(R u71 Z1152 71),(R Z1820 u164 164),Z2667⟩,⟨⟨(R u70 Z661 70),Z3977,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1403,(R u7 Z1977 7),(R u120 Z2841 120)⟩,⟨⟨(R u65 Z830 65),(R (R Z4054 u26 26) u45 45),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1528,(R u42 Z2234 42),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3263 u111 111) u123 123) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u50 Z858 50),(R Z4061 u26 26),(R u50 Z858 50),(R u50 Z858 50)⟩,Z1536,(R u42 Z2239 42)⟩,⟨⟨(R u7 Z295 7),Z3505,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1003,Z4161,Z1003,Z1003⟩,Z1634,Z2473⟩,⟨⟨Z519,Z3906,Z519,Z519⟩,Z1163,Z1827,Z2682⟩,⟨⟨(R u70 Z673 70),Z3982,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1408,(R u71 Z1997 71),Z2847⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3318,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z913,(R Z4081 u45 45),Z913,Z913⟩,Z1562,(R Z2272 u106 106)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3598,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1048,(R u65 Z1679 65),(R u57 Z2502 57)⟩,⟨⟨(R Z553 u140 140),Z3924,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u57 Z1231 57),Z1852,Z2729⟩,⟨⟨(R u71 Z717 71),Z4000,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1428,(R u120 Z2054 120),(R u120 Z2902 120)⟩⟩,⟨⟨⟨Z161,Z3378,Z161,Z161⟩,⟨Z947,Z4103,Z947,Z947⟩,Z1582,(R u42 Z2346 42)⟩,⟨⟨(R u65 Z405 65),Z3691,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1086 70),Z1748,Z2594⟩,⟨⟨Z578,Z3944,Z578,Z578⟩,(R (R Z1344 u59 59) u155 155),(R u6 Z1912 6),(R Z2777 u56 56)⟩,⟨⟨Z763,Z4020,Z763,Z763⟩,(R Z1478 u125 125),(R (R (R u42 Z2143 42) u58 58) u170 170),(R u122 (R (R Z2998 u106 106) u114 114) 122)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3441,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z979,(R Z4134 u45 45),Z979,Z979⟩,Z1614,Z2399⟩,⟨⟨Z481,Z3824,Z481,Z481⟩,(R u7 Z1122 7),Z1780,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z628 u69 69),(R Z3962 u45 45),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1381,(R u70 Z1949 70),Z2824⟩,⟨⟨(R u1 Z795 1),Z4040,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1510,Z2223,(R u122 Z3196 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z3298 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z876,Z4065,Z876,Z876⟩,Z1540,Z2243⟩,⟨⟨(R u71 Z302 71),Z3524,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1022,Z1638,Z2479⟩,⟨⟨Z527,Z3910,Z527,Z527⟩,(R Z1187 u56 56),Z1832,(R u120 Z2692 120)⟩,⟨⟨Z686,Z3986,Z686,Z686⟩,Z1412,Z2011,(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3323,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z924,Z4087,Z924,Z924⟩,Z1566,Z2311⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3613,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1057,(R u42 Z1698 42),(R u50 Z2542 50)⟩,⟨⟨Z557,Z3930,Z557,Z557⟩,(R Z1237 u26 26),Z1880,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z729 71),Z4006,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1449 u157 157),(R u57 (R u42 Z2074 42) 57),(R u120 Z2907 120)⟩⟩,⟨⟨⟨Z187,Z3385,Z187,Z187⟩,⟨Z953,Z4108,Z953,Z953⟩,Z1586,Z2358⟩,⟨⟨(R u42 Z428 42),Z3750,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u70 Z1095 70),Z1754,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R (R Z605 u5 5) u45 45),(R Z3948 u26 26),(R (R Z605 u5 5) u45 45),(R (R Z605 u5 5) u45 45)⟩,(R (R Z1348 u59 59) u155 155),(R u6 Z1920 6),Z2787⟩,⟨⟨Z771,Z4026,Z771,Z771⟩,Z1483,Z2185,(R u122 Z3091 122)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3470,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z986,(R Z4139 u45 45),Z986,Z986⟩,Z1618,(R Z2408 u45 45)⟩,⟨⟨Z495,Z3868,Z495,Z495⟩,(R u7 Z1130 7),Z1789,(R u50 Z2651 50)⟩,⟨⟨(R u6 Z641 6),Z3968,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1385,Z1958,(R u120 Z2834 120)⟩,⟨⟨(R u1 Z804 1),Z4046,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1516,(R u42 Z2227 42),(R u122 Z3203 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z3304 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z896 u114 114),Z4071,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1547,Z2257⟩,⟨⟨(R u71 Z310 71),Z3553,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1032,(R u1 Z1647 1),(R Z2485 u111 111)⟩,⟨⟨Z532,Z3914,Z532,Z532⟩,(R u120 Z1196 120),Z1839,Z2703⟩,⟨⟨(R u7 Z695 7),Z3990,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1417,(R Z2035 u56 56),(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3351,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z929,Z4092,Z929,Z929⟩,Z1571,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u1 Z373 1),Z3647,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1067 6),(R u50 (R u42 Z1707 42) 50),(R u50 Z2553 50)⟩,⟨⟨Z563,Z3936,Z563,Z563⟩,(R u122 Z1315 122),Z1886,Z2753⟩,⟨⟨Z746,Z4012,Z746,Z746⟩,(R (R Z1453 u61 61) u157 157),(R u42 Z2124 42),(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3412,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z963,(R Z4123 u45 45),Z963,Z963⟩,Z1599,Z2369⟩,⟨⟨Z453,Z3756,Z453,Z453⟩,(R u70 Z1102 70),Z1768,Z2627⟩,⟨⟨Z612,Z3952,Z612,Z612⟩,Z1365,(R u6 Z1925 6),(R Z2804 u114 114)⟩,⟨⟨Z778,Z4031,Z778,Z778⟩,Z1491,(R (R Z2194 u59 59) u171 171),Z3158⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3475,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z993,Z4145,Z993,Z993⟩,Z1622,Z2444⟩,⟨⟨Z503,Z3898,Z503,Z503⟩,(R u71 Z1146 71),Z1799,(R u50 Z2661 50)⟩,⟨⟨(R u6 Z650 6),Z3974,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1395,(R u7 Z1973 7),(R u120 Z2838 120)⟩,⟨⟨(R Z814 u145 145),(R Z4050 u26 26),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1520,Z2231,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z3308 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z902,Z4076,Z902,Z902⟩,Z1553,Z2267⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3560,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1039,(R u1 Z1655 1),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R Z548 u140 140),Z3920,(R Z548 u140 140),(R Z548 u140 140)⟩,(R u120 Z1204 120),Z1848,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u7 Z704 7),Z3996,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1421,(R u120 Z2045 120),(R u120 Z2898 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3372,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z937,Z4097,Z937,Z937⟩,Z1576,(R u42 Z2341 42)⟩,⟨⟨(R u1 Z382 1),Z3665,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u6 Z1074 6),(R (R Z1743 u106 106) u114 114),(R (R (R u50 Z2563 50) u58 58) u178 178)⟩,⟨⟨Z574,Z3940,Z574,Z574⟩,Z1333,Z1895,Z2761⟩,⟨⟨Z755,(R Z4016 u26 26),Z755,Z755⟩,Z1462,(R (R (R u42 Z2138 42) u58 58) u170 170),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3422,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z975 u148 148),Z4129,(R Z975 u148 148),(R Z975 u148 148)⟩,(R (R Z1610 u64 64) u160 160),Z2388⟩,⟨⟨Z474,Z3817,Z474,Z474⟩,(R u7 Z1113 7),Z1774,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z619,Z3956,Z619,Z619⟩,(R Z1373 u123 123),(R u70 Z1941 70),Z2819⟩,⟨⟨Z787,Z4035,Z787,Z787⟩,(R Z1506 u26 26),(R (R (R Z2219 u105 105) u111 111) u123 123),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3495,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z999,Z4156,Z999,Z999⟩,Z1628,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z510,Z3902,Z510,Z510⟩,(R u71 Z1153 71),(R Z1821 u164 164),(R u120 Z2678 120)⟩,⟨⟨(R u70 Z664 70),Z3978,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1404,(R u7 Z1978 7),Z2843⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4055 u26 26),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1531,(R u42 Z2235 42),(R (R Z3259 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z3292 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z866 u26 26),(R Z4062 u26 26),(R Z866 u26 26),(R Z866 u26 26)⟩,Z1537,Z2240⟩,⟨⟨(R u7 Z296 7),Z3517,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,Z4165,Z1004,Z1004⟩,Z1635,Z2474⟩,⟨⟨Z521,(R Z3907 u26 26),Z521,Z521⟩,Z1168,Z1828,Z2683⟩,⟨⟨(R u70 Z674 70),(R Z3983 u26 26),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1409,(R u71 Z2000 71),Z2849⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3319,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z916,Z4082,Z916,Z916⟩,Z1563,(R Z2273 u106 106)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3602,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1051 u69 69),(R (R Z1687 u105 105) u113 113),(R u57 Z2503 57)⟩,⟨⟨Z554,Z3927,Z554,Z554⟩,(R u57 Z1232 57),(R (R Z1874 u5 5) u45 45),Z2736⟩,⟨⟨(R u71 Z720 71),Z4003,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1429,Z2059,(R u120 Z2903 120)⟩⟩,⟨⟨⟨Z162,Z3380,Z162,Z162⟩,⟨Z950,(R Z4104 u45 45),Z950,Z950⟩,Z1583,(R u42 Z2348 42)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3696,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u70 Z1089 70),Z1749,Z2606⟩,⟨⟨Z579,Z3945,Z579,Z579⟩,(R (R Z1345 u59 59) u155 155),(R u6 Z1914 6),(R u120 Z2781 120)⟩,⟨⟨Z766,Z4022,Z766,Z766⟩,(R (R Z1479 u89 89) u125 125),Z2170,Z3052⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3443,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z980,(R Z4135 u45 45),Z980,Z980⟩,Z1615,Z2401⟩,⟨⟨Z484,Z3825,Z484,Z484⟩,(R u7 Z1126 7),Z1783,Z2647⟩,⟨⟨(R Z630 u69 69),Z3963,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1382,(R u70 Z1950 70),(R Z2829 u56 56)⟩,⟨⟨(R u1 Z798 1),Z4042,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1511,(R u42 Z2224 42),Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z3299 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z4067,Z882,Z882⟩,Z1541,Z2254⟩,⟨⟨(R u71 Z303 71),Z3545,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1025 u5 5),Z1639,(R Z2482 u111 111)⟩,⟨⟨Z528,Z3911,Z528,Z528⟩,Z1191,Z1833,Z2693⟩,⟨⟨(R u7 Z688 7),Z3987,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1413,Z2016,(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3324,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z925,Z4088,Z925,Z925⟩,Z1567,(R (R (R Z2323 u105 105) u111 111) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3642,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1060 6),(R u50 (R u42 Z1701 42) 50),(R u50 Z2547 50)⟩,⟨⟨Z558,Z3933,Z558,Z558⟩,(R u122 Z1308 122),Z1881,(R Z2750 u125 125)⟩,⟨⟨(R Z735 u111 111),Z4009,(R Z735 u111 111),(R Z735 u111 111)⟩,(R (R Z1450 u61 61) u157 157),(R u57 Z2078 57),(R u120 Z2908 120)⟩⟩,⟨⟨⟨Z188,Z3386,Z188,Z188⟩,⟨Z954,Z4110,Z954,Z954⟩,Z1587,Z2359⟩,⟨⟨(R u42 Z434 42),Z3752,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u70 Z1097 70),Z1758,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z607,Z3949,Z607,Z607⟩,Z1353,(R u6 Z1921 6),Z2788⟩,⟨⟨Z772,Z4027,Z772,Z772⟩,Z1484,Z2188,(R u122 Z3092 122)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3471,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z989,Z4141,Z989,Z989⟩,Z1619,Z2435⟩,⟨⟨Z496,Z3895,Z496,Z496⟩,(R u71 Z1139 71),Z1794,Z2655⟩,⟨⟨(R u6 Z644 6),Z3969,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1392,(R u7 Z1965 7),(R u120 Z2835 120)⟩,⟨⟨(R u1 Z806 1),Z4047,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1517,Z2228,(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z3305 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z897 u114 114),Z4072,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1549,Z2258⟩,⟨⟨(R u71 Z311 71),Z3555,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1034,(R u1 Z1649 1),(R Z2486 u111 111)⟩,⟨⟨Z538,Z3915,Z538,Z538⟩,(R u120 Z1198 120),Z1842,Z2704⟩,⟨⟨(R u7 Z697 7),Z3991,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1418,Z2038,(R u120 Z2895 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3352,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z931,(R Z4093 u45 45),Z931,Z931⟩,Z1572,(R (R (R Z2328 u105 105) u111 111) u125 125)⟩,⟨⟨(R u1 Z376 1),Z3651,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1069 6),(R u50 (R u42 Z1710 42) 50),(R u50 Z2554 50)⟩,⟨⟨Z564,Z3937,Z564,Z564⟩,(R Z1316 u89 89),Z1889,(R u50 Z2758 50)⟩,⟨⟨Z749,Z4013,Z749,Z749⟩,(R (R Z1454 u61 61) u157 157),(R u42 Z2126 42),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3413,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z965,Z4124,Z965,Z965⟩,Z1601,Z2371⟩,⟨⟨Z459,Z3757,Z459,Z459⟩,(R u70 Z1103 70),Z1769,Z2630⟩,⟨⟨Z613,Z3953,Z613,Z613⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1935 70),Z2806⟩,⟨⟨Z781,(R Z4032 u26 26),Z781,Z781⟩,Z1496,(R (R Z2195 u59 59) u171 171),Z3178⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3488,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z994,Z4146,Z994,Z994⟩,Z1623,Z2450⟩,⟨⟨Z504,Z3899,Z504,Z504⟩,(R u71 Z1148 71),Z1806,(R u50 Z2662 50)⟩,⟨⟨(R u6 Z651 6),Z3975,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1396 u26 26),(R u7 Z1974 7),(R u120 Z2839 120)⟩,⟨⟨(R u65 Z821 65),(R Z4051 u26 26),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1522,Z2232,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u120 Z3310 120),Z35,Z35⟩,⟨Z903,Z4077,Z903,Z903⟩,Z1555,Z2268⟩,⟨⟨Z315,Z3581,Z315,Z315⟩,Z1041,(R Z1661 u161 161),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R Z550 u140 140),(R Z3921 u45 45),(R Z550 u140 140),(R Z550 u140 140)⟩,(R u120 Z1207 120),Z1849,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u7 Z706 7),(R Z3997 u45 45),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1425,Z2048,(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3373,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z939,Z4099,Z939,Z939⟩,Z1578,(R u42 Z2342 42)⟩,⟨⟨(R u1 Z383 1),Z3670,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1076 6),(R (R Z1744 u106 106) u114 114),(R (R (R u50 Z2565 50) u58 58) u178 178)⟩,⟨⟨Z575,Z3941,Z575,Z575⟩,Z1334,(R Z1900 u69 69),Z2762⟩,⟨⟨Z758,Z4017,Z758,Z758⟩,Z1468,(R (R (R u42 Z2140 42) u58 58) u170 170),(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3424,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z976 u148 148),Z4130,(R Z976 u148 148),(R Z976 u148 148)⟩,(R (R Z1611 u64 64) u160 160),Z2389⟩,⟨⟨Z477,Z3818,Z477,Z477⟩,(R u7 Z1116 7),Z1775,(R Z2643 u113 113)⟩,⟨⟨Z622,Z3959,Z622,Z622⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1944 70),Z2820⟩,⟨⟨Z789,Z4036,Z789,Z789⟩,(R Z1507 u26 26),(R (R Z2220 u105 105) u123 123),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3498,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1000,Z4157,Z1000,Z1000⟩,Z1629,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z512,Z3903,Z512,Z512⟩,(R u71 Z1155 71),(R Z1823 u164 164),(R u120 Z2679 120)⟩,⟨⟨(R u70 Z667 70),Z3979,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1405,(R u71 Z1988 71),Z2844⟩,⟨⟨Z845,(R Z4057 u26 26),Z845,Z845⟩,Z1533,(R u42 Z2236 42),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2455857 ok2455857)
